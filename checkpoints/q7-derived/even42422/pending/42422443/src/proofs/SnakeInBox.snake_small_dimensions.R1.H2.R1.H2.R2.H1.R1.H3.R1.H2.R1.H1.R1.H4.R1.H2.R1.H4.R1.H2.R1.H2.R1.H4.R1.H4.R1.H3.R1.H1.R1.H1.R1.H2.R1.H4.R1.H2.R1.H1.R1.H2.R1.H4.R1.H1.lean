import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s46462 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9482761497348356702400) (lf 57349) (lf 57349)) (node (lf 11342766243) (lf 1144031962760986710) (lf 11342766243) (lf 11342766243)) (node (lf 14295867593) (lf 9371954905720602493000) (lf 14295867593) (lf 14295867593)) (node (lf 6913024071) (lf 6051225687487578062860) (lf 6913024071) (lf 6913024071))) (node (node (lf 6198790635083801870468) (lf 3424565) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11142328850567662002214) (lf 8264898035527627112476) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1958095) (lf 891789696731340812) (lf 1958095) (lf 1958095)) (node (lf 9298240007368016167116) (lf 8707655920994969059354) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10671546503) (lf 3244397) (lf 10671546503) (lf 10671546503)) (node (lf 1564857) (lf 7084387480700872769566) (lf 1564857) (lf 1564857)) (node (lf 1117015867253227720) (lf 1112518862144634928) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16712114357) (lf 8191246178216592326704) (lf 16712114357) (lf 16712114357))) (node (node (lf 6375596059) (lf 1134990678645768216) (lf 6375596059) (lf 6375596059)) (node (lf 103916399599773) (lf 1135009372222488634) (lf 103916399599773) (lf 103916399599773)) (node (lf 69825498701903) (lf 6493884492663606050824) (lf 69825498701903) (lf 69825498701903)) (node (lf 141304224653533) (lf 1153052355081388112) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1335443) (lf 3178765) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 6641530511643681980440) (lf 26940786647049) (lf 26940786647049)) (node (lf 127008023060679) (lf 1080990369707769956) (lf 127008023060679) (lf 127008023060679)) (node (lf 6913040425) (lf 8781388846397831544844) (lf 6913040425) (lf 6913040425))) (node (node (lf 918828891648401540) (lf 3408193) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318524526761) (lf 1144008873822109724) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134419) (lf 1062926485121556492) (lf 14430134419) (lf 14430134419)) (node (lf 132507192058031) (lf 1062934181703188506) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10404369013426501156891) (lf 3539315) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 3825639465) (lf 1135001675372658728) (lf 3825639465) (lf 3825639465)) (node (lf 104576584825608357357961242) (lf 1153024867290767420) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2039929) (lf 8781713125362212110384) (lf 2039929) (lf 2039929))) (node (node (lf 6510092319) (lf 1008893187614048286) (lf 6510092319) (lf 6510092319)) (node (lf 9298010295745849426076) (lf 138554572636284) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9371954918371161194702) (lf 8707556831907562078216) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 115457138711704186634747966))) (node (node (node (lf 1543577607) (lf 3277083) (lf 1543577607) (lf 1543577607)) (node (lf 792726454291169416) (lf 9297915701458217795608) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1646729) (lf 806234502379896840) (lf 1646729) (lf 1646729)) (node (lf 8255299691) (lf 9445579719443640451084) (lf 8255299691) (lf 8255299691))) (node (node (lf 11879456909) (lf 3178833) (lf 11879456909) (lf 11879456909)) (node (lf 132503030800529) (lf 8412580074508629049372) (lf 132503030800529) (lf 132503030800529)) (node (lf 52232641372183) (lf 1062947928685772826) (lf 52232641372183) (lf 52232641372183)) (node (lf 140753663541484) (lf 7305757420083579682852) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1946378253) (lf 3408255) (lf 1946378253) (lf 1946378253)) (node (lf 1531963) (lf 1080966176425066536) (lf 1531963) (lf 1531963)) (node (lf 68725987057749) (lf 1153030368271532102) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599019) (lf 8781641074365243818044) (lf 16980599019) (lf 16980599019))) (node (node (lf 11208532131) (lf 105564660170816) (lf 11208532131) (lf 11208532131)) (node (lf 12819325103) (lf 8265006135112823734324) (lf 12819325103) (lf 12819325103)) (node (lf 8657838161) (lf 8191147077034557440008) (lf 8657838161) (lf 8657838161)) (lf 70927023841401))) (node (node (node (lf 9740061028098481635332) (lf 3162411) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130304007577741) (lf 1080973871932833816) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679501) (lf 1062924286098300936) (lf 1679501) (lf 1679501)) (node (lf 200119438647396) (lf 8707863078881247084556) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 5704491033) (lf 3277149) (lf 5704491033) (lf 5704491033)) (node (lf 1482805) (lf 9371954881531346681884) (lf 1482805) (lf 1482805)) (node (lf 15101255881) (lf 1071955128611618852) (lf 15101255881) (lf 15101255881)) (node (lf 2056403) (lf 1153011673150914596) (lf 2056403) (lf 2056403))) (node (node (lf 6241361933) (lf 131956428505155) (lf 6241361933) (lf 6241361933)) (node (lf 68723839311931) (lf 1135039058768003112) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218709) (lf 140754065293392) (lf 139103322218709) (lf 139103322218709)) (node (lf 68727329366109) (lf 9445723866517553774662) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 99517413531813) (lf 864793392700719162) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115691421873) (lf 1135039059975962682) (lf 106115691421873) (lf 106115691421873)) (node (lf 7315693667) (lf 9445624753240890982408) (lf 7315693667) (lf 7315693667)) (lf 141304358969537)))) (node (node (node (node (lf 155655) (lf 3260675) (lf 155655) (lf 155655)) (node (lf 11745419427) (lf 1144037460319125600) (lf 11745419427) (lf 11745419427)) (node (lf 15369674957) (lf 1080987070099095636) (lf 15369674957) (lf 15369674957)) (node (lf 108203214782563297027211302) (lf 693631313797922828) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 7379454317793767399558) (lf 3424567) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 131404458762415) (lf 9150341751067296202780) (lf 131404458762415) (lf 131404458762415)) (node (lf 184723389923400) (lf 76971183071244) (lf 184723389923400) (lf 184723389923400)) (node (lf 9298226494919463764140) (lf 846761397710192666) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1253401) (lf 3162479) (lf 1253401) (lf 1253401)) (node (lf 1564851) (lf 1144046257351671838) (lf 1564851) (lf 1564851)) (node (lf 1117015867253129368) (lf 1112497972228702268) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16443547861) (lf 990888681219424304) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671579287) (lf 837755302262030364) (lf 10671579287) (lf 10671579287)) (node (lf 139101174472885) (lf 1116998272247857216) (lf 139101174472885) (lf 139101174472885)) (node (lf 69825364418591) (lf 8117197971152999383048) (lf 69825364418591) (lf 69825364418591)) (node (lf 139104664527037) (lf 8781713149551467921500) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 73733) (lf 3293453) (lf 73733) (lf 73733)) (node (lf 3825606697) (lf 7822122132363240767512) (lf 3825606697) (lf 3825606697)) (node (lf 1035941177416278150) (lf 1144050660901109880) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8121000009) (lf 792710505600253964) (lf 8121000009) (lf 8121000009))) (node (node (lf 11745239175) (lf 3162439) (lf 11745239175) (lf 11745239175)) (node (lf 106114751783081) (lf 8264952078723155656732) (lf 106114751783081) (lf 106114751783081)) (node (lf 6241820755) (lf 1071955127001006092) (lf 6241820755) (lf 6241820755)) (node (lf 140203773485231) (lf 8707854079378573721626) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 120407194837147) (lf 3424633) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120639513) (lf 7822203205952626606120) (lf 8120639513) (lf 8120639513)) (node (lf 14832853147) (lf 108859637760070) (lf 14832853147) (lf 14832853147)) (node (lf 16712114361) (lf 8117459208518689669180) (lf 16712114361) (lf 16712114361))) (node (node (lf 6510092313) (lf 837761899331797032) (lf 6510092313) (lf 6510092313)) (node (lf 4362592287) (lf 1144052855360962684) (lf 4362592287) (lf 4362592287)) (node (lf 9371954918370892693662) (lf 6936714436824497684488) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304358887647))) (node (node (node (lf 4765048839) (lf 3178785) (lf 4765048839) (lf 4765048839)) (node (lf 3959808035) (lf 837764098891923480) (lf 3959808035) (lf 3959808035)) (node (lf 876611) (lf 846775145363636232) (lf 876611) (lf 876611)) (node (lf 16040960235) (lf 8707754992490189996044) (lf 16040960235) (lf 16040960235))) (node (node (lf 1204243) (lf 3293521) (lf 1204243) (lf 1204243)) (node (lf 8855301943827497320592) (lf 9371810766343270563868) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14430134423) (lf 846775147242684452) (lf 14430134423) (lf 14430134423)) (node (lf 140753663525040) (lf 8781496945983028166692) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 4093878299) (lf 85771571191836) (lf 4093878299) (lf 4093878299)) (node (lf 94905178124558541550665754) (lf 1080973873006575656) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492374438441861204) (lf 135804450734160) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17114816731) (lf 9445732868219250393148) (lf 17114816731) (lf 17114816731))) (node (node (lf 1351717) (lf 136350985748600) (lf 1351717) (lf 1351717)) (node (lf 17114325167) (lf 1080987067951611956) (lf 17114325167) (lf 17114325167)) (node (lf 17248821469) (lf 7305757404690416893960) (lf 17248821469) (lf 17248821469)) (lf 70927023808577))) (node (node (node (lf 9740205152083657170950) (lf 3309867) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 130304812884109) (lf 1117024659184746520) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695823) (lf 1071931485487259656) (lf 1695823) (lf 1695823)) (node (lf 139104127639781) (lf 9445795892225754628108) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10182836931263069306884) (lf 3211615) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 7852171301) (lf 1117024659453181980) (lf 7852171301) (lf 7852171301)) (node (lf 14430052505) (lf 1112492473865175088) (lf 14430052505) (lf 14430052505)) (node (lf 9224480056518695862450) (lf 8707863092075386617892) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 121506572230797) (lf 756688309945958424) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738221977629) (lf 864786797510000686) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103322218653) (lf 1112511168515915868) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672658288700) (lf 8781713137456840015942) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 125905424130181) (lf 1135009370343440442) (lf 125905424130181) (lf 125905424130181)) (node (lf 141300197728441) (lf 1080987068756918336) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693605) (lf 1071931485487497224) (lf 7315693605) (lf 7315693605)) (lf 141304224751857)))) (node (node (node (node (lf 548883) (lf 3547567) (lf 548883) (lf 548883)) (node (lf 15503515783) (lf 136355549151352) (lf 15503515783) (lf 15503515783)) (node (lf 125358554284164) (lf 9371972933313251541088) (lf 125358554284164) (lf 125358554284164)) (node (lf 131407143297191) (lf 8781343810401557757964) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 17985282052) (lf 3522875) (lf 17985282052) (lf 17985282052)) (node (lf 1071961176731410598) (lf 864785696924631068) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5839167571) (lf 990868890009886732) (lf 5839167571) (lf 5839167571)) (node (lf 13503584176538450182222) (lf 891797393983979546) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10268893321) (lf 3285391) (lf 10268893321) (lf 10268893321)) (node (lf 1564823) (lf 864785697729937448) (lf 1564823) (lf 1564823)) (node (lf 6241869907) (lf 135802303152188) (lf 6241869907) (lf 6241869907)) (node (lf 991351) (lf 1153018270220681264) (lf 991351) (lf 991351))) (node (node (lf 122608365592731) (lf 1008892088102420508) (lf 122608365592731) (lf 122608365592731)) (node (lf 103915996946589) (lf 1035937877001551944) (lf 103915996946589) (lf 103915996946589)) (node (lf 105785658228184424664121374) (lf 9445363544462503018504) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445872513900345131196) (lf 9445795937305731367006) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 303109) (lf 3227925) (lf 303109) (lf 303109)) (node (lf 92919941079177) (lf 1080950782188306456) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436416071) (lf 630578718045208584) (lf 5436416071) (lf 5436416071)) (node (lf 1621361843396968488) (lf 8781442889593360089100) (lf 1621361843396968488) (lf 1621361843396968488))) (node (node (lf 11745353863) (lf 3342663) (lf 11745353863) (lf 11745353863)) (node (lf 132504104607919) (lf 9297969746852769595420) (lf 132504104607919) (lf 132504104607919)) (node (lf 1745107) (lf 806241100657721370) (lf 1745107) (lf 1745107)) (node (lf 8855513644349823500462) (lf 9445795899922336022554) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 120409073901723) (lf 3219847) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622837) (lf 9150368779262130241576) (lf 16711622837) (lf 16711622837)) (node (lf 14698569883) (lf 999907980940656710) (lf 14698569883) (lf 14698569883)) (node (lf 8523849851) (lf 9445624781828193304636) (lf 8523849851) (lf 8523849851))) (node (node (lf 1297089473536049176) (lf 1026913083681701928) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 8523341883) (lf 7822284274044454305838) (lf 8523341883) (lf 8523341883)) (node (lf 70925010329693) (lf 8191093033839028895752) (lf 70925010329693) (lf 70925010329693)) (lf 140204578824383))) (node (node (node (lf 13355786375) (lf 3293473) (lf 13355786375) (lf 13355786375)) (node (lf 163834346553390) (lf 1080959578281459736) (lf 163834346553390) (lf 163834346553390)) (node (lf 1794253) (lf 891787500996575240) (lf 1794253) (lf 1794253)) (node (lf 16846282987) (lf 999876089399083020) (lf 16846282987) (lf 16846282987))) (node (node (lf 5570256915) (lf 3391829) (lf 5570256915) (lf 5570256915)) (node (lf 434227) (lf 1080973872201269276) (lf 434227) (lf 434227)) (node (lf 122609976631495) (lf 90165322604580) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007267) (lf 8191246171619522560036) (lf 2007267) (lf 2007267))) (node (node (lf 51131384569883) (lf 16107307075) (lf 51131384569883) (lf 51131384569883)) (node (lf 855787295844221082) (lf 1080981569588084776) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12839492372788973043740) (lf 129754385449040) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9372081034554964132026) (lf 990900775847329862) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10773348921001831055364) (lf 837768496401563700) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4362592317) (lf 1080990366486544436) (lf 4362592317) (lf 4362592317)) (node (lf 15504023779) (lf 8707709954294892953608) (lf 15504023779) (lf 15504023779)) (lf 70926889394241))) (node (node (node (lf 84122371432581) (lf 3178801) (lf 84122371432581) (lf 84122371432581)) (node (lf 1062952877965025420) (lf 7084261378811794538524) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6375989319) (lf 806229005090111500) (lf 6375989319) (lf 6375989319)) (node (lf 132507057823949) (lf 738675006653104154) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10182981059645553180676) (lf 3342687) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 134702859460773) (lf 1080956280149180446) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101239449) (lf 1112497971423395888) (lf 15101239449) (lf 15101239449)) (node (lf 8121131061) (lf 846773492338098224) (lf 8121131061) (lf 8121131061))) (node (node (lf 120956816408716) (lf 864774701003046936) (lf 120956816408716) (lf 120956816408716)) (node (lf 11658900736126696767516) (lf 864790096044884020) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 9298167940976811344028) (lf 1062971569863491678) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224768221) (lf 1062970465587003472) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 6641602578041397330052) (lf 1116998270368809024) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9445602264933595545776) (lf 1080989267780206656) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 130307497681061) (lf 8781641045777941495816) (lf 130307497681061) (lf 130307497681061)) (lf 141303956250849)))) (node (node (node (node (lf 1204357) (lf 3227913) (lf 1204357) (lf 1204357)) (node (lf 2751782949) (lf 1144050654458658936) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821735768226848834) (lf 1144046261780856928) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1108016365720617126) (lf 738667310071709708) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 95118293082253) (lf 3309885) (lf 95118293082253) (lf 95118293082253)) (node (lf 167129056133160) (lf 1035922482765021212) (lf 167129056133160) (lf 167129056133160)) (node (lf 14430150867) (lf 999876089398845452) (lf 14430150867) (lf 14430150867)) (node (lf 132507192090855) (lf 8781541976481743814682) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 50031738724379) (lf 3359091) (lf 50031738724379) (lf 50031738724379)) (node (lf 2023575) (lf 1026915284315570216) (lf 2023575) (lf 2023575)) (node (lf 8255168603) (lf 1112518862949941308) (lf 8255168603) (lf 8255168603)) (node (lf 2040055) (lf 9445723854422925869104) (lf 2040055) (lf 2040055))) (node (node (lf 2080612377) (lf 1116978479159509020) (lf 2080612377) (lf 2080612377)) (node (lf 7084401006900703232156) (lf 1135030262943416416) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 140202833862815) (lf 7305604282303086018568) (lf 140202833862815) (lf 140202833862815)) (lf 9445872510601273245884))) (node (node (node (lf 11074117765) (lf 3227927) (lf 11074117765) (lf 11074117765)) (node (lf 101716168319113) (lf 7084306412609045069848) (lf 101716168319113) (lf 101716168319113)) (node (lf 1477224663142154248) (lf 693629112828510216) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1925227) (lf 8117414146134136815628) (lf 1925227) (lf 1925227))) (node (node (lf 113261375783046) (lf 3244363) (lf 113261375783046) (lf 113261375783046)) (node (lf 132503030833321) (lf 1080966175619760156) (lf 132503030833321) (lf 132503030833321)) (node (lf 2007253) (lf 1112497969947000858) (lf 2007253) (lf 2007253)) (node (lf 141303419363565) (lf 8117360116132747804708) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 981886983818403986) (lf 3441021) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12416524441) (lf 1080962877890134056) (lf 12416524441) (lf 12416524441)) (node (lf 53332555817045) (lf 1062958371697426502) (lf 53332555817045) (lf 53332555817045)) (node (lf 8523833403) (lf 1071960072789819452) (lf 8523833403) (lf 8523833403))) (node (node (lf 303139) (lf 1134999474738790440) (lf 303139) (lf 303139)) (node (lf 12953575611) (lf 1135039059170656302) (lf 12953575611) (lf 12953575611)) (node (lf 8657838175) (lf 6936768480020026228744) (lf 8657838175) (lf 8657838175)) (lf 9445881521099733975230))) (node (node (node (lf 13355901063) (lf 3227941) (lf 13355901063) (lf 13355901063)) (node (lf 97318390243469) (lf 9297969744653746339864) (lf 97318390243469) (lf 97318390243469)) (node (lf 1925339) (lf 990890333439754248) (lf 1925339) (lf 1925339)) (node (lf 1639378441399517284) (lf 8191345237617185357836) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 945853788618670227) (lf 3539291) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1482931) (lf 8486511165991677591580) (lf 1482931) (lf 1482931)) (node (lf 15101255893) (lf 990890335318802468) (lf 15101255893) (lf 15101255893)) (node (lf 2023651) (lf 990882084149657636) (lf 2023651) (lf 2023651))) (node (node (lf 4093878285) (lf 94568469520412) (lf 4093878285) (lf 4093878285)) (node (lf 1126004372998078618) (lf 9371954888128416448552) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103053766869) (lf 130853897093200) (lf 139103053766869) (lf 139103053766869)) (node (lf 68727731888189) (lf 1153030364848586822) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 125905424130211) (lf 1026919680751468596) (lf 125905424130211) (lf 125905424130211)) (node (lf 8657575997) (lf 1080969476167958586) (lf 8657575997) (lf 8657575997)) (node (lf 15504007331) (lf 8117459179931387346952) (lf 15504007331) (lf 15504007331)) (lf 141304359002361))) (node (node (node (lf 110512261111941) (lf 3309873) (lf 110512261111941) (lf 110512261111941)) (node (lf 3288719399) (lf 6862945485923151052828) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 738667312688955404) (lf 16040714439) (lf 16040714439)) (node (lf 132507057627309) (lf 7305703371390492999706) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10268893319) (lf 3228009) (lf 10268893319) (lf 10268893319)) (node (lf 1098979476296319140) (lf 131952939352094) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16711950537) (lf 990890336124108848) (lf 16711950537) (lf 16711950537)) (node (lf 7852433461) (lf 8781496952580097933360) (lf 7852433461) (lf 7852433461))) (node (node (lf 120958896808076) (lf 1008889889079164952) (lf 120958896808076) (lf 120958896808076)) (node (lf 139101174472891) (lf 1144013272942362676) (lf 139101174472891) (lf 139101174472891)) (node (lf 1826911) (lf 1112519965682810988) (lf 1826911) (lf 1826911)) (node (lf 139105067049149) (lf 1071978764487606352) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8412526040113556504708) (lf 1035937875122503752) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620096901296) (lf 1144046259633373248) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15906676901) (lf 9445732839631948070920) (lf 15906676901) (lf 15906676901)) (lf 9482770506747171700928))))) (node (node (node (node (node (lf 155653) (lf 3162371) (lf 155653) (lf 155653)) (node (lf 11745435815) (lf 131956428898400) (lf 11745435815) (lf 11745435815)) (node (lf 15369609417) (lf 1080989268317077576) (lf 15369609417) (lf 15369609417)) (node (lf 7449927751) (lf 6493947545257412608012) (lf 7449927751) (lf 7449927751))) (node (node (lf 7379382255801213173892) (lf 3522869) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879702695) (lf 8412471988117571960860) (lf 11879702695) (lf 11879702695)) (node (lf 53331750412361) (lf 891811141905858572) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298240007368016167084) (lf 8781442897289941483546) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14429708439) (lf 3260781) (lf 14429708439) (lf 14429708439)) (node (lf 1515687) (lf 8264979101420431556638) (lf 1515687) (lf 1515687)) (node (lf 1008923978503880856) (lf 1071955129416925232) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16980549861) (lf 8707755012281399296048) (lf 16980549861) (lf 16980549861))) (node (node (lf 6375596055) (lf 756690508969213980) (lf 6375596055) (lf 6375596055)) (node (lf 139100906021037) (lf 1144016571477246010) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825498701855) (lf 6936606350433440595976) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224653501) (lf 8707863122861712195676) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 89070240841860) (lf 3195149) (lf 89070240841860) (lf 89070240841860)) (node (lf 3288670245) (lf 6862891440528599253016) (lf 3288670245) (lf 3288670245)) (node (lf 127007083520135) (lf 1117024664285020260) (lf 127007083520135) (lf 127007083520135)) (node (lf 8121016393) (lf 9445471633052583362572) (lf 8121016393) (lf 8121016393))) (node (node (lf 918828892453732493) (lf 3440961) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 106114751783085) (lf 1080959578549895196) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569875) (lf 1062947927746248716) (lf 14698569875) (lf 14698569875)) (node (lf 140203907735759) (lf 1071941381092147226) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10404369013426366930962) (lf 3252619) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8120639541) (lf 1144008874627416104) (lf 8120639541) (lf 8120639541)) (node (lf 14967087323) (lf 1153057306910392380) (lf 14967087323) (lf 14967087323)) (node (lf 8658034805) (lf 9445795912016963928112) (lf 8658034805) (lf 8658034805))) (node (node (lf 4362313753) (lf 1144001176435408926) (lf 4362313753) (lf 4362313753)) (node (lf 9298023808193998979228) (lf 139654084264062) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8265145767599913156766) (lf 8781343808202534502408) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 115457138711704186634616894))) (node (node (node (lf 2617319431) (lf 3293467) (lf 2617319431) (lf 2617319431)) (node (lf 828755251310133384) (lf 9371702677753190219800) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 745551) (lf 1112479277041090568) (lf 745551) (lf 745551)) (node (lf 909419) (lf 891789697402585100) (lf 909419) (lf 909419))) (node (node (lf 11879456905) (lf 3211601) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607889) (lf 1080969474154692636) (lf 132504104607889) (lf 132504104607889)) (node (lf 12618104422856248672278) (lf 1071955127940530202) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 132507124990128) (lf 846766895268331556) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 4093878299) (lf 3441023) (lf 4093878299) (lf 4093878299)) (node (lf 4094124059) (lf 8265006128515753967656) (lf 4094124059) (lf 4094124059)) (node (lf 53332555767837) (lf 120952453726259) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599003) (lf 9445723861019995635772) (lf 16980599003) (lf 16980599003))) (node (node (lf 15235063971) (lf 109962706681928) (lf 15235063971) (lf 15235063971)) (node (lf 12819325087) (lf 1080969475765305396) (lf 12819325087) (lf 12819325087)) (node (lf 15101321437) (lf 8707655911099364409352) (lf 15101321437) (lf 15101321437)) (lf 70927023841377))) (node (node (node (lf 9740205143286557491204) (lf 3195179) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 103915460010125) (lf 1080987066072563736) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906611405) (lf 1062947927477813256) (lf 15906611405) (lf 15906611405)) (node (lf 132507057873125) (lf 8781650055176219508748) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 5704687641) (lf 3293533) (lf 5704687641) (lf 5704687641)) (node (lf 4094107701) (lf 1080989265364287516) (lf 4094107701) (lf 4094107701)) (node (lf 16711950551) (lf 1112519960850972708) (lf 16711950551) (lf 16711950551)) (node (lf 2056371) (lf 8191345250811324891172) (lf 2056371) (lf 2056371))) (node (node (lf 6241624093) (lf 136355548954691) (lf 6241624093) (lf 6241624093)) (node (lf 33539064504349) (lf 1144046258022760488) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709890928797) (lf 999920069864292403) (lf 123709890928797) (lf 123709890928797)) (node (lf 68727329235005) (lf 8707863110767084290118) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 95119098552453) (lf 1008908580776837178) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197744829) (lf 1144046259230720058) (lf 141300197744829) (lf 141300197744829)) (node (lf 6778806309) (lf 990866690986868744) (lf 6778806309) (lf 6778806309)) (lf 141304358904033)))) (node (node (node (node (lf 286727) (lf 3293443) (lf 286727) (lf 286727)) (node (lf 15503515811) (lf 131956697333860) (lf 15503515811) (lf 15503515811)) (node (lf 125358554317000) (lf 1144046260975550548) (lf 125358554317000) (lf 125358554317000)) (node (lf 131407143526599) (lf 8117261023746805940236) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7379454317793767399556) (lf 3522871) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16040468655) (lf 9297915703657241051164) (lf 16040468655) (lf 16040468655)) (node (lf 184724396580942) (lf 98415686582284) (lf 184724396580942) (lf 184724396580942)) (node (lf 9298240007367613317292) (lf 8117414153830718210074) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 204823) (lf 3211631) (lf 204823) (lf 204823)) (node (lf 1466535) (lf 783720904437121064) (lf 1466535) (lf 1466535)) (node (lf 1117015867118911640) (lf 103359462211635) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16443547829) (lf 999895880608383024) (lf 16443547829) (lf 16443547829))) (node (node (lf 122606218076311) (lf 864776900026302492) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115557073053) (lf 1135012670757371968) (lf 106115557073053) (lf 106115557073053)) (node (lf 105785658228184424664186958) (lf 8190984947447971807240) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 139104664395965) (lf 9445795936206219739228) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2483101701) (lf 3326221) (lf 2483101701) (lf 2483101701)) (node (lf 3288670217) (lf 8264843990133075312664) (lf 3288670217) (lf 3288670217)) (node (lf 1035945575462789254) (lf 1144052859924365436) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8120999977) (lf 8117360102938608271372) (lf 8120999977) (lf 8120999977))) (node (node (lf 11745353873) (lf 3211591) (lf 11745353873) (lf 11745353873)) (node (lf 97318524493969) (lf 8412526031313100505116) (lf 97318524493969) (lf 97318524493969)) (node (lf 7852499029) (lf 1112519959240359948) (lf 7852499029) (lf 7852499029)) (node (lf 140203773452463) (lf 8781641055673546145818) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 120409073885339) (lf 3449251) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953526453) (lf 8412499016312405999656) (lf 12953526453) (lf 12953526453)) (node (lf 14967070931) (lf 135802974240838) (lf 14967070931) (lf 14967070931)) (node (lf 17249018041) (lf 8191246184813662093372) (lf 17249018041) (lf 17249018041))) (node (node (lf 1297071879068287000) (lf 864783497096069160) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 8523358271) (lf 7084360467899201519662) (lf 8523358271) (lf 8523358271)) (node (lf 9371950412022486253726) (lf 7305649318299359805448) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304358887615))) (node (node (node (lf 1122439) (lf 3211553) (lf 1122439) (lf 1122439)) (node (lf 7181131823) (lf 864785696656195608) (lf 7181131823) (lf 7181131823)) (node (lf 876635) (lf 1112492471180820488) (lf 876635) (lf 876635)) (node (lf 15906726115) (lf 8781541968785162420236) (lf 15906726115) (lf 15906726115))) (node (node (lf 188435) (lf 3342673) (lf 188435) (lf 188435)) (node (lf 8855301943827497287824) (lf 8265042150715703230492) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14967038151) (lf 1112492473059868708) (lf 14967038151) (lf 14967038151)) (node (lf 111830139851395718072385586) (lf 9445579732637779984420) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6241361947) (lf 92368640958504) (lf 6241361947) (lf 6241361947)) (node (lf 105016045559963) (lf 8265096200508301541416) (lf 105016045559963) (lf 105016045559963)) (node (lf 12839366271999406669852) (lf 122057803939920) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17114816699) (lf 8781713131959281877052) (lf 17114816699) (lf 17114816699))) (node (node (lf 55528894308389) (lf 138550009004156) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325151) (lf 9150593965840568942644) (lf 17114325151) (lf 17114325151)) (node (lf 140752589668572) (lf 846751502105542664) (lf 140752589668572) (lf 140752589668572)) (lf 70927023611969))) (node (node (node (lf 9740205152083657170948) (lf 3326251) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 846773498580074636) (lf 1144046256949018648) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465223) (lf 1071955126732570632) (lf 5436465223) (lf 5436465223)) (node (lf 130307900350637) (lf 6493992588950267789338) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 10182981046451145162756) (lf 3277151) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 93091568025198314593337380) (lf 1135039057962696732) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711868569) (lf 891809487940640816) (lf 16711868569) (lf 16711868569)) (node (lf 2007157) (lf 8781650068370359042084) (lf 2007157) (lf 2007157))) (node (node (lf 121508719730843) (lf 94568201715736) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311925) (lf 1008901985586118702) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103053717661) (lf 1071977669606621276) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852565098911132447113276) (lf 9445795924111591833670) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 99517413499013) (lf 954868683783176256) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197728433) (lf 9150593972437638709312) (lf 141300197728433) (lf 141300197728433)) (node (lf 7852564517) (lf 1152996279988125704) (lf 7852564517) (lf 7852564517)) (lf 141304224751809)))) (node (node (node (node (lf 548899) (lf 3383707) (lf 548899) (lf 548899)) (node (lf 8486285992611741450374) (lf 138554572406908) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125358554316932) (lf 1080990369439334496) (lf 125358554316932) (lf 125358554316932)) (node (lf 1108016365720846534) (lf 6493992581253686394892) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 17985404941) (lf 3178813) (lf 17985404941) (lf 17985404941)) (node (lf 1450033) (lf 900814493943660572) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 990890333708189708) (lf 6107603027) (lf 6107603027)) (node (lf 13503516619794991923246) (lf 8117459189826991996954) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12416393353) (lf 3309935) (lf 12416393353) (lf 12416393353)) (node (lf 2023615) (lf 900814494748966952) (lf 2023615) (lf 2023615)) (node (lf 8255152219) (lf 999902483382517820) (lf 8255152219) (lf 8255152219)) (node (lf 1040503) (lf 8191345257408394657840) (lf 1040503) (lf 1040503))) (node (node (lf 14966579351) (lf 1026906486611935260) (lf 14966579351) (lf 14966579351)) (node (lf 139100905971885) (lf 131954818515016) (lf 139100905971885) (lf 139100905971885)) (node (lf 105785658228184424395685918) (lf 6051225685288554807304) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9445872513900345000124) (lf 9445804944504986124382) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 9463472261) (lf 3277077) (lf 9463472261) (lf 9463472261)) (node (lf 97318121824393) (lf 774711505085333528) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535120453641) (lf 806221308240166920) (lf 44535120453641) (lf 44535120453641)) (node (lf 1621351947657871400) (lf 9445525676248111906828) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 13892968607) (lf 3457353) (lf 13892968607) (lf 13892968607)) (node (lf 132503030849681) (lf 7084387479601361141788) (lf 132503030849681) (lf 132503030849681)) (node (lf 14832804051) (lf 1112485875318915098) (lf 14832804051) (lf 14832804051)) (node (lf 9372026984762365821102) (lf 6936768495413189017636) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 837756402579759250) (lf 3375485) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953526441) (lf 7084360464600666636328) (lf 12953526441) (lf 12953526441)) (node (lf 16846119067) (lf 1112511167039520838) (lf 16846119067) (lf 16846119067)) (node (lf 8389615723) (lf 990895278289190972) (lf 8389615723) (lf 8389615723))) (node (node (lf 1297089473536032792) (lf 1035920282936459304) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 4228243487) (lf 8265006131814288850990) (lf 4228243487) (lf 4228243487)) (node (lf 6510338141) (lf 8707601867903835865096) (lf 6510338141) (lf 6510338141)) (lf 140203773386943))) (node (node (node (lf 1237127) (lf 3326241) (lf 1237127) (lf 1237127)) (node (lf 163834346553378) (lf 7084360455804573614104) (lf 163834346553378) (lf 163834346553378)) (node (lf 1925325) (lf 1112497968739041288) (lf 1925325) (lf 1925325)) (node (lf 1126030764565946594) (lf 1062926485121794060) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 10403111059) (lf 3424597) (lf 10403111059) (lf 10403111059)) (node (lf 483379) (lf 9150485866255372320796) (lf 483379) (lf 483379)) (node (lf 122609976631447) (lf 98417297195044) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007251) (lf 8707755005684329529380) (lf 2007251) (lf 2007251))) (node (node (lf 237581) (lf 756688304778575896) (lf 237581) (lf 237581)) (node (lf 1126004373065261234) (lf 1080987067146305576) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 12839492374438441811996) (lf 129750358917200) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2072701) (lf 999907975236288582) (lf 2072701) (lf 2072701))) (node (node (lf 10773348927598900822020) (lf 864790094165835828) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362592305) (lf 1135039059573309492) (lf 4362592305) (lf 4362592305)) (node (lf 15772459235) (lf 8781496930589865377800) (lf 15772459235) (lf 15772459235)) (lf 70926620958785))) (node (node (node (lf 92918464454789) (lf 3211569) (lf 92918464454789) (lf 92918464454789)) (node (lf 1062952877763625100) (lf 7895918118056491204636) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7449731143) (lf 1112473779751305228) (lf 7449731143) (lf 7449731143)) (node (lf 132507057823917) (lf 8117306067439661121562) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5838725143) (lf 3514795) (lf 5838725143) (lf 5838725143)) (node (lf 846777897163571364) (lf 810742501530304542) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16711852233) (lf 98418102501424) (lf 16711852233) (lf 16711852233)) (node (lf 8389566565) (lf 8117414165925346115632) (lf 8389566565) (lf 8389566565))) (node (node (lf 120958896808090) (lf 900803498022076440) (lf 120958896808090) (lf 120958896808090)) (node (lf 11658900736126696718364) (lf 1008905284121002036) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 9298167940976811278492) (lf 1071978769118249054) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304224768189) (lf 1071977664975962192) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 8412526040113757855906) (lf 1135012668878323776) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1153027620231151800) (lf 9150611986836148224064) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369789605) (lf 9445723832432693313544) (lf 15369789605) (lf 15369789605)) (lf 141303956250817)))) (node (node (node (node (lf 1335429) (lf 3260681) (lf 1335429) (lf 1335429)) (node (lf 26940786663433) (lf 1144052853481914492) (lf 26940786663433) (lf 26940786663433)) (node (lf 98530627489893313900199942) (lf 9298276029010826690656) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 8117306059743079727116) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552868493) (lf 3326269) (lf 112711552868493) (lf 112711552868493)) (node (lf 167130062790702) (lf 131952939335708) (lf 167130062790702) (lf 167130062790702)) (node (lf 14698586323) (lf 999897532962947084) (lf 14698586323) (lf 14698586323)) (node (lf 140203907735787) (lf 9445624763136495632410) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 50031738740763) (lf 3391859) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361316282518) (lf 1035922483570327592) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6376087579) (lf 1071960077420576828) (lf 6376087579) (lf 6376087579)) (node (lf 2089207) (lf 8707863098672456384560) (lf 2089207) (lf 2089207))) (node (node (lf 6509813789) (lf 1144000076923781148) (lf 6509813789) (lf 6509813789)) (node (lf 9298023808194401697964) (lf 1144037462198173792) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 122610245099679) (lf 693629114774667272) (lf 122610245099679) (lf 122610245099679)) (lf 2089087))) (node (node (node (lf 1155205) (lf 3162395) (lf 1155205) (lf 1155205)) (node (lf 101716705222793) (lf 8264898033328603856920) (lf 101716705222793) (lf 101716705222793)) (node (lf 1646791) (lf 806229004821676040) (lf 1646791) (lf 1646791)) (node (lf 7449976939) (lf 8191201122429109239820) (lf 7449976939) (lf 7449976939))) (node (node (lf 113261375897744) (lf 3260747) (lf 113261375897744) (lf 113261375897744)) (node (lf 106114751766673) (lf 9297996768450533867548) (lf 106114751766673) (lf 106114751766673)) (node (lf 16443482325) (lf 98416626106394) (lf 16443482325) (lf 16443482325)) (node (lf 132507192107185) (lf 8191147092427720228900) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 981886983952621714) (lf 3539325) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16711622825) (lf 9297969753449839362088) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057755) (lf 1112518863621029958) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255266875) (lf 1153024867290447932) (lf 8255266875) (lf 8255266875))) (node (node (lf 6644080675) (lf 1144006673993547816) (lf 6644080675) (lf 6644080675)) (node (lf 12953575599) (lf 8264979113515059462196) (lf 12953575599) (lf 12953575599)) (node (lf 70925010313297) (lf 7305703361494888349704) (lf 70925010313297) (lf 70925010313297)) (lf 9445881518900173848766))) (node (node (node (lf 13356032135) (lf 3260709) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577765) (lf 7822284261949826400280) (lf 130304007577765) (lf 130304007577765)) (node (lf 128657491869900) (lf 1112510063367127048) (lf 128657491869900) (lf 128657491869900)) (node (lf 200118431989860) (lf 8707854071681992327180) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 3557007379) (lf 3178845) (lf 3557007379) (lf 3557007379)) (node (lf 1532083) (lf 1080987066340999196) (lf 1532083) (lf 1532083)) (node (lf 14430150857) (lf 1112510065246175268) (lf 14430150857) (lf 14430150857)) (node (lf 2023635) (lf 999889283538616356) (lf 2023635) (lf 2023635))) (node (node (lf 6241361933) (lf 1008892084880957468) (lf 6241361933) (lf 6241361933)) (node (lf 1548349) (lf 1080989266169593896) (lf 1548349) (lf 1548349)) (node (lf 121510733455517) (lf 130849870561360) (lf 121510733455517) (lf 121510733455517)) (node (lf 70926889492573) (lf 8191345269503022563398) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 99517413499043) (lf 131953476108340) (lf 99517413499043) (lf 99517413499043)) (node (lf 4362543153) (lf 9298023806540972556346) (lf 4362543153) (lf 4362543153)) (node (lf 15772442787) (lf 8191246156226359771144) (lf 15772442787) (lf 15772442787)) (lf 141304359002353))) (node (node (node (lf 92919001391241) (lf 3326257) (lf 92919001391241) (lf 92919001391241)) (node (lf 4228259887) (lf 7084306414808068325404) (lf 4228259887) (lf 4228259887)) (node (lf 1695943) (lf 1112479277309526028) (lf 1695943) (lf 1695943)) (node (lf 139104127590605) (lf 792718202181648410) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14429659287) (lf 3309929) (lf 14429659287) (lf 14429659287)) (node (lf 1098981675319574692) (lf 1144008873956327454) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101141145) (lf 1112510066051481648) (lf 15101141145) (lf 15101141145)) (node (lf 16980582645) (lf 9445579739234849751088) (lf 16980582645) (lf 16980582645))) (node (node (lf 1302559) (lf 1026904287588679704) (lf 1302559) (lf 1302559)) (node (lf 103916399665325) (lf 864793394579767354) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332690001999) (lf 1153052358504087662) (lf 53332690001999) (lf 53332690001999)) (node (lf 141304224719085) (lf 1153043558988234832) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8412526040113757855876) (lf 131954818285640) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 581699) (lf 1080987069293789256) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 8781713103371979554824) (lf 16443547813) (lf 16443547813)) (lf 9482770506747171569856))))) (node (node (node (node (node (lf 286725) (lf 3195139) (lf 286725) (lf 286725)) (node (lf 11342766215) (lf 1117015862554853472) (lf 11342766215) (lf 11342766215)) (node (lf 13758963845) (lf 1080990367828721736) (lf 13758963845) (lf 13758963845)) (node (lf 6912794663) (lf 6936669403027247153164) (lf 6912794663) (lf 6912794663))) (node (node (lf 7379454313395251101828) (lf 3359031) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 131403519221927) (lf 8486258964412544385052) (lf 131403519221927) (lf 131403519221927)) (node (lf 1513262256791076936) (lf 891789700019830796) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8855504637150434525356) (lf 9445525683944693301274) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14429642887) (lf 3309933) (lf 14429642887) (lf 14429642887)) (node (lf 1515671) (lf 1080969474288910366) (lf 1515671) (lf 1515671)) (node (lf 1117015867253227672) (lf 1153019922709741616) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16980549845) (lf 8781541988576371720240) (lf 16980549845) (lf 16980549845))) (node (node (lf 6375858207) (lf 94568470151196) (lf 6375858207) (lf 6375858207)) (node (lf 139100906021021) (lf 1008911881190768704) (lf 139100906021021) (lf 139100906021021)) (node (lf 69825364451415) (lf 7305541231908302716936) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304224522429) (lf 8781650099156684619868) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1089541) (lf 3244301) (lf 1089541) (lf 1089541)) (node (lf 3825541157) (lf 7084252369413516525592) (lf 3825541157) (lf 3825541157)) (node (lf 1035945575865450695) (lf 1117024664419237990) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 8121016361) (lf 6936768482219049484300) (lf 8121016361) (lf 8121016361))) (node (node (lf 918828892453707908) (lf 3522881) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318524526737) (lf 6862999529118679597084) (lf 97318524526737) (lf 97318524526737)) (node (lf 981902380739747986) (lf 1062926485860220940) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 140203907735727) (lf 1153006175592775706) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 87421711769747) (lf 3375481) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362543145) (lf 6641611585233067819048) (lf 4362543145) (lf 4362543145)) (node (lf 14832853203) (lf 108857020432435) (lf 14832853203) (lf 14832853203)) (node (lf 13872528070710259515448) (lf 9445804919216218685488) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6509797401) (lf 94569275457576) (lf 6509797401) (lf 6509797401)) (node (lf 4362592315) (lf 1135043457082949752) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918371161194654) (lf 9445426594857286320136) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304358985967))) (node (node (node (lf 4764803079) (lf 3326235) (lf 4764803079) (lf 4764803079)) (node (lf 828759099802173576) (lf 783720903363379224) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 876623) (lf 806241099449761800) (lf 876623) (lf 876623)) (node (lf 876643) (lf 8117459182130410602508) (lf 876643) (lf 876643))) (node (node (lf 97316510998665) (lf 3244369) (lf 97316510998665) (lf 97316510998665)) (node (lf 8855301943827497320616) (lf 9150449837458353291292) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14967038163) (lf 1112519960179884058) (lf 14967038163) (lf 14967038163)) (node (lf 1153054011731837104) (lf 8117414159328276348964) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 6241361947) (lf 3277185) (lf 6241361947) (lf 6241361947)) (node (lf 4228341787) (lf 8412580081105698816040) (lf 4228341787) (lf 4228341787)) (node (lf 68725987057693) (lf 120958292295760) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980598971) (lf 8707863105269526151228) (lf 16980598971) (lf 16980598971))) (node (node (lf 15235080355) (lf 123156846215264) (lf 15235080355) (lf 15235080355)) (node (lf 17114325179) (lf 8486403092794760036404) (lf 17114325179) (lf 17114325179)) (node (lf 141302345490653) (lf 8781442887394336833544) (lf 141302345490653) (lf 141302345490653)) (lf 70927023841345))) (node (node (node (lf 9740205152082650513412) (lf 3244331) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130304812884133) (lf 9298167903037351002136) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832738445) (lf 1062924286836965384) (lf 14832738445) (lf 14832738445)) (node (lf 139104396091627) (lf 9445732841830971326476) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5704687645) (lf 3342685) (lf 5704687645) (lf 5704687645)) (node (lf 3825639461) (lf 9150611967044938924060) (lf 3825639461) (lf 3825639461)) (node (lf 15101255833) (lf 1153019921904435236) (lf 15101255833) (lf 15101255833)) (node (lf 1859795) (lf 8707854084876131860516) (lf 1859795) (lf 1859795))) (node (node (lf 51131384569869) (lf 702645114417414168) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860085) (lf 9298275998224501112872) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218701) (lf 999920075568562268) (lf 139103322218701) (lf 139103322218701)) (node (lf 68726792364093) (lf 8781650087062056714310) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 125905692598437) (lf 1035930178541109306) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197744817) (lf 1080973874617188416) (lf 141300197744817) (lf 141300197744817)) (node (lf 59930162520101) (lf 999873890375827464) (lf 59930162520101) (lf 59930162520101)) (lf 141304358904001)))) (node (node (node (node (lf 548871) (lf 3318163) (lf 548871) (lf 548871)) (node (lf 11745419399) (lf 1135032460087623780) (lf 11745419399) (lf 11745419399)) (node (lf 116561924391044) (lf 1144046261109768278) (lf 116561924391044) (lf 116561924391044)) (node (lf 131407143526567) (lf 8191048000041778364428) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1155085) (lf 3359035) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 810742501396086812) (lf 16040452263) (lf 16040452263)) (node (lf 1513262256791076936) (lf 76973800554508) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1957999) (lf 8707709964190497603610) (lf 1957999) (lf 1957999))) (node (node (lf 204809) (lf 3244399) (lf 204809) (lf 204809)) (node (lf 1466519) (lf 810742502201393192) (lf 1466519) (lf 1466519)) (node (lf 1794139) (lf 103366106153020) (lf 1794139) (lf 1794139)) (node (lf 16443416757) (lf 1062946276331094064) (lf 16443416757) (lf 16443416757))) (node (node (lf 12819095707) (lf 900805697045331996) (lf 12819095707) (lf 12819095707)) (node (lf 139101174472877) (lf 1144019870012129344) (lf 139101174472877) (lf 139101174472877)) (node (lf 105784551419033653416149022) (lf 8707493781512778776584) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139104127525053) (lf 9445804943405474496604) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 106501) (lf 3178773) (lf 106501) (lf 106501)) (node (lf 3825541129) (lf 8412417942723020161048) (lf 3825541129) (lf 3825541129)) (node (lf 1035945575865442438) (lf 98415686901772) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 6778593321) (lf 8191147079233580695564) (lf 6778593321) (lf 6778593321))) (node (node (lf 13892837521) (lf 3227975) (lf 13892837521) (lf 13892837521)) (node (lf 132503030849705) (lf 1080962877084827676) (lf 132503030849705) (lf 132503030849705)) (node (lf 1531287651155091538) (lf 1153019920293822476) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 9372026984762366017742) (lf 9445723842328297963546) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 102815008776339) (lf 3473785) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416622761) (lf 8486285992607378423848) (lf 12416622761) (lf 12416622761)) (node (lf 16846151899) (lf 990900781685899334) (lf 16846151899) (lf 16846151899)) (node (lf 1153058410315284664) (lf 8707755018878469062716) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1297089471254331416) (lf 900812294115098664) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 4228341807) (lf 1080962878292787246) (lf 4228341807) (lf 4228341807)) (node (lf 1843297) (lf 738665111048454152) (lf 1843297) (lf 1843297)) (lf 141304358756543))) (node (node (node (lf 10134560903) (lf 3244321) (lf 10134560903) (lf 10134560903)) (node (lf 163831125229602) (lf 1008900884732313624) (lf 163831125229602) (lf 163831125229602)) (node (lf 1486246157188972610) (lf 891787497708085256) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 16846266603) (lf 9445624755439914237964) (lf 16846266603) (lf 16846266603))) (node (node (lf 221203) (lf 3342675) (lf 221203) (lf 221203)) (node (lf 8855301943827363070096) (lf 8412616103305648078876) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14967038103) (lf 891811143516471332) (lf 14967038103) (lf 14967038103)) (node (lf 2023669) (lf 891802891542118436) (lf 2023669) (lf 2023669))) (node (node (lf 33537051025421) (lf 11543904323) (lf 33537051025421) (lf 33537051025421)) (node (lf 138001528627387) (lf 1080980470076440616) (lf 138001528627387) (lf 138001528627387)) (node (lf 105181121531399715726983196) (lf 135804584968272) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 16846250171) (lf 9445795918614033694780) (lf 16846250171) (lf 16846250171))) (node (node (lf 10773132748219717271556) (lf 139649520631934) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 9371810785588751483038) (lf 9298167918430513791028) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6913040483) (lf 8117414143935113560072) (lf 6913040483) (lf 6913040483)) (lf 70926889590881))) (node (node (node (lf 92918464454791) (lf 3359023) (lf 92918464454791) (lf 92918464454791)) (node (lf 1062952877965025444) (lf 774706007795548188) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6376005711) (lf 1071931486091722760) (lf 6376005711) (lf 6376005711)) (node (lf 139104127639725) (lf 6936714446720102334490) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10182981059645553180690) (lf 3293535) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 103916265447589) (lf 1144046257217454108) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101239497) (lf 891811144321777712) (lf 15101239497) (lf 15101239497)) (node (lf 8389599349) (lf 9445795905419894161444) (lf 8389599349) (lf 8389599349))) (node (node (lf 121508719730829) (lf 810731505474502680) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311901) (lf 131953073684526) (lf 68723839311901) (lf 68723839311901)) (node (lf 9298167940976811344076) (lf 1112519964609069148) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 114852675792886373586534460) (lf 9445804931310846591046) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 125906229502117) (lf 1008911879311720512) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197695665) (lf 9298167925027583557696) (lf 141300197695665) (lf 141300197695665)) (node (lf 64328745918501) (lf 8191345235418162102280) (lf 64328745918501) (lf 64328745918501)) (lf 141304224686305)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178761) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1384489) (lf 139654084034686) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 1117024664016584800) (lf 1630279) (lf 1630279)) (node (lf 1108016365720846502) (lf 6936714439023520940044) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 147336437276676) (lf 3195197) (lf 147336437276676) (lf 147336437276676)) (node (lf 35737416622121) (lf 1008900885000749084) (lf 35737416622121) (lf 35737416622121)) (node (lf 6107619411) (lf 990868891822161932) (lf 6107619411) (lf 6107619411)) (node (lf 13503584176538449985582) (lf 8191246166121964421146) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 101165338640520) (lf 3342703) (lf 101165338640520) (lf 101165338640520)) (node (lf 1368215) (lf 954857690277511208) (lf 1368215) (lf 1368215)) (node (lf 6241869851) (lf 1112511166368432188) (lf 6241869851) (lf 6241869851)) (node (lf 974951) (lf 8707854091473201627184) (lf 974951) (lf 974951))) (node (node (lf 14966841503) (lf 1035913685866692636) (lf 14966841503) (lf 14966841503)) (node (lf 139100905971869) (lf 131956429127776) (lf 139100905971869) (lf 139100905971869)) (node (lf 140202833862875) (lf 6493947543058389352456) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445872513899808129212) (lf 9445804952201567518828) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11074084997) (lf 3293461) (lf 11074084997) (lf 11074084997)) (node (lf 101716705222821) (lf 6420223625954293252120) (lf 101716705222821) (lf 101716705222821)) (node (lf 4899528713) (lf 630578722608611336) (lf 4899528713) (lf 4899528713)) (node (lf 1621361843396739112) (lf 7305757406889440149516) (lf 1621361843396739112) (lf 1621361843396739112))) (node (node (lf 95668115996806) (lf 3162443) (lf 95668115996806) (lf 95668115996806)) (node (lf 106114751766697) (lf 7822257242551085383708) (lf 106114751766697) (lf 106114751766697)) (node (lf 1810645) (lf 846775146571595802) (lf 1810645) (lf 1810645)) (node (lf 9372026984762097385646) (lf 7305703376888051138596) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 981871590655615122) (lf 3391869) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953526425) (lf 8264952085320225423400) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956933029675162) (lf 1062958370958917683) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615707) (lf 999902477678149692) (lf 8389615707) (lf 8389615707))) (node (node (lf 1335331) (lf 131952670801960) (lf 1335331) (lf 1335331)) (node (lf 8523341871) (lf 1080973873409228846) (lf 8523341871) (lf 8523341871)) (node (lf 70925010329681) (lf 8781388844198808289288) (lf 70925010329681) (lf 70925010329681)) (lf 9445881521099734106334))) (node (node (node (lf 1368199) (lf 3178789) (lf 1368199) (lf 1368199)) (node (lf 1342130966965370914) (lf 8412526029114077249560) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1794255) (lf 98415418146824) (lf 1794255) (lf 1794255)) (node (lf 1941613) (lf 1071933684510752780) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 3490133) (lf 14161207443) (lf 14161207443)) (node (lf 417827) (lf 8265096193911231774748) (lf 417827) (lf 417827)) (node (lf 118211661586583) (lf 90167940087844) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007219) (lf 8781541981979301953572) (lf 2007219) (lf 2007219))) (node (node (lf 499741) (lf 94568201084952) (lf 499741) (lf 499741)) (node (lf 9224227824150620029082) (lf 9150593959243499175976) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890978005) (lf 135805524607056) (lf 123709890978005) (lf 123709890978005)) (node (lf 70926889607261) (lf 1062958370958999622) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 10773348927599102173188) (lf 900818891184865332) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 4362575921) (lf 1144046258828066868) (lf 4362575921) (lf 4362575921)) (node (lf 15369789603) (lf 9445579717244617195528) (lf 15369789603) (lf 15369789603)) (lf 14167680482238421270592))) (node (node (node (lf 110510650499205) (lf 3244337) (lf 110510650499205) (lf 110510650499205)) (node (lf 8707709976289488437388) (lf 8264852999531353325596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449862223) (lf 738667308125552652) (lf 7449862223) (lf 7449862223)) (node (lf 139104396091597) (lf 8707601877799440515098) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 84023517438318590189256710) (lf 3162467) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424759972) (lf 864785697058848798) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295834777) (lf 96765009854512) (lf 14295834777) (lf 14295834777)) (node (lf 8389566549) (lf 8191201142220318539824) (lf 8389566549) (lf 8389566549))) (node (node (lf 990895282651873420) (lf 954846693550620696) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115557187765) (lf 131953476337716) (lf 106115557187765) (lf 106115557187765)) (node (lf 9298154428528259072156) (lf 1153043562411065438) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 139105067180253) (lf 1153042459476590672) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8412490009117514285188) (lf 1144019868133081152) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1153027620231151792) (lf 1117024661869101120) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16443613413) (lf 8707863076682223829000) (lf 16443613413) (lf 16443613413)) (lf 141303419248833)))) (node (node (node (node (lf 1204359) (lf 3293449) (lf 1204359) (lf 1204359)) (node (lf 3288670247) (lf 6198808653873847435288) (lf 3288670247) (lf 3288670247)) (node (lf 98531217785703672605851654) (lf 9372063005305799114848) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121016421) (lf 8191093036038052151308) (lf 8121016421) (lf 8121016421))) (node (node (lf 774704907479523460) (lf 3350935) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1369129474381430824) (lf 1116987276057837596) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14295916691) (lf 999876091076919308) (lf 14295916691) (lf 14295916691)) (node (lf 132507192090799) (lf 990876586591518746) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10404224882845128286226) (lf 3424627) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1515577) (lf 131952939434024) (lf 1515577) (lf 1515577)) (node (lf 6107586587) (lf 1153024867290284083) (lf 6107586587) (lf 6107586587)) (node (lf 2023655) (lf 8781650074967428808752) (lf 2023655) (lf 2023655))) (node (node (lf 4362330137) (lf 94568604368926) (lf 4362330137) (lf 4362330137)) (node (lf 9298023808194401697948) (lf 131956831780966) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 140202699612319) (lf 8117261021547782684680) (lf 140202699612319) (lf 140202699612319)) (lf 70927023726687))) (node (node (node (lf 1351813) (lf 3195163) (lf 1351813) (lf 1351813)) (node (lf 6789194545579406164104) (lf 1080956279746527256) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13490512009) (lf 693629117391912968) (lf 13490512009) (lf 13490512009)) (node (lf 893035) (lf 8707709956493916209164) (lf 893035) (lf 893035))) (node (node (lf 113261375897734) (lf 3293515) (lf 113261375897734) (lf 113261375897734)) (node (lf 132503030833297) (lf 7822284264148849655836) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761367) (lf 84670381948954) (lf 1761367) (lf 1761367)) (node (lf 141303419363505) (lf 8707655926492527198244) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1286173) (lf 3359103) (lf 1286173) (lf 1286173)) (node (lf 16711622809) (lf 7084387486198430908456) (lf 16711622809) (lf 16711622809)) (node (lf 68725718605909) (lf 1071965574978715718) (lf 68725718605909) (lf 68725718605909)) (node (lf 8255135803) (lf 8191345264005464424508) (lf 8255135803) (lf 8255135803))) (node (node (lf 319523) (lf 98967590404148) (lf 319523) (lf 319523)) (node (lf 12953575583) (lf 1080966177230372916) (lf 12953575583) (lf 12953575583)) (node (lf 6510321745) (lf 792708306576998408) (lf 6510321745) (lf 6510321745)) (lf 9408965512754617893054))) (node (node (node (lf 1122313) (lf 3309861) (lf 1122313) (lf 1122313)) (node (lf 103915728511117) (lf 8265006119719660945432) (lf 103915728511117) (lf 103915728511117)) (node (lf 1810637) (lf 999897532694511624) (lf 1810637) (lf 1810637)) (node (lf 200119438647402) (lf 8781641047976964751372) (lf 200119438647402) (lf 200119438647402))) (node (node (lf 5704687635) (lf 3195229) (lf 5704687635) (lf 5704687635)) (node (lf 1466531) (lf 9150593952646429409308) (lf 1466531) (lf 1466531)) (node (lf 16711868629) (lf 999897534573559844) (lf 16711868629) (lf 16711868629)) (node (lf 2023603) (lf 1062939679261327396) (lf 2023603) (lf 2023603))) (node (node (lf 6241624093) (lf 837768491234181172) (lf 6241624093) (lf 6241624093)) (node (lf 35738222026805) (lf 1080990365681238056) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053766813) (lf 135805658841168) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889492541) (lf 8707854103567829532742) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 125905692565667) (lf 1116991673299042356) (lf 125905692565667) (lf 125905692565667)) (node (lf 8657575985) (lf 1080987068354265146) (lf 8657575985) (lf 8657575985)) (node (lf 1053968771944571042) (lf 8707754990291166740488) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 141304359002305))) (node (node (node (lf 110511187435657) (lf 3375413) (lf 110511187435657) (lf 110511187435657)) (node (lf 7449485359) (lf 7379454319987958022172) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 806241099718197260) (lf 16040845519) (lf 16040845519)) (node (lf 139104127590573) (lf 8117360110635189665818) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671546515) (lf 3178861) (lf 10671546515) (lf 10671546515)) (node (lf 93696104730989123072213014) (lf 8264925058224903012382) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711950489) (lf 999897535378866224) (lf 16711950489) (lf 16711950489)) (node (lf 16712114405) (lf 891809488611885104) (lf 16712114405) (lf 16712114405))) (node (node (lf 2080595991) (lf 131951597060120) (lf 2080595991) (lf 2080595991)) (node (lf 103916399665309) (lf 1008908582655885370) (lf 103916399665309) (lf 103916399665309)) (node (lf 69825498701911) (lf 5682227753418909384712) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224719069) (lf 1071986461069115472) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3154452519) (lf 131955623592020) (lf 3154452519) (lf 3154452519)) (node (lf 680003) (lf 9150593976835685220424) (lf 680003) (lf 680003)) (node (lf 1099008066820260004) (lf 9445795890026731372552) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 9482770506746634698944))))) (node (node (node (node (node (lf 548869) (lf 3227907) (lf 548869) (lf 548869)) (node (lf 15503532199) (lf 1135030261064368224) (lf 15503532199) (lf 15503532199)) (node (lf 15369674953) (lf 1117024662405972040) (lf 15369674953) (lf 15369674953)) (node (lf 61029808365639) (lf 7305604284502109274124) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 7379454317793297612932) (lf 3408183) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12819243183) (lf 1080956280014962716) (lf 12819243183) (lf 12819243183)) (node (lf 1513262256791076936) (lf 1112497969007476748) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 9298240007368015970476) (lf 7305757414586021543962) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7895918115861830975622) (lf 3342701) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023609) (lf 1080973872335487006) (lf 2023609) (lf 2023609)) (node (lf 1117010369560772760) (lf 891816092325429308) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16980549813) (lf 9445624775231123537968) (lf 16980549813) (lf 16980549813))) (node (node (lf 10551960982613777399830) (lf 810733704497758236) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115557138589) (lf 131954281644096) (lf 106115557138589) (lf 106115557138589)) (node (lf 69825364451359) (lf 630578719991365640) (lf 69825364451359) (lf 69825364451359)) (node (lf 139104664527069) (lf 9445732885811436437596) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 872488965) (lf 3260685) (lf 872488965) (lf 872488965)) (node (lf 2751766537) (lf 7379400274593406222360) (lf 2751766537) (lf 2751766537)) (node (lf 963883583378350214) (lf 1135043461646352504) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 6912811049) (lf 7305703363693911605260) (lf 6912811049) (lf 6912811049))) (node (node (lf 10671497351) (lf 3547567) (lf 10671497351) (lf 10671497351)) (node (lf 132503030849709) (lf 7084360458003596869660) (lf 132503030849709) (lf 132503030849709)) (node (lf 1744981) (lf 1112518859728715788) (lf 1744981) (lf 1744981)) (node (lf 140203773485287) (lf 8191345245313766752282) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 102815008792731) (lf 3408249) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543129) (lf 7379481348182792060968) (lf 4362543129) (lf 4362543129)) (node (lf 16846135515) (lf 108863664291910) (lf 16846135515) (lf 16846135515)) (node (lf 17249018101) (lf 891816085681651772) (lf 17249018101) (lf 17249018101))) (node (node (lf 6510092317) (lf 810740301567524904) (lf 6510092317) (lf 6510092317)) (node (lf 4362592303) (lf 1144050656337707128) (lf 4362592303) (lf 4362592303)) (node (lf 9371954918371161129118) (lf 6493992579054663139336) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304358985951))) (node (node (node (lf 4764917767) (lf 3440927) (lf 4764917767) (lf 4764917767)) (node (lf 828759099802157192) (lf 810742501127651352) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 745539) (lf 1112485874110955528) (lf 745539) (lf 745539)) (node (lf 1007723) (lf 8191246158425383026700) (lf 1007723) (lf 1007723))) (node (node (lf 96766755176584) (lf 3260753) (lf 96766755176584) (lf 96766755176584)) (node (lf 8855234388183685070992) (lf 9298023790048298139676) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14430134471) (lf 806241101328810020) (lf 14430134471) (lf 14430134471)) (node (lf 140753663541424) (lf 8191201135623248773156) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1946378253) (lf 3309953) (lf 1946378253) (lf 1946378253)) (node (lf 8254873627) (lf 1080969474959999016) (lf 8254873627) (lf 8254873627)) (node (lf 68725718556701) (lf 120954265763920) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114816747) (lf 8781650081564498575420) (lf 17114816747) (lf 17114816747))) (node (node (lf 1017911383462019235) (lf 16107536528) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12819226783) (lf 8412724202890844700724) (lf 12819226783) (lf 12819226783)) (node (lf 17248821471) (lf 9445525674049088651272) (lf 17248821471) (lf 17248821471)) (lf 70927023808609))) (node (node (node (lf 79791760605869319544422404) (lf 3260715) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130303739076749) (lf 1080989265095852056) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906480269) (lf 1112518859460280328) (lf 15906480269) (lf 15906480269)) (node (lf 132507057873069) (lf 8781713105571002810380) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5704687621) (lf 3162463) (lf 5704687621) (lf 5704687621)) (node (lf 4094074917) (lf 9150620974244193681436) (lf 4094074917) (lf 4094074917)) (node (lf 16711868617) (lf 846775148047990832) (lf 16711868617) (lf 16711868617)) (node (lf 1859763) (lf 8781641061171104284708) (lf 1859763) (lf 1859763))) (node (node (lf 103914386186381) (lf 711652313672171544) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860061) (lf 9372080988917983051816) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890863261) (lf 999920071542030428) (lf 123709890863261) (lf 123709890863261)) (node (lf 114852675792889672658419772) (lf 9445732873716808532038) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 125906229469349) (lf 131953878761530) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557171377) (lf 8412724209487914467392) (lf 106115557171377) (lf 106115557171377)) (node (lf 7852630117) (lf 1062924286098538504) (lf 7852630117) (lf 7852630117)) (lf 141304358772929)))) (node (node (node (node (lf 286739) (lf 3326211) (lf 286739) (lf 286739)) (node (lf 15503581351) (lf 131956831551590) (lf 15503581351) (lf 15503581351)) (node (lf 125358017413252) (lf 1080989269927690336) (lf 125358017413252) (lf 125358017413252)) (node (lf 127008828350631) (lf 8707556834106585333772) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 147336437276676) (lf 3440955) (lf 147336437276676) (lf 147336437276676)) (node (lf 16040583343) (lf 837764099160358940) (lf 16040583343) (lf 16040583343)) (node (lf 184724396580936) (lf 135799081926668) (lf 184724396580936) (lf 184724396580936)) (node (lf 69826438291503) (lf 9445579727140221845530) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 466969) (lf 3260783) (lf 466969) (lf 466969)) (node (lf 1564839) (lf 837764099965665320) (lf 1564839) (lf 1564839)) (node (lf 6376104027) (lf 103362079621180) (lf 6376104027) (lf 6376104027)) (node (lf 9298276040562678857908) (lf 1071953475720052784) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14966579355) (lf 954848892573876252) (lf 14966579355) (lf 14966579355)) (node (lf 139101174472861) (lf 954873083708735560) (lf 139101174472861) (lf 139101174472861)) (node (lf 105785658228184424664186910) (lf 8781280757807751200776) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 9445872513900345131228) (lf 8781713150650979549278) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2483134469) (lf 3195157) (lf 2483134469) (lf 2483134469)) (node (lf 97318121824421) (lf 9150287705672744402968) (lf 97318121824421) (lf 97318121824421)) (node (lf 1646665) (lf 98418102820912) (lf 1646665) (lf 1646665)) (node (lf 8120770601) (lf 8707655913298387664908) (lf 8120770601) (lf 8120770601))) (node (node (lf 13892968593) (lf 3293511) (lf 13892968593) (lf 13892968593)) (node (lf 106114751783057) (lf 9150395794262824747036) (lf 106114751783057) (lf 106114751783057)) (node (lf 14832804051) (lf 806234503587856410) (lf 14832804051) (lf 14832804051)) (node (lf 9372026984762366017710) (lf 8781713113267584204826) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 120407194820755) (lf 3187075) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416622745) (lf 1080959579355201576) (lf 12416622745) (lf 12416622745)) (node (lf 14967070875) (lf 1112510067527876678) (lf 14967070875) (lf 14967070875)) (node (lf 2056315) (lf 8781541995173441486908) (lf 2056315) (lf 2056315))) (node (node (lf 1297089473536049180) (lf 1008898685172187176) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 4228341791) (lf 1080966176827719726) (lf 4228341791) (lf 4228341791)) (node (lf 53332690051153) (lf 8117306057544056471560) (lf 53332690051153) (lf 53332690051153)) (lf 140204578824415))) (node (node (node (lf 11208302727) (lf 3277089) (lf 11208302727) (lf 11208302727)) (node (lf 163834346455074) (lf 131952939302936) (lf 163834346455074) (lf 163834346455074)) (node (lf 1695949) (lf 891811141637423112) (lf 1695949) (lf 1695949)) (node (lf 16040943843) (lf 990868890010124300) (lf 16040943843) (lf 16040943843))) (node (node (lf 679955) (lf 3375445) (lf 679955) (lf 679955)) (node (lf 1466419) (lf 8486403079600620503068) (lf 1466419) (lf 1466419)) (node (lf 14430036119) (lf 1112497970618089508) (lf 14430036119) (lf 14430036119)) (node (lf 2056437) (lf 8117459195324550135844) (lf 2056437) (lf 2056437))) (node (node (lf 51129237069837) (lf 102264245608506) (lf 51129237069837) (lf 51129237069837)) (node (lf 138001394393243) (lf 9298113868637915480104) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839492374438441861148) (lf 129749620490291) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16846119099) (lf 9445804925813288452156) (lf 16846119099) (lf 16846119099))) (node (node (lf 10773348927599102173218) (lf 131953073455150) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1581121) (lf 1080989266974900276) (lf 1581121) (lf 1581121)) (node (lf 106993846205060452603936802) (lf 8191201120230085984264) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 70926889590849))) (node (node (node (lf 110510650499207) (lf 3440943) (lf 110510650499207) (lf 110510650499207)) (node (lf 1062946280693858444) (lf 6641539521041959993372) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449747535) (lf 1153019920025387016) (lf 7449747535) (lf 7449747535)) (node (lf 139104396091621) (lf 7305649328194964455450) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10182981059645553131524) (lf 3318163) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 134702591025317) (lf 9372062967922403770396) (lf 134702591025317) (lf 134702591025317)) (node (lf 16711950549) (lf 891809491229130800) (lf 16711950549) (lf 16711950549)) (node (lf 8121131109) (lf 7305757426680649449520) (lf 8121131109) (lf 8121131109))) (node (node (lf 103364630364300) (lf 837753103238774808) (lf 103364630364300) (lf 103364630364300)) (node (lf 11658630518499585720348) (lf 837768498280611892) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 8265136760400524181660) (lf 1153042462899437660) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304224768237) (lf 999920069864292432) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 125906229436549) (lf 131954281414720) (lf 125906229436549) (lf 125906229436549)) (node (lf 869299194305118384) (lf 9371954901322555981888) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906676963) (lf 8707854069482969071624) (lf 15906676963) (lf 15906676963)) (lf 141304224686273)))) (node (node (node (node (lf 1106053) (lf 3211529) (lf 1106053) (lf 1106053)) (node (lf 26940786663461) (lf 1135043455203901560) (lf 26940786663461) (lf 26940786663461)) (node (lf 56630687899719) (lf 1135039062526099552) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108012517094375590) (lf 7305649320498383061004) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 95117487743109) (lf 3277117) (lf 95117487743109) (lf 95117487743109)) (node (lf 1369129474381430824) (lf 1026915283510263836) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 102157552558725185994768402) (lf 1112510063635562508) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13503584176538181550126) (lf 8707755000186771390490) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1269787) (lf 3482023) (lf 1269787) (lf 1269787)) (node (lf 2023591) (lf 1008900885806055464) (lf 2023591) (lf 2023591)) (node (lf 6376087635) (lf 1062952878165819452) (lf 6376087635) (lf 6376087635)) (node (lf 974935) (lf 8781641067768174051376) (lf 974935) (lf 974935))) (node (node (lf 999903581552459926) (lf 131951865495580) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139100905906333) (lf 1117015864433901664) (lf 139100905906333) (lf 139100905906333)) (node (lf 140202833862863) (lf 6936669400828223897608) (lf 140202833862863) (lf 140202833862863)) (lf 9335178535360133824700))) (node (node (node (lf 1122437) (lf 3326229) (lf 1122437) (lf 1122437)) (node (lf 97318121808009) (lf 6641584554839210524696) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436416009) (lf 1112466082901360648) (lf 5436416009) (lf 5436416009)) (node (lf 1621361843262521384) (lf 846753701128798220) (lf 1621361843262521384) (lf 1621361843262521384))) (node (node (lf 113260302041222) (lf 3195211) (lf 113260302041222) (lf 113260302041222)) (node (lf 97318390276241) (lf 8264979100320919928860) (lf 97318390276241) (lf 97318390276241)) (node (lf 16443482325) (lf 891811142845382682) (lf 16443482325) (lf 16443482325)) (node (lf 9372022478413690945710) (lf 792723699739787300) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 981886983952629915) (lf 3416479) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16711688377) (lf 8412526037910170271784) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 1062958375723958342) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 1062952873400860732) (lf 8389615675) (lf 8389615675))) (node (node (lf 2617548835) (lf 1116985076229275688) (lf 2617548835) (lf 2617548835)) (node (lf 8523341855) (lf 1080990366083891246) (lf 8523341855) (lf 8523341855)) (node (lf 6510338129) (lf 9445471630853560107016) (lf 6510338129) (lf 6510338129)) (lf 9445881521099734106302))) (node (node (node (lf 1630343) (lf 3195173) (lf 1630343) (lf 1630343)) (node (lf 103915728511141) (lf 9150395792063801491480) (lf 103915728511141) (lf 103915728511141)) (node (lf 1925327) (lf 135798813491208) (lf 1925327) (lf 1925327)) (node (lf 68726792478821) (lf 1152998479011381260) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 14161240211) (lf 3359063) (lf 14161240211) (lf 14161240211)) (node (lf 417811) (lf 8412724189696705167388) (lf 417811) (lf 417811)) (node (lf 9076798001593970114710) (lf 135800692539428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056439) (lf 9445624768634053771300) (lf 2056439) (lf 2056439))) (node (node (lf 761885) (lf 1008889885857701912) (lf 761885) (lf 761885)) (node (lf 1126003273486450842) (lf 9298167911833444024360) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103322218715) (lf 130849266335795) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727732019293) (lf 1071965570347958342) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 95119098552483) (lf 1008905282241953844) (lf 95119098552483) (lf 95119098552483)) (node (lf 70922862567473) (lf 8265006138411358617658) (lf 70922862567473) (lf 70922862567473)) (node (lf 15772475619) (lf 891787498379329544) (lf 15772475619) (lf 15772475619)) (lf 14167680482238152835136))) (node (node (node (lf 110511187370117) (lf 3260721) (lf 110511187370117) (lf 110511187370117)) (node (lf 1433647) (lf 6641584557038233780252) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 806234502648332300) (lf 14966972615) (lf 14966972615)) (node (lf 139104396091565) (lf 8781388854094412939290) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671562903) (lf 3539303) (lf 10671562903) (lf 10671562903)) (node (lf 1098981675520925874) (lf 1008900885134966814) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16711852185) (lf 135801497845808) (lf 16711852185) (lf 16711852185)) (node (lf 8389566517) (lf 8707709976285125509168) (lf 8389566517) (lf 8389566517))) (node (node (lf 990895282651873420) (lf 963853892805378072) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115557187741) (lf 1135006073687605300) (lf 106115557187741) (lf 106115557187741)) (node (lf 9298167940976408625308) (lf 1071986465699643500) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 139105067180221) (lf 1062971565098647632) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8412526037914533249156) (lf 1008916277358231624) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1153027620231119024) (lf 1135039060378615872) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 134706081079461) (lf 8781650052977196253192) (lf 134706081079461) (lf 134706081079461)) (lf 9482770506747171700960)))) (node (node (node (node (lf 1335431) (lf 3326217) (lf 1335431) (lf 1335431)) (node (lf 2751782921) (lf 774704908015468568) (lf 2751782921) (lf 2751782921)) (node (lf 127007486189767) (lf 9372081019704308629600) (lf 127007486189767) (lf 127007486189767)) (node (lf 6913040457) (lf 8707601870102859120652) (lf 6913040457) (lf 6913040457))) (node (node (lf 918820095555379332) (lf 3375425) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 167130062790696) (lf 1135001674567352348) (lf 167130062790696) (lf 167130062790696)) (node (lf 14698602707) (lf 1112511163147206668) (lf 14698602707) (lf 14698602707)) (node (lf 140203907735783) (lf 999883785980477466) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10404368998033204142098) (lf 3506547) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4362543157) (lf 1116987276863143976) (lf 4362543157) (lf 4362543157)) (node (lf 8255135771) (lf 1153024870713393212) (lf 8255135771) (lf 8255135771)) (node (lf 2023639) (lf 9445732861622180626480) (lf 2023639) (lf 2023639))) (node (node (lf 6509813785) (lf 963857191340261406) (lf 6509813785) (lf 6509813785)) (node (lf 9298023808194401632412) (lf 136355549380728) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 140202699579551) (lf 8191047997842755108872) (lf 140202699579551) (lf 140202699579551)) (lf 115457138711704186634747998))) (node (node (node (lf 1105927) (lf 3244315) (lf 1105927) (lf 1105927)) (node (lf 828759099802173604) (lf 9150341748868272947224) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 13490512009) (lf 1112473779482869768) (lf 13490512009) (lf 13490512009)) (node (lf 7449960547) (lf 8781496932788888633356) (lf 7449960547) (lf 7449960547))) (node (node (lf 9731940489) (lf 3342667) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607913) (lf 8265006121918684200988) (lf 132504104607913) (lf 132504104607913)) (node (lf 52232641470535) (lf 135800021450778) (lf 52232641470535) (lf 52232641470535)) (node (lf 141303419347121) (lf 8781442902787499622436) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 237595) (lf 3383707) (lf 237595) (lf 237595)) (node (lf 9150449853405299277976) (lf 8412553059507934543912) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 68725718605853) (lf 1112519963132674118) (lf 68725718605853) (lf 68725718605853)) (node (lf 17114833147) (lf 8707854098070271393852) (lf 17114833147) (lf 17114833147))) (node (node (lf 811043) (lf 102266125287482) (lf 811043) (lf 811043)) (node (lf 17114341567) (lf 7822284277342989189172) (lf 17114341567) (lf 17114341567)) (node (lf 8657838173) (lf 8117360100739585015816) (lf 8657838173) (lf 8657838173)) (lf 2105473))) (node (node (node (lf 40134926082057) (lf 3326245) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304812916909) (lf 1080969473886257176) (lf 130304812916909) (lf 130304812916909)) (node (lf 1941709) (lf 1112511162878771208) (lf 1941709) (lf 1941709)) (node (lf 1639378441399517284) (lf 9445723834631716569100) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 3557007385) (lf 3244381) (lf 3557007385) (lf 3557007385)) (node (lf 1466515) (lf 9298167905236374257692) (lf 1466515) (lf 1466515)) (node (lf 14430150809) (lf 1062947929356861476) (lf 14430150809) (lf 14430150809)) (node (lf 2056419) (lf 1071946878650286116) (lf 2056419) (lf 2056419))) (node (node (lf 4093878285) (lf 131954817695811) (lf 4093878285) (lf 4093878285)) (node (lf 35738222026781) (lf 1117024660258488360) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890928845) (lf 140749501890640) (lf 123709890928845) (lf 123709890928845)) (node (lf 70926889361469) (lf 8781641079862801956934) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 125906229436579) (lf 1135006071808557108) (lf 125906229436579) (lf 125906229436579)) (node (lf 96718788228421268288241712) (lf 9298167921729048674362) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1876069) (lf 8781541966586139164680) (lf 1876069) (lf 1876069)) (lf 141304358969585))) (node (node (node (lf 110512261177481) (lf 3391797) (lf 110512261177481) (lf 110512261177481)) (node (lf 7449600047) (lf 7822176177757792567324) (lf 7449600047) (lf 7449600047)) (node (lf 1827023) (lf 846775145632071692) (lf 1827023) (lf 1827023)) (node (lf 130307497500845) (lf 8191147086930162090010) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14429642899) (lf 3195245) (lf 14429642899) (lf 14429642899)) (node (lf 1515699) (lf 7084360459103108497438) (lf 1515699) (lf 1515699)) (node (lf 16711753881) (lf 1112511165563125808) (lf 16711753881) (lf 16711753881)) (node (lf 16712114389) (lf 8117459201921619902512) (lf 16712114389) (lf 16712114389))) (node (node (lf 4228112411) (lf 1116976280136253464) (lf 4228112411) (lf 4228112411)) (node (lf 139100906021045) (lf 131953878990906) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690001951) (lf 6051162634893771505672) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224719037) (lf 1153051255569743952) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3154436131) (lf 1008923973939626070) (lf 3154436131) (lf 3154436131)) (node (lf 811075) (lf 9298167929425630068808) (lf 811075) (lf 811075)) (node (lf 1892455) (lf 9445804897225986129928) (lf 1892455) (lf 1892455)) (lf 9482770504547611443392))))))
set_option maxRecDepth 524288 in
private def p46462 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43ae29190dc829b3cb414984691c9243a4498887305360a7c13b8215017a007400b801f00963774013822101223b4c41488ef113243ac09e8165029a3d743cc8e96a1d70dcc170827103e143a6724882321c9439e79683d708da3d8c2d690e30b863d72872c1590125438e79681631e5a438c72484690886153c47188e111ba23bc488893110f2231c425829b053e123c13b80bb017e377402f81b2a1c7110c0b28feca1c32e2c04c89f2a1bf111432e8f62a1bb169c5f490dba10e1b1286cc0270121435e24790d5853e434e84d88c8a1a3170c2d350cf888a429a866c71f0e3616aa865c5ad043e15ca864c451089e431e38f871b0b41430618586e70c2942ae0478821104624bc498883b102e047c0048064843f4304855845d0b7a087c23690c58b823e1a861c14720c943062de821f08d611742e08f60a163009c032421f843e42c42de845d08c211ac23784430b5a11442278f5f1c8a1ea42d3817b031e3a4c854c14121524252420c911108142fe0498821217b24bc41d90bb8686048285cc6bd0d6542de26585a0a16b015c21350b38f52169a858d0ab043d1dfe01b80868ee71dcc3bf86e8a15f014421e8428a15b088c7fd50ab889e015c21d88faa1532084497883b20c9429e18e8090843f117c10f4d698eca05945dac65d1f62024a583c65d127f4234471486d85be0b7401146eb811e0c767d8865c843f11ac236848308de11142de845d08c216b42278f831cb23e146b48d651eb610ec02b84270852131c267860b0c2242945838fa5043e1af434f80c71e2600dc18e8087042a1bac84a882911de241443c865d053e1d4c1e787fa8dd7114c22887e90e561c9c18d86e907861d4218ec4df2106054c140c5df2121087e22e8d651ad23e146b384610f7e114c22786b3176a1e943d586e906361bac39384b9063a301c285872502260cd419c8925018e37b45f28b49127e0a4c1d3821f10da0a02583c28b01560a3c35080c706362c1c089819f14c1429605c86a113f53fe6013822b1ff1428e08481a9010e428610a829ea13f1d4c32e509d90021a943fd509b91de21e284cc8cb11ca121c221854aa12f119c0525095805a054c04750938b7a123a848c02d012a423e7d8865aa11b23bc482508b88c202922d4c03d082116962d484550b49422622b84590b45421e351869b08b540ae38d83c520551ee638d87b8a10b0e0c3a28790a10700dc2208410a1030cec12242f785b20cbc17b435185b60d4283fc1b91f5d22fe45f844ca0fb024483dc48720f320ac44e88ca86a30f0c1a85077812241d6412907380ca41c64918818a0df24c447f506d877e1f941fb506b89ca16aa834c15b1cf90d261698348927b24fc49e506786220fda832c0cd023d418e45488fca0c311046e3505f9042023a82ec8e7125e2302452c8a5114e24ea440c92b1101223649f888ca0b7081c30b505986220452814c7192051415e26585a2a0ab12bc37450538e0619bc3c750518dc21e4a827c719067640a2826c3c90d61412e187830104891cb638c833b0e59401638c872c91070bf480288469023204444150498e361cfc3da48d1926e2342823c153208b04fc0ab8e0aa0870b641c4832b0e0e0bda820c71d205924a64958928a07f1c0c3c942fb85b20bea81ec2d906560bda81dc67303ed40e60d688231262212a81bc7070f2540d619590338e1a40c616c82f692331c6438083310e59204e40989190d9540be18183010f6e1b7c30a502d8ba2185a450c8a110ff24dc43f502b8e961ee2442c813110a0bf2814c6fb0e59409e371831aa04b1cfc37450238e160be2810c39702ed0bd616c82f485f30b6417c501f8c7a197246bc93f11ad407639f87b684270704109501b922220ca3ccc52902690bce16c82f28f2b1e643678794a03329ec59983631679405e3818797202b1b7c2fe501385b60d42808c7050f2d0fe638e820b0bb218521fac3f906020fd27dbc00d0002143c0b2844d012a3edc45a500f86020c3c1214c2797ea309c3e28c28a01b0ce4122500b87da0f9418d48fb8996109a406c80d11f54026133846700720282803c333048a0fc618783f09f4300ec7d0486f85020bf4437900592562222801c03b08c20282800c25901413ffe16f80fd1f4d091e10386188483090418182469ffb083c2e886149ff700bc7fcc0911fef0a647fac823126221ca7f9c0b7017202140418103078e0ce47d34fd3886a3f4a7f8c92f10c13fbe11582989fdb024c2a78feb904e3fa648888e09fcf089c0e84fe58c923f8c00d81c70c2e17e435684130d021d24382849b0dd13f8e10582090d613f8638186e89fbf00ac11380649fbb20344344fdb8c92116a42ec8ef10b93f6629586e89faf24c44314fd58a5e116a7d7c02f1f5e02427e9c04500c93f46321827d049d3f3e19c823e9f9b0cd41fb4fcb926e246a454c92f11513f260328fc790ae3f1649888169f8718f432d4fc185d63efe17e887d127e22127dec23701093eee08681ac9f7321847dbc92f10413ed640a8fb3925e20ea7d8c90511de20a27d7c1d11f5b209442cc92310b13eae2f4865a898712442614fa988fa1ad27d3c71d040e0c6a7d2c48101793e8e0ec81e900453e86230840e9f3f30943108b5e9f3b187c6034f9b840e18527ccc09902f1303e607861d18253e5e18f835d07bd078e0eb81e30045) (q (ReplayFast.packedGroup 6 0x148c1498469106643b41fa83d502aa119423490f902d204d4561801d08b61a7405e50f99a8211a474d91070176116c328835706862dec04c8ab2906711a4237846d21fa43e429184651eda17141ea85730ada04f40b484a71d320434066802901d620c44198923122221d4426881b053606cc13b8483017a00fc03150cb8136432c8869134a1c710dc871515f8eba1d7c7ae51359eaa1d947a8510d8136432c8af829308d2110c1ea815921ca20a4410882311de24bc49888791076212c14d8277226a4434881817b031e45742de90bb1d25457e72487651c8944d610f8823226a24c40bd884b22bb0f540d75135a196087c415889d1196123c4118931109620a4477887908d20f540d9829b053e09dc02f80bd009644d28acc443019a0d0c0915157803e02f28a8c4dd0ff5432e234845d219644347aa8e4321ca0f5441488ef10f20a6c14f827722a202e402591558456375a8a8ce4321ca20a4477844522a14436234846d1c8e3d8c1ea90e5105223bc43c829b053e09dc8aa80b9009644328aac44508da391c872882911de4546482865b0bbe0a4c0639149806e110420750cb88ba026c3a9829308d2148c8658f551c861d7487283d51eb220a42e288ef0ae621e414d827722a211a4063804b2291432e22e829308d211bc0aa91591c923da41ea90e5104624c44259157018e432c8aa85c122b705ec0d751579c92026c3a9804b22ad456622e809b0eba456c865c15508de148c04d875308d245641ea90e51052208c477893110f2212c14d8277219602ea8adc09b0eba11bc22e8753052611a4063804b22ae45662918e4d1c96171487691470ae5455e1ea81550a4611a48728829104623bc498887910960a6c13b80bd219705ec0c781af02de432a8aad0ed07ea454e13889c0a2a3451c05d514f853606bc13b817b017945368a58f5708ea3d4a8a5c46f08da3d928a4c0bd228f063c0b751458d4a09c45c3514384fa0a6a8a0c2e1227f0434014913d819a03a289dd0df1d253f167e288fea2731ecc2d351378da21b7c3cb5135888a36146ee8d691bb144ce3d486b2a263157422d512b8df61e5a894c74506a522564988894a24f0cd41f751258b62153a88fcff111f944361158ddaa17b09dc1e7829a8137026c793815501364494886911f02f60f542228f531eaa197447f8903217a24c44888e911096225c0d581af06e216cc1a08f5108ca05a429481390032027c086912aa23f0f5404d9125225211a42228f550cba23fc481911f126224447488873112e0a6c14f837306e209dc10a822105c20d0405d80bd1d9a007400b801f026602640f8510d81364434793512382863a42886c155013644347935119801e3f42886d125088a449c0bd818f07aa448c88c910d1d2d448e04d8445217a448a897c7ef07e944b62538550a25702fc6eb512787aa026c2348445224e448c47f890312622444439889705360dc413b8341017a0074748852f027544a623490fd1bad449e222911f22454496892815502a638d2892c09b1c86026c2228093105223bc48291238cba3d52890c911112d447e4818911112e44761a18370a23722744154bb5896a15ba04dc09b02f611b45da8f2b1e5a063c74384450cba23f4497883b222704fc86fc44320c943462de854e976b11b42348bb521be0f5447f8905126223bc4398829053609dc8688ddb009602e405f90e51c8d43465da846d2226437a5dad0d117694456488884e976b026c0bd818f07aa2ed488c81432229446623484451d2e366432e804b017e23fc05c893104ee445e439829aa22b0f542348445217a19746ee804b017e02e4883c277220e0a6c888c861125e21c25dac09b02f62ed40ac81431c0d2ed622291111c0e2ed474b5111888a110c85e865d2152392285ec443217a23f2885c93111b9434604d818f02f6111422191130cba3a5c1ea814321e221cc498883d20c9026e237809b08da11a422290d11e563cc47968f2f0cba43b44818f291222238422185bd21d3055c2a750e384560192868c46f013611b42348445088643a487e90d11bba43e432e91111bb1434623683d521a2442c86f50d1a1a211141ea90e322261972871cf5d0b7a438a889c3d52215438e8718f5ca22316f40ae910f92063fa42a750d187aa11bc04d90e9052611a422284650a46443c7b68f6b07ea197447f893110e60a6c13b80bd003a116c32890d11a821ecc843835317b204ec1a18e9aa21f11a41ea844521ee1ea47b4910d8cba442e47f893110e643c2884c5c70b4d441e222827706860942882c5230b4d43a6149846907aa43a44988873053609dc881c0bb220302f487fc04b018d43a622288ff0cba43a287ccddb1bbe3784876c5230f5243b287bc52321db17142d3409ba1da111404d865d1206244447088ff12621efc149846921ee43f46e483f521f143f602580bf016d43e6439829308d2110c1eb829b04ee02ec05e80bf003a170487c8dd921f705742a750f98b8211b46ed87bf08d243ae2e190eaa1ef111404d865d11fe24c487ac8c30b8243ce21b848ea1e308ac14f50eb88ca2e1404c8abf0f3243ac0a18e94a1db111404d865d11fe24c4439846921da012c87380bca1df009c86750ed8526031c05d90e784ee05361ee829a81373cb41eb8469029a439c2368f630f7e0a4c1fa85c121c627b45c28f5d0136) (ReplayFast.packedGroup 6 0x11147bd8f770eba0c748a3517788d60a4c234852307aa42fc8a2ce5321ca20a44778879053609dc881817b031e42ec75050bf87aa11ac22290bf02f6063c883875d0cba240c482891111de225c41490e51c1244760a1911ca20f395c85d8ea4a17f0f54149847308d611a422291030b4e09dc85f875d0cba23fc4989116a17f0fd48a28f808fb7026c239847108d60a4c23487db1eee3df487683d502f6063c75081432176394c23291770ea6437c41d892f1126447285dc143088642fa3edc09b220e42ec222865d1206244444b88ff126221cc425847108d61f6c0aa83d508d20dc41b982e1231205ec14d81ab04ee455c0868de4a3130f5487e8de505360a7c13b8215044202ec05e8edb003a005c00f81f101321e641a18e9e8fb7111432e89031222225c47f893110e6212c239846b08d246243ed90ed02f6063c87bc15507aa11a414d827722ae0dc40d58343021a366a3edc3d508d20a6c13b91571bd21f6c0bd818f1d46050c57c47dba1ee02ec3ed87dd17d22c165828b870336026456150bb888a441c32e890511de20a404d90bb228f11c423590e51ca142ee04d8445220e197448288ef1052451c47e892f107611ac234844321da05ec0c790e51c12050c85d518ba1ca38240a190dea28f11cc23590e51ca9441e8a3875301364624235847108ca462c1ea8d4d1a9611cc7bc8469231e05ec81685291d3e441c8ab8af91bc9463e235847108ca0f54234844521fa379401d822b053e21cc25a8931082623fc8c6c5df0cb5462e09e81430ae614a474f518988ca461e2919122a28f026c22e875308e611c4235829308d2110c8a38f791ca2352c6a683d521ca20a44778879053609dc881817b205a14a48548e9ea28f0a4c23485230ae645dc72a829308d20f54872882911de21e414d8277228e440a8c2c9111035460e3d786e8a2e7152c2bdd10b1185026e04d857b1e4e3cb48b98f2908da3cac23485bd08c200ec0ab88dd1262230c84984371b9243f405f818f230305cc04f48dd888a110c47f88dd0cb6152c8bfc5df22fb129c209482b91fe24c4461409b8af63cb404d91731e521d6c7988f2708da3cac2e3857b1e4e45cc149882aa17b1ff485e86b2a2f709dc14d482b9c6a3ca47968445088616f40ad8093105220ac477889d120a232c472865b091e152c2ef842f094e16a413a917982f22a528b9c57b1e4e11b4795846f1e5e026c3a9846922e6170c2328523052615cc8bb8f3107ea0f742e08b85013227b28bbd0ed032a45928b9c57b1e4e11b479585c30af63c9c2368f2b08de3cbc04d8753052645c48b9517588ba40b28b9cf311e4e0a4c1fa83dd0b8209c45c2517188d243b40ca845d22c945be075916b902e20be498882e80d701ac0008068a2d30c441f7515f853e44ee40c892310e940b6816856ca26b12ec2599160a24712d42b6510d87961ee2865c827222a06ca816c4bb0966458a74dc7fd0fee0cdc1f74831924620c257dc0cd024520ce101829086a70b6c1a9457b81361d4c86588331eaa44d43ae8f591d3611943a9857b22d205ec1ea846922463a4488391571bae2be608690df14e706ac2c0c83b125e21222bdc46522d211a47a983d51a56110c8918e91030240b405d80bd00a615ec2d6910c8af711942c080990ae629d4292857b09ae29ca2c0caf515ee2be42c087e515f540b68838e909d373d642e284650a4615cc1ea81691d2204f42b684a708d23a6c816817b21be20ec497887110920a6c0d58277021a455c6eb502d82d23a44066813d21fa375c086802901d620c4491887522853a6e7ac85c508ca148c2b9816908d23d5c876817b032a3a6a419c09b08da20cc8168f5b0eca3d8a816c09b1066432c234902d02f6063c89d8f5d1d2e0f542de815d220e45748ab88511bba23bc43c90f0a27711a43b28e9307aa050c88391571bb208ac14f8873126220f489d5157809602fc05c502d813620cc8af90cb08d243f48ab902d1eba37741ea822b221310dc14f90d3212540b623784690eca3d7c7b087a9205a3a4c2979108a05b0f542378f5f0f5234bc2349107017a01542e380170b4e169422c86b7205a103c26d8412a2af11a48af846f08a2455c7b490f91ed5455e228846f08d21d947af8f6121f31ea48844833a1961194236809b0ea620cc7b1875d1ece455c0bd90f922d545b60258033017e021287cc3d508da050c86f883b125e21c4424829f03560854084810d21f2376a8abc46d0eba3d9c232875322ae45ae74a916982d214a48b3c5c90ae5455e2369156a2b3232c429c89d10a5455e0a1846921fa376c1ea844508860334086802922b2248c41880e905c20d9417381231da220ec01c892f11fa21c432d829b053e177c13b821522ae07da8acc83f22b120ce23790cb01361d4c221883302f606540c78e9b0eba3a5c2e08143221b45744258931107a42ea74dc465052611a488691651d360f540a190df107624bc4388849053e06ac10a8109021a43e46f051658a4617143d4856d0b421c7c24c84dd096e1fec1f782ff22c7116c8b0c6510c9e1ba2886ce9907aa050c86f883b125e21c4424829f03560854084810d1bbe43e60258033017e0202419c5232196119404d8753106605a4875c5c30ae520ce04d8753219620cc3ae85c105261efc1fa83d708da11a474b9107017602f400e90ea9067))) (q (ReplayFast.packedGroup 6 0x1d4c32e88fd125e20ec86f481981a2119404d847108d6159c79a87db031e3a240c9819502f611cc79c8f371a2234341498469088a459479d83dd21be20ec421892f11de23f4434865b0bbe2be46e5804b006602fc8ab80a104ee0a34136831b0472093c04081b5065e07da3edc0d1013611ac2b384731e723cdc2388f3508d2111422187db1e66206429788630cba240c48888e10a9e16b42df85a70f523cea431c47108d63cd440c852f08d211cc79c875b21f23cea430d10f0cb92066235846921fa372c22284431d12206432e88fd11fe240c4978931122220ec40b887311c2153c43081a121e12186235846921fa372c221811f0006225a40cc46b1d1211a487e8dcb0886218443180bd002e08ac21a829f10e621d42308931124620f446e88191fa601ac001819f023d218e2228277053621cc43a89311246218c40c824f000a225e1158fd290c311cc2358f3908e23cd43ad8f3b0f521d4c2348d111a1a0f3c4308341112e09dc05e83cd00aa014c18d85c70e561fea44bc46b08d243f46e58045045610d414c887310ea118401d89311246237440c81a900d121862358e8908d243f46e58897017a005c022844508862184090883b108624bc47788fd102a21a432d825104a6177c14a800500ca10bc7d04861808a1114221819d03422184091883b108624bc477881510d209441298295000a0182430c045088a110c007800304a6218449788fd102a236c32d80630a96177c2178905894e104244bc44504ee0944430892f10e23fba3edc46b08d211cc79c84711e6a0a4c29190ed08ca3cec1fa83dd0b862c12068c09b08d6159c71b8153013611ac2b38e371e6e11cc79c8d0b08e23cd46878293088a110c0498829104223bc49789051076197432d86f30fb605ec0c78e89023e04840688737112e3ccc0ba875b1e761ea41388aa10f3e250449b85e110f1225e2228093105223bc482865d0ea6208c498884b1a22343414984690a4645c479d83dd035e16b48ba487992361b2a3edc4451e6e241432d85df10d221e41498469220609dc14c8271042a093c0da81b91d8607d400b8035018e02da2b3c09b08e211ac23484450886159c3ed90bb1ede3ddc3b2815d07aa197447f8903126224444258873112e23841b98551217e05ec8a350bf87aa43f48788de4a177026c23590bb0ace1f6c8c7818f1d420f547b8815d068611ac23490bf22ae462a8c7c46b07aa3dc40ae8293231e14bc8c883f50f2a3dfc3af90e1a1c22b1a8c8c46b08e63df423490f8a31f11ac750834307aa05742358ea108d243f48c5cde704561114221829f10e624c441e886322f7048c0078252a17f111413b829b10e63f5c12850bb8fb6159c04d90bf08d6063c85d90f78286057474e50bba17e063c0bd83d508d6111422190f70cba23fc48189311222212c44b88e106e242ec8bd8550a3130d0c6cd517b87aa0dcc8a3c0e3035543de1ea84430eca3a7485d8121107624bc438846905360a7c13b822b22ae378a85fc15507aa11cc2358445217e14bc8a390f70cba23fc4818931122221cc44b8371068204ec00e917b1f49451e1ea8469088a3dcc3b2865d11fe240c498891110e6225c14d837104ee0d048a2c0bd220f007409d50bf88d243f41ea846b088a42fc87bc46921fa11ac3b28de3008a0f541158435053e21d4491881921bb043403450bf8cba23fc4818931122221cc44b837107aa0d0c8788d9aa1770d0c74e50b3803e07d23edc567013611c423584450fb63dbc7288d691eed1f6e04d846b07aa0a4c2349145013611ac2b384450fb605ec0c790b30eca197447e8905125e23bc41d8829231542ce72790bb1d391f6e04d846b0ace0f5414982710fb6171c1fa879517161d743b28f748fb70a4c23584730fb611a48818271051e43dc1ea90dd02ea14bc85990bea1ef05640ae8e4ea1bb2a445368a9507de067c19a8a1e8fb711147b98d691ca9159e04d847108d611a422287db0b5a159c87b91071ef63ddc3ae83d70cba23fc48189311222212c439889721ba05ec0aa81aea20f170c3ed50f78b921f6a2b3c5ad08d60a4c23483d50ace394c0ac90f721c9159e23584730b5a451c2e283d50a460a4c23484450ace05ec0c791070eba197447f8905126223bc425882921ca45748bbc1431c11159e1fa910302aa45dc1388b8715221a742b3845aa2ef3e04362875d158615a45fb514788e211ac14984691ca205641ea914721ef20a441188ef126221e4425829b035e09dc816c17b22051f6e04d87db22ee0a4c1fa847108d611a4222902d1ef63ddc3ae83d70cba23f447f8903125e24c4488883b10e6225c86e817b02aa11c4239846b1ef211a41b890f70a52437c74f50f7868235346a5846506863a7c0b48ac7027215bc22d80d70e0a458286ec29b04ee02f400e90dd027a050c3cc8e9ea1bb0dc41b982e1231140b68bb829307ea43741ea846b08e63df4291846508d2110c582817b031e3a840a1902d0ea60d0c1b881211f66224a816c46b08e63df46aa8d5108ca11a48164b058b4e2c14354845aa1bb148c8bb846505260fd4234844507aa463c32e88ff120624c4488884b10e6225c86d817b031e11ac87b50db852645ec582c5a70176437486d8b04a31f1194239846b08d21d4c3ae8d611f02357c8165177a2ee463a18ec75d063a43928c7c47108d6) (q (ReplayFast.packedGroup 6 0x4956005841ca4a71e043405251805e06e404a924f9f723f42819c32d206549361309002a49700f42fc8412a49348d4205524790021ffc39f87bca48b0f143a587bca487174430a513988e644e2920c27705313f9e2ef8fe6a47f1d4c2a8523d8c9248ee35d8684a473210422652378c9a192c91ac4b109721ba2919c515024548c6287854aa45f446c047522d900e20fc08e522b899e041a914c45f0bea1a243828412a44f1afc34492258e0a1e4a911c8a910294886344856b0825487e01c82590139487624e80d8a43710f40288082a43310ec7d052178f52168290ad08d1015484e06692118296047a1aac74f06a9040607e81010045483e3a9865ea37b00ec23291bca41b085414c520b8eb61982904c01d0105481e0dc824ea40b17a43194fd588fa3f52901c47d1e69480620691ff8e1217f28fec4a7236147ee01881d522fe03ba8fcc051004547de8c6840ea3eb1d6c32e51f3881a020c8f8c4df084d47be2658424901f18f40dc880f117d47b631e8888a3d720e447e51e9917e21ac407824f007e09dc05a51dfa3be093a8f3c83923cb236c2a551e3894e10328f0d1af0101477e43588bea3bb118401d809e926b11fc23d8f351e4e143c49a51db88f6015c13b80bca3b3145409051d782c247560168094a3a719748e8c44b0a9d473e2f985fb0dd1125e25484bf019e125a8e6c6fd0ba217f28d4c00f03a145367d98515229a047a8d1cfb30a2a048c8a6c0111071452e28a8afaa273180c20e5129806a08dc04050ed804e023a875c63d1071429628d90a8a05f0a2c05d4ff388f2109a7f2c43500c5229645287689f3b11ec02b80bc9f2f1d2c1e2835295f33cdc04682710c7a25645478a6d023620e24a3c27113092516119823b063524de23d8057016d24d61fd8838926311547f2492f89024292495c04b1fe521ee36b887a924711ac8d4492188d6468a045c46b0115247e2408af8923b11f489c49178e3640ba47dc47711f5182638a860889871c5c26147258e221c923d1c7130f451e7e389879e8f431c4c3d0441987f6106220ec3fb0839244630e8f9c85d70b44175441b87f6106a484c3a51f2d23e616d912891eb234c8a648f388fe43aa469c46b2295229e23e90ec9123229c44848b7925622da17ec92b05f9227649588d2901f2274407489b913a226a435c89d10d5217e44e885e908b22744224837913a20da444c93111112016498880490af24c442b48d591e62352459c917116521e649b887891df24dc49a48e791de251a44cc8ef11312366488894481eb248c07a48079246201a466c92311f122b649188ac8b9f24bc2e74839925e20e2401c92f100522f64978908917724bc47346cb92421b2a45cc91f0d9522de48e86ca8b9f23d42e7452191b2148224bc8cd092d113645d844c916b22e42264889916e1132443c8bd089920e645a844c85fb222417e4809910e0bf207ac83901e900564048014900b201400a480f901e0052405c80b0029201e40380149007200c00a51cb806e103a82dc71d20b5407638d901c9ffb1c747fe42478e3a091a3dac71b0f690d6616d835886af0b6c1ab47bd8e361ef23dbc71b0f6d1eee38d87ba81b30b7c06c46178e3a185a30dc71d0c35184e38e86129f371c747cd46158e3a185230cc71d0c31071e16e81c689af1c7c26b519989024662860c6dd218123ae48888eaa39300f422e84bb238f17ec20951c588f2116a8cac52723292ed622e8bb4a0af11dc82b51c38506084a8e0c2830635244e4778912a37f11748dec4b5082546ee2ef91b98c7a42428dbc79d0d2946d6240828b0d6146ce01b845d096a46c6220840ca35f0134027831aa35b177c33051a9804e46a28d5c063103f227440f51a98116469e46191a59046023a8d1c4310911022e21984888113022400b808aa3431d048cfc7030f21467622e84b5007a10328cdc7650a9d3f2e02290b083f7171c3ff41f385fa1b2c7e58886803707ec00d81f2a333015414680b8a32f062418d51958a4a1ba28c9c0d722c546460058060a29b453423884731ef1463e49f865ea2ef05648bb518b84a246167ee884291170bf4453888aa2571ff489587fe907b24c441e484fa30a213a8b8c33307dd45a61ee89f2a1d714bc0c790ea9c0b45a470281451c7145a60a0815b1d154596115806aa28f205c411c9311045443e0f28240a20700f420750f1804e225a875c13521b7007405b50bf8e921ee285dc7650cb942ae013822b1fdf02447fa829e96cf009c8554b6596ca2d5c3e38b66960b00141274af98f560a3c359491b866a45a408a48dd87aa23721aac2db07860d5247fc3bd07de0c140cb48e182b2050c0ae8e0a90c31114221876510c123761a189e090f71b7c32886170d6d21a62df854e90c70b6c1aa481987aa0a6a3edc3d706e1159e44e887a8933009c068c093104624c440b889681371264374406981a2026c235856708e63cdc2388f3508d2111403481571e661f6c3a9865d11fe24c44398819031e04fc744481988ca148c79c829321da3cec1fa83dd0b86436a3edc13d08d611c479a852308ca43aa034c0d1013611ac2b384711e6a1f6c0bd818f103201a241dc22b00c101a62358e8900d2372c05f803308c24602034c045086a04341158069102e24c441e90de9033159c04d846b08e23cd43ed818f1d1205ec79b84451032) (ReplayFast.packedGroup 6 0x5a48ee803b08c2029479384551b9600a40868045090202b40578799026e03245518ec30442018440b882f01d6129c20985750ade1c0c33e85c921092a8e79c8ef108724a6c13e86c31545480e21c8a1f1d1205a48ee803b08c2029479383fb08aa031412c8dcb1d860114514c1b9021a00a421c803b08c212d495a8bb5081a104c40b84fb0bbe215c4028a2901ba074a50fcf27143e4aca71bd2031e712be6456883e943f00a408680451c6e3bc450f8ec315f24ad621c803b08c212d4206842f044e019a71bc045021a00a441d8af9819a205c41e92db08fe3cd250fc439126b00ec230892d8182400246ac20b0bb2071a459c4750d2510e657c847b082a38dc49a802f03922354025805d1a1a34440a992ef1e6605e495a808f104e10fc47d8fe9084e3cd428785b324624b9c2a784ab1d124bd479b82750eb62a5454984e509c610e450f8a9d1166043c496872495f338dc0a98af8a5ef170c2b652f38a1a20e296bc50d0a95478e8f19230a56b24d40dc8e37126a00bc46a804b018602e404a8fb925ad2be671b8935005e344468688d515f24bcc01b92ef25ee4c3c04788271fd220a4846911b104205e479992f5256a3cda97ac03708be472c20685ef246e4bd491a52b59de23c9c32a806925694c3e02580c3016e02140c4818d12894bce977847f1e6a3ccc2d9850f089e235401b91fd0a96239488d92f2a61b044c088831a95f33a240b78af8a5fb148c23185c30ade12dc25792ce95f34bf497b80cd11aa3434688803725de3ccc57c845f081a47f48f28f35261348dc92d51e58a2a4b6c2d98fb323c92be671b92fd126a00bc04a8af910414bf671b847f25ca3cd297dc18121514bce84a8e36a52f1c0c2fe4935a5fa2354761804b1c6e054c98489351e66425447d88271e6a3fa42d9850f0a96129c97d493591aa4bf423d93091d8638dc0a9802d252e4bec22e92f30966472c414908d12694c2e23a8838a613235421f92fca52f4bf471b8e890282033498488d5009642544108fb325b64a5a984c43f11a94c1e14380b4a38302dc8e080b8a60b129437452fda5fa3b0a981c28d051e0c6a980c821115220a47ee913900163f4297fc193032a0c6a8e0c3c723814bf679388d525de4bdc93a8fbd1de201a479981791c6e235493a9095104e3fa4414908d223620847de92b59e6e38dc0ad83fb04e246e431e8a9b256a20e432e86c91e6a14ec2e38a94926b34346888409239e14cc49a845aa5f749d479b8e3725f346ec2d44fbd806a012c0618fbc95f33ecc28a8e3702b62354025914b24260d040bd80b701863bc40348af8a46316cc91852f78882235297ac53308b54bce0478e36a5e309dc05c52efa3662352974c47f08b54b060c6845b02723f9e3a6835289a7134c25249358c7217e48c68f3691ab24d471b8dcb004e3f9c0ad808f104e44544108fb311aa4b04793805711f63cd497492ef021a4bb2977c05708f624d471b8dcb004e3f9c0ad808f10523f7449b80bd018e06e496b52ed82f6063c0d685b31e694ba69748e88a58338dc013815b144f023c4129071254d24d67618e371b96009c7f3815b011e209483892c11fce38dc6e5802702b6023c41088d524ea3cdc49a88271fd2445451384351e4e23ec2148f350b66143c2a584a70b524bb40bd8fbaa5db24dc05e80c705163ff2513ce37004e056c047882124ea3cdc49a882520e214dc94f80451e4e23ec2138f350b6604340bc8a2709ca2b2a975c1df00454b0601f805725823c9a974c5150302484a49ac46912693f9e71b81531b9623547998e37004e117425a919d08163b0c876882910ba3f9a973ce3725cb060485252e38692224436552e1821a43b4412907125bf089c03552dd8602065a96dc1810a36047a96cc5c90ad94b360a992cca4c7054c931929ea5af09dc1458f3925ab190c12752d380a6015418d52b58b6611c4287854f0cae22fa49ac481256a24d2951c45f2551465e0c6919691ab4a8c21d8f269173235445c52d184b6006a967d29108b54a8e9518dcaa59b009c9318045253d4a8e71b81531c6e009c0478e37085e009c02292a2a59718e422d52c98b0206b2963d1cf23954b1600f81f6a587056c8dc52c1886a4a7a95fc05b06354af606680eaa5770f0c1a952b9898a129295bc63b0cb54ad631d8f38a56746cc6e552b18c923f52957c57502724ab61e188f8a55704344b252a98bf248ea953c2271fa54a964119094a5472094950d071253f0434031529d8b6215221a3c345068e07ca94dc46704ce00e405252998c92471294bc8fb1e694a56111907ea52711cc3018418a5231934947c64b0dd14a36343845b0ea64a2e2868550a5131c2c17d52878c86436488d88bea50b4654374864d08b54a0e326927aa5031924240927aa4ff18a4544527d911223a293dc45f08b549e63218888a4ef4104358527588be440a939c02103e9440e2fc9102a4e30884937d0d9228e42c2936c00b1f5d49ae22f85ef0bea101c8ca85750cd2116a7f3c1b91fcd49a629886e8a4cf118c34092658f0e465422d5261878223e28d5d26121e1430e0bd90c2916346ac4585263a28e023a91dc64904b648ea930d14721b1497e01e85f9237d20d67ee8834a4bb120487e525b881e103422d85ef0bea126c29686e8a43700dc90d52598882020a92bc693121624347eb88ad1fa2)))) (q (q (ReplayFast.packedGroup 6 0x4d29c0c4590d094dfe294856ea6fb11642b7537b80a6402a9bcc5c5242d4a7e014929ea6ef4dd483c935ca6eb009c9b9c15b011d4dc69998486a6df14a409c521788fa485a9b6c14f0a2a152a08ccfd7104618f44448093012204640028252a51f1a2c3428741251d4dae22c8680a6d309dc05d53679186121a9b2c64d26c7192c9a2c4bb20a94ca68a688c09c2b145441c88c0901f033428a880e925b385401d93291b923bbc014892d1d82089c9ac93611e594ca670a93291b724d146e8936184c24d7e0609002a68b092401d863d125a36a42f49344a6bb16f424353598c7a17a49a8c65b1a22217e42f8906a66b00ac95389212667207c4655329885e4d42968cf4b1e9a3d1479f87a908fa148c2d052a98f52169270ac42f04924cd4012803d25a238946c18e15037238d41139329255238f2968d2d11b9211ac99952d1a6823b0411381b91f5e17a49685335a66a10bc9ac5263804e498a9acc24926b2389471a8d831c7a11ac0228029253e468440a8e3f1152192435d841d26b717fc8da535984924b446e4935788d63cca9aac7810ad94b46013934101223cb4777882502a60434838883100c601ac0048215044e03a476082e10bf24b429a9d0951046230c4905351a54209229a7c5f904b6104c9a6d2370d094d2e45688c4a4ef192435d828b0902466493b8684a5530114235848911822314454907122724a9c71f92a91c294d262bd8552a68f11fc2d15335885e4cd29a2c65b105624829a1c8c909113ec632d8fb101214d060138921267f41e4048533d92424cee4619339a0de3f0a99bc51511114cd612493350492054c84a93332372208c23585df118646fc8498f28a66b38d46c192a18052011449092a111894cce79984891c6a360c4628045254b00a49504f3389123b0e95288c29a1b17142b94439806602fc04f4249849210e4686846526653a2632486b29a2306e40e84d0d887200ec124813d211647746868d11027e055c7448f33096a14a45da857508263b0c2e487030cfa02b48428136a667055c7995331844e4ca2997c1d10016019290fc0c1243d4cb6217840ca6571d4c3445329805617a495393279f8e0742992c5df1f4149e62399278a6474704990c193016d4c7e2e886e8a63b0884519531b8a5a14ac97751eb8c7a47ac32d5319903e22fa45ac8ad11694c5e2678426a62b16b42855313a1fa0f1c8ab531188f2458a976c63d049d4ab609c92ad02694b9e21f892b88f60144214892b084d4b06028843f11f54ad6007824ea3fb1ae41fa51f388ca05a404f51e78eb616fc2a94fe7862a0a427f2c4cb0c2a10b279cd2c10f313cd60668f27837220125dbcbb701d53bc62b9856f0e0a1d043744bb78012018a50fc5230996170c21686a70b411d2e06692da878b1d2c1e287b6849310e46868d1108c200ec50f8f33049247f402580bf013e02840b98dcb1e6a3f942208fa1010a020c0f28339176e12048cc930f047d2ede21c80bf0076012c042808306723e8423080a103ca177c793847107f616cc2878f39048e479c7788fe71e6e19cc11f8603040609f45db4fe7a56e24fc9184fe5809610f423d91f29b9711fc0c790fc9a1f0314514c26101410926124805708f6372c0868a1f1e6610e401d84611452103421388fb09be136479a85b3145625e4526c099149928a621d8248909f213c0d642499b9610e401d84611e4e28a4124840d094e04340148a1f1e6610e42308d0d1a22468479c8d0f1fce3cd47f29230a56714cc29892ee9fcb011446f90711fc93f9e7ea86510c9e48d2687c045021a00a474480cd01d6406c40d8fe49107118406088829a1720dc45f4883831e14bc05b80bb08b600741438fe70275092679382492565125e4418186849310bc0148f27008a4a7c40d9115102a22a440b910b103e0fec0868a1f1e6610e401d84611a1a342c6878d1104924bb48178ef1256a3cd4238850f0b66106c20e8497035a06cc260818507ba0f6c79d86050c0220249738f370c921ae422d85330a624bbc2098681094e1d4c2a652ef8bde17d437452e78b66143c918854f09561d5c43c52b5887240bc77888151152205c8378f270a5e3f5431c86491e6e01a48fa841b1e7612f43d485aaa05f03048174249885e00a494f881d2136205c41e882f021a287c79984391a16343c7448173019a14548a591dd023e03ac0748805018205f425584a91de209240de81bf068e08ac18f8296a5673ce48d0c045005210d48d052038ba6194491a4a299e4e372c50f8f33240628a28f3c439018202841308f370c76479a935cfe90899480e2408f39085e011401491a1a53e38de40a88a9227128a621c8461007610342538045005210d494f8817102a442c4549231227238da50fc43908c200ec55191b3143e10e401d84611a1a34445148e8902d214a4761c45b096a2ed420684130aea172493591a09453372c5148ef11e4e04340148a1f019a011421c803b08c2343468884b5107610342098817102a10bc41e88a925b644e479a8f390b86148c8ba845b0e061d0433491610f22131490b4a299e4e372c02283fb087200ec23092031d1205a429480a504b228a476152039e4e372c022810d00520fec21c803b08c2033406090011d8606e440288172569287e21c803b08c2287c551c4b50876103250fd1b324063bc421c8a1f1d12) (q (ReplayFast.packedGroup 6 0x2efe0aa83d915792ad6382870711ba01dc3c387030f162ad259ad07b011d037e06f8bbe94a7294c5124ab58ad21594a0d840b082610bc012803b156a2b060a981551c792ad656085ad156a2952560cf371bce3b7408682e714412ad646188cb1046214c0478e3d1b1a0f6452dc10d036529562d6848e94a7294c0728a5a91bb1594382870311b928b602b847b084d25ee19a83f291bb13ec20540778f0e1c0c3be86fb284e25ec46e8dfd145a1e1c3be80770ad2509c3c58f4d0e061bec0aa89939332264c3158982922f00cc04f48dd80ee15944bd94270f161e1c3be87070e0a1c0c37d86cf11ba39a448b8109012220948388b35008a3dac50fc43b081523762b2856911b9245e0128a5691bb3d340aa88dd01823c8c1fa83d5158a2b043158a7a91bb23744c989871306072c776407792f60424a13878b0f0e1df47a687070e0a1c0c36780771bfa287c48b8e6908ca055446e8ab51dda00a4173898713a650a44eb8169034220b47588fb3019a50c248bc7870efa01dc6fe8f7f0e061c14383878b1e9a509c4bd8109143e1b54366802702b20254412882720e2445459a803f008a3dac49b847b02f603dc05c81ad035616dc1ea8f911e46148c26591c1051610b448b85a0945f005c9624a1f9bfa04247a68a551cd2009c0ac8095104e445450f85230a523e447588181145d287e7a68e6902b237f40138095104a41c441188c308ba3dfc7348dfd143e10bc2054a1f804e018c01f80451ed611ec22d848908f611b42378f91143e3e525e3c42f09112cd60318aab885e508a52acdfd1e9a2aac1ea8a54955703045554ab5866a41641f94aab9efe3d340aa84651e460fd45558eed003602642b78abf0a4616dc7c84aab85ce08845994a2f835a16dc7bf407792f61c143818a2f00ee295a46ec8dd1e99295e22e8412945f1c143819422945b01f49f580c30d9127660bd8fa492f7509c3c587870efa3d3438387030df625ec0aa89d915562abc3158a7693b31e2c3c3877d1e9a1c14383897b02aa509c38186fb0d9e27646fe810d143a28b43158a2e93bb0aec1fa49d99e9a0b9c776803503ee00844ec852902724aec09a49d99e9a3ac41ab8343156a038c511497b8f0e1df44bd94270f161c1c38186fb0ea615a48e48eed1e9a00c417389d913b929560608f2293bb04f47a68373113220a40478e690132291c5b8810d07ea03146fe49d99e9a0b9c4ec81a9166a2f2c3158bc693b328dc52b862b14a9263e01081f692f7509c3c587870efa3d3438387030df61b3c4bd8e6908ca50ac4ec497ba84e1e2c3c3877d1e9a1c1c38287030ea6057c016898f012a15a4414889912f637f44ee837305ce3bb401a92c5010127761ea8f2313ba0b9c7768035258a44a24eec96d0352275a4ecc9a713ba18ac4ec497b8e06509c37d810d12fe25a4315897aa8630d0c08e54278f161df438187050f0e3d34a188dfd042a509aa18c7050e0650be22e942d806e104a4c7c965130e038c4c74abd944a2a9c0718abca84f1174a0d8413284e102c7768025007620a4412842f05ce39a442e9071216342c400581cca8570b9c77688dda70a00e4791809f02d20fd4758835711b950a64c380e902d20334758542788ba104c012803b1cd250960af8094a8471174205542187961eeaa0fc46502da0292a0ed1cf283700f42094b6f96de506c546835d1521506e5b7835f06c62dc2a0cc25b2741331e066802d2812048a5b7ca8f16de0da45bd4b8185ce331a5bbd41917162ddc1ae8b80a83350645bd836516e150661b0836b16dd505e3c28570a82b088c5ad54139082231aa08c82311861222a07c22305ce0752a06c6b92741502e07f8022a81321044138094a80f116422a94058e3a1c6c35b54038e1a0be2a00c0fd004523be39893a50ed223bc4a053ef95522adc1b28adea7d74fbc9f553ff8456088c6d953fd88b2114435c8680a7f7223449953f988d612229fbc45908aa4fd638e871b0d594fce02c8428a7e30a6c0349343a1364d0a9f7d3ef16be18b461153ef8c5e18a45ad53eda35e021a9f5cb49180618ac60353e989ae108428553e780ae23ea9f2c4a727c14f8e31d846f10714f86247865b085e177c20850b98f5242e22c9c17b097a164a9efc14f0a2a047a9eec16127b7475c9eccfeb0a954f5e2678fa6a7ab143c23688888aef137421345718ae211442bb53d3878e0a429e8c14101254f3e041808504063f3a9e6c083010a080c9864d0f8066343a9e5c79d0b21028e0b6825d01454f2601b92e6a427145490953c7913623929e2d07909154f0e31e8252a783011420d53bf8106021407b8944a77b120405c4d0f88ce343a9ddc48122ad1a2e21f808709d6109a341c68308a61a2a9dcc6a1041e18529dbc203047d4ed62978136a767008c436820906354ec63a0874308b54ebe00b801f03f14eb60c1810b03594eae22e845a9f6300bc2f48fb0a7530e1c1f953a780ae11ec05c53a58e621e829d1d0870f6d4e8632486868e7f1cfc3dc51258a1e44929cfc52308fa116a9ced1950eea15b29cdc02f01214e66222865aa72f11bc24453958bd23eba9c9c5af09093ea63d48fa8a723011489c934b01154e3e12c80a4a71b0f2c3de538b8b924d529b3c8230b824d9a9c4c7530ad94e1e31c87530d0d4e1601c9000a707115c844d0890b420f2c3db52afa55e) (ReplayFast.packedGroup 6 0x53d401d8461091a3d348008ecb1a3b00ac71b45cd887610bca7a848d0492118402e8f31008a11aca7f808b1186230483788a927b2106c1248f4d1e6211ac1fd8d1d1a4218f441c865b0cba1cd424a85df0de6173445b89390ed214ec36494bea9ff0a4c49654fd80c2002c0e854fb90b221d22aac4b30aaa458aa7cc5b3293153d672080270122092421b8823118653d4798848908da3d24a7bc057257553d612493411c814a9e1fd850f08e220e292dc6b10d5e0f2c32885990f71440e2ef840a9c6f089c9ac448d9c6e496c2468f31008a117c02e802900ca4a9c1158ecb125a440a71bc48d1e62011492d824920e22314235845f1c6e3d3c324935d1e864e7c7a4948f8b6e123a92dc48d086a3cc2246c47b049210dca7a8e41007612347a1824929ee117c6918d1f087610342539237291e116c92d850d1e9223762a5846d1fd22372a47c13d29ea390422f803b014a098477d929b1d9612347a1824929ee523aa7ac249091a3d0ca7b843b29f2005c8eb8823118653d2a7cc45f1a46347c20684a7246e116c28693dca9ef117c6918d1f0b5e3d2421d92bb002e4c26984840ca9eb092495d8f4908da10dc24354f3821a2872246c4b508be287c246845f1a46347c2fa85ef2522465423d845a891b3cec259924b1d96089c292845f086e11ec94c845b1e9e11bca7986690ada16b4a45848ca9e72af47998e40a497117c9254f23806e10f42064aa388ba2a8a1aac4651e4504c60988354a9e33f1c0e654ef807612d479b54ed8a1e4c2aa75c435227153a602580c328f51ad61c192608d5f1ad422b86aea9cf13342d14e058e6e1da2470c8e11c093eb67d68d10a9cb217440554e38656538638382f4a42b18f40dc92150cb51bc63e983238de20c8aa6fc93d2749537639b8348a9b70f243dd54d987820d62407c3c10d651e8e018880e87571cc41d5887d102224f449d87a30b661da243fc87f05d5048e7f88fb304a20934225800f0245535e3b987fa8e731ce43d154198d765062a6ac3bd07e5534e1989030a9a30cc438082f4a99f099434454cda242209aa65c1b9039953263c08270a98f1afc3c18686a98b20ac32e54c3a0e20182a60c78d0d0d52fe5018a0b09f2187450853cd878e4f327fac29b1fea0252a5ec6fd0e5952ee19c831aa9730e2c1fa54b787ae1d7c3ea54b585320c9414d54b382da5282a58c169014952be0dc8fd0a92b1df4a4a478b8f161ba2a56c057085122160208884a957015c01154a9899e184418d483b821a20eaa50c0392941529e8b0939ea94b16f424554a3879e0e6aa2ec03904c602829b4c515068651740079368a943098c052549f88664a7aa4ec8cb2937214ca4cc1571f75525e999848ea92b1dc43745469808a10cca34549388f6015c49b842702f612f42c65469a8d2022aa48c0c7274d523e110948d891e522e4629489a0e2521e086806aa90b06e414c887321363f5c464824f088a122234bc05711921a5c489844b0d2147be23b91eea9070a2c06093a6a3470d0c32191a2912b0334417883d112a03a4a40c11d033a0dba2bdc57b0a9d51fe2ba84ed0ae551f614593a6a8f70a2c9de54799d86123a04ec017013951de0139424a167005c8595475803e0fe4214547380564a9aa38c693122b21ac48a546f80a210a2a36c5d10c2551ae033916b01d1488e9118066a8d34ccc0325467a54a2312a32c6df0f6d518e02284351c6e3f4a7fbcff70125112641191d6888f111c008844928ba0d0ca30c84328bf3f74129545d86860544091545b88ca05a448b5459865a0bcaa2bc15d22b9515611881c103e13fae7f5809281bf190c06f54538bee17c4374545188fe02daa27d3c523ad1a5e23d88c91182244c45d85910b1605ec25e80bd085a09dc2ff8696a89b16bca25c46d0915087e244821f091d4e062289380a89300dc20854478eca18ec37554458902015c3058428a88711bc24554418bee17c48ca543f83ea006c0e182f10dd150f631e8343089a221c4208fdd0246003c9e1543b87aa0a7a908c515242150e60198461236150de0ae85b30a1e466a9b4cfb31fe20484126817b26d150d6331866b163950ce31e848b286320ac32d542b809602fca14d15726264f32a13c46308b219942ba53d9808a10729c5c5ef0bea46542b6537f8f1a05ba068c02702b603429b8c15b245f153c91788e4a6cf14bc268935581ae129295fd3d901294aee21d88faa2531e0c34150b187ce08d4166507b8a4617149aa50598a463e56231938a8987118c9aa40f381e6130a191c3230e49016602c92be9e6f11842064f2382d24dfa77bc33915562f2e18a8244955701ec19c811481bf1e74348407781be01dc3c387050e061e2c37d829315562f2c77b845d28362af4a11845d0052017421d892d1e6e057c0478829104a3c8c42e90711da6089c17390b09e6f387c724846b254e41c446285c109193c8e4129071104222a423580450836018c25e81090a093bde5e5802908ba506c55e94231e6e3b74729843b02be289c7aa4bcb979650bc6f34bcb8186374422e8413157a508c21d80251b1a37740af808f08d64d9a5dfc5c1091d2aae382870315552af601d8412956b4dc4031488580862212529c3bd12f52376463848681bf01dc38387870e0a1df43c5856911ba2ad406183f501be2efc1ee8ef681bf2af452980e101bd))) (q (q (ReplayFast.packedGroup 6 0x231ca47560188d657fe30195a4abfb0f4c0c281af01c206c2afdc23904620c6a13cc27904f6202207ac0cb008e042c26080f4abf3177c7e155f78f361fe2afac603180904b607e812cabe70604af255f182aa4572af7c63d240d57b648995a4abd70f0414855a58c865692af4c29b23b705ec8ed55e7804207c2af2c14322b9578e0ca95e1851e3e72aefd5df1f3a0ef41e587faabbf0f241dd87faaaff11ecabf55dda11a3f0a86dc47f031e436c09d5065827e4192aedc6210531573628a95ccabb309dc9d355d78c7a344442f865eab6b0f74ada920aabab09f434a489b9136241aa7ed07129f9574e07181acaba356d433055cf801e03baae6c1450a951e6600e846502d21e64053809eab5356a42e487710efa41541aa54b188ca52c2ae5cfb30e95572614781951f49571e1ee85b9035d505e0b585c9282d57168cb80ab0425570e28a94a527c62302ae0c5c308ca148c0b6856ea6534ca4a5255bf81a604eaadec4652b7705a42948574ab73059c136511fa23e481aadbc1810a36163291cc51b24721d2aadad5b1053d2c1ea1b8765160d56ce8d49210ab6341bc439543d828650f2ad7c3d502860d0c14d812310e156b60b495ab8a5204daad4c46502d2565e2e495969de33bc422d53d3926e4f4c9d355a782d604daad2c27d0d25568e0b58570ab4305ec7ce412d878604b40cb5429809602fc0199428ab3f0f7414f559da862512aa8ec4652a39566e3a58e08ab33565c3be9194ab2f15cc2b884b7232956560ac81aeab2716fcac8c3d9035d563e025803510d951fe22a844f28fd56363a58e9c85930a1c05d83bd05914bae0f792eaa4e70064939558b85b20b740fc47c380961f0a990c0532641562628a814f0a9d441e0c791071f49561e6f085b51bb5561622884590d0d560e02a91c0ab030a1c05d557f8e3a1c7c02b842ca84f118c34194270d1155f628a850f1b3d55ee237846d1f0955e6237846b1bbd55de2d785bb1bf155d6235846d1bb555ce12f878d0d0555c699f8488928b16642cf850492571c74216407981864e9c143893708f653a4025823b125601e421484272182040c7d3492b8476030c9d38287050624dc23d94e9009621b44959531085a1c741fc8944aadf097ca6052d583724b52942c463250955b66f693e71bb155ae0ad9230a6d7118c34084590ad93e4e2318f930f024dac7ca5525889e5492ab4c46f0909559e35f847f0516192489955659b361d2c6f255638a3620e2156c01b275e0b0415680b8aac337946f4930b8a1e190c985555f821a4a7c00480e8a9eb20948388821115211c4a7a8fcaaabb08d4a9d555b88de11ac7af55598a2a143c74f555784764c8e23f804b01864c8aaaac51b03020482aa9c2df05b604e2862c5b7218955462da8486aa9f170468f554d8ae214a40b7554b82f61e6c2c852698a6649a2a25c5b72895552622884590d11551e21788faaa8b230ca2655438b6e11b49e255419fd24492a9fc707206154f69e2808eaa770bb400d5539889e115c34454798b8251e217ac70b05e954dea98842caa6b0ccc7d352f1807e4bc2a99c0fd094954c638f8103063554be1cd8127074554b63c1873eaa571e745cd5529858e0b241998242a803051c08e51b788ea46da4a2c04b128a01e4a005455a0f252923e1c0c301710eae3e183aaa34705448d1540f8062503a06fc47501bd1a2e028868a998f051c6635391886e4e428f2c14523c93f9623b8fe4910711fc44144478026111a9d4c32b27514ede19d93b68b9f0ffc2e74f3b88ce3cea39cc03528a90ec61d887388147119405152b98a564ae2817c481205d452e0a5914aaa4f11fc0ca83c9017952ce23294b2a9c70e24a714f3780763cda55ec4611579500e1979402aa4b115c343552385a60b54a90c64304a5286650c89f50f9e286aa60c4632981547e401881500c9547629491c4aa371e347a155198a1e1632a8bd05d0b214f2e2d893caa4670b5c1699232a09b41343564f9b8ba23e6aa8ac5bb0915544e2309384aa2316f42a5508b8076422aa87c10d01d1542621e91caa5ef149c9774f4f88d610cc9ec4f498a464bda7a1c52902d615d279dc26901413cc62d98e418a1e4f7268fcd1f1e75375698680869a471124a524d1f9a3e3904691848d1baa10c479892c123663d247a18e8fa89a112622488c29a47348c7a18d1f1c8212346ea90951046230ca47935d1e9211aca844d23891a46cc6ea4d1f9a3e12342208dd49a3f3ceca878f4f1d1e12346ea80331a46347ca15847f1e92504ea4794130e95543e2468dd5017e09247a7848d1baa00cc2188f31154605cc8ee550d88ee116aa85c8c3294954269608f30a79b02fc8ee4f4f891a37547a790fd006602fc0258d1f1a46455c22093cc9e9f12346ea8033017e372c7a4844f08f6120404f82491e623d3c0b483fb1e86143ca2692791185541e42c8864aa0b47b44615503a28e01aa9c9c46d27255406287854ea9ff204c4998768a9eb18849ec54bfa22a526279cc0191e711d2e09f874aa57b099c3444efb818251ea41bc157103f426440f8837176d12361248437091a53d495e80c11df54af695e810d04921224462907122c94af6124846d08d63d24a7b8f30a003177ca194f4d801a4a7a765c13f25793486022929e8b9b50c4045448d9a42092424685cd0d9238de21b89fa9a43) (ReplayFast.packedGroup 6 0x12cb8d80b9016a11fc0bd89951ea611049df818d214a3a424cac6032e362652baac00922712656061804b0172113c05a93c9006e53a422091b3081e4efc0a9946d031a05c44ca571b8186012c14182872de700dc22096f298271afc3c085c90d0251b460954718c8651c496a565da366386a03cc0c3279200dc31d804b00f25974237971b1c2e0fecbaa80b9016a11fc70e92391c02063422093beaeab180c218863b04ee59bc485890d1fae22b4127c24f001644e2b8dc0c3279200dc025971b017211fcba88ed12ea7550c84a5751886211bcab880012e9f4fe49a59138ae37012c0618283050e3ccc21796f3a61a020ab2ec63b1c323b340168153012a424441488210bbe244c454863b07f611cc30196510d261a4413b80b9089e11fc2078edb085e5c6a88fc42f0bbe472a03cc63b0096030cba78215047608cc03c93230bd2447c32d88fd1202241c7d98ff1119a446cb7980b5232e4e6c9a88e070e96391a9a8c4312cb9447e2f494e92e9e01e411d932311ea08cc10a863b0096030c88f80b5232e4d447048e432e7639429a8c02f26a1447e13b911eae9f00dc02580c30882021288fc5e90c76447c32d574d95c62a1c0e58aacae9717a43c5501382de404aba4c5e92e8f054c3c557458062055417380e8ae8706e4a9057418a3605241a181b90c86518457d573f85ce074ab9ec85710955cee1fd9238ae7320ac95b5737919a2312b9ac79b0b412f3e1738bcea64311fc9904c7398e631c418d5733806a5baab98c5bd1c895cbe41e88e90b215cb695388c1291d5cae237846d1cc55ca6242948f0b8239926bcc3a32a5e05c26bbcd771af20c6a828c6d320a15c9e38f8504ae4b157434457238b921e043fe40b388aa02cc09d572191765462b8fc9130d215c7607b8196ae3716149495401819a5002b8cc78d2d455c5e43c82e510115c5604a8fb925a95c4e0a991b88f1718ec84847798ef21e2a862c5bd21895c462df8f6eae1f2afc56f87c515c1409e36b9026a027404c5b7570d82b605046ce570b82b63362603cc07180a18945a44121823a0484007844b04a55c261ec8370ae0f12bc2525705846a08bc18d570386ee04eab80c8c3272d08369d9820d06355bfe26484a4aaef55dc6f685b51be55bf6221844522f55bee3af9124adf3062c18d56f784be44a2b7ac4590ae95bce13b9206ade317046f956ef8f1a118c34454278f1a509a983d30d232e4c1ab76d4e91eca34fc99156e782b20922142c2852dcd5bae16c82dd03e15ba623f818f016d5b9e144831aacff0b64b3f56e58f0a05bab71d2ff2387015c117861123855b862e39216adbf177caae56dd86864f0c007811cadb70fac16256d98eba0f641b956d781ee0452b6ac53508b55b4e985816520bd557612b955cada323249cb4cc59986331418d5541aa82209ab0fc75b2c3d5b3e12b82c4ad9b0b9c54656cb8e160bdab64c44d2d8f3fa42a856c580a210aab61c4a5003a109ab60c63b0cb15afe0668802ad7b1d6c32c56bb8e361abab5cc50f0a915ade2258548ad6b143c6e756b39fae093ab58c8c320de587aa54c7190e361ffa3d5c47910021ff439587ab00b2109ca548428ad5f016447d56ad88f212dc25791610d661ac43d2860b0dd15aae934813a91f323e47cb87fca88f0594a2356a985121eac3575533820654ca886d1c50d664e7c293910cad4f4d142b656a582b621a63ad88688e271c4c38a8690ad4714a40b58572ad4355fc697569f85c207c2b4ec141234d051e0a3967120bd540e1109503273554062d99500ab471e14ad1569b8a3e4192b4cc3430245441e2979106ad2f08e47d3437987720de447c569582c21d6c375556388e2558ab49c22b28c55a1e8cb8f9ca8130504a049686ab97572c410569187ba06cab47c1c300454aa62e392a8ad1b0bb418d46418c82146441c568b8c562b8ab44c52902755a1e0a092daad0b1d4c80f568385da0cfab37c46f2cdd5a0699f93f89e6711bc799567f86560c6ab3ec119118559ee2368f8eacf311b479950df82f6437ab3bc171152559d602b847b085259ce9d3820f27a559c623a9562acdf18ec349566d927e1982b35c17b126d59a625e817b2a31599e4158484accb47b445556638e3e1c6c2d256618eca19828efc27d0c8606e48ef565fa08607dab2ec6030c65596e3b281510a9d596628795052725595ea828488acab089c688513d82860434173913caaab050caf9884b107a5552539c18114e61d2ab29c15501d5594631d84731071593e31d8473111159368908372ac97445443b5649877e1eeab23c51523d94f1e9e38372ac8b09dc9765643897a4f02b20c50f23d958fe4629092a94f1df4a53536982a24da2b1ec74d06ad58ee2b684dd0fed58e6308842cac6f050caaac3432aa958d60d4829eac67070c2ee563184f22062b17c14525b558b610a81f6ac57131490b5457abd2515ab14c34302862aca8b2c8c520e204348b2509fa11a427a686c5231a19589e1a08370ac4b3f74903562380ae5886265842cac3f18ec32e51d38eca05748e9561d8f5e1d42b0dd1db035d58661ea9142ac2f08ac4d24391872207da7f3c3111fcd58568468660a317462c08e561381a6008ab08c2d905ba07dab07c46b08da3c02b06c63d254d582e2de8f12ac1305b413641fb8f5207eab03d0d3053158163158a10ac07)) (q (ReplayFast.packedGroup 6 0x35f2979cc33186e096c2fc924b08be129c25a92371b121a240ab85bd25e54e261a796aaa64711748e4803d14ae177c2f98659232a4e2297bc7530aa54bceab4875326914a362e4878108c64dac9b28680a0f7118cb8c40df81be41ec03c91a11b5942262ef920ea0f710c403c93911e6635fa609c4b50b921afc3c08f9526d6149497b489b8f021a0a433c04529d50aae05e82ab016d1c8e0c0874b0a365cba31fc15505ce1d7444d40dfa446037c31f80792ea236242de8603086255a446188c91182244c4549293097a11cc1fd864324f24c2c348850d0a2a362c3cd8d7d08fe063c2d5464185ce373231fc0df10ce117c23984150d1a01e494684b50c0610c431f878d1e863d246be8d8b027e16dcb8d864111825ca231fc0790062360c173863e8c83304c22c8f948c7f055425a843108be1a3483d88c311922304417883d1226239c45491392526002425e80ef0c7e362c23f85230b863d2493d8f950eea422231fc43111524a4c2488603186a30c429b847307f616dc3a586411afa14a47ca8d9107b21e743eb86910e4618fc45cc8b9095941eeab4948f0b82362c83d8d90a51b5d4406f486780f24d4c4338d8c95333d2495c877890cf10c49cb88c320de093e2f492b681bf01e46c3932301be219c03c93231bce097c6c38de302a611cc1fd868d23ae208441388a91fd2451454c842f227200fcab08643049e11fc41c8277017a14540c78d9aa28b117c03c8c5518ae129c91b956b1bca11fc93d928d0a1a1afc2a585bf1bd52a6603c8d871bc6475c4148fdd1042180c9918de708be054c1fd84150d1a102c206946d00322a640b895610a5e063cba183410275219e03c8d871bc6054c23983fb0d1a0924baa882910423f74ab0864325e6451206fc0791bce117c25a80df0f1a3d0c6cd8f4900f24b946f240df896a01e46f3845f02a6092417380df1bca148c2e18f95228a15b46f588670ea60f64b2640df80f2180c6f38153005e417c2bc8fb3117a55942948f9501be37aa8a2c47f2e864b541a0834304ee366c0c79144a67f244c06f532380f25d246c34a2988ce28a2890c13d014605a41248d9b05ce03341a1974310ca219c418884122425204ba2490d8eca2432983c3432e85495628a814510d1488e015822728c5418e3ae97089f7b1d6cb604f3988ca47cc29481691e71384621a8045044e488c89c489badb2226c3304d6d81222094838947299c7011431d84350bd244e4831865a93f31d942a9490da616236ca80488f8f3a29aa3e1c70705f501e603c84411f791b6e31d84730d26242c4868fd7115a49549764233911e0d22061c7851e8501e603c80c329d21f0c6558d5d2afe34fc235843119c64e6c41188c326ba46cc6b640c38f8600dc061804b00f21b6c36c83170632384411989f9193e5ba40e38e9981b2008a4fcd57f190e190c21883fb291e230c8d993d5192d1f0e03c86d90d9a3a62119ce110186012c03c957f13f2333c01791e31a6611fcb7487c3046632e28f1c02f22b34cfca2549f99c22030c03c871d0c0610c422089f89c2301e436c86cd1c22323c74ccd0f08c217f48a44e1180f2335c02580c3005e38446a6847f2dd21f0c1198cbe9c2301e4abf8d2b00f2335c01783fb02a60254410930b2366352211dc60328e108ce13b81412e2901e6025975b00f2012c06194e9047608cc708803727923b547258d0f20063da412e863d0bd206e4797865b11fa42347f888c92bde4f0c13b8343017202d474c847f031a4efc7b2842f291d08ce8ac823b00f2012c06193c904665d7cb76423381864f2401b804b018653a484a882110463ecc461874b291e3a642178232a38310bca495159847601e4708c0c329d24f247ab42a1a2b206b211dd1e300f208ec01b804b018653a415084411cc6555c042423ba3c600dc03c804b018653a498382a1088246cc708808501063974066823b022247948e084a7089e1032983c0370096030c2208233810a020c11d8233260d478e03c94e923c63b7c23590950862208c461935d23663b9a8f1c07923c6054c061804b29d2589484a882311864c8c235843126ba46cc7c25323a6465d7e18183012de55896017804b018653a47bc847f2dd21f0c05b8ea304ee05ec04a90a91052112cb1251e380f2478aa18c5df1a214c3e31e85e9286212128f1d1e3212a208c461975ea3c753a40a9802f006e025441088271f663fa43a58ea3088246cc9878f73089e478abafc431291d01e603c975d80965d6e01b886caeb3115409d543d8a2a111ca1e5757aa86023abaac02f01295c6e7d988a92eaa4b6ab4ed69d28952b66018935880f30a8403c46538ba6194c36785fc8543030c801825d23ba012c22091b322da05cc11d82330542465c05a49958b82122a03ccad900f211bc06193c9006e012cb8d80b9016a113c23f817b132a391c2db844123664efc2068e45031a129c0ab850f0a96381c321914d11b5265603c804b01864f2401b94e90862180c2208085048e2652852c17b20c92b6603c846f01864f24025971b017211fcba8802d0122208c46191b3289652947ad4995980a0ae45c8407981864f2401b8079009653a44ca8e531c86117c301971b017202d423f8e51088246cc20793bf01061034727946d031a13c40ab85b302e22b62127c643105220847ee88a9049d265606193c9006e) (ReplayFast.packedGroup 6 0x12d44578f48876b015c95d83b5064a037c21d80790faa362c2db8a311b12143ca21805708f610a42ff90b5097a11bc46488c1122622ecb3791db0b1928c603c847b087642d4267805708521954346845d096a4674a118d7f0bbe17449218ffd0bfa0c0c1878f9d0dfa1c0c08a81970a163d0c2e48d830c7e36423eac43b08de01e484a802d1a46208c461944b0faa55b243ec2b31f391f5623d843b216a133c02b84290caa1a3422e84b5233a28c4a11810924863ff42e885fd061e3e7437e8703032e142c29485ad0aea510c09e91a6876b015c95d832507be043402b847b00f20a4c21d84290bfe28c43ea944310fa232446088c51196055c489907110a6396464a8c91086e4a7c035800d045a0ed49f14a3180ae11ec21d84290bfe42d426786550d1a117425a919d2846490c7fe85d10bfa0c0c1878f9d0dfa1c0c08a81970a1614a42d68575027a21f2468c45d0aea22be844942290fb510c46488cb10a6244c0d691db2cdd1f562de87418b6e396239ec8d109590c9606f8079064a361c6eb8057257601e406f8dd7212a209c7f481532e9636b46f287131bc655ac253843b25f11c4e01e8aa2864b18ec06f868d00521c4c6948e431a4a054c84a8fb110423b3401e87d51ea2511c124825704fe0c947a9847f0e7a1d0405e80b705560acc8dc8b9d0c422c723a0d095104a41c40a98029021a00fc93180610c5a46e239ecfb30e821cf2192d095104e3fa488a8825106241c441081530052043431d956b0b6653b4a8084a9095606cc1ff800d00221d5c409806101d221f419282ea8fab054c8dd93be8e27043402b8a310e264aec72781571ca2322c02b847b2afe1a3421d90b50852133c2ff87d51cae22bc0bd8181126e3e741558e0905060acc7fe85210e564faa457c47b216a12f42d98475115d1c4e51880572576054c02b847b021a18ec346843b216a10a4a3a974b19a224dc7ce82ab05660abc7fe93eb09d6138c3898a6299a342544139115104a20c40a98029021a05ec0d68cd1007a008c06480eb094e0a042d44cd19db216cc76d4a31821a195434680791462015c23d8aa3096a10ec01e9423216a10a470c8f9b099e174492182270bfa0c0c37e81150a1628f42e486c09463043432a868d00f2054c84a8827222a28c257cc5d70c2928c602b847b154612d421d803d284642d42148ffd0ba217f426792431f3a1bf4181817b022a4c540d648af835a546445d88488fab143c23a863b0f3a21a434888bd11b51d060bd818f22263a4239ec17b031e4534748471394be068451845879eea16cc7bd43df886e3cca1dac5b7021a11bc31d966f0d220ed42c3879d110a06b40d8889f02aa0f7a2e7c4c7228914868cb831b050e02f224ad00b248d0d1e2ef892d1f410ba63af83d90fa909fe123946d07f207d2112d71f115d074e3a992d8837f11542ba40df8e8206fc06f81d32722089421880c107f601e48ee803b200604f4130825d0c8609fc6d091f3110637bc6fa93d511864e4a13fcdd105ce00c41a188952e01089606080792241074e0df843100f2037c06081bf0e824e4457c81d308e61054149846123ba400c12e8e1102e624b44418cd519a237b20e9c43103a5086695b908d2da1074e0dc8537006218ec23983fb19a2180c2f4935928e24adc112821904fe23f44808ff1115222f441c85cf10b25484a91913925261c4c0e9873d008e125444582e9068e1482668c5b7261d2be69c8863b018211cc1fd807919a2180c21891dd014605a409e8da91b261b6c0669239068609dc6d8847f017202ec01f817b22722be408e5121a49a36ca708c0c107f601e48ee8fa102e6177c44192b711fa240442c80310372074c1738dcd2616373a66ac5bd0eca5ac42424cd1818201e46d791dd200609740b98da911062c1c6d8490d87da20020dfc0df018201e40df890d1bc6190c8ee900304c209746f3824902e6220c5838de4921b06fc3a080df01820fec014810d23ba400c09e826104ba09240b988831c22243476e41bf8e82037c06080792242037c06080a304921d04014810d23ba05a4708810d005201140aa83fb19aa33447388867068622ac41e8afb0a3a147c0df5561885e53ba890cdad22424772a75c4a71e6d243676c890d1db51d0649a80df80f21d0406f91a11b0d451606b9706837f0d0c066882f107a22544029653023a1be417181bd037e05fc0be81f281bf1d0406f91a100f2054c8a28de324be4efc8dd8de6a28b01e4301802d02a645146f394eb085e46ecab05569a46a1032ab0c03d00f2103c2d4844f08a2025431d847307f620a441089132ca253b434885151bca1e6c6cd818f2aaf169c26c85aaa9d701e484a863b07f62084a7594ed08fe3792a75c63b0c0611cc1fd88291042244c454965129da1a4c89c85151bca09dc01f8d9b29d3063c05e514580f2180c23983fb0d1a096c93a924b0c86451427684db11c6236c48988392ac21a44286847f2e694efe01e91bea68f14bc0c7934691371afc44d52f38d7e4a323a0c0df00f24d4c9c8843125e63634218803d186630dc9df9569291e16b42e085bd1b1636446c4847f0a46117425a8bb52756295c7a487850e8205bc8e7948181ae4ae29dfc63b0c0611cc1fd88c31192230441e891311521a44949879b097a593c28685851b1611fc2d085ab0b8605ec0c78d892426))))) (q (q (q (ReplayFast.packedGroup 6 0x4254410882711763fa4a808753131228b4b348976931310c4627497785b60b6449b8f9d054a0abc1cd473d80f20b6c16f852919a204ec09e816902f61cf44ba813d005a5d5a4bac079124f10dc619473d8b6e11b430d8c33021a06b488a96028c3700b459a432380c601e430d9679192603044c48c590b6e15e417f830d05b2043408a897912da172c3df84ed09f213844ba897f12ee1be424883230e7a249a4c4cc5905fe0c3408a810d12e5186e03c843718b1018e031975d18890da616e82df23f1018e30d8cfd05ba0b7c031843319da0da4494c03b29550da61b485ad0c3633f4031843319da043402e8c7d018e229684a8153104e4454b3581ac80c7018cb3c8c7c80c7043401482dd05be00ec011803f00c6205c838883d118a1d2c9c98cb10f3233e244fc16919a1186e30d8cf92eba3114a7b8ced0fe711ac21980450fc3519c9ae47698a5e436a30dc5c306d1181e563836515650ec60b58cd080df01bc03a886c86d30c2417f82d906d2293463e876907de227c2de8cf902a64254016882510620ec44c3816b19620334a8791b318890ec65268c7d06120bfc3b483ef06d2227c1fb85bd19f21e142db8cfd0a4642544108fb302a61efc1ad8c2f0dce0c2c16782db076226244f4816b0dee32c4a008afb02f6147428f88a720ae53fc6818ced0c36181c4f243b186d229343b4889f0b7a33e418482ff07ee0fbc3c287bf06b60ec449289330646228c50b87f314250ec65268c7d06120bfc3b483ef06d2227c1fb85bd19f21e142db87bf06b624f41d887e11272228c50d906d1425228e37b8e048fc3054c3df89290646228c1c5899b0fc22662451c9cd0fc2272244fc30905fe0fbc63e889f0716271244fc99102b6050467c8cd119611da65268c7d06d22e046738769114633e42de815b1322227c50383971389227e16c89d705b6278c1d28c7d19f2056c4c886d505fe227c6828908913f1cdc44f888d0692045c0b848a386d2293463e8b810ed2339c16d82d90a6e228c4f189d713ea1cdc37b8d25114a2422692c6d505fe34163df87cf200a28124faca070f0a1e343648a02914714dc67382db05b217040d081a9034e34143c2839d02d632c4049802d2152033441088250a3a3ecc418940101d603a448486f911462274256476999ce0b6c16c89e113a627b42e085bd0b6e341467c878513e61cdc37b8769127224cc494893d06460ec44f889f50fbe27ba5c0ca4d18fa0da416d82d906b605646928b8113c2274c4f683650b8216f44e089f31a0a532467c4b81949a0d6c1b482db170216f42db8cf919fa148c86d816e97030b6c16c89e306ba275a526ca4d19ce0c2417f83ef06d20b6c16c8b8119f216f44f189d706ba27b25c0c36906120bfc52683ef19ce0b7418682db05b20b7c69489d113c627845c081a9007225bc011804b022934a61b4830905fe29341f78ce702aa34940b483431961349616d82d91312261c1ae898a949b0da417f830d149a05b42328cd1122e32c46228115027e4aaa526ccf90b7a293466ac2dd05be00ec0258022949b0da417f830d188a0454086897886d30bfc186836919f216f453a80bf188a04540ab810d149a28aa55bc269212d29d6bae80c686d30da455b8cfd0b6e2df40b68cd1196204fc53a4cd18a52554a53accfd06120c346588197030229d255bc36916fa148c0b68bb486d30bfc18682d919ce0da42de8cf9156e069c0d48cd106ba46cc0638115144202645234cd185fe0c3416d8b7d23660454524809914452df68d980c6956f0da42de8cf90b6e33f4291830905fe0fbc18691b3018e311408a8bb5021a0264525436999ce0c2417f83ef05b60b64668836917822f5c1b18abf19aa2e121b4c2db05b234945dd8369156e33545be4d2585b20d741af8b731552335604c82752b1e031a668cce706120bfc1f786e30daa0b6c16c8cd11a0a0f645e08bd706c60d9455f8b8517da02643c9856b0cfa50bc0634cd185b60b6466a8bc117ae0d8c1b28abf170a33445f64cd585b60b6466a8bbb06d20dac55b8bdf19a22df266ac2d906ba0d841af8b7315522f34668c0990f0205e25cec1411d2528c6b5a8dcc911f050444749f9828a4ca24adc00d27c524162ef920f0ad9213e427806a91a323f446d865b0a96177c482488f9f6659c400892da90fb05744fc47d5854a3e721dac87d126d0c9631d80df00f20c9423783b5111e361484a8d231052208c6ec908d1186512c9cb8ddb085e1f52447c3b5064a037c447857907be11bc4688e452e62055ca5288c3221628c470381712b8614544ad88690b8e3932518c157021a11bca5288cb10a606b40d983a9118a41c46408c85022e10dc94f806b00860104116849691a30f7c086846f0c76117425a8f490ea6234472694c51329234622e84b51e921d4c29185c30ade11fc237863b0f0a05bc21b818f0912169c46188c9118a1e6c837891320e21a4432c862100d5223e1da80df064a0f7c723944b11862314838863b111e391421b929f001a4f52447ce472896230c41e874b1c0e41bc086863b0caa1a3422e84b50a5228c409e88d10ade15d42e484fb20923934360888e946314dca2588c31196214c4629071105e23042db8029021a320464281b3035a4eb41d48437253e01acaaf8bb7001a010c11686f927c6202428b873c915f51549ba47d588ba) (q (ReplayFast.packedGroup 6 0x1bc4fa803f02ce02641c58955187606e40188223019a26ac4a58969033a0054420921292ab08840cdc10d12d101be0318293033227d401f803b06160bfc801908b283e01bc0b38cd5047a015c054819b061a0bfc08a80630b7a25540dc8031021a30ec62780cd07f611ac401896692ab0bfc1858293047a0b6c5248a3312aa29141258221161230ec2358e150915066e18682ff022a3164086931c80df06648458167027a400c01d941f13ea018c66c8caf0b7a14540cd854b094e3cdc037843b188233344e9c02912e308aca34419b807e237c838804b00ae3104a4f8ccc833327d4025819913ea066c02b8d06833706644b98c4883332c0c031829306120bfc1f786e30daa0c3416c83d519aa06648ee89d317021e5c2b589eb022a038c4b8419999aa018c1ea8b0305260c2417f83ef007627d4053805700d22ef4525826d0132066c03183d505fe0b7418682d9022a06642d6848b1192426ca1d8215200207da0cdc2db05b22bfc5388363160106660cd819f03322afa0cdca5d03362892525c6e30daa0bfc18682db05b2422c5bb8af50f2e15a45c28115033e292a5dec3d50dc61b5416d82d9177a02645bb8b7b0f2e0d0c44f8cc0977b0b6c16f81332c5233025c0c2db05b22d164e989e106ca27ca59acc6b04423382584cc4f04423332581c06305260c2417f83ef160633546248ab3199200ac11089f500ae51a46834b0380c627d41ea8b030096018c1ea8ab305260c2c17f823d188208ac5844b0380c62acc149830b05fe2c0c11e822316130b6c16c8b11203202644d54b0395660a4c18582ff05b208fc58185df1f4201bc4d581cb13a52c0e1118b47162219cc5a24af786d60d845de4ab38076099c4784a4d8bbe11047d04a238896154250dd08d0cb527d601d886c93cb009c21b957093c70fac3cb49d785b60b7cb44499b83722666018973e92eb400c8ee825d02e525ce21992a092db2304a2149679182529208dc25b023523c616e82d90bf207e2191c03b1545046e11b973280c7018c03c8323023623c402b8967257631724b3c8f100ae4aec21b82dd05be23c402b8023007a326c66e815325c123c64788437133623c616e82df11e2259c6419095021a498c412803f20e2008c035803d044e33324b3d2a111e301e462e8c3311e2313c0a9846b0c3616b42e085bd18de3164453845d096a148c5da818f2dca3d22494c46325311cf635e83eb0f52171c3fe411b80c60304191811b28f6005c514828b274e01e437186d505fe0c3416d81152a261184801825d0e7a1da43cc8c5d1ae2344c6b28797021a1d944c0473d85b60b6439e810d12da25bc49482e7068632ba494cd07125a10cc4b9473d85b60b6461d8c4118920b9c1a189d08237030416e82db05be046c3b48d7301be24a4698411b8dce0c2c184830d023605ec0cb873d124f015c7f2473d818201e417f830d05b623c439e80df196e0454086896f0686341c12e90028e7b23c4185830905fe0c346628d3d086623c469e8045018201e417f830d05b60454086929f12de205c1a1883d1a36484c05189668237030403c830b06120bfc18682db126e23c439e8cc51a7a35cc1fd846b0866011423f80b7002e28a46bb863d022a249c086929f12de205c08d88888e7b030449b80df1a6211fc05d893711e201e417f830d022a04344be82a712d50c8e0318309061a15e419181970e7a03048178937124e060466180df196d259e6b580df1a59249e49b88f100f20bfc1868115021a259a39ec73d06120c342bc81970b6e11b403c82dd05be26644ba8c3313ae23c44938057004a008a4ebc1410a3606042db846d00f20a2c2408f9d189e0fec4eb89e30d661e6c2c888e91046024a4f1c3fb0c72558c410809293af1aec245967d18c525d628d81810b6e11b42bc86e306122734649897513ae320c1fd80df19520a2c24089e30f72279435d848f2a0a328a4f2c3fb0d661abc32485ff194659947a749e385b61724581834318fe2bdc12f82571946347463b49d78af21b8c1848937076a3e7414582af0f7a32a41928ca313ae5c8c65649d78f3a2c224e6c1412a8643b24ccc07918e230ec4c4c15312ef10dc30d4927ad3a30ca478c07918d6037c627473d8a1e0c241868579032e01e439e8c3b03021d2c85488411866231c060948f126e262239ec079061a0bfc08a83090af2065c39e80c111e224dc9c988c3118a20f4838929f0e96011465b473d80f20c3417f81150a6e16dc16d82d902e21cf442588c3291e52640c08c7102a626640868cb5036628841ae8a228e7b0c2c18482ff061a208c41e90950e9631ca191c5b700c61cf419189272726230c46288cb1046442c417907110a642544e689d702ae00a4086929f2932557ca8081b3008a05ec1b58753190625dc63f49d7a216208c84a89cd007621b401f929e939b01e437386d51866055c0609231200600eca898461094e09842fe841293930a2c24086490d761ac2493c07905fe0b7418682df022a249c4788929133701e44c448f1818210bc2db846d05b210cc478810d2a26400c4b68ccd04ba0b9c68348f18a1e524c49b88f102f6526a493c079124e01e4217873d0b6e11b416d82df02b626640bc813302f6266c84a8827222a52644c4499b85ba0b7c5168057097a008ca8c8025234a23a24ccc15b00f210bc2db846d086e) (ReplayFast.packedGroup 6 0xb3c039847f294a424c237842f295a34f2036c06f1046230c490848d0f06512c414909b10a2018c373830b05b60b64036839b079e0a6c1678321124e34f2190c06f1052426c8a1806280db01bc41188c300da512c4148fdd10a2123403182650cce0c846b98cdd059e4b52190c47f0a4649ea167c27d1ae501be038848d00c60a4c049939b059e04f40a083b100de0994657406d90a21e8c00a80630526208c461896900da01cca52829588de11ac69e8057274e5d6c063407384fa35aa036c063002a12343d187831052426c4288fdd1046230ca25895312d211fc149853708c6148c2e28d0d0ada01b41c58a75138d01b624687830f7e0d6c03182db05b20e6c036829f17b22f0c5fb832108b61bdc451866b12722fc444081cb05d501b624682db05b21e0c1cd826510020054031829305ba0b7c14a89eb14062d4c063807300da008a4f5c295052606a418582ff09ee08fc51e4969852627aa4a9cd7304fa4b545b6826519b9214603887a3091a0054031829305b60b6432489530f061ae4240834510a205ec1d8818f059e209c41191151186512c6b285bd02b606bc1e7839d025249ea4a9c96900e2018c149830905fe0fdc16d82d9091a1e341ce813d0126208c461944b12a635d4512c52313af11f4324927a92a701c40498827222a1e8c00a8063052617041ee895292d3018c149830905fe0fdc36a82cf1052208c84d88c3289625a44eb9005144a17041ee848f053e18bc3168b890ce62fca512cd6f1aea424c02b954693af25a41678823118621dc23486490f46005403182930dc60c24359879b0f72275c6b79093068a015c217859f084d275e41188c31052239c84d85c107ba1f5c247862f053d25a603882cf1046230c43b846b104e44543d1801500c60a4c6a08d2d0b820f740ad8953a2b60d1243bc48b294a17046b7485186120c3424083450d661ea40cb476d8f7a1fda1a2c481144a3e92167c071091a275c0314217a1a60532038c01500c601c465683dd12d2170410b81b3021a5d746194217802a085c6498071195a170488a88c7294a5134247846b193610bc9f38c82842f018c149801506120bfc03883f7195a0f742e08969091a1e8c16d82d908c61e341d8839d0736099463b821704fa32a432482cf0366214484d8223053d0b3e184830d021a30cc0258fa5273e065a10bc3dd0b8205345d58bb310ee158c88a8bb101c606ca038c48d002a30b43d1835b0caa018c14982cf05b60b643df878312a628dc29b83b118e229145d689cf175e2ee45b686f7018e0d143b68265009624e463b82e510da01cc0388b2f14a2085c08582fc948b00542468a37076231c44a987a300c609f4654864909021acc3cd87a9193611b42db8722946f254c00a87a300c60a4c64985bd13d609f4654864909021acc3cd87a9193611b4287944d118222ec8168590944b43fc05d49eb94ea273a4a9c48d002a018c35c8ca908de09f44f58c93294a230c7eb92d512a527ae246801500c61ae4654827d0f061e8c23183b113d616dc64d84b51e9127ae23189eb0a4617145b5866725d127ae6388309061a326c0cb81810b922bf24b4c015027a25a4668813f18e125a600a815719251e8e246801500c609dc3d187530f1a25a42e0814d10e6426c88588c913d6324ca52844321d127ae031827712d205344398823091a1e8c3c689d78526024c9cd813d2e1609940374969891a1e8c3c687830ea600546568d6f0b7a056c8eb882710463fa4461854f088652923d1c30b091a018c1498309052209dc00a82ff05b60b643d186b907ee0e6c132896919ca42b465649698f46123416d82d900c60a4c18482ff06160a4435c83f7073619cc33c839d027a09dc00a85c1029a21cc84d88231192024c2478437086230cca848c828f4725a4031848d002a1e8c149830b05fe08fc63b8223136a031c054975a92d3123416d82d912d2024c9cd813d02820e84132970b19a232ba4b4c48d00c609dc16d82d91052208c84d88c305360a641e7839b04ca24844b3805704ee088c7fc975b1881259e1118ccc891b018c00a8293091a09acac7806312ce0f5400a8293091a0c2417f83ef018e2e0433b89ee92cf5d74624896912ce341a4b4c015268231fa4b3c01500c60a4c246826b00ae00f4436448d802a259c63f8063002a259c149830905fe0fbc185975d018e31244e090d907ba208c24688c30116341c9e986b9138d259e031801505260c2417f83ef05b60b641ea8b6f16ee2704809817913ae14a4231856b0ad202ac056818f170a2da422d85c10b6e09f433486490cca3e4a4a9c7a318ed252e3c186808f4700f413288f0833b038c035419985b60b7c09980a710d901be18482ff05b60b641cc83a10f060fda00ac06305260c2c17f82dd05b227d4230803b03320054a2e826303e201b4122401593ea012c4fa8063052606640378269033a005417f830b047a00fc3d18c5918c6227c0dc80311876033402b8c4f07f611ac90a88070bbe23145e38fa08f47018c18682ff022a27d4110802b007e0b64086896900c2254c51b8099102e287406d8f26833b310402b89731999005603182ff06160a4c11e819900de09a44fa803f061a0b6c16f8115002a477402b80a702660674110815729e5067661d8c63189e0fec23587a2802b0c3417f811500c60c2c149823d0332))) (q (q (ReplayFast.packedGroup 6 0x3caa52ec1c30c1629726a0c82520e2373c11394871b9d34f6014810d156934c601d8dcf049210ec5518f371e7a20de014810d094e16f441b424f9a62373a045cdcf049210dc124824f011638ec0608ef50076195469e8489212601a45518f3c9a7b373c127808b1c7603048b28ef48117373c1248d3d004e024441188c301163cac414908d1a2a344c21b8927272e55c410f848f1d8e3d1c222803d0516196caa785df21261af420996ad1e7934f61278d37811a031a127cdcf049e118471d8249004e024441188c3086e087a676c43b24e925c6a3d805724ed093e4b88dcf0492093c71d84371dea092401380911046230c67693971e8d33b66768248849f25c477a924d049d3496a3d919926f5093e1248f4512e23bd46e78d251e8e34c49cb88c3104641bc1278ec7270a436471d424f9a4a093c7a34d31886e0922692cdcf049210dc12489711dea373c6928ec7270a38ec0138cedad0233b2692cd1d1b9d33b6a3e8f2a92e309246e78d251c76009c4b88cec9a4b373c1158d31007e400c1248dcf052610dc692843b1e56519c04582489a63400c1248dcf052610dc692843b1e56022c1248045086e2324460909b11520a6489c8277277a3d1a55ac46b08662ad2696c6e50bf934a613386849a4b3e8488789ac9a371ab482690be9a1b13645164d0787ba42aa682c3dd1a3d340e2f9923499fb129c2054cf980ce3f1cb2a4ced9e564e9c672c2771ff133863508ffc99bf00dc92c4cdd8032482266cc1611fd93356301863b08e61a4a1c8c39103e933463528ccd87921eda662c16123ae1d6caa04cc3948a0a42660ccb5184d32de6138cb7196b1f2465a4cb78f822fda65ac7cf185532c63e087c717d932be88d9372995b054c654d0392129328e05f945a993705a406091dc814b05a4130803b0149324e3c0916698ff16bc287854b1fd2231ca264c7d819a4792639c5df157931c641e874a98df2af4845867d0ae931ae9778fa098c7057c8484c5d896a4a342fa85ef232a3e5262cc037239610343848c498ba617f2622c47d0d6e1ac43d486c89883174491a4c3b82f24ed2617c52f2a1930b6134941e97e74d949d54bf190d622fa5e3d6e9031e1da402a95eb01752ef631d90ba9773171429192170f521314a53963a97674aec00b8aa29763063c2d34baf802e10325d6c52b0a5a116423e87a90d72503434286ad0ef64c7a5d5cf37170344d45244b6d8b7a5294461910b20de474a5b5c26916d31e0ca064b35a3ae20a4413908d1fd247d422596a4965f47d4ad8814c9613053c8764b03951602644dc4aff82ce52821b7c3430246224c1b74afd8416176430b4a75812620a4413908d1fd229c68e8865e81f303dc07c80b693e71f044f94a5d8c9617722bbc4f30aed294607e81252439292e53084f117f5292622e939e948b02e41e380b68b2f00d496280868b2b165c2ca845a946f17e401e81f493d7118c3c0940c93cf10cc235937692d311f487c49678b7e5a424aac4a101fe03624a9c039271d21ae422886b22f524be31e8d688233208c04880070231249e0178fb1088a55c2478c05708f610a2451c5ff2b49214618582ff048a2142440d397118655c47eb8877800a3f42438c47d2265214616e82d90072099c0f847a384423fea36ec2dd05be52aa333c463273d166e11f808087570c2c17f88f10756096c122448d844631021d8c027086e41da1d5c2dd05b217e40fb42cf902a08f621b8fde80e709dc856406f9fa209f4036d1110531018e2d78e40802b0c2c17f830d00c60a4c00a806d00de5d740638c6300e621b401e8cdf047a04544aa407380da01bcbae8c6300e6015c9a08d3680df5d740398ec3002a018c14980c7059e01cc1d59397091e4fe4244821f0b5a11b40378c4f1a62424c8778d2d0ea6461a037c469088a0c241868057274e24dc4368277004a02448678829211a426c32d94b505360a6437983b1091a01bc21686670d3a116c2cd819709d206a40d3812912c9199e3108a0e80df0b6c16c86a10d56279c4ed8a1506ba01ba246c057125e10a21d5c01500c60a4c063807300da10bc1d58057274e11ec214886d04ee17fc01280911052426c48982992cde0ec435089c7007a09ba1d8c03d16690eae4908437189d0c8613789a4859f01cc03ac63d1f6101ce031829300e60c2c18482912eba00540398ca900c60a4c0638c33274e4e446414073802a018c149848100e60d1403a93a70172320c0258973186501d606380a72eb501ce00a806d194618f4031829305b60b6413b807300ea31dc13792071fe223f4438901f10320a6c3a994a318fd01d600a830905fe1b7418682df2b1e00f461993b30116015c64140738c7a0b7416c88c3119241bc7eb909b0cb657bc14c85df18ee0854038c03d03ed01be1d582ea80db01bc41188c310a201c43d1848d00c601b4039807507620b3c24585c104fa35ea167c44308de11ac69e8cc3052b5684854407580da01bc41188c310a21e8c00a806305260a5443b407380c60a4c18482ff07ee01bc41188c310523f7484d8851091a0b6c16c814d1af611bc96a887719ca1e34132839a80db01bc41188c31052426c42887a3091a0054031829305b60b643c190c1124201b414d8299079e0e6c132896700ae4e9c23d886d085201d4063406d80da01bc41188c312422144860944b00c6) (ReplayFast.packedGroup 6 0x1d1c3da50b988de529285ac2e7039d3f6e2408fdaa1630304858924d0fc142c631e865501820a4c12490b1216a37241fd90b90a1a118401d9513125a103c206870901be374c240845b0c9e17f285ac0c1274e09dc31e9513216a36a4867cff111fa3eaa85cc83911fa42e46e490cf0fc20a4c230892d231a3e82867c0c11452005c77d80df1ba542e64438fdd01824e9c13b90b5aa26481c6d450b188de11ac6e994831b91425e3c08570a11316f49a4935c8f5b1eb41e385a6a0ef114c9be41d5805601820e7c1d5000a073a830d0571d7208ac6d750578446089c6df5015907a3f5cb6e5013868658dc0dc91852785403e36790149ff717540e34f93979a0d745f646e58dca1b7c29a4a71a21641bc5384f4b805659522edc1c70dca1b7c2ed96d49e8f403c1654f259e4a2d6c30e8b5c9e4b18ac3128c2090d721ac4834f1f9a22217c7e14f19a6364b3a788d31b0cd649ea783c8a92c853a162de90f29c831acc356820f0c2d371e22f8f2292db4f8c4b64d75844e06e471e49f7aa0a24824f3c9e71e4a3c424f3cf4b1e2239047198dc7021a054c7c99095104e208c88a88c31aea3c7c4f385bd1e0e3c624f3cf931c8238cc0a9810d212a209c88a8823118635d478f89e7086e26344fb85c302f135d6a4785b708663d1c0d649e79c8238cc0a989e71e32117478890951042209c7d991151e4a3fec78f85b70e963a14294816b236612d46e3840d021a00646ba81ac9ff73c447208e3313ce3c647a58dc71e0f2ecc9a08f069e97279c82b4f259c8238cc84a8823118610bc7928dc720c210f4243846b1e0d3c962178e411c664b3421d8f0693cf3c946e38f111c8238cc0868f930b7a279c6568f47acd63c1a792ce411c663d2c7884e419ff61b1c7888f932026371ca1c84411f4239047928f471e0d3fee7888f9323ba00ec7fd91f302da3a14230803b236612d46e384131ae23c7c5248a251e9219448cf4ffb9e223e4c78c8ffb086e10c46e38d731e0d3fee2de8f9323ba04f483b8dc7005204347fd94eb103d41de2de9439088227dc278804b19bd41862de9057a3663c6281cd1a901d540b6b9c9442a02700ec7928f11202616f478c8aa323423c1a809c10d1e4a3c44363843723423c1c21d8a4b1e6d3e4e7c98f192366404c7c98f1929de031a809cf931e323c4421784411b8e031c01d8aa325423c1a7c9cf111f2641847fdc5bd0052043421d8f071fdb011455a4f939e2216f40ab8f931b8e031c014810d1e6e129c21b881e9f2702fc7198f4b9a4611ac2368f0725823c7a7a3d46d086257d27a2d16114913cfe21a92cc9e7b16cc9ee4f33896e3d22796c089010a013c9864f2b851e3e92126d1d9230a0932668c5a30b4a14b466843498e6e1d9c9fd83489deb0cb4a704ec78d563ff2746c2d9065a0c6a65bc10d2ca532d622a84570ea1309e65b8c27196a2fe2720c051087a00dc90d808509be3e6cb624e3d87f60114219951e9c7700dc70ac43d00a2021a6b8c1811ae132de3cd8cb699631f2465840a588ce02921d5c03d0755060e36e92e681eb060c07a4e1184ae42c26e8c3fb24f129762f88a5c96d7119c5b54d7b8a4a45122e7c5310b9d35cebae93c89aa31afcb7b4799802e1e62498c0151aa1157e22f89308aab157c2aa469788ea1a5a44ac15511293466014946a976f00a45db4d17ac2250fa560c45f269d22d632188b510cd1f863f0824894571d1c22d497788ea56924abc221004e4e6c7d788250016530a3f0c7e112ae374401b8aa31e7e1f844ab8dd12582022c23689771a4638f24bbc7e112ae374421e803708f6346468b942a92af1f8468c8d17087611ec9f38a2d11e2022c23685b712ee3cfc2878ac108c23e8479b85d1094e137c26c923502ae04349188a2b12ae236c0b988390a664b2a560c7e108764f9c04589771e7e11b44578e3c92ef1f8421d93e7011616dc23694ef1c7a2b044bb47e19e5a10c43f091b31e7e35ec71e9439094e11ac24488c32216055c2de92310a96022c28a8dcb1d191f867968dd1008a10cc23587e11af638f42308f2d1a32345c79f8d73096a16b42db85c10116347c7a491a11e964b4426294a69af73cb40a98d7b08d646cc79f85bd0862186a6e7c52f031e25a26bdc9231ba135de06093849aeb05ec09a4d73849234f60228d3c9ae31d2c2db813f021a4b226b7c8bb292522ce31d88b29ad70fecb284d6588fa42e211dd3db1052208c253908d11864f82045c08b047646cc79e423b811600dc124823b1c7635944148827104642347f488c302b652942de8443088a11ac2a58f2b094e3c8c22f93e11e89359611d91d71c753456af688c89a275424a24844f23e108ee0458d13017e08ec9e48f2a8477022c03c8ef51a2a35947a280bf04fa4024763824908de08ea6b2c08b08c2092468a8d65117a022c68980bf27923cac1248d1500f2580477a4d6591fa230495b911f272d34567a3808b1a2a344c698c0bf009612048cc93132de5093e05f9008811709246e7824f1a623cac022846b01161f8479e4d4180560884032408b9a623cac6a08e3b01163d146e78d151a26497c25a8ec7157a488c2fa85ef1e8e46549404d31849e35046988e3a9a83373c1248437212a208c4618d411d8e35940458f451b9e092411593971dea4a8c7a34d659a823b1c412907101163d146e78fcb19da)) (q (ReplayFast.packedGroup 6 0x25c86082b91633349c541c43b11e10ae616e807918aa28d431d886719c622ac669906f231a0ae245ac3fb08e622d215cc03d230a0ae4ac54a35812e27a600a8d588c3f0a4405d45cd804e5a4a27fc5b32a31123647e88bd19a90b7604b801505ba085418582ff048a33cc6ac804b04fa0a644398823212a322c019886c85bb341c16e8097002a08ac62a85cd0d850ec647e8ff1295d0b766838015012e1b0c04b8d59012e4304185830905b209f41488b2516162cb43398b2b0c3e18745938b3109fe13cc51a80e31651025e1d8975d05ba1aec35c801522b621446798d5f091a334c04b8d2728e620744d8d09b2b3d025e16e801507625d7435d885119e6123435c8d5f05fe0c2c12289b1012e45324d8c47905ba00541d8975d0d762144679848d0d72357c17f86d5200a0c2c1228057012e02e43509166812f0c2417f86dd012e0fdc1ee8b1085bb24c4bae83b105ba005462a803b1362544c12c82c12dd526c64fa803f0dce1b542fe8cd31f4200ac11385e91a2210bc7e442ddaeba456c1d8975d05ba341c36482ff0616091416d82d9045626944d389a9002a26c4131824906ba0d944d587ef137126c637386d50bfa26c466942dd9a0e0bfc185824505ba0b64541803913d207c42ef809904c6456c4fa803f04562c6421b843500ae349a58cc01505b2092486e8817103a41bc84d8661053e0dac1b68a7695070bfc18582450dce1b5416d82d9091a17f47d0842f13ea00fc8ad801519a617a47ef8b19166e2cfc40b881d013241bc84d8a830cc20a7c1b18753079e0e7412449b18bd226c28bdc0151a4d40ee00a8c8a87635d7400a83b1207624c462a8c8b19e6009c31e86bd01223ec48538d5f1052334c3ae908d007a092432d82570bbe562a81dc6bb1a0f005467943b187621ae400a8d5f2eba456c00a8d0719153fbe06380b898670f747f745cd802a0b7416c82150446334c01a903b03e10ec6498975d0dce1b548bd85df0bfa00f436e886d007e0ec46458c33190618f42e643b18762313c99e8c54876308ac8d583b11a4d45ee17f830b052609148bd9185807a58428bdc2ff06160a4c122848d04de45de06389a4a2cf26dc4d9861d1361456e00a8c54891b08ac246514d8ce6400a4f4c0392c21277e4ef835d13d13c66415848a9893167c1e581030f721b8426b4a078bea3c62502ca05140e1f045044085809e0212331c663189126ee3e089baa28b27fca60462f95d22a1c3178ad0a2430eec15783f69c670eec15883f6973b2e747224b579c661d6c7174b4f806a4482572c451089e0ef41df85aa8feb1fd43644a7f8f822c8a2a3c3bd07762b922a2c05d0229150e2a185470a8a150453f4543969e2d5c2a18a8a8a8f151c540512184622b3a835c4b50ae13e7e011849d92aa036424e8500984b41ac2e54c23862e560a610cd81044e384a603ce5902823a9a5afc45f08252b9602580b4959b18b45434a8995ca2b3253eca7d15112b96572862d24fd2b96572862f150528365068a170c562c0a5a5c5290ad92b366118acc94032b7456b862b150124464888c209347119c34041bf889e06fa4cfc1c30dd1151e5a5854716ad162622784510b4d160e2c48583134615f44cf45838afe160c5004ae7877a065a569c05b08f258e2567c1c103e927fe22996f4934345dc1244589941227fc2c489a0950b1c6438d87f68c4f189c60386230c5e2d7253eca7d0c4618bc5424a7d94fa18945674627980e30943138b5e95132b4c544862715cd24464888f9f1809447e3e08b58984729f43158ad29843300c610862318453e7e3148c249e4b3c947cf8c229de7171c3fb4a758eca29d2777c3b906a5389602a82830169081602a80b4840308141004db9885e53aa452c0bf1ae511260dc94e51a2110ce21984491de611748d9892d08923bcc8d98db908663bbca778e2526820922219c4491de610cc12484b523662ecc21d8f371b72022c71285b7021a2292224c44904913be631e8d37a54e2342674cd6b11f9339e328845a995f32bc472481f8a1e524a224c4330892477409e85bd19ce36e4014810d086e207c88f94ea99cf10cc22491dd0a6e05cc09e8d731b963bbc045960f08624d74461910b2462248e2539438889316f429b843319d2339c712815b02f2425441188c321723be42248db91ae600dc8748eef085e11ac30d44498866248c21b8eef08762632219cd371de609242de91211dde11ac2198431090d10ce2198d371de602fc2248e24a24310cc21e91210866092423680bf1c4a34dc7798449049234dca528ef2886710cc06351258eb64492759c6a11f3910ce88f8db91a6e3bcc6748ce708c23cdc7d08709049245147778433229a1f842fc8eb3272251cc77c9071118a4e4c04584b108fa3c628a6d14d23423be28a6c921008a3e8479b846119d2339c4629071229a022c23e915b08b614ac29691cf047a3aca8adcce919ce480a8a6c46b11860fec69b96411de54516124911f1e6e129c6dc8437224234dc7799139a726230c88581572461447e230843b125934de69b8e250076447c69b8e2529de105469b8e2508ca24b469b80bf1c4934de8d98d36a2434f9c045511f95463bba888c44b023d432e9ba815b219543fe7eb91ed04fa43e600992ec814300cc05f80a0a1d3120402591990106021452280f9297508061008022a1b7) (ReplayFast.packedGroup 6 0x531a373c3fb0dcd28d65598a34a57b119c95e50b180f242c2660c3cf1981220e6648882a50311e4940411b82360eaa3f5c6fb0fd5016e23c805a8abf4fdc2af510d88f244323d5d4a90f55526e05395c4828f00b40a3548788a256629b4cfb326d12eb62288baca8e300b4b4a546b886a53d2560c03d15814bd622092f498df117463754698052543aa33c46f132944f6015913c94e704fc5395459913e56a2a2ac3fb2c9d50fe0ae9592a85f16642e543f186060fc2a15c1e5047d1bde18f86f6857f0afc1998e330d6d0aa619982a8a28f451c7e554298e1a0beaa13c4e10b55509600781cca847085408480809c7b06e41108e3ca0cf41c444b4ce788fe14b46734a0788be281a0f5c1db03d6008a55dc30520cd181e303835d06d62aea62cc45318b1287e22e84b5143d50462948928a81b1ec474442df85be035ca29441f883e184aa05d38702f2265aa00c46d2aa14fee0bc862f270f05549c353f9a5ce410435653e7802e006426384a508aa109a9f1c52b28a54f4e38c85008f8f2e7c5d187c717292fd65fa8be90f8e2fe29e4c3cb1e554f1611589b4a77b483c22f840e8baf185c30c85d70f6611f435953b39e6e3e8425385df2cda15429d6c9211da251347674f2d806e1104796506da0de442c2dd875b2d6e47d215fc333057e41b21ddc3bb055e449a9c7c26321154e1e0a981571c7101360269612976314bc23f8bb0960b2c14048537d877a0eec05d42a987760aa281ec38720791fae3f58b2aa4fb11c4287927d0b210aa615483f6a6f715ac808536f83c2516215ac333056a0fba9a7d4bd0d054d262918572a68311043bf5329a822024a98ec05908594c5637f8b2aa5a74b4c05e52f98e3a083c18d52e78d5a083c35952e188be17e434252df805e5092968c45f08194b3e57e8022974f0d945464b8997122e9a78cc5bb1e32482a8f8c5af0a1e11b4145848123e216440bd80bd007e10749a59392a3e323ac8f852c98c92118c24093f5232a3f6a962c2650d054a8613e91b6a53b06d4b16528d982a305c3e78be8a50310fc305946ea4ff4f149cd52798d3e1fea93bd3c50121496611185df20fd08963ce84750c0608944334ef18966465477844258e3e1c742124c1f886e249a5f7cc1d183e1f3c5f7521b8d764e8290ad195096645849d54ba586720cec2844b8b8cd219ec22d4b89974a2e2c3e08b88974b1f243e28ba4974f2ea45c687cf174d45163c69144a41f4c6c4eb520986560ccc0fb520388961962764c50f0eb64a72736c16d284d332e21b92de9993059c12e908a94db29b41a88a8e956b442c44493870a9d20de55a8ec100f236a41248cc91d8a10ec21b88369993092403c90b10182332473687991e723bec23d8ec901be3b02664c05d199633246b8808b0076480c76480df15463b02901c46505262eac77d8057125920de41b8f36956b105455a51f9818228a28e8c52f02692ad649a824923a211841498079216224b402294ef021a00a476285bd1569112601880cd08914746230829300f20304858892d23ba00aca7781731106474404548dd8b5e143c46e51f1918e4e4a8e8c045021a16dc55a51a9ae0a0b2a881c4a7220546962d7944ea31b10c4ba75173a2e6122a2d3c52d0f4e32d42d34aef82d64dba570cae115de1f2c56e4ae18f921f4c5704d039f42340c79b5187948a065a8c2cb93221e2d2202dc05b0c2210a28a6cfdb0a4e149497791bca267110423f9428a26345cc24250b78c06419613e94708db7180c13e86da8ab712042ad4fc98bbe4cf2036c06d295d3efe06289749adb18f485d4d5f87d61fe22adc5630ab615ac8ba4d598c921aecab74cf3805e35b22aac4bb0aa9338e2eb861698e716ec247487790ee024259fc765245d2cde3bb86e8966311f435c9132965b02e402982c705925c12168c2d107523efc37b4b2b866e401237bc6f706d60baa594c03704021dfa593c52d0b412c961ca90369647158c2e547018e02534a58dc12706a12c66380833105f10416082940a9617436c824868694b310dc9cb4a35a53611942fc924b26ca15ac95e4865894e31ca428d0032c124772373c64308e622fa371d047132d0b76683807905b91a3e25390828613171c85b42dd9a0e0c24347801505ba3154145801505b2351469393751f3a53dc413817b1a964454a7c42dd882a0b72347cd07002a43046ac80df16310c261848d0685bb005416e8c548613005425a845d05b2023404b86e70daa0c2c17f830d18aa0b7436e843b007a0454478840b0486334c0868153218217f41138fdb0c922874294956f02dd0b7616c80151e7e349a16cc01505b2322a16dc83d0a36419216cc03b00f203049af8c552a2628a412e8cd3126209240dc802b05b232ec1a193c310ca20c489e42d9849224c462a86e30daa0bfc18682d9113e35143cb81150eca04341738a588573402405f8850812f0b7403c82b912620eac15c801505ba24c435f8d5f05fe1b5480283090dc6025c3db90c105b6092412f807918aa28d4185824319a6089c58d8b23163e1a3c3e48b0b05622c4216dcb2506b60ae451a82dd0dc61b5416d82d9057a0b0c5b78b771262037c33286750d7e45ec3c9847b22612c96592917b05ba037c51a4b2586b60ae416e86e30daa0b6c16c847b274e0ac41538b7716de24c435f86650cea44c43c942b9802a)))) (q (q (ReplayFast.packedGroup 6 0x45ae0228029021a45aca4f4fa98d7a3ea2b8cc3cb1d1157964658853118238ac71c8e0b11c20d0caf2812302f65c5613b8344ae172bfc21951579196214c464909b0902455ab79d1992de545ae8b58eca8e2b1c54432c86510f95c262308b6d0116098c57f80a11b3d480e84d96188e2b1d949018714ae0f09bc5ca5703944a3632b80c9731b015bde25380ec824320f47eb8120a4a7192492956f58f323bea90bc4650a46170cae08f49242e467a916c3432459166e05f859aa64b3f747f888c911fa4e5c95b842f26495bb605f8850adcb20bc89e436f84fa0dbaaaac5b72aa9341668289e707b210cab6dc46525d3148c97454978f8a28529b2d3650ad94286850916c9e67525c6a047878f0e3ccab6ac52308ca46f425a8f4908fe2e2aa62c75b298a5292347c5df0d1d17962de846b16da1792b68d6411c395b1619582f2820f13340698106ad830f3c3fc518f8c7a463ab5dc46100f24f34adc80a0ad6f16f4a195423889619728abc033017e012c8ab90fd04ee05ec14c9423035957d61fd9640a5c7003c4cc45e588d60fec24585e51185463e3b2803b08c23cdc20784a70bbe463c43e50fb851657d238ac76521f50b4e7eb906f07f606e47e193c30bbe0b4c7d085e5085e17b638a8717083117967eb906f037218f47e1901f2bde47b49e193370bca17b43ab827b0a224b8ab5ac2d304a55ac613e92ec9113037c6fd46478c8e2222b56c0df1f1125c62338261018225c2682c3d51a095aae01980bf00964f3c9dd4fd988fa4fd47ec845aa78f05749e39500ad2300cc05f90e8ad13442c0a28515266e153c39988131266567c3b3568182124d02963c4410f5225a42c4852d0a564b1ab3ec23b012559b635d966c996b0d3c65a567184ae5b6aaccd5991ac959b612f8777274159ae9d88534accf1acc0558588accb11fc5035655a73620a47ee94aea19f18f486795eeaca741bc24091ed1f86407c28685df0ea6295c2aa9174aca3110493a52018d124ec490049c388be103c4e1867313f5593e297970323a159369cb9643918621de4118fd710ed4e069c092aca4af09f4321925694db0d0c536563f8bfe1884b1dd2410d61541ea8393c293ab0b9c220943928522752acbc215039d4abe232816901ae4abaa43d597290e1dc49a2856eac73099c2fc92f6a8b70d0ca2d424d868606e4126562da41e2af2b12c42f094e23728a6c4612299516e066918a8b37516c2409313009600cc92e9199201228940cb830501f2166a48bd25d08ce3f6c0948916ac271d3c1ab560f8bd23f0ab04c4310db55816417885723f5580e25194529de3472422e8481081e10342f9855b0aaa3bc2b00c5df237957d638e96baabdb0974a0f534d88c24d3455e55eb9af64582ae2c78520d5570e7d084ed157947c62ff879b23e156c63d493f8ab534bfc96955a180ee1e42596c259051603042408b2cab3311644b453798a464de262ec6b918b9564e1eb829ea5ef2af4253846721161a2409e92f6ab07117c91e921b051612044e48fdb241e4ec482092ef062a0c0c18785312a194cce9999392a33705948cd556d8eca19744309666aac71b4c29a50d598e60f5c86a555f8a16026c2845553a6761222a9fd29b04ce492c2fc8a3508c200f432489d719ce4af45d69235164a070c0fc54e18912230c8378d6c80db09f4110806ca40307d400d81c30e1a1ba2401c2d505ae200a17cc70d065a0be28f4c3c90d5640721c9c39329c1422610390409fdb48048e54e7f8a664c4204dc709013536e628a90a8942f230c7424485942e10cc3b2815d0076118467f8d07017e02846b98f0b2112583c2de84851e3a43a4217863d2cce197a242d2b7120642347f488c90aa636e42424a17807611847f6945d23ba3cec75d816d02ce3c6c0188f131cfe06e431e8515019a285c6e08d731e163c04b0783fb23d211340bd88412421285e7f6803b1e763c6c230945d142d3fb601d80bf1b823fb47898c2d2966285c78d4fed817e3704aa98f1b1fda54fc1318ebaaaa700ec55b82692aa6129caaf8f36aa7f02fca9f555faabe11046e0555f885e3c2c7f68f1b24963aecaaf90712c7d557ea3995629fdb557caa88dc121161d942199553094e150408680291e6e10ec7858fed1e01557eaa88dc1211604f478585bd2abe129c79b810d00523fb4ab1c43b1e01557e6e085bd0aa63fa44638e84aaa704f40b38e7f021a00a428a8ecb1062237ca888f0aaaa3118405050899e16177c55e84a71f42422421982632a9f17a475d50898b7a10bc3b2815d10c24222aa3d44f08864f72aa0c4a7289154fe68e8dc0aa471efc2e54a179a3a3aea078c7c50f92285a076c0f1000603b28d3d1a728cd0846105821100454fae187805b0f79189e3138ffd27d5547e85f8a2b0f714d2e235934b1241282eb028a0aaa1f1bf425c9448aa1b065c9695505844636d2246c48d256d41a60a09068a9eb4c349a05279a4f22002a79c43d145953ae11582271d7541d6013907521d9434e8698920a9cb05cc0b8809907354f4e38f93d2a6974d2c20e54d384061ac24eec38d13b9532600a8cd2a98f43dc12454c182ce2adaa5dd1710ff152b6183953ea9571c64b9354a3860e0c4c1f743a591524f621a4c3a506914e0ea2e817297970c145e54cb7805232da560c4592705046e08d8ac09cdb09a473653f784be) (q (ReplayFast.packedGroup 6 0xd0c9dd925d04ee05ec8c54123868618f409f88c311823f5c80a812304a605fc0be81ff000a21bc1718894919f311c6e091c91469204e39d80f30c82119449088c320de195413680a11007583c6d3471782f65b72079cbc500f22f445e2864108ca03cc4448d7123423e3cb6d8d770df3194c8de40f38c822f4409f80cd178a14dc23583fb187a0114a4f916b1ae200a440b8815105e20f4454880328d24f047a786f90e2e124430084ad119e235c40980f32d3530f606684651aee030477d902f1b66028c01f817b006206e491687e097a34d845e2c64123661cec5e2864108ca11ac8de8dc3008a527c8b58d71234220542538f1b1e4222a467393c1097a485a5e2c64123661cec01d8641185a10cc2b18015237a17d417d8c3d178a0114a4f91a1102e5b9475f4bc5882a51b42f785f5188e369c6e2919505ce180c5e88bc50d8e101c7ca4c3d944a45346238d7119fd30e6a398f27102d1cee39d86411f9246f2526c22b28751cee4e982930c821cec52685631871293639d8641149a30e68d98da0949b00ec3208c2d236646f46c98d970bbe088c4bad40f29f650ea39dc6412366190400a89750526158ca0991c908d6319c6fa8a350e7637ea51ad1bd08ca2e044cfcce71e8a15ae26292168ac752cc01d84652536492c2fc8267146a158c2b592210e321c6ca5186830c921fec3634975852619044ba94132dda11946fa91bd2db6174c94b91ff1e9125d63209413236600544ba846b2daa36c485b8df692eb45345128c5e92871924b928fda8e77180c92b4641843a00543208fbf0e7633ec73e8921118620f43a591331e251cee39d8641149a4cf239dc6410e76190410e846b2e523b9485b82231f124eec13b90d305312336018943b05ce0d0c44a88728c83087432082d3101725cc6df4641802a0874320879f8076118423583fb2cae1b6c99e850d0bbe104c25884b912e6316c6f8848122c5190610e86411d52367402291a10456527c755881d20e2426c4628bbf1d5a2daca1d8e8a8c830874320801510161e7c9c782630076492c2fc84a7096212e48b58c5b246e4af43bb8395133d202e0b9929b0f3f274c6f74641802a08743208daf1dca336c6b8916b23423b8c253962d1dcd1906149821d20c2090423586410062033485b8e3d1bde37c41348b6b1be62efc2e088c310ae5d7a320c293043a41841208015007611840b9908b04da233420984a709720bec09f916b0c8229da388d13b28751796405844b28bd0ebe17d8b0c843b0874169c0c112e90876169821d0bca0ebc23583fb0a2a4d743f98711118647b46e145e5843a0b4c2f283af8fe61cec6ca421d85a630fc10e89d30b7a0ebc39dc461279a02fc9c143af88c22484461906f007211ac1fd8c3d187236841d7917f0db647b47e182631b4a368c28785130a2255f42ef85e70bc222dc3d495c312861e7c5cd43af9b2e53846d0421d987e2484464909b118620f488589d308d60fec28a814b266e484c8a59233075e16f4ae6817d094e12a425594390e7647b4322824b18ca0a64a5a8879043a202261fc9211186442c4e982d308ce099c00a85e50b7a492cb1c80a1187e48da2f2c2d31242230c23583fb0bc9248e31c90ba8bcb145488593370c725cd2169c2d30bca39ac4918e811aeb24844fbc5e92675248e16985e500761fcc8c08d948bcb0b4c23583fb0a2a179449189f71d79248e491846b0e21248e01880cd0a2a11ac1fd8d7513ee370a2f2c46b05a61794388c5bd26ba230c88589228c6f275421945e58bca1fcc6d345e588ce341c23583fb0b7a4d7446188c5221620f499b90712b9a1d2c31c9473094e3704623975085a75d3c2f2863705a639d449088c320de11ac1fd9609203e595c73b853b0a7e455a169c921118620bc42b84610066088cbab88c1115211ac2de90b705a65c7c75746379242230c88597628bcb274c49088c320de17946d0960f1b2517964e9846b07f614542f296571b65179649088c3107a0fec235814b2466033401d84611192203484d8857105e442c11191fb0b7a573425384a909562af42ef86370c661c4430085e52d115d3e233974f2ec2119c0b98438aec716f4491c9232b995d8613480a0ae9f119c4e989211186215c417824100765d3c6c9803104465d5c6cb82690b7a5d7e6888b170bbe570ababc03102c60b9ca1291faae9f005423389d31242230c41e910b08d60fec99b86392e9e310c2de95cd0e96129c6d89751957a11fc98d845aae9f2484461883d029648cc1fd846b019a00ec23386551192203484d8857105e442c11191fb0b7a573425384a909562af42ef86370c661c443009688ae7f092c14c51fb85ce47ea385c70b15793c9e0188f26ae6b4a6c92585f9027a129c91f92bcae6711044e157318c92339c23e868908b60e543c4852b133f267c0fc572f9bde25c46f857298066460605f84671e764602403c149019a06e41a18807107e2bea993d33d264d4d4611190d328760a6413b827d27763d02993cee52e5237ba466c5df119a50ec7628dcd0372011411e802b264d23362ef8875213641c446688c926a2123c2db972f008a08f466d8ee7241e3b8ab97cc5b1be2483c6f65729808a08f440b88571e955c9e2de8714ae3f10e409e9156ab6311f4ad8517fa0de482c8bf906cae3714b422d5203a4062322a74c47f29d1) (ReplayFast.packedGroup 6 0x57b4232843101e614a40b491f3014a46f42ef900f267a12d45da85c92b4215d20bfc431018a03cc65180c501e605a42948187082a03140798169211647740bf889f08ca07f4a5983b283fb05fc0fe82fd1b863c849118ebc85fb03140bf91bd0bbe07f44b989212e7237120bfc0c501e6328c06280f302d214a40c380c501e605a4845803b03fa227c294846502fe1e6424091c908b646f40ee802301ae45844b98c4683fb07f406280f3113e05a4232841523ba422c17e94b325360ece8de81ed03ca51b48e48529096a46745da85750b9213ec27c89dd0f22421419f86d7293656aa17ec0c501e605a4294818703fa03140798ca3237a09040b485290d860bf49ff9185150e101c5da8b4d09f6038451e42fd818a03cc65181fd237a177c0b4852908ca2484461906f256e196c330821d0c721d4c8c2947f08b507f606280f302d207f406280f302d214a4235879902fe52cc1d982fd0b5a2ed21d9c52908ca120422d86390912230c83796010cb50bf63f083d5091e2324465909b10a60a6c13b8fa502f657c20bfc0c501e614a423281690902116c327908b04da46f48ff817e843b08aca8241fd8a52061e25a8c6e82ff4a5c7a140c5830e01e4062410f88ce0282062c1870862043c32080c502fe118457f96511e2a1f846e580bf02aa3e0c2db848f1026455c361418782fe24d4218810f002a1904062817f08c22bfc0c385f92496099c93a95c309b64d1c0fe8c5b1b7e37346f69237269a0f542db92bd225e2e120fec17f018a10c4320810f002a118457f8187253604f492584a704ce17e401c8045234200a494f810d102e41c441788c501da03ac5df82e101924ebc00d968f040209141839237246a4af4299876f1fb63e320c3cdef1e2a1f84022929f04561c42087c17f126a2484461865508d60fec230810f017e47b4409850d0d8612049dd869d08b5043e06280150f3e202a062c17f08c2043c062810f086211ac2de84871196214c0bf821d2ca2061c3618836830f11840ab85bd009602849e6925d02f604940d681e32d01043e0bf89350e760054230817f08d610c410e811715fe16f49ae88c32216055c3f98187021e1f820c3c5f9249649d4b1c95c3094e136c91b93472462317a087c7f302ae10c4235935d1196214c46088a91192426c461910b0b7a10546308c651b8645741ea961902f606cca1d93f11bf6042c08781fd04ee0ecc7d282fd111600fc423841d0836061c3009501097e1d643b186ca818b03149c2473b82fe1cec218821d022e10c402e846b07f6372cb2c97088e7705fc49a89211186442c837972708c205fc218821d15fe11ac1fd84330fe65824b2b863d1ba6143451894c5031e25a468f417f886205fa31bc7b30d6515ee28785af0af651320ffc34f027105fe31b80790c6e07fc0bf80f301be0304230803b110628a499385df0bd2104c7d095c32e5e3e0c08685b709ea25e231bc0f303fe1cec05f93cd02ce18dc07993cd02ce07fc0bf93508e7700ec23080f302fe07fc8308d7510de36fc6f7803129821cec6e6486f81e605fc0ff8d7520c251cc911802b102e2074838882f10ae426c462810d10de530444a843305ce5094ba24895977e123ca1d85b71e82347c6e7808a90df2efc7c48f8b091e16dc6e78f828e770b9ca1d815510e6215ca1296048e2f088c56c41ff82fe07fc03c89731b5d07fe0bf8eb901e605fc4e98daf1b964f3477181670b6e3b1424783d51192426c22090a082ff03cc0ff873b02fe332438b80c51a1e27543f0471788d64d74462907128e600ec8fc80f308c2222444180c1205e12046fa91dd0252116c31c972c82ff00ec079817f2d7602fcb99417f8e7607fc00a803b08c203cc23585bd26ba230c46488c5221620bc42b8fd7213641c4a39886f29822254219815d05ce00c438b817f0016002407784a7157a177c4cc4717988e4ac47ed8dc10a6214cc38b88dc912b00eca6085bd08c2088ca1d8157112a52bc6e9489598964ac47ed8a310a6214cc38b854a90df090401d84611b86055c01893ff2eae1f840b38a812862570a39dc1ff00761cec03c80c114521fcc6d9473b81e607fc01d873b10de02fcb9986c3102521be23080bf014210e448b95b88e7711ac9ae88c912261cec3f98da72bfe36d239dc46b01e64d74461910b002a00ec23087f31b66310c9588fdb02ae36c4298853324621c5e977917c83ff11ac2de930f1242230c83780f30b7a442c38a86550e2e25cc0ff86c30e7620de05f8813888227ea39dcda72c1236d238bccc9106d07fe32a80f32d7603cc4b9846b0c7a5314b968db71b9e36c20bfd18d1b8903ce320846502fe35dc320873b01e625cc8d98d9482ff25cc0bf80f30c822484461906f2c1e46cc6c9417f8c8211940ff8d7703fe05fc079864126c239d4018822728e6030440b80a310ae06e43f082e385ce07320ffc0f30e7632cc740817f002a19048d0914d1d0505fe079817f00f236844b880df1b4505fe39d80f31b2a46cc32040f392e619040bf80f30247030405140f382fe1cec07980791242230c7eb883d216207fc06f8c6918da048a0ffc13f0e2e40ba0bfc0f30e761904232817f02da2484461906f087252cc401417f8e7610cc079864102fe46cc6e28343264a5484005918c82ff204c39d843301e6504c09f80cd002a195432088cf0c7a))) (q (q (ReplayFast.packedGroup 6 0x29423583fb11862324462906f2136011c2608c91192a362403c889f23da07cca19901f0a2e179c2f0804910f203d413c8819029a53fa260c46b2be9011e05280e7008e396cb288d8883e71464323404980f208a471540479196214c46088a91192426c1fd80a51186442c218846b0a264f543228585194232946c680791c5e08a4023934b0836181426081f2808f02946528ca10092011c0f9c50f0b6e055ca8884ab095257f40f945858b0a10c451180a501ce232484d85850b6e27b456cd65101cd21be132886e93db360461b80c70902466451a86b90b9636441ee829f13da17e410a83f515764df4b3f8265003528d64ee8a028b0b16dc218848f0862029423583fb146a1614b2c8e5c946b029451a88d781be235a51ac8c9122602942358a351cba57fc7154a35814a230407383fb2616363c514d6511ccd08a611483db053d277693a84ed2495275623186b924a526668e4803d14ae58cc82a498f8b5e5ae2473ce2f2ca236023f9c68f2cc11f5e28a965a896712cc92546258032263a25fc64d2e351066325963285d3190caea40f38c864a82073c0e7014a4d4c07989731afd0a762e386c881e7266405280e726a60a7470f8921118631ec63b846b07f600dc25f80e726a602941748e1d13320a7449088c308d60fec70f8441083203cc71144199c3e373c20c42e9933202949a980e7053a387c49088c318f631dc23583fb006e0ba425fd6531c350ba60739353014a0a7470f89210af20ba44614419ac8e3802174c46b07f65b4214ec0a501ce4d4c20c8e21053a38742db8d3d05d110668d082e8853b4d4c05280e7053a289470d42e9814a039c9a98d7f2cba0a763f9843108d64d4c05280e71afe4d7446185bd13320a7470e847d18f631dc1fd845f05d24ac4700429d933202949a980e7086211ac9c988c111520a7420c8d7f27b208ac2ff89dc8833039c9a980a50832388c218939300f2384c1ee89990902012c14e82151192239c2d7864918f631dc4ea85ff0c4a1f5c3cd86b7051e12fa4eac0e726a602942189393118222a4461883d133211ac20e8009090231ec63b92f502ae4b6c700429d81ce4d4c052843127262314838829d1afe00a47e9429d81ce4d4c05284191c4610c49c988cb10a6232484d899900f2012c70983dd053a09dc7d2817b02ae571a20cc431272623044548999014a4d4c235841900ba4f642ff89d5045627764e48c2093ab029423584312726106446088a927b217fc02e89990d72272412086ef818e26d220cc9990d7219240739353014a35fc20c9353014a039c6bf804b123e120410a8c7b18ee1bbc2ff84bf0d611bbe9a980a501ce16bc2189393118222ec20a846b0a1e230c48f8481115220f463d8c77083a0024377817b0b2248443cd8e0127f24b9c359919701561cac50546ef9afe1204025821518f631dc05e84bf851a53d220cc9990d7210c49c988c111522324406909b11861924052935301ce31d463c846b07f601e42408e130a261cec322829f07a60f6c20c85ff2c75106620e84190c6618d40248047097e1bbc0f9499981ce4d4c21880a508d638843019391272e35fc464891300f25694709495b83720b8a467ce65144a397a073d33501cd144e289864685d3117c88593372b9a18e4253927b263650b2073d353014a266461b88cf01ce0054218846b082a27546c5847f12b6037c2de935d1b1e2324324828b0d76559cac188e70d66364412f879b05d2360a4adc999014a4d4c4ea8d8b01ce117c467846b07f6360411189211186232441e909b12b64ac46be93372e7e452a4add353014a26644ad49d59332233c073843113ba2754511c64909020a2c4e486bb23e21aca4eac4312726230c2879353014a27524eec8cf0b5e15e44cc80a526a614dc0738d810482088c4ee80c7135e26d435c85ca93bb4d4c05289990862233c9c988c30a1e27566e88d8e9333233c073843108d6266401b845f08824b4425385bd090e230c8858fdb02ae4b5a4ccc999006e039c00a9353014a1054220824725a251b425889d51956599473149d581ce110412384310c0630143398b909333233c07380370862110496884a7227125e6977840a919f4d4c46780a51b12039c23189791fb614a46be86552e06362c218941292f34d4c05288cf1b1e037c05288cf26a6256e6c7860308d641946c048cf80f2039c9a980a51242230c42b889f0446091c2ef80311a21091e22f914881cf4d4c05288cf1aea363403c80a526a638bc49088c310ae442c1118431088216f41238e6712b6420c2ef826f0372073c0e880e7171d256e22084a72b9a383c0ab92311cc2373c13786c91725091e20a868d0c061b0c60282471691235e03c8d8e919f4d4c0528d75112a396a45cc6411cb9161649088c111522324489843108d6180c31d918d25261a442c2895a913f46cc7154895a3663632437c6b92251211e2e49096906f00bcab8481380324ab2405c4a70cb21ece2ef90828f3f4a9c41091d68ec701e46d847598f363a2239dd3d52a8915263a9910b0a91124e24988b88e2316f40ad953c8c8346cc6c74601a0de442c3b290bb02c6288a1d9c82326e50bf63bd868083fb06046dc418782ca5bea0bfc649166103ce2dd848b11863c6483685df2a81031613a89c6814b05fc062803b014a0964a58956101e50296062817f0076) (ReplayFast.packedGroup 6 0x3e84ae184f309720bec1fa8241008e09243aa88cf06da04ac0b9436d87ea011c12488d705ce2ccc53b836d1675235e76c8ee102c616fc500412b827a02640958a0d0fb7269c1b289a88eab36f46d68deb05ce088c1eb8b328c8300ec914908b05f60fd40b9853302561e4c5bb460584ce19043ed44498076119c3248481008e0fec20a826916d6530405087db0c0a4fd434293a10bbe4fe432293b10f72483c4fa94c905ba32ec01f82230891181604b846704d202843ed82410076530455b8b6b1fb6011c1fd8605008a233c21a8b130eaa19bc1c78abd2b862c4427a8b17035228ca3aad5491642177c2038b150eaa2c5c2a08ed908923a723aac6490b9613e49078595163e29fc6b046058482011c3028de31b5a37ac111803107ba16fc14f94fb2ebd1b2e24090fd087204a40b945eb8bb6153601182e5894603620e8ca8b14f20d9453b40cf8c9212040238e291c9e117c93d850d0d9638640e88d8728e62054454881d2136205c42b910b086a01140188223008e3234644864907f606e47a58f27039a178c2f580cb019e033417280db01ba38249588e5108e24f64b1f82990d7209e472b88790b621d542a641d1808e38a470c82230372091c0188649090249ec6458c8f0bbe483c0e88e5110aa3ecc959959a8d971924240927b0a1a011c7278c8b1c52323c2fc924b094e1b2c132824902c659446c380290456225c40b881d2216426c91f93fd2b26395a365c649090249ec925849b007a17e422f86410d1248049d88bcb20961b2c91a48cf8456089c75b489589021a94a8f83cb220120667ed8ce727c50b6616c935f1ca620464e4871d2b05202e02392a326be394a3edc4612116120401e8ab30bf2492c324922925c249ec95e849b0d724ec43c98b2515fe006c0fc8535038254fc18382448e6b2f2c82586cb8386177430686479d1a07e2322c30f20824132320d6512aa2394a302cf0d1b7a043c71445ed8c92099497045858b92571229fc823029e024a235c5f908d514f632693448a3f0834969451d8342262a289c4c5230514461a68750898320c4249c2e101d910c63ae87da8427084c986414d89621032073ccc3017102965708abe808f10c49ab80a5029a011c4b988d6808f039c0a680a5008e25cc32040e7808e11740a680e7014a10548d984b5018e492ca0d86c30c0651b4507446b8f1a4b1216ac4632a35053607382d50862053402380a5090201e4260803d0a222484461906f08d60fec249451188ba47242408015194e39846c684b5283617cc8ca93ab22c201142358d71253e383c40a8f071af5130600a80470a460b5403c84810862039c49088c3118a41bc83884c10a22170c86345119492193c31c91c9090248542e193228983011c0528d212e05124e8f6850d275618e4249865a85ab011c05282d523665c0216ac04701ce00f416a84938bbe46fa175c47d0a464de42e287850e3e45d216ac921118641bc0a68fc3008e02944e98894829b011c231801501ce053435d923b049717dc2f892c8829b10c42358489014a039c0238a2508c60fec0a68fdb0a52504c12542a984ca5bba125c047014a380c4e991b31af90536464909b118620f446084630a6e00547168c9f1fb6143429385250a5220e4a298e0d13aa04fc4678afb049605320f9c52f13ad042e32486b90d59011e4b9804680931ebc43d4047814a011c0248d89086211ac9ae88c9122602940858d8f0c06037cad28d80821710c4235935d118641bc05283fb0216363431e93371afa373c6c8875b203d042e218846b26ba232c42980e7014a042c9518d80821716f414980c7146a1ae46c883dd0d7211fc2de8c37002a055c0d7803d24964ef44ee817b09b633441a24049808e07cc20a8079014a38ac49088c91226230c7eb883d20de32546488c9708fe0054073846b07f657fc72e80490b5a170472f8dcf1c16042c72d91ed1f86407c28e851f0bce178496394ff02f6411cb6e410b8f52192435c817f27f209dcad7886f1c710126052846b00f238ac49088c9122657fc72e909b118641bc64a8c910096039c0e483fb00920d6c56c8e5b23da50cc80f85e70bc208a439a84930552382c823851d02150aa6715818f1b9e0d148738e5e8093232484d8e2b2bca38e40c783d5009107ce02381f3086211ac9ae88c11152232448988c308fe01e405282a91c62180c9498dd10c861a4425e850d0a2a1e6c2d5818f1c050aa6218846b26ba230c837910b0b7a01e407380a502ae594422088e7055218f44f38b571016479a154c5c71b9e05c4565429d8ec2179c32c41f388d610c49ae88c1115217b4464891301ce072405283fb2bfe07cc514804707f611ac05280e7002a16f4218935d0392230445485ed03e6055c03c965108820aa40b88acb053a2b42154cca7088201e4025818f1b9e0d147958e690d920a341ee8be5261a0aa49a041f3a6ba230c28988c921363f5c837910b0b7a474c31e91ed2866407c28885e70bc208a429e853f03e6012c08541f385aa5ad2085c8c92136230c41786cb10f2204408540478862039c0e480a508d60fec0238d8b1cb2327464c85bd26ba012c03c88c3119238b4885906f105e426c56c8e6123a647b42899433203e14442f385e10a7a14fc43c86cb102208a4085c2eb01da0424085934104f24832024d7150535011e218948f0b6e)) (q (ReplayFast.packedGroup 6 0xe4133941f13d60fd40238d050c92119c9cf94b112860c641898d4d032e060457a49438bda0aa494d80a904ce119c333cfdb2882250a154c2a90c92199c05442a98552011c0548463138626ac70449c3808e0aa40548e51191638a42f681810e9604fc7d988490496270a44bc09913c117b6054846313560aa40238649112e38a475b8e7b2db6166c2f68a0d1e15225e15480472366225c4eb8cd319ae4532506cc71102d275e3248463055246cc44b939f008e27b44eb8d4b1a9a45324f6c03b1859275e02391b30552225c4eb8cbf197645324ebc04723660aa444b824913ae00acb1b9067107d275e62b8c552299225e02383fb1c32361c70480450056225c79a88169387571c72b42a9855246cc054424b93aa1ae412549ab8a523f6a154c2a9008e02340638dbd19ee341c324845f01524e7c785847118ba497c4f384351d6e09043aa85b90bda26b44d7881509f222a47ed93d90a4a149c2ff92ef22cd0aa604680c7055207240548047235609043aa864908c64e7c4d28c5518ae317425a8deb07ba567c4da89ab10e619dc1fa883d1e86559248bc2e7012a53341b942a98152011c48b8dad18aa315c23186491fb6143429285290a4e514c6cd82a9198e0d0c12449178152118c023864924be334c66b8c5d21e2054c086939f1dc2206c76d83dd222a16e40d948119176157a3accce71fb1164622497288abf12040bd80ab0eb21642224c0bf122d02a605480470abe20446f184491e124a8c6798ed88153195405448118abe011c22480791e1117b602394731b79157e4e185ed25461aec32a80a9008e157c124816508920b7422f808d0c921054240881105163f6c744850d0126209c7f489d30d021d4c2a884a716be005ca3d80bd02f20adc1e5859d217e1dec17d974d1e7e36b24e9c6bb09020a2c32493f508be272490781d10c8a410418a83032a19270e03c85ec86db117c32492290d0a1a2435c836c8bdb117c22480471fb6143432a80a90abe09240b291d7104a209c8388fe90bda36f4a398eb70bf2492c25385510ea61d7c9fe89e68bdb117c2248fdb0a1a195405484150bda16fc4f389b18d72270a2afc44905ba10542af88cf84be20422afc449008e33dc16e86550152475c41290710abe36f4a398eb704ca1cd22afc45f08923f6c28686550152192420a85ed0b7e279c35c87830abe1a022f6c03727ba129c22092d08abf5d74025803708be3f6c2f789b10abe233a224c5ed13a6112432a80a9008e275c8d58de293af19240238293235636b49cd882910ba36b401787550482117c0468d110bbe1a14340826b072e058454349d3889210544e1c0370882091c96884b11363117c32484811fb65d749fa93f90e924c6c95985348bdb112432a80a90c92011c22f96510bf217b434082490ea626c46f1815f093126c602382492496129c22f81650126209c7ed8fe92515239e0ad91d71052209c84d911511af0f748a744498892195405489b1086a10bc35c8293008e235c3aa8de3008e37ac47391d691af1204324927b0a1a1ae404b8037048e4b442ef84a711ae352497a93bd1d3a4bec7b748d7a52a235c77049b18892225621792748893195405488950892011c14987550d72011c8d58deb1b5a00bc61944498caa02a492584a708be1ae404b8293008e3f6c28689b10e6a099412489c31bc63dd4115844921e1270e023824902ca46ac0498deb104e1d7cb6349b1a356315a39ac45f090217e432486892762492c258803d246a1cd490046479796412c32348d78b7e4f7244ac6550152011c22f8fdb0902091c3378673088200dc35c8097011a0a4c4e189b125624bd444a88d6936302340a9967692e706240c68b4f232e57eca9d492189021a9444a80b891cf26c441448d7860e1c646b094071c662e222edc5350bb6233e2518022901717b4912924a8fb7191485f46cba762558c3c941d1a566116a054c0a903a201e40238e531bce00a49af893504ba3b743f082e7044e51cc0dc94f083a302a40e8444987ae457a0e8c047082a394c7b88f0d03a2379c02284350052225c40a881b1152445422487e100d2106c302c4bd02c604341ea8967035606cc7bf817b0afe4aa47bb4449808e379c7868029112e206c88a8817107a20bc115804507f604340ab89671efe0b6476e824110ae379c7938f4b019a177c7508abd1f42059c27a8a1c85b3043401484611262355457f8ea11d96484c3a584a702f63ddca0d92a919ce13148e741d1808e24c46aa8d3082570f742df8be8819f07dc57e8f24815302a40678971082a01e40238d8700523864a3982270372205c42b81cd05ce0b6412f8248819f096c40540a9819e011c2248605025602a20cccfc703a902a620a80a908ce3f6c3658241008e0924324875503322af47d089a30e0a10bc17d84f31e4a17fc0e88045136a3e6454387db28e62054454841d08e2233c95894c6919f058c7b747db82c63b620e8c2491bc636b41738163134e3e6453b4199882a02a4240864927ea011c124803b08ce3f6c2fa867d27f20bec7cb87db23ba0664a6381d08333066495947db827a02643ed8b028eab233c6de82231b5919062338abd13461c141b6d3b10f2502a6240864927ea119c7ed908b20061a140b992b3061627d482080a90d6104ae2338fdb0d96011c12486490d72190433b8673157a) (ReplayFast.packedGroup 6 0x11142454b11aafe11e432486bb05163a247ce817b079626542de802f002a4dcc0ad8821104e3ecc88a81af08be49eca8f850d27ee48bc045875306c21a048ec81d11b3d27660a7851516cd256e4e9817f962216dc019817f1b12089c21b8b11005601cc4ec846d0af211e432486bb05163e7474483cb08be49eca8f850d27ee2b6471c88e910ae256a588c17f006636240398437044e2c44715949104ee5212588c9951cb12c0e22f81d10a66492256cc0570d760a2ca3d855f8abe3e7255fc4bd0b1523ae35c80c70b9626ba0bfc073006623ac21b822702fe276612080c7087626b20bfc227086e11e432486bb051605fc7ce86b3079605ec22f927b0b3a42fc2de93f701160574086884e91d701cc02b803311d64aec6c5499588f2192435d828b1f3a1acc2ce927a91d701cc019846d0b5e143c475944d118222ec21d80c7292523ae28785af08da55fc02b8479002a192435d828b139251ec7ce86b30c16157c47588c7272626542178d91145a1e94263845f246a25e20f9c1f31189072e00a81c7a57610ec00b93bc80e7072c03980a900664e6c4129071038e37622c8c437106d01ce0e580330b2201cc4e9c5bd13634e6c408d07921e5166e21b907c80e702a40398dba8b2b1204359954b068901ce9cd88292136088c039959f1bc111262dd84488b2300542de84498d761204324845f24f6274c2868681049b1d4c66c41cb815239140198d850396093472382410152361421b81cb1c4e08847228c87002a192422f920f1faa381c0a584390d7239342dd8c731e66230c464803f107a426c909924113b110e6340868520422a1a126c5af006602a46c28e270442120404d90f3007e232484d92411fdd072e0548e45002a05fc72385bd2ace192424086bb05161acc0548c8708be49ec907923d0b3a097c05d82b7039505fe28785af08da0a2c35d809b086e00fc9c9947b1f4a20444604073a736208c461944d1bb601cc0bf41f3a0e2071e0868cca813708f421b9332806702a403c81c70136119c22480330b3610e405080bf04d209240f981831d9907ce9dd827724ba05ec09e80bf0066060c748824d1ea1026e8d98591038e16540f9809b29923b6473885151622371c76d84a71e79026e2ca89b1005e07cc2c881c7208e02544148821104e426c7d98fe9157e4b0404d82232b3d2afe55f958c81371644abf81c7009612043248d4b1ef6117ca84927b29e6371c35c85ef013615dc26c93b10e921fda55fd56b094e371a4d8c1f30b22071c03c8d071e1239ec22f8f231622129c63e8f0a83e707cc2c845958b2255fc0e3804b00f212043248c8b1c9e117c7919509087a165493d94f31622137c2bb84b109b24bbc02d877f1c1239449d8874f0e9208fc17c8333028a16cc0b8839d0ff6341455f4591838e02a47218591129710545128e9125ca3d4a2c8c0a9038e390c03c8efd1d9a00bc7a893731052217484d864908be00dc111959f1a223d642ef86b912962b620e3c079038e166c2c841c7838e26c48d98015090219240f98b031c3639cc93d8b110a1a4bec7714b0383e62c0c2de845f1e46129caa34b03802a380422f8f23162205142538c7f1c3926c605481c71c2e46cc00a89b11cde1204324927b199e3b3c0a780931046230c9d6852b140f281c12349b18902333c00a92f483e712043248b02838f071c03c84412d55071e4d881f3009610fc7f984cf098e016c94081c701b200dc0114b33a30e02da598c42f27252c868e09392962b129c63f4b11806e2c4255bc5bd11cd26c60f989b1015201e458a802f1642012cae48079002a120432490ad04ee0d14a028193156e091a590ca25002a33c477f9069006e4ef490785bd26e610bc5af911b094e42624d8c0a903e62c5459089b12736208c461882910ba426c01782232b3e512c7b38f5b286227524d8d39b1046230c414909b0a6e088cacf944b13623d9a590cb1500f23c049728e78962b005403c8c871c4e381c01b8b151c8e11049de4b1584462c54090c18108da05144fc94a511862324090909b2e7d2c7e8d98efe962b46cc72241f383e612043248b03015200542408649162a2c7c8568277280a4bd258fcb150446105400a84810c92321c7238e4508be00dc93d81d1289a2d7c46188c9094e442c84d898f2b3e1d4c9fe8e4c962b005403c848119e24bd2581c05108be5d6c581927a962311e421e8425277917ae7f9805b099e17aa581d509087a10949594afb91aa10b22cac45f03a2542210bc2172a29072e0548e351c9a0f64722815d0c920a9415d81cb08fa4ac435981750b2a2afa0e5ce4d07b239143af85cb1c8e2fb45a193c70cfa072c5f34af59a0a262a2edc5db0a6a127c56940ef85ce057c0774ae18a7e230a56cc48104d60db255bc45f0c9207449078196951700dc22084b125a129fe461910b131d28d62878163226128a61a18b0e9447192423e8bad08b527868d780d50045275e132953a93874ec481b49ab8eee14d2403c515029e4afa077d42501dd179601881b90686201c06685e49287055c6f14667aa5a1a0a20ac46313550aa62dc9590815302a43248463273e0aa414982dd082a17b635d828b09023a242318fdb0c92274c4ea86812a3e15641e58b5f002e3e92154c0470bda0aa494d846704ce00e405494b10572250c65f8666928717b415482b90152)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x119c6788eff08663c041c9c1d102ba2af4b128fa086cf55546cc4295a9ee0a52085c6b902150d7e4da8b1d16820264543836306be0d9c59c8b4716c20cac1c946fd9f2e203c1a946f180ae1bba308c6490d72247c74d429580e6015c2339299052a00ec30846ef91e213842164295aafe11e400a807308ce192414a466796722a1c0728b4c8767288c1d94635a532184621d85eb88f217aa2edd5e32afe11e430886a12b51157e21d8a2c889311e42ed443987ea341453d43b38d0a40fcac2410b80e6119c23c86490f52042c30587590ef6268c37e8ef2852b074490c419d92e201ca098c43b1e6d01ce0ce8073015204c476694c905290676019819d00e602a40988ecd1d6e38643788dac833b0674098807301523b34324825f08be4fdc90d82e38d7611e414586091f3a3a241e5873e833b01cc019819d0eaa09041359176833b04c40398ed9049201cc0988e1902ca00cc6d6802701523b3402b828b1f4a05ec0478827222a50fc770956729f23b6a098c073015204c4721819d1ea202a44a5419d80e604c401982e30152390c77e845f1fb602a46eb802b0122209422f88271fd241c4414885d044e06e483f81cd0bbe0ecc253819c8767058428680a927ba15443a993fd1eb21f4485542e380e600cc05481311c860b8c7a880a91a4e10e2171c0a91a4e0b8c467824885c706e46eb82270056059404a882910ba0b8a129d2692531072e4de89bf06ba2702098c073039604c46478c8b0891072e0178091006601cc098802f04a635643aa84630f1a1924414885d052a025c0e5429588c63f6c29285272afe0eca129c073026200cc0a787550066053c12082530066031c0a7c29305ba053a098c1310066031c9d381c7006604c412080730eaa1bba129c26b13490676205842f0339072ea188680838f1a84541413188f2192435d93f505260b740e38073039600cc6c3822708be01cc72784790c921aec9fa829305ba00cc02b89c905163f6c7d286110c163a241e5951f27ee0924098815d04a638240cb817506860c141218a7884a7117c14a41cb80e600cc0e58de308be00bc35d84790c92015c1458fdb0c123e94744850d1bca05ec1e5951f02b64dcc2d993f710522084413922f04923f7445d91152b2a157c1b081b9088a094a2cdd387132d072e23c86490d764fd414982dd13920a2c3058f9d1d120f2c0e5842f145a167c081819705fb2c0c93d41cb80e61aec23c828b1d123e741e589c90c16015ca3d899503950a560e882fd24d1072e113802f012220948388fdf00163ebc2ef86bb0396097c33341cb8c921aec9fa829305ba09240ac845f24f6547c91e86810ef60adc9348175150d01ce05481cb0066166c6d580731c2e10545128e6f139a3b420e5c0330152072c14a8d8518a601cc00a939b1046230c512957509163174ac342958066072c14a8c3708f201cc00a863500660a540e58073106e362ca0894131af920de32a97028c6b10bc41b4295852a10bc03980150c69222e2d692768c6b11e421284631fb651142938525232a4bbc25d840a852b01cca0881cb08c600540198fdb029e289428686351b82367c8568277052922160bd90a88397166c05481cb00e610545128e071ae2391a41bca1f154617b625a85f50bde4f9c942459b80e655fc00a844988c63f6c29385250765072e21b81cb08da00ac2db907c8397072c039844908c602a47ed8415144a143474a8f01273642b4938882104ee00fc7d990c31f4911260e58073002a10e651285ec8397178c21b807303962894a75817f0bbe287a1d9d2ef143d072e00a814e82ff49b4937414f88f2192435d93f508c6015c4e4828b1fb651ec3058f9d0a4a4a149329267221a1bf434382bb0b9249e2039c033015201cc0a78daf1b5635fc0bf8e8f1b6105fe62181ca829f01cc0a78e1b0bc601cc0a78e1b01523b3c019817f0de23ae20bfc14f00e63b8c05489951d9d053e039814f0152385c21b817f0b5e143c1d98e13045600cc120857911d600cc37743b388f21aec1458f9d1d1205ec3cd848682ff01cc0a780a91c2e05fc70e80331c26524402b8479048208ac265842d018e1a844da417f932a38720a7c17f00e602a40a783a71da1053e0bf80730152117c66780150c92483c7ea8437015205fc0398e6f1612208c461814f08be0ecc75a80330c9209041158c7308721ae476b43b382fe009c1d9846d0b5e166a1d9c07301520054768956708923b5a1d3c46d115d05fe1d98073086e05fc1d3455f8abe4e9a1d3c033074e3aec378cce529210ece9ba828b1f3a0c9e0bd8827222a16f4a4c417f88da4dda039c015006601cc0bf83b3064e316c0e391e31bd918d623688368c131aec23c895a864f05fc19385e3886e59e2243c46d2a2e121a193c17f076601cc054868d16760c9c03983a7802a55fc0e34327844e10dc0178d631ace3c4c9cd90ad1362540c93888292156002c020804310ba203419383a71f5e0734442888b0bc6249447b86f10c1218d259dc227086e265423c86490d764fd400a828b139249ec7ce860b0a1a05ec0a98b671d4e10ec581495b85163f6c7ce859d1d110ece0bf80730066256c1d985af16852b6659d93a68767143c2d7846d005e2b641d988e89623167c216495b82fe01cc019895b162216f45a1d491167709dc01780911052208c7ee88c3240e) (q (ReplayFast.packedGroup 6 0x1ab436780ab106e189406996968cf304dc09c81892bf61892172c073018d07ae33c81eb05ca3f6a303c607154a2ac41b08aa681e3286407889f313e126ee4dc89bb136d27b65cc8b970f9e2e124f5cb65223e2d524efc4790d3e42ba4e4c52d2c3926fe23c869f162126c60c68f2a93532fbc6588c1b0f8a2faa495c71f1255029605282489347172c06389c4932b025c23c93a723321a84a9b436b86d63e4c5ef436b932a0dac1b28bd6932b2eec1b08bc092e30924045846d18fe4ca471c4967941626d244bc89711e1256e57b8bd306ba2f824a5cb4513be23ee1b0836b13a123ae5e588eb04890f1e1e583c70d6523de276842691d73e9ca6947058e0a4092039c17900e50a2635d847905125c647ce48cf85160b1241bd269026901ce9c380728c6b2a7c5d38a8e8873306460a87c917d11086543968b15d102960458d1f0b6a029220ac4790d5a10842d5429582be058c72f4285899616aa0f8c4ed11f5067611a80591f45054632486bb27ea096c00c802101a6035c0f881f928a608d4b828285281904c69c0868282435c140f8410baa6201647f9407380661aec12d8a9a80670484054810b006634ac69384148067042c09080a91ea204c4054810b024201cc5b58f591d9a00cc6eb822712e23bf40ab810d2b3e592c4b34131824202a40858f5102420924054810b1d9a00cc6eb822700e6119c7ed8971048204c4748961302a20672098c033024202a4085807312e23bf42338fdb04923b340dc8dd7044e00ac2978f5302ba0f542d98294821701cc08584672532149c324951d026209a40b6878d2dde0e841ac842387420c041dc902307450e861d0839f0656408a098c073007604841248033021604c43aa824108ce4a6429285270c925474abf86dd25de584c4ea8abd1a0a0fd42ad84bb05f64062098c29305ba04c21d7d229075d042e0398423021506761a188368217233c0ce805700e627d409080330eaa090431a810b02e6531c21c463580ae01cc01d84670c69233e0398467253214c429980572afe27d421d8c6a852b0b9c08681b32e7a0732090c073024227b414a4415a29a01ca14ac0a900e6048414a8971002a233c4758415229a555468444158242105414a801500e602a465c914c91d701cc0908295002a02a4678914c919f01cc0908295144a00540548d332299225e26d842c852b01cc19181208263119c94c8479144a192435d826124364fd44f592650c16346a090c073006602a40908131052a3b3c6d58b6b1dae16ec6678269002a192421b8c731186442c41e803b25ee53049078e6f0e963b42211d4f708450d7e3c48688826302a409081311d9e00cc0398dab086e3b0423386491fb625c475a82410456435476b86b9123e0d7c1c9c74f06a504c60908073002a04c41c9846725624a64019961302160fd444b8db71b5e36a46c98da70ebe0f5c1a18bdb16f619dc5ec4897802a04c4085807308ce4a6495896132afe00cc1c982410a56339c23c8121112e00ec977836c912f0fd444b88cf04563b14739834307aa2cf2467c897045616f468288ce912f0fd42198e6b1a0a58a41a18896826300cc09081311b520484019801500e625c46d38daf1b62310c2339299289a230c885955502ba48c46c984a725662af2098c0730262422c23c803b06da119c00a86492afe07440b9413180e6048421b803304c204c47628eb920c23b8c46ec3d50b6e435a098c12100e616f41308437026208ac87988c91196426c429829904ee203e7ce83b382f65262098c4331d76058c46e84a70261048600a807308ce00cc0548649024209a45b583b308fa339c22d852b101e23ac6ec8c531bc216ec0ce82411b76088c97795c3162d23ae407807302422dac01980a9033a10dc4668f6120ae3bfc2e083dd21ad23360f99092901f53dc1d9c073024200cc05483b3101e37646ed944d0076230ca60883d0e963662407c073084604821d9c07302422dac05483b3101e3d6c7b0843703e65002407c3b300e604845b58269006602a401d94c10b9616f44b88241086e17ac1108b168bd73c04a098e78884710ec02b803b2982119c2f59298876701cc0908b6b002a0ecc019842320ae4314224c4372919108e039812116d600cc2e585bd002a0ecc1348241044e2c5a1d9c467253211e45b582690c921aecb36921b27ea346c3c4860b24d21ba401d849b0892108c79b439388ce192423e845b19ce1aec13093f507650d9e53f9392824301cc2338fdb02424ac4b0980a9052a25c401983671bb237246cc834302a236ec1208223106d0d9e1c9807308ce3f6c09092b12c2602a414a897100660d9c11088eb119a3a4a1c9c0730076119c09092b1002a25c414a80330152342490793bd157a3a1c79482412b8613cc0a585bd02e628021b3c8f71dfd0486039897109020a5401980a90c9204846ec8ddb1b76314c6e48367002a119c1c9412180e625c414a80330152203c090894b1d263bfcaaa8f5a9297119c7ed81212c2625c447b822111d523de73c815106860904113883794f226a404c8b0e824325c4794808b1d0e10cc1108120901f02a414a801500e625c423384810c92203c110883707aa23ac6978f5b03a216dc7d0842f21ad23ae1ea9108919f10dc86b483780e6119c240801501521924794808b1a12074455e8fa1094e10bc89c480f802a) (ReplayFast.packedGroup 6 0xcc0398a9d10de054414a805903220fdc2658ae480b300cc039815108ce0eac1328a9d10de062c02c829514ba11e432481f1058e0e7c33a80c709962b4c122801b21660bc449586e913920d3c1be8992873f19249fa868305bf1e2459b42c784ca11e42688ad3048a23da0f8c46708a200cc0398a9d00b20a54132847905da4ebc0f8867509961bbc34f8d790b5507c654e803300e6099417693af02a20c1c23383ab00b20a5452e84790d061e243bb86e909a2109c2769367208e05c4063899682ef063cb274059852a00cc039826514ba192402c817703d31a1434480970f121ddc0f4957f0dd107a629591c482ef0a5402c8033075655fc40c405982a20a54039803308a205dc437805903220fdc1de891c83230ccc4eb405982ee00cc039815108ce0eac14a90c908a209940f4867503e2016448e819107860a260b8839e83e311e417693af2c421a84a4841e9806601cc0a8846704ca067606389c680b311e402c84cb0b4626fc2d0418b9232139c00d417782a2119c14a867102ee031c9a38a7e82ef132c14a4151852a00cc52e864905261aec16e8151247617dc3ac415180660a5414982dd03d2067423c86490d764fd4039826514ba11440a886832aba1e243bb86e909a22b4c1448059063607c406a84a482a300cc14a829305ba07a40ce84790c921aec9fa80730cf60a240a883e700b2161cb5784cb03e213ec569831b02ee1ebc2cc945301aa48aa0bbc3e708f2192435d93f515a60c6c33d845103d2105407e818b094a514c2cb89c882a311e435d829305ba00cc1328177152e079c1d1815102e107a623c86490d764fd4233929919ce4f8c91d419d852a18240198073052a0a4c16e845108f2192435d93f504ca29740ce86832aba1e243bb86e909a22b4c97f85a2833b00cc039829505260b7414484790c921aec9fa826514ba17dc0f483e70b0e2a7c55287af0dd20b7c268819d263a1aac1634aa5a7ea4b9cb7c8588953f00cc14a84790c921aec9fa807303d20f9c2c38a7fa08e05c44cb458785260b7415796e31f3907a6019829305ba0a2422884790c921aec9fa8177152e07a40ec970501fa04142d142e388f2016c21281de852b00cc039826508be2da42e5845f05c60a521afd0c50b0d0b8e019807304ca297432492992afe14c429983ab24d2514c1af429585c600cc039826508be2da43248a9d0d0a1a243c4877715264a6429a849f15a60a5480689d7003642cc1ca929b14fd2a762fc803285c700cc22f941900e609945b482e2952f11e432486bb27ea0a4c16e8033051206740bb48f788a249cc85988f709492a4e48c872d00352a3e14586b29327411c4c94a7f818e26524efc3c32bc123868258bcb048a3e9c10186b68b7723842d885bb1e15238678985b51e111b8e2db960a8b2f0ddc3714369942228543e08a1284a7306460b87c517d1077e02c9317063505de14596ce80e700cc0bb85f700e6119c94d8a5d04a60ae4abf81de84a700cc0bb85f700e64a6c2338a5d08f2192414986bb05ba4fd40efc25302e505de03980330072099c23c836c80f710fc213407380e601ec8fe88e0814b11e4028892b006a0da40119603253101ee0ef8051006600d403d80a503ce5b2c2cb40a583be00cc01a807b0bee297423c88e10d7219c40f78177014a52f434548e188f2077c028892b006601ec324958f106e238402d859ba61a166a470c43f03bd166e23c8051125600d40438ff303b20414afd40a5806629742fb847900a224ac338809704a619cc35c88e11fb620644ef96130b962dbc05242e596de09220f7c47900a224ac1b4825283bf00cc03d85f700e629742cd80970ce255fc129817723fa01ec2cd8671006617dc172903103be07bc182854d80ae15347ed42e591c201ec2cd866f0ce219cc35c807305ca4a64b098b770866347c1ee898a8b3705e42cd4a7993de525c5094a238032579a2cdc2e50b352866825833311d527f63e08c18932b11e405b8a4513291f3e3e789ee93b725f44ed80e313f91f3e50887c91429139e8408ad309ce016a33cca1314221f3c4f7407b80e601ec33c89c387ea4e1c0bc8af48d9719dc33a89c3003519e635c807b2815176e5ec8bc306ca2fda0f1c3c71ffd042e02d810a80fb1ae4a05407b83c60b94028807d1fe613ac03d8179270e2a220f1c64903c6286433a80330cf20b9411c91c500fe11e4a3786b9012e288c2ed86ca9447286423c80330cf20b9411c805100fe51bc350892b0462025cb434a198cf20b94028807f1fe611e4a37803304721924ac7883727ad282e5618ab906ba2ab24f9c7010841181e2538504852b127c24d850483c705e40f141eb92aa008a0edc03303b6440408081ea83c7078c35c807307ea181c38081e30d7211e4172867926de01fca37869f17120a524f8cac9158e1f0456242959a3e0a5454b8a9d0c522a4a303c03305ca078c35c809700e611e41fa938713e627c411c807f28de1a8434f85db2202172c1a886070492347c2e0970e93e7025c23c8051125600cc4f8823900fe08c48cb8eb328dd27c60288033006a165a33cc03305ca00d470a41e38d060b940288033006a05e433c864903c620de23c83c72bc119e60f08597887e021a0f1c0330d0600d4028868110da114423c892b14ba19e421f80510b2e28b44aa81e28cf319e47cb86fd0d66))) (q (ReplayFast.packedGroup 6 0xcc324807d00f61ae403f80710fba00f42fc84810d5a594457e8a192cbd01c654e824700e21924019807b0d722a7416f807f015201648bd807d0ede1e0c3c088952096020424088eb0dfa0cb492584a713ba1ffc3d48179270e282c4b84081a0962f2c3ec833b21023e9c10186ae80e32a7403882bf006601ec35c8649015201648bd807d0f060b7c3bd8781009600d479280cf15fa07d417b8080857f01ec32480330d722a7416f807f00e2031c4b3428995c62b345684071815201648bd807d00f61f6432480330d722a743c184810d5a2bf4380807084970594917407b80f602a402c917b00fa00cc324845f249600f42fc84811fb64ec42ac880b244a092c33b838903f22bf415f424b8cee006c1c486ca80f700cc1af80390496099c1448a25015201648bd807d08ce11f425f929b164a006c958923b01420bbc03d817286bf0a2412580a900b245ec03e803308be339c512880b0cee091c512803324ea10bc22f92b1254602a402c917b13ba1cd4b318c5319e25a846438cb902f608ac4ec42f18da21b7c3c942ef860e0c5c12242898066497c019924b08be02a402c917b00fa0a2413292250e863f6a144c033051259442408033254602a402c917b00fa192482587350e7e0c1c4704289849602a402c917b00fa00cc32482ef0cee006c01e8a3715fa0bc4144929b072a12041b642f18eea1e34a5689988513016401980a922f601f4177867705120b1cb2889a285df02a402c917b00fa00cc22f924b09023f6c9d8855910150b7e2338d28851300cc35d825b119d092e054805922f601f401986490be217dc337867b0eb202a402c917b00fa19ec337824a849f15a42e5424b8c9212047ed87db27f101f602c80330c9201f423e824b0d721ea49fc886f049e171c308424f8d76096c341424b84965944019424b80fa00cc3248a2508be4a8c2fc8689257a099406389c2846f25944c881a91315020604081ef9f324e1c21040f18c4a1c3c0f7407d81e201f435c8649046d07beb47930480fb00cc03e803503de03c435c80590c9217c42fb81dd0cfe1204025824b1fb6008c9fa93f90e9249a4251853480fb00cc0f7826504b6099c0788a9d13aa031c03e423788be1a02118c035047207644f095fa83df192401980f10d724b82078c0f124be00ca0ebc04b016e291401a8305063203e408081d723c1060e48c89a881e303c4019824f01e201fc02c80330152192454e81ef04ca012c2e582c707ea117c92592750d02248421784f31352060a0f7ca9d0c92117c34441db97362e143e28b9883171c6c3a486e9093e126c283414f894201ca078c03324be00cc3248a9d08be492c34080f10e361a7c351951f2c661ec491a40f180b200cc3248a9d257a01fc22f868904ca053c4ee818b112a02a40789007030626ec50285bb0456076a078c03300b2225405480f10305076eabb8dd683073d647b08e4d1ece060c68f418b8066062c0c8c4f32495062e93a8032829f00cc3248a9d257a053a0c1c16508da4ca20a7c07f018d02966008bff0f822ff203fd2a3006501ce08284d680b300cc039958f0c9200cc23c8a5d00b2504403980a508c601444959265238a149c29294530d12465401a843f268a060c7f984cf00fe075c2a6407f8c920164231868108f201cc21f946f0d421a2401992bd00a200d4a08868b03b61c3a039c03307560164231803314ba11e4324957f24ca00cc02c957f14ba02943248073257a031c49491950a4e118c340934500fe015c4ca4073806655fc52e85f700e502960a7805880ff1ca4177870e80e74654494405980b24b04039407b84ca562c2339731253501ce0198073014a21bc13285cb058e2714324803300e6029403d81ef032221bc16385cb00b211e4890807f046e062c1de910083df4a6c1c792bc80ff21bc1328649003649cc48c904306ea0e1c95e95490272411c500407b806601cc052886f058e172c02c81ef00f601fc13289c480ff00cc11b805108f201fca378ff30512127c11882df0cea4a6216fc649106d08c601982650d061a841184289806600d4132958b08f201444958a5d073e1a8416f8231806600d4132958b08f201444958649257a44044b989df051101ee23c807303de029402c805100f600cc132803508f2562c028892b14ba192421f946f098e0e7c68b869f0eee0d34aa4875083df00cc03980a500b200d4132958b169e11e4118823903e1062e019803504ca562c23c8051125657ec11c823714ba192403f946f1fe6042c26a839f0d4244042338aff257a26ac94c40a580b24b040198a5d00b217dc01a818b03de01cc1328b690b96029459582f1046e076455d8051006a10fc7cf42f1814a08c41de95e0858f0d7c14ac5c10b725c42118c03300e6099402c80352dd6079e23c8051125610fc02d8dd4814b00cc03982650316016414a81e703b208c40528777069a0e6a118c0332b1e08c411c847903e10a5601980730316297402c85f7006a07bc0198265006a5bac23c8051125610fc02d8ff3010e131c4aa930d28a61ddc1a692eb073507c6028892b087e077a0f4cc1513fa305a0c5c03300b201cc0c5803500a221b433d845108f224ac324843f00b6077c7f984c728a61ec4288418b80b200cc0a8c301060600d4028886d08f224ac21f859a80b300cc039826514ba192414a8a9d03d2) (q (ReplayFast.packedGroup 6 0x6441308e55025619b433e82690c822af47d082f1083e13cc6078c14825706440198f0f0f7e422c2ac838f025509863a98033073e33647b9419180661efc29a879b1e1e305c1ae849104c207a43af8de903224c54124822b04820e2c2a1424da6c20932166c79d0a69093601987bf059a4124057824d06c61e742dc80330a690d8e0198e550b721e34124875300660f640ac836304b63b7c017891686c71f1c3f58b84849b00cc3df824d0f3a0d8a126c033059a02bc72a8f73073e143c019824d1ee50d7634185f508be1efc5858491165607a2166c29305ba00cc1ae879d06d214d41bb871b05990dde3df8c2b0fa21f345fc854d18510da61ae879d0f7e00cc1b1c2c70a690d7614982dd015e00cc6ae835d059a0e7a1aec033093e2e52166c4b508be4e2c9b5424f9daa49fc725421d9daa0b9c79740af843a1efc16680af06ba19f4127908a86bb00ec5af84ed1f4102be16687bf043a02bc2e5878d23660fd40638d0513dd0b363df80af0b6a0b342ac85b504d22e52166c0330b6a280c3df821d209202bc063804b0ab21efc16683a3071a2e52166d04f20520cf49a0424795164bbc123421d806616d410e879d0a6a02bc22f87bf06c60da41fa85cb06ba12d41668c271616164c04c81be86d31efc01983f50b962df41ae4363806616d410e879d0a6a1efc1b1803b185a172a1b1c0330b6a08743ce8535015e1efc2e591b309fa031c1b4964906b909863df853509221e6c21c81e8843b02bc2da87bf0066011c10e826107ea172c4ee91b3096a0d74063803b059a2af45518c270bea3cbc92282fb0b0d0d763df8679071229e2166c4ef09f23cda130c7bf07ea124210ec5b508be1efc019821d007609a46168b0b0d06172c129862503d1087602380af08da00cc166846b236609840638241087626d44fd821d086e371217ac7bf182e14d424887c10a9a3052166c0af0b6a1efc01985cb182e14d42488a030f82031c21c8c1484c3377c72585911da902be1bb85b50f7e00cc057879d0a6a172c4ee84b504c241242b48c0b15da0b34a7180e517a90b3601987bf209212d48d9829308be2fe4250867d143e102c1ec892c84c31efc2e584b513ba117c01982cd0f76491486d96490f6a2c2c18783010d021d24130924305ea15d4168813d01be161c71a8ec1005e469a166c7bf08be00cc27e8a1507ee309a057c37708da16d43df80330bee41241ae85cb0aae15a42b089dd18de02bc1d582cd29c60de41b184a51c7d0b3601982cc8757011c33e84a5143e392a166c45f075502be22f904f0fd60b34256867d171602bc162435d8b6a280c1ae86370f7e24648148bc9067a12d453180e318110d762da8a03002a1efc1ae863787460aec5ca435d85e241443a9871912321bec81487eb0dd22f2419e8be90e8a298c5ee835d0c6e3d022fbc033008e11b42da845f0f7e17dc2e586490f76436c585830f0d02098492184a505a2392a324c7bf0b6a11b42fb8649184e117c1b483f785761efc1fb467197421f045cf4649896a005422f8719095a138c27c85ef0bea3cdc2069195200a005c01285750606011c09e92432a7a10ac72545f78f7e14d4248879b03d20cdc24f86488a9b4c5459585f526d50b3622f904f0fd60b3433e84ac8a6b1efc2a644fd8712246427e84ef17aa29ac0718c0a895b13bc27c840a89231efc24843f7973e0fdc25044a59d86122a24fc7bf14060aec248c53504a50dde2da8655002a117c3df803306b6097c58585f70f3a127c2e585370f1a55bcab984b52b0a30ac2fa9145094a302c37a8c27207a0ddc5ea8be30e6e1dac49c889d01c612b4535849109ca30322fbc45f0f7e00cc12f8b0b0b6a005402386710f1a55bcab985f72b0a54942fa84b505aa1294613836907c20f9c157859725224b4ca998ae6894b1c6427184f92522129400c92d08ce31efc2e585b504be2e52324cb2b205217d43414637834615ea1d5c7bf07561282312c5f51655184690194428c1309f443b91168bef1e340f487190bb7118c3c6825f2ade56149b245d7821a375a1b2cb8d15424ea42b4812716f22ea41b28b828b771f5449b459ba22a296a24fc7bf093e30641e7904929b64a349a782c48b2f55fc69f4593a1b61ed43a4845a8b0f0f642ed455987ea34145f444d188f6015c3ce846d0b6a23042688697117609dc2ff8f9d0b2610b22a6cc192c92412429ac3892519139e3b18eba893709f424d44d590ee242a269d4af1c2d134623d80570b6a11d43ce88c911821a5c48988bb0bfe46dc216844b157d128e0238dba89432c2c5d1449b8c86126ca57449f983259245f4449b922a1a52125c75f049510e60678b2a883309043aa89b4882b2e7c5d183f78f822e821b1ca9b16ea0d8c5bf43ab973e1f245c343a388722fd43e987cb18510dfe09a813706fe288a1cfcf730b623de21c9c39308b50e263dd87b506021b3c8024191832249d21c3c5c72c550db6240828f0c6d0d7eabf96868693115468d404988fa0122196c525255d0c7e1b08348829f00640a743098e361c1217bc47706110bbe2318c9280e30c2c03842df8ca22722168c47b0de10afe35e96a88407118c3c340cf8882543a02cc52b00b102a62f8841881030c7c168407f8066311203ec30f0bad01ee31e8b04809f013c5944071862a308a02cc0d509a500ce054805922f6) (ReplayFast.packedGroup 6 0x48c227ec475117622f42c691db116513e66c3879f1bad12b6013937089430b1c501449f821a255a242d5dd11c50c261fd847123d50be67988f728143500c17c8086804300840a740838142020c24283090076011c7808aa31b82011c78084370dc610ec79b810d14950c266e08437008e3c040638308890b3c6c2508f1b090a127a250ce2d008e3c0401b8aa305ba3c4c2508ebb008e3c041d882f51e3912867d884451a46127e8d98f1283bf46147d04191808e376c21b80471c8e249c76840838322028402380831ec6127c6fa84371bea10ec08681de893f011c4528f62892310dc224c22b0873522c742408381420644041803b002a10e422485bd092210ec5518f37145a37b408684df086e2982248c0471bb63d6c21b94b3011601a4241d343149911262308449087611ec02b957f1f423cdc51685770be617ec26c84df246a2fec1bb84371bf111260238ddb0456112221cc047087211ae21d83f79f423cdc1fb88f08873376c20fcd1d1da10fde2e891fe81071104a1c91b3007622940238f5b017e012c2de808309e2280a1d5c4f112f90da626c84df14c5077e79b8a6109be28b20c8c0a10322011c7b181df018e0d746fa4309887627ea0efc0a1032239840238f6323663e0c2de80151a46110c23783ab1f1e420c0ef85df252a3ba2140c3e907c60b8a0c8c0a1008e0644063828106d20fdc21d847b274e23c41848ffd1bee287c2378d231bd90fde6ed83df1ec90e3650f8ffd11e10a060508191018e0a041b4c0471c8e362c1aec43b1c6d0a0624080a10322031c02389c705020c246ed843b04de16f48ce8dec861308ac21b8ff925e249ba140c0a1002a011c0c880c7138e46642408a0303c637e46ed8ad90876015c49b8db1145a291426c803d2a62138c272827108220fa40f2968283c7204486c4191814200dc8d981e3032246cc184835d088223c42ff82811cb25cac7318d1521710a068d98015050216b4163838d0c760da484185df2e8d0da6a7984cf2afe137c26e8e3b02a600b4afd86eb0ea6577a140d1b3050255ec25242819a46110c22283ab2106056c140430986120e34ba48368871b16f47c24309861249fc73185e920590c262228fb12e5506460508441006e46cc0f1847928de17fc940801507620644184838c876301442208ff3099e131c23c842503be12e426f91611c7620dcafd41df888211e4212805b1e46420c2298151106e077a1d5c4a727b9064670e81911dc50c260508441006e46cc0f1847928de01447f984cf098e1094940805b002a072462c883703ce0b8c986821506760ccc2f483ab06125adc72c4309802a42b493f82770b5a0b1c35993e9061249e21d5c5e9088611142418fab1f62240448189071cb2216488a8fe90ace073c14c82771f3a05ec0ab95d32a210e7e1119394871b00dc0e482230bd23fb43199737043d0de6971974486ef4ec426c87f70e8e062c22d43698b7a39621aeceeb1dc6387417ac46f1a45078e0238f5b1c8e06462de815b23ae348c41488230886111484688c327ca4f6a050c1911ef602847bc81e3052a3c2c045827d2c3256bc43988751d3e3f5c8388ca31fa23794002800b1075078e7858e511ef209f47fc91b31bc902860c88f0b1ef6078c14a80a11eee3b6c2f4822312ea022a050c08b007611746a68d4b1de210bc1ea80a11bca075e115829f291221d2050c48124ba028405f93131946075c0cb429582da16120f1cf771e1639440c881e3049a3b6a0f1c03d1e1639448d98de523562a8c7a9419183223dbc7bb81e3052a022c7858bbd120e159cb0c42959eee3c2c14a8edb0bd20ec495b41e39eee18ec7b78e512e923b6c0f18d690115078e7858e5105ea39447b791d71052423495b85df1fba244c84d815b007a09f4b588cd5053206d47a98215087a0e44144419183223de47b78f0b1eee078c045835d1db6405c11185e916b63bd45e7435d807a022c3a98f6f1eee0d74728846109024ec41b1c7972022471a1aec15d07aa42ac8eb8d691bca20a4413844b211a3fa43f9855083c71d4c1ae8edb0bd2198447e89011fe2216476d85e903c60d8c7a58de486c718f4903827727750d763a982951ca2475c414908d203d06467bc8f7b03223ddc7b7808b0eca05745758ba104e20264509419183223c2c7bb87171db509860188f1e83c70984785419183223dbc78582951ca20bd414a84411eee39448eb8829211a056c01e85ad1a9a352c0258fc30bbe420c20784a709e21364277845327b64d045168911123e5564afd80d3259d06467b781911e160a5472881e305eb379406391ab1ff257647a941e39eee3c2c72891d71052426c8468d4d1a963f0c2ef804b090200f42209083081e114c48f90bd0f4a48d4b19860d2d1e1aac9868345268208e40f142959e161184131945d052a3794115810d05e32c7477b8a4e852b118405f945c84c33944126c5e9044600bc78f41919eee3b6c2f48f0b0446064483f8e5083233ddc76d85e91e16088c0c88de500563c7a0c8cd4d1a9634c2095c2231e3d02be05787bf0066093409581910f3a0984824925f236609043aa8b6284c300cc3df853508be0ddc3da874922450646095824d015e16e40198f0f0f7e0bd43c6824907ae2fa48d98de9200e08ac5a9412b806604ac3ce82950a6904ae01987bf049a02bc7b9839f0a1e)))) (q (q (ReplayFast.packedGroup 6 0x7b612089a481a3013c7298f7f01a21c4c7aa81ed08ba00f44988d550b9212d452b85f3290e04f424c40d1809e020c7298f711efe08147aa80d11bce11047aa84711ca63dc42d9850f007a24c46aa909527ba208488d84a711764a9ca24840d0c72113c10386e71ef9081e220804b007a165448f8207051a4c348e78231010d08e61d98936840b0814729843d11e217fc49890951052244c1d889771ef908167b885b31ca6056c2878de7018e009c9ba8a03087648bc4138753222a3fa4ab584a7126e4e9c1688a2d0b5205ec7fe86ab09c65b040d741eda366379a0f0d57f0dba03920efc7730f55075e217841a834b28b4a2284c70ee5053e1738ed881c305947f5919a810b1b4c696404f809e053c070808481cb11ec02b8a2d11e215dc26c84df0ba20ddcaaf40e188763cdc7d08461007612e4551843b2afe11ec02b86dd145a23c42bb84df0ba248d41bb8deb058e04341b44085809e053c2308083010a477407094ef237a12d40b6842f0bbe09241ea8419239217cc07240e188c21064a2e824907aa03844f7891b09f103866f1863d160d0216027814f08c2020c04294ef237a12d421785df01c247242f994b304920f54072c1d71bd6315c62a85c928b24654ab2856d10861d4cb0a40e184821d5407080e506aa077c51e81a50352067c5438b4715e205b447f41df89d22d442be857f16c62bc41e5971c810b013c0a78083010a077a072c2410eaa03845a94085885e0214072840709ea13cc27681ed0b6607845ca41ed9ea2378c238822b021a01ac5338a69102a18741d240e5810a10bc2308abd0bbe039428783090b66175c6eb822b02ae01ac42788170302442c748943715fe0922072cabd1bc608ac08682f10132443c0f68666810b09043aa80e5080e13b45a985b3010a3b62072c755048210bc55e8b4d0bbe03845a985b31ea2378c76c8045253e043440b82f110ae02640e780e5150d038627d80e083bf013c0a7803b08c2020c7d08f370bbe129c258820503be16cc31e918f1f86092447e890315fe4a9c7f495cd1d21081e3d293f883bf3d446f184350456077a102c4a70bbe09043aa848523fe2d242ea85d100e62d745a884171ea2150c766404f829e2294027408988823e84a1c900323ba00ec025916d19be07947e793cf0402294410240858bd25052027c14f287200ec2208fa1017e400c0428a0f040e13dc26e84ef19ba02245d2804f2855081e4fd8623142103865a68a3d163a038404c8a8683c3098c04c824902ba2b6a0a7c083029e078406382071b0e106401e8aa30472393c2d98a03021a0eaa11cc4191b0e08ac4da843b0b52443c4e34207818e1064103803d08762a8c23d8057017228b413b84d91ff2280c2d98de2840f031c20c803d1546031c20c803d138e10ec2d481dd081a113c5168057017224dc52284cf004609dc0cb81251ff2250c4cb41e183c2020c0a791b31cae08e472784a702ae48c446d84b10b66143c6478c8b087a53cc47884bd09b217fc56d820709fa05e472a92810ee508e60a7843d006e0144791844f084e12f420890af0ba217fc2ef845303c2020c8d98e4f0b66143c72b8c8b047239541d88837239a4a5c0f382e306661fe43cd86ab1f3a05ec2c7933911d108e695b84fd11f907868d981e0840f10f4028847b29e623c42bb84df099e577c40095351c7507860f084a7029e020c798909510423ecc3a58e9d212a20a484d8d45087a53cc47884df1c760854103829904ee0d7c11c82f883c3053c21e80370822177cb89414f8106053c06381e108ba145c6c3822b136a12d428c89c68a2f020c0a781e1096a053c06389c70106078422e8519136a145c8aa45198482443ca0d4517829e031c4e3808303c246ac6f585c908ba42544148821211a3eccab29417169609d43a991ad28350e7e086929f00c210bc8ce875483c3031c0f084a7073e361c7218435021a27ec27a897c873f0e7c7988f5083c3031c0f08d871c86393c21a85b313f6280c27d84f9821a25f20f0c0c7073e271c6eb8f51045616cc4da8a030482443c0f085a909f6276a1cfd1ab1bc618f427c414f829e129c8d98441006e020c1cf850f1e62390c2d981571df10e7e7278f511a8e350c2ab83fb08e2425401685e70bc218f44148821104a429c84d883901ea08a428c851710f258c4a7f42f99db217a41cf4085a0824224042414f888200dc2068453089e420c2ef91b301065d7402582f90bf617cc2a6864527ea4fe42ab85510d620a34986808704723e8c0ec8231029e1ba428387a52009154682092cf21123b1c18a8303068a065c2a880d70dd21e9472b900502b618ba2abd7131c9d15362ef85570a9a4b0c72a45579c9e5d1c7b942f980965d742208037081a114c2279083201e0be432293f527f21ee42ab83450d622bf482092cf239a0404181814f025a065c28085510fce09bc81182e587320b922abc04b051a4c347fd808700464edc0a785068aa34b3c763812506890e7e76c92951c9d0be684185df2366155c287854d1caa3b7c7ab8d571ab60be48eb85b3073e336425584a91052209441381b703761d5c43c909b01ea445411495fd1011153631d92b70aa223f40b0854c8aaf3b6472797491ee5154631d92b711fa241c88d91d50a9b4a9c72145438056055c086923111c6237c42e8831207112166f18943090a) (q (ReplayFast.packedGroup 6 0xb40318821104648bc25384ab1176230c3a98f23089e114421384bd1ae603d427f858b015606143cd873103e20d6c3b389332172537a0f8d0af041e05e409b83c103e24c3439594bb1c7508e611c804f13ce020c1ae841b008e00ec55185c9096a53bc1aa842f0bd5106e01d8aa32366172425a94ef1dfa36f41aa842f008a39ec20bc74b1f6a4a7a1aec239009e279c0418417008e106c77f80891b760d746b88e7886bb011c230843706ba1d942198aff0857347475a441b88c2106a20bc04f1e1208e423089e70106022420b841b887603441fb4417882e3bf220cc5812931105e6de839f808a0e7c40b83b1886a4a7a1cfc4712be90c2621d83091e6d0d769c988c320de0d9c25391ad157908e6027808304720e7c1d880c71b02011c1ae8e26876316dc23680471c4e122c46088bb1192244c16e843f113e03d447882770bfe59bc71883b1219e384a1cfc0832ea608e2190c0471c4d08e6190804f13ce020c714839f1b7a031c11c878508ba054c84a810d10423ecc3a58e7b02d63d0cb5184f112c908e6041804f073e031c6de8e291e12143c9ba85b31042209c88a83bf04723bf21dfc3fb08e243aa1cfd1b31e1216cc714815b0a1e4f7425391bb21050c8602789e701060c841cf91b3018e0efc02380c51c4d0efe1df80c58876467406243bf808e11b44f28dba87571c74215439f864210cc71491b31b7a51dc414885d073e0eac77e439f9b7a38a42199477104a41c40138045073d0eae22e8a1f01a2177c75b875521690c8619083bf086638ac0ae83ab08650efe219954321c90ede21a93c087571d942bd432188663c24714850f0b66038217cc50f0b5e038216cd5fb03cd08c623684a4834720041df87f6809f0b648d982d90462068c041804f05f2011c7ae94390613129c19042f98106013c0d1823108da011c7ae8d231c910b6611881a30106013c16c80471ed60c242e485b705f10c261d591bd0be652cc3f080471a763dac6ee85b721e6232ca2c885306110eae23680471c9227946ee43a5827a16121bbc0471eb90b6611881a301060b640274309abe63a5a16cc0471eba3774a26843722c908c611888a505b10be612093ff16a50b66041804f034616dc118843b1e6e3e84384803b08c228b40f08369021a37f2118c2312366068c11880c70e260c22118c2d90346013c04182311cb6513446088bb1192426c2db843d08da03d417c843d11e224c41d88ffd02ae2c54841430984824ffc4da42d985b2068c041804f018e11b424588c1087622eca4989fb0a1e10dc6f742f1a89e3b9216cc04f0346020c23685af1cb627946f741a383460b64027808308da11041788fa083470b640278083034611b48de82f18bbe16dca1941a38106013c16c82f1034609042db804708da0c246d585e928650c26236822b06122d4a0d1d44b1192426c461906f0b6e11b40d183090b6e280c04c8b948347068c184d0012b85068e023938f061208ac0d143299f422af4253842f22610c266e48d6d1bb1068e14f908b08c22d4c56d910f0a32068c27a8fa085e30b6423582d90646013c16c846105e2020c236848b11821184178847b00761b74abf846d01a210ec2e58fa11e6e23c451685f309ba48d42ff84bd06d2305439793b10652305c3768725124a24f4184810d1be50c2645d850f2a3213f42c583b70f410bc606882c685b3013c04182d904620bc4184432182ae31fa184d1b32896230c02385b708da39142878441286647b42ef895f12c2420c31484ef12c50bc616c803715460b6418482f10462013c041846d29e612f42db8d730916230445d88c92136230c8378e1b08f60be4880817b0b1a112c7d543098106013c2d782f105b210f4236944d1192230484d88bb01ea0be6a7982770532085471d84e52e0d0bc616c8231009e020c178846d0b6e122c4648913087a23c42ff801500ba0ec4ad288b885e316bc21e801508da23c4a2688c91182426c45d80f504ee083c21e88f129e60a6410a8e3b09be16a41d892428347068c53142d9809e020c1188047018e0b646c8835d1c990b6602380c712a211b416c85b72896280c46185c92c82391216cc46d08760d742db944b140623042e488bb103e3622118c0832ea6013a103c025154508162db84a4837717a499741b7848226d207aca2d2cd23e72072c5a912be300c253873b0cae263a06ec76502c615ea068c43b007a103c20685fb03c1013e0688089009e020c7bf80d101ea3b746f380e51eaa03747b884b50b920d54a398a0d1d4103767aa8de70b66143c02283fb1dba00ac110810d02ae018440b910b10ae06e479381cd01ba152a072c4611262355421d8fa11e6e12e407240f581ea022605f808881eb03d47aa8de7036e3dc4a5984b50b9209241aa83d51d42043453941b79bce10d4022847123424a7c7be8817102a206c417883d1152445416c93c10c0a092207ac4611262355421d8fa11e6e17ec07240d18106013c0688207040a3d547298edd01ea46cc7b840f584463cc425387b30a1e00bc0ad85b3245e4dcc41092a70e66209c88a882910ba209479886f51aa6353c7d781cf036e06ec25495fd01ea5c5a103c2051eaa379c8d58e52840b08148d98edd1bce08840638241064108167298edd1ee23cc42538205087a4964a2442059ca600bc9b98827222a16cc6f380c70471) (ReplayFast.packedGroup 6 0x1a0fecae10915001e0fe853702720bf429b970d2afa16f40038df51b420604b4e800327be210446390b885fb0c946c641fda9ee0bf46c78da303fa37da17ed57d0b7a11bc1928447087649d429f8d7d068e360a17cc2dd01360be4a7b82dd05fa363c1d4ce8f1bed0bf617e832508de348c6c642fd88de16f423d957f087628b426382fc85f313746e994f71b1e425441188c3104222ec6fb82f9059e17dc15280ab0751137619294f70a6e05e49c384dd1bea1f846c6802d26e65b4c1678557129113762de853702f24e1c23d957f08be10ec51684c701ca102c26e84d915ba2b2c3148ad6888f36343f08da102a6190c1a1844717e115268e785fb1cfd037606e892f234a37d206ecd8d01ba362a17ccd8f1bf60be46fb4543a7ee35442fa92908a7f49dc245802f118614fc6c944278b5e37d212ac01304a90d1e2b48d7e800f11bc4b680072a7904c621280e48137026c1a38131083f10ec20f413181360d1c16e8131064a109a28bd05d0bd5109ea7b868d0a6e109c8238139067e16f4013846f2a79125e3a68516827310ec51684cf11e253dc23d825f02720ea621d88f1076a3e7414183a8884f0b742a6843b145a131c1ad847b2afe11bc2de82fd194a32841cc42fd88be097c072840b094e48dc245927b0d12230c286854882630c943468537087653dc51684bd270e05e4144817b02620bf452c433f9c1e35c473042fd9186230441188bb21da17ac7304131887628b426788f129ee11ec29b81310273065c187861515f21b9493d4131887649d423d845f145a131c47880572afe14dc0c6835301ca103c2058019097215dc26f923702720bec17e85330c1e465c098858b056e0aec19f4131a44e04c2072c45f0bea0392144c43b11e211ec02b83b51f3a0aac1418179270e490c14443a988be490c57c86848727065c187861486a70d4c3a68392874f20ac32c414d887605321a3c46f074e0ea49af846104ba0d1a1d4c325074d0d1e2de902d16da0d1a1d3c0df074d090e3958242874f0e9c9af80c1249a097469a8d3900821f821d3c54d074e32146408040874f32146408399821a15841d440b58c86481cba18277068202d405d801d2eb1039694881d08137026c1cc83a70a3216f421d94f7092e23c420f972b0a1e17fc21b8e8511862324460910b101a22ec2c680f5292638841598ffd01c90e9e1d38427092f10eca7b841f1cc5109e21d841f1cce49d40868e21086e4ccc665441f91e2015c230803b126a030479b809f11aa109c49b43a7a6ea2094838843b29ee0e9c7c79275021a332c77543998136011c28c8e4b126a03049268ed51a3a3da204dc54301350c9e176955d04ae5b3c6bc83990d7a1d14829409b8a32026c24b85bd0a6e0c9c0ab82d3008e381c72385151d0a230c88592550fae153c72685591c690c9e0238327126a220c20f4327808e0a2c2408e47031e10dc74280bd118a00fc952409b8066026c02b8efb064e18bc14586248c5f53dc7304625886e16f4236948f0c3b230445d843b01e90c9e145809b1f3a0c9c9ba42cf8b5e11b441088231176230c59880f481371204019804701363d8c28c8e4926be24d40608efb11060974769803f1d2e1f849b482ce813700cc2bc861d126a3bec01f809a8c3b11b40238033115e3922302cd1d1c4117de23685af0a1e2c822f5c46d0b5e54622f3cd1d1c01175e1fd85e48bab11849d8937b0b2b405c55e409b808e3b4c04d8f628b1b089c902458b886e26322c3c43b1e6e3e8423091ef19ce31022c0c10d0b7a03340a580290a2a3a1446188c51196442c417883d20e2214c92a854f01d2452c66581b30dee2284484457f8b7a3a142bec8c3221641bc38a45698a2a190c9838fdd088e221a11ec47b00ae133c2658b32801b11bc52c88c3118a2ad4838800d0479158652c88c520e2332a1d4c157075115663a9873c892f18f421b8e85118a1cec8388f4c87a3442c92a4361ae864b541b0961a845b07cc52c416382f65662021d39b1046230c414908d0bd24e64a52404188de04342de8163217210dc46088c51196468c8388853253e01aca4c81b3001a010c020822d07a24c2c24b4557854a25622a8c4fb09ca28b22a6c46f115d0ea608685bd14b210dc46188c5119620bc8388853176e4a7c0359499036612ac0048043008208b41d48fc128d1150e2de828b1f3a05eca4e8e848a334dd44118a168a2f1d3c22d44fd8d121e0c18444a18612172c25044f987ea1e5487044ef844617a4ae844e9808e3bfa269c6610cba177c225912d082112a6885906f1d921a3c9054499a8da18649678b5f062a4872242c5af0a1e0ca221fc0471c89109e5288022883735a422580e086bb1e7424d43098d9200cc3634239808e392caa38f5e82bf00b40af8ff4841f230c7eb84d2825717a409541eb884e51d40f541f188ba241452b41a388b20e1c8b041858b5e28d2062c0471ebd020e0d1876c80c708e402780831e1a018c0628f0d008e3c0c1848f14818b00ec0238aa31e05018e041804f04723c344f38e2f008e3c0c03191b31b86031c4e68e810b9212d4ad180c480c7013c11c8f0d1c5e011c78180830b6e11b478a850f00c6370c063937526ee20842178d6e80c7013c11c8f0d1c5e020c78a82dd00c607f474040639c5e011c781843f00a23c540ad850f0b6e11b468089e7212a))) (q (q (ReplayFast.packedGroup 6 0x53dc2149445043e26c4068800d08ba12d450f919d0a52177c94b91cd275645d496c85751e861a64353813d071a1f841398cc10ce20d92068c0330876511424080d108ba12d450f919d0a52177c94b93ab0aea18e409e908f21d9087e21d8a2d099e0a2c7ce817b0902015c21494f70066065c180821f064e12d450f919d022a473428585ad02a643b441391151f750c9e75489cd1f05087e0688a1f0bbe0c9a068d4f721b2208c4618437124e523c5df821f1dc63e1c35e80d0867f009c04890ef10461d4c4618a5522e90c9e86c8829211a4e644f241b18272001c01982dd090206c422e8327008e321c72484b5067e385c8e4919d283610bc2ef85f30c7a46549d583a72b3a391a1d3c033008e39246438f4903461d4c72685c1074d0cfe01980471a3a3922193c45d051600cc16e957f1f3a05ec5d98aa30876287c25a803d288a23c45169297099e0c9c730833f1c3e16dc21b810d0a52089c2ba813d109d0c9e01991cd0bfe403c94b84b508ba120421b83270a522d2c9d584e5021a1a645304327886e179c0cb83012dae557c2d6848f119220342c68d711c3906c6145803305ba396c64b80471c8a3e740bd8437087653dc02d88f1145a39643a085ff097a11b4a4788c91182232c40688bb10a61634adb8e1b1c16465c11a810d035a06c409e9387079e0c9a1c9cfb31fe25b720f9c43703e6523a1b4c6bf0b92176a116c343129d04e600382dd02720da4116804707260f7c2cb8c13086e51e47b64393808e117425a83932836177c1ef97131ed10e4e02383df1ed2307c76a422d86d20e4c92f80471c9608b470b4393808e39241928e4a86d30da402383df1ebd0da672280df1cb904e600382dd08f655fc09c836929ee0e4c1cc802707562a8c21d8a1f096a0a2401e88f1239a3e7492183032dae222c28543ab88de59ea1c9c2dd29ee55fc23d839307332a8c21d85ed143d0e4e22e8e671cc210dc2db848f09a239a4551843b143e12d42e4833f007a23c42e8929716950e3609e90ed105221747c88eed139a266c758816b0fc10da609c83690e2653dc19290d91046230c21b948f124e3baa1b4c713064a1812144c43b0719078e22e941d276215b209cc2dd06d253dcabf8399001a117cabd847b00ae10ec4788a2d099e131c04d927b02722c0c098860f081614842bb84d90602078c163898883c71afc24a413988f610ecabf8a2d098e026c93d84cf11e204e437283930511003600681e28733396c1cc8ced1c350e66a7b8437044e1d04a46436986d253dcabd89e486d30c9472e43618e3e0eaa17ec6892a7224ac94841498bde17d425a845f27a64e7497740a5819a05241738d18801b16dc7c14007800e003405282fd09460b74623858706c237040198dc3073236521b0cdc10066370c23684612a16442c837943708650bf600680071b02011c6dd8e8f05f90296003800d014a37140238dbb06d211842de83611b86510c461910b20de1c54219c43315fe200a1b0c0471b7600eca60843305fa011c6dd90b91196214c4618fd702ba16f423784850af617e41b08da6814b001c00680a489cf129c92540a5808e36ec05282fda9ee3702052cdc51b0211bc8d2400d800e029400684e7008e00cc78182fd0b0239e21ccc63d07310bf60198f0308c234742bf82fc89cf011c28c8e26865300f4a0e91cf09b6103a020cfa109ea2af2006c007014a139c0238f0508de010473c8515001a3c0c2de81450652177c8164399a89a1cec4618011107a58ba006c047008239e428a846f19e2118416e85bd1ae20514780832908fe17d42fc931b24f63c44331800d1d6901060238ceb19de16f40208f032886230c885906f0e2a0e62020c04719d633bc01d94c1008210ca273c0471e0a11bc02388af1c4d0bf6b858eb481c31344a3340a5800e14dc16e957f00ae11ec17e8033087653dc4788a2d288a133c26386e301c2118401d8fa11e6e0fdc8e785fb0aee136426f93b11cfe4c4424e818b047a1d3c0118fa325d6077484594e515ce3e74350806314c6029402f89ea81c300cc06393a70d42038226ec3090d3e1caca6b4447a39e345a1d3c3a7091d106e71884d11c590bf617e8368875359cc216436988f6015c21d8a2d047a031c1a3c03b03d50bf6a7b85370dc607f417e86c300c61efc2e5843b11e228b47d08f3717f63e6c1b4805f16a50bf60fe803b08c211ecabf82dd05f310ec0a682cf81ca3e820fec0c7021710ecb3a40e180c61efc25040dd887607aa04dc45f0c9a48dc4bc40078136001c06e804708c200ec060809f027a4d7c12e90b126c2377431e85bd231e10bcab640dd808e361407080331bba16f40858dc903fa366406e957523ae209c7f492552b1215646f040dd81ba07f60198ddd23ae209c7f48d23088655d4b52818f0a5e25a46f0410b8066106c6ee40e19b0a16f4abc944e81bb07f46cc4043808e377a003c41f0136001c02194f700ae0a2c7d2817b2afa037474790a91b3d037602b828b1f4a05ec0198d8b1afa3634236863d13f1010e02b828b1f4a00ccabf82dd1362063c17c815301ba10ec08582cf1d1e010c8dc96df09cd0376019828b00ae3e940c782f90a6e038422180dd146103862de828b00660384167cdf5059e425217cc5bd1b1611b430e944c81c30384747808a800f026c17c80071b1e53dc1d44007a9ee) (ReplayFast.packedGroup 6 0x2bfc3a58da088d710cc23583f288670fcc00a8033090d109e0dc806e87e7071c2198d8d07e600f4a7b8427154637ba213ce8f1be90fce0038433052609bc12093ff22ed07f60fe800687e313541f941c7838e083601d8aa3038e00ec230849500ae11ecabf8015000e0a4ca7b84a107e210ec0b1814d1f4223c45168f37288a17ec8e784cf12aa15dc26f84d926224ec401192eb03161d3c0ee9003211605cca728ae71f4a578410686a107d2109c02743f188c200ec02b847b2afe005414986c3009e1efc2c9843b029a3e844788f3703d6473c921857715fe4ec41f88c268943125423581c7892a001c14980c703da00f45518007092a0a4c06393a709d253dc25087bf038e013a27ad04702e225920f6c29304de08ac0f644e980ae11ec1498a4510661b0c9e244a3ac0e510a24ac015006610cc243c03b067d07f614981fc8867001c149803303f90cfe21d8a2d098e117c02b847b067e103a1f9c46f07e62202216c437110110ae14c827701e901fe13b807e884f0b1c0f441b7852608ac0db43f98b6e16f46f643f3885e228c47843d78b7a5bc20afc3d702bd0f7eaf481aa874f0f54a2b4399abb656921c6c4271bdd0dde237846d1e390d9635f8781113617243439585150a15b42e9853c845f1194294816923e6204c2b941f386865bf2080c057126e08f4599842d07f20402068c05708f624dc599810315f6040203bc173243d01660bd8486808708bc567400d8a1e22d2003c00d0086016401d80071b7e011c5518dba80b300340218d81000e36fc0238dbb00ee00cc6e1863d1f62016203bc00d0086011c6dd800701a236fa02cc7131b4d010e00682dd00b21184021803300ee0c8c0238cf11e0607cc8e491bd096a18f42ef959d133e3c020f9c0330646011c2158f0280ef003400384e9001a010c003805900ee10dc67d82dd0b0e058c78994131cf901de00680430066001c02c804708d63bfa021c059001a010c02381f30ac60c8c7828f0300ee46f210cc5df04310c9e1fa8d0514bd07ce02383231e0a3ad419381f31e010c9e0238eb52db646f4120822700ee50d478140778bbe10dc10c404380b2003400380471dfe0c9c03b8f17008e3bfc21b8655272e1b0c0218f1309a2018a193c0471dfe11ec02b803b08c20b741938f15087605347d0833f826207aa193c0471dfe1954235421f81c2018a02cc00d00b2087c1b291c9007a0c9c240803305ba011c7138cf11e063bc421793bf0be6465419f89e486cb003402c821f064e00cc1b280471d6a307c781436586420c9e3898033064e10dc75e824104de089c21d8b12864f1c4c19390d910524234a7b89e5088a11b4aa7865a864f34743898e12843f016400680d1008e389c1ef8f0481a30a24a484059801a001c71580590bc63c4a03bcced1e29016600680070087011ca7b8efe801b00340038077043e010c02c8047237a177c019803b2bda37246ee893501a236aa02cc03b2bda46f4060893526c242c48f986532db6016406f88891b6a368c8098df680b336ac6ee8d992026376a021c007001a01dc10f82dd0086011c0198d85212a208c461944b00b2376a150c5df277d010e003800d00ee087c16e804301be0c946298d851bba497c6d5802f02a6469c6098de0845b011c6ee421f808e376203bc41f00ed0346b07885f133501de006800700ee034410f80331546287c5d980250bbe5c4c8ac8df4843f02d40198d8d1766362c4fb944a81a30b74003800d00ee034423d957f0731034622e843b096a287c5d9919d0bbe23c451684cf0512490c2e891cd201e3e74181830f27d64a5c0cb85291e862d2c96c83f30b5a1b046138dff205a37f205ac7131afd01de6c490951046230ca7b944b1bd90036003800d016a0344019803b043e0ddcaf687e1008e055403b8e971df603048178935007e477458d8ed3045a179203bc03b2bda1f84230852902d247cca58807712a60adc17d8ed305ce089c53b421f843e24d48de85df007657b4230803305ba04e42408efb018240bc01f91dd02f62c6c09e82a11e6e10bc496810d253e205c40d906f222a06ac1e788fb1296197c2ae92ca8543156c36c91fe843f011c49a81b19a3a3b3a03bc4bb00ee15d20b1c03b08c211e421d814d1f4210942a440b5801a001c06880c126be00ec49a936104ba02d43f0816323e6011c7698f691d2e064689e8835260d058e9b096ad1eb902d69b089350076030405a91f3008e34747378d711da21be4b6d413985f612ec38540b58182477409e935f04ba24d40238f5f1d9e4c9409c8883016a3d6c0bd85b7289604341504139808e3d7c7948e93264a4c1a068c41f0019029611380a4801b04e414581b1008e00cc00382dd001a03447ae845d096a01647b1846d0b6e04340a98cad0c3605ec2178baf1f49034616e8007027206c4006803301a2117425a80590bc606440a991bb2835016622e828b0902170c2918bb500b205bc0c79107123a0d4a02cc45d19ce148c24085c3218e29243278bb5096a3d2414587790f0a2a641c78397098a016400c801d0b42104cae493a3252e5c1416240d1808e03442f18f5a81a30344023828b031e373c2978fa51ec2007409a813d21da208c87a40d1808e0a2c5ce8e9321da273441088231eb63ecc4618437177e12247b081632225003614584810066015cabf843b1f3a)) (q (ReplayFast.packedGroup 6 0x1fc23780b480ff01fc2d68059008e04e40ce81bb0b7a16dc6ec8ddb08ba148c25a820d176a009409e840d085e4ca20ddc059011a07f205ac19d000e011c6ef807f052604e432a94f71bee16d40c5407f833a01a4237846d2af253dc6fb4069894a016602c819d008e361423080b500d2376403f81b1833a314c62785b70b82376c6f08b81030b148c7a48387294d01fe023819d00d2376405a8481027201fcaba848b118641bc6ed846118a6313ca19901f0bbe1d4c7d08abd085e156c2aa94130ae614a46cc407f833a011c0348dd9016a314c627813917562e042178abd091e177c99d40698b7a06740238c51189a01a41ad807f1bb65134461906f0272407c3b081b080ff011c0ce80b508c200ec09c807f085e123c461910b20de45fc7e18de10bbe373c0dd8abc80ff06746278c5308c2339c0038293027219547d08f371a06021425c91ff1b5645842e8807f219d01a6023819d0272001c32a8dc900d206120ddc4a72b9a366205ac19d008e02d46ec8ddf027253bc8de842f043102d62de8047033a377cabc848b1192426c48980b483171b0c03140b58272001c13e8399286501660ce818b00b2362405a8139000e17a411182071e3d0166a7b818b03761a340ce8d8b08da30c461a8139000e16bca2688c311922304837909b11763f0c02c862d085e10aa02cc139000e51344618fd720de143c2d7846d0c7a3f0c80f965723ea0a742f0875700260ff4976887904ee09ec4a08f9d274a01620ddc19d1b16001c14981390caa1b0c10f8d8e831700ec55181e100ae27d4230803b0272195421d814d145a0fdc7d084cf02c603640c541b18eae06c20c5c0231f460774845818b02e506c62878fd720de11b409c80071f8647b42ef801307fe0ff424292ed278622dc0a2827b046506760d88007052608ac21b819d13ca3fe4219926e833b10dc00381c70362011c09c819d1c8e11b424488c3037641bc70b81eb2bf24efa0f5c047038e06c40f58e44833b06c40038047038e320c21b81390526195423f81eb1c8a117425a85230b863d242b793ab0c720d5c52c84891c9601a41758397061206721abcc83190e230c0dd906f2646385a106c4b508ba11fc29185c31e922ed49d58753027a18e437541b1886e08340d891bd0bbe001c09c865506ae52cc034955286af04e432a820d036246f480780070526090421b822b0076011c1b3806904da1224a5881bb1cde0d5c5148ec086cf06c410691bd0bbe011c09c863d1a3a567476884b52b8106c60d88007008e083421b822b027219540f5836700d2120c794436788c24e3c57f813d1d260434066806b03d2205c253906f2bf22af20d8c20d086e001c1158047027210e40d8422d8a560e1a0f4c02922de01aa0ddc8c520e2230c42b822b005606ea0c5c46115fe098c02b89f5007655fc23c8139000e0a4c32a94f7087605347d08f37288a28b447884470bf615dc26784d909be25549d8931103164bac3a7839b15ce3e749dc81e900c5078609c8655000e0a4c0f041eb886e112400341e188f6015c361803b08c253dc21d840d081e018c1fb8a2d11e215dc25c84d903c23ff492181eb0b263e741818aff29aa0e8a10ed0ff118507a62e081e883c705744304185827215f42454139871a04e41168047071a04e40199579002a001c1498ddf18a606140f182670bf2492c93a842f272e09f432188c912261a4c2ff842c83c704e41c68dab000e0e3409c82230066109c6ef4185806604e41c68ddf2af2001c6c2818508d636aa0c2c139071a36140198ddf2caa001a09cc38d002a001c02381391a76061410e8367239246f42f99195045610dca5987e1008e34ec00a83d5096a237486b8f630b5a17041d7847f03c63dac1c38f68875f08ac8a1806f10ea0014005907121c50d9e003838d027208740c291bd0bbe011c21b8ed304423d2c42e8859103a232443a806b2c6a123a10ec007008e0e3409c82931c9210dc115821d1ed212047fc83f324dd087621b964c830b001c023838d027212447ae4139800e011c1c68293006606141b384870076158c6168ed50272087411091bd04822ce4a1a8673075d121e1b38185000e0e3414991bd0076158c616822b048250d4ab080472db601b476088dd1da10d9e0c28033000e011c1c6829306ce392c92f84371daa16443d19271086711a41f9c277007e3fba1b3c185000e0e3492f83f2830b00cc0038047071a0054149818506ce34fc01d843304ce17e4925827f085b02a42164433808e0e3401983671ebe3b5421b88cc885b48d49a692370d8e1dbc95e4367800e08ac21b948b14b106160198047071a10b492584a7086606147b28f5f0b5e08e20c2c033071a10cc47a842d24ea10bc92584a70bf2117c0038047002a11ac7228c871c8e48dc1b381850ea6533c71a446ba4ea10bc4404433885a49d4925803d08be00cc0038047071a00542198f5f1a7e392c01389dd09b6475c23f9347104a12fc838923521c602a401f8498886710b493a842f249600f422f8033000e011c1c6801513ba136cb268c8714b200a4462907108fe4d1c87184bf007e48d424c80a8885b00cc023838d085a3d7c76a89d31c9510b6003838d07e711bc023842d00da385a1c6c3f300762a8c0e3843329ee0e346fa800707e611842358def289a230c46488cb107a426c42983a70fc2) (ReplayFast.packedGroup 6 0xb6408c89b11cf9022e05a810700f6001c8d980691e26478c75c40899f62111493f407b800e01d44528051087a00947f984bd06c2005401b8089033a16f4083807b11862304885906f1176133c16c8f2b136205ec2f58e0d1f861a3cae6407b804a00cc00380b500ea041c0ce85bd00f611e4857860b00a210f41b08ff3002a00dca259093294a11140f1808b02ae05447e1901f23ea4f842ef86290ea6013c2bb84d9246a54245cb86990d3e2b7422883810ea10546483856712063fa488a807b2896041c00380b500ea06742de802500660224a5281e30116014421e8ff3098e110c23c90af0c160d8402d80150a9e544446b8753094e013c79190830d324ee434f845102a2473c7ce8751069a54c20cec089000e009400a807523662294028843d1fe612f41b092c1099e1d0472c846d289650cc46085df117601fcadb8e3b1c1626c4afd4089833a230c837960f118222ec4618007016a01d44528089020e16f421e802508f242bc0198e1d08da03d435084a900c5067600380b500ea229404481070b7a01ec0128479215e182c019944b294a38742218445044617a47d595b51202240c0278859222a3fa49dc81cf1f3a05ec0ab95d30a95041e00392c100e9022600380752366229470d85e925821d040e38e5880f7001c01280b5002a01d48d988a500a210f41b08ff3006e38ac2de807b1c264b042678e2d08da513446088bb01ea0a3c16c407b800e01d445280b5236638ac9608e2d13ee513203ac08900d2011c03d81e100ea08c47ad4075800e0224034804700f6110469780750096005401295c9033a53a40c7828d261a1dfc08395fa833b07840038089033a01a4023807b08820094240804b011a2e747498093105220844138823211a426c7d991151186235c2458f61088a171c3d4865b0bbe472c86f858883c3001c044819d00d2011c03d84410096023401280370b5a17042db8f611eb6373c3d48b9d1d26024c4148821104a426c7d988312146110401b802d1d9603342539083081a177c2c4909102f6444203ac08900d201d20cec19d00d202220cec0b5008e2c7c0034089800e02d40448007008e46cc21f85bd0c7a0674723846d0a1e56742ef9083094e055c8b9419d800e06740238025236610fc31e804b03c253a46e78277165e39320f0c007016a067402391b3087e055c02580252b9218f42de8441190e005401b8e070a2a23447d98ff1242605ec1a28277051a4bb498681b50efe008c10a895505324aa44398e4d221621a20e3c46d2865067605a83208273001c012803323663d7203ac04700f601d476740c5819e1cb203dd1b3000d009600391b3004a01ec062802500f60674023800700f23bfc0e381391c8a02fc80481b11d9d071e697845f000e5d742db8f5b08fe07aa09cc00700f204e477f419d808e001c03c8089004a01ec7ae955b000e01e477f8e45033a182413e8881034e3fdc316878a833b001c03c81e11dfd01ee023800700f202240128007038e01ec2cb845f2eba067423488d303d712fc123419d838e009403d85bd0339071e023807b004a001c03c8f6900d20224725407b808e01ec2378025000e01e40e38d230b7a389c3088e34838f001c0ddc079011101ee02382f5004a001c01b81bb03d6071c03d800683d711bc00380790b7a07ac23080bf23ba51740b38eb51da639bca218515043907ae00380790b7a389c72481e1a8862324489846f04fa5694a1986210945071e05f8f3a837700940e4800700f202242de8e27041e510a0cec23909ce093a03dd6511c2d016612392f50eee32d2012c007006e005419f819d016a01ec0128f8900b23e0a0cec015000e00dc19f85bd033a01ec01283ab289d06c61118426833b00540038037067e0094003819d114a399a0cec07b016a009400388a50d86087c7304139ac86510a070c5bd0e2200bc17840b580f2001a03fc051087a344a034d1d71046230c2de848b088611140344025804a19540038079114a01ec1bb86c30dc6122c031841b00fe3c747478f1680ff001c03c86e30916230c411865500c613448eb8f12804b001c452807b004a110c222972b2af616f40344025800e10f403d88a5004a0fc403d8007087a22940128d23040a3e12012c8f10bfe009472e87411a2a510a012c8f10bfe16f424588c91226569424588c11176230c7eb8e630c7a1cec01280f480f74b040034069800e00dc8eb815b04750166070818a804b09dc87c4007833a04e402c8047004a01ecaba80071bb200b410640078b7a06740038059008e009403d957508d2110c0468293018e475c0ad882100d23ecc00b96e9016e42946cc407b80f60094236844500b2067409c807f1f621c4c6d8407f976601ee05a843b004a11b4234807f000e016409c808d033a0a4c32a80c729ee37b402b88f1274e239c350806280d30094222844300b259f409c402580d20674023802500f6376422e81b100fd01ee6918058804b01fc0038059027202341498655087611e4212807b08ba2a8c25a8a1f1766467400b802527ce3fcc2149277099e182c8e685ad252e17f4285906b16961b54063811502de0cd426e867900c501ee03d80b58b5a01fc23c843b084a067400a83d707f21ea495d84cb23de0bdc00b8b270c161144ab4407b800e04e402c848b1186208c7eb8293011a524413b807a80ff))))) (q (q (q (ReplayFast.packedGroup 6 0x14541fd847323bd168e13e908d21363f7495b82991fa2177c94e406fa4a2022a005c82f1fae4ad407540058456002c002806e801709f4115829900de21d4005907283f341c44188bb6809f013c0fc4597804e11d428792870122004c92741998bd2089c0cc8f4a8b2b265c1cb8a128b23473cb828d168b1b04e41758cc50231162e0a88b3503c1161e17380e08b0348d4a40941c86d71d942694281824e294c1b541df8502077a0acc15920c515fe1d68139166a04622bed2a706ad15ee2e387a90ff507ce0f9943c8aef14ac89a8354802b0e1c12483d5069a00541c6457384921e541fa855921c1144e17b874b043d11f62e1852308fa168c28991048ad341bc32d456780b61af42e4900b292a1eaa2b1c2e717991586b1e961308b5157680885948ab71d9424c45598eba1d94190444b8eca0254375882708963fa48cd4557a39235ec37445558c7a429a2a6c63d2d2915262f4822719f1150e2f482e72b2d14fe0dc93308a7b1d94aeb452b8a52116a290d66b08b50d269fc87b906920c3c820451990623b2a28bc3d50526454a288d10b0eca2194538432d88ca14a422d864f09160cb48b044f988ca05b4a5992970ae913a621982df00f60924809823289bb17a47a544d5927e479a268cb9905762fb20ebc4bd03ad12ee0d88088895305140ad83f8894b110c04a44a3a5120bec3868abc894352bc07144998bd200ac11395d681e3584407841dfa952077a080c47b02010ca638f8328834b55fc0d244958902599a0dbc05d036d0d8e01e8362815f15e4057434988b20d22248c4732bfd01c61818070891f14c49aa40ef805a03ba245c4bb2429074622f81d0891311cc92b448788fe56a2242c03d1de1120e9d8878e83f307d481981f888f324fc7de446f88be150a236c46505f61c1c38695ba88d70f1461d42e5862a18549f94007800e0b920a7c007029d11a600387548893001caac4447800e4622222c0071341110e00396e6887f001cab24439800e43da21bc007197910ce0038f7c885b001c62b442b800e32fa213c0071aa910960038d488493001c124441b800e39521ffc0071ca50ff60038d8687f3001c70443f3800e395a1f8c0071ac10f5e0038d5c875f001c6a643ad800e379a1d5c0071db90e9e0038f548733001c7bb438d800e3dfa1c3c0071e190dde0038f0e86cf001c7844365800e33d21b0c00719ed0d5e0038e4e869b001c7b8433f800e3512190c0071ee90bde0038f6e85eb001c72842f1800e3dea175c0071bc90b7e0038f7884f7001c6f4424f800e3dca123c0071f0108ee0038f0a8473001c7504233800e3a8a118c0071ce1088e0038e9e843f001c74e421d800e3a9210cc0071b35085e0038e90841f001c73d4207800e3d5a102c0071ea507f60038dd683d7001c76641e3800e390a0f0c0071ea1071e0038efc833b001c6954151800e3d6209cc0071bc504660038dea820f001c6de40e3800e3b6a070c0071d6d02d60038ee08117001c6d64089800e3b6203fc0071c3101ee0038ede80eb001c66b4069800e38a2028c007191d013e0e19284808f2c641cd402588c60d9200ac75f09f1001e0128033000e02d403a8069011201fc2de8481008e42bc025843d06c23fcc03d8051002a00dc84a944f2a8e20a44138443094e2adc66c909b222a3c8ca2484cf098e013c3a983a708a2114c8e782d90d3e14443f0408980fe16f40038047087a14dc012803300ea01ec034805101c2110c2368ee9212a4f7411190ad1052129c13b885d28923e742ef817b039e038c656404780fe0094019807500d2011c0288e8f1ec501fe012803300ea001c034805123665d4c7c1407b800e02d4034807500a200940198f1b236611b46918f1480d301d40288007016a00940198069008e01ec025848100fe10f47f990af114a12f4730811908da05ec7ce82770d42085c031407f80d216f4012803300ea001c05a8051008e01ec7248f6308c25c7ca25407b9e0622947174075800e4b0405a807b008e01d4012847d00a2001c00a8033006e16f47818d3b02b6012c03f80891052208441388231fba3ecc7f488c30882122c221951121a2129c3a99083081a114455b8f6b1b9e0e1c74b91cf2dfa0d0416f408980f6475c03a407f800e009401980b500f6011c028804b1e0601d42de847d006e3b4c017939b156e20a441088271ed621747d98fe90f5211042e38dcf1d2e57342539083081a177c2c4822302f656ca03dc047004a0144003801500664b0402595c91c9234ec05f96f280eb001c960804700e901a60288007004a00cc023806900eb014409c4069a366229472d405180f601a4003807500f6022c028846d0b6e512c93b88c311920014411906f1fae426c87293d128664f0c976901f0bbe1bcc1d694dd00fe224471d893b042a567c7024051804a001c0838075114a022403d8015236611e4857860b00a210f41b08ff3006e133c16c93c913be26c46038093105242347e1901f0bbe1d4ca84908308a2114c3a89234811301ec03480888233145ca264089800e041c03d91b301125d4c771408980f6022c0128107000e01d48d98479215e17fc9cd8829211a426c40682230bd2022414f86310cc216b486283cf0e421d4c93c408b80f601a40128007016a041c03a808b00f600548d98051087a0d847f980371e2611b4a2584cf1186) (q (ReplayFast.packedGroup 6 0x4d841fe839d0216221449b410b80260eb401985e680df004c1d6800105d604e4037810b0066179c019827b0c8611d49d389370876157c13b817b24ea12f404584ff03725acc474410b80260eb40198139000201bc085810704c209441fe4261806609ec216915b26c20be40f9c10704c207f2037c2eb006609ec23a842d22b607cc083806f0076530417c81fd0c06099c241842f0911120e124845f085a456c79b9275246e022c120846905ce18b217cc03b08be11ec17c406f85d607cc083803304f60ff40b08483087649d40374483820e0946019848283e7117c019850f085a456c06085e707fa11ec21d855f0b66131c9ee80e519f9004e009813900020bac31e81f3043209440fe82eb04320e740a5850f018e16cc21f803b1f6610ec468439d819a03041fe802d2811094631e83fb08e248e20f9c63d002604e400082eb03e60ff423080c1160e092457f808b0062022c234935883e718f400981390caa0004175850f22b602340b091d70b1a208441388bb254e3fa40fe805708f610ec2af84bd018e16cca1b95010bda09243a9828b13620b8c35e80bd0e5605ec6af879b0b1d004e09c800105d6143c0f983fd005a004c12485b30c09004e09c800103e60ff4016816105d6143c8ad863d012a20a441088271fba4a9c7f481fd224a015c23d93a7126e10ec2af8119148a09dc0bd88f1020657bc976825121524be40458013036a0d0410c83e905da00f4985802304f604940d2839c83e70bac287803b200647740f9824904c6059c068843f0c7a07f442283fb08e222fa0f9c2eb286e477409e82eb11c6236c8468fdd1f6618f40f992a7043207f48ee846108f624dc094892308b5075e48584908003075ca7b85e703fa09ec09c800107fa058401684db075a18eca2386eb23ae51c41248821023235ac2e385150a76086406388f30bb6271226dc1d729ee179c00083fd0272041c241c27b07d705840fe925123ae022c44a930084c311cc80490b701150006083846103ae53dc0fe827b08fe10b48ad8001075a18c421786030911000623081d729ee11fc216915b0272195413085ad0b7e04641f580010a5e073c5d8934708b61e9c19485d3048211a436184db16990fae13d863b03fa129c2a08539157a177c674865884c3075c13d810729ee07f413084a71e6e10bc36d426183ae09ec09c815708c211fc216915b0bfa092413081190b8e0004297816717624d1c22d8ad50f4e136c2e9400183ae53dc0fe80010431098632a84610f7e1d6c23c86c50bbe2af47d084b909da120c60b41fba3320a2c7d4947d19c635920ebc1390066075c1fe81fb0afe08b43d485c700660eb431e82190a2a0ff48ad90a902f625a495485890a5a0ca47d8808a83f70ff40198dcf0afd068e1f586bd1aca07ec39381a283af075c083888305a5075e01983ad052604e40eb808b08d217a413083ac83af456c2168033075a1184673863d03ae04648fa89031fd2495410c8fd50c9e16020ebc033075a18f42308ce7085a456c681803b1b9e08b410c91cf283a12e491a84f309b64584b1985d90c1a4aa406692ff02f648449048843213e15ea000c3fb077e0bac09c8515085a456c32f827b08e6198c1d68d6b0c76515441688db0c5e1134b6488ab1216573408c88410ea616b4909914b02f6067c1a08ecb0b4e0004018808b0b4a075c68145a588e616943cd865c8cc709ec23982d3020e00ec230847f085a456c25f860304ce419404585f9283617c491a43bf98fa04e210dc21b0892197c33182392462236c46f8fb31062192421f80bf1ae60efc10b464980521922331c65f00665ca4119821900520434075882d115200ec433821701bb015c23d80dc8437197c91888db1f661d2c008821b00664c2c119421b8cbe48c446d8fb30e9610dc10788e510a6237c41890710b66112411c821b087e02fc6b9960d042d086e0658009000604345db81b329320184076842f0442086c04093b28cbf055c09f821e897712ec1b3807902710b3634685790b720b3225dc1390cbe06ec1ab827d0882012c25d80350c7621dc4398299042a4d040a98109212242542f085df104a0b8420888312ded197e09c834d0362594404446418c82116a32ec6030d21195e22c864b0c9a1994b53462d8c5a2c32312c5cf08c61894617464786320c1c08a94aa81ab0354b7f45f18152070c2f8827f0c1e191c0fa4649821a03aa23cc47923cd174e01d840f0ba63cda320cac10b4218de2968a2a8c6300ec984462f8a2a49ac92a44c98992123a316c7c325121a22310c621042d11de0d881ea84cf099c832808a850b11dc14246298a1e4f2a077c0ef25bd174e2e992348c4b080c948462184324b04111461d821a00b48eb9263104a10bc838927500c2186e113807a8c234b041d341d383a604620e7c4b1290103be412883120e220a442e822705ce3f7c07781cf085e440a304c4c70a4a5b0a112c63b0449128625082de8c0b059459f45fd90fa24fc5de45f78866037c1d345f587fe0c9420d45ed80f20eb4192827a8bd7106c06f81e28bcf01e413d80df03f9178e16f80df0409168e88d86e68983238c46f84c10b45178604985a3105113d606384f4821f09a408745db87021da40b845c1a4a207aa2dec47f178d16de3b783088b6b18ec1fc81e30a2a0fec23985a3110d16be1fc807f03c6) (ReplayFast.packedGroup 6 0xdc22084b1010e2a445038274810f11fc0258079029e021c1dd8113224d053e23f821506660a5c17c83ee81ef01e407083d50112055ca64807506b606ec0bc898b130a151c15a8f2c804b053c0e4835b04d6009423280f7020e0f540b4846d0f860bcc17d832b2852086418283010d9e3d24431819705d606042238b0082d309ac07b810707aa00941738155029e0d6c0b48219040600cc1b7827a84070724120846904da2c320b4c1690a522a9c1fa85c9176903de0a7802508ca09ac1ad80c101ee080cb7a8f3908f6179a101c0c105ce0d6c10c8447040640bc77d8351007e25742f24203888e0b9c1ad85e708f615844e840f788ca07241ad846d0f860bcca148219060a0c047a482eb032e5d04817827a804b09ac01882e702aa10b48ad814f03920d6c1fe833f051e12944148899004a53443e182f305f64a24195830101ee172497988010d7a17b207bc1192db20eb401982030f76309c15e8b88804b09ac1fe803106b6053c19e816f051e129441391151052226419f82e702aa10b48ad80f706ba009408c96d9075a00cc2f386251f3a0bac0bd82a8804b0b9c19f814f051e03dc01282a3057a2f0a012c14f0b9209ac17383fd00620d6c19e816f094a20a444c815506e61d4c294833f085a456c01285ed090245d21aec2af054a2dc207bc14f051e0cfc135915b07b2046407b828b054a00942f640f7829e09ac1ec81190b920f3c147833f05ce456c1ae802516e617b40d481a10d7a291c57982c501ee2aaa1aec14f04d60f6408c85c9079e0d6c147833f03920af41ae87fd1f2e256a1aec78104e50cf619f826b07fa00c41738155029e07241ad835d151a0a8c55383d90232172455481a9034212944c38a2114de20a441282b72dae0cf442e883114ee2abc3158378854707241ad82a305764e9c2f3803304e50d760aa835b29a21f0c17982fb065650a418086cf0ae2170c2e481190f720f644f8433f84d6053c063828e84d746cc0a7c1c906b60004003807904d60cfc0fe842500661104a14814f2d2205540bc827515190be613b811284d7000417c80bf06b605e403c815d039209ac1ad81c9000e50a4b6642f9800206ec000807902aa07241ad817904d62612147c15523660a3c17c80330bce0d1e14493a685f30ff401783ad0bda0254414885d11320a2c216915b05ce5b6408c8d250d7a150c165428f87fa07241ad810707aa0b9c1478275137a5b144e0428f820e00cc928827a8437088c29b82d30435099e85493dd047f20940cf8518842714546858eca83af0b84ae741a58d7a0a2c240947b01763494029818d235105ce086885b10ba406c40e974500120752096c5b30e96060420c4113832a02f2088c63d1ada145443540cfa6fe3d22062c47506b9001e02580372366033c0628007017e4f3455e846120064974a2e81dd004604940b940078f66001a039d5fb169e5a3400d4007819e492c8d9800706ae5c4c1a640218bf6100c8b140078882001c0628481019e492c03991b32eba00dc03c804b081a104422985fb0be600849fa8e410c8a0764afd8fa52682044c0889005189250bc28041118f7e56c40314021806e103422984510822031424080cf249601ccbae807900960c2408881d703b23e9435b9089259e41049a0830f034a008427587e92dc204b20d2c5c709ca1fb4096c12d032e1d440d240218a0212746e7802083b35d74025828f051a57eca7a41d780964f243ef87e30d3e1a94afd82130a15069624791ce8223109c9618050800f0314067924b00e646cc01b8f23087a11442298007082104162d982f481ff16cc1cc40078bf655fc21e94f309025d7401b807900960b6426383012bc226c41de83cb07860f1c8e787510612069413881752062001a062c0cf249646cc01b8079009601740fe86c30376420c22085df081a113c07d80c529ee10a40c592431f361efc18793410d16172c3dd8fcd074503ee20d92c30865031603c91b3019e06ec84185df00ba07f492580fb070e031403440fba49603fc1ff80fb03c503fe92580c5074e21dc0eb40fb84fa1232067d1b3006e01e4a1c90830882177c96880cf06ae0d9c94a8088819f177c06783ab258601fa067c079019e01a438b83fe819f177c03c802f012220a484695f9252a0e1a062c15b0f1501ce0398315060a01e40258111047e4d02039d75d009601e492580730d861104088934101f6140c28380c50f7e171c031407380e6064c067810481f703ec07f831906220c1401b84111f464fb2082c4410222133428340cf860a033c26692a9200901ce088807324960c1401b804b00f2420c22080cf268240140ec87bf020a018c3f8850280e7099c228975d06320c4418280372106110408880d505c6141c9f681d900e5099e01b91b084c3054c09f83f884a31e7423a85b90e4507f625d824e80074dcc001802f04624b6c071414b83c636e410b4139806601e429b8001008a037c30e841a821708cc06f821680df038491181c680270c9416f40018272004c1d6803304f601bc10c810b020e000402b847b087649d4045814b068e0ff20a5c14b24a10006085810700260eb4019827b027207f4128810b00de086400983ad006609ec00082eb087e0efc3018843094e203455e8f372496177c21784690c6509461f583fc821701bc10c8013075a04e400082eb0a1e))) (q (q (ReplayFast.packedGroup 6 0x46cc003800f03fa055c25883ff0062014420d958f094e01e42ef8409239e11e41f9818b0b8e11fc31b8bb080630fe4027807900d2003c20d8035000e129c8d9965103fa41141ff8515019a18ec8f282f52582078c1fd84731ad6113441688db10825734908819f01da0b842da400f809e001c253804b00f2006c12480332eba46cc220800f011606ec02883ff06ae00c401b83451e56013413b828d03b20fe498680cd23ca4d0417a8215099a0a64954887307a20fca01bc033001e013c003975d03760ffc018863d23660d5c0ab8051088212c401b804b014203f406c89b1031e0b6417a81e30a1e16cc69b40a1809e00dcbae8441001e001c0dd805121d202ac00d8249006202848d983570972129c02580232d1e070491a811907f203348f282f52582012208cd26903fd0286003975d037646cc01b804b02e226c4026818914a257ec011934103824c32026c0072eba06ec25c803700f20d140ec804d01a6070c9c492348063013c00781bb00fe013c019800f037600c4220808b02560ffa045d75d00f20d84b488068801f013c00380332366129c03c8153001e0e1c1b3802d23ae209441388311fd255ac8f3823b13ce373c08e820e801f054c8ea8fb9009e00cc00391b302a6129c01691d5104a209c4188fe90142003c1a6811d0471003e027804b23661104bae8079011a001c0a991d51052426c4108fb3104a20c44138fe901420464ae4802d094e003c212821f1d9604249a08215053209dc1a281932bf6022a08ececb26da067c6dc400f966a013c8d984412eba00dc240800702a64754414909b10423ecc4128831104e3fa405081192582423401684b10972129c02584d30ea6047476580eb08560874064800f22c21ea496796450d6d04760278441006e001c253804b0212428c9a093dd100e0854286821d053e5b842e387a9079e454208cc02d006e001c253804b0a261124ab593dd0446428c76540a1809e001c01991b302a647544138fe91052426c253811901420d34ab583988143013c00384a72366054c8ea88271fd2047441288311052426c016808d003609242aa91b90ea6177c050411d884a55ac1d740a18882472c229804b1362001c01b975d0902129c03c80a12682042498680eb051a03240118211038a3f8c35b92350f4a0c22050c04b136200ccbae8079006e001c10a8299053e09dc1e78345031257ec13780a12a5d0466027804b13625d74240852f031e53a48668277051a4c34089d20d2681041e245845d0c9e14aa07bc02d000e129c04a8829104a3f744188ecb01d644641194093894208ea045c033069a01e41b3824d0111013e045801b0492000409183fd009e0eb484a88211f6620a4846802d000212d422e801b0492083421f96851e85022e02783ad0002006c124810708ba022c1fe80c70126046425a802d02a642541068821104e0bac7d991152b8e10fc0bd852902d63d0cad383831309024e04583fd01ee024c4108fb300360924000878508ba12d4a0b8f49087d03de000801b074a092205fc24108d20c2451e408b800212d400d8249000205b42c2804f1e6e2af4000801b049205b4a59808b08ba041c1d681190d920f7405f857513fe06fc291852705d6031421d834904f502fe00094b301161d4c277404f8002006c124878d08c602fc7a1804f296605b41348e6d0aea0e84211852706b1013e0008463003609243c680bf1e860864027810707fa031c0a0800108c61e347a18219006609ec3219251011609944a6814701ed013e02780330bce015c23d801b0492097c00084630f1a10b48ad84af096e4a1417e85d1112d013e216801b049200048ad804f0002118c00d82490f1a3d0c10c803304f6094407bcf4905d5013e1b48118804b11946bb401b8036456c21680250116013c240800100660eb407b810708ba472401e84b5082617cc8ca845b0c72177c1ad815518c60ff41968219088e03340898843023a10fc0bd847c8227000484688990cc210c40e940f7803610b48ad8001004a022c8e4803d08ba013c25a84130be6465401983ad1aee0ff431e8001063a439408c88290b9242340f8404f804a006c045803d0002472422e842d22b60d6c07b8d770bce17b423d924b096617e412d804e81ef006c00080250116497c00d810707aa0094045803d0002472422e842d22b60eb407b84130bbe17cc8ca811310e641bc33087530eba15b408c85c50315044e083914304f503de00d80bf896a000200dc007096a006a043d57f033901d625f93628037009403a801b06b606ec0aa817900f20d6cb28894680370d6c05f8179004a01d400d807900d20f541ab8155000e129c025965107fe1804425887308820a7c14d821504ee4d0408484f703560f7c53e8a8902f60d14a36401b82aa009403a803500f2006c1b391d71052209c8468fe92ca211041b5838680370d6c05f817902aa009403a800707aa4754414909b003603dc54890350e7201e41ad83d502aa2a441fa87bf006a563cb28806303161f943f7848105360a7c31a8277042a0ee477781e710f5006e05f815523aa20a484d83d506b605e40128075022600d4003804b00f22a4481a814f010e101c00d4113804a01d407bc35b017e01e4b28827080eb001c253807906b601d4a6480e10112055c1ea80f7017e05e403f91d71e6220a4071909b08fe) (ReplayFast.packedGroup 6 0x400ca898883199209240f380b31a4a0ad42f1808301a6177c2fb81ed049e01ec014861b0a7907b631d80df160e0782069cabd09e63e82041c1ed0c26034c792900f010507b636f91370105034e80b8f2481670304a8981e71992220c8ee803b0036075c03c88f901660b2c06982431c4a049410040d38ffe200492387a50ab902ce14982dd05160a0c0e980d3016607120f3c079050e0f947a341d986720cec28241d78d9a1b5ca5489e31509074e18d900b0e56491a0aec15d004e112a0e8c75f0eb61f820e2c053031202da0e1c027245d048623f8109264205c40bc818f0a5e1da4b7485db219a0df400b801f024106fe01d95bd2b5a1ad4a5841bb831e11fc1a287990179067e1c29260833b4e9c0bd827728b50656046805d03d9064e013803482e7223c82f416988be09942fc924b246e1a220a7c19329cd053609d801d2a4d05263ad942310d100be01785e91f5a5d520a3c18f17623e5c61d4137a7623f82095c353031a0f0405d4005a9ee000c00d81e326ea2094418907110523f740ad8207010e11fc00281c7025607ac11392d504ee04340ea803f29d202f40bd814a8257000c2fc811b2496096c15684a7021a124a002c5c1112a001208ec4130bba48d2023c04713d9046623f8523096a3d148ba870314ad044e3df8309163904460e3820f07f65afa07bc45301ed043eabf85ef1ffa0b9430a90c11f3a0c3c0e8819681cf0c5402980e682130654ac040fd896a052420540fb8c9e185a032c7b7032a019207bc7a90929036608690ca815b16cc102400d810e037c1eb40018a6e01e4000824705e200340a840a186860442037c47b2afe2fca00dc03b08ce00cc00d814d08f655fc21d86dd059e037200dc0330036081c0dd803304f64d841bb822b086a0114014802d009d006e0dd9361009e0d6c00d90090946090423489a700de161c01482e72d2607aa037c1bb26c207ca00dc04f0036028404c8033037600ec9b08467005202b40378ab30bf2492c2f884b1097248dc91a928f0b6e1a22037d3610376013c1ad84a3048211a403782e7161902860dd9361009e0d6c94d84a3048211a40868155143a29dc48d82e714f60f54070406fa34207aa027c46726c200ec1248269021e507ca608033000203740378abd009e19343258029015a48d415c82dd014227a2056c19d06c25a4c1eb406f8066037400085f901b202b403740d9806601ec1198207019a0fec0228c38815b00cc06e85f9234211da050c1b12991022e23f84be80ef53641ac83c3017901ce9c687bd00cb0f2405d405988b602b409a404f89fa1a12026c0570751012e0738053032e187a01bd04b22e100c61738173299500b61ea915f00c9009621a854880231cac486400f88e20eda003c02500ed000e02781bb001e013c0258007000600440c7852f29d200b403c847f00964d04aab9527106500b627884df268d00460088031001e013c00384a700f246cc0fe8157005a00dc04a823b104e3fa4ab54037801e013c00384a7011e3cc44148fdd094100460018031001e013c03c801b0492106c0288069207601fc17a8475002201643cd849a8023013c003800f236607f40ab80790836129c1ff804d0315000e007804f000646cc0fe40038062003c02780790006106c034801105ea4b042d7401180060fe4254800f0836013c00384a72462479446d80112615000e2548031009e001c253803700e61124001808b0a95000e46d88e51f66446c001408b801e16cc16f925101c501ce027847f095200c400780072eba12c4016808f104a209c4188fe900e610ac1198231140e5d2c11c4073809e001c253811c806f00c40278007094e01e410780e10a2a00bc1339094806b32bcab54031806200dc0398035009e003c8d981fd0892028403c808a8143001c25380ff27b900d60398031001e013c01b91b303fa055c960803508660e9c11c91d50a2a168a01ac04f00e646cc00781fd000e055c01884a7006a08cc01691d51b7208fc4034035809e01e496080730062003c8d981fd000e129c31d8035038e083c1fd84730a2a36e40168213033e4f7201ac04f001e00c48d981fd00e615e40ab800f009e46cc0fe91d71052244c84d8441006a001c253804b005a03dc851880709221882039c04f006e46cc00781fd000e055c01884a700e60f5c213804d1e620fc41d785c7031e598a039c031001e013c01b91b303fa001c0ab8441006a129c03c801b049202848eb8f31105220944898fdd106203648e5845100e60e6411d82df0bc25ac401681d680e700d4ac7804b00f2063ca748fe7052220cc0398209072207dc1bd813681b301e42ef80fb0f160e1c1cc84910c210286027801b049200dc8d9800f03fa001c0ab8441094e01e40c6834b0142113c22a847f239604dc2ef80fb0d86062c3df847916460b341cc40a1809e06340188037001e46cc0fe800709621104ac784a7009602f48eb8f31079220a484680a12396177c8e780fb0a664adcaab83988143013c025818d017a0f2400791b303fa001c03c84512aae0e64045cb35031500deb28804e8063013cb28804f0062014403c8069001e106cac78007094e012c1ff91b3088207f40ab80372396113c228804d07e6022c91882f529d2171c7f387ad268e57ec26f9340811709f401a88e30982426c0848112809b1354b0f4037809e)) (q (ReplayFast.packedGroup 6 0x14bc23f829305ba16ac26684e109b2138c18d83e700320a9c15287ce8033003c5c481390032007496882ab0d82189a09cc13b033e04d209bc52f031e11fc0078f9d29d202cc00e813b026a05dc1e2838507022e245d884e30b55011e046800f0006011c07182270b960b1c008825f138a2e541608b16808f0234007850f008e172c16381390d82020c09b82cd00f504e600782c72afe11ec14982dd0006097c21d855f08be131c0b0813101364cac0e14137801e000c36080830a6a1e7468e8432808f143c046800f0006172c16380b303fe12b4360875304be271416180472056076a059c00f0166091a097cc270746159409b4083801e020c123411d85620b0c9d340fb82ae063c1248c3b07b21d7cb1340ef804e059459f824b071902ce06f8150815b075c1a64083864a0e3202cc4810f4a1944359401180260e62007c0110b92003c0608123045d003e02c80110b9214a414982dd00f2000c041877d096a191c00785f5021a12046e7802927560bd48b085cf1af6078c25e8045086a11c445883b6801f0044041877d0ee20a4c16e800f0876173c50f931f11e1003e02c800303ce000c01380110a5217245da813d096a020c3be875300b20a4c16e84811b9e4eac31c91611af612f404a882910424234454800f074e07c424c803d03d5003e3a9800f203e0e62041c0110a52016e25a845d25b101660088529096a3e5201ac30506220624969402f831256fa008c083016601646e78035015a00440778003086a078c0f081eb02b6089c0174011815a020c01a8011016601646e7828b010e0a4c16e80030abe016c7ce84bd099e0d7c805817b0e5603ec1ab810500fe1374a5f885a81f7000c01380911052217407d84dd011103ee0018027012220a442e80fb01ff137407140fb8006009c04888271fd2208445d850f02b616cca80858f0ea657da056c01101660164145808701060a4c16e80ad00ae157c02d89b1099e0d7c80597050e565b3c9fd40ad80b2020c01a8dcf000602b41ab81e3073e0bd206bd0eb102a4a7a056c0b300b200d40088dcf0006009c05682f703c218f4048882928d6286a056cdcf0006056c07d80d71e7e02b207dd375104e3fa4253956b1e7e081206bc03d051616a420685df08a629d48da8249211259c201ac011016601646e7828b00661204043808305260b7400183ff069a0e6401380ff006a129c07d83ab007a16a42068453236a1acc3d291cf01ae123c10884c7208103ee9ba8827222a20948389473101e0e9a008c0b300b2373c0198083000610bc21d801101de0eac11380f481df03ec00181e300fe011411380ee81f7000c07d90d9104222a411380e3011207ac953804508e2107431c935a81f7000c86c882520e23f2c0f585e902fd03d61ff834d074e451c9ba40efa4de078c021c53f00fd00460598059087603bc1458481010e0a4c16e8011008603d41f68235058903d68cb92d2808700f4145848105260b741818055008607049698023080617ec0979192802302cc02c808705260b740d2803d087603bc14584810106095c15b8011060601540e092d30046049409780d7270e00844f981f6802302cc02c808705260b740d282b704ae00f421d80ef0066020c07a91b508a619443278363246a5074264848f0636138400840f5a0822bf40fb870103dd03be187891f01f60afa02cc1f30166020c02c81ed0876157c26780830bea000c01387bf022e054c84a88291042209c7ee88bb222a3fa4077834d08660e6407f80352a0211d406c84ab01ea190c985831f04ee0952077c8f100ae11ec14982dd0006004c0eb85b3293205ec7ce82ab050e4be4395862680b302cc04381f301060a4c16e845f0236074c07288f50bc607f408e845508ae4fdc077824902aa000c25880d7091e13940bc810d00b2259208ec00305260b7404380e50bc623d42d6811b08be047407784b10a62123c93d84e109c6102c33481390ff2078c1e780d881df000c22f829305ba11bc124813903c6081c0f586431f6e03ba072c45f08f610ec2af84c709b2039420541d38166021c08d845f03e6020c14982dd040211ec21d855f11e2133c263809b01ca1a1493d840b0b7614cc91a818d0c1e074a100c5e303fa07fe00181ff0836081c679807a83ff16cc00180df03c64dd4321882112c253b20fec24f01be078208ec11d0e924a0a08ed24508be0a4c16e938d0f7a0c3c1438619017a007400b801f02761164959811c83e7020c14982dd08fe14bc0e785c7218e53dc0f6846f028d07b60f680028167020c00186bd0d7e02cca7b81ed8bea079e2fb83251e7e081a059c6bf0d7a020c059801303ae17d4192800326ea16cc79f8827040e44541d983b483af0c9412740b387fe0d34219839908ea000c2fb80ff26ea157c1da8821097a05ecb90408381061af444180d28107020c2e380b301a7030400d8003083e544c66485e30bee09240f6824f0ab601ea059c0870106171c2d680c100360a4c16e8079000651eca3e9199051640bc0d28d25007e54a4165825d042a092405981e1074e156c0f540b387f609248cc91970e5605ec240801b23ba11842ea813d02521fe422d879b0f4a18e42e9842f01660e6493e834c8167000c0598089005204342a440b38006144440b90dc810f021c06f90fb07ad020e00d81d701820a4c16e8003083e) (ReplayFast.packedGroup 6 0x14ac32887910106014402b83f081071174240852b0ca214a4242855709c245d202bc011008e0004221800f006200948e4806f08ba120429586510f22092400183d900ae51dc5a588270b5a166a037c01903d9015e25a8000804b00640018029021a04d41ff81e300fe011401240478062000422e852900320044124800f000600cc05985eb07b2110c0869477104e44540d981ab0b5a16e40bd84b50ada178c041803588fe4412018c0010a5200640088249001e0a4c16e8003006a01bc92580472496000c014824900ae00c403f40578492055408683d9006651dc4139115035605ec1448f9c808f0fcc05a80270063089c01840358002117423d852b0c7255fc02b852900320044124800f05260b7400180350516041c7d2817b008e0fcc0aa838d004e025408688291952423442e85ad09ba07c401e80b4808f003c02b8035051653a4000845d08f614ac32889b10f720a4c16e80190022117423d852b0ca2015c4d8957f0a522a8c50f85cf087600f48cf931111e20b8c13987290d32105201ac0ad000302bc0c6800f05260b740088019006a00cc006809d0b96011c22f824902aa000423d843b0abe0d4c0bc9275098e04c404d840b08b650a425c85330f264fba057c00f05260b740088019006a00cc006809d0b96011c1248155000216ec8bc400185260b740078011003200d4019800d013a011c124800303fa00042f585e30ebe143c256409d88be11fc0c7852f039e30ec22d83c5028e509c04d40478b5a0b1c5d8818f08d500d60088019001e00d42d68147058d00d600c80110492003c0018047006a0c840ae83f2806b003c0088249003200d402385590f2a0f6404e85f5051613442e5818f29d200740bc91d0813b00441248003001e00641ec855902aa009c04a8829104e226488a8159035e0d040bd8c3b0b961342023c011049200640aa800f00060ffc1c6834d004e03bc047850f10520e6444c80fa806b0044007879504920064023838d069a1d7c01a4047801e004400c87950492156401ad38702f223cc2e582c715bd00660088249001e000c00d80c126be096464d91dd1106128c3ca85cb058e00642ac810d01a62994140902e80330e341d5834d0ebe158a008c0190022030477d816704ba0272008c011003200cc1ff8003015e0a4c16e8019051612040088051006a095c01e804705ea441c0e7834b069e1642023c011003200cc1ff863d05260b7402381e3000611c421a804500a2120494f881511520edc25e857d0a524eac8e495ea808f006400880032906048412b8046824300cc072c3ff015f347403f404780320044a41803307fe18f4007828b00ae53a47ce817b05260b74001803d23860d7c1f382ed2aba54bc2ef8753008e212c8378658808f0fcc17a85b929322a8c1ab40198032107c023818f02f600640068011001e0a4c16e85f508360bd423a83f301ca41ec1ab843b0c5223c447685ff267d011e00c800d0022003c14982dd076a24dc06083f30bea011c17a80e5015d011e2dd83b51f3a11ec007852f2c46011c7fe86828033004466485ea8023048400c8011006604d600190951e7e20a41d3885d09ba5c4c15081ea8243006400880330006003c08ecf3f0b160e9a02fcf3f02a10066008828b001e000c02b8f9d29d205ec00c805f004e04f40478827222a03661638fba80bf0044145805729d2003c00c82c70b963e740bd947d0876000c0a98cad15962a5402f82b715010066008816b0b9e14a4abf829305ba0064168860b0ef200bc22e8574805f13b4686401982d614a45da4011802200bc00c80ad8a5211ec5518a1f275600f43294019803200be00884b505a9006604681e700050046046829305ba0064008847f031e14bc006802f046a0aac00e801700a604ec1a5851e805f14bc0c78257001e02b41e2802f0276007451194e92a4e0bb41419027199902b606c800d0a5e063c23f800f05260b745d882850b5602b461280b309c6047409a817702425a0c61382b325a5047612b818f015a04dc00e8a2329d251441ba811c826f14bc0c7800f0ed24ed409d801d144653a49d4811d8566309a06cc00d0a5e063c23f8257001e0a4c16e80830b561334056970506fe0e141ca8a23027502b614383e106960f32041c52f031e0f140a6901c808f11fcb11828523d23e72008c01904ae023400785cb058e011c041875300220c8412782f7015a1e7405787890cde28245498c11058230743158b588023023400184ad26ea056c287882700223fa42738552810704dc023800f058e172c04182f701b20bc2041c137008e003c04682c70b96006412b8083064202b405783b5023a060ca974083826e011c007808d058e172c00c80030326129c06c924b010503660019375104e445406c9499079e05ec1da8252826f003c163800d00320a4c16e80030bc602cc0fe850f095a1d4c3ad81690bed011e00785cb00f2000c1c494db28421eec3da8f9d06220c0437085e303fa045426b860703250066046800f05260b7400c8321084a093c0fe80ad08f6097c07294f708be0bdc16385932a5500660078047031e14bc09b82870506006402b828528ca3f9200cc047026e05840018027012a2094418813900322ec209cc2870a5e063c0078003078a40743b4813b054a0abc064839b05c251a200cc0b3026e0a0c143818f001a)))) (q (q (ReplayFast.packedGroup 6 0x23400080250296078200fc03329ee008400f4025800e3cfc001402180221944043829305ba193c91a94f70f52114c31c828b0066000c0038027011a0004010941d2572098400e808f1f4a20a42cc908d000e0a4c16e800326460472010c02500221944043829305ba193c91a87a908a600cc94b8f49004100960088651010e0a4c16e864f246a53dc3d48453283600940038003004e083401040258066007e00380031e7e0e9a008d1b50022007c01294f72081007e8da801f25762bf2012c28b010e0a4c16e836d0022121c0128235007a001c046800103ea07dc12b8331088a05bc2104025851621c4a7b8033000e02340018025074e0eac21a8227149203d2012ca490043001c00190d9105221740018007004e137405a854d0111004623f8a8f0f5e46d4145887106da021c14982dd00f2000418a830300aa082c30692d3002216642cf80210dd200bc37f80250071010e00080030462137411c403980f25b5c281402f810e0a4c16e847f151e01e4145830306da4b4c2cf8599005e5b5c284402f810e0a4c16e91b508fe2a3c03c828b10e20c0c1b692d3004200441058055062a0004012c4051d31008636990052dae12c44a2400f8516021c14982dd08fe01c4084848703f602eca3e8049001e004432780250c2e0b2c357833707ce25ec010402586720cec82d86af004348d44a2401188fe116c2ce8a8e801f51ec00f801708fe0a2c05d947d00e200cc003808d00f2114c8da8a8f208216642cf800f2a5209cc1f382cb03b210045d2400f846a48241654007801e001c00880210072010c060800102460924012823102aa18f401780a3033a0ed2017c00104620d0c35e902f016a05ec3ae83d90105009609182490182010c000802f008e4e9c10b80df004a580431f4047854e4d7a017c04300a6048c124802f008d014e09182490086030400086bd205e3beca41817b002e00fc03a806f0eba5804330839311f9010e000800304720eac01c8123049202140868efb290600fc1d38435014900e600082d2804b000411986bd043900860088003001e0392008c00f000e24d401083ff0022092401e86bd07e60a2c00083f900a20a4c16e844500b202840bd818106ae3e9417a84b5003a170c95c81188043003c49a85f48023008438980108043003c003893507fe17d431e86bd07e6120412b800107f2000c1ab814524aa238c46f908d10625af42ef914105590046001800f126a17d40f18435008a0fec240825700020fe4028829305ba00f425a93bf090a472413085f3232a00a408680cd00420354008929f102e20bc40280e9036a5a7a008c003001e001c49a810d005217d421a80450516120400083f900a20a4c16e821505825c1403380bb0212205c0bd82db05e9001e00780250182000400380390182544c0218007010e030414982dd000202742fb8239075612048178efb233206e4008805306360b241e3825d0c7209241a194612c6d027602180070182000404e900304ba092427480df013d028e03d80df03d50276003808701820a4c16e800100f20a2c817809d1df5027e10b901303d5010e003808701820a4c16e800100f2010c2f1828b205e3bec596809da3320044029831b15ce3d1a021c0c1000200e6a41804300720402021c03b01a1001e0608001000e092405182d2800f00041ad8007008603040008085013a01ec118863d01be050c0f5819d126d0276a7b8047812a000c0dc8343008d0256000810a805f050c06093a704ee000cb4c802e810b00040018433047206441d5408386e2224c7d98ff127865b740dc823080eb04f421c8465013d01be0a880b50bae0872023d50709b9010e043829305ba2cb477d801700020b4c8de80850b860462017c85509b9009600783ff0c7a00940f1802f05ea11c4000973b07f100be14982dd00a200942f5802f00620fcc145847f0006078c00783ff00020fe40239199021202ec243817b00b238440214059888a09241ec875d223a0e4c449404785260b7402880250bd600bc01885c30a460a2c000804719ce4ba4327934500af15bc0b785c30a4615bc7a4847f029e000454c838f072e2554162904f15561412023c45d005d00c62e181fb01ee2ee2017c0250bd60a2c007800107f2014414982dd06ae051401783f303f6566402c87a90346171c0bd912b049205d415d8a6c805f00940f1800f07fe0d5c001804500020fe492a88df20e20ec2012d4f7001e17d41458f9d0002014414982dd00220094017843b051601647ce8a2d288a0b8c08184c707ca0f2c0ef8567225500be012800105ea0fe400185c9025a0d5a012c001001e17d41458f9d002211ec14982dd07e600942e5925b0c1610ec017847b00a228b4171860909c60f2c1de812f143d009617a83f30b72003c2fa800105163e74008807900325b5c5314019821a000a008c30525b9003e149801b00a200cc20d82dd0bd6037c23d800f07e60064008846325d201d482c40118066004200cc2930036003c1f980330bd6014416e80190492157c263846e8033006c019841b05ea003c1f986bf00020fe40289741023601fa007c01b00020fe400787bf0066006c2f5847b0836037c265800506ae118c29185c30c8100460028356801f00cc20d825105e9000600c8011001e0a4c16e800108ba00c4023802523924efc2f9806f0902) (q (ReplayFast.packedGroup 6 0x27602e8002810b11fc4b2809d1315015e181830100ad017602e808480630174018402f80ba00ba057c0af004102b651780f0802b029400a401f8442007a055c5c1004102a622f80fc8147114c32b409b8bb605e204ac1950041020e2408106810306dc0104079a1560082032c47f00c901d600d83f680e3006c051406f804a518a033c0251fa50166878802080a7120435b403988fe431a012c22b004301e4019808300ce01d4001805d00b253dc0128085264200846e788f30ed2026c0bc8381070a1d6c4e54021800601d40109375104e3fa488a88251062208402e8085007201140ab810d005201c4059805302e2031c08a83351b7244fc28e8080804b000c02c94f70072011403380750066020c0ab810d005201bc03882dd08c2339c21a929f102e205440d910b105e445404a8053227e4954063809b01023b2c11684a70a82507424c8024810314540d681b302fa153c0de81b901010256001805929ee00e40228435253e205c837910b00ce01d4019808302ae373c0a4809a80b300cc033807502ae000c014805d05ba01642d9812d00a602a401c843b11e202540b183f6812b016428780330106008404a922f0d421d6c03140a980b211c4001804507f6019c03a850f0066020c21a80d680f302a4001806700ea006c0109375104222ec02e808500f24684002803900b210ec28785b308ea524a054c07900ce000c03491a1007253dc02c80c10f7e172c166406788ba02ac02c8067015a000c02e84b5017e02a403c40bf8006017401080850052120401980f90106045419a832f212a20847d9874b00a602fc7a187530aa902fe12480470256072a056c0670042054c001805d010a02ac02c810d12ca02b4019909510423ecc3a5805302d6011c4b540ad80f2000c02e8067015302148d083470071019e25a80ab00b2000c79b842f064600e4022806709f60d5420b805280cf0c8c01c801b0156019c03c806901060164001822500c5019e00d80ab0006043402e806700c61efc05f80630f7e52cc0564067890202ac02c8323007211c400180451e6e10bc55e845d021a00a402e806f05ba01f42e4857700a61d2c41f9071115a019c9e080a9097a47242f98505232a1fa496c40ab815601e40728bb3007103968d08002815711fc22e800300ba01bc16e8b81015603940108085012a02e401c92cd002e4cb2072c2dd00de03465c08abd0076117467380330b8615ac08c40ab8b86117497486a905ba01bc5c080d10a4611fc882856f0b4202ac4aa8b8108ba339c974864f0066131454c8329014605ba068c45d25d2039406885c30d522ec2072c18f0006017400080850f3253a425a81be813b4df404e40d58b2e0bc2026c47b047a0132057c0d5075500560578014806f000c02e8085006e0922070c5cd049d037e03e806281ab00ac6888fc71a81007e00f829e806f0f5402389c1006e2692069c4c30f025532000c0010b79034600081ba809700040254037800200da026c0010099024e0008092817f000405f40cf8002044a063c00102210306000818a8167000427a401580020052057c0010ae502b6000832680c7000403140a9800211a2052c0011a09028e00088508143000455d409f80021fd204ec001224d026e00089e6812b0004a48409180020d12047c0012ce902360008fe6810f0004a5c40858002031a041c001070d01f6000830880f300041bb407580020d9a038c00106c901be000836080d300043614059800208ea02bc0010521014e000820e809300041fa4047800209c2021c00104d900e600081c680630004122402f80020902012c00101c100860008068803f00ac439887510ae53f2009c00101cd004618c8313032d003e000826e801b129c21781e8800f112417b851b043d00060018007004e00040068011046600cc145800f0472088c009863d0122209c88a803d003e085c7ce8aa302f6087c0ad85b31f75007e414908d000e000ca35865a80270044000800d046600cc0038231273620a442e8042802300340018007004e0504008803307ae004c16f847f29ee117c10384bf003e289c03d401f85260b7412d803d249609fc054923480230044007801f00260e6200fc0070282000c013808f10423ecc008801f0e96000c0038141004e023c414885d001e03fa00fc011001e0a2c0098003000e0504013808f10423ecc000803d1e7e08147ce8aa302f636e428940138006001c0a080272b96023a008c007011a07b400180070282009c0068433011e20847d9808d29ee1d2c009400d800e0234000868d064a0044006801f0471003621d88f10002157c11e84c729ee11ec006829305ba117c04d927b021e287c2908681057a552200fc007002253dc04683250006009c00f839880231a3400881fd000e023419285f7012a003406f829305ba12d46098151004209442f1402188c60a4c16e8007011a000423f80cf25f90046003868d012a023419285f701be000c0138643002200142f1401f8c8600460a08172801f00442e1847f0a46431c007829305ba001c046800114922ed48ba864f0d361684262877902dd0046a7b800f0d7a00cc003811d0005003e008864f0ca21164229800f010e0a4c16e828b000e02340009235003e170c0188056803f021c23f829305ba0a2c00f86af29ee01f4008864f0c2e0c0c969817b000e) (ReplayFast.packedGroup 6 0x1f44e340118f7e00b40088014805b055c006801123ba0d5c0a980110f7e005603e899680230034001813d006a00b400a835705ee43b441489130062011c0068015000600d41ab802d05ee04f48768829122600c43df801080630034010803301e6093a00ac035005a00843df8031006600dc17a841b002a16c423a879d04ca0ba4124890f11b252da01bc031006600d4016813d0006008487688291fba00dc16f809304fa09940af8248806f000c09e90ed104e3fa401887bf030e09241328080806300d40238397071600c48b4802080631efc0e8801180fa0e2c09e8031002100d600d80068063001c018802d132d00c60069522805b003404d401193de16543e88a02801b000c006800700ba12d422e802100221efc03e802d138e506c0f28025136900b60068011000608ac017800f019d00460088003001a001c02e4011800612d422e802d004200340188035006e17240318097012a4724a0d85f300722d2c02d91950e3e1c6c1d780110b0500e600687850fde145c1244037a5d2170c7a490770f0a05bc000cdcf000100d60188003006a017a018c003006a12d422e802d004240ec1f98051005200c40f18067102e20f40c28003004a003417a874b006e030c1fc4035801a4e9ca7b843b143e018c67088f08063000c0168029001a004ca7b80c0805b0034003401f938a25ac0d489c0801b003400f85c900f900ae0128982803f007c00684b5108e01f200fc02d027a008400d801f000614940068033012e497c054822b085e10ec83a8045005500b625a800d1f2a01f2015c0ab040d007e001805d001a00cc03e801f2afe11ec04b84630b92028c295804c803f00a40198013883601bc0f1400d801a00cc009802b0006007c123402b801a0d6c0278033002600ac0108463005a000c1ee8153021a01748768827222a06cc0d585ad0b7205ec16f803501160192016c00d0006007e010827d00660d6c027805d003d00ae010841b0006027413e801f821a273c4be8057011a151200ac02107e60bd420d80c500fd004e00f8013006600341ad804f0f1a118c001805d2e460054335805b25d211542938072803f00343c684630d02116402d4013801a0f8c019835b009e1e34231800300ba172483d801507164d2417784550026012c02a8b32802b00343c6958500b50036006801b0b9212d4069400d804209241ea801b0006017402489ee800b0164002400b87f611c498c8066800f000c003810d08c200ec0108025001610cc0d891a100620eac1d387e115fe0372005c003000e0094005800d0082031c2ef83a7008a10d4057400d8006001c005802f0902009408684271262118401d802d1466055c09f8043069a08e4294852b0106193c27c84128017002c0018025021a1184010838d00fa0f7401887e128ba098c0678a4f170e0284555400b800600940868021001600c4124400b80060434213893108c252cc9c78aff069a04f411c812d019a0e64673822d1a060034a0e40078056005400c800b000e373c01d801f00e2148c2e288a70072029c43680d0803f000c0178021045600a432f802d008253dc2ef8003004208ac31e8f1f000607ac32d8fc500cd001e001802909021a343df802100c608ac01780310492001c0b3858500da01a400f8a1d0082177c06380750b663c7c0714075800602240f080450331007e001802102ae069c04485e9003d01b63df80210fc6027c3f687f100da28745218a39148228fc0ab83d30dda23ba036c4f109f63cda034c003004208ac017802914762a0402081570bbe3c7c04440078042000c115803104920a5400180290c7a001c217806b102e41bc417883d0a263f0c2ef8abd094e3b2c10d400b8006005401580190902002c012863d08c2000c01080310492098ca598aff0cbe001c217806b102e2074837882f21360a7c1e78fc3203e177c3a98abd00ee129c2494007800e197c001802908c200ec010840f1e6e177c2538569102e212c4398061053200fc004827701d602f4416817b1f663eec08f85130b66088a018c02907aa0a7c4398875105e41c40358061085e002479b84a7196d002e0018dcf004a002c18c8307062e10ac2a28031027e00b60cd8a3301322872005c4611b9e00ec1168003004200940348ce7039200a431e941d239e129c5c0840f0cbe10bc03581f903d2205c480887500120b5c06680cb105e002c114802d086e087c13c80ed053a21fa034c30d05fe0c2c04b8545006228f2015c003021a00ac00a87bf08c2000c0108029016602d4060806900da0924a2e8263010d01b6001802107aa0a7c43a907129ee019c103402b800602cc03d802b004201b403a80a5102d01d6001806100d601142178075040d01ee001802100f602d613e8029053221cc43a8fd720e24644b5840b3804a000a052c85709b9005600a80a50c7a000c086802508c200ec010829f10e621d4837907100d610bc8fb40a588c200841ee80a50166528405a80bf02a2031e21d8074817f0084001806d048e06e4110810d00520fec02281d5102e206c42b8fd71e4e4454af793c30192033413b8341043a441c0e680db15de04cc0bd80d881670264001810d00fa0094043cb1d149e0ce455583150061005600191dd200604f4043801504c6020603e8080810f400c8ee808702da029403e89ee80ef0e6c9d7849700ed))) (q (q (ReplayFast.packedGroup 4 0x1c00d83f326ea209483880330009001e0088003000e003c1f9801529ee017a00ac01101be003e008800f08fe1204060400f8022001c02080c100220034021801f000600841ea8249000e00ac0b881c50a8a0cbc1818307002a010403183cf002e04a40938125003a0e5c007803d00464e9c05c8a2f208217ec02487fb210e100c01289b71366188c4d64049812e13943f184f1091e45840294023879e1a9434e80b1213a1d4427284f100460774056401d800600944d2401780420f5412480030056010c00f8015079e02ec05b801d002e012484e8397133a06844e24049801a00841ea8249000e05c400184f109f61034228813b0702585a021c00d0022001c0158171038a010403180970e321cac06091992606465c048401f802200ac01083d50492001c0208063079e010c1cb87ed003d010e0158003021a0034008802107aa09240038171022e0f4c1ed897f13021bb43928925111a53744b7838112d500ae00380470056010a023c00d02a6055c1ab4043a556000a015c02b000501060068003079e171c000904702e208dc015c015005500ee0128060807300cc00340378876023a005c00d00520d5c28783ff0d4218f40058a8303c500c601082070b2e0812016c03500b9004601a800300ba004200ac0f906721512008c0110f7e) (ReplayFast.packedGroup 3 0x11d40f18849087635ba004c011018200e400880050012000c060848100c6001c00782f5020a002c0128029021a055c0d980b9109a00fca61400f800a01e40014009805a000a003c005001a008401a83572156000a002c003005a001c019801b000600140148037002500160068003000a001c019802101c200dc0f0400580064dd4412883120e2009c003801b008e04340028649001200ea002c003021a4dd44129071004e00841ea8249000e00143c184a72496117c115802f00c201ac4dc819b008a10bc2a0840b135e177c2a8849f03d500160068011000e006c019802100060c841f9824701aa003400880030642)) (q (ReplayFast.packedGroup 1 0x1c990808512ca0fa42a240078006002400d805d000e002c00480331e7e00dc018400b800a002400d8033000e0bd4082841b021a055c8d0850f0366) (ReplayFast.packedGroup 0 0x8800d000e003c0018019006a0d5c1f9809d02ae00040b880051316)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok46462 : (runProg 6 (evenMask 217) (s46462,get4 s46462 0) p46462).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h22 h38 h52 h56 h71 h74 h80 h85 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s46462 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3316,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z964 91),(R Z4882 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u98 Z1749 98),Z5773,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u52 Z2597 52),Z6918,(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨Z188,Z3566,Z188,Z188⟩,⟨(R Z1173 u7 7),Z5081,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z6065,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨Z2800,Z7340,Z2800,Z2800⟩⟩,⟨⟨(R u91 Z555 91),Z3813,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1379 91),Z5247,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2270 108),Z6484,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2976 121),Z7655,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u16 Z728 16),(R Z4749 u8 8),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1534,(R Z5452 u22 22),Z1534,Z1534⟩,⟨Z2390,Z6719,Z2390,Z2390⟩,⟨Z3198,(R Z7817 u104 104),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3372,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1001,Z4908,Z1001,Z1001⟩,⟨Z1799,(R Z5853 u56 56),Z1799,Z1799⟩,⟨(R u52 Z2651 52),Z6957,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R Z296 u69 69),Z3615,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1228,(R Z5101 u22 22),Z1228,Z1228⟩,⟨(R u121 Z2106 121),Z6089,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2839,(R Z7374 u104 104),Z2839,Z2839⟩⟩,⟨⟨(R Z642 u5 5),Z3841,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1396 27),(R Z5325 u22 22),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2299,Z6531,Z2299,Z2299⟩,⟨Z3052,Z7685,Z3052,Z3052⟩⟩,⟨⟨(R u16 Z787 16),(R Z4777 u8 8),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1551,(R (R Z5504 u22 22) u56 56),Z1551,Z1551⟩,⟨Z2429,Z6776,Z2429,Z2429⟩,Z3233⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3446,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1038 u116 116),Z4950,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u108 (R u98 Z1859 98) 108),Z5974,(R u108 (R u98 Z1859 98) 108),(R u108 (R u98 Z1859 98) 108)⟩,⟨(R u37 Z2714 37),Z6991,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u71 Z382 71),Z3689,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨Z1246,Z5142,Z1246,Z1246⟩,⟨Z2188,Z6282,Z2188,Z2188⟩,⟨(R (R Z2906 u104 104) u116 116),Z7513,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u16 Z673 16),Z3882,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1447,(R Z5359 u56 56),Z1447,Z1447⟩,⟨Z2341,Z6598,Z2341,Z2341⟩,⟨(R u121 Z3136 121),Z7721,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4802 u8 8) u22 22),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1590 91),Z5601,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u16 Z2455 16),Z6824,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3265⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3517,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1137,(R Z5017 u56 56),Z1137,Z1137⟩,⟨(R u101 (R u98 Z1938 98) 101),Z6017,(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z7028,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u10 Z472 10),Z3746,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1307,Z5177,Z1307,Z1307⟩,⟨(R u108 Z2254 108),Z6394,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2940 121),(R Z7545 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u10 Z689 10),(R Z4659 u56 56),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1504,(R Z5413 u56 56),Z1504,Z1504⟩,⟨Z2367,(R Z6628 u104 104),Z2367,Z2367⟩,⟨Z3175,Z7786,Z3175,Z3175⟩⟩,⟨⟨Z920,(R Z4838 u8 8),Z920,Z920⟩,⟨Z1634,(R Z5703 u56 56),Z1634,Z1634⟩,⟨(R u52 Z2542 52),Z6855,(R u52 Z2542 52),(R u52 Z2542 52)⟩,Z3297⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3323,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z973 91),(R Z4888 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u98 Z1755 98),(R Z5798 u56 56),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2620,(R Z6924 u104 104),Z2620,Z2620⟩⟩,⟨⟨Z192,Z3575,Z192,Z192⟩,⟨Z1183,Z5085,Z1183,Z1183⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z6069 u104 104),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨Z2804,(R Z7345 u104 104),Z2804,Z2804⟩⟩,⟨⟨Z565,Z3818,Z565,Z565⟩,⟨(R u91 Z1383 91),(R Z5309 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2274 108),Z6500,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z2980 121),(R Z7661 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u71 Z761 71),(R Z4756 u8 8),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1539,(R Z5461 u22 22),Z1539,Z1539⟩,⟨Z2401,Z6725,Z2401,Z2401⟩,⟨Z3202,Z7840,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3378,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u52 Z1007 52),Z4912,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R Z1814 u97 97),(R Z5870 u56 56),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u52 Z2661 52),(R Z6974 u104 104),(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R u71 Z332 71),Z3642,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1232,Z5120,Z1232,Z1232⟩,⟨(R u10 Z2124 10),Z6094,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨Z2847,Z7385,Z2847,Z2847⟩⟩,⟨⟨Z648,Z3860,Z648,Z648⟩,⟨(R u27 Z1404 27),Z5331,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2311 101),(R Z6571 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u108 Z3094 108),Z7699,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4787 u8 8),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u27 Z1559 27),(R Z5508 u22 22),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2433,Z6795,Z2433,Z2433⟩,Z3245⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3469,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u21 Z1053 21),(R Z4954 u22 22),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u37 Z1883 37),Z5986,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u101 Z2729 101),Z7006,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z406,Z3694,Z406,Z406⟩,⟨Z1251,Z5147,Z1251,Z1251⟩,⟨(R u108 Z2200 108),Z6358,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R (R Z2911 u104 104) u116 116),Z7520,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u10 Z677 10),(R Z3979 u8 8),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1470,(R Z5378 u56 56),Z1470,Z1470⟩,⟨(R Z2350 u38 38),(R Z6608 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3143 121),Z7726,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z883,(R (R Z4810 u8 8) u22 22),Z883,Z883⟩,⟨(R u91 Z1597 91),(R Z5634 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u108 Z2473 108),Z6830,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3271⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3524,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1141,(R Z5051 u56 56),Z1141,Z1141⟩,⟨Z1958,Z6021,Z1958,Z1958⟩,⟨Z2784,Z7035,Z2784,Z2784⟩⟩,⟨⟨(R u10 Z480 10),Z3752,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u10 Z1327 10),(R Z5187 u56 56),(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u108 Z2258 108),Z6452,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2945 121),Z7558,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z706,(R Z4735 u8 8),Z706,Z706⟩,⟨Z1512,(R Z5420 u22 22),Z1512,Z1512⟩,⟨Z2371,Z6656,Z2371,Z2371⟩,⟨Z3181,Z7794,Z3181,Z3181⟩⟩,⟨⟨Z925,(R Z4847 u8 8),Z925,Z925⟩,⟨Z1645,(R Z5734 u56 56),Z1645,Z1645⟩,⟨(R u52 Z2554 52),(R Z6861 u104 104),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3339,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z982 91),(R (R Z4898 u8 8) u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5842,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2639,Z6930,Z2639,Z2639⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3596,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R Z1196 u85 85),(R Z5091 u22 22),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u57 Z2067 57),Z6077,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2827 u56 56),(R Z7362 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u108 Z600 108),Z3823,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1388 91),(R Z5316 u22 22),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2281 37),(R Z6504 u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7666 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z766,(R Z4761 u8 8),Z766,Z766⟩,⟨Z1543,(R Z5468 u22 22),Z1543,Z1543⟩,⟨Z2406,Z6730,Z2406,Z2406⟩,⟨Z3206,Z7847,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3415,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1018,(R Z4933 u56 56),Z1018,Z1018⟩,⟨(R u52 Z1824 52),Z5953,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R u52 Z2669 52) u56 56),Z6980,(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩⟩,⟨⟨(R u71 Z343 71),Z3651,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨Z1236,Z5125,Z1236,Z1236⟩,⟨(R u108 (R u98 Z2145 98) 108),Z6246,(R u108 (R u98 Z2145 98) 108),(R u108 (R u98 Z2145 98) 108)⟩,⟨Z2855,Z7396,Z2855,Z2855⟩⟩,⟨⟨Z660,Z3868,Z660,Z660⟩,⟨(R u91 Z1424 91),Z5337,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2320 101),Z6582,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3106 57),Z7704,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z4793 u8 8),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u27 Z1566 27),Z5533,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2438,Z6801,Z2438,Z2438⟩,Z3252⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3473,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z4975 u56 56),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u101 Z1891 101),Z5995,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2740 101),(R Z7011 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u1 Z424 1),Z3708,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5153 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2207,(R Z6369 u104 104),Z2207,Z2207⟩,⟨(R u121 Z2932 121),Z7534,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z681,(R (R Z4035 u8 8) u56 56),Z681,Z681⟩,⟨(R Z1494 u85 85),(R Z5393 u56 56),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2354 u38 38),(R Z6618 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3155,(R Z7770 u104 104),Z3155,Z3155⟩⟩,⟨⟨(R Z906 u22 22),(R Z4826 u8 8),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u16 Z1609 16),(R Z5643 u56 56),(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R u121 Z2516 121),Z6836,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3280⟩⟩,⟨⟨⟨Z178,Z3545,Z178,Z178⟩,⟨(R Z1145 u85 85),Z5062,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1969 37),Z6038,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2791,(R Z7312 u104 104),Z2791,Z2791⟩⟩,⟨⟨(R u10 Z485 10),Z3757,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1351,(R Z5204 u56 56),Z1351,Z1351⟩,⟨(R u108 Z2262 108),Z6460,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z2950 57),(R Z7635 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R Z4740 u8 8),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R Z1524 u22 22),(R Z5432 u22 22),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2378,Z6678,Z2378,Z2378⟩,⟨Z3187,(R Z7805 u104 104),Z3187,Z3187⟩⟩,⟨⟨Z930,(R Z4856 u8 8),Z930,Z930⟩,⟨Z1654,(R Z5739 u56 56),Z1654,Z1654⟩,⟨Z2574,Z6872,Z2574,Z2574⟩,Z3307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3353,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 Z993 52),(R Z4902 u8 8),(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1786,(R Z5849 u56 56),Z1786,Z1786⟩,⟨(R Z2645 u116 116),(R Z6951 u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z287,Z3603,Z287,Z287⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),(R Z5097 u22 22),(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨(R u121 Z2093 121),Z6081,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2833,Z7368,Z2833,Z2833⟩⟩,⟨⟨Z628,Z3833,Z628,Z628⟩,⟨(R u91 Z1392 91),(R Z5321 u22 22),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2290 37),Z6524,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7677,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u16 Z778 16),(R Z4765 u8 8),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1547,(R Z5492 u22 22),Z1547,Z1547⟩,⟨Z2418,Z6770,Z2418,Z2418⟩,Z3210⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3425,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1029,Z4941,Z1029,Z1029⟩,⟨(R (R Z1840 u34 34) u44 44),Z5965,(R (R Z1840 u34 34) u44 44),(R (R Z1840 u34 34) u44 44)⟩,⟨Z2700,Z6986,Z2700,Z2700⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z3665,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨Z1240,(R Z5134 u56 56),Z1240,Z1240⟩,⟨(R u108 (R u98 Z2157 98) 108),Z6260,(R u108 (R u98 Z2157 98) 108),(R u108 (R u98 Z2157 98) 108)⟩,⟨Z2887,Z7506,Z2887,Z2887⟩⟩,⟨⟨(R Z669 u69 69),Z3876,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1428 91),(R Z5348 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2330,Z6591,Z2330,Z2330⟩,⟨(R u57 Z3118 57),(R Z7710 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4797 u8 8),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1580 91),(R Z5582 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u16 Z2445 16),Z6818,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3491,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1133,Z4989,Z1133,Z1133⟩,⟨(R u101 Z1901 101),Z6006,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7022,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R Z455 u74 74),Z3741,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5173,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2250 108),Z6378,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2936 121),(R Z7540 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u16 Z685 16),(R Z4131 u22 22),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R Z1499 u85 85),Z5402,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2361,(R Z6622 u104 104),Z2361,Z2361⟩,⟨Z3168,(R Z7775 u104 104),Z3168,Z3168⟩⟩,⟨⟨Z913,(R Z4832 u8 8),Z913,Z913⟩,⟨(R u16 Z1622 16),(R Z5659 u56 56),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u121 Z2529 121),Z6850,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3291⟩⟩,⟨⟨⟨Z183,Z3550,Z183,Z183⟩,⟨(R u21 Z1149 21),Z5076,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1996 101),Z6047,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2795,Z7334,Z2795,Z2795⟩⟩,⟨⟨(R u91 Z546 91),Z3795,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1357 u74 74),(R (R Z5218 u22 22) u56 56),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u108 Z2266 108),Z6470,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z2956 57),Z7641,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R Z4744 u8 8),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1530,(R Z5442 u22 22),Z1530,Z1530⟩,⟨Z2382,Z6704,Z2382,Z2382⟩,⟨Z3194,(R Z7810 u104 104),Z3194,Z3194⟩⟩,⟨⟨Z934,(R Z4863 u8 8),Z934,Z934⟩,⟨(R Z1658 u80 80),(R Z5749 u56 56),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u98 Z2586 98),Z6877,(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3312⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z967 91),(R (R Z4885 u8 8) u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u98 Z1750 98),(R Z5775 u56 56),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u52 Z2600 52),Z6920,(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨Z189,Z3570,Z189,Z189⟩,⟨(R u71 Z1180 71),Z5082,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z2016,Z6066,Z2016,Z2016⟩,⟨Z2801,Z7341,Z2801,Z2801⟩⟩,⟨⟨(R u91 Z557 91),Z3814,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1380 91),Z5251,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2271 108),Z6486,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2977 121),Z7657,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u16 Z731 16),(R Z4752 u8 8),(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1535,(R Z5453 u22 22),Z1535,Z1535⟩,⟨Z2392,Z6720,Z2392,Z2392⟩,⟨Z3199,Z7834,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3373,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u52 Z1002 52),Z4909,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1801,(R Z5857 u56 56),Z1801,Z1801⟩,⟨(R u52 Z2655 52),Z6958,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R Z297 u69 69),Z3616,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1229,(R Z5111 u56 56),Z1229,Z1229⟩,⟨(R u121 Z2109 121),Z6090,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2840,(R Z7375 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R Z643 u5 5),Z3854,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1398 27),(R Z5326 u22 22),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2304 101),Z6532,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u52 Z3063 52),Z7686,(R u52 Z3063 52),(R u52 Z3063 52)⟩⟩,⟨⟨(R u16 Z789 16),(R Z4783 u8 8),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1552,(R (R Z5505 u22 22) u56 56),Z1552,Z1552⟩,⟨Z2430,Z6777,Z2430,Z2430⟩,Z3234⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3447,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1039 u116 116),Z4951,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u37 Z1879 37),Z5976,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7001 u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u71 Z385 71),Z3690,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨Z1247,(R Z5144 u56 56),Z1247,Z1247⟩,⟨(R Z2193 u44 44),Z6286,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z7514 u104 104),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R u16 Z674 16),Z3883,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u21 Z1455 21),Z5366,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2342,(R Z6605 u104 104),Z2342,Z2342⟩,⟨(R u121 Z3137 121),Z7722,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4803 u8 8) u22 22),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1591 91),(R Z5604 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u108 Z2462 108),Z6826,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3267⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3519,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1138,(R Z5038 u56 56),Z1138,Z1138⟩,⟨(R u101 Z1939 101),Z6018,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2780,Z7029,Z2780,Z2780⟩⟩,⟨⟨(R u10 Z475 10),Z3747,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u10 Z1319 10),(R Z5179 u56 56),(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u108 Z2255 108),Z6396,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2941 121),Z7552,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u10 Z690 10),(R Z4711 u56 56),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1506,(R Z5414 u56 56),Z1506,Z1506⟩,⟨Z2368,Z6653,Z2368,Z2368⟩,⟨Z3177,Z7788,Z3177,Z3177⟩⟩,⟨⟨Z921,(R Z4842 u8 8),Z921,Z921⟩,⟨Z1636,(R Z5704 u56 56),Z1636,Z1636⟩,⟨(R u52 Z2545 52),(R Z6857 u104 104),(R u52 Z2545 52),(R u52 Z2545 52)⟩,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3325,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z977 91),(R (R Z4890 u8 8) u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u98 (R Z1759 u97 97) 98),(R Z5813 u56 56),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2632,Z6926,Z2632,Z2632⟩⟩,⟨⟨Z193,Z3579,Z193,Z193⟩,⟨(R u71 Z1184 71),Z5086,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6070 u104 104),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2805,Z7347,Z2805,Z2805⟩⟩,⟨⟨(R u16 (R u10 Z566 10) 16),Z3820,(R u16 (R u10 Z566 10) 16),(R u16 (R u10 Z566 10) 16)⟩,⟨(R u91 Z1384 91),(R Z5313 u22 22),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2275 108),(R Z6501 u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z2981 121),(R Z7662 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z763,(R Z4757 u8 8),Z763,Z763⟩,⟨Z1540,(R Z5462 u22 22),Z1540,Z1540⟩,⟨Z2403,Z6726,Z2403,Z2403⟩,⟨Z3203,Z7841,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3380,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u52 Z1008 52),Z4914,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R Z1815 u97 97),(R Z5871 u56 56),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u52 Z2662 52),Z6976,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R u71 Z334 71),Z3644,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨Z1233,Z5121,Z1233,Z1233⟩,⟨(R u10 Z2136 10),Z6096,(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨Z2850,Z7386,Z2850,Z2850⟩⟩,⟨⟨Z654,Z3861,Z654,Z654⟩,⟨(R u91 Z1421 91),Z5334,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2313 101),(R Z6572 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u108 Z3097 108),Z7700,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z4788 u8 8),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u27 Z1560 27),Z5510,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2434,Z6797,Z2434,Z2434⟩,Z3246⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3470,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u21 Z1057 21),(R Z4955 u22 22),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u37 Z1885 37),Z5988,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2732 101),Z7007,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3696,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1252,Z5150,Z1252,Z1252⟩,⟨(R u108 Z2201 108),Z6360,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2929 57),Z7521,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u10 Z678 10),(R Z3987 u8 8),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1476,Z5383,Z1476,Z1476⟩,⟨(R Z2351 u38 38),(R Z6610 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3144 121),Z7730,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z898,(R (R Z4811 u8 8) u22 22),Z898,Z898⟩,⟨(R u91 Z1598 91),Z5635,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6831 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3274⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3525,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1142 u85 85),(R Z5053 u56 56),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1959 37),Z6022,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2786,Z7308,Z2786,Z2786⟩⟩,⟨⟨(R u10 Z481 10),Z3754,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1329,(R Z5188 u56 56),Z1329,Z1329⟩,⟨(R u108 Z2259 108),Z6457,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z2946,Z7559,Z2946,Z2946⟩⟩,⟨⟨Z707,(R (R Z4736 u8 8) u22 22),Z707,Z707⟩,⟨Z1513,(R Z5424 u22 22),Z1513,Z1513⟩,⟨Z2374,Z6666,Z2374,Z2374⟩,⟨Z3183,Z7795,Z3183,Z3183⟩⟩,⟨⟨Z926,(R Z4850 u8 8),Z926,Z926⟩,⟨Z1647,Z5735,Z1647,Z1647⟩,⟨(R u52 Z2556 52),(R Z6862 u104 104),(R u52 Z2556 52),(R u52 Z2556 52)⟩,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3341,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z985,(R (R Z4899 u8 8) u56 56),Z985,Z985⟩,⟨(R u98 (R Z1763 u97 97) 98),(R Z5843 u56 56),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R Z2641 u116 116),Z6947,(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3598,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1201,(R Z5092 u22 22),Z1201,Z1201⟩,⟨(R u57 Z2070 57),Z6078,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R Z2829 u56 56),Z7364,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u108 Z611 108),Z3824,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1389 91),(R Z5317 u22 22),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2284 37),Z6514,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7673,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u71 Z768 71),(R Z4762 u8 8),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1544,(R (R Z5469 u22 22) u56 56),Z1544,Z1544⟩,⟨Z2407,Z6765,Z2407,Z2407⟩,⟨Z3207,Z7848,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3417,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1021,(R Z4937 u22 22),Z1021,Z1021⟩,⟨Z1825,Z5954,Z1825,Z1825⟩,⟨(R (R u52 Z2670 52) u56 56),Z6981,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩⟩,⟨⟨(R u71 Z346 71),Z3656,(R u71 Z346 71),(R u71 Z346 71)⟩,⟨Z1237,Z5127,Z1237,Z1237⟩,⟨(R u98 Z2148 98),Z6248,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2856,Z7501,Z2856,Z2856⟩⟩,⟨⟨(R Z665 u69 69),Z3873,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1425 91),Z5341,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2322 101),Z6584,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3110 57),(R Z7706 u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z4794 u8 8),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u27 Z1570 27),Z5535,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u16 Z2439 16),Z6803,(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3257⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3475,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z4980,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u101 Z1892 101),Z5996,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2748 u85 85),(R Z7013 u104 104),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u65 Z443 65),Z3710,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5154,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2209,(R Z6370 u104 104),Z2209,Z2209⟩,⟨(R u121 Z2933 121),Z7536,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u16 (R u10 Z682 10) 16),Z4059,(R u16 (R u10 Z682 10) 16),(R u16 (R u10 Z682 10) 16)⟩,⟨(R Z1495 u85 85),(R Z5399 u56 56),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2355 u38 38),(R Z6619 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3158,(R Z7771 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R Z908 u22 22),(R Z4827 u8 8),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u16 Z1614 16),(R Z5648 u56 56),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u121 Z2519 121),Z6837,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3283⟩⟩,⟨⟨⟨Z179,Z3546,Z179,Z179⟩,⟨(R Z1146 u85 85),Z5065,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1970 37),Z6040,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2792,Z7314,Z2792,Z2792⟩⟩,⟨⟨(R u27 Z531 27),Z3763,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1354 u74 74),(R Z5209 u22 22),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u108 Z2263 108),(R Z6462 u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z2951 57),Z7637,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R Z4741 u8 8),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R Z1526 u22 22),(R Z5436 u22 22),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2379,Z6682,Z2379,Z2379⟩,⟨Z3188,(R Z7806 u104 104),Z3188,Z3188⟩⟩,⟨⟨Z931,(R Z4857 u8 8),Z931,Z931⟩,⟨(R Z1655 u80 80),Z5740,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u98 Z2577 98),Z6873,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3355,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z995,(R Z4903 u8 8),Z995,Z995⟩,⟨Z1787,Z5850,Z1787,Z1787⟩,⟨Z2646,Z6953,Z2646,Z2646⟩⟩,⟨⟨Z289,Z3604,Z289,Z289⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R Z5098 u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨(R u121 Z2096 121),Z6082,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2834,Z7369,Z2834,Z2834⟩⟩,⟨⟨Z634,Z3835,Z634,Z634⟩,⟨(R u91 Z1393 91),(R Z5322 u22 22),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2291 37),Z6526,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7679,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u16 Z781 16),(R Z4767 u8 8),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1548,(R Z5493 u22 22),Z1548,Z1548⟩,⟨Z2421,(R Z6771 u104 104),Z2421,Z2421⟩,Z3211⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3441,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1032,Z4945,Z1032,Z1032⟩,⟨(R u108 (R u98 Z1846 98) 108),Z5966,(R u108 (R u98 Z1846 98) 108),(R u108 (R u98 Z1846 98) 108)⟩,⟨(R u37 Z2703 37),Z6987,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z3666,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨Z1241,Z5136,Z1241,Z1241⟩,⟨(R u98 Z2160 98),(R Z6262 u104 104),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2889,Z7507,Z2889,Z2889⟩⟩,⟨⟨(R Z670 u69 69),Z3879,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1429 91),Z5350,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2332,Z6592,Z2332,Z2332⟩,⟨(R u57 Z3123 57),(R Z7711 u104 104),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u1 Z840 1),(R Z4798 u8 8),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1584 91),Z5591,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2449,Z6820,Z2449,Z2449⟩,Z3262⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3493,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1134,Z5003,Z1134,Z1134⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z6008,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z7024,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u10 Z465 10),Z3742,(R u10 Z465 10),(R u10 Z465 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5174 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2251 108),Z6380,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2937 121),(R Z7541 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u16 Z686 16),Z4163,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1500,(R Z5404 u56 56),Z1500,Z1500⟩,⟨Z2362,(R Z6623 u104 104),Z2362,Z2362⟩,⟨Z3172,Z7782,Z3172,Z3172⟩⟩,⟨⟨Z914,(R (R Z4834 u8 8) u56 56),Z914,Z914⟩,⟨(R u16 Z1623 16),Z5661,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u121 Z2532 121),Z6851,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3292⟩⟩,⟨⟨⟨Z184,Z3551,Z184,Z184⟩,⟨(R u21 Z1150 21),Z5077,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z6048,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨Z2796,(R Z7335 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u91 Z548 91),Z3799,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1358 u74 74),(R Z5221 u22 22),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2267 108),Z6472,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2973 121),Z7642,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z724,(R Z4745 u8 8),Z724,Z724⟩,⟨Z1531,(R Z5443 u22 22),Z1531,Z1531⟩,⟨Z2387,Z6710,Z2387,Z2387⟩,⟨Z3195,(R Z7811 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z935,(R (R Z4864 u8 8) u56 56),Z935,Z935⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5770 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u98 Z2587 98),Z6881,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3319,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z970 91),(R Z4886 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u98 Z1751 98),(R Z5779 u56 56),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u52 Z2604 52),Z6921,(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨Z190,Z3572,Z190,Z190⟩,⟨Z1181,Z5083,Z1181,Z1181⟩,⟨(R (R Z2032 u38 38) u56 56),Z6067,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨Z2802,Z7342,Z2802,Z2802⟩⟩,⟨⟨(R u91 Z558 91),Z3816,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1381 91),(R Z5264 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2272 108),Z6490,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2978 121),Z7658,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u16 Z734 16),(R (R Z4753 u8 8) u22 22),(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1536,(R Z5457 u22 22),Z1536,Z1536⟩,⟨Z2394,Z6722,Z2394,Z2394⟩,⟨Z3200,Z7835,Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z35,Z3375,Z35,Z35⟩,⟨(R u52 Z1004 52),Z4910,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R Z1812 u97 97),(R Z5863 u56 56),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u52 Z2656 52),Z6971,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R Z298 u69 69),Z3619,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1230,Z5115,Z1230,Z1230⟩,⟨(R Z2112 u97 97),Z6091,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2841,(R Z7376 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z645,Z3858,Z645,Z645⟩,⟨(R u27 Z1399 27),Z5327,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2307 101),(R Z6569 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3075 u44 44),Z7687,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u16 Z790 16),(R (R Z4784 u8 8) u22 22),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u27 Z1554 27),(R Z5506 u22 22),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2431,Z6778,Z2431,Z2431⟩,Z3239⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3449,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1040 u116 116),(R Z4952 u22 22),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1880 37),Z5982,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7003,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z391,Z3691,Z391,Z391⟩,⟨Z1249,Z5145,Z1249,Z1249⟩,⟨(R u108 Z2197 108),Z6288,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R Z2909 u104 104),Z7516,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u16 Z675 16),Z3890,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u21 Z1461 21),Z5367,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2345,(R Z6606 u104 104),Z2345,Z2345⟩,⟨(R u121 Z3138 121),Z7724,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u65 Z872 65),(R (R Z4806 u8 8) u22 22),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1592 91),Z5612,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2464,Z6827,Z2464,Z2464⟩,Z3268⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3521,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1139,Z5040,Z1139,Z1139⟩,⟨(R u101 Z1940 101),Z6019,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2781,Z7030,Z2781,Z2781⟩⟩,⟨⟨(R u10 Z478 10),Z3749,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u10 Z1321 10),Z5180,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u108 Z2256 108),Z6398,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2942 121),Z7554,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z691,(R Z4733 u8 8),Z691,Z691⟩,⟨Z1507,Z5415,Z1507,Z1507⟩,⟨Z2369,Z6654,Z2369,Z2369⟩,⟨Z3178,Z7789,Z3178,Z3178⟩⟩,⟨⟨Z922,(R Z4844 u8 8),Z922,Z922⟩,⟨Z1641,(R Z5713 u56 56),Z1641,Z1641⟩,⟨Z2548,(R Z6858 u104 104),Z2548,Z2548⟩,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3326,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z979 91),(R Z4892 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u98 (R Z1760 u97 97) 98),(R Z5834 u56 56),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨Z2633,Z6927,Z2633,Z2633⟩⟩,⟨⟨Z247,Z3589,Z247,Z247⟩,⟨(R u71 Z1193 71),(R Z5089 u22 22),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R (R Z2036 u8 8) u56 56),(R Z6071 u104 104),(R (R Z2036 u8 8) u56 56),(R (R Z2036 u8 8) u56 56)⟩,⟨Z2806,Z7350,Z2806,Z2806⟩⟩,⟨⟨(R u16 (R u10 Z576 10) 16),Z3821,(R u16 (R u10 Z576 10) 16),(R u16 (R u10 Z576 10) 16)⟩,⟨(R u91 Z1385 91),(R Z5314 u22 22),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2276,(R Z6502 u104 104),Z2276,Z2276⟩,⟨(R u121 Z2982 121),(R Z7664 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u71 Z764 71),(R Z4758 u8 8),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1541,(R Z5463 u22 22),Z1541,Z1541⟩,⟨Z2404,Z6728,Z2404,Z2404⟩,⟨Z3204,Z7842,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3412,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u52 Z1009 52),Z4915,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R Z1817 u97 97),Z5879,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u52 Z2663 52),Z6977,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R u71 Z335 71),Z3645,(R u71 Z335 71),(R u71 Z335 71)⟩,⟨Z1234,(R Z5123 u56 56),Z1234,Z1234⟩,⟨(R (R Z2138 u34 34) u44 44),Z6098,(R (R Z2138 u34 34) u44 44),(R (R Z2138 u34 34) u44 44)⟩,⟨Z2853,Z7387,Z2853,Z2853⟩⟩,⟨⟨Z656,Z3862,Z656,Z656⟩,⟨(R u91 Z1422 91),Z5335,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2316 101),Z6578,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3100 u116 116),Z7702,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z4789 u8 8),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u27 Z1564 27),(R Z5517 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2435,(R Z6798 u104 104),Z2435,Z2435⟩,Z3247⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3471,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z4959 u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5993,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u101 Z2734 101),Z7008,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3706,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1253,Z5151,Z1253,Z1253⟩,⟨(R u108 Z2203 108),Z6366,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2930 121),(R Z7531 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z679,(R (R Z3991 u8 8) u22 22),Z679,Z679⟩,⟨Z1477,(R Z5386 u56 56),Z1477,Z1477⟩,⟨Z2352,(R Z6612 u104 104),Z2352,Z2352⟩,⟨(R u121 Z3149 121),Z7731,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z904 u22 22),(R (R Z4812 u8 8) u22 22),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1603,Z5636,Z1603,Z1603⟩,⟨(R u57 Z2490 57),Z6833,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3276⟩⟩,⟨⟨⟨Z173,Z3536,Z173,Z173⟩,⟨(R Z1143 u85 85),(R Z5058 u22 22),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1960 37),Z6023,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2788,Z7309,Z2788,Z2788⟩⟩,⟨⟨(R u10 Z482 10),Z3755,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1344,(R Z5189 u56 56),Z1344,Z1344⟩,⟨(R u108 Z2260 108),Z6458,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z2947 57),Z7565,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z717,(R Z4738 u8 8),Z717,Z717⟩,⟨Z1516,(R (R Z5427 u22 22) u56 56),Z1516,Z1516⟩,⟨Z2376,Z6668,Z2376,Z2376⟩,⟨Z3184,Z7796,Z3184,Z3184⟩⟩,⟨⟨Z927,(R Z4852 u8 8),Z927,Z927⟩,⟨Z1650,Z5736,Z1650,Z1650⟩,⟨Z2559,Z6869,Z2559,Z2559⟩,Z3304⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3351,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z989,(R (R Z4900 u8 8) u56 56),Z989,Z989⟩,⟨Z1765,(R Z5847 u56 56),Z1765,Z1765⟩,⟨(R Z2642 u116 116),Z6948,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3599,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1206,(R Z5095 u22 22),Z1206,Z1206⟩,⟨(R u57 Z2076 57),Z6079,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R Z2830 u56 56),Z7365,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z3825,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u91 Z1390 91),(R Z5318 u22 22),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2285 37),Z6516,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7675,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u71 Z770 71),(R Z4763 u8 8),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1545,(R (R Z5490 u22 22) u56 56),Z1545,Z1545⟩,⟨Z2411,Z6767,Z2411,Z2411⟩,⟨Z3208,Z7852,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3418,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1026,Z4938,Z1026,Z1026⟩,⟨(R u52 Z1828 52),Z5955,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R u52 Z2672 52) u56 56),Z6983,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z3661,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨Z1238,Z5129,Z1238,Z1238⟩,⟨(R u108 (R u98 Z2154 98) 108),Z6250,(R u108 (R u98 Z2154 98) 108),(R u108 (R u98 Z2154 98) 108)⟩,⟨Z2857,Z7503,Z2857,Z2857⟩⟩,⟨⟨(R Z666 u69 69),Z3874,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1426 91),Z5345,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2325,Z6589,Z2325,Z2325⟩,⟨(R u57 Z3111 57),(R Z7707 u104 104),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z830,(R (R Z4795 u8 8) u56 56),Z830,Z830⟩,⟨(R u27 Z1571 27),(R Z5547 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2443,Z6804,Z2443,Z2443⟩,Z3258⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3488,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4985,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1895 101),(R Z5998 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2753,(R Z7014 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z447 65),Z3713,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5158,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2211,(R Z6371 u104 104),Z2211,Z2211⟩,⟨(R u121 Z2934 121),Z7537,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u16 (R u10 Z683 10) 16),(R Z4063 u22 22),(R u16 (R u10 Z683 10) 16),(R u16 (R u10 Z683 10) 16)⟩,⟨Z1496,Z5400,Z1496,Z1496⟩,⟨Z2356,(R Z6620 u104 104),Z2356,Z2356⟩,⟨Z3161,(R Z7773 u104 104),Z3161,Z3161⟩⟩,⟨⟨(R Z909 u22 22),(R Z4828 u8 8),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u16 Z1620 16),(R Z5649 u56 56),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u121 Z2523 121),Z6838,(R u121 Z2523 121),(R u121 Z2523 121)⟩,(R Z3288 u56 56)⟩⟩,⟨⟨⟨Z180,Z3547,Z180,Z180⟩,⟨Z1147,Z5066,Z1147,Z1147⟩,⟨(R u37 Z1972 37),Z6045,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2793,Z7317,Z2793,Z2793⟩⟩,⟨⟨Z534,Z3765,Z534,Z534⟩,⟨Z1355,(R Z5211 u22 22),Z1355,Z1355⟩,⟨(R u108 Z2264 108),(R Z6463 u104 104),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z2952 57),Z7638,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4742 u8 8),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1527,(R (R Z5439 u22 22) u56 56),Z1527,Z1527⟩,⟨Z2380,Z6686,Z2380,Z2380⟩,⟨Z3192,(R Z7807 u104 104),Z3192,Z3192⟩⟩,⟨⟨Z932,(R Z4858 u8 8),Z932,Z932⟩,⟨(R Z1656 u80 80),(R Z5747 u56 56),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u98 Z2584 98),Z6875,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3357,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u52 Z996 52),Z4905,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨Z1788,Z5851,Z1788,Z1788⟩,⟨(R u52 Z2649 52),Z6954,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R Z294 u69 69),Z3613,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5099 u22 22),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u121 Z2100 121),Z6083,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2836,(R Z7371 u104 104),Z2836,Z2836⟩⟩,⟨⟨(R Z639 u5 5),Z3837,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1394,(R (R Z5323 u22 22) u56 56),Z1394,Z1394⟩,⟨(R u37 Z2294 37),Z6529,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7680,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4769 u8 8) u22 22),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1549,(R (R Z5499 u22 22) u56 56),Z1549,Z1549⟩,⟨Z2424,Z6773,Z2424,Z2424⟩,Z3219⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3443,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1036,(R Z4948 u56 56),Z1036,Z1036⟩,⟨(R u98 Z1848 98),Z5967,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6989,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z3668,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨Z1243,Z5139,Z1243,Z1243⟩,⟨Z2170,(R Z6263 u104 104),Z2170,Z2170⟩,⟨Z2894,Z7509,Z2894,Z2894⟩⟩,⟨⟨Z671,Z3880,Z671,Z671⟩,⟨(R u91 Z1430 91),Z5352,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2335,Z6594,Z2335,Z2335⟩,⟨(R u57 Z3124 57),Z7718,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z4800 u8 8) u22 22),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1585 91),(R Z5594 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u16 Z2450 16),(R Z6821 u104 104),(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3263⟩⟩,⟨⟨⟨Z141,Z3495,Z141,Z141⟩,⟨Z1135,Z5005,Z1135,Z1135⟩,⟨(R u101 (R u98 Z1936 98) 101),Z6010,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z7025,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u10 Z469 10),Z3743,(R u10 Z469 10),(R u10 Z469 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5175,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2252 108),Z6382,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2938 121),(R Z7543 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u16 Z687 16),Z4423,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1501,(R Z5408 u56 56),Z1501,Z1501⟩,⟨Z2365,(R Z6624 u104 104),Z2365,Z2365⟩,⟨Z3173,Z7784,Z3173,Z3173⟩⟩,⟨⟨Z916,(R Z4835 u8 8),Z916,Z916⟩,⟨(R u16 Z1626 16),(R Z5689 u56 56),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R Z2537 u97 97),Z6853,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3294⟩⟩,⟨⟨⟨Z185,Z3563,Z185,Z185⟩,⟨(R u21 Z1152 21),Z5078,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1998 101),Z6054,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2797,Z7337,Z2797,Z2797⟩⟩,⟨⟨(R u91 Z550 91),Z3810,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1377 27),Z5228,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2268 108),Z6474,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2974 121),(R Z7652 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u16 Z725 16),(R (R Z4747 u8 8) u56 56),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1532,(R Z5447 u22 22),Z1532,Z1532⟩,⟨Z2388,Z6715,Z2388,Z2388⟩,⟨Z3196,(R Z7815 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u27 Z941 27),(R (R Z4872 u8 8) u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5771,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2589 u116 116),Z6882,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3321,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z971 91),(R Z4887 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u98 Z1752 98),(R Z5783 u56 56),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2606,Z6923,Z2606,Z2606⟩⟩,⟨⟨Z191,Z3574,Z191,Z191⟩,⟨(R u71 Z1182 71),(R Z5084 u56 56),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6068,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2803,Z7344,Z2803,Z2803⟩⟩,⟨⟨Z560,Z3817,Z560,Z560⟩,⟨(R u91 Z1382 91),(R Z5273 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2273 108),Z6498,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z2979 121),Z7659,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z750 u7 7),(R Z4755 u8 8),(R Z750 u7 7),(R Z750 u7 7)⟩,⟨Z1538,(R (R Z5460 u22 22) u56 56),Z1538,Z1538⟩,⟨Z2398,(R Z6723 u104 104),Z2398,Z2398⟩,⟨Z3201,Z7836,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3376,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u52 Z1005 52),Z4911,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R Z1813 u97 97),(R Z5869 u56 56),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u52 Z2657 52),Z6973,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R u71 Z331 71),Z3620,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1231,Z5116,Z1231,Z1231⟩,⟨Z2117,Z6092,Z2117,Z2117⟩,⟨Z2843,Z7383,Z2843,Z2843⟩⟩,⟨⟨Z647,Z3859,Z647,Z647⟩,⟨(R u27 Z1400 27),Z5330,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2310 101),(R Z6570 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u108 Z3090 108),(R Z7697 u104 104),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u16 Z793 16),(R Z4786 u8 8),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u27 Z1558 27),(R Z5507 u22 22),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2432,Z6794,Z2432,Z2432⟩,Z3240⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3463,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1041 u116 116),(R Z4953 u22 22),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u37 Z1882 37),Z5984,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7004,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3692,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1250,Z5146,Z1250,Z1250⟩,⟨(R u108 Z2198 108),Z6354,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R (R Z2910 u104 104) u116 116),Z7517,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R u10 Z676 10),Z3891,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u21 Z1467 21),(R Z5369 u56 56),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2348,(R Z6607 u104 104),Z2348,Z2348⟩,⟨(R u121 Z3142 121),Z7725,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z878 u85 85),(R (R (R Z4809 u8 8) u22 22) u56 56),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1596 91),Z5632,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u108 Z2467 108),Z6828,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3270⟩⟩,⟨⟨⟨Z165,Z3522,Z165,Z165⟩,⟨Z1140,(R Z5043 u56 56),Z1140,Z1140⟩,⟨(R u101 Z1941 101),Z6020,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2783,Z7034,Z2783,Z2783⟩⟩,⟨⟨(R u10 Z479 10),Z3750,(R u10 Z479 10),(R u10 Z479 10)⟩,⟨(R u10 Z1324 10),Z5184,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u108 Z2257 108),Z6450,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2943 121),Z7555,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z705,(R Z4734 u8 8),Z705,Z705⟩,⟨Z1510,Z5417,Z1510,Z1510⟩,⟨Z2370,Z6655,Z2370,Z2370⟩,⟨Z3180,Z7790,Z3180,Z3180⟩⟩,⟨⟨Z924,(R (R Z4845 u8 8) u56 56),Z924,Z924⟩,⟨Z1643,Z5732,Z1643,Z1643⟩,⟨(R u52 Z2552 52),(R Z6860 u104 104),(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3327,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z980 91),(R (R Z4894 u8 8) u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z5839 u56 56),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2636,Z6929,Z2636,Z2636⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3593,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u71 Z1194 71),(R Z5090 u22 22),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z6072 u104 104),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨Z2824,Z7352,Z2824,Z2824⟩⟩,⟨⟨(R u16 (R u10 Z577 10) 16),Z3822,(R u16 (R u10 Z577 10) 16),(R u16 (R u10 Z577 10) 16)⟩,⟨(R u91 Z1387 91),(R Z5315 u22 22),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2278 37),(R Z6503 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2998,(R Z7665 u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u71 Z765 71),(R Z4759 u8 8),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1542,(R Z5464 u22 22),Z1542,Z1542⟩,⟨Z2405,Z6729,Z2405,Z2405⟩,⟨Z3205,Z7846,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3413,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1016,Z4918,Z1016,Z1016⟩,⟨Z1818,Z5907,Z1818,Z1818⟩,⟨(R u52 Z2667 52),Z6979,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 Z336 71),Z3649,(R u71 Z336 71),(R u71 Z336 71)⟩,⟨Z1235,Z5124,Z1235,Z1235⟩,⟨(R u108 Z2144 108),Z6238,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2854,Z7395,Z2854,Z2854⟩⟩,⟨⟨Z657,Z3866,Z657,Z657⟩,⟨(R u91 Z1423 91),(R Z5336 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2317 101),Z6580,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3105,Z7703,Z3105,Z3105⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z4792 u8 8),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u27 Z1565 27),(R Z5528 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2437,Z6800,Z2437,Z2437⟩,Z3251⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3472,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R Z4962 u22 22) u56 56),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u101 Z1889 101),Z5994,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2738 101),(R Z7010 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3707,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1254,Z5152,Z1254,Z1254⟩,⟨(R u108 Z2205 108),Z6368,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2931 121),Z7533,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z680,(R Z4003 u8 8),Z680,Z680⟩,⟨Z1483,Z5388,Z1483,Z1483⟩,⟨(R Z2353 u38 38),(R Z6617 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3150 121),Z7732,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z905 u22 22),(R (R Z4822 u8 8) u56 56),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1606,(R Z5639 u56 56),Z1606,Z1606⟩,⟨Z2511,Z6834,Z2511,Z2511⟩,Z3277⟩⟩,⟨⟨⟨Z174,Z3539,Z174,Z174⟩,⟨(R Z1144 u85 85),Z5060,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1961 37),Z6026,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2790,Z7311,Z2790,Z2790⟩⟩,⟨⟨(R u10 Z484 10),Z3756,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1348,Z5191,Z1348,Z1348⟩,⟨(R u108 Z2261 108),Z6459,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z2948 57),Z7634,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R Z4739 u8 8),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R Z1521 u22 22),(R Z5431 u22 22),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2377,Z6670,Z2377,Z2377⟩,⟨Z3186,(R Z7803 u104 104),Z3186,Z3186⟩⟩,⟨⟨Z929,(R (R Z4855 u8 8) u56 56),Z929,Z929⟩,⟨(R Z1653 u80 80),Z5737,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u98 Z2573 98),Z6871,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3352,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z990,(R Z4901 u8 8),Z990,Z990⟩,⟨Z1773,(R Z5848 u56 56),Z1773,Z1773⟩,⟨(R Z2644 u116 116),Z6950,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z285,Z3602,Z285,Z285⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z5096 u22 22),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2086,Z6080,Z2086,Z2086⟩,⟨(R Z2831 u56 56),Z7367,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z618,Z3830,Z618,Z618⟩,⟨(R u91 Z1391 91),(R Z5320 u22 22),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2287 37),Z6522,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7676,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4764 u8 8) u56 56),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1546,(R Z5491 u22 22),Z1546,Z1546⟩,⟨Z2416,Z6768,Z2416,Z2416⟩,Z3209⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3420,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1027,Z4939,Z1027,Z1027⟩,⟨(R u52 Z1837 52),Z5956,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R u52 Z2673 52) u56 56),(R Z6984 u104 104),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩⟩,⟨⟨(R u71 (R Z348 u69 69) 71),Z3663,(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨Z1239,Z5131,Z1239,Z1239⟩,⟨(R u108 Z2155 108),Z6258,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2858,(R Z7504 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R Z668 u69 69),Z3875,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1427 91),Z5346,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2329,Z6590,Z2329,Z2329⟩,⟨(R u57 Z3112 57),(R Z7709 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u1 Z833 1),(R Z4796 u8 8),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u27 Z1572 27),(R Z5577 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u16 Z2444 16),Z6805,(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3259⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3489,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1132,Z4988,Z1132,Z1132⟩,⟨(R u101 Z1896 101),(R Z6000 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2758,(R Z7015 u104 104),Z2758,Z2758⟩⟩,⟨⟨(R u65 Z450 65),Z3716,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5172,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2222,(R Z6372 u104 104),Z2222,Z2222⟩,⟨(R u121 Z2935 121),Z7538,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u16 (R u10 Z684 10) 16),Z4095,(R u16 (R u10 Z684 10) 16),(R u16 (R u10 Z684 10) 16)⟩,⟨(R Z1498 u85 85),Z5401,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2358,(R Z6621 u104 104),Z2358,Z2358⟩,⟨Z3166,(R Z7774 u104 104),Z3166,Z3166⟩⟩,⟨⟨Z910,(R Z4831 u8 8),Z910,Z910⟩,⟨Z1621,Z5656,Z1621,Z1621⟩,⟨(R u121 Z2525 121),(R Z6848 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R Z3289 u56 56)⟩⟩,⟨⟨⟨Z182,Z3548,Z182,Z182⟩,⟨Z1148,Z5075,Z1148,Z1148⟩,⟨(R u101 Z1995 101),Z6046,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2794,Z7318,Z2794,Z2794⟩⟩,⟨⟨(R u91 Z544 91),Z3792,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1356 u74 74),(R Z5215 u22 22),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2265 108),(R Z6464 u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z2953 57),Z7640,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z722 u74 74),(R Z4743 u8 8),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1529,(R Z5441 u22 22),Z1529,Z1529⟩,⟨Z2381,Z6702,Z2381,Z2381⟩,⟨Z3193,(R Z7809 u104 104),Z3193,Z3193⟩⟩,⟨⟨Z933,(R Z4861 u8 8),Z933,Z933⟩,⟨(R Z1657 u80 80),(R Z5748 u56 56),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2585,Z6876,Z2585,Z2585⟩,Z3311⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3359,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u52 Z999 52),(R Z4906 u22 22),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1797,Z5852,Z1797,Z1797⟩,⟨(R u52 Z2650 52),Z6956,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R Z295 u69 69),Z3614,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),(R Z5100 u22 22),(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨(R u121 Z2102 121),Z6084,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2837,(R Z7372 u104 104),Z2837,Z2837⟩⟩,⟨⟨(R Z640 u5 5),Z3840,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1395 27),(R Z5324 u22 22),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2296 37),Z6530,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7681,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4776 u8 8),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1550,(R (R Z5503 u22 22) u56 56),Z1550,Z1550⟩,⟨Z2427,Z6774,Z2427,Z2427⟩,Z3232⟩⟩,⟨⟨⟨Z88,Z3445,Z88,Z88⟩,⟨(R Z1037 u116 116),Z4949,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u108 Z1853 108),Z5968,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u37 Z2712 37),Z6990,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u71 Z380 71),Z3670,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨Z1245,Z5141,Z1245,Z1245⟩,⟨Z2181,(R Z6264 u104 104),Z2181,Z2181⟩,⟨Z2900,Z7510,Z2900,Z2900⟩⟩,⟨⟨(R u16 (R u10 Z672 10) 16),Z3881,(R u16 (R u10 Z672 10) 16),(R u16 (R u10 Z672 10) 16)⟩,⟨Z1446,Z5357,Z1446,Z1446⟩,⟨Z2339,Z6596,Z2339,Z2339⟩,⟨(R u121 Z3132 121),Z7720,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z4801 u8 8) u22 22),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1586 91),Z5599,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u16 Z2451 16),Z6823,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3264⟩⟩,⟨⟨⟨Z161,Z3496,Z161,Z161⟩,⟨Z1136,(R Z5008 u56 56),Z1136,Z1136⟩,⟨(R u101 (R u98 Z1937 98) 101),Z6012,(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7026,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u10 Z471 10),Z3745,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5176,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2253 108),Z6390,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2939 121),(R Z7544 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u10 Z688 10),(R Z4575 u56 56),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1503,(R Z5412 u56 56),Z1503,Z1503⟩,⟨Z2366,(R Z6626 u104 104),Z2366,Z2366⟩,⟨Z3174,Z7785,Z3174,Z3174⟩⟩,⟨⟨Z918,(R Z4836 u8 8),Z918,Z918⟩,⟨Z1628,Z5691,Z1628,Z1628⟩,⟨Z2541,Z6854,Z2541,Z2541⟩,Z3295⟩⟩,⟨⟨⟨Z186,Z3564,Z186,Z186⟩,⟨(R u21 Z1163 21),Z5079,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u101 (R u71 Z1999 71) 101),Z6058,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨Z2798,Z7338,Z2798,Z2798⟩⟩,⟨⟨(R u91 Z554 91),Z3811,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1378 91),Z5236,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2269 108),Z6476,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2975 121),Z7654,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u16 Z727 16),(R Z4748 u8 8),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1533,(R (R Z5450 u22 22) u56 56),Z1533,Z1533⟩,⟨Z2389,Z6717,Z2389,Z2389⟩,⟨Z3197,(R Z7816 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u27 Z947 27),(R Z4876 u8 8),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5772,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2594,Z6883,Z2594,Z2594⟩,Z3315⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p46462 ok46462)
