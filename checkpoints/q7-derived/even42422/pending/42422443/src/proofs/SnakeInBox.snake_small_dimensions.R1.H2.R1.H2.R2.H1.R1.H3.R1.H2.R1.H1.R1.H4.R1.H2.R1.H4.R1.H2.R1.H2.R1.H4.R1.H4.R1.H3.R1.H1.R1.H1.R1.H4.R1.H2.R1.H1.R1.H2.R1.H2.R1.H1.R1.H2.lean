import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s35387 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3440961) (lf 90119) (lf 90119)) (node (lf 15503515811) (lf 954848892573876252) (lf 15503515811) (lf 15503515811)) (node (lf 598087) (lf 131956697792584) (lf 598087) (lf 598087)) (node (lf 9298240007368016167084) (lf 9445624755439914237964) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 918820095555379332) (lf 3375481) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 35737416622121) (lf 6641602569237720039448) (lf 35737416622121) (lf 35737416622121)) (node (lf 16443482325) (lf 12013142030) (lf 16443482325) (lf 16443482325)) (node (lf 16980549813) (lf 1071986461069115406) (lf 16980549813) (lf 16980549813))) (node (node (lf 32437673631771) (lf 878294296917508126) (lf 32437673631771) (lf 32437673631771)) (node (lf 2023575) (lf 6862999530218191224862) (lf 2023575) (lf 2023575)) (node (lf 68725718556701) (lf 135804450734160) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304358756543) (lf 8781713125362212110384) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 999887088878043286) (lf 1008913531397734458) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 4228243487) (lf 131956697563180) (lf 4228243487) (lf 4228243487)) (node (lf 17248821469) (lf 999873890375663624) (lf 17248821469) (lf 17248821469)) (lf 3162383))) (node (node (node (lf 873787397950718084) (lf 3260747) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 101166882300070) (lf 810740301567524904) (lf 101166882300070) (lf 101166882300070)) (node (lf 1486246157188972554) (lf 136355549839480) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 140203907735727) (lf 84666422083598) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 96767761850504) (lf 3506559) (lf 96767761850504) (lf 96767761850504)) (node (lf 106114751766697) (lf 6346436651858344083484) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101255893) (lf 891811143248035872) (lf 15101255893) (lf 15101255893)) (node (lf 17249018041) (lf 8707755000186771390490) (lf 17249018041) (lf 17249018041))) (node (node (lf 2214830107) (lf 878307491728326696) (lf 2214830107) (lf 2214830107)) (node (lf 12953526425) (lf 8486276985408123666472) (lf 12953526425) (lf 12953526425)) (node (lf 9298154428528259072156) (lf 1071986465699643500) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70926889590849) (lf 1062958370958999622) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 10625756950164884652056) (lf 963880284506996808) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738222010401) (lf 1144046258425413678) (lf 35738222010401) (lf 35738222010401)) (node (lf 134156258156770) (lf 8781641045777941495816) (lf 134156258156770) (lf 134156258156770)) (lf 3522841))) (node (node (node (lf 1188972293469052934) (lf 3244381) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 7315267629) (lf 900818891184865332) (lf 7315267629) (lf 7315267629)) (node (lf 1695823) (lf 98415418146824) (lf 1695823) (lf 1695823)) (node (lf 1153054011731837104) (lf 891809487940616206) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1243039678521868306) (lf 15302418576) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 483379) (lf 8264952078723155656732) (lf 483379) (lf 483379)) (node (lf 16711950537) (lf 990888683031461936) (lf 16711950537) (lf 16711950537)) (node (lf 16846119099) (lf 1062937480237908000) (lf 16846119099) (lf 16846119099))) (node (node (lf 4093878285) (lf 963877534184423468) (lf 4093878285) (lf 4093878285)) (node (lf 35738222026805) (lf 9298167911833444024360) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202833862863) (lf 74770817335304) (lf 140202833862863) (lf 140202833862863)) (node (lf 141304224751809) (lf 1062971565098647632) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 106113677893777) (lf 1008923977362178134) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115288670369) (lf 8265105214304626065460) (lf 106115288670369) (lf 106115288670369)) (node (lf 197920146898984) (lf 1071933684510212108) (lf 197920146898984) (lf 197920146898984)) (lf 3178789))) (node (node (node (lf 7379454317793767399556) (lf 3178861) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 34637904994319) (lf 131955757809750) (lf 34637904994319) (lf 34637904994319)) (node (lf 1513262256791076936) (lf 135799081926668) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2056371) (lf 999907975236206606) (lf 2056371) (lf 2056371))) (node (node (lf 1253401) (lf 1116999920173121560) (lf 1253401) (lf 1253401)) (node (lf 516153) (lf 8265105201110486532124) (lf 516153) (lf 516153)) (node (lf 6107586587) (lf 130849266171955) (lf 6107586587) (lf 6107586587)) (node (lf 141304224719069) (lf 1062946276330930224) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 18144022454287) (lf 1144021519413788718) (lf 18144022454287) (lf 18144022454287)) (node (lf 33538661785629) (lf 9371756731943835041836) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332689952801) (lf 720650711196762120) (lf 53332689952801) (lf 53332689952801)) (lf 3252619)) (node (node (lf 1859747) (lf 1135033563021803622) (lf 1859747) (lf 1859747)) (node (lf 2654292) (lf 9371900858127027437632) (lf 2654292) (lf 2654292)) (node (lf 1925347) (lf 792710504258076684) (lf 1925347) (lf 1925347)) (lf 3506487)))) (node (node (node (node (lf 286739) (lf 3195205) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 131951865495580) (lf 1384489) (lf 1384489)) (node (lf 4899528713) (lf 1144046260170244168) (lf 4899528713) (lf 4899528713)) (node (lf 9298240007367613317292) (lf 1071933684510752780) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 9961448981879698046982) (lf 3506553) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1369129474381430828) (lf 1026919681287946264) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12618104422856248672278) (lf 122057803939854) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298276040562678857908) (lf 720660608143589402) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 85232590957989897477251082) (lf 878304192522305566) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8120639541) (lf 9297969747952281223198) (lf 8120639541) (lf 8120639541)) (node (lf 12839492372788973043740) (lf 135805524607056) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445881521099734106302) (lf 1062958370958917692) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 999903581552459926) (lf 1144021520219095098) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575599) (lf 1135039059036438572) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564941984) (lf 8117459179931387346952) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3293455))) (node (node (node (lf 4764803079) (lf 3244369) (lf 4764803079) (lf 4764803079)) (node (lf 101166882300040) (lf 125355601035304) (lf 101166882300040) (lf 101166882300040)) (node (lf 1925325) (lf 1135039062928752742) (lf 1925325) (lf 1925325)) (node (lf 9372026984762366017742) (lf 1071941381091704846) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 221203) (lf 107212585435160) (lf 221203) (lf 221203)) (node (lf 132504104607917) (lf 1026913084486516764) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101255881) (lf 135800424103968) (lf 15101255881) (lf 15101255881)) (node (lf 8389615723) (lf 1071941381092147226) (lf 8389615723) (lf 8389615723))) (node (node (lf 1946378253) (lf 125357413171240) (lf 1946378253) (lf 1946378253)) (node (lf 16711622809) (lf 1026919682361688104) (lf 16711622809) (lf 16711622809)) (node (lf 53332690034719) (lf 5903588682303826657288) (lf 53332690034719) (lf 53332690034719)) (node (lf 14167680482238152835136) (lf 8707854103567829532742) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 88521357631641) (lf 131954818703432) (lf 88521357631641) (lf 88521357631641)) (node (lf 35737953509409) (lf 8264979113515059462196) (lf 35737953509409) (lf 35737953509409)) (node (lf 131407143526599) (lf 9445732839631948070920) (lf 131407143526599) (lf 131407143526599)) (lf 3277083))) (node (node (node (lf 110510650499207) (lf 3162463) (lf 110510650499207) (lf 110510650499207)) (node (lf 4094009357) (lf 131953476108340) (lf 4094009357) (lf 4094009357)) (node (lf 5436465167) (lf 1071955126732570632) (lf 5436465167) (lf 5436465167)) (node (lf 958547) (lf 1062946276330831886) (lf 958547) (lf 958547))) (node (node (lf 1237015) (lf 138551552508028) (lf 1237015) (lf 1237015)) (node (lf 1532083) (lf 7084387479601361141788) (lf 1532083) (lf 1532083)) (node (lf 1117015867253227720) (lf 1062947930162167856) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 70926889492541) (lf 990879885126402080) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 85837127663781805736280076) (lf 131954482970668) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33539064504365) (lf 1117024660258488360) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202699514015) (lf 999873890375286792) (lf 140202699514015) (lf 140202699514015)) (node (lf 141303956250849) (lf 1153051255569743952) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 123708011454617) (lf 1035951072684589152) (lf 123708011454617) (lf 123708011454617)) (node (lf 869299194036617376) (lf 131956697628724) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7449976939) (lf 693631312455745548) (lf 7449976939) (lf 7449976939)) (lf 3309861))) (node (node (node (lf 1155085) (lf 3309933) (lf 1155085) (lf 1155085)) (node (lf 11142328850567662002214) (lf 16107995280) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 184724396580936) (lf 1071933684510515212) (lf 184724396580936) (lf 184724396580936)) (node (lf 9224480056518695862450) (lf 120952453726222) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3825410057) (lf 878297595318222876) (lf 3825410057) (lf 3825410057)) (node (lf 1564857) (lf 1035953269090598940) (lf 1564857) (lf 1564857)) (node (lf 16846135515) (lf 108859637760070) (lf 16846135515) (lf 16846135515)) (node (lf 1153060609606975724) (lf 8707755012281399296048) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 52229017165839) (lf 954870335466537012) (lf 52229017165839) (lf 52229017165839)) (node (lf 95507501207548606221221916) (lf 9297996777246626889772) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 70925010313249) (lf 8191075019440519381000) (lf 70925010313249) (lf 70925010313249)) (lf 3547567)) (node (node (lf 3557138473) (lf 139654084452478) (lf 3557138473) (lf 3557138473)) (node (lf 12027664488512367419398) (lf 9150593972437638709312) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 200119438647402) (lf 8191147079233580695564) (lf 200119438647402) (lf 200119438647402)) (lf 3440955)))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 1335429) (lf 1335429)) (node (lf 401449) (lf 774706006990356510) (lf 401449) (lf 401449)) (node (lf 5436416009) (lf 1135032465456332896) (lf 5436416009) (lf 5436416009)) (node (lf 13503584176538450182222) (lf 8781641047976964751372) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 81605370723245044522893318) (lf 3391869) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 106114751783085) (lf 6346391615862070296604) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134471) (lf 140749501890574) (lf 14430134471) (lf 14430134471)) (node (lf 974935) (lf 792718202181648410) (lf 974935) (lf 974935))) (node (node (lf 120409073885339) (lf 1008913529518686238) (lf 120409073885339) (lf 120409073885339)) (node (lf 3825541145) (lf 9371954882630858309662) (lf 3825541145) (lf 3825541145)) (node (lf 123709890863261) (lf 140749501890640) (lf 123709890863261) (lf 123709890863261)) (node (lf 2105473) (lf 129749620490300) (lf 2105473) (lf 2105473))) (node (node (lf 35736342749209) (lf 1008913531800387648) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819325087) (lf 9372080991117006307372) (lf 12819325087) (lf 12819325087)) (node (lf 15772459235) (lf 9445624753240890982408) (lf 15772459235) (lf 15772459235)) (lf 3227925))) (node (node (node (lf 4764917767) (lf 3162451) (lf 4764917767) (lf 4764917767)) (node (lf 102266259734690) (lf 864785696119324716) (lf 102266259734690) (lf 102266259734690)) (node (lf 1794243) (lf 630578718045208584) (lf 1794243) (lf 1794243)) (node (lf 9372026984762097385646) (lf 891800691847462926) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14161207443) (lf 107214061830190) (lf 14161207443) (lf 14161207443)) (node (lf 132503030800529) (lf 7822194192156302082076) (lf 132503030800529) (lf 132503030800529)) (node (lf 14430052505) (lf 98418102337584) (lf 14430052505) (lf 14430052505)) (node (lf 8523833403) (lf 8781650062872800903194) (lf 8523833403) (lf 8523833403))) (node (node (lf 51129237069837) (lf 1135014319756378152) (lf 51129237069837) (lf 51129237069837)) (node (lf 67624059232283) (lf 1026926279431553064) (lf 67624059232283) (lf 67624059232283)) (node (lf 69825364451415) (lf 8117197971152999383048) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304359002337) (lf 8781650087062056714310) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 88521357598865) (lf 963886881576763476) (lf 88521357598865) (lf 88521357598865)) (node (lf 96718788228421268288241712) (lf 7896071253637961613364) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1108012517094375590) (lf 720652908340822028) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3490077))) (node (node (node (lf 110511187435657) (lf 3342687) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879686285) (lf 1008911879311720512) (lf 11879686285) (lf 11879686285)) (node (lf 7449862223) (lf 1112477078286237708) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 5369200654) (lf 2007267) (lf 2007267))) (node (node (lf 84023517438318590189256710) (lf 878300893584719896) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4094107701) (lf 8265006121918684200988) (lf 4094107701) (lf 4094107701)) (node (lf 1117015867253129368) (lf 1153019922709741616) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 114852675792889672658419772) (lf 1153009474127659040) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121506840682637) (lf 878300895061114926) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570860077) (lf 6862999537914772619308) (lf 68723570860077) (lf 68723570860077)) (node (lf 9371954918371161129118) (lf 693629113432489992) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9482770506747171700960) (lf 8781713149551467921500) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 8265006124671624773784) (lf 1144037463741677664) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 9445602264933327044768) (lf 1026926280639512634) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8255299691) (lf 8707556834106585333772) (lf 8255299691) (lf 8255299691)) (lf 3457327))) (node (node (node (lf 1206988891270258698) (lf 3285391) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 131403519221927) (lf 139654084034686) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698602707) (lf 98418102239246) (lf 14698602707) (lf 14698602707)) (node (lf 8389566549) (lf 140746078945294) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805780631) (lf 954870333855924252) (lf 10805780631) (lf 10805780631)) (node (lf 1564851) (lf 1135039057962696732) (lf 1564851) (lf 1564851)) (node (lf 14967070875) (lf 1071965570347876403) (lf 14967070875) (lf 14967070875)) (node (lf 1153060609204256988) (lf 1062946276331094064) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 52228882882575) (lf 1035935128759353396) (lf 52228882882575) (lf 52228882882575)) (node (lf 95509714830349899516968988) (lf 9150449846254446313516) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 12987084341976450596896) (lf 7305703361494888349704) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3227913)) (node (node (lf 160532187676706) (lf 131951597060120) (lf 160532187676706) (lf 160532187676706)) (node (lf 127008023060679) (lf 1117018064799334464) (lf 127008023060679) (lf 127008023060679)) (node (lf 200119438647340) (lf 76971183144972) (lf 200119438647340) (lf 200119438647340)) (lf 3195197)))) (node (node (node (node (lf 1597575) (lf 3293511) (lf 1597575) (lf 1597575)) (node (lf 3288670217) (lf 1008893187614048286) (lf 3288670217) (lf 3288670217)) (node (lf 876623) (lf 9298276029010826690656) (lf 876623) (lf 876623)) (node (lf 140203907735787) (lf 8781713105571002810380) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 97317584773257) (lf 3359103) (lf 97317584773257) (lf 97317584773257)) (node (lf 132503030849705) (lf 8264852999531353325596) (lf 132503030849705) (lf 132503030849705)) (node (lf 122609976631495) (lf 1071941381091909658) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023639) (lf 990876586591354906) (lf 2023639) (lf 2023639))) (node (node (lf 981886983952629915) (lf 1116999920575774750) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12416622761) (lf 6641602578033813061672) (lf 12416622761) (lf 12416622761)) (node (lf 9298167940976811344076) (lf 1071977669606621276) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70927023808609) (lf 1071977664975962172) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 53328528777241) (lf 1116999922857476160) (lf 53328528777241) (lf 53328528777241)) (node (lf 17114325151) (lf 9150422825756193669166) (lf 17114325151) (lf 17114325151)) (node (lf 134156258156770) (lf 1071931485487497224) (lf 134156258156770) (lf 134156258156770)) (lf 3375385))) (node (node (node (lf 13355901063) (lf 3490135) (lf 13355901063) (lf 13355901063)) (node (lf 128655344124066) (lf 810743600102408238) (lf 128655344124066) (lf 128655344124066)) (node (lf 15906611405) (lf 806232303356608520) (lf 15906611405) (lf 15906611405)) (node (lf 141303419363505) (lf 1062937480237678606) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5704491033) (lf 109964250185800) (lf 5704491033) (lf 5704491033)) (node (lf 8855301943827497320592) (lf 1080958479038251036) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101239449) (lf 96765009854512) (lf 15101239449) (lf 15101239449)) (node (lf 16980598971) (lf 8707655924293503942688) (lf 16980598971) (lf 16980598971))) (node (node (lf 6241394717) (lf 878304193461829676) (lf 6241394717) (lf 6241394717)) (node (lf 12819325083) (lf 1080973873006575656) (lf 12819325083) (lf 12819325083)) (node (lf 105785658228184424664121374) (lf 9445363544462503018504) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358904033) (lf 999920069864292432) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 123708011454623) (lf 131955624009812) (lf 123708011454623) (lf 123708011454623)) (node (lf 96718788228420168508112928) (lf 9298023803242437673012) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 8121016361) (lf 76971182768140) (lf 8121016361) (lf 8121016361)) (lf 3244321))) (node (node (node (lf 7379382255801213173892) (lf 3514795) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129754184654988) (lf 1144019868133081152) (lf 129754184654988) (lf 129754184654988)) (node (lf 16040714439) (lf 891811141905858572) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 130849266171918) (lf 2023635) (lf 2023635))) (node (node (lf 14429642899) (lf 963877532842246168) (lf 14429642899) (lf 14429642899)) (node (lf 12349513906) (lf 9371810766343270563868) (lf 12349513906) (lf 12349513906)) (node (lf 6241869851) (lf 7986610236) (lf 6241869851) (lf 6241869851)) (node (lf 141304224768237) (lf 8781650066171335786528) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 990879889489084556) (lf 954870335063883822) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723839311925) (lf 1026919682630123564) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332690051153) (lf 8191047997842755108872) (lf 53332690051153) (lf 53332690051153)) (lf 9482761497348356702400)) (node (node (lf 1335331) (lf 138553767518332) (lf 1335331) (lf 1335331)) (node (lf 1859779) (lf 9298167921729048674362) (lf 1859779) (lf 1859779)) (node (lf 1941739) (lf 8117288045344570212364) (lf 1941739) (lf 1941739)) (lf 3326257))) (node (node (node (lf 112711552868493) (lf 3391859) (lf 112711552868493) (lf 112711552868493)) (node (lf 1071961176731410598) (lf 7084252369413516525592) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 696403) (lf 108863664209934) (lf 696403) (lf 696403)) (node (lf 16712114389) (lf 1153042459476590606) (lf 16712114389) (lf 16712114389))) (node (node (lf 12416458905) (lf 131954482839580) (lf 12416458905) (lf 12416458905)) (node (lf 1564823) (lf 7084324430306089467934) (lf 1564823) (lf 1564823)) (node (lf 1810525) (lf 1153030364848906310) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186634747966) (lf 8707854091473201627184) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 122606352326811) (lf 1144021519816441908) (lf 122606352326811) (lf 122606352326811)) (node (lf 8523358271) (lf 9298113870836938735660) (lf 8523358271) (lf 8523358271)) (node (lf 123710025212065) (lf 8707655911099364409352) (lf 123710025212065) (lf 123710025212065)) (lf 3244301)) (node (node (lf 6912548903) (lf 810733704497758236) (lf 6912548903) (lf 6912548903)) (node (lf 8486466154191170060422) (lf 9298276011418640646208) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507057627309) (lf 8117459182130410602508) (lf 132507057627309) (lf 132507057627309)) (lf 3326269))))) (node (node (node (node (node (lf 155655) (lf 3522881) (lf 155655) (lf 155655)) (node (lf 15503581351) (lf 963856091828633628) (lf 15503581351) (lf 15503581351)) (node (lf 4899528713) (lf 1080990367828721736) (lf 4899528713) (lf 4899528713)) (node (lf 8855504637150434525356) (lf 990868890010124300) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 918828891648401540) (lf 3408249) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 35737416605737) (lf 6862963498122637312024) (lf 35737416605737) (lf 35737416605737)) (node (lf 134155184283858) (lf 7986610190) (lf 134155184283858) (lf 134155184283858)) (node (lf 16443547861) (lf 1153051255569743886) (lf 16443547861) (lf 16443547861))) (node (node (lf 50031738740763) (lf 878296495940796446) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361316282518) (lf 7084360459103108497438) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492374438441861204) (lf 122057803939920) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 140204578824415) (lf 9445795912016963928112) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 8191210140627843104918) (lf 125357413318714) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341871) (lf 1117018063457157164) (lf 8523341871) (lf 8523341871)) (node (lf 15101304993) (lf 1062924286098374664) (lf 15101304993) (lf 15101304993)) (lf 3211535))) (node (node (node (lf 9463472261) (lf 3342667) (lf 9463472261) (lf 9463472261)) (node (lf 96768366002312) (lf 837761899331797032) (lf 96768366002312) (lf 96768366002312)) (node (lf 1695949) (lf 138554573095036) (lf 1695949) (lf 1695949)) (node (lf 132507191861423) (lf 891797393312530446) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 792721505079361672) (lf 3539327) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 97318390276241) (lf 6641584557038233780252) (lf 97318390276241) (lf 97318390276241)) (node (lf 14430150857) (lf 87966299349024) (lf 14430150857) (lf 14430150857)) (node (lf 1153058410315284664) (lf 990876586591518746) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 18143888236557) (lf 900827139132686376) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711688377) (lf 7084360464600666636328) (lf 16711688377) (lf 16711688377)) (node (lf 9298167940976408625308) (lf 1153051258992459884) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70926889394241) (lf 1071965570347958342) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 10625756967207516225564) (lf 1008916280780783688) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738221944865) (lf 9298276001523035996206) (lf 35738221944865) (lf 35738221944865)) (node (lf 16376496357) (lf 9445723832432693313544) (lf 16376496357) (lf 16376496357)) (lf 3162395))) (node (node (node (lf 1188989885655097350) (lf 3277149) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 33538393350157) (lf 954862086713409588) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436465223) (lf 135798813491208) (lf 5436465223) (lf 5436465223)) (node (lf 140753663541424) (lf 96762392346638) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1243039680132481042) (lf 126456924602470) (lf 1243039680132481042) (lf 1243039680132481042)) (node (lf 417827) (lf 1026919681556381724) (lf 417827) (lf 417827)) (node (lf 15101141145) (lf 999895880608145456) (lf 15101141145) (lf 15101141145)) (node (lf 9372081034554964132026) (lf 891800692518862880) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6241361933) (lf 1008913530458210348) (lf 6241361933) (lf 6241361933)) (node (lf 35738222026797) (lf 131956697530408) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202833862815) (lf 891787497707782152) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224686305) (lf 1071978764487606352) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 123705863938193) (lf 1117010368419266646) (lf 123705863938193) (lf 123705863938193)) (node (lf 141300197695665) (lf 1026943872423166004) (lf 141300197695665) (lf 141300197695665)) (node (lf 197918938693672) (lf 1152998479010840588) (lf 197918938693672) (lf 197918938693672)) (lf 3195173))) (node (node (node (lf 106507) (lf 3195245) (lf 106507) (lf 106507)) (node (lf 61027123601455) (lf 125359359131744) (lf 61027123601455) (lf 61027123601455)) (node (lf 1513262256791076936) (lf 1112510063635562508) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1859795) (lf 1062958370958917646) (lf 1859795) (lf 1859795))) (node (node (lf 2214797335) (lf 1135014318682636312) (lf 2214797335) (lf 2214797335)) (node (lf 516119) (lf 9371909845535072895004) (lf 516119) (lf 516119)) (node (lf 8255135771) (lf 130853897093180) (lf 8255135771) (lf 8255135771)) (node (lf 141304224653533) (lf 891809488611885104) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 52229017165851) (lf 878304193998700596) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570810925) (lf 7084387488397454164012) (lf 68723570810925) (lf 68723570810925)) (node (lf 70925010329633) (lf 7305631303900850290696) (lf 70925010329633) (lf 70925010329633)) (lf 3318163)) (node (node (lf 3020234787) (lf 1144040762276560998) (lf 3020234787) (lf 3020234787)) (node (lf 1630279) (lf 1080981571198697536) (lf 1630279) (lf 1630279)) (node (lf 2056427) (lf 7305703363693911605260) (lf 2056427) (lf 2056427)) (lf 3522871)))) (node (node (node (node (lf 1161947396767301638) (lf 3227973) (lf 1161947396767301638) (lf 1161947396767301638)) (node (lf 2751782921) (lf 1134992877669023772) (lf 2751782921) (lf 2751782921)) (node (lf 663625) (lf 1026943874570649684) (lf 663625) (lf 663625)) (node (lf 1957999) (lf 1152998479011381260) (lf 1957999) (lf 1957999))) (node (node (lf 9961593097067773902854) (lf 3539321) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1369129474381430824) (lf 1080969473886257176) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 12618104419007622332438) (lf 129754385448974) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 991351) (lf 8117288053041151606810) (lf 991351) (lf 991351))) (node (node (lf 85232590957988797898440714) (lf 878307491057238046) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4362543145) (lf 9371756724247253647390) (lf 4362543145) (lf 4362543145)) (node (lf 12839492374438441811996) (lf 130849266335795) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9445881521099733975230) (lf 1071965570347876412) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1318945) (lf 900827140743299136) (lf 1318945) (lf 1318945)) (node (lf 12953575583) (lf 1144046258291195948) (lf 12953575583) (lf 12953575583)) (node (lf 1859683) (lf 8191246156226359771144) (lf 1859683) (lf 1859683)) (lf 3326223))) (node (node (node (lf 1543626759) (lf 3260753) (lf 1543626759) (lf 1543626759)) (node (lf 12550791341) (lf 131952670801960) (lf 12550791341) (lf 12550791341)) (node (lf 1695939) (lf 1135043461646352504) (lf 1695939) (lf 1695939)) (node (lf 9372026984762366017710) (lf 1153006175592333326) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 679955) (lf 107212853870620) (lf 679955) (lf 679955)) (node (lf 132503030833297) (lf 6641602571436743295004) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711950551) (lf 1112510064977739808) (lf 16711950551) (lf 16711950551)) (node (lf 8389615675) (lf 1153006175592775706) (lf 8389615675) (lf 8389615675))) (node (node (lf 4093878299) (lf 1035935127954047016) (lf 4093878299) (lf 4093878299)) (node (lf 9150449853405299277976) (lf 9297969753449839362088) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825498701911) (lf 630578718649188360) (lf 69825498701911) (lf 69825498701911)) (node (lf 14167680481138641207360) (lf 8781641079862801956934) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 88521357631633) (lf 1117002671837872200) (lf 88521357631633) (lf 88521357631633)) (node (lf 70922862534705) (lf 1080966177230372916) (lf 70922862534705) (lf 70922862534705)) (node (lf 131407143297191) (lf 8781713103371979554824) (lf 131407143297191) (lf 131407143297191)) (lf 3293467))) (node (node (node (lf 110512261111943) (lf 3211615) (lf 110512261111943) (lf 110512261111943)) (node (lf 7315365933) (lf 864793392700719162) (lf 7315365933) (lf 7315365933)) (node (lf 6375989319) (lf 98415686041612) (lf 6375989319) (lf 6375989319)) (node (lf 111830139851395718072385586) (lf 1071953475719790606) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2080579607) (lf 139651064135806) (lf 2080579607) (lf 2080579607)) (node (lf 1466531) (lf 8264979100320919928860) (lf 1466531) (lf 1466531)) (node (lf 1008923978503880856) (lf 1062946277069520944) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 70926889361469) (lf 999887084515360800) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 88521223397517) (lf 1116999921515298860) (lf 88521223397517) (lf 88521223397517)) (node (lf 33539064504349) (lf 9298275998224501112872) (lf 33539064504349) (lf 33539064504349)) (node (lf 9371954918371161194702) (lf 1062924286097997832) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141303956250817) (lf 1153052355081388112) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 123708011454609) (lf 131956429316192) (lf 123708011454609) (lf 123708011454609)) (node (lf 1153027620231119024) (lf 1144039661758300212) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7315742819) (lf 693631313797922828) (lf 7315742819) (lf 7315742819)) (lf 3326245))) (node (node (node (lf 147336437276682) (lf 3342701) (lf 147336437276682) (lf 147336437276682)) (node (lf 11879702695) (lf 138553767100540) (lf 11879702695) (lf 11879702695)) (node (lf 5839167571) (lf 1071955127001006092) (lf 5839167571) (lf 5839167571)) (node (lf 8389599349) (lf 122052099571726) (lf 8389599349) (lf 8389599349))) (node (node (lf 31338296188937) (lf 878300893853155356) (lf 31338296188937) (lf 31338296188937)) (node (lf 1515687) (lf 131956697432092) (lf 1515687) (lf 1515687)) (node (lf 14832853147) (lf 135802974240838) (lf 14832853147) (lf 14832853147)) (node (lf 1153060609606975708) (lf 8781541988576371720240) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 17044242358287) (lf 963877534721294388) (lf 17044242358287) (lf 17044242358287)) (node (lf 95509714830349899919687724) (lf 8265006130714777223212) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 70925010214945) (lf 8707583853505326350344) (lf 70925010214945) (lf 70925010214945)) (lf 3383707)) (node (node (lf 1315079681447624738) (lf 1135043458626453624) (lf 1315079681447624738) (lf 1315079681447624738)) (node (lf 12027736546106405347334) (lf 9298167925027583557696) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 200118431989804) (lf 8707655913298387664908) (lf 200118431989804) (lf 200118431989804)) (lf 3473723)))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 1597573) (lf 1597573)) (node (lf 3825541129) (lf 783713206245113886) (lf 3825541129) (lf 3825541129)) (node (lf 13490512009) (lf 1117024664016584800) (lf 13490512009) (lf 13490512009)) (node (lf 13503516619794991923246) (lf 8707863078881247084556) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 88520417976457) (lf 3416479) (lf 88520417976457) (lf 88520417976457)) (node (lf 97318524526737) (lf 6641539521041959993372) (lf 97318524526737) (lf 97318524526737)) (node (lf 14967038151) (lf 806241100657721370) (lf 14967038151) (lf 14967038151)) (node (lf 2040055) (lf 8707655920994969059354) (lf 2040055) (lf 2040055))) (node (node (lf 120409073901723) (lf 125357413089310) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120639529) (lf 131956697448478) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218653) (lf 140754065293392) (lf 139103322218653) (lf 139103322218653)) (node (lf 70927023841401) (lf 130849266335804) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 53328528793625) (lf 125357413367872) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114325179) (lf 7084360467899201519662) (lf 17114325179) (lf 17114325179)) (node (lf 15772475619) (lf 990866690986868744) (lf 15772475619) (lf 15772475619)) (lf 3277077))) (node (node (node (lf 10134560903) (lf 3359063) (lf 10134560903) (lf 10134560903)) (node (lf 128654538801314) (lf 125355869470764) (lf 128654538801314) (lf 128654538801314)) (node (lf 1925315) (lf 806221308240166920) (lf 1925315) (lf 1925315)) (node (lf 9372022478413690945710) (lf 87966299193358) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14161240211) (lf 107214464483380) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607889) (lf 7895981168451274506268) (lf 132504104607889) (lf 132504104607889)) (node (lf 16711868569) (lf 891811144321777712) (lf 16711868569) (lf 16711868569)) (node (lf 17114833147) (lf 9445795899922336022554) (lf 17114833147) (lf 17114833147))) (node (node (lf 51131384569883) (lf 1144021519011135528) (lf 51131384569883) (lf 51131384569883)) (node (lf 11585104751533025091634) (lf 9150449844055423057960) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 69825364451359) (lf 8190984947447971807240) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304359002305) (lf 9445732873716808532038) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 106113677910169) (lf 1008922877850550356) (lf 106113677910169) (lf 106113677910169)) (node (lf 96718788228421268288241696) (lf 8265006135112823734324) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1108016365720617126) (lf 792710503452491788) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3490079))) (node (node (node (lf 110512261177481) (lf 3375457) (lf 110512261177481) (lf 110512261177481)) (node (lf 15906250925) (lf 125357211648064) (lf 15906250925) (lf 15906250925)) (node (lf 6375989263) (lf 806241099718197260) (lf 6375989263) (lf 6375989263)) (node (lf 2007251) (lf 120952453562382) (lf 2007251) (lf 2007251))) (node (node (lf 10671562903) (lf 878307490654584856) (lf 10671562903) (lf 10671562903)) (node (lf 466997) (lf 1026926278626246684) (lf 466997) (lf 466997)) (node (lf 1117015867118911640) (lf 108863664209980) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 114852675792889672658288700) (lf 8191345248612301635616) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 87971467575436) (lf 878304193596047406) (lf 87971467575436) (lf 87971467575436)) (node (lf 68723570860061) (lf 7084360466799689891884) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371954918370892693662) (lf 7305604282303086018568) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9482770506747171569856) (lf 9445795937305731367006) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 8265006124671624773776) (lf 126459139612774) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1153027619828400288) (lf 1080969476167958586) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 16040960235) (lf 720652910220017676) (lf 16040960235) (lf 16040960235)) (lf 3178801))) (node (node (node (lf 95117487743109) (lf 3309935) (lf 95117487743109) (lf 95117487743109)) (node (lf 131404458762415) (lf 6346382606463792283672) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134419) (lf 135801497583630) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 999920069864292366) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268893321) (lf 963877533110681628) (lf 10268893321) (lf 10268893321)) (node (lf 1466535) (lf 1144046257217454108) (lf 1466535) (lf 1466535)) (node (lf 14698569883) (lf 1071965574978715718) (lf 14698569883) (lf 14698569883)) (node (lf 2089087) (lf 1071953475720052784) (lf 2089087) (lf 2089087))) (node (node (lf 86441664369572614550798358) (lf 131954483036212) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362592315) (lf 9298023798844391161900) (lf 4362592315) (lf 4362592315)) (node (lf 12987084341976316379168) (lf 792708306576998408) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 3326217)) (node (node (lf 160532187676712) (lf 711654512695427100) (lf 160532187676712) (lf 160532187676712)) (node (lf 8486466157489772093634) (lf 1117024661869101120) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 139104396091621) (lf 990868890009960460) (lf 139104396091621) (lf 139104396091621)) (lf 3244349)))) (node (node (node (node (lf 1335443) (lf 3162443) (lf 1335443) (lf 1335443)) (node (lf 97318121824393) (lf 125354929946654) (lf 97318121824393) (lf 97318121824393)) (node (lf 647179) (lf 9372063005305799114848) (lf 647179) (lf 647179)) (node (lf 140203907735783) (lf 9445795892225754628108) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 87970662154376) (lf 3383707) (lf 87970662154376) (lf 87970662154376)) (node (lf 106114751783057) (lf 1026907586928295964) (lf 106114751783057) (lf 106114751783057)) (node (lf 122609976631447) (lf 1071955127940530202) (lf 122609976631447) (lf 122609976631447)) (node (lf 2039929) (lf 1062934181703024666) (lf 2039929) (lf 2039929))) (node (node (lf 981886983818403986) (lf 1144021518340046878) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12416622745) (lf 7084324435803647606824) (lf 12416622745) (lf 12416622745)) (node (lf 8265136760400524181660) (lf 1071978764487606323) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70927023808577) (lf 1153051255569743932) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 53330676293661) (lf 1135014321366990912) (lf 53330676293661) (lf 53330676293661)) (node (lf 1581121) (lf 1080969475362652206) (lf 1581121) (lf 1581121)) (node (lf 134156258156770) (lf 1152996279988125704) (lf 134156258156770) (lf 134156258156770)) (lf 3408153))) (node (node (node (lf 13356032135) (lf 3539287) (lf 13356032135) (lf 13356032135)) (node (lf 1417261) (lf 864786795630952494) (lf 1417261) (lf 1417261)) (node (lf 14832738445) (lf 806241099449761800) (lf 14832738445) (lf 14832738445)) (node (lf 141303419347121) (lf 1071944679626637326) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5704687641) (lf 116561319952468) (lf 5704687641) (lf 5704687641)) (node (lf 8855301943827497287824) (lf 6862999529118679597084) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16711852233) (lf 135801497845808) (lf 16711852233) (lf 16711852233)) (node (lf 17114816747) (lf 891800691847692320) (lf 17114816747) (lf 17114816747))) (node (node (lf 33537319477261) (lf 878307491996762156) (lf 33537319477261) (lf 33537319477261)) (node (lf 138001528610971) (lf 9298059825442386935848) (lf 138001528610971) (lf 138001528610971)) (node (lf 105785658223678075989245982) (lf 693629111150690312) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 141304358904001) (lf 1062970465587003472) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 88521223381137) (lf 1117009268907638868) (lf 88521223381137) (lf 88521223381137)) (node (lf 106115691323553) (lf 9371810779537410097204) (lf 106115691323553) (lf 106115691323553)) (node (lf 6912811049) (lf 990868890009583628) (lf 6912811049) (lf 6912811049)) (lf 3277089))) (node (node (node (lf 7379454313395251101828) (lf 3539297) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1433647) (lf 1008916277358231624) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 76971183071244) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 140746078781454) (lf 2023603) (lf 2023603))) (node (node (lf 14429708439) (lf 1008913529116033048) (lf 14429708439) (lf 14429708439)) (node (lf 134152768102578) (lf 1080973872201269276) (lf 134152768102578) (lf 134152768102578)) (node (lf 6376087635) (lf 16576544828) (lf 6376087635) (lf 6376087635)) (node (lf 141304224768221) (lf 9445732852826087604256) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 120956816408716) (lf 1008913530592428078) (lf 120956816408716) (lf 120956816408716)) (node (lf 35738221912093) (lf 8486313016404165951532) (lf 35738221912093) (lf 35738221912093)) (node (lf 70925010329693) (lf 8707556831907562078216) (lf 70925010329693) (lf 70925010329693)) (lf 3162371)) (node (node (lf 319523) (lf 139653279146110) (lf 319523) (lf 319523)) (node (lf 21743960136) (lf 131956697677882) (lf 21743960136) (lf 21743960136)) (node (lf 16040943843) (lf 8191075021639542636556) (lf 16040943843) (lf 16040943843)) (lf 3359031))) (node (node (node (lf 95118293049477) (lf 3424627) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 7379400274593406222360) (lf 1450033) (lf 1450033)) (node (lf 761941) (lf 108859637678094) (lf 761941) (lf 761941)) (node (lf 16712114357) (lf 1062971565098647566) (lf 16712114357) (lf 16712114357))) (node (node (lf 12416393353) (lf 1116999920441557020) (lf 12416393353) (lf 12416393353)) (node (lf 2023615) (lf 1026915283644022814) (lf 2023615) (lf 2023615)) (node (lf 68725718605909) (lf 120952453726259) (lf 68725718605909) (lf 68725718605909)) (node (lf 115457138711704186634616894) (lf 8781641067768174051376) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 122606352326807) (lf 878307492936286266) (lf 122606352326807) (lf 122606352326807)) (node (lf 4228341807) (lf 1026943871886295084) (lf 4228341807) (lf 4228341807)) (node (lf 17248821471) (lf 891787497708158984) (lf 17248821471) (lf 17248821471)) (lf 3260685)) (node (node (lf 6912598055) (lf 837755302262030364) (lf 6912598055) (lf 6912598055)) (node (lf 8486466157489704943750) (lf 9372062987713613070400) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104127590573) (lf 8191246158425383026700) (lf 139104127590573) (lf 139104127590573)) (lf 3350935))))) (node (node (node (node (node (lf 286727) (lf 3547567) (lf 286727) (lf 286727)) (node (lf 15503515783) (lf 1008892088102420508) (lf 15503515783) (lf 15503515783)) (node (lf 5436416071) (lf 1117024662405972040) (lf 5436416071) (lf 5436416071)) (node (lf 9298240007368015970476) (lf 999876089399083020) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 918828892453732493) (lf 3424633) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11215908654132681343016) (lf 1026915283241369624) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1761367) (lf 16576544782) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 1153052355081388046) (lf 16443547829) (lf 16443547829))) (node (node (lf 85231410240267290920763402) (lf 878297595452440606) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362543157) (lf 7379508364282998194206) (lf 4362543157) (lf 4362543157)) (node (lf 12839366271999406669852) (lf 135804584968272) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 140203773386943) (lf 108857020432444) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 999903581619609754) (lf 131954483085370) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 8523341855) (lf 1135032461966671916) (lf 8523341855) (lf 8523341855)) (node (lf 141302345474209) (lf 1071931485487333384) (lf 141302345474209) (lf 141302345474209)) (lf 3244303))) (node (node (node (lf 1105927) (lf 3178833) (lf 1105927) (lf 1105927)) (node (lf 101166412513416) (lf 864783497096069160) (lf 101166412513416) (lf 101166412513416)) (node (lf 1679555) (lf 139654084722814) (lf 1679555) (lf 1679555)) (node (lf 140203773485287) (lf 84667764260878) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1204243) (lf 3211649) (lf 1204243) (lf 1204243)) (node (lf 132503030833321) (lf 7084306414808068325404) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711868629) (lf 98417028759584) (lf 16711868629) (lf 16711868629)) (node (lf 2056315) (lf 999883785980477466) (lf 2056315) (lf 2056315))) (node (node (lf 33537319477275) (lf 954870334661230632) (lf 33537319477275) (lf 33537319477275)) (node (lf 12416524441) (lf 7379508369780556333096) (lf 12416524441) (lf 12416524441)) (node (lf 1826911) (lf 630578715562180616) (lf 1826911) (lf 1826911)) (node (lf 70926620958785) (lf 1153030364848586822) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 10625756967207516225560) (lf 125357748936776) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 70922862567473) (lf 9372062977818008420398) (lf 70922862567473) (lf 70922862567473)) (node (lf 1892455) (lf 8707863076682223829000) (lf 1892455) (lf 1892455)) (lf 3195163))) (node (node (node (lf 1188989886728839174) (lf 3293533) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 59927477755949) (lf 1008905282241953844) (lf 59927477755949) (lf 59927477755949)) (node (lf 6376005711) (lf 1062947927477813256) (lf 6376005711) (lf 6376005711)) (node (lf 140753663525040) (lf 990888681219162126) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1243039680132513810) (lf 16107724944) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 417811) (lf 1080962877084827676) (lf 417811) (lf 417811)) (node (lf 16711950489) (lf 999897535378866224) (lf 16711950489) (lf 16711950489)) (node (lf 2072701) (lf 8191246169420499304480) (lf 2072701) (lf 2072701))) (node (node (lf 6241624093) (lf 125357413204012) (lf 6241624093) (lf 6241624093)) (node (lf 35738222026781) (lf 1080990365681238056) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202699612375) (lf 74772159512584) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224686273) (lf 1153043558988234832) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 123708011454621) (lf 1144031966183538774) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197695649) (lf 1080987067951611956) (lf 141300197695649) (lf 141300197695649)) (node (lf 197920146653224) (lf 5903651734897633214476) (lf 197920146653224) (lf 197920146653224)) (lf 3227941))) (node (node (node (lf 122891) (lf 3244397) (lf 122891) (lf 122891)) (node (lf 61026184060943) (lf 131956428898400) (lf 61026184060943) (lf 61026184060943)) (node (lf 184723389923400) (lf 999897532962947084) (lf 184723389923400) (lf 184723389923400)) (node (lf 1859763) (lf 1071965570347876366) (lf 1859763) (lf 1859763))) (node (node (lf 2214797321) (lf 1144021517937393688) (lf 2214797321) (lf 2214797321)) (node (lf 93696104730989123072213014) (lf 1080987066340999196) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967087323) (lf 108857020432435) (lf 14967087323) (lf 14967087323)) (node (lf 139104664527069) (lf 8117459201921619902512) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 18144022421519) (lf 878307492533633076) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570810909) (lf 8264979109117012951084) (lf 68723570810909) (lf 68723570810909)) (node (lf 70925010313297) (lf 720650712538939400) (lf 70925010313297) (lf 70925010313297)) (lf 3326211)) (node (node (lf 3557105699) (lf 136355549569144) (lf 3557105699) (lf 3557105699)) (node (lf 56630687899719) (lf 1026943873228472384) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941613) (lf 792710505600253964) (lf 1941613) (lf 1941613)) (lf 3359035)))) (node (node (node (node (lf 1106053) (lf 3260741) (lf 1106053) (lf 1106053)) (node (lf 3825606697) (lf 1144000076923781148) (lf 3825606697) (lf 3825606697)) (node (lf 5436416009) (lf 9150621006130030886998) (lf 5436416009) (lf 5436416009)) (node (lf 69826438324271) (lf 8191345237617185357836) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9961593105863866925062) (lf 3187075) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1369129474381414440) (lf 1080987066072563736) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 12618104422856248573974) (lf 135805524606990) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1040503) (lf 8707583863400931000346) (lf 1040503) (lf 1040503))) (node (node (lf 85232590957989897410068490) (lf 900827138461597726) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362543129) (lf 8265006123018195828766) (lf 4362543129) (lf 4362543129)) (node (lf 139103053766813) (lf 130853897093200) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445881518900173848766) (lf 120952453726268) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 18144022470681) (lf 954870336271843392) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114341567) (lf 9298276000423524368428) (lf 17114341567) (lf 17114341567)) (node (lf 6913024035) (lf 8707754990291166740488) (lf 6913024035) (lf 6913024035)) (lf 3178773))) (node (node (node (lf 2617368583) (lf 3293521) (lf 2617368583) (lf 2617368583)) (node (lf 12550774947) (lf 783720902826508332) (lf 12550774947) (lf 12550774947)) (node (lf 1794255) (lf 1144050660901109880) (lf 1794255) (lf 1794255)) (node (lf 8855513644349823500462) (lf 792721498568917006) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1812127763) (lf 107212988088350) (lf 1812127763) (lf 1812127763)) (node (lf 106114751733905) (lf 6862963500321660567580) (lf 106114751733905) (lf 106114751733905)) (node (lf 15101255833) (lf 1062947929088426016) (lf 15101255833) (lf 15101255833)) (node (lf 8523833451) (lf 8191345245313766752282) (lf 8523833451) (lf 8523833451))) (node (node (lf 6241361947) (lf 131954482937896) (lf 6241361947) (lf 6241361947)) (node (lf 1531963) (lf 7084387486198430908456) (lf 1531963) (lf 1531963)) (node (lf 53332690001951) (lf 7305541231908302716936) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304359002361) (lf 9445723866517553774662) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 106113677910173) (lf 1135017070347386952) (lf 106113677910173) (lf 106113677910173)) (node (lf 70922862469153) (lf 9297996781644673400884) (lf 70922862469153) (lf 70922862469153)) (node (lf 1108016365720846534) (lf 9445795890026731372552) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3326235))) (node (node (node (lf 110510650499205) (lf 3293535) (lf 110510650499205) (lf 110510650499205)) (node (lf 7315234829) (lf 1008908580776837178) (lf 7315234829) (lf 7315234829)) (node (lf 7449731143) (lf 806229005090111500) (lf 7449731143) (lf 7449731143)) (node (lf 2023669) (lf 1153018270220419086) (lf 2023669) (lf 2023669))) (node (node (lf 5838675991) (lf 878287699444989976) (lf 5838675991) (lf 5838675991)) (node (lf 1466515) (lf 1080966175619760156) (lf 1466515) (lf 1466515)) (node (lf 1117015867253227672) (lf 1071953475719815216) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 68727329366077) (lf 1062937480238071840) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506840682651) (lf 1135014320024813612) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723570860085) (lf 9372080988917983051816) (lf 68723570860085) (lf 68723570860085)) (node (lf 8265145767599913156766) (lf 1071931485486956552) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141303956119745) (lf 8781650099156684619868) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 7084274890716363292816) (lf 1117015865977405536) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1153027620231119008) (lf 1144046258828066868) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8255283307) (lf 8117261023746805940236) (lf 8255283307) (lf 8255283307)) (lf 3408175))) (node (node (node (lf 147337511018506) (lf 3162479) (lf 147337511018506) (lf 147337511018506)) (node (lf 12819243183) (lf 136355549151352) (lf 12819243183) (lf 12819243183)) (node (lf 12470404365078758055954) (lf 98416625664014) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 8121131093) (lf 129749620490254) (lf 8121131093) (lf 8121131093))) (node (node (lf 10330428900450345598984) (lf 878307490923020316) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1515671) (lf 1117018062383415324) (lf 1515671) (lf 1515671)) (node (lf 14967070931) (lf 990900781685899334) (lf 14967070931) (lf 14967070931)) (node (lf 1153060609606910172) (lf 990888681219424304) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 52228882915351) (lf 1008913530995081268) (lf 52228882915351) (lf 52228882915351)) (node (lf 95509714830349899919622172) (lf 1026926279699988524) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 12986944728738600452128) (lf 8781370829800298774536) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3178761)) (node (node (lf 160531650773026) (lf 1144050657881211000) (lf 160531650773026) (lf 160531650773026)) (node (lf 12027736550504451858438) (lf 9371954901322555981888) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1639378441399517228) (lf 8781442889593360089100) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3506491)))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 1204359) (lf 1204359)) (node (lf 335881) (lf 810734804009386014) (lf 335881) (lf 335881)) (node (lf 13490503816) (lf 1135039062526099552) (lf 13490503816) (lf 13490503816)) (node (lf 13503584176538449985582) (lf 8781650055176219508748) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 97316510998665) (lf 3441021) (lf 97316510998665) (lf 97316510998665)) (node (lf 106114751783081) (lf 7084261378811794538524) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967038103) (lf 98416626106394) (lf 14967038103) (lf 14967038103)) (node (lf 2089207) (lf 891797393312808986) (lf 2089207) (lf 2089207))) (node (node (lf 837756402579759250) (lf 1035935127282958366) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8120639513) (lf 1135032461027147806) (lf 8120639513) (lf 8120639513)) (node (lf 139103053717661) (lf 1062970470351863900) (lf 139103053717661) (lf 139103053717661)) (node (lf 70927023841377) (lf 140746078945340) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 53330676293663) (lf 1035935129564659776) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819226783) (lf 9297969756748374245422) (lf 12819226783) (lf 12819226783)) (node (lf 15504007331) (lf 999873890375827464) (lf 15504007331) (lf 15504007331)) (lf 3326229))) (node (node (node (lf 11208302727) (lf 3408215) (lf 11208302727) (lf 11208302727)) (node (lf 128655344124076) (lf 131952939237420) (lf 128655344124076) (lf 128655344124076)) (node (lf 1925339) (lf 630578722608611336) (lf 1925339) (lf 1925339)) (node (lf 141303419363565) (lf 990879885126008846) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3556974611) (lf 107214867136570) (lf 3556974611) (lf 3556974611)) (node (lf 8855301943827497320616) (lf 8264916049926136627228) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 15101239497) (lf 96762392371248) (lf 15101239497) (lf 15101239497)) (node (lf 16980599019) (lf 792721500716531744) (lf 16980599019) (lf 16980599019))) (node (node (lf 2214830093) (lf 878297596391964716) (lf 2214830093) (lf 2214830093)) (node (lf 94905178124558541550665754) (lf 9371810772940340330536) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364418591) (lf 8707493781512778776584) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358969585) (lf 9445795924111591833670) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 106113677910161) (lf 125358554243156) (lf 106113677910161) (lf 106113677910161)) (node (lf 96718788228421268288176160) (lf 1026926280236859444) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 9076870067985174806694) (lf 76969840590860) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178785))) (node (node (node (lf 110512261243017) (lf 3440993) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906218125) (lf 131954281414720) (lf 15906218125) (lf 15906218125)) (node (lf 7449731087) (lf 98415686418444) (lf 7449731087) (lf 7449731087)) (node (lf 2007219) (lf 122052099407886) (lf 2007219) (lf 2007219))) (node (node (lf 14429659287) (lf 900827138058944536) (lf 14429659287) (lf 14429659287)) (node (lf 499765) (lf 1080969474154692636) (lf 499765) (lf 499765)) (node (lf 1794139) (lf 5369200691) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672121417788) (lf 8707854082677108604960) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 990879889489084556) (lf 878307492130979886) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 35738221977645) (lf 7379508371979579588652) (lf 35738221977645) (lf 35738221977645)) (node (lf 9371950412022486253726) (lf 693629114774667272) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9482770506746634698944)) (node (node (lf 8265006124671624741008) (lf 16107995331) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1630403) (lf 9298023806540972556346) (lf 1630403) (lf 1630403)) (node (lf 15906726115) (lf 7305631306099873546252) (lf 15906726115) (lf 15906726115)) (lf 3211569))) (node (node (node (lf 95118293082253) (lf 3342703) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452263) (lf 6641530511643681980440) (lf 16040452263) (lf 16040452263)) (node (lf 8043744303020015894674) (lf 12012978190) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980582645) (lf 1062970465587003406) (lf 16980582645) (lf 16980582645))) (node (node (lf 101715631349897) (lf 1008913529384468508) (lf 101715631349897) (lf 101715631349897)) (node (lf 1466519) (lf 9372080982320913285148) (lf 1466519) (lf 1466519)) (node (lf 16846119067) (lf 1153030364848504883) (lf 16846119067) (lf 16846119067)) (node (lf 70927023726687) (lf 1153018270220681264) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 88521357615255) (lf 1116999922052169780) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362592303) (lf 9371810775139363586092) (lf 4362592303) (lf 4362592303)) (node (lf 15101321437) (lf 8117360100739585015816) (lf 15101321437) (lf 15101321437)) (lf 3178765)) (node (node (lf 1368103) (lf 756690508969213980) (lf 1368103) (lf 1368103)) (node (lf 7896134315035445444742) (lf 1135039060378615872) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132507057823917) (lf 1062926485121630220) (lf 132507057823917) (lf 132507057823917)) (lf 3277117)))) (node (node (node (node (lf 1597587) (lf 3195211) (lf 1597587) (lf 1597587)) (node (lf 101716705222793) (lf 131951999713310) (lf 101716705222793) (lf 101716705222793)) (node (lf 876635) (lf 9372081019704308629600) (lf 876635) (lf 876635)) (node (lf 132507192058031) (lf 720660604922314766) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 96766755176584) (lf 3408255) (lf 96766755176584) (lf 96766755176584)) (node (lf 132504104607919) (lf 1080950782456741916) (lf 132504104607919) (lf 132504104607919)) (node (lf 122609976533143) (lf 806241101060374560) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872528070710259515448) (lf 891797393983979546) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 981886983952621714) (lf 878296496611885096) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16711622837) (lf 7379472340983537303592) (lf 16711622837) (lf 16711622837)) (node (lf 9298167940976811344028) (lf 1071978769118249054) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70927023611969) (lf 990900775847329862) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 53330676293657) (lf 1144021520621748288) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738356260913) (lf 9150593962542034059310) (lf 35738356260913) (lf 35738356260913)) (node (lf 15839568098) (lf 8191345235418162102280) (lf 15839568098) (lf 15839568098)) (lf 3424537))) (node (node (node (lf 1122313) (lf 3178845) (lf 1122313) (lf 1122313)) (node (lf 4094042157) (lf 963865987433283630) (lf 4094042157) (lf 4094042157)) (node (lf 15906480269) (lf 98415417982984) (lf 15906480269) (lf 15906480269)) (node (lf 140753663541484) (lf 1153009474127265806) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5704687645) (lf 117660831580246) (lf 5704687645) (lf 5704687645)) (node (lf 8855301943827363070096) (lf 7084360458003596869660) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14295834777) (lf 990888681219186736) (lf 14295834777) (lf 14295834777)) (node (lf 17114816731) (lf 87966299422752) (lf 17114816731) (lf 17114816731))) (node (node (lf 51129505521677) (lf 900827139401121836) (lf 51129505521677) (lf 51129505521677)) (node (lf 16845856923) (lf 1026937274547994664) (lf 16845856923) (lf 16845856923)) (node (lf 140202833862875) (lf 720650709317566472) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304358772929) (lf 1071977664975962192) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 106113677893785) (lf 1135023667417153620) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197744817) (lf 1026930678283436084) (lf 141300197744817) (lf 141300197744817)) (node (lf 8120770601) (lf 999876089398542348) (lf 8120770601) (lf 8120770601)) (lf 3293473))) (node (node (node (lf 7379454317793297612932) (lf 3309929) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941189316623) (lf 125357748518984) (lf 26941189316623) (lf 26941189316623)) (node (lf 130856783569094) (lf 98415686582284) (lf 130856783569094) (lf 130856783569094)) (node (lf 2056419) (lf 108857020432398) (lf 2056419) (lf 2056419))) (node (node (lf 14429642887) (lf 125357413040152) (lf 14429642887) (lf 14429642887)) (node (lf 134152768102578) (lf 1026937273742688284) (lf 134152768102578) (lf 134152768102578)) (node (lf 8255168603) (lf 135804450734140) (lf 8255168603) (lf 8255168603)) (node (lf 139105067180253) (lf 9445795903220870905888) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 120957017759884) (lf 1116999921649516590) (lf 120957017759884) (lf 120957017759884)) (node (lf 68723839311917) (lf 1080962878158569516) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332690051105) (lf 8781343808202534502408) (lf 53332690051105) (lf 53332690051105)) (lf 3195139)) (node (node (lf 811043) (lf 131956831969382) (lf 811043) (lf 811043)) (node (lf 21743960136) (lf 1080973874617188416) (lf 21743960136) (lf 21743960136)) (node (lf 16846282987) (lf 8707583855704349605900) (lf 16846282987) (lf 16846282987)) (lf 3408183))) (node (node (node (lf 112711552966797) (lf 3539315) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941189365801) (lf 1080949682676662296) (lf 26941189365801) (lf 26941189365801)) (node (lf 958549) (lf 135802974158862) (lf 958549) (lf 958549)) (node (lf 16980549861) (lf 1071978764487606286) (lf 16980549861) (lf 16980549861))) (node (node (lf 828750302635278472) (lf 1135014318951071772) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1368215) (lf 1080958479172468766) (lf 1368215) (lf 1368215)) (node (lf 68725987057749) (lf 120958292295760) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304358887647) (lf 8707863098672456384560) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 122608365609119) (lf 900827140340645946) (lf 122608365609119) (lf 122608365609119)) (node (lf 4228341791) (lf 1080987067414741036) (lf 4228341791) (lf 4228341791)) (node (lf 15101321377) (lf 74772159889416) (lf 15101321377) (lf 15101321377)) (lf 3293453)) (node (node (lf 11745435815) (lf 864776900026302492) (lf 11745435815) (lf 11745435815)) (node (lf 1646665) (lf 1026937276695478344) (lf 1646665) (lf 1646665)) (node (lf 139104127393965) (lf 8707754992490189996044) (lf 139104127393965) (lf 139104127393965)) (lf 3375425))))) (node (node (node (node (node (lf 286731) (lf 3178821) (lf 286731) (lf 286731)) (node (lf 8486285992611741450374) (lf 125354795728924) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120453641) (lf 1135039060915486792) (lf 44535120453641) (lf 44535120453641)) (node (lf 9298226494919463764140) (lf 1062926485121794060) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 918828892453707908) (lf 3449251) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1369121227842879528) (lf 7379508360984463310872) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 52232641372183) (lf 120958292295694) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443416757) (lf 720660606801412122) (lf 16443416757) (lf 16443416757))) (node (node (lf 85232590831888008332066826) (lf 878300893987373086) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3825639449) (lf 1026919681690599454) (lf 3825639449) (lf 3825639449)) (node (lf 12839492374438441861148) (lf 129754385449040) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445881521099734106334) (lf 990900775847247932) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 999903581619609750) (lf 1116999922454822970) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12953575611) (lf 1080990365949673516) (lf 12953575611) (lf 12953575611)) (node (lf 17248821409) (lf 891787498379329544) (lf 17248821409) (lf 17248821409)) (lf 3260687))) (node (node (node (lf 1006706695) (lf 3211601) (lf 1006706695) (lf 1006706695)) (node (lf 828759099802173576) (lf 900812294115098664) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1794253) (lf 1117024664419237990) (lf 1794253) (lf 1794253)) (node (lf 140203773452463) (lf 1062934181702746126) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 188435) (lf 3309953) (lf 188435) (lf 188435)) (node (lf 106114751766673) (lf 7379454319987958022172) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430150809) (lf 87968916832288) (lf 14430150809) (lf 14430150809)) (node (lf 8523849851) (lf 1062934181703188506) (lf 8523849851) (lf 8523849851))) (node (node (lf 51129505521691) (lf 963877533915988008) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711622825) (lf 8264952085320225423400) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701915) (lf 5682227753418909384712) (lf 69825498701915) (lf 69825498701915)) (node (lf 14167680482238421270592) (lf 8191345269503022563398) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 10625756967207516209176) (lf 1035937878545055816) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 70922862567457) (lf 7084387492795500675124) (lf 70922862567457) (lf 70922862567457)) (node (lf 7449927751) (lf 8781650052977196253192) (lf 7449927751) (lf 7449927751)) (lf 3244315))) (node (node (node (lf 1188989886728962057) (lf 3342685) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 59926672416781) (lf 125356406341684) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449747535) (lf 1071931485487259656) (lf 7449747535) (lf 7449747535)) (node (lf 1007733) (lf 999895880608120846) (lf 1007733) (lf 1007733))) (node (node (lf 1243039680132513816) (lf 136352529252472) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 1482931) (lf 9371756723147742019612) (lf 1482931) (lf 1482931)) (node (lf 16711753881) (lf 1062946276330856496) (lf 16711753881) (lf 16711753881)) (node (lf 70926889492573) (lf 9445624766435030515744) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 51131384569869) (lf 1035935128222482476) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311931) (lf 9371981909726180720680) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202699579551) (lf 990866690986328072) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224555201) (lf 1071986461069115472) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 106113677861009) (lf 125359359549536) (lf 106113677861009) (lf 106113677861009)) (node (lf 141300197630113) (lf 9298167918430513791028) (lf 141300197630113) (lf 141300197630113)) (node (lf 1925227) (lf 6493947545257412608012) (lf 1925227) (lf 1925227)) (lf 3260709))) (node (node (node (lf 221195) (lf 3260781) (lf 221195) (lf 221195)) (node (lf 11142112670088899641358) (lf 1135030261064368224) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 184724396580942) (lf 1062947927746248716) (lf 184724396580942) (lf 184724396580942)) (node (lf 1728691) (lf 1153030364848504846) (lf 1728691) (lf 1728691))) (node (node (lf 3825475609) (lf 878288799225069596) (lf 3825475609) (lf 3825475609)) (node (lf 1515699) (lf 9371954881531346681884) (lf 1515699) (lf 1515699)) (node (lf 14832853203) (lf 108863664291910) (lf 14832853203) (lf 14832853203)) (node (lf 9445872513900345131228) (lf 8191246178216592326704) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 52229017165847) (lf 900827139937992756) (lf 52229017165847) (lf 52229017165847)) (node (lf 68723570745373) (lf 1080966176693501996) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332555735073) (lf 8117288043145546956808) (lf 53332555735073) (lf 53332555735073)) (lf 3514795)) (node (node (lf 3557138467) (lf 138554572824700) (lf 3557138467) (lf 3557138467)) (node (lf 12027736550504854519879) (lf 1080987068756918336) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 68726792478765) (lf 8117360102938608271372) (lf 68726792478765) (lf 68726792478765)) (lf 3391803)))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 1204357) (lf 1204357)) (node (lf 3288670217) (lf 756691608480841758) (lf 3288670217) (lf 3288670217)) (node (lf 598025) (lf 131956697989216) (lf 598025) (lf 598025)) (node (lf 69826438291503) (lf 8707854071681992327180) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9961593105864873598986) (lf 3219847) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 97318524526761) (lf 1080990364607496216) (lf 97318524526761) (lf 97318524526761)) (node (lf 14967038163) (lf 130853897093134) (lf 14967038163) (lf 14967038163)) (node (lf 974951) (lf 7305703371390492999706) (lf 974951) (lf 974951))) (node (node (lf 102815008792731) (lf 963877533244899358) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120705081) (lf 1080969474288910366) (lf 8120705081) (lf 8120705081)) (node (lf 123709890928797) (lf 130849870561360) (lf 123709890928797) (lf 123709890928797)) (node (lf 9408965512754617893054) (lf 122052099571772) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 35736342749213) (lf 963877535526600768) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819325103) (lf 9372062976718496792620) (lf 12819325103) (lf 12819325103)) (node (lf 15504023779) (lf 8781541966586139164680) (lf 15504023779) (lf 15504023779)) (lf 3195157))) (node (node (node (lf 4764852231) (lf 3342673) (lf 4764852231) (lf 4764852231)) (node (lf 15772115117) (lf 810742500590780460) (lf 15772115117) (lf 15772115117)) (node (lf 1925327) (lf 1144052859924365436) (lf 1925327) (lf 1925327)) (node (lf 9372026984762365821102) (lf 87964957016078) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10403111059) (lf 107213659177000) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607913) (lf 7084324429206577840156) (lf 132504104607913) (lf 132504104607913)) (node (lf 16711868617) (lf 1071944679626792992) (lf 16711868617) (lf 16711868617)) (node (lf 8523833435) (lf 8707854079378573721626) (lf 8523833435) (lf 8523833435))) (node (node (lf 33537051025421) (lf 1116999921246863400) (lf 33537051025421) (lf 33537051025421)) (node (lf 34638710399003) (lf 8265006128515753967656) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825498701855) (lf 630578719991365640) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304359002353) (lf 8707863110767084290118) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 123705863954589) (lf 1144024269602144328) (lf 123705863954589) (lf 123705863954589)) (node (lf 96716463925156082222497824) (lf 7379562419573154644020) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1108016365720846502) (lf 9445804897225986129928) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3440925))) (node (node (node (lf 92919001391241) (lf 3318163) (lf 92919001391241) (lf 92919001391241)) (node (lf 59927477723149) (lf 125356808994874) (lf 59927477723149) (lf 59927477723149)) (node (lf 5302181903) (lf 806232303625043980) (lf 5302181903) (lf 5302181903)) (node (lf 2056437) (lf 108856349261838) (lf 2056437) (lf 2056437))) (node (node (lf 5838725143) (lf 878288798956634136) (lf 5838725143) (lf 5838725143)) (node (lf 1482805) (lf 7822284264148849655836) (lf 1482805) (lf 1482805)) (node (lf 1117010369560772760) (lf 1071955129416925232) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 68726792364093) (lf 1071944679627030560) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506572230797) (lf 1144021519279570988) (lf 121506572230797) (lf 121506572230797)) (node (lf 33539064438813) (lf 6641611587432091074604) (lf 33539064438813) (lf 33539064438813)) (node (lf 9371954918371161194654) (lf 1152996279987585032) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141303419248833) (lf 9445732885811436437596) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 8264866511433774596240) (lf 1135030264486920288) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1153027620231053472) (lf 8265006138411358617658) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 7449960547) (lf 8191048000041778364428) (lf 7449960547) (lf 7449960547)) (lf 3440943))) (node (node (node (lf 1206988891270258698) (lf 3211631) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 16040468655) (lf 138554572406908) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 98417028366350) (lf 14430150867) (lf 14430150867)) (node (lf 8121131061) (lf 130849266335758) (lf 8121131061) (lf 8121131061))) (node (node (lf 88520954929289) (lf 900827138327379996) (lf 88520954929289) (lf 88520954929289)) (node (lf 2023609) (lf 1117024659453181980) (lf 2023609) (lf 2023609)) (node (lf 16846151899) (lf 1112511167039520838) (lf 16846151899) (lf 16846151899)) (node (lf 1139548161054703836) (lf 999895880608383024) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 52228882915343) (lf 125357413269556) (lf 52228882915343) (lf 52228882915343)) (node (lf 95509714816837451367415836) (lf 1080969475228434476) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 12987084341976450695200) (lf 9445453616455050592264) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3211529)) (node (node (lf 160532187643938) (lf 1144052856904466556) (lf 160532187643938) (lf 160532187643938)) (node (lf 12027736550504854511622) (lf 131956697727040) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1639378441399517228) (lf 891789696731414540) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3178813)))) (node (node (node (node (lf 1335431) (lf 3227975) (lf 1335431) (lf 1335431)) (node (lf 3825606697) (lf 864777999537930270) (lf 3825606697) (lf 3825606697)) (node (lf 745551) (lf 1144046261780856928) (lf 745551) (lf 745551)) (node (lf 13503584176538181550126) (lf 9445732841830971326476) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 97317584773261) (lf 3539325) (lf 97317584773261) (lf 97317584773261)) (node (lf 97318524493969) (lf 7895918118056491204636) (lf 97318524493969) (lf 97318524493969)) (node (lf 14430036119) (lf 135800021450778) (lf 14430036119) (lf 14430036119)) (node (lf 2023655) (lf 84667764539418) (lf 2023655) (lf 2023655))) (node (node (lf 981871590655615122) (lf 131954482855966) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953526453) (lf 1144046257351671838) (lf 12953526453) (lf 12953526453)) (node (lf 139103053652125) (lf 1071977664975962163) (lf 139103053652125) (lf 139103053652125)) (node (lf 70927023841345) (lf 1062970465587003452) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 35736342732825) (lf 131954483134528) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114325167) (lf 1080966176827719726) (lf 17114325167) (lf 17114325167)) (node (lf 8634112179769926238370) (lf 1062924286098538504) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3227927))) (node (node (node (lf 13355786375) (lf 3424599) (lf 13355786375) (lf 13355786375)) (node (lf 128655344107682) (lf 1144008873016803372) (lf 128655344107682) (lf 128655344107682)) (node (lf 1053962173398220994) (lf 98415417606152) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 132507192107185) (lf 999887084514967566) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3557007385) (lf 107215269789760) (lf 3557007385) (lf 3557007385)) (node (lf 8855234388183685070992) (lf 1026915283509805084) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16711950549) (lf 98418102501424) (lf 16711950549) (lf 16711950549)) (node (lf 16980599003) (lf 8191147090228696973344) (lf 16980599003) (lf 16980599003))) (node (node (lf 4093911069) (lf 878300894926897196) (lf 4093911069) (lf 4093911069)) (node (lf 11585104751532957909018) (lf 1026930677478129704) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 105784551419033653416149022) (lf 8781280757807751200776) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304358969537) (lf 9445804931310846591046) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 123705863954577) (lf 1035944475614822484) (lf 123705863954577) (lf 123705863954577)) (node (lf 96718788228421268019740704) (lf 1080969475765305396) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8121016393) (lf 891789696731037708) (lf 8121016393) (lf 8121016393)) (lf 3211553))) (node (node (node (lf 6198790635083801870468) (lf 3490145) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130304007577741) (lf 1135012668878323776) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972615) (lf 135799081762828) (lf 14966972615) (lf 14966972615)) (node (lf 2056439) (lf 129749620326414) (lf 2056439) (lf 2056439))) (node (node (lf 10671546515) (lf 954870333587488792) (lf 10671546515) (lf 10671546515)) (node (lf 958517) (lf 9298023790048298139676) (lf 958517) (lf 958517)) (node (lf 6376104027) (lf 12013142076) (lf 6376104027) (lf 6376104027)) (node (lf 114852675792886373586534460) (lf 9445723845626832846880) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 120957017759898) (lf 900827139535339566) (lf 120957017759898) (lf 120957017759898)) (node (lf 35738221977629) (lf 8264952087519248678956) (lf 35738221977629) (lf 35738221977629)) (node (lf 1843297) (lf 8117261021547782684680) (lf 1843297) (lf 1843297)) (lf 9482770504547611443392)) (node (node (lf 8265006124671490523280) (lf 136354744262776) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1728707) (lf 1080987068354265146) (lf 1728707) (lf 1728707)) (node (lf 16846266603) (lf 720652911562194956) (lf 16846266603) (lf 16846266603)) (lf 3309873))) (node (node (node (lf 112710479126669) (lf 3482023) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040583343) (lf 6862891440528599253016) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 108856349188110) (lf 1744981) (lf 1744981)) (node (lf 16712114405) (lf 1071977664975962126) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805780617) (lf 125357413072924) (lf 10805780617) (lf 10805780617)) (node (lf 1564839) (lf 6641602572536254922782) (lf 1564839) (lf 1564839)) (node (lf 9224371956933029675162) (lf 1153030368271532102) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138711704186634747998) (lf 8191345257408394657840) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 105014166282395) (lf 1135014320561684532) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592287) (lf 1026930677746565164) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490653) (lf 8191147077034557440008) (lf 141302345490653) (lf 141302345490653)) (lf 3195149)) (node (node (lf 3154452519) (lf 774704907478728732) (lf 3154452519) (lf 3154452519)) (node (lf 8486430125394151096454) (lf 1144046259633373248) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139104396091565) (lf 891789697402585100) (lf 139104396091565) (lf 139104396091565)) (lf 3309885)))) (node (node (node (node (lf 1597603) (lf 3244363) (lf 1597603) (lf 1597603)) (node (lf 828759099802173576) (lf 1134993977180651550) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 745483) (lf 131956832239718) (lf 745483) (lf 745483)) (node (lf 140203907735759) (lf 792718200033984526) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 96767761850508) (lf 3441023) (lf 96767761850508) (lf 96767761850508)) (node (lf 132503030849681) (lf 9371657643955939688476) (lf 132503030849681) (lf 132503030849681)) (node (lf 9076798001593970114710) (lf 135800423940128) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018101) (lf 8117459189826991996954) (lf 17249018101) (lf 17249018101))) (node (node (lf 1286173) (lf 878300894658461736) (lf 1286173) (lf 1286173)) (node (lf 12953526441) (lf 1026915284315111464) (lf 12953526441) (lf 12953526441)) (node (lf 9298167940976811278492) (lf 1071986461069115443) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70926889590881) (lf 999907975236288582) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 10625612834976808796184) (lf 954873085252239432) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35738222010417) (lf 9371981913024715604014) (lf 35738222010417) (lf 35738222010417)) (node (lf 16376439010) (lf 8707854069482969071624) (lf 16376439010) (lf 16376439010)) (lf 3490073))) (node (node (node (lf 40134926082057) (lf 3195229) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288702989) (lf 864790094165835828) (lf 3288702989) (lf 3288702989)) (node (lf 129757137707148) (lf 891811141637423112) (lf 129757137707148) (lf 129757137707148)) (node (lf 132507124990128) (lf 96761050169358) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1243022086335823890) (lf 123158389719136) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 434227) (lf 7379508363183486566428) (lf 434227) (lf 434227)) (node (lf 16711852185) (lf 990890336124108848) (lf 16711852185) (lf 16711852185)) (node (lf 17114816699) (lf 990879885126238240) (lf 17114816699) (lf 17114816699))) (node (node (lf 51131384602653) (lf 954870334929666092) (lf 51131384602653) (lf 51131384602653)) (node (lf 1126004372998078618) (lf 1080987067146305576) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202833862871) (lf 792708304429236232) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224751857) (lf 1153042459476590672) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 123705863938201) (lf 1144030866671910996) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197744801) (lf 1026937275353301044) (lf 141300197744801) (lf 141300197744801)) (node (lf 197920146899016) (lf 1062926485121253388) (lf 197920146899016) (lf 197920146899016)) (lf 3326241))) (node (node (node (lf 7379454317793767399558) (lf 3342697) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 61026184060967) (lf 131955623592020) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750412361) (lf 76973800554508) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056403) (lf 990900775847247886) (lf 2056403) (lf 2056403))) (node (node (lf 7895918115861830975622) (lf 131954482806808) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16376045746) (lf 9298113862040845713436) (lf 16376045746) (lf 16376045746)) (node (lf 6376087579) (lf 129754385449020) (lf 6376087579) (lf 6376087579)) (node (lf 141304224719085) (lf 96762392444976) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1302559) (lf 1135014320159031342) (lf 1302559) (lf 1302559)) (node (lf 68723839311901) (lf 9297969755648862617644) (lf 68723839311901) (lf 68723839311901)) (node (lf 70925010329681) (lf 9445426594857286320136) (lf 70925010329681) (lf 70925010329681)) (lf 3227907)) (node (node (lf 1368227) (lf 1117019164512288870) (lf 1368227) (lf 1368227)) (node (lf 2654280) (lf 1080980471687053376) (lf 2654280) (lf 2654280)) (node (lf 1958123) (lf 9445453618654073847820) (lf 1958123) (lf 1958123)) (lf 3424567))) (node (node (node (lf 774704907479523460) (lf 3252619) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 35737416622125) (lf 6641539518842936737816) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832804051) (lf 5369126926) (lf 14832804051) (lf 14832804051)) (node (lf 16980549845) (lf 1153043558988234766) (lf 16980549845) (lf 16980549845))) (node (node (lf 1269787) (lf 1144021518205829148) (lf 1269787) (lf 1269787)) (node (lf 2023591) (lf 1080959578684112926) (lf 2023591) (lf 2023591)) (node (lf 68725987057693) (lf 120954265763920) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304358887615) (lf 8781650074967428808752) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 855771900802187414) (lf 963877535123947578) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 8523341883) (lf 1035953270164340780) (lf 8523341883) (lf 8523341883)) (node (lf 141302345490593) (lf 990866690986704904) (lf 141302345490593) (lf 141302345490593)) (lf 3326221)) (node (node (lf 15503532199) (lf 900805697045331996) (lf 15503532199) (lf 15503532199)) (node (lf 5436416071) (lf 1080987069293789256) (lf 5436416071) (lf 5436416071)) (node (lf 9298240007368016167116) (lf 8781541968785162420236) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3408193))))))
set_option maxRecDepth 524288 in
private def p35387 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x96c7d8509f848a3c8284ec4f10239426e22f8ec29bab050409b8dd4a13321c43fa4a67848a090c6fe48a58ff61dfa22fc4190892299c4528e631c9e17b4430888d0f4611242228e6108be38c40bc8e23025611242228e6102f2388c0af901688bf04dc433887107461fd4432887f1016218c44787b702be067c0d1837108be02ec1ee50838836420a80bc41b082e405a3ddc8710f75418620d841720c1425e2ef825904694256447883ea123177c317508d8bbe08e400f8436a0c3418443048a58892111c53384450882106420b88a51cca398c7308e671c9e41e437e85ed1cbe2194433887f10e2202c421908d1c6215fc2a884f11c4604cc283845f07bd423e1048056a11b105c2b3908ea10f177c21b507989ca1bf42bb855094cf08f41208f08914b106484385ed0e221114223844904f6110483c8e651cc2393c1d28a671a862294718809320f6397c376908ca0f715e484a48a588921114730886710e2210c431888f114a110420b856b0e4e1bcc83d908f1cbd41ee272907a94cf11242228e61088e399443388711086218c44788a5104e1c442208417007a42442be90951cbe1bb42b2850308d21cac5338beb08ee0ff434d81c709a5425621d815109ca154428d851f0e06424e33f86e8a1231c4471883cf014215ac52b8a510aea1bb2847c13f0a0d42362be856514cd422e2088468a1130e9410c828ca0f3421c22490791b6d421e2248e62a10b177c11c5083827601ba840c4f1022d41fe5b9807514ad41f60a88080a0f715d42a850798832417a83bc6990d2a155283ac427084641ce34c86950a9541c6212842308263f02837c2f30cca16ba836c21510b941ae0368775111a1e8c0949016a0d3083c02250678892393a3d4c8710f51419637e8550a0c708447db500f8246403a830c88d0f46405a82fd05500d941663679058a0bb3dd403743bf877e0f14181505b859a0b2c01050598286093c82bc06b20ab3dd42f65053841e07aa828c2090519413e3508758a09b1d643108752a097213c3eb5049905e211c23184170a09411e0079045887a021a7d2c4391f49410e031813500d541062b38468a07f01c481ecf750bd5154e42788688a9f154c216854ea07710bc21a854c8c33187c30c84368fb71a541c987da8e171a5438550398d721ba281bc327044d0b6e163831b05b540d63c0888d0ed940ce17682e9031140c62bc851e9047208c210502fa022209a816c77f0ff620ba815c38d079540a643f8770a04f1e0c812c88f10c5408e33c86a2a0430e3439d83d0866b0b040808334a03f0b0419a489b85da0ba40bf489991362262351c693064e1a8a80ec4df02de041a80dc1c5079d40660e083cea02f02a40835015a00e01b2809c7832023223c404500f815201ac083900d9ef21dd2805c06b20130f74803c77f0ff6204244bc2fd02fd200e4018805112d1f9644d87e483ff07fc2d8500585f203f2801c6930d45400607b80589fa31a4c7e84fff892615327fec0f703a13fee23f86689ff31a4c1938fd09fef197c3754ff5872e18b27f6c31f071a0abc1e548339fda20ca7f9c1451b993fc634a86b30e0d3fbe16383170d020b6a7eac6971fa93fb644d88809fd72004442c88711093fa633e86ea9fcf03b47f2c76711110b7e16382de9fc71acc3744fe1858e0c5c16d4185873205fa0c0c18105f206127efc2ab0c893f763bb8fdb911e1eda7ecc67d0be6166432e86e68ed31da44014fd39fa603b23cec8870f393f5e349867b063a1a8a7eac58f0b611f6e35f870a8ed71dac3ed82e49fa71e7444388009fa319d43514fcf8cc20c0a7e6c6b30cd13f2e34282dc987f03dc02e479f87fe30fa3b3c7670f3d3f2616486950d7e19a216ec2c705b93f1e1bd8fc58d560cce1608332965b226c4194b238d661c223c9c8710f251bc6275811685b30b1c16c46ed8de2193c3764aa5954a2c8c1a58b2c9f070c3c1848b22966b0dd41db85a385ca3e0c3fe459d8d2e08042ca85ae87a7167432885a2879f0f4c17483ce96672cd4597871916653f0e17482f7044930ae5f98c2b0e2e30b21e1c6830b310ef61e183bd06053f0624983f490bb0f7c40785c30ec71d8c42e4fbf8bd60f7c7dec8651f7721fc405487785ee0f2a246c69109190fde1ea83f68fa321dc3e8422983fe16ca111c22305d608a27dcc2030b1e16ba7dbc23f00da0a1c7dac777111e1f527d9c26f0c593ec610c82869f5f01b47d6c7790ec31d8440583de9f571dec7d4c87110853e9e10a80449f4b176421b4fa383c219a27d0c2550c053e7e1ef81f11f3b203c3e4c84f0f913e6e27686689f3309940464f9784aa18127cac4f1086d3dce7b9806d80c601b27c9c20f1f23100c0148044811b01940464f8f842207b27c6c05b00b20c941104f8b86420f427c4c89310f13e1e44688129f0b1f0c447876e9f07226c3ed4f81805e02327bfc7751efb22343c04f7b81de0c0a7bcc88d0f453dde3d2888f0f053dd6434884f0ef93dce0f68f718ef21f1643f87c49edf13f433886d290af216442b4f6d86e60b041a183329ed711ac2444f6988b618c27b3c69703fe0c0a7b2c3930d7e0cfa7b1c377032a0eda7b0c2030b693d7e184830f17693d760ff85ae9eb7127c06a84d287e307fc1f885b09eb30a8c7abc07504b13036347869118192e661b9837517313d5618283410761) (ReplayFast.packedGroup 6 0x5fa431c6210aa11fd62b485068faf0b2419f479185da0f2222fc88f0d8a42ca20dc7bb033d0fb61d1828880df117c22784431ca2299c22f844f0896110c7358e6d07da05e4712812b0886113c2258e6b02f238940af8245083201bc73486cf083501be221844f089639ac2268e6f00de05e4712815f048a106421d815120621b1420dd0610bd901be0bc8e2502be091420c8db920ba17b43648e710dfa3214220841b082e01bc3be8775109e22343eb87a302120cb41a3828904b643621f6c45f089a113c2218e6f089639ac533844107da05046dc9059028a39a21f6c45f089e110c7368245089a39bc2258e6b14ce110420c841720ae36e482c8e690d9e17b4430886310ca219c446888f10fe21c43d188130faa1e443fa88430a0e155c1f68fb0a0f703dc0ea4fb18886113c220844b1cd611347378fb11c4a155c85b841b082e0e6c0ea80e121513ec60a584f1023241941968e7106db0e941b643ed8886113c0498d4507da422473843ed8886113c0498d4500521134737844b1cd6110437e90650a9e10d42428fb10c66169420483eca0b341e483d5057848a106c20c905720b239a282bc4410836106483c90571ce143ee2ef8234a1f305040a28e028fb31fec3ec50f783a6073c841c321079541fe0958dcaa0af1b2482b50678d421d4a50ec0751439299e22f844314ce113c728487990f2192a533c45f089e112c2218e6b08be299c221844f1cd92b5e83f8ad694cf299c22f844f0886106420b824521060e8c833815f1cd21b3c09f85ed10c6219c44788710f6e1fd442183710a1202ec0cf50d98bbe4362833c3a3048a113422784430882106420b8137190a39a473786cf0bda218c433888f10e21f543fa884306da141c19685570ad239c437e8551086a419c86cc633047207840ef85b0a107117c22784431c651ece42c87b294cf117c227844b088639ac2ba8a669fc704946e54a6788be1134227844b088609ec220841914ce0f3c8418e6b1cde39b47198e71048a0e8c36485ed10c2219c44688710f461fd47f1815f026e112c221844f1cd613942268e6f1902321421d844106da0cb480b90d91c493f8e272843b0aa243dc1b6811f0a3e146c33f8fe2a1ef10ec19685df211a10dc3108996a1b3053c56b88ed0236146c21b80b30cfe42d2841c44f088610646dc8e6d1c6639c412386c920aa420a533c45f089e110c736845f089a113c2258443088210641228a670bda2184433888d10e21e8c3fa90d9087632146408e6b1cde38cc27290790746057c09b901706da3894196814f0236147c00e80b30dc24352865d0cb0cd1436620c824514ce17b4434884f0efa117c22784431b72420c7194a6788be1134227844b088611043628a67087639ac73784e521b1299e122845f089e110c6dc8a671c6543d628290f3a12a209a878c863111e209a853c755214e18ba833c25b0511117e22f90671e0943be12c8b6ea1db1dbc3c7c88f0f1d43ae07081d494cf04ec53350e987321c2a873c32d06d1439643085eaa1a721fc3c850cf8f4622344034837910e20da865c3d90bc210da797c5e30bc219a2533c41b00de1df44278869083217aa22fc45f0d8a299c7978f21219e1b2486990caa1c7067c86dc7a3111a1ed2869cf25087613942bb85190a3e05440a7857709ca110472e84551e4641e437e90d30a953cbe22f84491e5e11142248a6708be1b1421d90db02a23984818c4e52061436e86d909aa1c3160428f50df905e1efe3fd87bea1bb0b5405f50db94ce10ec223844908be1b1422084e51cc639943648e670aee436683c86fd0a3e14642a5814f21a7036c0bf838b21a5435621b90b58bba176c3344a6788be299c85a90cf9e421b3c78e50b588be299c2248f2f9cc61b3c72f4dd58746068a533c45f1baa3cbc8678a670d8a106c20b84e50af2147c28c811f029a11dc85a8df721aa3a7285ac4e514ce110420d8449088e398c6db8e651c461b240378e670eea4194446815f2169435603780a90eea1de4446887f0f461e44085834d01893cbe53390d51e5e3c8486c8df69e5f299c20c84451bf6435c79750d59baa299c20c90d51e42435c6fb50d98832435e81e806ca1ab112473184470892109c533845f0882106c20c86c91b6e3994733906502f2388c097903ea1a712943a950d1865a08e2867d09b21973c7c2298e5ca13711242228e609bab299c20c8dd508923c846fb909b1d8537566ea8e6314ce106c20c903f1b6d42867988f2308a23c7a798c447088a3cc284dd03d2105117e22f909b1e09427e0bc90809fc7139483c8fe30aa1426e22f909f2142426c22f8419082e3c8472e85ed08a621944338f1f10fe21c4405884321963c740a290cd88f61422834c02720d1432e21d81510af21394864c51b218f11dc1f050c5865a08da861c4f1023141962bf9064a143117c85050c18e0a154285fc6510cba1bba85ec6fd0c5d239e47381b511d9428e33a86eea14337dc0a090a2a137428484d50bb886e42e61ec8668a137117c84f845f21360e8c20c8f210bda219c43887f5216f0b541b850b58f46405a855c14b215602023f8c88f0fe142ce43185eca1630c841e450af8ab6141a856c31f0795417620d905ca157109c08b50a98152042c1a080bea14f096c1cd8288a14b005c84250a38836106479090571bed428609b909a9f63)) (q (ReplayFast.packedGroup 6 0x53474b80a910f63c3c2bc80631d2e02a408f8f1100e21dd476f8f7910f63c3c2728fff1e0a3d6c0af8781083a223a7adc4571eb53ffe7be802f1f021d6c045825b04ca07640af8f1308b621f484285510d7e1f5a7e0c11f1eaa01c413d84071f63394408f87751ef2053474b901702be3dae220844f08a63c1478785791eb713947ff4f55849a3c42798c6571f61229e031900a9127019c8074891881e41b2447c063207d223634c8f5a910f110c85b487f88b6419243ec45b218121ee033901c90f3115c7e0433785820cda244c691091121b63488f6a8d3b1a2c34e448b8d22122a37dc68d0df51bde34686f68df31a3437c410d80ce0432082c0670209042e033810a8213019c084410780ce041a047c065011d0226032808881230194048408b80ca022a42cc3731ea901ae031806a80e3018c038481b90364182427c03720e1206e2218f30900b116c83c47a1900a1e823fdc88710351e5e44387968ecb1fec3b247f98ff61fe23e5c7fb0f951eb63fd87ac8f2b1fec3ca478b8ff61e2a3efc88f0fbd002e447800a8f87223c3e1483990b220e23d8c8590f61212644988789063224c44847e791261f9a410c84f114d1fde42787f681a321fc068475f90fe1d7a40bc87f102d11b6446846c8fbb22343ee475b911a1d6a40fc88d10d9207644688488c9721f4325481b90f6192a236c83108d9108641084208fc3207c21047df903a10823eec81b08410b963f082e48f2f1f7c172475d8fba0b92068c79701a1002e3ae800a8ecb1d94005475f8ebe002a3adc75b001541be2078fbe9f03113c0328f8083ff1a5c0ff4b238d2a2c8a7f6c73b1fd93e0e1898f829f731a5c7dc42298d2e08a2835c40f07bd0fee1ea83fa87e70f541f947078d2a1c1a387c6950e1d1c2634a870888eb0f5c23a470d8d2a1c322d8c6970b613d8634b8f608b6b1a5c2da45ad8d2e16b27aec6971eb916be34b85ae8b671a5c2d943f987aa0fe21fac3d507e9165e1ec859687e31a641f8449f8d32127a32dc65b20dd303639f8ff890d31a2c60644079dbe101c8848df0901311dc28d478180c641aa116c01b045a046a3bbc41300b1101e76f84071e0a39443bb88088eff40443b747779e221ddc08f84eb0b060934036877d0efe213c3fd886910221e02404ce511dbe101c78288090eed422622c84368f4713a484447779e22336c66b90ff0eee1e8c04c84130b0603dc02f81cf2217087410d817702ea0c0a3d1c7a31d2d1dde6be840f0eed1e061f085f108ee442a3bbc58300c635f4013806b0eea22343c0808b02be1ddc447876f222a010c07081d1054e0acc1268ab8a1ff053474b911b0f4743fc1fe809901523c44031858301ee017c1268071224240fc3ba81d5083a22340af87a3020d43fe04c8f11082643fa88dc14d1d2e02a40318d7d00d6009c3ba888d0f021e8c045901d02be3c3c2728579221f115c7ff44079dbe44246f884071ca1442e362851c90e7213c439480b8dea18520f2c1e5017d101e20385851dbe0f1c788911b0132202c887811f01ee075a405c09922163c42203c3e31dbe3c44203811f101637c4883c0970876441a405cf111dbe447404c880b22170ff48855111878200d2405c3df101621fc3bc9110a2430a84157911f87a62e0288ecf11223735f42019119849a3eba88bc6b9046d4456032876f0f06010c04580e102be073a01ac033006944467888db5849a01b2404c1291d2d101e2038e3f101236d4884c09708760544883c2510109202672888091a8237841ff809921ff03dc884805e9bc30ff44ffc063220d202603190fe880f101c4048edf13fe378420a88138126204a404c4071012444201ac035060520261fe8465104e223c40483fd07bd41f604b843b20f944468888406a227172430a5111a22237c404b8813082944461fe910f80ca441e7d6806a8b7f169c2df47cf85ca1f7c44387cf04d1440622d84e50af21532203c4071dbe0ffc4ff8de102a2191456d49ff80ca4362203c02f220e101a409c43b02a21dc60118080880f27fc04c80971be234ac1ff8407104e2094414888f111a21fc40488130ee20f741f4804308ee12140708583099527fe8808df10876054404089ff0046100c6be510d880a2972885c0f700be1004884c3d3180209341528b76a20f019403591058efe1fec408910388020f7a880c40507a6297286cc3ff21b211923b9c7fb0ee543fe86c8406a1fb053437850d9904e3d9403550b7880a1192203c40708c93e4610a8f9080c3096c119405f80be003403050b38cfa1ba2854c5df04de08ca851c41721431b3c2834f8985ca192c7c487dca113139c3345061a142112c2268f429fc7418409d8fe2a0c3375c0978e888fc70b9440287e2a0bb1d5485187568f4b223c3d24fdb9fb604cc09f8e889fb73b240928ea2907f3f6c41f4e879d0e374c6e481271be53a1e7438123027a3a62743cebf02623a1a82bc76f1ecb223c3bb4ead87ae10da745c2c91ec921c64c8899d0e322662421c84310e220326e7c31f03ad37366e68e0d0266373a6e6c12f028e3ab25a6c6bd0e152d2e10c806d1f6a0a325a0cb4b16821c645a64dc59f6a0a223c8c38b0f22061a19fc2c907220cfa49ac9350276049409f8dcc926b24d40a381331b8924d66ec812f1d15247648e893b050224d27d8c65d0bba16c43194a67829e) (q (ReplayFast.packedGroup 6 0x2a43d687652256076486840e9880e03bc6f88f110316335466c8f0d102635f482c8f0f1ca2009c8a79157012e3b7c120820f22b60234045838104ba05bc0b881490f5e1e5c07482d300823e140f9515b8f061f0c80881f3017a0f828acc0b703e5455e8a780ef1be2204c6be84071ca2009c82c8f0f02a210ec04280810476003c3788e9702de094476f820f01161e0c3c287c3205207cc05b8040a29f03bc6f888131afa101c72890591e1e054421d8f11229e025c76f824122b2456c74b86f109d6455a8adc02702de022c3c187a50f86041c004820f03d9456621d84d509be3a5c3789157803a177c21b84591e0a100c7c991558efe0f7a8a9c7830f4a45460548106a29f054421d8081001e1bc474b816f13e5416622d9058880f101c728514d81ee017a8a0c0ef1be2052c74b80672281452e41e8504a1cb00d402b4407a1ca3c4c78884070b9245262f591459f7a44da872cf1321ca3b7c1208f10a1cb3c442e4840701de37c404b9131228a35f401190e5228f094403f50e581de37c478880650b92052c74b84d90fba43928a2cf110b92101c0778df1012e41bc898c06501de37c411d91311afa008c8a0807ea26303bc6f8823b228601940139130a287047c042807f084e003c08b812d1d2d44c60778df1047644c43ca9141010a01fc213800f022e3a5c23d80a9018a079c3b2514181de37c40a58e97227f136489ec7dd2273201c89b51319046135426c8e970296045c007807e880f03bc6f88f111e1a204c6be8407219a1e0c8129123848244862e485eaa19b009c7cc507188aa394281ec3c701320752077c0ef1ca1168e319854f07df169424283ee821b44cc78a40ef821a3c3478880ef049a44bc20c912081df04347868f1122460934077912f02be1dd47be90790ef63ea43be87c91e2209340868f0d0b4641c476f45a3849a446c0a1815f00c6335c66d8099226210743c08e9704de05e40ba8f0f2016168c78a86c7215d168e1e38639057503be788824d021a3c34897810d1e1a050c0778edf1e22091c3bd8fa90efa154c0868f0d0b4617b420e90cc8b4703bc76f8f11048e1dd47be877d0f92412c0868f0d00d2062c66a8cd90d8e40f42e385a304b644e289dc4f110fd168e047808d050e0a24016802b06ee0c2c2d183b2a273096411981d91f1d44de23d83e0a26b0e6c8758040a07b043478691231e221b1c78a9133114a018c41140efa24604347868f11028603ba2e0c6fd0ea903be786824d207a09bc20e877b1f521df42a991250b8217c404c8cd719b61b143638f15078e18e43aa81d505761bfc077900a8b831dec7d4824d207a107489285c11af944962ab91250a0d1706126877d0ec6154c89a8f050be211642e3826f0d8a1b1c78a83c70c721d64316869b0b4a08542e051358ef240a47c8513389aa135c43f8f0ea26344cc8988e96a26705e478784d70fb944c626c87dca25f050c038512d8f2e227a895c4d9225302a408551278b4e0faa40cc8731031449636385871e29448e7888db51e261724890c77d0aa609342f5507b813241ea88ec14300d544460308f809ed70eec8884f55a0d635f2086ce511ed6057c7aa810d082e114c78781790f023a5a7b5ce511ed6043288dc15f02fa05dc7878e972183137c3c050799afa3f06013808a9f63091c0364b4b88b20fd24fbc0f7039d04360868e509007200c369410d9eaa01b4086815f080e3d543be83ab8eea1f247be9070821b160c7aa845f1eaa01b45a58f55080e3ec43be904b021a0a241cd8ffc821b1dd47bc8f111eaa101c1d58f0f13ee3c4c13d806904b6425c0868fc11d2d0436196900f09be022c001810c9f8301a4203827b04b63c447aa83ab1e1e27dc78985df1f621bc400d90c096973d54203827b1f6201a46be809d03a60e6c5a549f7a0f201b21d5cf550756117e88e878287573c447d88f55080e117c78988051e2a14944fb818b19aa33647e0808d011e00b4015806d0efa412c144837707560b943d9812902e53f062bc84e51e223ec47aa840708be3c4c22d85510a9a446c13d806904b6177c84b8e8b0de2003c00a806d0eea3e1c7e0445f89ca15e42e4845f0aa21bcc80e886f223b3d94036445f884641b4818845f0f05446e13d8069013a01b40e9877d0eea0e6c8258f7d051241b413285511e260e3437e90f693ef101c7aa80710efa1dd43e48f7d13ee43fe0af907181163ffe0028f8e93ef160c7ff8e9709d63ec43788f11080e3d54038877d10e61dd47be8f8713ee003c00a80af023241c478790791e260ce400d904b04f6335c66d911b04b609d41448303073643fa88dc5df00d2430287fc0f503a1430612c8232a0f31dd47be877d10e6018c2e48265203a023c29987dca0e315e4836854d0aa21bcc80e8f130bbe3f067e08485005e3e041f483ef04b60ff42d28ffd01ee01747f6862ca0db116c22b8f131e0a41961328f809fff3d5403887751ef23df47ff8f0f20c305bc43d903f8006022a7ffc4071eaa3ec42bc84e501fe3c44038877d10e61dd413d806900c602a47ff8f0508ae15443798e8b203a3c4c2ef8259046a188455c501d8b92099430a49f7880e3d5413d8fb100d2027412c89f6a01f057c07f816f1d163c3c2bc84e508b61542805c21b043a0c0a7e0c4931e093ec608f8f5500e23ec47288fc1023e3d5403887751ef2) (ReplayFast.packedGroup 6 0x3d408f8df100e21dd43bc8f791f76441472886e9226e3c32882cf051be203d408f910500e146267dd9102a30f12142655185a016015a8c1c6df0cd145d623d83dca26b35f489a81511e1a052c03d811f1ca209548ba51359afa37c407a811f226a01c28c0c7590eae1c3e359870ea2ff0e4c35f870ea24f1134893517d8b1e16ba8bdc72d0dd545e6211842f0c0545de2e986370c0503d603d823b01ea10f48bb80230126020a8bbc0f502960544786823b023e35f4728917588f601ec2ec8e9701521364033802721a245d48a18edea2eb176421e809704da020c0089173046d45be3c980c4a19b1154866515b8f5210828a1c219081e01143bf83dc87e303dc02b42b789be208c3d6810681eb39446f8823b023e01ec66b8cdb01ea174c11f8edf215218dc137801b002e00440f081df046a450c04c82b7057208741dd81ad078e06f4181805901be0fc4316862b08b61f6a07acdf1023e08fc76f80f50132450a07acdf1047e3b7c11d915b1e264594782803700f6176408f8cd719b645bc0078011046608dc135826d22ea3c340ad913708f6043c4068fa901ea45e414a900b03aa45dc2ab8f0f1ef7135c28240f581ea3dea8bcc41300bd45de24e80de83cf03140f3875aa2eb10e40a691738fae193c32e86b922e3167c303516f9be23c4c8b28f05006e40048b6c3df023e20448b5c8a500d51ba61ea811f00f6053474b80a910f61ba2800c3fd2001459622a802f20b3100482c515f9f0e201a8adc11f228735f489ec06b226b1de4899cfbb20d541c624b80dea0b30f7c2d388071f0e0faa7d1c38f0fad280608884f309ea3e8c11b49f78cfe1baa374cf0f09ca115c7d245dd808a0fac7c3876c80c30764030407b80f63942077c76513e901ee03d84551e2603bc6f886e90bba3c3420c8f11080e3b7c12091488dd3394403d85dd1e1a1064788914900f6115478985df01de37c40a58e97023e17747868f11047628041208ede8bbb01ec22080ef1be2335c66d843b02a227dc8388f1320b206dc728844f08a63c1478783d509ca40c428d84370cfe177485a86e908de449637e854aa0b301ec8388f1301de37c40a8843b0882020400985df086e139478784531ca127de03d80ef1be2394422a84531e264164787407b80f639424fac0a9025a041a03dc07b02be03bc6f889f713ea024c6be8b791f81282e808913693eb01ec4fb815f01de37c450589f51afa008c03f823b04a23b7c89b880f224a44c63e48ffea24b01ec0af880720273df404549f5807a404c11d82511dbe3f04107915b044627d2809c027010a01fc21480110466096c0488b79a02644da505c07b13ee282c0af80ef1be21d945bc4b858f521e1c0454b79823e052c8a88e969417136426b8e9702f23c3a4fbc07b02be03bc6f88f111e1a204c0a88d7d004e282c04b808b1dbe1e0c3c28241041e27da505c43b004e021411d82511dbe083c04587830f0a27de3e19011205207cc1f080bb008104363c1808a80f701ec72840e985ee088203dc0ef1be23c44074810d00f6450c11d9137101e154c4318f1513ee17c478849f789fe0f4c2c38a6290ff1a0c24148638d8e17c203dc0e9021a04b474b887f00f6109c08b801b01de37c421480790466096c43180931af9218e013808d08db1e0c0b8d01120d5043607480ef1be221fc03d8f11021a10740b88d7d012644dc4068fa9224a27da0b8cf11083a459423d8429084e13e40b8807908da2ac474b81170166120c3418ab682e305c45034407812e09448b3801100fd04360328f1101d2101c0778df110c635f40499131226e203c4038553021a1f72431c0e910fe019403d8429084e101c013915f1d2e045c00d913d0852109c21184f901de37c478884d722663c3c78a86ed0d8e2bc45058079046615f4431487f80f610a421380e909f2101c0778df11e22047c0a5807d1d2e1364054847b226a45943b2912b10f60cb4787823710fe078478a86ed0d8e2e141e18b78a2d33eec89b516588f6179c8acc5092283210c89b5135a28203a2500c0a909b209bc11a832d02161d96867913688db009c862410da26a043216bc6c71e2905c627c847b14021a0c24186630b4101ee7288f1101d2101c0778df119aa3364032807b1afa008c0498081023e052c23d8e9709b202a489b8807101a3de43ee87931f5244ac43d81070b96173406291250a120df478782d70d8e0ccc78a87e90dfa1fec2a7848508d901ee03284070bbe3c4407480ef1be2009c0b880110026459423d83e1101e201c406881120961f243ee8fa90ee601ec8b38edf041e01040708765048245623b2d1250a12179c3b2516784a242a203dc0270bbe047c0a5807b218a3a5a7c2c20f1f0905c60778df102e2020404b8edf041e009c074913710221dcc7c2c40f008905c60138065080e177c78880e901de37c408f814b1d2e1364862823b00ea094476f820f226e3e14408825b02e13e5622d8f94a2cb135426b843708b63c3a8b1c08d22c31e2482582868ecb1d940e8515f89b201943ef88230f0605c48aec25b0119455e7bb8090a29f00dc01051358d8e17b2875c49307e5431605484d900ca434412d808d0f061e94005912b03b24312868c233046a0764196875f0f4e042a7c2c027011a1e0c3c48785212a412c8149125226a0a123d7c39b21d51d961cd828c82e3)))) (q (q (ReplayFast.packedGroup 6 0x1c26f8c795108d280e2ba851a911f15747bd449b893611d241dc215008d11ae0b182d389be041a0f2c5c9111d03ae0f2875a811337c41698f0d00f63af409e806b0ef63ea43dd8775103a3df40448cd519b203ac41d8f0507aa11aa41dcdf105a63c34245c401231903ae03d8ebd027a01ac3bc8fbb0826440c782408980f63af46f88d7d004e0b4c786813d00d61dd47be91f91e1e1dec3dd87792052022407590c91e0a0f548f240eb80f63af401383fd201d022603d8ebd1be235f401382d31e1a04f403587751efa47e4787877920523de404d8cd519b23a5c0ac84d902c247c408488ab020e41e40448f05065a02b422a825b06f6124c7898a03091a20ec07583fd214903ae021804501d607dc3f1446b806e21e4787845302d2157426b91f90a6e14e404781a103461414016802b07060c3423587e31076122a8f2c457092621e400a807b1d7a37c46be802723f23c3c27882d31e1a04f40ae811701ca057c0d090790aae15a422a854b1e2a1bf478950a5a14a21e28d3c4d902c22e1408350c980f635f475e8df105a63c34017813d00d61de48148409201d0b4e03d82d31be204d475e42d39be20b4c86491e500f63af403587751ef23df421c8f0507aa335c66d91a7004a000c01388791afa3c3c229816910f6023c74b825b09d6468c78982651dbe17641298233046a00440ef833923ce125c2ce83f8a3cf402c18180fb00b9468e1ea91a2a34f10e41ea807b1d7a469c8fc8f0f08ae15d4249854d23ce48060af808aa3ff47e40d08f898f761e1a169cdf100f63af409a82d29eab039c0cf8305017d0b4e8648f0507aa37c48f28f111eaa009443c8f0f00f63af4035877508a605a47be808f005600b40028df100f63af466a8cd900d61de47dd83e108fa11e43bd87bb0efa1f242a9824d03e202ec169819f0bd60dd42e585cd1f1147f601d83029eab01ec75e904300f63af43ba8f7d23f23c3c3bc8fbb07aa21e401b8f54a3f3114c8fc501782c2405c04551fb815203028fcc169011547b607282150081432603d8ebd1be247b48fc9043089e00bc8fd807b1d7a47c474b84eb08721dd47be808b02d23c3c2ba90c8a3f701ec75e8811114a410a8fcc11f23e547de2478474a3eb04d48f9c40113fd47c6017844f02c2048c8f7c08b1efe01aa8f6cdf11e2247ae2009118a3cb47946f851e98ba63e528f2c07b1d7a479482151e78882115421b85d31e2547961fe8faca3c7009c02151e18bbe3e52807c0e5008501ee03d900f1e1903d6119823703fa02d61c7827880f7478407a80b500f610f48d2840f1af9140e2ad8502a3b710f48ed51e19ca201ec07a80b523b23b7c21e91a51afa083c013804523bf1dbc8eed01122e9469601180930101403e72880b5102635f4207807b01ea476476f8219087a009c8d280451e0a1db47be900f23b7095404351a5816a204c6be8027234a40d402251a587aa01ec07a80b523b23b7c4098d7d004e10f486691a72349476621e809704ae02128ebd0d30f4d45a622c84571e263c3c1329058a01f004400780f5089e00bc7c0808b234e096c132815f022e3c4c74b900f21091e060b78780a26b117c7c040b5a33203dc05a511b84d608ca82cc45302de023a05acdf1016a3c3456ec14300d6079e8b48778816b39446f880b51dbe03d403d8439047e08447b9806d000a1dd43bc8f7d1f76160c8d390c8816b466482c809900be08746f8806301ea01ec16c91351e1a050c89b847b100e20344088793114a44bc11d85d92236108c05a8f05006e01641fb8011215208cc7ae8fb90cc619442418adc816b10040178a7b157e02d40f3511b80f617648cc90590132017c07a8cd719b6446c02c8011046608dc1368299052a402c30281cd02ea475635c833ea26b466482c80f519ae336c04c805f043a160c0e781d707760f1c80580db09a2132c33c9002a237466482c809900be08746f880f500f6335c66d8025006e00d478283bb236e073478991352235474e2c181cea3a3161428f43e7889a169c1f35059a332104c82c51cf847e3eba8e6c5d70baa19a282ccdf120b23b7c78291cb847e472680a9102a0b346642099058a37b1a1416f505987fa37c48de83df102222944038f871e1a394403d8f05089e00bc82c83eb1e26169489786370ba644d42118fb2a37b466472884132379471e054812910f544d631b85d3047644d4302867d215247160f0859ea387057c37851c18c761b8c30251bd81320ff407a807b1e0a113c01780f70b06073c0eb815f07760f1c8de905922063c4c40385d30c6e3df47c38091237f0fac12d85a50c5946f6017844f00f610e407a842d085e147c28d86dd08ee0f744038f7d1f0e02441f5825b0b4a169c789863708b61c2c31551bb8d02181a8dcc7a30cd2175c21b51b7889a41628dac4f5067a046a8d9ce512363009c8d7c40f232d46b61298602a35743348d4d0350081469e27284eb1e1e3a5c8c5c453231546667288d7d081e46646be51a59e26468e2e99088a34313a427587d6a33f17641298232a33b465c0028f72a33708ec0365199804e465e10a9195a0d61dfc0225193847e01b28c8c4f30cd13ab637286dd0f463ab433445dd889a169c2ee518f825245428c6c14308f6229a8c5c16f011544d611d85d90c0503d603d913501ea441621e802301261ba612a808281eb) (ReplayFast.packedGroup 6 0x3df43e94e9780f63af416b81211d2e04e478684eb011246cc6be811f0046020472880951dbe021c0d283d522d2099411790891e2548662298169011d484e00291f8909f0f544274f059efa1d82501c01500b9218e2788186834b3c147288089236635f401182d7023e01ec75e81210272218c74b8f0d0f061e1c21d84eb20221eec04080951dbe0f8423b8a030172146c78785570b0205a40d24863a36635f404482d7023e008c03d8ebd02723c3421d8081012a3b7c0908e97005e47e44318f0ea2d346cc6be808905ae047c011807b1d7a04e4786843b0102025476f81211d2e13ac043822d04b609948428f12a14b10ec8b441a5a14a06928ccc78b104545a609c8f0ca1ab3df49174f8587be203c40887c90ee607b400280449eab1b143034cdb8d721f5a374c43d0dd133667ce81ec99af005c1194cd58b1e19a23dec4ef24311d86017844f01151cae8148f8488430bf40c342d785ae0ff4044807b1d7a3944210842308763c3423d8cd51e1e114c0b4888f0aba135c90d883d004a00bc40e8f050b1b14dc24283f48843394416b83fd233201ec75e87611e0a00dc2c68edf19aa3c3c229816908423c3423d888f0aba135c41e8f7d103a023c29b8265090a2d2c789442181124664011858d1dbe108474b814f010e08ec27583d505ae335c66d872b08ee11fc24087bd011e0994789884f88b243523dec78320220f82395c07b1d7a146c29085570b02213c3628f150f7a0eb48258821051a16f43954cd58ec23c148369198884301ec75e9199006e019416b83fd19aa3364054816120da3c3c229923109be1e9c7bc87a90f4a108486987b50f0e212c7aa916920b247e41fa826504ba098401584850fc614dc29d88a30ac61ab437c520d84ca023a431c4f1089e00bc044808d1e22022c12d8f1302be177c7ca801d003e045c03a8232909f01ec4318ebc8ec3100416b458d81123e648cc42d78b1a466416b8f05011201ec75e843b1e1a13844278f0e8b1b394416b8f05233201ec75e87610b1a3c342708f0f20db00dc1ea841310f13e66011920c8b1b0b5c78283d501124664011807b1d7a053c2758081012a3b7c2c68f0f08a605a47cc808f04ca3c4c22c90869f33466404480230102025476f807b20da3af22c6d1990112008c0a78081012a3b7c04384eb05ae3c141ea858d086e280c1ee88071efa177c789845504ca023c0af92129e2311547cc4761a3320b5c782803707aa01ec75e8e97082621e478792310ec21e9a16bc2d71ca1138e21d814f0101138623d91751086223a16bd199011200bc22784e3012a3b7c2708423084e10ec21e8f0d1e2211ec8ba8807101a3df47c38fa9011602341f4815f04ca121416b8f1289c3466404484e3012a3b7c227802f09c201ec75e922b24863c3423d91752436201c4068f0f1efa3e1c7d484f1011602341f4815f04b609942428f130bbe0b5c21b8f11003e09541195243a332022427180951dbe00bc270807b1d7a053c27592431e1e05a48fc906d8f061e1c80887bb07ba11dc8365243a48613842758089029e00bc2719199012a3b7c915844f248a1bc40af808b0f0640441ee8a0388ee280a922c4eb0112053c66b8cdb003a02cc21b85db0aea48da921c0892332138c04a8edf005e3c4c920c2651f021e1440b9126a457022403d8ebd085a1634787816923f21e0c3c390110f7645d41ee8f0d08ee053c836c51b10c7155c2c090a503451636216808920da1e0c808917507ba3c3423b814f1405138e227802f0112138c2118427087610f47868f1108f645d4403880d1efa3e1c7d483e9090a1634789920105ad20d636385690a150b5e03d8ebd111e3c3c2a685550aae1bf416b850a8b1b01ec75e808909c610ec786847b22ea20347d4888f1e1e00bc22788071f0e0fa42428f7d087a3c442148427084613848cc8023106a15340af809104ca3b7c128858d00fd20d603d8ebd08f645d44068fa9111e3c3c2ab850b0d8e15ec78a458d82be043c048825b0469138e227802f09c202248cc802300f63af40408083029e08ec786847b22ea203c403880d0aa63df47c38fa907d2223c2428f0f09e2138c2c68f130116057c2aa82550dfa3c444318f148b1b48ac8328ede89c70224041906d04a23b7a270ce511d2e01ec75e8cd519b20584227802f0152043404587830f0a1e9480888172462041408383eb07d21384271858d07ba11f442487fb106a1fa424482e3066548fe2c983faa47b124c2d783faa477154c8905239901a20443c98773246b48d406051df8052100c8ef52378a3e146c33f86b50cd148d60018042a4671394249857507f618942a55231815211aa1c9c6bf07261c22917c15f1f8148b62079228a457482c0445229804e477e8ef900ea44f40441ef5225812a488e12b8082a44305a42ae91fea43b00a4204921ca43f3ea4210521da01e1db47c39126a437223c8fc878b108d48662f18436a42f21cc3c45017804e405a90ac027201e1dbc3b687a51efa405a909c22f023148460b08fc0a41f0944043520d812a482e1288082821b019c017816100160432044c0891ca148262ba8518a40f10e43015205847e01ac3be87c91f1d480e452807081e703ec0798302a177139421c85750a36147c240847f0dba473485d51e78cfa166a8f2c4e51f49432622887dca14b0eb478a50799f5a)) (q (ReplayFast.packedGroup 6 0x4dc7a48e83267e146c27284eb1ea6060475981630ac22a62190c321200a0f3299fc14f268e3aca6f0ca63008e1b9437086810cfa19d499f8ac380a24b3c5618e1b012a1912561cf1b04923a0c78d814100e23d944138f49151311245674a638dca1b8433f867514c62a2408f851302a2386c6f084d29513298c37286e11e3619fc54481410256386c75984eb0b064a3a544c6e50dc23c6c16a86810cfa2b0a531c6e50dc23c6c340867d1dba2a2409b8a6315853c0e15383ce95131b9437093430d0219f4362851315112f0e0b0810495133b7478d82d515122f0c124823d1c363c0c0a780951d663d246d68e83268f103490a4bc3823e3c6c1b887f70efa01ac70d807515022d4c0729019012a36b2544cf1b05aa3b74544819d17854d0e340867d148e298e37086e505aa3c6a023c6e50dc21a0433f867d0cea298c023933f9e360b545234a79889e0fa2023cf1b008e36b40298a791c36050470d8f491d06112403593399eca209c567c40b08c929e678d8813012a3b7478183cf026e0e8c99f8a79157a02ec56740479e36011c3b790291eca1e3c3d288292672443470d9343268e053c7599349815243729a3cf1b268b0b5453a53438876047c0958eb309d6146c7418f490aae10349a0c44908c54ce60728edd1d06160c9a0928f26714d0627284eb1ea63acc095933b815221ea023c209008e4cec0728edd0b06134a99fc51309a54cee1fe8045004e3a0a531c6e50dc2298c99d533d82de3f0299dcdad01c2011c8148829081e3d2497a8e82808f08242078046a673386c886c1411e6b09240384a638dca1b8478d867d01ee3b747a48055009e04dc79a906d1ea615845318513140d3cd68868f34a66f10ec0a88084a66b19b434e53338a864c261cc870c8d171a2c18a80cb0f2d49161ad8361069e2e9a556caad16c62aac1a08aae96c72ab41a2834b16a52d46013924500892ab65568b5106ae2d8a983d309260d2da69998b7316be0d045b45333a6662d8c1a68b52a6670d1c1ac8b50a6633a2c317532f9d1618ca996c40d00854cae224808ca653102c2078c40a64f49c461b532584ea09dc181532384222d0a984c24726114c864128464a0c33de47be845320c14c7e7b2931d904e119298dc40b07bd4c6631a926ea62f1f143d3531587be3e740f95311a0964c42989c2d5042207ca988c211050d4c3e20589fea61b1a6434984cc81b30364010530b8b520fea984c23f04923b82983c241047a37d23d1c7a30dc2120428e5305872a0e44842530389021e8a980c52b10d94bfe44c8852a5fb084459b52fb805e113c04852f988164bde20784011b0d4bd62248464a5e740bc2325225a44a1192967d2cf18014bc621a84270c6a17fa977c41307ed4bb62218464a5d7112472052e9886a10b4973c6970d2a18a2972c02700894b8e21a8427010e004411b52e1825e01c296fc411004e49c26e2cdc500d94b760a088a6a5b74b4c095807aa4ef103493b52d9815204ac96952d785123c347c04bdb98462f6c1a68bc8a5ab102c60052d3a0b24b467bb887aa59f30842de8b42a59b003c00680dea597112c73d52c98b92111c3ee52c7804e404e8098774a58b057c2a652c3a07e041a960c0230126016295fc143223a3eac28251dda3ba209a95ec4932249148e1e380f70a454aee3bc8f651f76209c1ee846308ee155c28e43eb805e0faa291c09903ad147628e84270a4548560909214a573048c12380708c13008c30452b78dea14e295ac00f0101415682a807087d300bc1f452b389e205e42a652b18d9e14224fac4d913e94abe12a92ad8bb208da955c8430a114aa63fc8846a54f1eb442352a587ba210c282525d88a24972951d02d08cd461604c9184a5431df4036529f803608da912d02f07b9405e0728121015203043c68f7d1ef2405a117c00d002a13ac0a78437023608bc0434609887a4892300c6010852182294ec61d2537080c2d7529983fa088242dc7a110b54a5e065819301d91ad635a86b7086d4a560d88186a5270e0c37c529187fe118a947c43b02a2146a946c3870fad4a2e0e283cca51300dc1fa84ad00b14a1e39783970c422c8a942c71725070de41d952818c361c3293fc377076549f6087833ea4f71c84187869d24f33fac1d95277a0d641bc7dd9275883249ce4148464a4e311242329169011949be2e98604a4db1acc38550af89ae42ba8ccc06502de137c8cc808aa4d7025c042526989ca116c21b526788b6421a932c44708c9498e8b48f80a4c315642304f698dfa3da292fc56508c13af62c08ebc9ef715647bd52478296491a92ec51b0a461354362925b8fba21842f6503b885e40ec2a5925987321c2292bc14d24ab13ac28d52538aee4492928c47f09024732927d24d205a4292926c13d00d5492e7878462a49305448ec40f989d6046a078c0f901e20c0a923c179039d449622d9124a48b404c3b6524382f2074a917c3c703ad48ae1e382bca367404c41251698f1620ba086c0a9021942962b384629eeb1f2c4354f139f22221c787c773105d3b7e37e854e9d7b1b8c28c4e97902e20a2728c4651afb40b403542d79eea01b215bd02d00d9069626c87de811302a415b407b80f63af404482d7214a02248d98d7d00460b5c08f80870102394404a8edf0476069403d8ebd042241b4787845302d23a5c143808f1e1b) (q (ReplayFast.packedGroup 6 0x3fd61ef8f7ba05e499268fc5d90c09346e20592649a2f135c29b4d0b8ab64ada678c6850b31338611d90a890f30f5443c4ccd9fea18a2634c1770776074a3cacd0b0f2a31a42248acf104e3d948868ce0995f102c9f24c998aca119a623c44908162e169d6846490130f74404806a8f73434c3dc47959a16112416282c10f2a047c6238ccd1a2e053c0a88c99195e05845c28104999b311c3ca811f00ca0b14161940a988f009c623802f19e21e5408f8d0b1a3e1edc6668d1708f6466c869906d10823dec68d4ccd804e311c0178cf1023e44546668d0b029e05446708c99195e0e8c0b081a30ac241b468d4d1f8f2a047c16282c10f1e1e948cd8d17029e054464c8bc3195d1e5668584491a3e50340138c470046021c03f843b0126345c6578139273e466c3ca882ea81b342c68f844900ca0b14161875b100e2094a068c470046021c21d91371a2d50362068464a22b342c68f9115004e311c04a8023010601fc21d811f1a2e466c3c9880d2635445668f8065058a0b0c88a8c47012a008c041807f0876047c68b940b8eb61e348cdc2c5057e11ec062511580ca445416282c30eb61d7c3c687a7233544562248065058a0b0c206875b00161db4412900f1d6632bc2ab80972229466e160811f233632bc0a8814b2815466e16282bf20a7039405f4d1f84760b0c15f93c51a3e3334128919b18d1347ea0682551a3e08ec6709053188e0b0416182bf03e21f1c84c94110d9e345c4098caf074604dc1b454118f8a21942f8505380ca0b14161802720a61d6c3e0505385860afc829540d98d208eca0692a0a81f0b0c15f81eaa81b08ec3e482c31f1d502e64c912b1a2d5026014932ca3bb4774852520989ca4822270c13909c13c562ae84d7257d396e72d8f14a48300bc9205407a00e44ba72dc40b1cb55016079805ca807169c42e4e5b9cb65006913882725e94ffe13292d2a7fb115c21b53fb87fe0f7a9fcc02304a2025403f53f7a5e645d29fad36d08c54fce0139114a7e310e428d5261888a4982903c5d9240d4fbe01391f8a7db135c28353eb881e4fa285cc3d721714fa61238faea46b103c10c9194a3db009c8f65231824248c2543c0bd150d41262b3840d08f6039409c90490ee61e5491a51fb824247ea9f3c5430e154f962b08468a67f14142228fa9267d4f8e2ec8232a7c3114c2c653df842a4e1292ac43b24a9336666c83dea7bb08ec11953db88924292864c4d7219147fe20291268c6305a48ff462b8c6210bc31553d9828605046bf53d7892a1532743c6ab0da524d649a8e86a7ab14b443653d38d0e0b6a9e8c31526694f3e06d81889fa7032c1868fd324fd0b7634082dc8cdf1c94184c66f06114f361cb870ca7971c5c9e4c6a70df546160bd817d23094b1e22492c700d5042e004810aa78f20c4441538d88aa4e329e2cf7103e149ee335927aa78715e40e850c7a18e14829e0c6b10df54efe18c8fca805700ac0168796a77b0e2c1e6431d863a19ec16e53bb889e46fa9dcd0990ef54ede3438fe0917f22fc010502b86461cdc81553b3a7660a229dac28d27673ed403853b1840609e2380c70102fa15429d7c2b708cd3c360478f0d05114eb64138f6523254bbe01b92eea4c7498c4434287850e0c2c14453ab847a0fb29d4c14f010d4e76370939ca74f3a2c2a753a5892e16ac1815363847a4d8a8b0d0cd04ca4582990cf7d26414cf6229933ca747083c9c253a18cd242d41ec9268a73f159c233539d8db619a29cdc20f00890c6e18d82d8a1d7115c875538da71a02329ccc4932159453604c914ca72f00bc8935395885208da879d0f30a0d4e4e2198020a72300ac0b2808aa71f009c807538d8f1221cc30a538b806e0fda9c4c58f0b594e1e070855703a94e1620880458892009c0225383904e119a022c4651e1e01122eec029081217729c0c43b029e1dc29bfc003020d4df60578175022d4dee18c82d8a6f304fc6ea4fab9f5601c29bbd2a32239185e2d286f30c2d4dd62ac844508cd4dce2239371a2ea40bc92f536f82d22d429b6d227104d4dae223846687d3113c1f45369913e1bea9b3c40b26cb4bcc98d51bf805e3df47c391bf011945ce128843d0bb2020c0088233046e09b48b9536387460a329b0c4d9024e041a850c13f0aba135c850535f881a0f722c6c4d7103a3df42ae91f902d200942c643e99f0e3df401783e901164d7624292c49013047c404535b853a03c40ea516b8a0e45ac423535989e212640598474a01b4034035535789ca3af621c8ebc90db033c43653558d4e1bda184c3090d394d4e9828186a3fb00e48fe5255829e49529a8c04f064a4d3c17e8226a69f013c19280fca69b41843ba531f88864c7a939c0270892010c8149272a6970b5411e8aaaa15b139422b854a855b0ab48565347825e4182925c0270892492c0215343911a132299fc82b08c54b2e2ef908987aa4222802c135026e37d26f0c02708924d1a561c12300d5298e22792ca808f1b9433e86e10cea011c5318de11b5a2b0c9a14de19bc2298c37286e11e92155c0708e831e37009c224932d205220a4759c40d08c5378653186e50dc219fc6f08dad1d66386c78d824901c23a0c7a4802700da4cfc3bc4eb39b5a03848028edd251e3a0c7a484e509d6009c2248f531d6605bc9a3cfc10f0a4cfe814932ca00b10ec6d68f1b0316) (ReplayFast.packedGroup 6 0x26407b821d1e4a116401b906d07ea0fdc02c8f45092e003c3c08f671d560eec0bb81d521fa01ec16c84a11e7e0b5423d8bbea74b480c1049507049a01ec9d288650f8a54a616a81f2a74b544c03d5203aa0e44641fe92f72a4e45346cd911faa0e093403d90558d920b5a01fc24d25ee541c03d803f1e961b242f8886b2a3a480a01fd11f2a0e01ec97b9119049a00fc1fe85e50b9254a482a80f70c7a0f4c02f85eb054208744358bef114a01c41ab835f17920b7461150558b9201ec82a8d9a818f20343c980c681d7525c3be403f881a4e94737802700da1df43ba87790f92434c03d80632a3a0b540f981f1007e0024075511f849a4bdc2f2863d223d54a604c806d1b3248ee91d877caa4f103c88c5525802e004402c552381e2075aa90c03707f112768fe849d07f5547e2e485e8aa3b050403d551b8aae4d02a8cc6c914dd360626b8d80aa2f172482a5515a9320f7a24ac49502f6153a82ac6c902824152a89c6c90be1415e036905723c54bde126911925ee0ff404c83c70816161c07b81d7023e01c43be87c901ee026402f820929be07caa88c6930d2a1d5aa87c449056d4bdea83911925ee18e42078d992a1b09349d252f7a2320ff42c392f7078e103c6208c43049a4e946cc87550d8a0b5e16b85f0a74b172486b475588b21d643aa86a10dfe47f41fa93a507ed542e8fe8878aa131724837550788164462897c477244920267b29011101143a61ea90890c5e49a427490e883cf079c89755058a323fee2408ffaaa07048c0b1947c8feb1b1c3fa55018a32147c23b811f201153fe346868f0c2153f623d8da0a9f7048c6be53ed8aba4fb2a7cc14d28d54ac623d84d72561177610c85dca9ef448443588a51f6153d612391c89dbf15ec76f54f388023c8a2e8c5d109ba1f72a78c2030b654b3624a92cca5ff1bec97f856ea9bb111ca6e54efa22a3baaa76c443026a4362a75c12921b153a62b58468a9cf0b241659084a9cb4ce4036531fa63e01b2a71c04f09a503be26c80ee90fb15e4272887ca9c348ec40754df85aa01ea953d4d5254e27d2a6ec5c90c25536e3278fa2a9b31564a6bd1751086535626c847b025a1412a69c80722e953461e98a68a99f111c6d354cd8d321a542a754b7848a52daa65c2410d9e5262a64d0112205531e3ef886ea98b169c2e154c38aca11a2a60c6cf0266141aa5fc44526c952f61c483caa9770f4c51954b98d261342a5bc6cf0be152be12580e505aa04dca578f9ea69304940729348a96b3ef42f754b3874a3b42a45c6c50a39436e86d948aa9631e9491854af801202fa871c16321c648c291cc0e522ea11ec09c9238a95b0e3438654ab888e4772a54c3df1f7620a482053a18db61b849d054a7a6da11a2a52c5ab07f548ce2229366a24b0f54919448f891e4492a51c6e10a313dee7bd9174a937019ca4d54a18ab235a2a4fc2450d9e52762e485eca46748cc934417182e2209aa4dc4d92591526640794978aa617c2044c067011145be0578020890f203416a80a922dd034682d8211115d00c6053803101c6121c068549581a60c0a1f6c24507d9522e0b1948aa92750fc8368e12a4eb0f7c1208fbb24ea3efaa48c5c91f7d523e108885ca91b151c3a9548b824a3752a44c2d506d1521e17e8220a8c7102ca31515182424542a42c40119cd520e2aa84ad0aa1496e2e4925a8ff31fe44355475a8ea17c2a40c009018951fe06980af0de14ea621d93a8a8fb0eb42b181a2a297135c2ae813908f6452aa3dc14f09d61482a3cd1231eea07b2a3bc5530bdd14de0b184df0a6d456e03384df22b648c2a3ac28d28e740943ea54718fce1d72447c139111d51be37a8bf6911f11ec447546d829e51ae2758118a8d31604981543b80ce50eaa33c2410bd551961c583c8a8c710046fb483f827e1574850883f1ba9504621d9410a607147c981851ca8c304ec0d1545f874e068aa2ec4151351516e1ea84151171516621384350c09515e0a181411d7d515623d92a4a0134024038545389b2135c6ac5451a2ea433c4fa544f888e110c6c7544d8ab215946d45407a80e45d215bc2b708c9512e6b785651acd46b62ec91aca893150c2a384cca88f15642b28edaa88b1a5c1fd51b9887246e2a21c4390bfe10d428c54138846504aa20c44708c150fe9b693e4a87b35549188d94a877137c3ee5439888e110c795543789b2135c7525435859a0b2408d4f4f8ac215ac7a753b980e24ee41b4519189ea46427d1c2371f4608caa18cf65286150ce21384350c0d50c64139374a85f346ca16c82728573d9488652a3a54601aaa14c423085e181aa13c64f0cba167aa12c69901b60c0aa11c3bd056950862ec91c5046d507e094810490171144405541d8cfa167aa0dc6f514e15066443936f87fe4db2817c3df205e49828ccc45323310436227810ca34f049c8d34a01886a28027e9c1911fa54916229936e845f10ec1174b63a48a2d8a3c0c4df0f014a262099288a82f093486b523d88ae48f2919c45724651c062bf8700a5c3093c970528b862e4a2a94ac39525294f2e1bc93ca87d7113c1f553c186fe4f02985c459261547de27691f6a27705e489d512b825a44aaa0ac68105b5504e2178604a82313ac844540d8802449aa05c0d3030d4eb622b83d523c94e7e275814d0a3d4ade1c48278a33711249b351158816))))) (q (q (q (ReplayFast.packedGroup 6 0x314c6498a43829e29da483c90718e2327461d89fd0aae039478d4907948a10142218907197e327463890a5105e0b24166878b0f5a40fc3b08c9302be4272483c57513f901360268cd105e20b9c1e88c9d058e293452182f105ce01341e889fd193a241c2ba8cbf19a2198432a82c719621bac1d386cb1771241e0518c3b193a0bc417382f5058e33142c48a51029e03f4649818301ca241a528ccc5193a0bc417a82c714ee324c0c1816302422a4a521c04d19a20bc417383d1193a0b1c5268a7f14ea013417882e707a2327416582c7059a027c0118a4300422ebc01b8a509487290c6684a7f85e20b9c02683d113fa155c64e82c707fa29fc024805107aa25944688cb30322110c23188251efa1d846384a7f809a334417882e707a232741638a4d947e290e1d38cb0809b290c02680a0920f058c53f404d809a331452189fd193a241c5268a751506416c0118c5320861dec7d48581111e32fa541ccc5193a0bc417a82c7006e31c40c38cb302d20ffc5824a75858e0f544b38a5187fe32ca526c2c7009225a423d8a4c920f013452189fd08ee241c526c581197d241e64e8907023e049c5268c92920f331464e82f105960bd416382cd18e2027c0c381692436008c48380250041293617882f505920b340c38114809b15ec4fe40498092013482d4a4393fa160465f86550cce120c163847b148527f617882e7079227f250ac6731d0d27f66588c9d13fa314c53a82c9058e04ec4fd8a15149628fc52888b706920d342b585670ac201c452b8cd1197e33143be86e30a2e14342a98cc9293a499c6674a1593fa314c64e813b14ea28542b08195198a410c3ba8c711efa4b1c3b08c3b148b41b46594a1585920b1c5268341148927f665882f105ce0f2453a8c9d05920b1c4fe8cbf0ace2934522834114a127f653a82f105ce0f246588c9d026e27ec0a782f5058e0b545228a3f032a05fc50a49fb85920b1c4fd89f9068227f2540c0a9234d29de275943494eb327417382f5058e32c456085670ac232fc6628b65033606540ce8a7706820d0c56580a301fa29d403a8a8094ef32c416482c714ee2c0455d809f05e20bd45334a7785ce0bd41648355013e2b2c07e8a8300ea29da5b2ccb105e20b9c1e482c9058e2d9416a8ba696cb32745608561198a159c65f856b19a232c417882e707920b1c5b28b6b1992027c09b8abd00ea092c5a94b6b89ca0bc417383c9058e10e4371851f17720d445a98075013d2d9616a8cb0959741b4a0c8cb2958332c417882e707920b241638bc715822ecc5e7834b06922b447ab8b6a95830b241638ac117520d5c1aa8acb1eae2d92560c2c706820d141a18b571eae2b025e3ccb105e20b9c1e48c9d05920b1c5e38cd1074e2ecc5e78349069a2dac5f585fb17c92f1e16482c7178e2ecc5e7834b06920d345688b6b2ae62faa5e3c2c9058e2f1c5d4835706b20d545658bd92ae62d92abac07502b92f1e1638341068e0d141a18b5715822f1cab9c0750dc605726c0cd811afd000600092c8aae3103488c556f8b2616baab6c6850cd155ae79f855d1e8902ce24880b2aabb526c41247278d960e9c3934f759eea07c2a28c0c707b902ce0599450a88755743bc46018c761802928c5810dc610e4a2192510bfd18063718600aabf058c91884df2abd1fe609b82d504961b243fc5223887a488aa7dc029281a457c835477f8efe403aa57c24d03cd1fe6a9787f90be144b61ef880d0f2652ba42fc68105bd0e861d0912c8a6f14dc91847cb825e3cd22e1c5c30f96217a976d4fb195d214631d91ac8a6f14dc3d68850a38315ac2335127904e4992217c42f0846470274bd2ed1d2e449aa62c4052989437609b90dca05b01b4816936aaad30b540f853c582820b549e28070a1e343c489044fb89f60f6aab3d22710dd559620584011e41558e836946297970b545e5556187b210942198605283a180aaafc7a5109614e2aaecfbb07c11f1e3c987c6aab7111c2228e1497070c6c02f4b7f96fe2c7c2dc8b829d3304a474c503d81ee161c81e4ff78ca63fdaaacc3c70b0a075aa0fc0a9283d3f3e008919e9e9f00240f84c038ace3d3a55ac5691e71195e32b8fce95672ad4548852d15652ce66028c030b722ce29b0c141025235428ced36122324672aabc863023555569b08faea33b4674a8791b11b2d46766a582152339514623f8474a6c327fc9b08141280201ea9b0d1190492395a81fc161207e4d829c3d175101a3ea43c9847b28a202a4a6a815f270e0302948c4432521554e09a81411ac145b621c945922da147aaa8d1171f455136a268d9d0abe368aaa7c2530c093eae0a38fab2a9b1b2c857554ba4c23522aa4c1631c4931f663c8c7d0cd10af612982bcaa8f111c73e5545854a0a64119450b8d96142aaa1c439235954f60b48760a37f113c22d91be84e309c4a9e5541826a01c27d9c5df1f6554fe0948e88aa7b09cc181553ba7b640b49265539827604f46bf553784de4212a9ac6fd212309bc848553391321beaa98c449104e20944148f651efa40a40358fc1031a478aa97c6c9074e0dc2a96c0d301f952162059484aa57103c2008d90a74b103c6cd52f785920b2c11c5203828e04bc7514f6799ce100c6204d118abe11825dfc179221d00fe01f824d22320ff497b85e52a0e0f4c9019527274a34446cd8e710802) (ReplayFast.packedGroup 6 0x42767b288271a3541a60888236a0a318a46668b4ca0830eb472d503f84ca418a806c39b20a13ee60a591729f6f08ec68f4fa787fa463278dc4552419106e20d87869e0b18747dc47df8be6479a27dc5c9204a40443ef84fb2a3d372636386cf1cb520669cb88190899184e213842325f64d7453c444d8b4e172422686129a4718841cb87089a43003c00a805a9a2b17248cc4cdf802e004402d4cd58802501a1c7c38f046d333e6158c2f199d33461ca8278985f1c6c6174ccf8e262fd2617c721185d33261ca9424998b1c545f44beb8e261c645f54295852a0c7ca5e4b8996de2e2438b8b8a997f510c0384cb185324a62657c43d19110ab61c382ac995b04e49104ca1807655ba64ec6e323a1324e37190e099233f2c2ff4c8b8ab2135c2828fa910564dd2644c14b234931f624f84cc98eb05149584c6f84aa49ba318c0e50c6131b622d86330c5a1bf43224c6784ca0a22632c4f107aa4ff262cd4270bfd314e27881790296045c00791da989f1e947be903e989b05e487e4c4588b654d261cc08300223e8a2e0c57f0b812d8e27684ef086a116c37e86352632180c31486df19a9165610085950b612b260b0876095771d2c8014aad955a2d8c5648abb06862af2564c35506922b222eacdf3025a37222cbc5d50b2d1ac67be915c8a831ac4199453d8a8214f421b4c3788721b8c98c4ba9825e090c0384ac1829e441a52bca4b049a505c20c82b69497292c53a8a56947f052c8ec42cd89e20b241668a3e954b116c85e4a5794ae292c565840b154a221c11d825b17522b046194ba9aa1e31c45d48fb697b31034932916921992b06629939b1895295e5258acb1582295c5da8bd180da3d944138a88979f174c21c926894af2b2c62986650caa0bcc173840b14ae104c2cf822125f92b066388c4b14ff27f48c94a5794ae50648e78c5894af32c46298a4f828227fa525ca4b188a01245d98c671026024c33286610caa0b2416385a119be1bbc5278a47069a29aa525c03d081a292c8ce8c669497322c0248a4b1992025c224802714fe201c4088fbb1efa1dcc414808b265a3acc0af80e10aae07540e783c702a2295a53fc40d07bd292e2068c8b0892009c525808d0f0a40a48344231847608c2525c25b04ca292a52bcd230aca345251fc1790239288e2088fa6910f176497b486384b6539a234c27925ed0136094900d231d0126511804d05960b2451f825b0092312c132908518d50126024804d14ae31bc645824708d2209c7b280712572047c4318c6c88d329fc52b8c6f195e3224234888718f111a65e7846920822b042728c86979f41b42088c369583155c2b592bd192129fe026804914ae322c1238c8f247601340248a571916091caa08c6e94af28fc12d8049009a0994525824725ee171c86b4a4b85960b248428d20947f0134831804d04f608c411d8a23189e312c2248a3f1e1a0e8c62a4a3f9896058456049fba1be068a2fec9ff00da047c95d40499446013416582c90bb208e412d804920c63152051c44918e901260268a7f074609ec17882e70792288c024809f14ad01262fe804d14fe0e8c552827b05e20b9c1e485f71446013413d8a55132e028c02483ff17b917f62fe804d14fe0e8c16585d9059208e412d8bb51446316409d93b28bfb013453f83a304f6288c1ea8aa505961764164823905e20b9c1e482f3058e027c13c8a57147e292c22c85fd0696421c4fd850d02b92ed611d8aa585960b249564a53a67201c2512c44321b1288e56586650caa01345118a4d144a168413d82f105ce08c41e4941905920b1c66983a3176a2f445528a52944b01345118a4d194232b41ff92749447288c026827b0461288e0268bcf17b209ec17882e707920bcc10f823b04aa30e410c82c9058e28845118341144930e666f8be5881a49d25ecc27b05e20b9c1e486650caa30e461e823d074628c452b8a530bf616825e7c04d04f602825e3c3a311d908c617982f105960b2411882370bbe09e252bc2c9058e28fc525834d14ad2ea61078c3696370b5455e4acb85960b249574aa5869601d45694a2585920b1c58d8aa500ea2892026c04d0cca198432a866714fe2b2c8cd8ba9178e31f49b786650cce19543308bc7110e31f25e3ca4d18962ece20595549753466c6458ba9189630dc17882f5082241ac7dd943f222a20a46448c8f29d241046488c87100a290c0bf4ba99766111c5d44bb3986e09345d7c411056d2ea65828c8e96d710ec7cc4a4d804629325b2c82526d52c1616582c92a6d2b2e53a804c9583057c16482cd189631340b4811d09e23192431c2f105ea0b24166811510c650d2541cf050ee929fe8cd8c6e94ef17943328655058e0b5412585a116b129d616582c904a64ab2528c25b2109291603689fd8ef23eec98d4907823a0454275815c8f3f10343cf458d8872468a026cc9d120e3314222804d18a6410c3ba8f651ef2209c91893e519260ff47be8cc5193a0bc417a82c9059a31c40c38169023a1d8421684eb1966163465f404d993a291461d8023149a32cc4838cc5009a27f42ab82f105ea0b241668c71030e05a401787610f0642543d28a51246218c464980bb023a51b426a8505197d294616482cd023e048408a8c92949b0b2c16683d5229d29164838cc513fa155c64e840d088a13847598cbf104e3d943d290432462)) (q (ReplayFast.packedGroup 6 0x9e4443404b98962b2c6838b0505ce0bcc02582271896199432a807301a208442cd8a2881a330ec93b8cb680e70b2c1648073187632dca218c7080e70b9c179822704221954332859b01a20ff420a83d5163e01cc82d8025246a3104431932681a34ca459b404b8096312c37380d1160a31c2068c2c90596294406846e798f2293433286610caa32cc67380950c72012467b859b102633b43738cd30d9629aa068d263160a32da025cc4b149a012c06885e514964c42068ca4d01a2024c024931199ce00bc227931081a309ec526802305e60b9c037822126220094068531190c6418a025cc4b1902012452585e50095418e1089162989750c48318c5d189611244318acf262220b2a21ca5125bd418e4319062a8632c14643ccb7233631c263cc5e50c6e292c65b4bfd88163efa59ec5b713ad012e4098a4d0046199432a866718f2321c2028599090611ec4da8bfd20b6012c1088b3ca81b1df480a855308ee522c2f853fd8a8e0e6406d870b0cbe127a9e3c38101961daa9d9c3d90b3d405680a83e0a7370f5c212851f09054e4e36190b886f70dec1995387871a1cdc1e840c7a26e11ec06352ff805e5032953cf7d0f193a1e9e38e86a23b36ec8cd8e029fe708fc1208e0e9fc7008c8224ed582de4a9a757c6a70a5e0e1497f433586fa0cd2576c52f070a4f22574c8f7004123be477802095532bb455485b915d13a6600d8238941b28144f9852f14193a3674c8a89027e04cc7464e9995123b540928eae9b9b355c698812f1afd337621184270aa106ce6e68e54830706cc1c58182995709ac0ef93930471327e01d84592949314621284310a35050e62885d502863a622eacc510ba9318e7f1807a90db14d44364b49aa420fd422c859c968b1a4c34a875096732d2459c85b70b7a2d12613c5f30b312d2659c8c270b762d2208ac11502fd315e88c8a8898a305040958ff2822b555c08a4c21803e08e2573d11d18412b8e28084ff13652b865708c5118c604fc62b4ae195c2337409d8caa95c304f40a38c9e9533102ca9d4a97952e2a64570853515cd2a66297852d15c52a5e54c8a970a562a7a9b7c6b925192b7e367814508f62b7a9b6c4b107ee127a668c1fd19a11f363f387cca1af395422290d6a6bb157ca534777806e03dc3bb404d89be0132960c0f7006e104c96051ff805e47fa99cc449252b11ec94a4cd9842a336271fc07b26ce112471f532d829e476a0d0c4492abe1bd40d052c580ca3df43ee808b09aa4b127bfcf7f23f1117e22f91f8a63f00448b352fd82d23c6a97bc449100e3eec7be8f8710521d8453c852d08c54b363ed862aa57f01ec2059419223237ba95ec26f21f54aee35d8706a57310e427286e326ae147c23b811f114d4ac623d92bea55f0b547a7cf4f01894ab60fe8278a53304b49c35295881a4bcc9af52278aea13942498879221e42b47b5c0390309086e07b914d043a086c7b5817d02f65094a5c900a9ed7453407b8099299a07547b583bb00b24b3480540d78fb60e640c08187169a035c08d51c78bb208d2360c6c11f4535d610882151ae9198e331865d09ed44765a185b9183d087e17b82e9043d43c60139234a1b3112462793daa117110c86c4f778ace422a5b2d2c916c915063f285409deb0e2c1e54bbfa862447255fd1c71eee4cf2543c57d09e22efa356d0f126d5010e02188090edd183691387828343058422480a902421584918906122b6557c96987a90f6a1ab41c1860d0f0e068494991f901ce00ac44f4a7b94f602e45434a7b94f602ec55f4e4d9dea39328e9c0f723a53bd68cd8ef4a4cf112486cc06321b13eb67d68f34a477102c2705239881e48e291bc24d197d3c5623d8f14a4431204904521b8492396a906c239003604728eec133090f45d423d848699930b5498a4c2f8a9a153c2778d228e1f0c6416e46d783fa332236ac6d50c8e1b5a1dcc3970e1d0ed61be8fc485c30ee417083b4974f0d8c1a88ba6975b0d0c1ae8355175930ae6678c2b185e2fda8b4d3e522d247e2667c6f3199d2fae38d8bea993b10e464e4a15869a28520b3c401292100c60b38030a1a3159ca23422f803208ba80ec4552039360e2bc8d8295770c8c55d454186fe1502059c4f3016521f60be887ca18b034c94a4ca580923292683ca4b1a0d401609690c49e2f019c86845a388b6168a784c435246d2a26544807a9dc31aec21b4ec1881e555274dc4012aa9395e01391429beb3f740354d8389ca4a3a544ce5708922a246c1840d08ca2a246c1840d26d92b260b091b295133b8472a8ac91d8215f407b8a891d3605e46fa80930296073a6fac40b2aaa37d2544d21b1e12395c2248065151253ac6fa4a8995923b049068fbb10522a22564d21b1e12102c72b8449200a3c5c74d93211591401672b921b1e1211240328df5200a436278bcee11caa102c72b844923ba3c5c2ba912fa25e495290dcee120da3952770ca89104e3d9490d8ee12442464c6fa52219512209c808840b241a50fc760521b9512209c80887a5081655546fa8095241a3b041ee847b1e2e4e049188e9aa41b102c40991751e2d2a265448e56a367112401391b31d6547462968e54a34f114c03287dca33b102c03d515d87fe4c7a627c827189e20928a7c3fd2299395603d919b1ca9441e20594a6a1c3095430350d7a6ce01ea852c40d2319) (q (ReplayFast.packedGroup 6 0x508a888cf7d2221511e275858ca8873eec4149290a18705e4861450b8aca142a225c44b005e05a40458dd59f12375272bc47b1cad376626b94429a2311146884dd39bb204dc6e954438ab645aa8fbcffb23ed50c62dd8b86a82f396c1218e4ca7d3422420a46478c8e1bea2c9c5b10b66164c382845b0c5d4f1e6008b430b76307a980c2f70dfe16ba74cce9902353dfe7bf904294eb0c9453a42e38a56226459693c905c64c02810c31f055e4082858c1c721613766a2b8dd3028a376293dc6b90ddd45be33b85989fcf257c390895c9be719ac93d869d05c63f9a6e9cdd3026a04e46f94dd3a8ae374a019c03322dd4ed606583770ed54e56335871f0d394db63a08b1ea6d71a1c2695369821e05fa8eac10f23a94cfe1e5825320714cde0de90b0a6530c7c15083c8a64f0c5c1e44abb8cee2aea54bc1c1036a2a5a35ec6bd0f324a5a990d1fd07f50b9634882e510721232988c21916a10526094814882e704040b952b991ea02e44d945f9820217e2815c8cd11d602ec4784fed817a02e44684f8b816e23ea35ec68f03f64f1a30fc1c71f1517e6065817280f30acc1c6873b0bf2406478181b52572190c35e86210c3e01e484645f985660e3439d8fed20323c0c0da902b0bf21c2c95c8d230e1201e42fb9031218617d430d825525e7050c55445f985661cec322407980f217e484b52b98d7e1f6c7458709210213c400e86190bf2191293cc89b28c9080e31482030c5d432e3de90caa04716542d883d90041313e2248c4f08cd060e0698182971f0e8c09d93b496e32dc45c744cb8996408c26852738d3252e253ac1fd14e949c62e4905ea4c711249d74129828204a403d5235882616a49c54129825205048cd8e20a2c3186c3a9515388ee405253dc47714f60c7426947dd8b921f728a7c21128050fce34c869707e5450601f8a889837306c60e872117d943d631b926ea17b0bb41748186971b40e45564a158e3e13f450a4b71971a2dcc3898b70971b1c6c38b8b8c971f2e445ba8721171d424e1c3838904713c162198425003e08cc14d8389079e0f2483e82eb263209e24a3ce3307aa5064718491d84120a0c48e894b12923c142dc8946a0fb1b6436f90b8a0bb20347d4880f0aa605143678509083a17a2281c4d70d8e140a82dc40d1f091f3e10787ce9077104441d501f8d6a424a3d9c43b010d035606a936c82e70df480f81730f661fb2757c38b030d3a5e1ba927a85130e9411e82889d1311ec8a085049c3b095c8224d1d89ae469a10dc57d043534662ac84d7267d18c62ae86309a1b091ca7b4405880a3a5a217c253085e3e9267bc2411c7d33ce1208c4899db112420692f299c755443024cd38bb210f421b4cb78e6e1c22659c6ab0669326e968933c991f08f45444c79a67a05bc26f915298e338e48cd8ecc98d70ffc4038fbb07d220a42ab929098ab15dc95c4c4b9c3a466c7444c498432458261ed15525c916ae01d85ab07ed30ee87a84609867096c5fec25527c52f6e20593e88f9f009c97290351e210006132886110d6154c000881f0fb220b480e82890e3a4daa309c6cf2a29084e12d861284170114938846524e6082c10988251efa022c1c080cb0f9d2dfe20693209683116c31a90bc966f13f40c987151d5d063e0c7927e906719b443688330d3929de3928a76963f0c8c8014b05879a4ef41c381189007066c27f8803250929de187819b24f24cd253ac3952929143e287858894d703340764a51838655d2411c535070a21b49e4883911410376087818081b3037406c46afa5763fc4302466588224992330c4471931196e00781168b4311242238dc08b370f1c2e040a38146294464342cb8b92115441140a3814601ec64382cb04a229da165c07301463104a938c5c8147321c024803f0596028c6438b0504a229dc67142cb990e012401f807305960b3461942cb809217940398c870cca198432a809704a2168499b86ef05960b362068ff48597012c16482c717b630f2039cc8705960b2403982510b3501ce1668c8714ea341c2e4865b18ba01cc357465ba82e341a166cc8714a2321c582865b190e343402482cd007e326c6358023149a41f46798ce31a320ffc8ee465b990e196ca188d0d1a3a292c01f8c6b0046293483e8cf31a320ffc8174a5798ba2934673465b990e012432d4a5194ea341a443c5a529b9218e37e905c8dcf07045fa465b960a3432118c6f52abd028e5828c6a8097028c118804a814729d40258d070146092c03d40a39a0e092c05193668b374e547cc4073849a092c62a404b8dce01cc2cd8c5d04a201cc02586e70b36317404a802305960b249ca80828b3701cc53a8d072a1a166a025c6e70b3601cc0258c5d14ea5434683404b8dce012c32d80730cca195417982e710c6400c2cf8225110e095c5bf488790c6341c02585e50c79218e2cd80730c763104a848d068dcf166c357ca4b0b922ff22cdc0730096199432a8d0d0092292c2f286e71892026435782a50b3628ca373c04b191e012c9ef8d0c8d5f012c6868a4b009201cc3578c6b1026293468c8cf319c61b3c1ff95148d5f01248a78a56850f2ccc5a087170e421c8c60d422784ca11548b14001888e1724430881f29fe21ac3ec8f7d04ca4074788808f05120a1c1bc80010a6600ac357936881a30e941444073809618fc02582f305e2) (ReplayFast.packedGroup 6 0xe6ca458975016e02f4a4184b913753fb67f68969016e235aa80c4b72a0154dea9b8996a003400497b55578862109428f84b70a4121c6aab8870aae712e446955618862007408d94ed022d52f6a5e87210e3627ba678c3d919e1557e4e5872513c9555eaab89d10e362732aabc7250e3a27b2a9bc9e90e3a272aa9ac9c70e4a275a956c3970c424ab2a93c0750556027a33cc679090545be1ec916eaa430f642cc550993ca27a438989e6aa0b1c644f25501886219e49cd54ff803e42a2040c42500260204153808685530aa41e754f791fa23ec38f88f4a9db150c3ed54eb855210cc00f829d046550261ec83d52811294e52988c2a9d30acc32254e7a9ce53a44e88713139d53a638c871f13dd539e4f589ed0e2a27322fcc91111ea26042fc88da9ec30f641ea861d1ec125164a281e912dd522ea4589eb0e4a273a8aec433084a0f648ae85fea9bb12d44dc54bd93da1c5c4f54b2387322c8a999c04729161c8438b933313d952e6023899b13321c4c38f899d26662642a52c92d063e265aa4ac1c3118d522e39087231399520e470872111a5516e4d381ff1245502630d85aca8070f641ea85b110ef0bac43b53fb87b20f544e981ff12514bde34a86b321712cf659e89a4a52325bc933c9b50176237290dc5b90b7626aa905c3d500a610528fdc9ab135a1c4c4d74fe79fce25528f1d1e31295385e70b8930a3c727ac1ae899894a7294c457516987b2457633b859ea2230a7c8cf50b7898e015a846c9e513ba16e4496500185ce19548014ddf9bbe2782079c0f300ad3b764d58ec78b72269a70bc9210e4224ba6efc9df0e422652512c98b13561c844d6494793ce279439089968c1b272c4f3871f13c9121e219801f04a608da023c3d5008e0a3e2438e66808f0a3c023860d1b860ffc4a340479c2e396c14780471bbe050414780471bbe018c512860c9c2f183403194ec8c1b0a3c705860d0866007c7388e1700da44443ba4e17851e486c7054d13803e004c00c801d117d3356a0c8e0098d711ec4784c4fa9aa47ec0c989f494a716e44634949886210aca41477f989e24440ce890a8c1b08ec306828f0efe0f544a48e670892380472d813b14a52526147860d04760ffc8ae8dc3128f385c9fd477f851e011c1ea8ddf22ba3b1a306c23b051e382c72d80471da204ec03887791f760f7c1ea8d12851f011c1478ed1128e1834726877f00ea396c1e783a31db91dfe3bf860d851e251c73883d51e4a10cc00f80952a560944119825b0c1a3e024a3c4250026020c128828f008e3b4472683cf116e0e8c03d477f9c9a0a3c0238ed11cb60f3c1d18cd487e31a1c16f428f851e39341f8860907aa54ac4a38c6b1cce353c014877f129131ae1478e4d07e218244a383d52a5611246358d9112923b6e40388111f763df43b988291f82478c0c98eb298d70a3c72683f10c12251c4a483d52a5600bc8b484310856201c4088fbb18d63df43b988291b521d849488193281125261478e4d07e218241ea952b07bd251e1ea952b008e251c1ef804707aa3b1c218842b25ee31ac76d43f192920a3c72683f1012a400472d8433003e08cc12d824b1b5a4b7c7414949851e39341f890010866007c119829f1291400614782511c993c4e789893b06922592789c343068224da627c193032226421f8d45b051f011c14783f1189e011c14783d51d8e110c00f90b7104a3df471e802f18664caa76ec13711d90a3e023827b079e396c1d188b71dba0a3c4764edd80ea335611e893a989f49d476e44058ace313a1f8c04707aa0ffc763428f826e396a023c3d5008e0fc466a84051e26024c1474f1387aa011c1f88cd5080a370a66ad52b0126382c1ff8e00880b1014726804707aa33540498415044608444914cd587e2466c705440587e2011c04b80991a7246c46e143f1808e0f541f88cd5013210148d88d90880b40041ea804719aa02641f8952b082a555401784051e2636bc31b89a8a003011c66a809907e246c46cd4cd587e2011c2198431084a007c215801d1c9a4004227802f2416499c08f81c3035601ac8f787751efa3e04832825b1e964234119823b280643f466a8f3ea80710c42158eab1d1605bc2a88f44a4cf482c1f89001005e113c7268431084a10ac00e926700d647bc3ba815f1efa045c7c090651d56096c7a5816f211a3d142be8e8b0aa1499ea8e920b87e2400493381411cb540061f883d5090f466c79243f187aa399ca0c8e70851f353c7338029235d011e2438e4d084a004c90580472002522c1ef4047808e4004009801907aa0a3ca4a83f10412500474294031ccd0a3e80084871c9a5554a4a842b086618dc1ec801300320f541f881ff051d522e6e180472002385e1ea8e01086210ac97b8c6b1c2d0a3e316828f2ac1011e2438e4d2916382c01f8f49294a028c02386dd1cb60f5421884250b06344c12495009a27100479240479a2610c421283d92172011c2c19504a94b522c70583d51e4a3cfc90d8cd4a917121ca2dce4d084a004c905500187aa54ac0098019200146961ea91a4890f0f54a458487234b4be4a2d4487884a0f54a528e0b1e4a204c64491a508023cfc755811f090d529613d88c50c8a004c1ea94190dd23802a4ac3d52a56516aa45c3d514fe472c7924487890e396a809c243202601b2a2bc8ed12f60d4c4cd5423a016)))) (q (q (ReplayFast.packedGroup 6 0x10544d640d78026006407940b98292011c0dc80b90c1a0714159801f0026006400e88c70e3e22fa05cc2670986099c06b81490172004c00c83d5031a408408083ce831b035c0a48269031a07160a480b9079d063615988ca82030acc0e240d784ce052405c826913d20e34150897309724a2c4c288f92ac2130c46f8101122e150c06b4101831a040462542a184ce0a8426188de85430a841334335817626e2150c0bb29b909fe219801f0521099e0dc826704fe2792148c2a7046509fe1338149017209a44f4838d019e26a41e685bd2949099e0dc8149017209a402383d907aa099c81081ff13da47ec2db89e284cf06e4133940904fe24bc49185b7125509fea048edd281216f42dd89de84cf06e4134804713da47ec2de893283f7251449441c580ae10520dcc149064606e48b4826913b506e60a480b9071a0f320a4c0cf04ce033c4cc804704d226740e28965128e1c7c4c881b9029228920e4c16f189506e626184b50372234a0e2c0cf04d226740e286851325071634a82c72172509c4c94149a81209fa05cc0cf029202e413341b98176263205cc1490372071425b81c91fae07ec46888eb017225a20fdcfed11e202ec46641b9829209a421883d708560f540dc82f905e20e341c5838706f627444c4891b0aa219ec24f8979138a0d348e841b98372052419183ca837b0f5c33c41b9837209a4a7589e9077605241918013003200740de8cb70e1a07ec655865683f710c4215817b27ad06f621994ff052230840dcc04704d253ac4f48431003e004c00c801d07aa3a2c3ed839304de31340bc90a9233e045c15382a1037a015ca2e81b90d961b246cf84031e5106e6544807b0d8e0ffc0b9c40d1b11052602381b7029206e41bb871f04d205cc68941b98566072c3064149836e011c1bb871f04d2033c1ec8947133a26440a494b9136618dc3278599132505260678377008e1c7c4c8814904d2033c0fd899c836f011c1bb871f04d2033c0dc899d132206dc0fdc57d0fb506de02383770e3e033c0dc899103f606dc45b41fb819e06e402383770e3e26440a4c18b0292070c45b4149803a10c408e80cf121625ec35580470e3e26444769457066a04043f487ed0f620524280898d2ae60df41608269019e267402389471f8a1a2a0dcc04706ee1c7c0c582690862007c0098019003a14fc08f817329ce183445f838d00f206d430f89431222045c46d83671d16260416086ab06fa32cc2fc87e90a4a1a2ca5692810c4227240fd895a82e7011c38f853f023e062c218801d0372072c0e48117115a232c45481731d1622d20b9c0cb071a231416086ab06a60df419a81730fd2149434594ad2502188446181fb116114fe29f81c5039622aa29fc01f0026006400e88f5038222fa1bbc269019e26644f6838d06ee0c5c1e580cf1332011c29f87e70c190dde067899906ee1f4429f88fb12ea033c4cc80470c1a07243e64377819e26644ba871306ee23823e8c1c1118d1c4e067899904d227b41c6908286ef231c0e08f8a84d3033c02386f304d2539ca8483770e2626643e887e78396231a3e8c0470e2614fc1e747cd816e238229fc2b3118d12e618b838707990ebe05c88fc872f26f405c88e286f710cc21882fb070e4e4a1bbc0cf1336011c13486f32a12539c1bd8377072d0dee1bd89e104d227ac2dc8930872f033c4cd804704d21bcca84831f055e08821bdc269019e266c02386f32a12539c1ec83d50b620dde46482f705d60acc0e583d084d345a44ec9169008e1c544e3831d098a45a44b784b724cd099e8b48992819f011c06786f30e2e52f48b489d8819f033c13389eb008e0e6c1348a2506ee16f470b437793d6011c51283d907aa07fc13fc5b71bbd09a6067826713d6011c1cd894713de50246ef85b91c2e482c4644267a2d22764067c4b9019e011c391826722d2271a133c4b9019e45a425b8fd7098a4a420dfc3d525f106be3ce80ec82cb0f641ea945a819f011c390839b11f6251ca4594bd019e261c35f8d2302ca252ca4a9527118d0596219801f27b9033e0d7804707361c84355834710d2520c067830b060a385c9bd8974819f011c134948b05820e6ca5e8b9912320ddc0b293cd0a7e270c06783330fd20e5c3cb416584d2522c0df82c112320ddc1cd894707b20f547f388c72a4e252c13f837b0fd21fac3f387d10ffe0ebc0b281f503f616d46ef41658f2e05941334269a91606fc48c8377297a0e6c4a3860b0c3618846ef8fe703f6231ca93894b04fe0dec3e6826890d30b041cd80470e42522ca5e8b99035e24641bb8947061a032c43487971f8b0e5c30d86211bbe07ec7f3439783ea011c4a383d907aa16d46ef81fb03f23f9c70b8397053209e25ccc047128e0f641ea868f0d22377c4e1861b0b6a14fc17b870c90d3011c39081af12320d1c1bb87e91f8906be02394bd29160e6c4a3872107aa0e640d7933329da150c9fe92810c42261c4e18ddf10d23f9c5cc82c1068e07ec7e38047291652f42a1839928153f1e470830d019a1e5c3f48fc693670e649f344b993663f5c0238721073612e4a8089bb0172520c16d868513ad54061eb8687090512e608f8047291652f4ab08431084a0f641eb85210d0e3f244c385830aea12e44708197189604040c089189367047c02387232aea54047f684c512da02f44d955758e42) (ReplayFast.packedGroup 6 0xd0a1c2c30d068712fc46a4313a7961ec4292852b121a22b44d04165858201540b2827f06260e34399861f1352012c97b867f0cea134a189c1650582268c4d789a90e8a011c38c867913550a6e043809e84ff09fc02a429185360a4213fc29b04fd05964d680b902ca1cec4d4427f84fe01520b2c9ad01720b040b2892306260d0c4d34313870a26b405c83b1135e268c4d0852b135a1a9c05c871113561d441898f61272a255c44083832a650e164d689af0d4e02e438889a3070a269c1d889ab0ea20c4c7b0939512ae22041c188990df61ec429288ad12190ec63a5805a870b26b405c8343a4361d2c4d44165935a26bc35380b90e220b044d18209063e26a4025874b02ca26ac3358343070a220444c88cb0f62255c36b890c870b0c243398967063623521a1c9ab01721c444d0852b0686227c4428309167a4efc4b343438d4e02e4388805511960d0c9aa8957121a182c33d42c1858226a21bfc0a304f60f421a1c3850a6a4f2207dc0fb11dd0b062508923058226ac18983430e221d3c3a18739131626b44d783790cd61a744458769134a24ac1d84343817226b449489a48583248c02a804b07b20f5c3498749098a12ac05c88d5134226b418880cd0d2219d497b8669135e1a9435c897d05820dfc34d898b06860a7c1558957127a07dca388f6c868702e44d6869300960f641eb86750cd21ae44be86450bee24f414183431c7d1a6e02a82b303960f3a250c4a113561d2460680b91359128610481650d36128405c89ad12522cf2250c20902ca0154388874f0e861ce44c589ad135e0c3c33586a706f21a74440889927961be4465860b12ae19ec4868535134212b425088d5133e02ec9bd8966925724a44d680b90e9e262c14089571ec23b1a1d8c3b106ba0d6449e89670bea33c2494c67d118d245e6b183ff1ac90b1e16386810cd1240e1aa893891c71acc33a917a91bf45d423d905c8cdb060c184869d0cda25a2468c94b129e24fc481894111930c3c41948c787b2309a462d55f132d23064c7852b1339015e02b8932917f050c47848bd87ae120a45dc2ef05f60f2245cd505139522be33a92f685531d1415441838cfe03ee1eb8515090503ce1ec83d7211a275434b805b0cfa3f3202dc3d907aa22f42d64055918a01541ec87df1181015e45f852f1201015602a88af118a01548d280130032015c02d84c3098e03cc07d87532812294a07dc055002600648d2805700b612c407d80f7098e130c46480f30e222314471873b0636035445d88b9086210ac2a583130d3a22044418831118e060c4b582e312f1231e4e089d1104651944884183817a28540c1897f11e60e1c99b4183965a4f54171891b131223fc0878182917701540098019234a015c02d84bd1175230e4eb85b913a522fe292852b115a249a45cc8b9118d1fb63f68930917b10cc0098019085600741ea8203204618a245cc05511a122de1ec83d7058e55b2459c93b06b224da19ac8df066a25ca458c6852765015646280551191192606687990f422cb444584890c9219ca456c3d707aa036c24f4853886210ac0bc85508ce70c5434e4657862a0c344cc40d58ce619ac4ba405581721c4400f80130032007432b86f3122e035402a818b0b0e1d4c25d84af117e22ec45e852b10a522a605c871113222634429c4fd05c6214c2b7405581aa015448b86570de602e42188425003e004c00c842b003a22a43a988bf116e12ec2578519117622f42a584fd0a563b4a454c0d500aa22a425a88bb017622ca06ac65707b20f540ff804b0de610cc009801908560f5446188b9234a016449480d514ea18cc458860f04cd035646186f307ae006421583d5115a252406a88bd07ca14d42058f1e92531a4c494491781720f641ea81ff0e96245c4954921967a4fea48bc0b90e9e1d2c18f86570d4e1c441ec83d503fe012c471801f0026006400e841500aa00f446188c7117e22a418a93951102222444c87670f62232c45688b107161b5c45e8a6b03160f22465c60f2525195e05c891701720f641ea81ff0cae232c39a8739116e24ac02ac3d500a922de00f801300320074490405580aa105232bc8cb01721cd432b88c7116e22c474b835911674dec459492b918622e4494c5b7118d248645b88bf033a22a248fc9990666261a48bc73b11950cce3558373068e0cca10fc1fd043e09e2475c0cf07ae0f5406d849f0af65232067c0cf0172266a134c0b904d227ba384c64f0e11238e47188c50866007caa248e391c6231c468d1a50026006446848e3919202e4462869b07b20f5431c85ad14a5234685b805a916b14b44e248ab86b20d1c4b1486986e60d1c1d847ed923e0d6449047eb886a40ea24ec2f509390dee1c6837a85c71c5417147e7835603722cdc6390b351f4601b8b488f9b0d745d347b18e2a2bb23aac45924691c4e19193868d1715d47ad467b852e334233cc67526d916ae22c85aa81731b1405c465785324ab22fcc0110dd1174622c90e88a8754443aa4501884e2d8a25cc24927891276176849c86fb10a47844377888e47021a9c40b29550abe1279516854311442e84267881653ca0e2c12121c506361209478829308f498940d78172033c4cd826913de09ec05180d713cd04061ec83d503fd03ce05c88c881af0e3434a801f00320f54159829d055e186c10380d725f2)) (q (ReplayFast.packedGroup 6 0x19f49d9434585ce0bc41bf434384ca44d2189c8b913d10c162a8849e85b723143ab804681f703ec06942cf859e274445a891a859f0b3c488852b121d0b3e297853513810b1e3cf8f66858306fc06941ff83fe100c1ff8d9683ff36342068f2083370f641eb82c681ab0354069818f01aa27920c7c3d907aa16f42db818f1259065616783631165063e0ff89dc82cb10c418240d581a6012c06a873b01720594a0482e113c216dc4f5416581aa1cec05c89d900aa035403c8433003e4a1c11940d58096034c06a8739019e0b8407dc38513ad03561a180fb01aa0d641a3816512ea0c4c4c3416581a603ec1a180d506b20d740ca804b068a011c39783d907aa059445589370456254414087ed03fe0eda0b2c0d3070a1a54a1388b681ab03ec069804b06860d14023872f032a0b6c06a82c1031e059447a896d03362b8c21889c7060b1a0c9cd419b861202f4441883106e50596069804b06860d140ca80fb05b60b040c7830f0862011c397816509fe13f447883d1273505960b2888310620354023872f00961a541ec83d70da61b5435286a90bca19a4199847707a61a220c7c431084a012c1a280470e5e147c06a83d5139a23ec4ba819b09fe0c141d8818f076624641ba88eb12ba270c7b089df07ca3c1a1d8c7ff106202f41b9c6d30daa1aa419942c18d2a0b041b989d700960f641eb8683284e19a21b9c0fb05b603540258343068a0c3c34e82c101f60b6c06a804b06860d1434a83d907ae220c41883b10d0619a435286d309f2120a199c3e11f7a519a160c0fb05b60354069804b06860d14023872f07b20f5c1b982c10d12271c4eb8f5f1f9213f40b28e8713050b060ca834305b60dcc069804b068a09ec02a82c1112a221419980bb061223840dd83d326a217d448e892e866725b44ba830f02c90b06069804b06860d1407d837328120ccc16086d4876f16dc4b8433389fa0ccc4e6437381a626eca0485b7136d0b6e16d89d701a60e1416dc04b06860d1434a88b70d7e1a1407d83b705b6261c1b989cd11c2195c0ce83b30ffa1f9448f43b78d2a22dc352804b068a0c3c335869d110620c436885e519e103ee069804b06860d14023872f01f627aa1a1c34301a50656069819506872664a0485b713290b062f283d2832b034c1a182c1033a0654470940913be034c02a83d525f2013c2dd892e832b012c1a28047076e06521e8c68307090ede06983d907aa0ec41e1863b0802102c77143b181a60e162de8920832b034c025834505820654023872f2812132447585b712290d16a4592f70cfa54d2160c0d305820d0e4e69409066716dc4e442e18cfa4bda160c04b0582522c39292f70cfa275a160c0470e5e0b041878657060a27ac47089750626261c355834705c21ffc4188f6f27a626ea189c6950d7e22dc4eb42c1808e1cbc16082e11ec60edc1ba83730626257c482895306be1afc93e88e88627034c023872f05820b841db837506e60c4c0b2888910ae3d8c02a904d066645fc48488eb218a1342199c525081615c2189d1e312ba08ac4c342c181a6200444281652812277c02a83d50b761004205892f05623b8a0b2c0470e5e4e5407dc5b728122782069c2c1134605944c589a901f60c4c4d58725061e011c19983430e5e26b40698345100222149ca4345803e004c00c801d10d20b847b1897d06be243435f927d11dd034e4d6898b13560c3c392801f0026006400e818b03360654477890d0732034c9ca888b0ed221a49b4897c8667262c4d1831313561c94023830f003e004c00c801d0ea60ccc0cd8195033a23bc48688d5282a47544b3866d12fa3fac42c4333935e0de44d189ab0e4a011c187804b07b20edc4008885266a267c33f83330d320d12199c7fd1132200444289ab134214ac323869c8627262c0d88313135d06c6025833281f726a40258165058203ec0d883338e6a22bc06741b1858205944d480fb1316268c4d58725061e011c39789ad06860e149ca888111161f943b483b10362243493f835927a6259a0d8c2c1134605944c589a901f626ac39280470e5e26b41a1830f272a22043f280d300aa06c419943b180aa062c0ca890d01a60cce9a7892305060a0449e895704560ccc4be4385935626b44c5830f13461c944cf84fd266a222442b8385032a243447584c8870b268c1eb83d50ade14949a1434389a6262c4d189ab0e4a011c39789ad07b20f5c1a18359068e259c4be86871f910d0e4d189ab13161c94023872f135a19ac46a867311161da40ce830f07b20f5c1d9837312fa3f2434189a481f7012c4c589a307b226bc38e8047062626ac3a980fb0686134c33f9273068b41f42cc89a48687268c4d7843108560d0c4cf84a70a9626842958e5486870c3c1bc871d003e004c00c801d266a29dc440888b11de1da49418195121a47542a0897c81f7268c4d7831313560c3c38e804b08620f5c21583d501f60d0c4cf933511022cb41a2941512ce0d044be91d50aa22434446886d13410d162188425003e004c00c801d11de146c1ab835b068a259c49e897d0d0217dc93d4343803e004c00c801d03064f4c477835712cd03ee1ec801f00260f5c00c801d09a619fc93986690d7225f41a280fa86271c74023873f135a0c4c1ac831d12cd0c4e38e80470e7e26b418988a30ed2227441886a71ede267c1c29285033a) (q (ReplayFast.packedGroup 6 0xecc149907d1176020457088f885270b9c051827b079104061ea80d300aa04040c4c0930829040607980d30312314425d805503120a4c04c80d30202034c07d80f30612011c371805500a6314433f832905de0d8c16e825903f50c261848870865310cc21283d908563ab485c86db008e1914189410180aa014c08043098e220c4c0258645086610941ec842b1d5a0bbc17d83ca85270d54069418981e603ec06980550526011c0c481c7098e21c20c4c0d307aa105407980d301f60a4c184818903a210c400e8117008e015402980990cf20c4c463940325e506260238055086210ac00e81b52a6e21c4025900305c212bc17682e90d72152c08d8188861303cc07d8293008e0154218842b0cea21c40da855100aa03cc07d80470cea0c4c43882b30cfe0f5c1ea84cd093e0bb417c83ca852703cc07d80d300aa10cc00f83090e8a1cfc194835500a202640e882930c9e19fc12c84cd115a214c7d142938862007406980f306120ca493d811b118e0a4a194c73f009601541ea86df20fa105434c8051117a1332184c0f301f6034c02a843108560d141b983090bca1b6436f837905b606d42a8832920fa1a6416781b311f10ca60a1832886f30b8452588bd19fa050c635437380aa0f5404c8414868b0154218801d286a046c08b86b9036a0b8416d430981a6015404e805301f6016c1ec908d0cea0dca179d20b00a903ce42f80f283f3144c52840f381a60f5420a80d300aa014c1a285130386130c07d84c1096a12a408080f30e8e406c04a815c81e707e44b2897901e625d20fcc2bf061222040fc80bb11ca238446980f38e36011c3a180f283f326fc46b898d124a26c4179868d06f2195c06680470ed61d0c0fc805b136d0c2618480bb11ca23841d888d2861326ec179830887631c6c184434581a6130c1a284b520550d561ea8414868b034c25a8fec8653012c47c42f3937e26ec38d898c85830b044ea42e18d2619d485c42c79e2625ec481896285830f648f342b1856640620fecf5700a903ee02a8433003e03ec3979287046606f62fb8fde81f7034c02a920b01f6040417089d48203004c00c801d07aa0bcc0259023211903ee33a872d2001034e1ea80d301aa19d407d948525ed03ee06983d525f206f407d80d500aa10cc00980190856024c0fe805d181a0404193862901aa19d434980d30d8a0f54801946304ce41f48ce9565049e49c20fec0f701f506f607d80d307aa028c16380f704f6012c17982f10866004c00c842b00ba040431484688377035418e8055037a047c07d82b1019e0b0404983d501a6518c035877d0f92035400980190376017419381010412070c0d58099007a1c440c59169044207d40fe832911ba0d1434789e112e224541ac8fd2868b2374489830d1fa6032c12480ed281e4ed43cc432991a625944aa89951322242c15f83070d7906f606a831d01f60b0407b80d52aae06f48b48fed11ed0ac607d80d307aa4be402a81c101aa072c218801d036a045c212851f012645a4149c14311ed03ee06a805501f602e41498269019e1c4c15989e68527035433a829301f6004c00c86a300ba0b02149c0fb01aa0ac414983290bf617dc4ea432980aa09a406782a70e250a4e15880d50866109414986750cee181a158c0fb01aa0ac419480cf0cea0a4a194c0d501721a4c1ec83d7068a19a48b7867513b10ac6327829381aa0ca407d9002832b0a4c11c40fb81aa45a407d418f831e266c0ca8964831f063c4bb83551299063e1ae88b281f70f5406980d5290a1a4c0c7907d07b20f5c34f866901f601542198431084a181c2ff80750e6a1b0c19e8152831f03541ec869f0b32063c39a89d4831f0f6406a869f0b321a8407d8055086610ac0c782b1013e18fc03a83b1020232c431943b187620352158c0d500aa0aac15883b1863a07ea0c7c3d901aa1a7c1b940fb81aa1a4c06983d907aa063c33a80fb0e7e521483e83738b32275207dc04701f6012c0518345194a0eb44cb40fb81aa063c33c818f01aa19d497b804701f60dcc0c783b1003a10c406a86930cea0f641eb86690d72046c07d80d300aa45bc1f28fdf17190f961ea807b07fe3aec74a812111ed0ec606a818f0cea03ec1e883b10d4617cc2fb81fa87a31794023843101460d145258ca5286a32541d688ed024a01ea1d8c04701aa063c33a80fb25ee06fc1b9d537098a12dc7f688f8837f1a4c33a83d907ae19a435c8487079d063e06a818f04d2033c1c683230799063e07d80d50d3e1a4c21283d907aa034ca429469117a45a447b89b5017a25ba07dc31d01ab0f6407d8373031e06fc3ef80d4870b3f6c03d41bf8c760f4a06ac3d1031e0dcc38880fb01aa034c02a8433084a0f6400f801300320f541f284a1037e17d498c805d0b5a167c34184bf0ea615ec2568385218a08ca1c2c3b1070a23440f4921b12e112fe009801900ba015421883d708560f543a784c9111a15441c590b089430f4c07d43e5916203ea1e8c0d301f60f541b9805525f2013c1eb83d1099e134c2bd849f05da521a1e8c68327650ede00f8433222d0ece17d82f120f90dee178837a87630ec44924385933226344c7899d070a242a1d8c92f124e24cc48083859f0620ca1bfc925131a0a044ac437588620074115811a81d30c7c0749328831f034c0c789e486e7035407d826906c7) (ReplayFast.packedGroup 6 0x33c388898d131e266c411899c817b012400980cf0e22235c47088d311ca236446488ce8173092ca4840578092004c06783d922d2167c06a86830d0a015c3ac84c3066901e63f3805480af45a406a83fd0092004c06783d307b2167c34285f5031e18d403d9365088e112472c40478092004c06787110cd619cc34e830f11a5004e1ec804700261a0c2cf4013808e02f405c80d70e96035402a8013276e0704179952703f5004e1ea80bd0172035c3a580d5082a011c2518079097a0bcc39d80490862109428f80f300260b3c02b8079086202f405c80d70e7610ac3a580d5008e0f54251854b07b216c417e8eae802701e42188049084a147c00983d5017a02e406b874b01aa01e4218873b0856011c251854b1e4e506479c401380f202f400f8013003200744e384ff15d103ce218842b0a9600f43888055003a062c0da8093059e045c0d988f311f6233418a864914d5035e4ea804700f2034c02a80f30382012405e80b901ae1d441c683d501f60a9c99483c905d63f5484640fb886610941ec8605078503ce0238079009205944ea40d78976011a069c049037502f60248047017a27641eb887e817b011c02483d90902167c4ec4079808e12dc25a80d480b71334a2488ac808f01e402d8049008e1cf405c80d313cd011e02d8079017a011c39d83d313a9011e1c68049008e034c3068713163e035c38440d3a9d2015205ec055038210c400e81b5022e012421281cb0a32016c05e80d50202050ca7b80470e7623e205ec05503821cdc18e81b9017901e602d804900aa03cc06980fb00f2457421284330092016c218805501e6034c07d80790bfe070400e81b5022e071c0e5851901aa183402383c51f9604040a1902a820301541ea8188817b26f447e80bd12ed03ee02a81c1038e10940e580f308661814303873b1576011c0db839729ed03ce02a8433084a0acc153860481a7016c38980d505e6016c389804901a61ceca0480b9126227ac2dc89e081a7016c389838d07b20f5484685b1010f0bac1e4405b8092015413480870e9a1d3c06a920b00b64232043c049037601541ea808700a21052043c0490862109428c83d5010e034c20a4087809210c4212851901e604041bd805504d21d4415982f3009610cc21583d51fc222ec1e490b905da0bac361810f010e04541ba8f310c7e17d407d411580aa09a43a882b308620f5c21583d524f2045207dc013003200741ea90231fda2aa2043c4250026021c07d410f88620f5c21583d502ae043c08a4101809203cc080831700aa09a43a882b308620f5c21583d507920be41c581158aa231f2080c04904d203cc3a8868907a60124344864d00aa012c2fa8f0481f7374c0ae902a81e70124134869f009209a43a5915d2a422752069c39b00aa10c400e8093038206d408b8143117e14fc47388cd11fe2cdc47e404980aa03ec07981010092011c4389537181a45a47eb81bd03f50126080804901e603ec06983fd00aa045416d9511030606542f286e30db241f40cd8a4b00f633f41638075231a31720cac0f301f6040408a82db03060124219801f046e0154219801f032a07f20c1c2c90d720b8208ac0d306aa03cc02480fb00aa10cc218801f085604542a881ab23aa549c11b411581a603cc494873f05e603ec00983d7003200741ea81150306127c17e902300af271c46180568307034c02a8051009203cc0c184cc822b1cfc069805500a224a402480f307ae0f540c184cd093e0bb406982f300920ff408a811f00aa08ec03a81bf1f5e38120dfc3d5037e422ca878e60837f466c6de411585ba07ea080c04900aa04043a282b08203012402a81c1020209ec1e788bb05820ecc149907c8203012402a81c1014609fc1e788bb20fa0b02040cd5b1b3e35ac86c8d4a809303cc07d80550866007c0df804905b60a4407980fb037e012416d8433003e424c0df88f901e603ec0df804905b604041e482ed1176020408a86b9217219f44ea411588620f5c215801d07aa046c08a8551093e0b3c72a8197826e04ac625408181e603ec0df804905b60404178829280930a6c0df810101e6034c02a8431003a1d0404082c905ea0bc40519435194a012464a827b014201446408115032e23e40b08199119d020614d80810202034c1fe86c50862007417086b90db6046c173823b060a54547464305837e23e2173c3b705c10a6e0df810101e603ec0698055086210940098047062654dc78184bb010e146c6e988f8837f020407d805508560f5402581bf0cea1cfc17090030c7a1914175829f1e6106fe08080f301f601542128013037e011c4388f0305660a6a0dfc10101e603ec0698055086200740df835500a20b9c0cd86b90db6046c21883d708560f54a8082dd099a0bb444d830485cf034c02a8051003a004c00f801906c625bc57480b711b9065e47a88db032e26420dfc0f3020203ec218842b20e60bec180869907aa061c1678d05283233ba040c10101a610941ec801307aa020402582f30bee17cc04381bf05ce1b8c31a907d0b5a2b8455442e7837e034c04082f30bee17cc07980fb008e21c47f781fa837f034c04082f30bee17cc39f8fd703f5020608080f301f60204173804707a206fca9b42e78d26040421886e30e8241f40519435194a01241c28bc700f5020608080f301f60b6c18980470dc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d02267c23f0aca498a079c1d901e500ce0178f7d1f0e02340198760898b003c90744c3a63e483a25fc0a1010912eea5481fa896f135c2ac90f326e9067623d819c87a316541e844b58bb63fea257d43f1c8d12b6a648782894704ac10544a1861e218a243c45b05c2177c0d84239a446004412b85d9047230e2234c32d238d10de2b381fa8867176412a9004886309545fe8235002217e48ed81c3274d10be20a8a26841700bc105442ba3ba4a641e38e5a884b1f0c0f943e984aa17642fc8ce287cb052c84f43d99efa07646198f8087af090464743d5a0964d8a1e8c26f257a3a2c31543c982c208545a843c38b4a18e47b442fb86020bec0bf9076876f02543b843b38ad629921d8c43b075f177c167439784960b5409b8aaa870f412c9d5437f8dc62d14928437b8f1e4d2219ac3351c9a0e9c71f43798e2e29c21bac6e524410dce20e85ec86b308f41ac4363801255a21acc137255d0d5622d92e920e50d160078a028653116c16d8328867710f42ec8fa0866b0e8c820432988b64b9c7cd82a6864708f416a86cb06e10c561969488824f04fc0938d5086271b149f641a580ce0692187c45b05910c36205918c8617094c61b430988b60b82019c15f04b6168a009c01300650c1600990ca85eb004c80f40d980260362179c01319a50bc600991e885db004c29e42e7802646e2171c01323c90b86009908685bb004c8f042db80261ad2167c01324d10b2600987bc858f004c7ca42c580263e92160c0130c310a9e00984368537434476b4293a6f62e0a148c013179d09fe95583da84d318e47d94239aaa2193c32e917084174b448c542078c723112102d55d24c908068cd8d3c83fb51a43d186db1ff6146a0fdd419233638c2000c001224107d616f831d0636120426941c78892282c2b29382837f11ec0dec40b244906ee6f880c4837311ec28241b78cc21b2c2b290f283670e5444b827883631b0411b410f848a0844087419d828a34620cdc5d919c506662ba83e8832b04ac63c418f89ca494a0c4c21520b5060e1d2828c82cb3c3c9304115804e1124105410f8be207cc1ac828c8203194c27b40fb8db2460a079c5d90471037e16182c50eb50376009842e81af434ca4040d58dc645b411d85fc81a7136444940cf8816530a064cd7d06ed02f627593f080f3004c1c98bcf0fb5016e43b92b680af1d041918675070e4cfa010c01304020814010405580262d34770870a809345843ac4047806e116420983f4803f4094890401da38a08ca00cc24b19ed004e009805713a9004e0248047002612ec0dd401380ae26d4009805b0032007402a8049019e011c025869303761a7c85c86a5036212bc38883af0ce2007c4c789c511e60c341af880280ab06640ce88ec803f007400c804b008e1a4c0248013019e06ec1ea869f21721a9420a803d095e016c3a481b10e22007c4ce88c11151007e1868a6b0f321e6c171883111fe0d7c7b7401d8092004c06780470e92006495c805a8033012421984310026011c0d8804b0d26033c0dd869f21721b0c3a4842b095e152c38880790032007c4e889cf1382208c48840198092004c06783d907aa011c0d8874900b610c40dd842b095e152c219804b0d261a7c85c86c300f2006400e85ad0c7216c40fa929d059e032405e8711137e24944c689b106fe2564346830b019a330c59a401f8092004c06783d907aa011c0d8874900b610c42128519037610ac257854b0866012c349869f21721b0c03c8019003a16b431c860b253a0b3c06486a5017a1c4400f86f7133a27bc499896109fa0a0477b401f9142215c23d856e803b24544f089e3136e2cdc4e44019809206ec02384af0026033c3a481b10862109428c842b0a9610cc02586930d3e42e43618079059e007400c805b01c2037c06486a1017a015c00f85a501aa040402a86070456081c181833b02b5015602a83d5009206ec20a80c9003a006402384af00b6038400980cf0e9210c40d8842b0a9610cc02586930d3e42e4361807901be0b3c06a80990b4a1a84069863e81ab16940248013019e011c3a48431036210ac0dd83d5095e152c3508693009610cc76285a71db2034e99286328193012421984310026011c0d8804b0d26033c0dd869f21721b0c3a4842b095e152c02d818b01ba1dfa05ec2f301a5016e024804700ae06ec26388dc808f015c02a83d501aa105402888dd0026015c4c980d505e602f40098049019e1d4ca048057008e06744e3404780b6035402b8047094626d2023c0130cae03541ea8415007a015402880c90092033c3a980f3008e035c44489c10ece29aa079c05701e5035e0248013019e1c440238df311120d1c1af876714d64a5c4bf88f3121e1afc93e40c980ae01244ec405b81aa01541ea841500a2004c02480cf0ea611dc02d84cd007a015c38880d70cae1dfc064888927a203ce461892e8193215c3b380490026033c38883d707aa03b406480cb08f6127c48885250add035e06a805507aa1054028805711b902f606a805507aa1054028805711ba035425a8057136a02ec02a80d507aa105401e80510092004c0678739096a12a405e85870af6015c85e82d912dd02f602b80bd1226004c32b8049019e1c4406580d7032203b43d0888b01e626ec4f589ed1046270a079c0490026033c38893d1008e26f206bc0490026) (ReplayFast.packedGroup 6 0x10e4167881304aa38cc71281811cd630dc0b1823d0a89002e217941907c6002c6f2805304fe0cde12a814f0872021423580a080a7506400585d3087210bc6f282cf1dde00bc748918b0f061e143d2902900a6204c9188eb480a317dc1e78af900ea285a005c439085e50641f1800b05e20f6c11185b700a211ac050833688d7053c2db822309d610e42e98583251e12049f492f900f60b7c5928aa706c2188a1edc27f005e5064702840107b6375c30c91f887b710e42c1925708ee01ec1ed83d99f3a052213fc0232659002e21c85d3059e506423585b70446002c0c080a1141e072413f400b88d600bc032842f283216e46ca8ea51c0a3e44054876f0eda0f6400545b987c611aca0c85b7044610bc2e985b90c424be420a8aa70c6608ec3d980110c8f08ec03d83672aa22cea319c3e3283218842db82230c47095497c841516391886a0c8d2f1b963e442d6d035267911ae21c85d3059e00bc21794190c4206042358ea51c0a3b2c0b0807b047a14b2235d4190b5a5064217802f0c4207243b087830f861e940c0846b0a5b008c29691da88d7372c6318dd71f1e00242354621902638146e5918b0c331e0c3e186188beb10e412a91db0022066a2dcc11f02a234bc63c8dca8a8b17dc1e78a1715f2095404f452d84aa008c3748c37203217dc57c41c982d20722105c1290415138621c91530a31132e16a93b8885f50648818811114a443403d4337a5f210ba028c3e325f20142140c20d05021e5c1b483710fd21aac19b44c988f211f4424444b84b610265fe801123b50d6623d8145087a095493786c5226e4564407880d09ae1f243c983591d950f262968a788583156c705404f995e36e2014d4190052013c6c991b11cd1013e0149419009e3bb43048e031cd218dc2e983e308020b0428d8ec8858300bca0c90431efe1dd48df8f3880a75064029427f889e50646ca8ea51d9610241e4402989160b0401483e308964be4a0c807b04fe132211cc43d23b2025c0a5823884ff18dc2e994190c920514265825723b2504c0a5827e899746c469744c98c6e174ca0c91750c92204422d84c90ee63e446b244c9a45213846ca427f8d8a09fa225c637005e174ca0c8609080245d423d8649100e2034216845b1efa3e1c7d48e051f021d8453c83eb09ae223c8c5852d04b6057c2d28dd71b964a94315903d023e1f6c08c42c1809e50641608d73236200a2160d419009e10042458647087a01ec8ee8e9119120bc475a84e11ddd014e7c88d72805317942458028809f09ec02791cb0c8d0146a0c83e3082a0274029404f809e10f402885d3283201ec12a833b24de19f400e825b1f021e0c143c7c3029109fea0c864904fe116ca1b404f84f650641f1804f082a4be411185b700f60a0e12a823d1639013e028827b0802013a028c40100a1014e11185b7144d01462f291cf0051013e028828309920954143941900f618d4011843d0ba60f8c7f180830c0e047c04990190bee162422591c70d721bac4fb86530cea08445998053111a013a143c635087a174c017844f04b6188c14382a705b60b04a19404f80a6013c26544c98506014431a843d0ba60f8c22d830f050e096c319859517f90a1ea0c802f089e3e043c487852096205c1f58287058308ec8314287804610f47f180830c0e024c80c86eb0bee19d414585b917e10a0e02886350096008c21e85d3283217d47ec8fe30106047c04982c10b120a1c12d86231f020a9c3c487852096205c1f5807b203217dc225828b0b720a0c349867714020bb6a13865685072dc41418bf9198a2fea143c43d004617d404180930c6a0b042c48fe3023e3f6402885d3283201ec80c844b0cc20bb400e82870d06014ca71444b9e7e3b447a2855d08950bb6176827d16e10bb67c08785102e0fac2dc8b9d174a1c545d142c1887a008c2fa808301263f8c178815680a318d431080510fb6095487d405180a210f438282f10c42095421e85d30c0e336c87d4051887a188431a80230bea020c04980510fb643ea028c5d30c6a0bb416085f50c4213b42a280510cc221fc264405180a221fc26686618cee0072176c2ed0b11195e33184f70ca6167a326c6b30e621baa324d3bb29a5191e1f1941928c6380c6f2941922ea203c30fc7c90c33052403d45ad847a01ea014d4191cda16b42da8609005116b62d685b482030b6c08086ea8b5b506430c85ad1a891866a0c8e69087a10043068e33195e01ec8ee8e248c1b45d44068fa90f26201c7bc847b09c2313c73582f11c4917fe8eb89f48bfb084471f45f780f60cd4a598eb48baf509c7f445b7842a08446b9427f88f6100413f4029a8320f8c6a292f90052465a2dad4191b7116b60148e690b5a390a2d8c47b04fd16b623d91428b47175c7fd40d1848603422ccc7830ec1008601085b486db1b241b643a98252160c92b4217842e0ea4146455189b253022a0c635145514fea2191028a7b41843e0452fa87e36f2194c4390ba618dc1378253235a4f8c87a8c370cfa16540f083288a57161c917451b8132146a291c5870a450ca613792bd06524b3228dc63704de094c85492bd057216541dd83c71f6618ac22d86bf0e1501360b7804c8a0b02a409580c4894702a4251420b8152082a27fc77507df116c0178f7d1f0e02343b0825b02be18b41f7910089fb053487b44d18ba6)) (q (ReplayFast.packedGroup 6 0x48c18594470252511c0908dca86170124148805d03060124a238123061601ec7128e6b02c636e412490c0870b481411f800508bd0c2e07d81830246012402e807b288e0604185809f070a01ac3be87c9029219221c2c07b1b9637940b08211047a0e8c5078a1101d2285a185c183009207b622c830b0c8d01760c18049288e048c07d8e331896017430482911d6a01ec7658181047a05bc296405d81f6048c0c18049288e375ca9f81830092116417180fb0246375c0c18049288e312c719866d1d950126091818301f612bc268860908e239a477680491d46058483683850ba610f4844818105da01ec54d867b14350126257812300f604dc07d812308e239a40c184d10c123bb410884af087a0bc403d823d03da3ce40b483a30ba6422427984f51a0229340118459006e068ca3e819f0aae3cfc07084130eaa01749c585ab0cd2088434f86df063e01220f6c7b70f6a1f0c7be81ed000a0f6a238c18320da19cc0c185d309a210f484480230c1212bc0918459006e03ec176838508262d2c2d584711f1a13dc16d860725e201d419a83cf15a519ce257812309a201ec09f843d05e2060c2e9908909aa182433983d91ddd1346257812303061a247348e03026a41b426881691e71134679c845319fa340422c803713fe47bc1fe8005169616ac90284971dda18dc2684689830641b4344468d85aa031a344c4af02722b7425781231c0a1a0e26b86738aba3a22257c12301f63b2433984ae8cf708f433cc07515f519ce09180fb0c123ad4330c07b07b30f6489b44af824603ec6eb8add1d91048e07d81230c12466c33082910ce212bc1eac40b26360844a1f880f07aa3952338d2331c6d198607d818308b2048c8cd866120da48cc2978e72895f102c25746618c1238b4205821110ba169497746538f6e1ed43d28f7d258514be20594a88247060c07d8661233614bca2386710816048c3298e208247102c09189fe8ce3312c98d8811114a1f2c717452fa336060c330845901f60b8c205852f1b6119b69a6806a8cd716042a14661830641b48cd80fb0cc219ac336851b1ce519b64fe924c8cd703ec8cd86610a3636f2330ce3506b238da329c13b1f59146e205943e89a309bc323909104a61bfca11446ba636401c8864359881640ba10ed0bd277906ee09f82d5111e11ec0dd41cd832229ca0c1c0fb039a002c0c18255004618247718ec31cba01ec11e821d05224ea478f8181062705a4296421d80163b0c771807b074608f412a8f1d043a0f3c7928b6d0d96509c7f48b72843b002c12a843d19d6339c31a850106b1060e0058ec31cba37dc10e8ee300f608fc108800b074604ec038877d0eea412c7be8183050a3c9412d84d11e3e47e40029204843b002c6738637065209bc1298f1d233e04f492685950ef63ecc7d4845b28260c4c78f41cd81f6002c0fd919b26ce441c220909b0ace0b8c72f40fba20a146c0e6906d01f6511c10e807b0c9219ac23546499c86379477781c51d21087613d80a3043917462ad846881f7146c01b84131696124424b8755039a002c03d85d10c9203ec329906d04921984335d10d0cc71df43e481488cc339347768fab1ddd194e8368de51c06382c0148e048c9333f452b8bb503cd174601b84131696124424b84590eaa41b413d80a301f6191a138c47b22b107368cd851b039a511c2f28a4b006e41b420987551696125c24880fb0c6604a410e85b50cc108762098037169612443aa849701f611641f985830872174c31b914d043a402c13883bb0ba241ea319cdbd1b861486205935c88d3135c958427384b611a20e6c6330a3609cc32481cd0cc616d429086608c93073432945b9848653920e6c5e51496116401b85d30c6e026497380f70826017c5a5815b043a125c8058271077618bc1cc81cc84e718cc28d864904e616e4331ca7f1c8916e62da85b884e700dc2098b4b092e11641f980f70bca292c31b8099229a402c1dd827302ee08ec0e6811f0cc327f4038464988921924329c5b517a1192601b84131696125c22c83f301ee179452586370132453480583bb04e605dc0ea823b0aae4eba319c51b08b218cc209938b0b4a466c6d9840b291d03ee22c83f30b5618d42c383bf01f6150a319c51b08b2174c31b92e70132179452580370c65191e31b8253257a1f6c84846338eee104c008914d1696087424b8271233d146e005851b0c663b8c6fb861f847e01b430f877c8c67002c28d86190b6a2912310cadd1e3918668cd8db68b73102ca0345b5849208fc71f427384e60eec15c454589ae051461d45018ba6116c28082a68a43051c0988e2081af0b5488684b901ae1de2235cdb91b96381409580a902924c5c43d442f842208f466443e9887a09541f4814b01090fa621e83e8805305141d286cb215e4aa4191400b801609ec05183e3065200a21edcec923f23ce219bc56328bd07161248780809f04cc6e5400b805210bca0c83e3001607146dc8337087213ac6dc814f1c86013c9c08fe31c6601ec16a83a3026e09fc55e8c931e0509fe21c82df0d0e1b9429041c58016506472185d3087210bc005827f0b6a0b3ca0c8255186e39ac1ed8d451c66389473880e5075a07121edc42f001609fc2da825528320f8c2e9815123b6004497c8415044616dc5538647163909fe005842f283216d4029c07b0ba6) (q (ReplayFast.packedGroup 6 0x4ac748412384f6028c2804055808a01ec02480551b26048c1ec8d728247012402280551b2602dc21e91a309aa095c87a84d10d8a047c1384101881e45d202ac0b702462b2c0c48049087a468c22c85d304aa06c430180110bf2476c0d581c302020c3c02a4189816e2b2c02280b7087a468c278852d024601ec0c4814b09e613d402485b708b2174c12a91db001a00445fe825b05b60ff41f983f70b521874334833b0cfa181216dc2db004e114c972903501190b6e721823d1f09062602480b7087a174c05082550bf241a40424123816e09ec051843d08b2095c87a82db22ee468c0c48657016e09ec05184d10312011421e825722ee43d433e84590ba618dc97391a32322052c2d4862d0c52238c2a0802704b614b4229808d0f0a40a409183fd07ee003491182971671150602280b7087a39a4719840f0c1914b68d88e6a808b002c29680450522426c9b3452d8ba602dc2f28a4b008a140402484e9887a468ca0884e9087a09540d88c39002202840a891da8a0310f48d184590522174c31b825721ea4b9c61b8ead0b524142258c8292052039441d4487a6ce11246a344118ace512a1e8c0e5004e32b2176c0e51da5044e2b59106808b0114089800b0092466c6a14283828a3a22089c0b70bca292c0898189008a002c14191b11c82083c11e905a8507393c9d18e3e831310f42e9845b054e0c3c31b825725ce16b2089c045016e0124005818905da088c97c84150226083c14142ed8016011484d80b705da3c9c72f8411042a2d44922816f03f628fc74f42ed808a0bb405b825705e318dc1e890a885db02dc21e825722ee43d431b800b008a062484d92bd04de42a426186b903b216540a58fe90c5607ec3998567056a0bb410482d503dd0bb63e4882d1d6506267838e4f01f63952089cee506b23b9a022c0b7087a011418782f10a5a116402485d3092609542438c39002e004405083fb23b615f42c681ab0a9d011605b8045020310f48d182ed087a468c22c8255067650cc31a8100808b01242968045022635d410881888227012402280b70a02044ca2691068227052c21e91a308b2179452585d30c6a161c97382550676476c97193190cfa003408991910b524c2c1fb862909621ccc0e84501809214b4111804501421504a268501079e162419a8b2e8a03359c218c3591ad106261ac8d76808b14b405b843d234611642f28a4b0092174c0228189061e09542438c390c0600448ed81c303560156a66850100aa124c61784308c0702842fec157010916c60be87050a9d16b628080548b1b189c74591c68313011405b843d234611640c4863502020bb412a94328313011405b843d23460bb419d40558c063fa4a2c404580aa18d405b843d234613c42968049081a06242c68d75008a16b22c6c40d294e4d942ac8565089239fa185c14528a9015605b85d3087a163402a867d1f2d015605b843d234611642e992e70bca292c2c6852d0616047c27880492322163c666862900aa16c42fd87330c9a4114042800d01424c2c1fb82df09620ff40e8815f02262ab472a85fd088a2d441ac8e528b6310f4637458d867602da185c4590ba64b9c05b843d234614b426a85e51496163430194590cfa46442c7862d04b60c2c0c492df0b5b394c11e8e448b1b095405b452d816e179452584d108b2174c31b92e7087a095c8d1945905b6180c33e86eb0a02195c21e94590c0619f42f28a4b140113de2b394a089a310f4261430b881a1b142d840b7816e0124185800b1b0e46c472e44af804a0fea238c5a90c510c2e05b8049061611c422c8d2f288e372c207821505c638146dc85ad25c911c60248471016e0c2ca238d5500f6351409787cb0eea0a448308d9488e30c2ca23840f03d90c2e05b804906160ca669791b11b710c2e02480b706162b746c9430b861602dc8358811114a464c02e430b816e103c12990a903b23364124807a83db04a44ff416582d204ec19b40b78092002c0b280b71a5a07b453f8d7083db11c405bc1ed02ca012405b845905c648cc69941ed881602dc0b2804903da52fc14891cf1aed07b60f680b682cb0c2c0b280b70092002c20882151b6e4b9481488290652088c04e8a2b052218d46fd8d111c010ca6238830ba46610440b280b708b2085461e82e31b79059618580b7001612bc222832902ca4f7c72044af861602dc00584af052239849d18ee6895f0c2c238c0b706531794525832886170c2c20880b703da0a448d891cf1c8d07b614881ec816f102c0248471016e4c6c7dd882925ea351a185c411297d02de05b830a88e30c3418540b7842a104483591af101e20444ff80050f921dcc0f780b710750c2e024830b1a624f7c6dd430b80920c2c04e8471042a088c9ef8a2b0c6a370c2b2910688e30124189d19b1a490c2e1858359081a18dc8d8906b1b7a3eec41494c3188a370a185c04906b234cc692840b089218dc98d8fbb1052497c6228d3883070514aa6416588222e12091c21525c903ee0138a230822059202ecadd1dd9014e22294e48093060c0918049288e0c2c304805d00a6390a02ec0fb0306048c024944700ba0c2c148831303021634273807b149a182421c84590ba60584209875507e60b9c7568255186e181c1e783350d0a0b5458143138522060403d86091c4a3a44752823d06250c2e02e81830092) (ReplayFast.packedGroup 6 0xa40a888131b3201ec107823d04aa17648ed85f5002213ac16a80f504fe2c62014c00b1e7a00a403d40ad85ee1c440e186f50696050c2d78db900f60e942fd825b04c6097c03d85d9047e002c886877d0eea1de482590d3051a08340568e25029a13ac15e8e99072629c40da8bf6815b018c1508f7908a204bca1d85cf0c4e05b405682d28c4f31fc64184c98eba0b5405484c9018917ee03d85d71b710af6275814d00f6002c15e45d7a21a3ed414445af85ee070c1a5814308a21bd43888265207e01ec1d2823d1e1a01ec005815f02de372c0a684eb057b53e413f83930579132e1218dc482870d2c0e182f700f6132c73481431b71132e81f80291c050d2e0e186f505ee048c388834b1c7e37942da8e43001601b43ba93471d22132c0bb870d0b5e38fa265c4eb029a38fc00594f904fe0e4c0a082d5158d0d2e09182f71bca0d2c77641c385ee048c0058ef31cde3824229823f23261df43ba87c9038601ec1d293471d52132c0af8fff2025132ea7c832d0282132a0e1c00b047e070c03d458d881a4dca2afc40d26c9150621e82550bb20cec30291c70d723fa217bc5210016445417b452d982e52b45f341238246025c1f4429789ae3a22091c2970a5a048c21c807b05aa38140058e090dea1c440f48c25237a2f32296c2970016048caad84390e2218cc0f485211c2a102c9ef931b1a66203c4038fbb0ec63e1c41491ff08c237ec209914d1812082438c85c486530534275858c852f0a5c03d82490a820a5c194852d1b290ca63888123052e002c03d855f049210e40f483288b5f053427582d50282163613f8ac686531bd4194455f8492002c73791b11b321506280814120f1140612483fd229a0824260c2d5221a3dc40f9432984a62e2a15ec2d517990a5e14b80990a420ca214bc00b0a4239541248297088e2ebc205950f1a910a5e6d393df1cf907a695d87071fe23162091c12303d20af40058e051c121bd414b41e9857a07a479c807b08d309240f341e9857a11a437a807b04921c440058253170207a45c5429781320a5c53844a98d9618aa234c2bd00163cf41a5c14300f50af6091800b057a0d2a1bcd17f279a471a1a5c2970696445470a434b8132506c1ac8e10857b048c04c800b052e0af4194ce550492094c51a42f7a33639f215ec09928360af48cd8e76857b157c234429781321c44a5687071fe24f3432785010d460aea0e5c3611799070e3288f3c8247048c0e1807b06524434124877904a63eec51a906b0396364c6ca855b16f9070e3888673220d048e388800b024601ec129832904922e040e181e9a84e1c1a0e1c7111712175c5c04143828e1b2c6ec41238e22002c0a181230a821402091c1430e22002c091870d0e0e0bdc7e1865d284e16bc573412382861c440058c2b0246102c33384150952189c2eb85d904a645e432b8f5d052e335c1fd414380161c44326814306f23fe415e414380161c44326827b01460c7434986730b1a3fdc33a8fd11ff2473437582eb0cba1ae435b85af0bf608dc00d81c30696046c8ce81e90286130456d41c3838607a22fdc7111ff217ec60784c1278d16362c684c1081619aa339d44d0abe15948d88e7283d32df45e281e9167d19ae6038bdd0e2e30221a7c47b1e790d265eb834917890d2e1a78ab916ba0d2c5b3434f8cd60d841a78baa8cd72b341a48ac48a833fc42a04123824619ac392871d185919ae0918bf70e322fca333cbdd180a1c6c604465995de1c645794657856a4a6c57346519f563d0a326c70d0e0e0ba43279002839b2abc0e68a90891f15ec247438d871a49b2208c4f908210db6122836c8c8f1034a1f45698ad21c9a31bc43903350dfe2c0837e8c63199c31840d9801e036201cc03920e1127622b849c86eb10e41ba40b189da02c20d0c561034118d603287dc8c6319648fb462f84862e3a316c00b18d9164e17b85928937072c54b42cb80ca0b2a058c0b1093505ce0b98f1c80ab395402a807a8c57051c8b546298b0603dc7fd84d28c4f194432e86ea8c47027c532460d83f63b0a27acdef231a3c1a263c4c70d42439224fc3a509e911ce7968add1c01036623980d880a73c9470080531e65036606c849e8ba7104c33545ad806e104c61f4045808a16b42e98ab51d95180e0e495491c6517e622c803705b6104c2d59404808b0114ab58ed08ba7158c2ad8ec88b5b15ac868855f1da516a62d4855b0aca3bba2d4cef70abe3bb22cac40f1ae5163660b8c150e2e2f9a1bcca5506f229ba2a0c54114a9151e87c807a8a8329b438d8a708a0329bc536872114a913d65e98bb7069a2fd2024c5ab009113ce0368e0a89d3102c9d244d1839e3bd40eb42f198362fac60c871717d10b6e34c9444858350949e785470405013e027807a85370e641ca862e809f480c0278e028523380c1608e0483631bf42bf87568247305c609871b17cd02de05b8b690f9a2ee41a48bd4816f0e6c5d68b6880ab15842ac8ebe809350948fe8b4a808b300c14d400b808a01ec0058055016e048c1488f1f0092361c10a8e5d081e491476192491dc6088c11e86228247011400580551e3a02dc03d825502460bc40d84123801601540228e5d028a048c0d8c3d91dc5048e02a8045001602dc2e9843d058e3c7c0248d87004e130c0a586311d85015602480b700aa048c2e984e88313)))) (q (q (ReplayFast.packedGroup 6 0x5a441f434ba752180c0c08afc869304dc9a242a1848a01ea06bc14101ad036600d80d881d303a4150919b1c8d0ca600c86128587084414342bf812653420f4c3d303d10a8607482a1233639ea150c25f01d10a1e1e982231685097e205927483d3104c96a41cb88924dda0b2c24704223dca000c00122460afc1618f7482270d8c86e400184820002074ceef1e8a044c735816521e236544098f411dde3b2c72a824507460f4c1088bef170203a45a141659e823bbc6828d031c0a091c7d78d0d02ca3ec41fe840f08023d0c362877d1b2a3c7c2a9904b0b02116401b85d30b562d2c2f5839b092e171c14683bf214e16f404f873714d9070e1d1828d050e1f520d3c78b0595059612380eb1f61044e79c8eef00f63d04022d145296d00763888029003a011408981651d963bbc1d683cf034d05960898045005207a412f87110052044c02281e9039615ac0b281c283d3072c2b5804500521c442c481c28397044c022801d00521c4475b8e55079e0e940d3ce5504aa08f45b74165887a176412a82a10be9044e022801d0052044c7658e051dde3954108862e808b00740148711008a07a412b81651d9639541d38137034e13ac0a790470de209fc85e82d5160a2af20d3cecb1caa04dc3048d9501ca3a940d381cb033d069e1bd87b682cb07a40228257003a00a4388800b06520594275814f208e1bc485e95431f96395458283a715aa2dbc1b08bb682cb15ac3048e55074e04dc0b2856b06ee20bc3df81a70346039419dcd5902c235220b2c60902c90ca60f48609003a00a40058ed9059a35a20f4c045003a00a40898ecb1c0a39540f484eb027601ac3be87c90016341421c827b014617641299207058a181422e86dd0dca27fc05986690b1e092416a943103e507a600e81131c0a00a47658e55027601ac3bd87bb074e011475281cb0346155c0f442ed88aa48420f4ce051caa3a940e58ecb027601ac3ba8f790872054c449941f09aa0cb428f86e504a6508490341cb9d96058473541138226072a064c13b0191072e00e80290016376c76c942f1ca9033e2b5816113f60dda02dd09d00d5011600e80290e2201142c4805b0c12033c12b8609087a1c4472a83a717ce0c8454681cb182a1b2c1768d9c83972df47f783490d723fa48d641659d62369c5648e7c819f00a400e800b1db23b2c769858d1ad1016e00e805b1e722b74702405b80160074067805b02ca0d4c7064165803a033c005816500b5033e01487110b12011400e8ecb14ca026c0fd8413015b102c5ff405b9c2a3d349268f65104e033a00ec0290e2248cc00e80ad00b6072c1e781e904bf09540fcc14f08723f8c25f41e98e220cd403d825508721c4400586af28de158c7798ea921b648c20e5d23300520074056805b03961c4419a83cf0dea10e400581e88397158c388800b1de638241d681cb1d5213ac12f8329047601b43bd807b079e1eec09d9461034e057c19d81f922fe4aec9e6920c83f31c4452c8ad903f2143c6158be1063a02ec5dd433b97da3fc427043298872002c357807b079e090c5ba425f80163bcc1d685630e22097c11d806d0ef61eec03d83cf0276518429a832914aa2b545f181f90956333a194c7110385097e1d6871100f60f3c1218b6e8397540c7ee8ac280b702b400e8563246600a4388800b00f60e9c02d860903961bd421c800b04ae1abc03d825f09d6053c823827f0de242f49de8ad916ea0d845dd425f80f6002c09b860303020d2c19d41cb9b3204dc0e5405b801648cc00e80ad005201ec19486f5074e1c44129807b0872002c357805b04be05a41248db8869710e43578a9f0a26347a19dc60303020ceca568b0c8677180c0c08b10865338240918e6e815b00742b180290e2216240e1801d246601ec1d380290e2216242b1800b065210f412b86af015a3cf437a8bed1cd205a410e8b10815b1c44005807b074e158c056813f0c12002c6cc81cb839639ba194c01d246601ec1d380290e2216242b1800b015a158c0058f3d1c12135c09f86cb22d5072e0b493ef1f120cda056c6f50a59007691980290e22002c76786f5065210e400e8eb500f60f3c2fb8bf70e1a45fc95d80ac803b00a491983290872002c76786f50e2201ec1a582570d5e016c21c82570bb2181436e833b0cfa0074a10826d23421f5c0a78af304fe072a1a5c71100163b3c37a83291bae094c03d84390016092402d43298e221624022800b1d9e1bd42968c1722fe3fc45eb8c15068e01ea17bc14f057b04dc56a42a18a2618120f4c1e917ed0a5e21c806d00d608ec08f9459218d098e11f902c84bf2c5c10e8bf6841b049454a41c3879e0cd45f3416d82720a5a0b2c1350191050ea1684668247059409d8df4815b3fc41748c91093d016e3578b8a8053002c09182f700523d0c7358eef04ca39541d2823d0996381402d88131892365202dceef0e22395411e83a5001609542a0805b16dd00a617b81230e22002c05680290dea050c0b6815100f60e942048151279a09541f485f517ee411c0da86f082db1bd4388816d04b615020b6c711001601ec1d2816d279a016c5fb416d974252b45cd414380521bd4056843d05ee048c388800b0286054471f825507d217d4357904709d643f416a827f036a0ca45b0835b1775050e2d48eed09ae0a0c71f4029815a0bdc091800b1de6) (ReplayFast.packedGroup 6 0x29ac7f2939483430684a319419085e37ba0d0c5870016206c20580d48313062471f840b0016206ca0c8ee71dca156423d854483130624a3194191bf637bc0ce8df88313002c40d941903124ddc2ac85b91ca906262dc8f0681f7010407d8e4d1e4a002c7a58401229d03ee0d0807b0b0e10e4371939f01f63794771818908023edc83c40fb80f6002c07d94631c1237dc2d381490422170a07dc58708721b8c9cf800b0252090c83c84011cba03ec78f41a1801606820dec40122ea457c9cb41a18a8e01ec0d094631bca38246fb92411b7106860d08ee309163bb20d0c2430c4201ac3ba8f7d080240240d09065069d068623d8e6881f701ac3ba8f7d20c23a4474e90651d5103a65418070808303a40208e4d03fa07141568ef101f63ae472483691af250647748561088a331c66581bd1d26068429b83311e0106f62c0925508ee06f2156c0fb1d723be491d8ef081f703ec7788e49102635e42c28e3f055a065474942ad881a111489740fb9de23be41568d7901f63922156cef11df20ab49608ee8855b156426b83ff061638fa0e2c0e9008207f472681c51d720ab41ac8d7906d33bc42b083691c910d667788eb90ac2027ca0c8ee90b02104c2058a5a838b07f40208e4d01d20ab477885851bd6111472481c51af202741ac8abf1d250d6671f8deb029a50ac1a241c5a8323ba42c2840b1c7e0d640e28e9286b3104c07b814d1c7e29ec96e42ad81d201040fe8ef11df22efc6f541fd81d2010472682ad06d60e0c91981fc8663121402341fd86623bb47218eb503fa35cc9f78785205216549c741fd88761604051802306b2137c748814f24aa4ea40fe847704763bcca7083e086b3390c229843b1d6a028c1cd8e9122b6172477981fd00320d621cdc43b0b02028c0a7925503fa11dc77983e10b92469c4034331a466390c7718eb502d21d843c1901106610e0e074804106d648cc75a8e43196a32e403d802d88a6157426b90a1005a20f42e491a6805b05a426b90a1027e20f44238f7d103a469c3df91f92722023c29c85cd034600b4949838307410dae0748041055a48cc1b58d732362390a1b5d2c11dc610044098eed075a38fa1b4c16923650d8e34b83f8855b010407482ad246638fc6f28e431d6a093422f8005278a3792156c0e924660ab21a5c12b01524c6c867887a868b10349f942bf84b20f4c55b42ad81d201046f2824d1c9a0afc03687791f760ab48358d72855b38fc7218de5055a3a440a6824d00da1de47dd8585066200dc036877d0aa632ec0518faf224240541fe8ef308ee2d2c28e84910eaa4e72198d1031dc50cbea06806c857f010407492331c7e3bb46f28147049a01c43bd8fa918e90af69a5937b15410ab69a3877525c10106255804085435064143c40b239e37f2106cd3d02c634ea0eed4191b6d05960a690fd03a240341a2405181ee160c0a690fd29f23ff4156834480830afc07480510082077475381651d9a39b46cb93ef29621e0a0b2c165004607740c08e6d1d9a05a41eb834b06c63a9a0eec1651cda3b340b4814f00f6076e1d1813705aa076c85e879105b22af20edc14f28da2a4c54a8339264d05967368ecd1c0e030e11f845f22624a82020c0e900a239b42298f49057e05944098d9700823a9c0b780c28083014415f80e91e9205940208e6c8187103c988404188763d2403d8585273e1b1492a84771026365c0a88453041e0f5c020840f16a1010610780271e9216140af90fd29f2029419682d5008203840e8839b06d61cac3f94041808243b406141659cda381c0b28ea702de114c11f919307564a820b2ce071cda114c0738d97013a009c0b2815f20262a220b2cd97029a13ac9be85851a12341ca7c81d3039e0efc070807b0486050482b8a0d07fa07fc2d5917e81cf381c7368453047e464c3be87750f923df487f814d1c0e161487e800f047e01ec12c814126962acc9bd85ad01b1014607482bf050e0a847388ed102d209040738e0b00f60f3c2fb816503023aac028820c82cb3b4415f814f00f60f3c2fb82bc81cf090422f800502c9038e054812105aa55a486e836903b6077407380e306620cbc264436380f604941e98a9a86b30f4c28743338b920cca1a5c14f0302180c50e834a854316041e983630542143c1ac843b09d6495428f84770d8a14b6a4c83e083fb00dc2c0875508b20b6c0fe450f829e0604301867914350d660c0860316250a1e1ac828689c311dc06b435986b20afa1e4cdf728c60f7c4038f7d1f0e0f243b0437ba39639721acc3d3102609041bd42bf857e0d6425fce7523363cea1acc0e906b219820b6c55d02d912b611f81e6857f0afc255d23301d10f6e97c841518010b0e3768a6e857f0afc16143ad98ea210c8ba41a7834e4332143c5b7050d0d5e12084010422537c98a4353828a09c215fc3ad01d20afc1a98e6925823b240b48ec900f60e8c1e98b130f222fba1a9c07b0d9e09141e99323042212fc5c08c230e1e3d64a3a8bc906ae2baa15fc3ad06a639a478e802f057e12b41ed4353875a03a42558e5d057e18341a9807a897f29a453790bf23cd12ae03d82450d9e17c48c48864893f0afc1d6446797b61146a0c861888131e0c84a888e875b09041e9837b84b22e021b1c09f29a10d6e1ad863486c350647944227804e083c1eb822686b740742998f1a86a7)) (q (ReplayFast.packedGroup 6 0xb4ca4b87aa80a3160c20980f7009e1c440a6805109a2373c02f40518826013c3888051036a43ba075c6ed0a8e0a445fa8af12036305202bc04f00f61b241d2805320da1c44101858301f61b24388814100ae0da2029c1d100a63c84703844f00f603ac121910d06861dd47a382dd0bbe0fbc21f40eb9c0e01ec12191350686096c7a3845b0615014e02781d10afa019407b8711007a01ec03783a5048a1b2410180eb0232073c6e5812b00a6017c0d790ef035a0c7c14a8a6f07964dbc43e8e0904ca496c57f8103172d06be56a831f09a1014e09584f90afa149402981af038214545458bdf09a602ec18e8bb6835f04ac0c58ad514fa2b940da8fef0ada2a74562885502d60b440d741cf8afa03dc0bc814d00a2073a08cc3fd2a2903ae027807b048a1b2408c812901d50466027807b0d92074438883a5040613940bc814d0232050419e8aeb21662bc2101c6ed0a8e014c53741d181ee013c388820306a6381c79d8f411e42160c06c820b1d4d0366790802f14c63d0403d814d0282404c0af81cf03a243f4a3580d90fb6126a1a9c04f06be0d4c027871100f60914364836928c654521b4c14114de28240a686ec86a7013c1a9835f80f603ec6e58e05094637da07dc07b074a3ec415784cb02521df43ba80fb04b61fdc84b832d06d90d4e02783530b060d7c70283c907a6303a1afc14d0b06091c1974057829a1c44572805715e21c8c38a8ad515e606d43ed946a80af01ec0a68711074a091456a8ab9036a0e34a3580570cb10d4e388807b0dda151c1d286c900a5080e0278297009e1b1c10184f905871c4416142979c0e17447a0420389f2013c388807b0dda1b2c1d290f900a71b9c578404f852e080c4098093009e014c96080f70afa491c8cd8e671cf238ac1ff91dd1cb50a5e029804f04064b044098297081615fc04980f7248e50647118e5f23ba393a14bd19b009d080e027805304060a5ca0c8e4d001614940c5906d1c0233d467c8e671e6e09941a984f91cb6505c265806d24c60e7c1ce87750ade3df442a802b80563c4214bc04f28320a5c101800b00a641b4a77429780a641b402782030016506414b80530b42518c912847708f64d5c6fc4297809e5064101805306be0a5c8c68c551cbd0a5e2249419056e4bd4121882709ea3d9480886e3052d0d7e205804e86af1424062834d050d080e101804f00a650648368307a3363902143c4d9015227d48958509018203141da83070fd21e7494b4203809e014c101941920da0a1a1a9d41908e5080e029906d08ce013a075c0eb00e1013e029804f0126080c72683e900f63bc44098eed0d9e0d5c74884d906a50d5e2bf809301ee491a101c04f01260fa4027820310263cfc7a4807b0dda37240a283571d560d6626c827086af204c79f814502962bc2101c04f1026014c96082031e760d5c78e4203a58201ec1018f21069f11ec82e9136840715fc04980f7248e01ec20091dd11be3a9a027c053009e080c83683319dc6002c77991651c85080e0298203009e41b413bcdb91bee002c7048275a8c64902101d51d009e014c101807b048609d40058f4b1ce209949d6833084eb4d5c23b807b048632fa101c053009e41b410191f31e39080e101848b1cb9080e005903f1e7a122c79140e986be17b2027c05320da013c0748ef11bca3bcc771824d02cd03a6027805320da03a47038db91bee38241329463103103a6027805320da03a46868e6d1e42559492040e99e8e091c8e48f22809f09d402985df009e03a20d8c805059e06b428b85c081d309d4029906d1c9a3d2479f8f251c1639c4123844f09fe13ca027c5df08b641b437e913b154a080c13b804f100a063c0af81b119ce341c0398c8118ba091c09480e8809f44ec37e857d1e76380c7768cfd1e3a39a40278359048e33740af80e88067113c01942c9886a0b0624790b4836305ec2be835508b60b041df86a1036109d6029906d08b613e421f82e109da0b242ef82c702b60c2c12d827504ee0d3c1ac8e0b282e0cc21acc57d06aa1bf425083c5092a0c0a1a7c07b09f2195468384830dde2b7a198cf251c1644d4738430b8bbe4cc484b40538082014c173c09307d10ab62ac84d707fe5152056c4492a8d014e02980ad038b382c0c4d19b1b8502b60208e4d0312002c056418980163d2c81f8e70815b44548cd8e8480a7010402981890016556c9b340538082179402981891496104c07b858724e602b40e28e3f0312002ca178eff177e3bea056c04100a606242f28a4b082603dc2c39273015a071621c86e306fe071423b847f09024734302823b202907163718439082649cc28c84d3085a139c34f938b0b1e0b9a056c0410312161c02980410826002c05684470b6a5392056c0ad061a3d32056c445015a53942ac82431e3106260c4858700f6071421c86e303fb4e7c32441c580ba37920c4c00b03123814704858700f6068421c86e3273e372c6dc80a902564ffa0d0c6611c0506262c380d508721b8c9cf807b0252090c331807081f739bc75493471e85035603d800b01aa0f6481f8e6881ab0f6479e405381aa03ec66a9419282e014a06ac04101f61794525800b103603dc0c5803d03121b8c1bf93890342102c06a8de31bda0f7c40788071f761d8c7c38829038903562c380d4838b169ca2094c507ce16fc6148a8f0622) (q (ReplayFast.packedGroup 6 0xd4e0a5924286634ce40d0d1b1034106261988189081a002caaa41af881a529a0c4c18900a7014c9b34189866206bc206820707be3eec41494c303110d0e24985548663445419890a5236239da198d1151c22168494a432f888e4a52194c15f01c23782193d4191fea37fa186c43b059e176c22c81511b0615e4818837d05ea12640c742e788ae42ec0a8822f845e0b9a185d4191b190bf621d82cf061e15d42ed8ffb24a90bee10a8aa2845f053c27580b30876115c249857518ca08bc839923f06f90b9e21d84570926139417d868b05a20a9c44d8399264205fc17e956e85bb053c26286f085af1b8c169c63b04ed0b462ba9398858750646fe42bfaa624bd215bd3ad1b7d0a860bc94f8852f1a641b14263827e04cc625406188920182016c13f04c600b214ad4191b1d0a466a08d61080a3542144c14502723582106c1c90419034e0b080d284ef1764aa74213890a084a13ac1e104650896350822484c71b1c25b4213888a156468b420b9c52002c71342039cca002c73141fd9c72002c71d411184a24af4261811105c107a612b843d0bf9074612b8fcf2089073e25886648397052c20341c784a6471a0e0d123204e3c6a0dfc3d3037e2a6c03a8a1a837f0f4c57d41b5a93e099443587d907d906ae36783e122b2203c20e9476812704fc2ae809281d7090c1228e0681b30844a3a409382d2375497e405d84b61694316404b88864baa014c02900960174049800b01b2204c073d1151bd90366049910500ba012c014840b0126002c2d093f71bcd03561498bbc81270174014804b01aa204c04940d580ba012c71f840b07be3eec4148465089239241948e448127466c6d9405d8052012c6f2802301261ba402580291bca008c049805d1c7e204c77688df1de102b6a878063856e01862238e4a80bb10043bb8ee2805300a4025846b1c7d00a6014805100ba161402580691c7e0184031863f08721b8c9d681fc80c3012c2da91c91dc50176025805c80af1114056404f85aa050405f404b809e012c02b8061102616849b3406f829a0cf494f91b480c329fc02bc04f0052012c31f80511026187c6dc8e090dc6204c2c28439273e372c054826500ae41b496d8e0480af09d46fb404b809e002c0258813260e015a025c029009e002c030804b00a101b6123901480c3013c409806128321864030804f1026002c983800b00de5392030c04f00c2018e01480510016012e40982590b0a00dc22c82db0bbe012c02384130eaa125c2d5938b077e186c30e8233002216b411083270c521b6c3a94061809e204c0058259260e036406a85df0016381c7368ea71e42018c03680a9226a00bc3bc80610ebd0356027858301ee204c005930704b201ec014803d01aa002c03d8051100a06ac197907f057d035600584f9031601441e980d50e2206ac0e08b6d150a2dec57d839f0ae6216c94b40d9809e002c4098259260e03dc2c181b501d6381c7368f4101ce03620dac02922760142075c583029a002c40980d587a62dec1978db907923812027c0d52582013c07581b5001650e49b341b5809e03ac205919b1cea0904108931505aa394a075c0d50126008c374804f00de06fa06ac0eb009e03540d7d19b1b75035602780eb01aa06b68cd81a1a22a39da06ac0eb009e002c06a84491fe65392075c0eb009e11449b3906d00a503ae186804e81ab2f6c73a405784b252ea027c04f258201ec11e86611e3a08442008cc880a319140058642809f068406a807b009e0f64701404f847e01ec036877d095a1f248258553021e3cea014c05100ae013c836802880af014402b800b01d60466a0c94ee81d70144198805780a2002c027805701d6204ca0c81191b6e399472784470b71046608c82652832204c0d68def047a0a243ea87d30f863df478880052ad106b62da816580da1df43ba87c91efa3ffc7884119a832204c6ff8f0b04862f42081c477241103ee2bc817929f20ce427e405780a20b9c0759419009e014400580571b6e397c732856504c5015e0759419009e0144005844900ae37e46ff8c9904ca20b482582891bdd015ea0c80fb04ca015c2eb8f0681f7133c79540eb81d60b9c02840eb80a2002c13b837b207e099c8e740578aca072a029c449088a36f2028c0eb00ae204c0298ef9009e01440e38e4880a7013c075805710261c4471f86ed0d92014a075c49f00a2013c02b92c11026024c38894191e522a2437686cb14dd015e028805701d65064774804f20da148477e40eb80ae03ac0288db30892013c1e9840b2636148460088071f7637a42098f7d1f0e20a42be8de324be0fac9cb8de70b4a37b4272845b0bbe0a9c109862c81d7541c028405780ae0144075919b1b7d03ae0288057009e0a848368c470a4239ea02bc05103d2015c228805080af2f6c028c05700a23bc402788131dda1b1c07d4057809e0144778807b0d92379412682d680a3014440980571e76013c388807b0d96204c37680ea81f7024c16140eb812629ba02bc0510126013c409871100f61bb4a8c405387a6308a028c0511cda01446dc804f00f6091482a4051809e014c83680511c0e3d0414b8f3b00ae3a9c094866c80af08fc2c1906d1e82114c20980f700da1df43ba904b0f923df487f816480a3013c029906d0e2201ec1d282450d92015c70280eb00a2372c054816f0256) (ReplayFast.packedGroup 6 0x81c6af4189a3ba34ea098c0ad0096010c0988132830b00fcaaa8a8703fd04ce8a08d2a8263010c02580ad026234c401f8d9e8263102caaa88df1a6904661259514815b012c11c80ac81bf48ac2959511057229d40e940ad808602b4205800b0232037c6988d2b033a34ca06fc00b01bd0466a0c80df150e34b206fd3d901bd039e6a690611b4d02c66ce90611a8d02b6021840b001602ec05680b101bf229c02d94fc81975064696805b1b1d02ee6938d5d0252016a058cd3123ba34aa056cdcd026204cc695406188ee1b1400c852c8097010c8cd8d3e8087010c0d8804301961394030804b08760c24058404b819615d4021804b1c9a018402886230ad6466c716406181961394051857900c2116c83980ad0876360c18784b5054d02b6065857909ca010c20680ad08ee4d7c4038f7901be4894543910f082e11240af8db3231e387a056c043013a032c272857900c2116c839887d0096028c06f849305a2014464f836b14be03c47eb89f101762922030c0cb0af21394021804b081a018408c922508ca11dc4138d831eca039c035811f0a3a443c59182d08097010c02582c126cd018e31f80408097032c02580630876028c2728577015a061422d8805031e1bf4167907301b611bc25285db27421d4c1be838b14cd061606580430096018c058c0a3045e0462056c0cb0aee1394031843b0146146437080ad08b60b3c83982c8815b032c2728063087615dc28c86e10086012c051811908ae02c4839830480c7010c0d880cb00c6063c021849301bd018e02181af01ce012c2068063015a0afc1268eb88163115c272849926b202c485681850a99018e0e780628097010c0d780cb009606240d8c2c10abd062620680a31b0611dc15b81d68097032c2c28711008606bc206809d00960b04020922508ca11dc4138f651c7e0b943a281b1031236cc0e78bae85cb14740d8c11f029a01ac6f48db30696371a025c043013a032c20681b108ee0b940c792250926012a172d35f1f7620a420680e7114e047c19792651c9506c60658043035e06c431f880502be063c71f8493060d06c602180cb1c7e161405181b10dc21b6c172845b100a063c37e835502be0d8c183d4191bc639040a092c685cb010c06581af09ca1614206806101ce046423280ad104a443c86a81ce836313942c2840d0a3a146408f84290362018472880e6839f36cc1268e4880c7018c6d941af8086002c0d781cf0abd06be00594190196010c20680a3035e0b940508e3f045e0dd40fd8e4105be485409b82d51d1e053c4fc42e5801610346c1847703af018491241af801650640658043035e4eb477541af835e032c02193ad283210346f181fb1c823154a9883771c9906be06584e50872002ca0c8043081a15e471f81af1bda3bac62a8141114e11dc28c86dd05a2496434541af819615e427284392832010c20693ad1bc6045640491268197032c02181d7081a466ca548e2c8197032c0218cc1197a103472291150229032e0658043081a0b049fb40cb808650641b4832901960c1a06fc04b26cd032e2be94190a4a10340518493193e16c40d780650892009c1b68e4d00a215941aa8eb3249646cc41388251052032c8088f7d01be40a41ee932b25ca11dc0fb8381062202ec17280f1099a3f5c5e0436d88923b7c0af8b7f1f8106be2be84930b62327c0518e4918e606bc9b3906b0aca10644078e4d0aa61bf476f85e902f61b1418183bf20cd0da6021800b0653103403093f6858311242228e4683af466c72241cf888e111477f418983a60ca40eb41718c761b8c30085810c0a51645a285190b22168a021c18900860b048d8836906da10340e7817127c9073e00581cf1cf90db692485e5222a07f21b4c18900860b048d883690c8e103473d912d1ca90da61288671066310ec0a8926a85830b04051818900864424272843b222a506419882e1045e3992198c45b08ae3992160c1890086028c272843b06120b0217ac57509ca443c8928f6b05a10b06884822f066207ea15bc43b02a240c46c1867f0af2139422d82cf20e60b0417a40438312103402182b72aaa002c1b493df06da4454a1f8e3a86db002c2068ff51cf90da620695550016015c21c8465244a209c23b8f65075201aa15bc04300a5077621c82d68087062420681dd2aaa50640058043056e103421c84e51a36209c2ba8808856f4eb47324043881a555421c84e50892009c5bf8fc102be0adc04d85750d16010c0fd84150326296a15bc40d0892555421c84e50af2202498e41dd86d206249ef82b703b90dae43e868b0926512464f80f086d344548cd95711b8210341ef880f0aa61d8c9b381af042a10642f485c5040e1c7c6e14363893219a485a847086bf1b1c92f84190bd10d162b28c108343459c0ec8f9e83130d7c1a281a103120d8c1b5923306d10dae04b800b081a0f7c8178fbb1052530ca6886391cfd0d8e0c481a1068a0d7c1b18097001610341e983df14ba3eec20a8829150e530c1b5863929a10dae2158e2a86d3412471b4363881a0f7c7dd882929863ddc1038e3c86bf4ce41a2c1a12362002c73a92770496394a198c449081a3b6c1ef432f889210347dd90111052546c1a241a183420624206833106be0cbc8178e7c86bf0cbc206835f295238ea1afc09722ea3eec41494c31d0a10ac1e3857f1c52))))) (q (q (q (ReplayFast.packedGroup 6 0x8f4729404b808610341078f84805b00b4025804300ce016c0a7804d0876506426191151b1d0136016805b0876012c033814f0986028c026802d00b608bc05d405b80b6010c058831280b750640268043015a35eca0c8d2d03f6016c14a40ad809a010c05680e7019239542b08d85088e34acaa992a2819302b40298043015a012c026802d00ce039c5d984eb01ba032408a8d371a6634e40b480ca822b032402d8da7024636ba02dc13b00b503266928d4d0192353a073d1151ad902b60168043275a02b2067d217222502b68cd8bb31a49019e016804d0096010c03380ad01ce435ca0c80cf2466362a067c0cf0876080409281150892058422c826f0bbe0944170823509aa0cb408487a910562b3a08ac51b1a91039e056802d0762019a056c043017602b4a279366819f48cc6ac40cb826e0ddc86f83368177015c9b340ad81460134016822f00cf019c05680530163002c5d940ad80ce002ca0c8043015a34b497c9554815b019c005802d009a012c02180b1015a032a058c0b1015a002c08a40b1801602ea033d419005a0134025804300ce0a540fd8d531a5a35ec06492ed1b22362c27280dd2a1a0c2a033c04d005a012c02180a30162033c5d98d271a5234dc6998d3500ce137c2b08b64819f028c021804b009a00b405880bb1a6e02b47fa40bb815a5552058d3ad016202ec6b040b184a6015c0c0809b0162349c6948d331a4a049426f81630ac204643298a191422068c289835d143d02c60a0806b0eea033c0738d5d01623562073c06b0eea10e407392ed019205c46d440cf9a7a312c8308d688197315c69540bb9aa234ac9768e54816315842238142815b0ff4913402d808600b424340818b4a12ba016c04d008600b42978430805b010c025804d005a081c2089106805b010c0268081005a14bc69e844900ca35b40568d6b0816119427d8826815b07ec21e85d90512319423d8c8b1ad100b60268043005a359c6989539261d00b6040804d008600b46b08d2b15323502016c0ad0016177c21f82c7017602c461a8c311a6634d40168d24816304fc05840bb9a52051c058c40b1f5902b62978d29028e102c05640818086013402580bb0196102c0678081016213dca2981170d9e141c7d4882b2682552a08bcd611aa243646a040cb824e0944067843d03d206140f0840b019602c66b38d571b3a02c441293e48197176400584f728a6032c41390950a0e1b1413b86070c760acc2cf94270b121c1c08b867705e1049e06781590233026c0c089f3041a0cec6b440cb89ee4984a6784628177010c026804b0176102c04080cb024e04c408c8d7e82631044a534127819e04c420881170d8e530c1488827212a428c2a885071aba107c27d40cb840e032a067c0cf1afe359c0928d56819f098c0938d60819706b40ce844724ca08144138d3b00ca13ea05dc04b017609440268043001610f40f49419030a005c00881df03c2387408f80cb02e648f448b8d7b1a8654ac6c780cf1aa505ce21e863b10a2507413b40cb84a210f40f481850022387408f85d90016032c0b94185a33e0a7c0cd4173a83204c408b8173030a06766a68d5d21b235b20c2c1b7052105ce26a84d9054e115c6a941319afe359c6ab8da11a8e368c067c3a7019d045e6b78d4f21b2357a065c43d04a218ec4288277033619f48e240bb809a012c021840b0176032c6958115826234d2065d1191b3e2a246ad8d6b09b2159c92784a9088e36b41038daa817724d400580bb015a34c469290d91a5102b602d8da11a9a54ec6b6404d815a012c8848043015a0134065840b022a5554029411589d6053464e800b022a148488a8dae822b466c6a4404d815a012c88480cb008604546a88e551a5601346a041158196012c02181150816045a099c24b0bd5045e01f8d251a66349c1ef88071ef2045c99d4115819602b402580430816045469a843902660b5c69c4133a6ba34ca08ac1171f59032e056804b0086028c08a80cb158206240c28173026506261508339189a006c2bc8179299a0534272937d233e09ac078830307824f0a099c1851a690456056804b221202b42bc84e50096010c0998d2b001610e46c2840b0229032e056804b2212012c0658043007e05ce2058131849652441ef8d37101e081c2a995131a71032e056804b2212010c0658bb31a69032e056804300164eb40658117a6c204ac69340ad8096010c0568131022e2a246bf81731b0239542ac81891aa2052c6a08065080e3614964913883133b546a041738086045c0258131012e05cc0ce8d5082e7012c02181171afe02b4544812d08f613648ac83e11b92201c103949b1b09045e09880ad0096010c0c481af0296045c6cf824b012e0944203807f010a36840068011084610a4a48912104660ff41ff817310c2096c1fb881f110d045e0a58117080e06c42ac84d7050506c66d385c90496452208bcda504a2135c2ac814b012e01fc042800f001a108c2138145055a51540dc81171b1a0ff441e815f07ea207410941af835e36746ab834b1a8d06be0d7840b028a06c41d68d5883631b3c1ac41af9b4a356c2ac8ed51a9506260258131012e06240cec14b02f2420400791468313102c02180ad009606246cf819d1b4204661038da30d9204620cec043015a012c0c480b91b3d06262058f7b031211249b891dd1aba) (ReplayFast.packedGroup 6 0xab60008572854300042b842958002365a148c0011e410a2e0008f40851300047a4426b80023bc2134c0011de5098e0008eec84bf000465d423580023cfa10cc0011e71084e0008e04841b00047a2420b80023b2a102c0011b29080e0008f42840300046cc41fd80023cf20fdc0011e9507a60008eee83af000475a41d380023b420e7c0011d9106e60008e24836f000475341b180023aa20d7c0011d4906b60008ea2834700046aa419f80023a720cec0011d21066e0008f228327000478f418f8002361a0b9c0011bed05c60008f1c82b3000477141478002364a0a1c0011b3504ee0008d64826700046b9413180023792093c00118c104960008e6e824700047194119800239aa08bc0011cd104560008c8081db000472e40e78002351206fc0011b7103560008e6c8197000473840c98002390a05fc45709ca0a9a052c32d04b6071a016c00100523ad2000d19b222a0004005840b005a293c72c402da22a466c000800b1b8244548cd80010bca00b430480290016392ca0c8203014a07f205cc3a3051502ae129919f0532066a053c43902e100f60a0805a806b0f1c06f4001807a466c0168001006a506473180a5a0da0f5201ec001005a00d413d8029233638e201acbb30816000401a803d005a5064774906d287e3bf201ac03d0a5e0294205802d012a0004544803506c20b542098293148102962058001005a524c161403d976600f202dc2d5017e002425c403d817200b40648095007a0004544802d03f6104c1e982930816016a01ec001151200b496080cb000200b4960840b012a008c01e82d508f605148ba91dd28a2203c403880d1f761f247c387931f5220a4062850b24c2029400480ab014e07bc18880ed0f322cb424480d5029642ac29181791ea503567508a791c4d032e000840b005a204c7948e75005e46dc1ef8f51100e3e1c1f585a51f3209449fc826f0bbe108c95e814b265d032600080b91bba0004016840b07be3eec41488071f0e3df46df844908c2155c0648e0f24be498470d8e13207a41b40af8dfd25f64e5c1f5825b07863862064c001005a102c1ef88071f0e0f4c04c8dbf15120b5406a84131bfa00bc9cb8a791c32121413780c9029a148c8e98e1b02f2148470940c99ef201945448dd1015204ac3ad887b03b2384c84284e508b63a2c2a540b9800200b40148eb88003541c00040b58c720ef4980875680ab10ec275811480a7067c3dc80be80030004029923300aa102c05a919b07aa391a05ac02d005249d475b40738526291a02ac0b500e602e4222840b26363eec4148461006a015205cc07307a602d4205802d26363eec41493e503f6104c125825116ed01ce72a802d16d601ca05ac3d3081602d4222802d0046204c04a87770172148498d93f51cb6201c2ac8f8704a23c1c72983eb010603242d2842304d102e698d880f0f9200b47cc825127f210a40a5824b05aa55a45ac81d9023102d60168e55102601ce20588df049602e416a81a11e99014e0008052806b2dac0164001805a00d4000906d016a102c0168029097500d601680cb000241b4073803503f610dc20583df1f7620a49ed83df1f7620a4407855306be510429f8e67040e399201ac02d07a6025401180f70afa491c08b82510106108c213842920ea00d46e486ed068a396a01ac0f704f601cc10d83c7207a1c040bd91852016005c01a84c706560466a6d82de822f00b404a824b04a228ca073c02d20da000405ac40b2832500472f405b85aa2ef2000c4e50002116c02d80ca815b28cc8de8a2e800302d405680cb000200b4836941923363992000c02d20da50642e481fb003215d407380011c9e31dc63d83a302660ccc432886708ee434c3e2909924aa038c7114115829e147a073d4190b92111c71f8e4102661ab443088651efa434c3e29569022600140c9808a819700b48368450815b02b40168b6b0195037624094a28197518c19340b5805a41b4065802d005209ec0398813016a0c9a066c24b2a25032e065802d0052139422d857910264afca31931b2a2a203c40386c50d921f247c3859b1b8655a470081d914f209bc84284852202152c9598703067d032e016881304964afa064ce5322ca3c6205dc497201617e205ac3fd043502c62ce911b22f902b6836802c81031bd403140578e22018a025cf7d06b5010e3e381ea805b466c025802d0086097c6a5404380864e8c02b4067829e13ac32d84e280af010c5f2804304f6012c02b80a12832103488a81fd04063a040338081287e39ea040c27b092615d40c78e8300a20eca033c1fd081a52a473a405780862f9402b405b88760b8202bc04b081a015ca5f8e7a80af012c021911500ae39d4a0c82031d023234683830d0096010c13d91152832080c74080571cea15e443e8525191a341c04e868b092605ec0c78c9f00a203c4181821914ca29844f88a2b019a123418c9037063e20e45248a6d14aa22243374057a832080c2068057150e40bc73d40579d025064101840d0416015ca6c8e7a80af11642068493041e22440409194802b005401292012101012e88a804b0016466c6a6403b84aa176400b803b046e02d49f1404b80965064206800b059a0f7c6768e64809b1764870404b8016012c02b855e80974eb4025804d0016010c107823d270a3962026c043081a111c5ec922508f6)) (q (ReplayFast.packedGroup 6 0xce1ec807a806300a402380310766073a018c031076605c2018c02900f6177c1a7807b026e098c14982d5074600c402e86fd0af600cc43087d30f82043a02ec07b0dda0f3c1d58ad68063098c1d18305060e04dc02e8389043203fc3c1878500624b5c3e187f104c207dc0f9405d805e113c1b187610f0642543d2805d1502223c0d7405d843248c40d64051815204845e1400980b210ec0048291005e0ebc0148c7104d60a2c0b491f90f061e9491881b7029e076c03d400980b200a4004802d0c1a1004217807a801310ec1d7807b003200240ac821103850026028858100a21c440208029004601ec00c8137018600241d1807300ba0aa402a4009826e07a416a816908020f7ca8a8fbf1f3e201c362841d00123de402a81070339030e9d4807386c606040df405180f600a402883cf066a0bdc1b18181161d017603d8137029e0da458d405980520b0c0b9802f28c60f7c40385df1efa3e1c8fc8f8107d601741094017808e01640398023012a030c25f847b2aca45d4407880d0f921e4c03d82d5028a031c06280e10012459c0f78017211d030e03d834f02e20b541258401034101ce184807300f5016602c8b6b0611016602383d300b22dac0b99103101e154c10381c50137033403d405980b202544099381030202d450d405982e6084c227802f2206201c7be91f90116462c161815f058202640a691d28093116c0cc4047809201a40238059013a0f4c1a58223145101660238295009201a4aaa803f0276026c821877d0aa60a5401f813b026a0ff412681e7028e01a422c83d3140e17ac2e3807b02a60b541d28a470a2207d2023c04900b241b41458047005209ac0618c70808f011c24b906d0516104c6838459006e0b6c0a48c71013203dc8a695252016088425f8ce103cd08861dd809901ee54942c1930503a905261108f7e80b30f4c024805900d200a404f824d04b228ca02cc04904f6028c01f8047092e12443aa841308b200dc16d814900b20a6ca5781ce853741b4821877515ba3df410c91f90443001425c807a829300fc0a4911f03a5052683690430efa1fdc03d824d026a12e416a80052a5e3dfc10640598b5618e42c083bd273a150a024c049058e0164088c29502660f4c1a582231686014403d834f05aa10bc0a38b2907fa160416f831b063a4daa02cc29507a6016405dc3b3028d016622c843b0bbe094408884c322120b8416781a30302143409d805902c22bec2f38b1480b310ec09d805903460bd4102845322b5016621d8329063e02cc275884f01ba0e6c0a1404988b20f4c209906d009200a402c830904d60a2c63883bf097e10ec170807b09d6052409b853d036d01661e98049008e125c20985ab20da00dc02c802908b202ec11083b304310886014807b044200b41ec81ce844301ec2d5802907a611641df8169026e098c14981bf04220e8c85e879104422cc2149c24104c502ee21d85df074a01ec0c08019032e06fc05ac36306f501660148213013e0b0c7c6816900224d4c50d4049808e125c242845908264e2c2d5875520da00dc16d83e306760124184828b00464b0404a845301764a2402c8c71094e12cc05a82890ac614dc60581b708f64e0425f4049808e116401b82db07c60cec024807b00e6008c12893f901764af419c92c102ad01ce1a7911c8093104c03d82d500920264039404996d60f8c19d807b05aa41b41098047092e104c22c803705b60b0c0b480490526006c00880bb05d20b6414d8181160d0a6e2ef84eb06724af408e82ab05350a4e854935305560a8c583831d259d01262ef8047092e41b42098459006e0b6c03d829305aa092c5ac8b07217a4d4c024829b054a337a1e1c84310690efe9f0914a8773051c04a911c876b07f41d9c34f00f50b3e21d82ce875b06540ce43ab8d921b3c11a43a9805204ca140c029040905fe272845b20e642b42a687050c4a0a040bf43a589d60a9a1d0c14f09850e6e3fc807a810f28c40438a2c873301ec1d184ca871b1e0c788438b903e012a1b1c16106c50e260b8953d04310e0e14891f1036d04267bc937f02110a1e1f0824b296909f6096828683ef09f40fb40e38496038a025c45500950616129818481b3090406c41ab849606aa17eca4305f90c8e1d2832287031004ab340dd8b020372037c5e300dd0dfe292801c85f3197c31841df83be446a026c43d00990a0617c849c83ef07dc1404323828a0c8a1bec4550c6909ce3ab83b90eb104267be8f79012209cc084437b8392082a1bbc2530c6d0db68b2860c86d703941b54349829e01ec1b48348810f4adc1c4808686d7009c10791aa86d310ec16f86810d0e51ea1b1c169035d0d8620787ce86bf09141f694732241014e0b080a900a5042e1a6810a86b7284c3c88a3a86b3099483292170899044e3c787c302250d5610791a881d743343c48873034e14c480e4001800203aa1a5c0010b6d0d1600085f68677000452b433780025472197c00128790cae0008d0e86530004620432780023d1a18fc00118850c660008c9686270004684407b800201ea188c00118b90c3e0008c5a861b0004704430b8002317a184c0011c0d0c1e0008cfe860b000467d42f1800233a2172c0011d9d0b5e0008ce4859b000465142c98002329a163c0011a5d0b0e0008dd6858300046e542bf800232a2159c0011909) (q (ReplayFast.packedGroup 6 0x405c63281b0820f00240608609006609a2060c005008e0b0c083876f018247b416340c1820e20540604107800a11ec80883dd081e558c16340d9801200141868131219a419402c40c180120014186906d25fe05ca05ec17329f60b1a02cc2c720da05ca023c009000a00641868047061217240328455227e001400c800900b20c32023c019000a0024186804700b30b0454381bd02e5011e002801900b20b1c8369463008d016602c84d90012001400c830d08aa009c20782530bb202a409691751e2e1ac4403408b9e2e041c12d915680b300240028019061a0096014813106c20b1a00cc0250076115402c80290266009c00c8c5302c9006601d802500b209ac2e4847b0031016602c80090afa02f404b83b322e606da02cc025014601ec8ee83fd043601641e083bb25f2115c1f9950a80b30094051857d08f601ec8ee83fd043604b405484d9012e062c292805903aa0384060878d21a63de4420912b13ea5354284816b068e0d3436582a110aa20dc97c852507c6124c246831b1761016601280a30afa11ec03d91dd07fa086c09680a909b200ec0af817d13ea1e9c7bc87ad21a620f416580c10a12038436286cb24e6103c97c84e9052a542c31d904e80770094051857d001209a401d819b011602f402c81b0817b025c0bc814b02a6430c05e839319b9022e1fe84030436080201dc009150e06c48368201081e0162012ce5701b22a1c13d802900121494100808b08aa00940d285c9052a00ec43c83fd008d0096004827b00520804132845501b2124c22b857d0f0621bc7888f1b004a057c1fd86170a9d036613d80290012395c100818f005e0e3481281910346314c06c807a83231e943c7909508f61364054812d29aa0d5c8954047a2ea20347d48793100e3de423d91dd008d05fe89987e0803301ec00c86cf028a0b542f7886521a61f147a7416d800a04c4132820f1442087c51c416588660672067c455019e02420aec02704ca4e320a9c097078e0d4a069c14b208e0f9205ec14b256a0f92058c457068501ae8db826880d3135c685403d8ac608c200ac37523990016002823f02ca002405e82e520861de47dd8135236208040029103033641b41c28202800b002400280bd05ca46c410090430ef23eec00a8169040641b4881819a802b01ec0048005017a0b948d8820120861dd47be877d0f921d840cd906d040605fc7bf4005817a00140eb80bd236204ec00a906d06d9005605e807b066e01ac3be8553002a064c6384015817a0cdc03587751f0e1df43e491b10276002400a92ff0c19005612985d9041601ec19b80690826092416a8015087207740e983790dea2d8405891bb05bd005603d82d5039e057423d8aab07e22ac2002c45502da00f403d8015000a2b7482187751efa1df43e480d30431001603d90430eea3df40a981e923f2001425c41538bb210e403d90430efa1fdc3e48135236200240ee825302a608141068413074e092416a80b11eaa0dc20a9d0430eea3df43be87c901a705fc8fc4015a0861dd47be91b1017a01a4836845705c605740a98147002a410c3bd8fa92362034c447808a82a741b443c8fa7028d022e0d1906d035d00f682187751f0e00f497f8158807b410c3bc90d30efa1fdc0b68135017a01a403d824905aa054c01e808b04a617640c8408ba08601ec22a87751efa1df43e4808b02ff00140bf419182be064487382370036241a0a9c135017a01a40a9825315560b6418d889b062e07320c9c24f224105b60b6800520861df43e4807b02ff0924ab4416da3623dfca868295051655548369564829353ec306413980120c9c8668265052a48647c0828b20da0a4205ed1b1017903ce8758879194202fa058c0b1237a07cc5ad85bb16a902f609c80f3007e0a5409c80bd0292051c2c1843902da11dc92b81ec82db01ec05e92dc8293463405ecadd0272051c2c1813925f24eb41028139017a04a433681a2817b053405e84e100f503ce1d4903f01e504e609c802882830824087807a81ef09ec0518413006e453414b910a81e703cc07b83a9027301ec088c1410a023eb2087c249098103de004820081e7002413d80ef8052080206cc295293e0802066c2e5293e31c2063c28503d6096c07940c38a4600a205dc5870a5631a4078409b848a0a32039c2c304260f4488e406d832a082a030c3a30d9e0362004c00b0011017622d857509ca41cc24982cf05fa05fa02cd1dd00f5012627180b503020f3c1a28a16801346c40044017881e45549c740098012005c14a404784fa535a00bc009002e011c74d818e802f00241638009002e0442018c43b24ae018402a40178012011c1948017027600c410282b7017500c688481470396068c0b780ee802f063c00b814708f604e40b68205040e050c1e183e0802f0ec410281690b3210ec3d283a1065d00260048047002e5554ab291eb15ba05c200bc009008e005c0148031052231c4ab2802f20860e0c7bf877509d601241454031805200c401694f50c1900c6821877d0eea154c8258f7d23ea056417882d7048e17ac10b806d0832172c2e6847d08f24e44325839904c209743f14017801255540239565007e005c8f5860c802f5554ab2801700620164103828e80b3410c3be8553013500c6aaa91eb2ac9005e8f5814903250026023801700b2002401884bf04d6) (ReplayFast.packedGroup 6 0x2ec03d82d5026e0e9c02981b106d20d241908abc8177002408f814f00f606c416a83a700a502de05d80c100f60b5403d814f04ae09ec05180a7087a00248b981850036078405e804d04ee46f42cf82b10c9e0dd405b833f06c62c2457b835d1605030622a8257087a387404290470022467c12d829f011e470c31b40bb8f061e143d290290176096c0e88609029e071c196805123da068a05dc7c3001201ec16a80bb029e01ec12b827b0146029c21e9173030a006c0ec81e1017a013413b91bd05620a7c0f88b9506ba2e4a05ec27b0146492430486e50dba1434289851505e602f4334830105de03f498640bd85f211d4248845c817701ec09b82d504ae492421e8e1d010a00440a98369233e0a7c562400d80120c9c006825104d601ec13280bb005231c409c83870f1102ee006825104d608ec004832718920a52006c003097e002419384551a0e00340db814f2752003c01180f90de20a5419c815f004e3f043c29029017631c40728349201e502c11781fe817700241938003097e2b04060400d800612fc0048327017600340118295017a31c488480c1844e09aa05ec2950152048490a8c9b07fa07fc43c828a8177000c25f80a900120c9c22a843b01061ecc03d811f02a20b5463880bb052a484495390528177000c25f815118e2058403d8009064e115404a826b04ca0e8c1eb8f0c81630a7c14e9522815f0014109813105860e8c0b4835a813f027c014809c80e70864836817080d319742f08fa280970e5421082788077083c05c403989de1aec1534035aa3e3ef483540258dea0572001c0350076001400183090b920304109802502de03fc22a84f90baa022201ac00500060304109802502de03fc188803b08aa13e42ea89f50f521e943c3884b00d2071401c82530c764cf4163804b0586026401a404b81fe13e40c5818102aa2a7201ac63b0b0e056c01a4039800a006409840258006001401284f9018201cc00280030182084c01282c308120014001804b061200e40608213004a0b0c0b482c1024e0c4401d845525fa04c431d808f0ec2096c0b984130bb2094c0ef81c7233e0ce4a1184970fa101ce03982c6809700ec2e4800500060304109802505860194864883d214201ea01cc03b00060014060802504260b0c0e286f502d21154034884d104215a403d402b8b92202a012c003000a0b0401d802504ca04c400180050182084c01d806500560c242e4804a8057000c00280c10426135c01c803a804b000c00282c10182084c26b803b005617241848025007300e40e2855b050601ea046c1730b66169c5cf8299168d009600280248057000c00280c1007600ac04680390049024e16a816c807317640028587024e0c440048253078e18ec0ef809304da09cc07886a1060605d4057903d007202f2049c5d904a6077c31d83c70b0e071c15c82b5067202641129180811b00ec00180050612030410980650097012c8648860809717ac023c24b00f500ae00280030182084c0e2803b0dea135c22a8065298e1852001c047000608e401540478766011c145847b0626000c015809704f6028c01d800909f201ec16a814504a2012c0db814b24d601fc2138429001e046c0ef917f01760a2437686f50d962bd2025c16f0bfe1412015c07b005604fc001834f0096182402386830515012e03d834f008e01ec015813f0d0648e4102402b80f60514001803b08aa019423d802b0416135c0258c71087a02340c1850903a61b14169408d8c1204ec4208fbb0201012e26b85c9025900ae23d807b028a06ac023401984ca433478d9059034600a40e44003806600640eb802b0bca011c0f4807b16f247e400181ba8057006403d809300960f5c43088671efa4264046881f1efa00ec2e486cf036a407416682c9028a0b5419180b106e20dbc1cf839d278200ac44f409380f60d3c135408d827231c2025c03b0012527c0668093008e0a2a00cc03b0052012c0468019044e0a5200cc03b011a0994014807b02ca009c00c814505024b640d1814b032710f412a85d92696064642f91bd0c0d0596046803b16f23c42046c04b00f600ec22a83a904d6006401381e9075a052c225808c809701ec01d85c9009600640f48d1d03d220f463a40b180ca4322025c0290076527c4308f7d103e0df402590cd20ca3c6c80e84d50502063c0af86f3016104b690f8c74807700240b28327000a0c3403d812d05ca00ec0d8814b23b209a46578201041e051412a8179847a0af2096c00902ca0c9c0bc8203000a0c340b4855d027e04b413483a3047a4de43db87b50fe23df490c825b04aa0c548e3412d801205941938179040600141868609025905960048164825b0f44100403b801204b4054803b04061d9443d403b80121364002830d00760b940b0876522a105e6004804702cb13e41da415784962d7a083cf2f04ea19a2023c047020e31c40ab906d245a0a520abc107052200bc0838009236e0c9a083c0c1008e10f408385d900f605940ab8c65029204fc072868c82af011c06084f902ad059602380c109f205940abc15702a7095421e90451fc60214008815282cb041c0b280c10c1210f42ec8c65001200cc0ac802f00d505ae13292d682cb030421e85d918ca45940c7408d96f202320a9c1850141041e004804705ca041c10085d9018210f48ef847b0336)))) (q (q (ReplayFast.packedGroup 6 0xb540ab402b8146003422985e500060ea41318e4d004e10ec2c19257273e11fc24086c5005640e490094f88057003400482690b92000c131825f0f061e2481288730bda00ac11d825b00de041a012c1fd028e1724012401f8a4a0004388800d0012179400f8062808f0034a4e838b10c1007e0a580c3001a00240018ac103fa051c2e4804720dd000600f8003000a447403a814d001a01ec0008009061a114c03282c70132474c29180f7038a05cc37a805880cb007c002800d00120c342e4845300ca0214043817e810b007c0018005223a01d40a6800d00f602140008009061a149404580358d8a00d2045c00d0006001488e814d0b06002418685c901160f1c837803506ce0d74568408b8006001488e8583001a00240e286c9183a45fc98494f8810f137426d8003000a447403a814d001a01ec042802700120c340938311061e0c2c29480cf04b600d40a684eb0b06062c00680030d8a1b24366939f0a3a0ab421488551d321fec19e858b1ff502160008003000a44742c1800d00120c342e486f5038a0f1c835906f006a201c1b3835d234e149c56840018006001488e8583001a002418685c90bca04c404f802900020b1c01d81a7219a05743c18527204a03a45024075800a0b040b7800d0012001418685c908a601ce03d812b0111007e00282c300f6003416a824b003e1e0c006800500120c3490981f10f8a2194890401f801a092c0028009003e0c32036c00d049603949f781130f0501a613292fd0f12412c1f6807a80b317242d383810c2100f6122803b801a319c1c587d2803b04dc16a8abd00ea2d4a00ac19116310036002800d061200740028009061a0054098803b01b21e2482582c304ca01b201dc0050006447400e8375002a027c004830d00520b1c03d82df012500760048005061a005409882650426007416092d900f50076002821300120c3400a813104ca027c001911d09d6007416192fd0f12412c162845d00f608f41d1803b015e02e404382c70456012c10484131a42047200ec003000a44742758015013e00241868029029a0b1c13f809300f500560018005223a10e4004830d002a0b0c2c1801d038a00f402c821302de1bd41bf82c109d605349cf827f1fe217cc5e5807a80b3000c002911d002a0b0c1888189000a00f40af8003223a0054161807b05aa014c1ba8439024e0c4403282c10152016400d81d903c21d6c17c86690f1a1b74081850480b3176412981df0b0610e41bb8233030a09b49ad403d800a00740e28003223a005416185830872049c004830d062200f41ba82df00f60b5402985d904a64eb40ef82e300b20624160806903b2078c1bb8233046e02acaa88b2b04b63a2c5938715011901a60048005061a115403280a902561d7c3c287a701220294082405995ee2d5c0bd817d0a920c0c5b083c10e3a2d4a029c005004e00bc02c403d800a084c001911d002a0b0c2c18439024e00241868311038a1bd41bf85d904a6077c1bc8053007a05349cf925700de05dc372847f0162041a029c00504260b0426f8009061a071437a8003223a0054161858308aa17641298379007a40cc03d82d9015204ac16a887b0212022c56387a50f1a009c01781a91096031416381730a7611dc2099186807b1764129843900f60b540c88b0a802b001400a8173005e00248db830c803b001400181dd223900560c58003000a447421c812700120c4403d801d002a084c0b485d9074a094c0ee8379038a0e9c002821300120c340e286f500f60b5401e91bd10be50a201ecbbb043a2c2a00ac0b308720054632401d800a000c88e82c1275a0014001911d003a07740e2401d800a084c004830d08aa00f2006c00d003a000c03987852052014c0e780690c1247b40a340738006007402981cf00d218240a3800903fa115490893ef035a086427882f308ae48740b840698006007402981cf001207f41318069028e021497e906500e5021600e800304c600240fe826500a6073c3c4904b00db4eac03d40698012000c00e81fd00a60dac0e74053847200740148009000607f41318361028d007621e800900a601b412a85d923b602147f18011014208cc12d838f04f20bfc00e826901de01a4013820f074a01ec220823d22c500762ec825523b600441198009071e09e417f93b104b610f40428fe30142411c56584550b0601a427591b5273e495c87e80d3193a3fec0af8597011e17cc1a58785003a40a40a184e925c901a62c185d904aa476c0088acb087a01a4aa8930280db029c565825500da01ec0a7815100a6002416a80bd03620c640ce823d074602ec0b580b505ce067a05ec07b05aa029c2ec825500da053c0a88053087a058405d80c115ee02f4581834506ba1b8c58440c184be2b2c00481b303022ff417381d9021a056205ec3cf24f21b8c3038b09284e0d449468b00817708f41d180b795ee49e45a940a7a37a217c026406d80f6053c0a8811f00a600241728ca5057e075c62582d504ca08f405492d304161394173860d20ca1e0c3c7850502d611dc75e834480a7492402980a7029e312c03d860902760afc00482e504f6028c05d806c814f014c924825704f6028c05381d3057e182409d800905ca02dc00e80bb85ce052205bc257087a021470e80112221014e12b827b0146492430480b7014e002410080e503f6) (ReplayFast.packedGroup 6 0x4e00080090192084400080090052004c03d80c901be18bc09140138002008c374825500120324014812300f60e8c053823d05aa00741e78013022e07e437181b9016e0134a138163251a04641ba9420802700040048033019100260008013002e037c00c8117027a00248f980ec8033000400b80df0032035400581250026007c03d82491e6a3eb465f877d0eea0ff4200847710423de4076803710f2046401581b909d63af408780cb0b7a0e9c37a85630e51007e000801701be04d400940198032000400b80df0efa36d200cc0170bca1f243fb801f087e00b403d8001002e037c0098135246e11dc00c824d0bca0b54007952f0412032c02f858109a60c741e98b5905562f22016c001002e037c0098135049a55043bc90d301c2016c03d401f8002005c06f824d03ce000400b80df002604d400081170002005c06f824d00e21dd47bc85530bca007c08c802b037213ac0f28e9b024a4b2c076402ba462004a00fc00122420ebc09240198002005c06f85e507fa555200bc0010c12035403d834f16d6045a009c0010246000400980d500f60004304811101bd004e00080131026005a009c001022e004c1d980d4802f00fc06f40138002182406f800115ba045a006c0d700f50026209906d0002046408b8f15024600a40a0914c800b00040734003822e0006000800500260034004800303fa33cc0a34001800a004c000800d0012000c10c81fd20da0d640b84005803e0064006801700260024002830d00a60b1c2e48265271a3c44379878305a240440b9802788060f7a00fc017000a004c0068009061a0064836835902e5006600b8001000a084a00bc01f002e004c0068019004e360a00cc01f005600b400c807a805b005c004860d194a08ba015d165003d009e23b8332803f01ec0098017001246c4100906d04ce10ba00bc0010012005c1014019802609941af800c802f004c132801704f60004006828104160d7c72a40178002002410183610027005c009800103d1005e00c802b08ee004c013843b003e000400683e1101e154c890823b0662082c00b820500460254041402b8032009c21d8f9900260064013843b003e1154000802b0b06082c102846d1f82057c16e83628057009c00c92550026009c00c80011caa4424009801f0002082c102802b035d004e0168013005e00240354025887605446c18025206100b6016801307c6009c00f8019001a00242f285a70c7a0f4c60f83db29e216cc1148813012a164c17583cd057500b600c84e5004e10ec06e82df00f60b54006824b004e179412883d316b100ae09580a901ca0bb401587830f1e1e94829834100a100ae0b0841b05d9004e0158013005a183400c80270876005c7cc818e805b00ac01391090031004e00c84e50aea009c21d800908ae124c16880bf00721fac051822f012e004c079402b8032009c21d801f001a00246438159045e0ea40a880352061009e00f8027000a05cc000821300a646da013c00500320004109800d20da0b1c24984570aea014c00f85c908aa4b14403906a803f0024002830d001209a400f80190876000400480a3040615d42728457045e02fc24982d101e6025c00980390fd5007e00c80090336002420083df10221dcc5b58201271e442417240198012000c0fe800d0b9201ec125906f0006000410c800d028e41b40b3817080270544aac84bd251d003e12595288003000c0078019039e000400980230056051a009c0010026007c03b807d00f6003416a824b0159007e001800f000200640e7802704c605a4002801f00fe0ee4015c06d00f5009e001800903fa009c03d401f801a002400181fd038209441314013801e000c00481fd0032073c000807b004e098c0368f99028d003e006800108760064004800f0046004c17285c900f600ac0a793a9076e08ec016803b008e0d14362858100a9004e0b4800f001a00640008525001201ec09b801f0f2a0cac5b582690746004c0d890610f1a1f043f780e2802701ec006800916d609a412283a3026e008c0a784eb27024ea4116836900260b545498eaf0039007e0b48001001e003400c84530b92456c00f4027801a0e8c01e401f801a17245b5801f0382067200fc07b04964e0401383690b020d141e7801c801f0034000801908a6002400791b1040204ec2e4915b003e068a015c4530a4a02d462581970111009e92a8055004b11dc3628286801f000400c8525001a00242f280a1004a00640068009001e080409d80690265003e00c8009004e003c13482e501ca0d549f7400f804e00342e49199001e33cc0ce400f8002003c00c80a10a4a00240a7806701f242f4025952d0722061c06d802b03ae03941a4402b801a03ac1328a3c804b015c024401f829e094403d8369072d00660008019004a00ac013801f001a002401882691a2a0672018c00122120092015c813221204ca012c01f08a60034004800303fa06b42e4816f00e5006613d800d0bca1494004801f004a0204006827b203a21d43c58018804b002413d801f01de06c40ca807a803f0004292800d0012179400f8059005219040158041004a160c0184025801a0024001802480b3000400f8525001a00242f28003158207f411a86f500c6016432782510e0e01ec376824b1721018e560800d075601ea02cc00d0bca094403d86ed05be)) (q (ReplayFast.packedGroup 5 0xa200fc009000a002c00c807b004e0024002801f080e007200fc009000a002c01d4011802200ac0008029001200140058019226e20347d4847b0a05004603d813f001200140058019003e004416a952e802304fc0048005001600643fb9099108a219c008401f8016092c00c401b80020092002c01b000a103c8c6801c8037001c01640118d8e0dcc3fa400180f6004400e84690001005601a80128023000401183b30031000600880010039004600880091d820012008c0150026000c0ee8010802b005400c800927d6001200ac00309ca004464e814d00120014017807b17521de49d690291f26007a008c0370006000400e8011002a00640048005007e4fac0094011803a005c00880190b9200fc009824720be1b2403d40118c16002400293ad06ea007c03d824905be0b542ee8013233e071c129801b0022078403c8b4f00422d843078b5a806f096c00180170002007401b803900f500ee01f8018807309bc0168039055e006201cc26f005a002400293ad04a6007ca7885a7042a09245c38299164100de004801d002e004c04e80fb00f600bc5d4877d20960342000c00300020ec40164027808a004a011c007002b002c0164007804a001c00c82550046004c0048005041e000400a802f029601ec0a28178802b01ec0038019004600240098005041e000421e860b047a0b542ec801508f603d428281d90085008e0038019087a095c01280971f7249aa000c0070032000c0009249004900060018007003210f40048005004600043058013041e00942c1802724aa01542ec807b08fe120436e823d05aa0954083821f0029009e0038019004e00bc009807b0256064a013c1510049001e00380130766000c8848025804e00aa003c03700f600e401580030b06054421d8009000a083c12085c9066606340128477000e497401440398316009a01bc47b066500d6a65906a80670024002402780120014013801d026a44f2013c027026e01ea013c0310006002400280e5004e053c03d834906d20b54a3f80fd064a0bea013c03100060024002802f004e1e9c869934900f5009e03d923100520024002802326921e4c4068033004e007a019c05d045d00c600492390009000600082b2805f00040dc402d80020492015c001024500a600081188047000408a401f800203b200ec00101bd006600080d4802f0004065401380020322004c00100120324108801301aa00a4091807b07460914a3a809b002e1f541b28424802f000400480c90052048c00980d500f6084431780df07460914a3a806101361b1436481170faa032c2c090250f4a1f0c02a94671f1e07cc0dc841d0215) (q (ReplayFast.packedGroup 3 0x495c017802909be002c0168007003a04bc0028001000601c43ba8f7922520cb412981dd038e0de400b86f506fe0a7c51b40098002000c0028439004a00cc005802d000e0074014800900260274007858324ae04a403d802f218202a403884df02be1df43ba877920961f247bc90d322520cb410782d5009e1ebc063400f8026002c0168007003a090c03d400b8016001600c8033042a01ec00287c9001d0016019880f20d50006018802b000200a426b8011023e0024002800b003201ec367827080230024002800b003201ec0198015006601ec00f802b027e0024002800b00321b3c008801720d620347d493ed040e) (ReplayFast.packedGroup 1 0xd8001001611dc0168007001a0072000c00b005a001c00e807b0492002401280010006160c002807b0872)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35387 : (runProg 6 (evenMask 217) (s35387,get4 s35387 0) p35387).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [44, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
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
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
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
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h18 h34 h38 h52 h56 h71 h74 h82 h85 h94 h98 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u50 := (R u52 (R u34 (R u18 Z2557 18) 34) 52)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s35387 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3616,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z977 91),(R Z4759 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u52 (R u34 Z1821 34) 52),(R (R Z5775 u50 50) u56 56),(R u52 (R u34 Z1821 34) 52),(R u52 (R u34 Z1821 34) 52)⟩,⟨Z2801,Z7008,Z2801,Z2801⟩⟩,⟨⟨(R Z295 u69 69),Z3858,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1206,Z4953,Z1206,Z1206⟩,⟨(R u108 Z2155 108),(R (R Z6138 u71 71) u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2979 121),(R Z7170 u71 71),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z621,Z4192,Z621,Z621⟩,⟨(R u91 Z1392 91),Z5235,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2348,(R Z6608 u104 104),Z2348,Z2348⟩,⟨Z3247,Z7685,Z3247,Z3247⟩⟩,⟨⟨(R Z772 u71 71),Z4488,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u27 Z1570 27),(R (R Z5495 u50 50) u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u108 Z2473 108),(R Z6834 u94 94),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3382⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3666,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z1037 u82 82) u116 116),(R Z4786 u8 8),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R Z5857 u50 50) u56 56),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2841,(R (R Z7057 u71 71) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z3885,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨Z1238,Z5073,Z1238,Z1238⟩,⟨(R u108 Z2250 108),Z6314,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u108 Z3097 108),Z7367,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u10 Z672 10),Z4272,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1426 91),Z5322,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2380,Z6702,Z2380,Z2380⟩,⟨Z3277,(R Z7773 u104 104),Z3277,Z3277⟩⟩,⟨⟨(R Z799 u8 8),Z4560,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1618,(R Z5583 u56 56),Z1618,Z1618⟩,⟨(R (R Z2592 u82 82) u98 98),Z6872,(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,Z3439⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3745,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨(R u18 Z1108 18),(R Z4828 u8 8),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨Z1958,(R Z5998 u104 104),Z1958,Z1958⟩,⟨(R Z2909 u104 104),(R Z7109 u71 71),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u10 (R Z481 u2 2) 10),(R (R Z4028 u8 8) u50 50),(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5120,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2266 108),Z6471,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3150 121),(R Z7441 u94 94),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u10 Z688 10),Z4340,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1501,Z5401,Z1501,Z1501⟩,⟨Z2416,(R (R Z6737 u71 71) u94 94),Z2416,Z2416⟩,⟨Z3303,(R Z7809 u104 104),Z3303,Z3303⟩⟩,⟨⟨Z817,Z4624,Z817,Z817⟩,⟨Z1649,Z5625,Z1649,Z1649⟩,⟨(R (R u52 (R Z2669 u50 50) 52) u56 56),(R Z6899 u71 71),(R (R u52 (R Z2669 u50 50) 52) u56 56),(R (R u52 (R Z2669 u50 50) 52) u56 56)⟩,Z3488⟩⟩,⟨⟨⟨Z193,Z3810,Z193,Z193⟩,⟨Z1156,(R (R Z4879 u8 8) u56 56),Z1156,Z1156⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z6072 u104 104),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u121 Z2941 121),(R Z7140 u71 71),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z565,Z4112,Z565,Z565⟩,⟨(R u27 Z1363 27),Z5165,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2294 37),(R Z6525 u94 94),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3196,(R Z7640 u94 94),Z3196,Z3196⟩⟩,⟨⟨Z726,Z4420,Z726,Z726⟩,⟨Z1517,Z5442,Z1517,Z1517⟩,⟨Z2444,(R Z6782 u94 94),Z2444,Z2444⟩,Z3322⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4704,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38) u50 50),Z5724,(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38) u50 50),(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38) u50 50)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z6971 u94 94),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3633,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z989,(R (R Z4764 u8 8) u56 56),Z989,Z989⟩,⟨(R u52 Z1828 52),(R Z5785 u56 56),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2805,(R Z7014 u104 104),Z2805,Z2805⟩⟩,⟨⟨(R Z321 u8 8),Z3863,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4985 u50 50),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2193 u44 44),(R Z6150 u71 71),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2998,(R Z7299 u104 104),Z2998,Z2998⟩⟩,⟨⟨Z642,Z4208,Z642,Z642⟩,⟨(R u27 Z1398 27),Z5245,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2354 u38 38),(R Z6620 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3259,(R Z7702 u94 94),Z3259,Z3259⟩⟩,⟨⟨(R Z776 u71 71),Z4512,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u91 Z1584 91),(R Z5504 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2485 u104 104),Z6850,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3691,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1041 u82 82) u116 116),(R (R Z4793 u8 8) u50 50),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u101 Z1892 101),(R Z5864 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2853,(R Z7066 u71 71),Z2853,Z2853⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z3976 u8 8),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1242,(R Z5082 u50 50),Z1242,Z1242⟩,⟨(R u108 Z2254 108),(R Z6320 u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z3110 57),(R Z7375 u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u10 Z676 10),(R Z4292 u50 50),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1430 91),(R Z5346 u50 50),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2386,Z6716,Z2386,Z2386⟩,⟨(R Z3289 u56 56),Z7784,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z804,(R Z4576 u56 56),Z804,Z804⟩,⟨Z1623,Z5591,Z1623,Z1623⟩,⟨Z2632,Z6877,Z2632,Z2632⟩,Z3446⟩⟩,⟨⟨⟨Z174,Z3750,Z174,Z174⟩,⟨(R u18 Z1112 18),(R (R Z4834 u8 8) u56 56),(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨(R u37 Z1962 37),Z6022,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2917 57),(R Z7115 u71 71),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z512,(R Z4044 u8 8),Z512,Z512⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5127,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2270 108),Z6482,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3173,(R Z7462 u104 104),Z3173,Z3173⟩⟩,⟨⟨Z695,(R Z4356 u56 56),Z695,Z695⟩,⟨Z1505,(R Z5412 u56 56),Z1505,Z1505⟩,⟨Z2428,(R Z6743 u71 71),Z2428,Z2428⟩,⟨Z3307,(R Z7816 u104 104),Z3307,Z3307⟩⟩,⟨⟨Z822,Z4656,Z822,Z822⟩,⟨(R Z1653 u94 94),(R (R Z5639 u50 50) u56 56),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u37 Z2703 37),(R Z6921 u94 94),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3495⟩⟩,⟨⟨⟨Z247,Z3816,Z247,Z247⟩,⟨(R Z1170 u21 21),(R (R (R Z4890 u8 8) u50 50) u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6093,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2945 121),(R (R Z7146 u71 71) u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u10 Z579 10),Z4136,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u91 Z1379 91),(R Z5178 u50 50),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2310 101),(R Z6571 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3206 u94 94),Z7657,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z733,Z4436,Z733,Z733⟩,⟨Z1521,Z5452,Z1521,Z1521⟩,⟨Z2451,Z6788,Z2451,Z2451⟩,Z3339⟩,⟨⟨(R u18 Z894 18),(R Z4720 u56 56),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R Z1787 u33 33),Z5735,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R (R (R Z2774 u38 38) u50 50) u56 56),Z6977,(R (R (R Z2774 u38 38) u50 50) u56 56),(R (R (R Z2774 u38 38) u50 50) u56 56)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u52 (R u18 Z1002 18) 52),(R Z4769 u8 8),(R u52 (R u18 Z1002 18) 52),(R u52 (R u18 Z1002 18) 52)⟩,⟨(R u52 Z1837 52),(R Z5841 u50 50),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2827 u56 56),Z7025,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z326,Z3874,Z326,Z326⟩,⟨Z1229,Z5058,Z1229,Z1229⟩,⟨(R u108 Z2198 108),(R Z6166 u71 71),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7335 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z654,Z4228,Z654,Z654⟩,⟨(R u27 Z1402 27),Z5297,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2370,(R Z6626 u104 104),Z2370,Z2370⟩,⟨Z3264,(R (R Z7709 u94 94) u104 104),Z3264,Z3264⟩⟩,⟨⟨Z783,Z4528,Z783,Z783⟩,⟨(R u91 Z1591 91),Z5508,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2519 121),Z6855,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3697,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4802 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1898 101),Z5953,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2857,(R Z7073 u71 71),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z447 65),(R Z3996 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1246,Z5093,Z1246,Z1246⟩,⟨(R u108 Z2258 108),(R Z6450 u94 94),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z3118 57),Z7390,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z680,Z4308,Z680,Z680⟩,⟨Z1457,(R Z5367 u50 50),Z1457,Z1457⟩,⟨Z2394,Z6725,Z2394,Z2394⟩,⟨Z3293,Z7789,Z3293,Z3293⟩⟩,⟨⟨Z808,Z4592,Z808,Z808⟩,⟨Z1628,Z5600,Z1628,Z1628⟩,⟨(R Z2644 u116 116),(R Z6886 u71 71),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3456⟩⟩,⟨⟨⟨Z185,Z3757,Z185,Z185⟩,⟨(R u85 Z1124 85),(R Z4852 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1972 37),Z6044,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2932 121),(R (R (R Z7120 u71 71) u94 94) u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z534,Z4072,Z534,Z534⟩,⟨(R u10 Z1319 10),Z5141,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u108 Z2274 108),Z6490,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3180,(R Z7467 u104 104),Z3180,Z3180⟩⟩,⟨⟨Z712,Z4372,Z712,Z712⟩,⟨Z1509,Z5431,Z1509,Z1509⟩,⟨Z2432,(R Z6768 u94 94),Z2432,Z2432⟩,⟨Z3311,Z7840,Z3311,Z3311⟩⟩,⟨⟨Z826,Z4672,Z826,Z826⟩,⟨Z1657,(R Z5657 u50 50),Z1657,Z1657⟩,⟨(R u37 Z2714 37),Z6929,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3540⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),Z3823,(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨Z1181,(R (R Z4900 u8 8) u56 56),Z1181,Z1181⟩,⟨(R u121 Z2102 121),(R Z6122 u71 71),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2952 57),(R (R Z7151 u71 71) u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u108 Z598 108),Z4156,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1383 91),(R Z5188 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2317 101),Z6593,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3210 u94 94),(R Z7664 u104 104),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z742,Z4452,Z742,Z742⟩,⟨Z1526,Z5461,Z1526,Z1526⟩,⟨(R Z2460 u44 44),Z6820,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3353⟩,⟨⟨(R (R u18 (R Z908 u2 2) 18) u50 50),(R (R Z4747 u8 8) u56 56),(R (R u18 (R Z908 u2 2) 18) u50 50),(R (R u18 (R Z908 u2 2) 18) u50 50)⟩,⟨Z1799,(R Z5740 u50 50),Z1799,Z1799⟩,⟨(R (R (R Z2779 u38 38) u50 50) u56 56),(R (R Z6984 u94 94) u104 104),(R (R (R Z2779 u38 38) u50 50) u56 56),(R (R (R Z2779 u38 38) u50 50) u56 56)⟩,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3649,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u52 Z1008 52),(R Z4777 u8 8),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u37 Z1880 37),Z5850,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2834,Z7034,Z2834,Z2834⟩⟩,⟨⟨Z396,Z3880,Z396,Z396⟩,⟨Z1234,Z5066,Z1234,Z1234⟩,⟨Z2207,Z6285,Z2207,Z2207⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7347 u94 94),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4244,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1422 91),Z5314,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2376,Z6666,Z2376,Z2376⟩,⟨Z3270,(R Z7721 u94 94),Z3270,Z3270⟩⟩,⟨⟨Z790,Z4544,Z790,Z790⟩,⟨(R u91 Z1598 91),Z5529,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2588 u98 98) u116 116),(R Z6861 u104 104),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3722,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4813 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1939 101),Z5970,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2894,(R Z7079 u71 71),Z2894,Z2894⟩⟩,⟨⟨(R u10 Z472 10),(R Z4012 u8 8),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1251,(R Z5098 u56 56),Z1251,Z1251⟩,⟨(R u108 Z2262 108),(R Z6463 u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3138 121),Z7431,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u10 Z684 10),Z4324,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u85 Z1487 85),(R Z5378 u56 56),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2406,Z6730,Z2406,Z2406⟩,⟨Z3298,(R Z7803 u104 104),Z3298,Z3298⟩⟩,⟨⟨Z813,(R Z4608 u56 56),Z813,Z813⟩,⟨Z1632,Z5606,Z1632,Z1632⟩,⟨(R u52 Z2656 52),(R (R Z6893 u71 71) u104 104),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3471⟩⟩,⟨⟨⟨Z189,Z3763,Z189,Z189⟩,⟨(R (R Z1147 u82 82) u94 94),(R Z4858 u8 8),(R (R Z1147 u82 82) u94 94),(R (R Z1147 u82 82) u94 94)⟩,⟨(R u101 Z1996 101),Z6066,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2937 121),(R (R Z7126 u71 71) u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4092,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u94 94),Z5147,(R (R (R Z1354 u74 74) u82 82) u94 94),(R (R (R Z1354 u74 74) u82 82) u94 94)⟩,⟨(R u37 Z2285 37),(R (R Z6503 u94 94) u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3186,Z7481,Z3186,Z3186⟩⟩,⟨⟨(R Z721 u94 94),Z4388,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1513,(R Z5437 u50 50),Z1513,Z1513⟩,⟨Z2437,Z6774,Z2437,Z2437⟩,Z3316⟩,⟨⟨Z830,(R Z4688 u50 50),Z830,Z830⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5691,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6940,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3551⟩⟩,⟨⟨⟨Z289,Z3835,Z289,Z289⟩,⟨(R Z1199 u71 71),Z4910,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u34 (R u10 Z2126 10) 34),(R Z6134 u71 71),(R u34 (R u10 Z2126 10) 34),(R u34 (R u10 Z2126 10) 34)⟩,⟨(R u121 Z2975 121),(R Z7162 u71 71),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4176 u56 56),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1388 91),Z5211,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2329,Z6599,Z2329,Z2329⟩,⟨Z3233,Z7675,Z3233,Z3233⟩⟩,⟨⟨Z754,Z4468,Z754,Z754⟩,⟨(R u27 Z1560 27),Z5479,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2465,Z6826,Z2465,Z2465⟩,Z3375⟩,⟨⟨(R u27 Z945 27),(R Z4755 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1815,Z5750,Z1815,Z1815⟩,⟨Z2795,Z7003,Z2795,Z2795⟩,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3619,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z980 91),(R Z4760 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u34 Z1822 34),(R Z5779 u56 56),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2802,(R Z7010 u104 104),Z2802,Z2802⟩⟩,⟨⟨(R Z296 u69 69),Z3859,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1212,Z4954,Z1212,Z1212⟩,⟨(R (R Z2168 u74 74) u98 98),(R (R Z6139 u71 71) u104 104),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u121 Z2980 121),(R Z7171 u71 71),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z634,Z4196,Z634,Z634⟩,⟨(R u91 Z1393 91),Z5236,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2350 u38 38),(R Z6610 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3251,Z7686,Z3251,Z3251⟩⟩,⟨⟨Z773,(R Z4492 u50 50),Z773,Z773⟩,⟨(R u27 Z1571 27),(R Z5496 u50 50),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u108 Z2474 108),(R Z6836 u94 94),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3670,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1038 u82 82) u116 116),(R Z4787 u8 8),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u101 Z1889 101),(R (R Z5858 u50 50) u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2842,(R Z7059 u71 71),Z2842,Z2842⟩⟩,⟨⟨(R Z405 u104 104),Z3886,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1239,Z5075,Z1239,Z1239⟩,⟨(R u108 Z2251 108),(R Z6317 u104 104),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R Z3100 u116 116),(R Z7371 u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z673,Z4276,Z673,Z673⟩,⟨(R u91 Z1427 91),Z5341,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2381,Z6706,Z2381,Z2381⟩,⟨Z3280,(R Z7774 u104 104),Z3280,Z3280⟩⟩,⟨⟨(R Z801 u8 8),Z4564,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1620,Z5584,Z1620,Z1620⟩,⟨(R (R (R Z2593 u82 82) u98 98) u116 116),Z6873,(R (R (R Z2593 u82 82) u98 98) u116 116),(R (R (R Z2593 u82 82) u98 98) u116 116)⟩,Z3441⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z3746,(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨Z1109,(R Z4829 u8 8),Z1109,Z1109⟩,⟨(R u37 Z1959 37),(R Z6000 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R Z2910 u104 104) u116 116),(R (R Z7110 u71 71) u104 104),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R u10 (R Z483 u2 2) 10),(R Z4032 u8 8),(R u10 (R Z483 u2 2) 10),(R u10 (R Z483 u2 2) 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5121 u50 50),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2267 108),Z6473,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3155,(R Z7453 u104 104),Z3155,Z3155⟩⟩,⟨⟨(R u10 Z689 10),Z4344,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1502,(R (R Z5404 u50 50) u56 56),Z1502,Z1502⟩,⟨Z2418,(R Z6739 u71 71),Z2418,Z2418⟩,⟨Z3304,(R Z7810 u104 104),Z3304,Z3304⟩⟩,⟨⟨Z818,Z4640,Z818,Z818⟩,⟨Z1650,(R Z5632 u50 50),Z1650,Z1650⟩,⟨(R (R u52 (R Z2670 u50 50) 52) u56 56),(R Z6900 u71 71),(R (R u52 (R Z2670 u50 50) 52) u56 56),(R (R u52 (R Z2670 u50 50) 52) u56 56)⟩,Z3489⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3811,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1157,(R (R Z4883 u8 8) u50 50),Z1157,Z1157⟩,⟨(R (R Z2033 u8 8) u38 38),Z6080,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2942 121),(R Z7142 u71 71),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u10 Z566 10),Z4116,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨(R u27 Z1372 27),Z5171,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u37 Z2296 37),(R Z6526 u94 94),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3198,(R Z7652 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z728,Z4424,Z728,Z728⟩,⟨Z1518,Z5443,Z1518,Z1518⟩,⟨Z2445,Z6784,Z2445,Z2445⟩,Z3326⟩,⟨⟨(R u18 Z884 18),Z4708,(R u18 Z884 18),(R u18 Z884 18)⟩,⟨Z1765,(R Z5728 u56 56),Z1765,Z1765⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6973,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u33 33),Z3635,(R (R (R u1 Z18 1) u2 2) u33 33),(R (R (R u1 Z18 1) u2 2) u33 33)⟩,⟨(R u18 Z992 18),(R Z4766 u8 8),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u52 (R u34 Z1830 34) 52),(R Z5796 u50 50),(R u52 (R u34 Z1830 34) 52),(R u52 (R u34 Z1830 34) 52)⟩,⟨Z2806,(R Z7015 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R Z322 u8 8),Z3864,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5008 u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R Z2194 u44 44),(R Z6158 u71 71),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7301,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z643,Z4212,Z643,Z643⟩,⟨(R u27 Z1399 27),Z5246,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2355 u38 38),(R Z6621 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3260,(R Z7703 u94 94),Z3260,Z3260⟩⟩,⟨⟨Z777,Z4516,Z777,Z777⟩,⟨(R u91 Z1585 91),(R Z5505 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2488,Z6851,Z2488,Z2488⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3692,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1070 85),(R (R Z4795 u8 8) u56 56),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1894 101),(R Z5869 u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2854,(R Z7067 u71 71),Z2854,Z2854⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R Z3980 u8 8),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1243,Z5089,Z1243,Z1243⟩,⟨(R u108 Z2255 108),Z6328,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z3112 57),(R Z7376 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u10 Z677 10),Z4296,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1446,Z5350,Z1446,Z1446⟩,⟨Z2388,(R Z6720 u94 94),Z2388,Z2388⟩,⟨(R Z3290 u56 56),Z7785,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨Z805,Z4580,Z805,Z805⟩,⟨Z1624,(R Z5594 u56 56),Z1624,Z1624⟩,⟨Z2639,Z6881,Z2639,Z2639⟩,Z3447⟩⟩,⟨⟨⟨Z177,Z3752,Z177,Z177⟩,⟨(R u18 Z1113 18),(R Z4838 u8 8),(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u37 Z1969 37),(R Z6030 u71 71),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2929 57),(R Z7116 u71 71),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4048 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5131,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2271 108),Z6483,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3174,(R Z7463 u104 104),Z3174,Z3174⟩⟩,⟨⟨Z699,Z4360,Z699,Z699⟩,⟨Z1506,Z5415,Z1506,Z1506⟩,⟨Z2429,(R Z6745 u71 71),Z2429,Z2429⟩,⟨Z3308,(R Z7817 u104 104),Z3308,Z3308⟩⟩,⟨⟨Z823,(R Z4660 u56 56),Z823,Z823⟩,⟨(R Z1654 u94 94),(R Z5642 u50 50),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u37 Z2706 37),(R Z6924 u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3496⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z3817,(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨(R u85 Z1175 85),(R (R Z4892 u8 8) u50 50),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u57 Z2067 57),Z6094,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2947 57),(R (R Z7147 u71 71) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z582,Z4140,Z582,Z582⟩,⟨(R u91 Z1380 91),(R (R Z5179 u50 50) u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2311 101),(R Z6572 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3207 u94 94),Z7658,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z735,Z4440,Z735,Z735⟩,⟨Z1522,Z5457,Z1522,Z1522⟩,⟨Z2455,Z6790,Z2455,Z2455⟩,Z3341⟩,⟨⟨(R u18 (R Z904 u2 2) 18),Z4724,(R u18 (R Z904 u2 2) 18),(R u18 (R Z904 u2 2) 18)⟩,⟨(R Z1788 u33 33),Z5736,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R (R (R Z2776 u38 38) u50 50) u56 56),Z6979,(R (R (R Z2776 u38 38) u50 50) u56 56),(R (R (R Z2776 u38 38) u50 50) u56 56)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u18 Z1003 18),(R Z4770 u8 8),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u108 Z1853 108),(R Z5847 u56 56),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2829 u56 56),Z7028,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z390,Z3875,Z390,Z390⟩,⟨Z1230,Z5060,Z1230,Z1230⟩,⟨(R u108 Z2201 108),Z6246,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7340,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z660,(R Z4232 u50 50),Z660,Z660⟩,⟨(R u27 Z1403 27),(R (R Z5299 u50 50) u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2371,(R Z6628 u104 104),Z2371,Z2371⟩,⟨Z3265,(R (R Z7710 u94 94) u104 104),Z3265,Z3265⟩⟩,⟨⟨Z784,(R Z4532 u50 50),Z784,Z784⟩,⟨(R u91 Z1592 91),Z5510,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2525 121),(R Z6857 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3716,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z4807 u8 8) u50 50),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1899 101),Z5954,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2858,(R (R Z7074 u71 71) u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u65 Z450 65),(R Z4000 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1247,Z5094,Z1247,Z1247⟩,⟨(R u108 Z2259 108),Z6458,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3132 121),Z7396,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z681,Z4312,Z681,Z681⟩,⟨(R Z1469 u21 21),Z5370,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2398,Z6726,Z2398,Z2398⟩,⟨Z3294,Z7790,Z3294,Z3294⟩⟩,⟨⟨Z809,Z4596,Z809,Z809⟩,⟨Z1629,Z5601,Z1629,Z1629⟩,⟨(R Z2645 u116 116),(R Z6889 u71 71),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3465⟩⟩,⟨⟨⟨Z186,Z3758,Z186,Z186⟩,⟨(R u85 Z1125 85),(R (R Z4853 u8 8) u50 50),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z1973 37),Z6054,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2933 121),(R (R Z7122 u71 71) u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4080,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u18 (R u10 Z1321 10) 18),(R Z5142 u50 50),(R u18 (R u10 Z1321 10) 18),(R u18 (R u10 Z1321 10) 18)⟩,⟨(R u108 Z2275 108),(R Z6498 u94 94),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3181,Z7474,Z3181,Z3181⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4376,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨Z1510,Z5432,Z1510,Z1510⟩,⟨Z2433,Z6770,Z2433,Z2433⟩,⟨Z3313,Z7847,Z3313,Z3313⟩⟩,⟨⟨Z827,(R Z4676 u50 50),Z827,Z827⟩,⟨(R Z1658 u94 94),(R Z5659 u56 56),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u101 Z2729 101),(R Z6935 u94 94),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3545⟩⟩,⟨⟨⟨Z285,Z3824,Z285,Z285⟩,⟨Z1183,Z4906,Z1183,Z1183⟩,⟨(R u121 Z2106 121),(R Z6124 u71 71),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2953 57),(R Z7158 u71 71),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4160,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1384 91),(R Z5189 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2320 101),Z6594,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3211,(R Z7665 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z747,(R Z4456 u56 56),Z747,Z747⟩,⟨(R u27 Z1554 27),Z5462,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2461 u44 44),(R Z6821 u104 104),(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3359⟩,⟨⟨(R (R u18 (R Z909 u2 2) 18) u50 50),(R Z4751 u8 8),(R (R u18 (R Z909 u2 2) 18) u50 50),(R (R u18 (R Z909 u2 2) 18) u50 50)⟩,⟨Z1812,(R Z5747 u56 56),Z1812,Z1812⟩,⟨Z2790,(R Z6986 u94 94),Z2790,Z2790⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3661,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1021,(R (R Z4778 u8 8) u50 50),Z1021,Z1021⟩,⟨(R u37 Z1881 37),Z5851,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2837,Z7035,Z2837,Z2837⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z3881,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨Z1235,(R Z5067 u50 50),Z1235,Z1235⟩,⟨Z2209,Z6286,Z2209,Z2209⟩,⟨Z3052,(R Z7350 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R Z669 u69 69),Z4252,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1423 91),Z5316,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2377,Z6681,Z2377,Z2377⟩,⟨Z3271,(R Z7731 u94 94),Z3271,Z3271⟩⟩,⟨⟨Z793,Z4548,Z793,Z793⟩,⟨Z1606,(R Z5538 u56 56),Z1606,Z1606⟩,⟨(R (R Z2589 u82 82) u116 116),(R Z6862 u104 104),(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3724,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1095,(R Z4815 u8 8),Z1095,Z1095⟩,⟨(R u101 Z1940 101),Z5982,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2900,(R Z7080 u71 71),Z2900,Z2900⟩⟩,⟨⟨(R u10 Z475 10),(R Z4016 u8 8),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1252,Z5115,Z1252,Z1252⟩,⟨(R u108 Z2263 108),(R Z6464 u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3142 121),(R Z7435 u94 94),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z685,Z4328,Z685,Z685⟩,⟨Z1489,Z5380,Z1489,Z1489⟩,⟨Z2408,(R Z6732 u71 71),Z2408,Z2408⟩,⟨Z3299,(R Z7805 u104 104),Z3299,Z3299⟩⟩,⟨⟨Z814,Z4612,Z814,Z814⟩,⟨Z1640,Z5607,Z1640,Z1640⟩,⟨(R u52 Z2657 52),(R Z6895 u71 71),(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3472⟩⟩,⟨⟨⟨Z190,Z3764,Z190,Z190⟩,⟨Z1148,(R Z4861 u8 8),Z1148,Z1148⟩,⟨(R u101 Z1998 101),(R Z6069 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2938 121),(R (R Z7127 u71 71) u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4096,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1356 u74 74) u94 94),(R Z5153 u56 56),(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,⟨(R u37 Z2287 37),(R (R Z6504 u94 94) u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3187,Z7482,Z3187,Z3187⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4396,(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨Z1514,Z5438,Z1514,Z1514⟩,⟨Z2438,Z6776,Z2438,Z2438⟩,Z3317⟩,⟨⟨(R u18 (R u1 Z833 1) 18),(R Z4692 u50 50),(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u38 38) u50 50),(R (R Z5694 u50 50) u56 56),(R (R (R u34 (R Z1733 u33 33) 34) u38 38) u50 50),(R (R (R u34 (R Z1733 u33 33) 34) u38 38) u50 50)⟩,⟨(R u101 Z2738 101),Z6941,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3572⟩⟩,⟨⟨⟨Z290,Z3837,Z290,Z290⟩,⟨Z1201,Z4911,Z1201,Z1201⟩,⟨(R u34 (R u10 Z2135 10) 34),(R Z6135 u71 71),(R u34 (R u10 Z2135 10) 34),(R u34 (R u10 Z2135 10) 34)⟩,⟨(R u121 Z2976 121),(R Z7164 u71 71),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4180,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1389 91),(R Z5216 u50 50),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2335,(R Z6605 u104 104),Z2335,Z2335⟩,⟨Z3234,Z7676,Z3234,Z3234⟩⟩,⟨⟨Z757,Z4472,Z757,Z757⟩,⟨(R u27 Z1564 27),(R Z5488 u50 50),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u108 Z2467 108),(R Z6830 u94 94),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3376⟩,⟨⟨(R u27 Z954 27),(R Z4756 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1817,Z5751,Z1817,Z1817⟩,⟨Z2797,Z7004,Z2797,Z2797⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3620,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z982 91),(R Z4761 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u52 Z1824 52),(R Z5783 u56 56),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2803,(R Z7011 u104 104),Z2803,Z2803⟩⟩,⟨⟨(R Z297 u69 69),Z3860,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1222 u8 8),(R Z4960 u50 50),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2170,(R (R Z6140 u71 71) u104 104),Z2170,Z2170⟩,⟨(R u121 Z2981 121),(R Z7172 u71 71),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z639,Z4200,Z639,Z639⟩,⟨(R u27 Z1395 27),Z5237,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2351 u38 38),(R Z6612 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3257,(R (R Z7697 u94 94) u104 104),Z3257,Z3257⟩⟩,⟨⟨(R Z774 u71 71),(R Z4500 u56 56),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u27 Z1572 27),(R Z5497 u50 50),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2477,(R Z6837 u94 94),Z2477,Z2477⟩,Z3385⟩⟩,⟨⟨⟨Z88,Z3689,Z88,Z88⟩,⟨(R (R Z1039 u82 82) u116 116),(R Z4788 u8 8),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u101 Z1890 101),(R (R Z5859 u50 50) u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2843,(R (R Z7060 u71 71) u104 104),Z2843,Z2843⟩⟩,⟨⟨Z406,Z3888,Z406,Z406⟩,⟨Z1240,Z5077,Z1240,Z1240⟩,⟨(R u108 Z2252 108),(R Z6318 u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3105,(R Z7372 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z674,Z4280,Z674,Z674⟩,⟨(R u91 Z1428 91),Z5342,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2382,(R Z6713 u71 71),Z2382,Z2382⟩,⟨Z3283,(R Z7775 u104 104),Z3283,Z3283⟩⟩,⟨⟨(R Z802 u8 8),(R Z4568 u50 50),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1621,Z5585,Z1621,Z1621⟩,⟨Z2594,Z6875,Z2594,Z2594⟩,Z3443⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z3747,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨Z1110,(R Z4831 u8 8),Z1110,Z1110⟩,⟨(R u37 Z1960 37),Z6018,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z7112 u71 71),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u10 (R Z484 u2 2) 10),(R (R Z4036 u8 8) u56 56),(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5123 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2268 108),Z6474,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3158,Z7456,Z3158,Z3158⟩⟩,⟨⟨(R u10 Z690 10),(R Z4348 u50 50),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1503,(R Z5408 u56 56),Z1503,Z1503⟩,⟨Z2420,(R (R Z6740 u71 71) u104 104),Z2420,Z2420⟩,⟨Z3305,(R Z7811 u104 104),Z3305,Z3305⟩⟩,⟨⟨Z819,Z4648,Z819,Z819⟩,⟨Z1651,(R Z5634 u56 56),Z1651,Z1651⟩,⟨(R (R u52 (R Z2673 u50 50) 52) u56 56),Z6917,(R (R u52 (R Z2673 u50 50) 52) u56 56),(R (R u52 (R Z2673 u50 50) 52) u56 56)⟩,Z3491⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3813,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1158,(R (R Z4885 u8 8) u56 56),Z1158,Z1158⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6082,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2943 121),(R Z7143 u71 71),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u10 Z576 10),Z4120,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u27 Z1377 27),(R Z5174 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2304 101),(R Z6569 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3201,Z7654,Z3201,Z3201⟩⟩,⟨⟨Z729,Z4428,Z729,Z729⟩,⟨Z1519,Z5447,Z1519,Z1519⟩,⟨Z2449,(R Z6785 u104 104),Z2449,Z2449⟩,Z3327⟩,⟨⟨(R u18 Z885 18),(R Z4712 u56 56),(R u18 Z885 18),(R u18 Z885 18)⟩,⟨Z1773,(R Z5732 u50 50),Z1773,Z1773⟩,⟨Z2753,(R Z6974 u104 104),Z2753,Z2753⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3637,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u18 Z1000 18),(R Z4767 u8 8),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R u34 Z1831 34),Z5829,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨Z2821,Z7022,Z2821,Z2821⟩⟩,⟨⟨(R Z323 u8 8),Z3866,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5038 u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2195 u44 44),(R Z6160 u71 71),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7304,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z644,Z4216,Z644,Z644⟩,⟨(R u27 Z1400 27),Z5261,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2365,(R Z6622 u104 104),Z2365,Z2365⟩,⟨Z3262,(R (R Z7706 u94 94) u104 104),Z3262,Z3262⟩⟩,⟨⟨Z778,Z4520,Z778,Z778⟩,⟨(R u91 Z1586 91),Z5506,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u57 Z2503 57),Z6853,(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3694,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 Z1073 85),(R Z4799 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1895 101),(R Z5870 u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2855,(R Z7070 u71 71),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z417 1),(R Z3984 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1244,Z5090,Z1244,Z1244⟩,⟨(R u108 Z2256 108),Z6338,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z3116 57),Z7383,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u10 Z678 10),(R Z4300 u56 56),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1447,Z5352,Z1447,Z1447⟩,⟨Z2389,Z6722,Z2389,Z2389⟩,⟨Z3291,Z7786,Z3291,Z3291⟩⟩,⟨⟨Z806,Z4584,Z806,Z806⟩,⟨Z1626,Z5596,Z1626,Z1626⟩,⟨(R Z2641 u116 116),Z6882,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3449⟩⟩,⟨⟨⟨Z180,Z3755,Z180,Z180⟩,⟨(R u18 Z1114 18),(R Z4842 u8 8),(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R u37 Z1970 37),Z6038,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2930 121),(R Z7117 u71 71),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4052,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5134 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2272 108),Z6485,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3176,(R Z7465 u104 104),Z3176,Z3176⟩⟩,⟨⟨Z701,Z4364,Z701,Z701⟩,⟨Z1507,Z5417,Z1507,Z1507⟩,⟨Z2430,(R Z6746 u71 71),Z2430,Z2430⟩,⟨Z3309,Z7835,Z3309,Z3309⟩⟩,⟨⟨Z824,Z4664,Z824,Z824⟩,⟨(R Z1655 u94 94),(R Z5649 u56 56),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u37 Z2708 37),Z6926,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3538⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z3818,(R (R (R Z270 u2 2) u8 8) u38 38),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨(R u85 Z1176 85),(R (R Z4898 u8 8) u56 56),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R Z2086 u33 33),(R Z6106 u71 71),(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨(R u57 Z2949 57),(R (R Z7149 u71 71) u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z590 u44 44),Z4148,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1381 91),(R Z5180 u50 50),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2313 101),Z6578,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3208 u94 94),(R Z7661 u104 104),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z737,Z4444,Z737,Z737⟩,⟨Z1524,(R Z5458 u50 50),Z1524,Z1524⟩,⟨(R Z2457 u44 44),Z6791,(R Z2457 u44 44),(R Z2457 u44 44)⟩,Z3351⟩,⟨⟨(R (R u18 (R Z906 u2 2) 18) u50 50),Z4728,(R (R u18 (R Z906 u2 2) 18) u50 50),(R (R u18 (R Z906 u2 2) 18) u50 50)⟩,⟨(R Z1789 u33 33),Z5737,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6980,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u52 (R u18 Z1005 18) 52),(R Z4771 u8 8),(R u52 (R u18 Z1005 18) 52),(R u52 (R u18 Z1005 18) 52)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R Z5848 u56 56),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R Z2830 u56 56),Z7029,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z391,Z3876,Z391,Z391⟩,⟨Z1232,Z5062,Z1232,Z1232⟩,⟨(R u108 Z2203 108),(R Z6262 u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7344 u94 94),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4236,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1404 27),(R Z5301 u50 50),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2374,Z6662,Z2374,Z2374⟩,⟨Z3267,(R (R Z7711 u94 94) u104 104),Z3267,Z3267⟩⟩,⟨⟨Z787,Z4536,Z787,Z787⟩,⟨(R u91 Z1596 91),Z5519,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2529 121),(R Z6858 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3718,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z4809 u8 8) u56 56),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1901 101),Z5955,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2887,(R Z7076 u71 71),Z2887,Z2887⟩⟩,⟨⟨(R u10 Z462 10),(R Z4004 u8 8),(R u10 Z462 10),(R u10 Z462 10)⟩,⟨Z1249,Z5095,Z1249,Z1249⟩,⟨(R u108 Z2260 108),(R Z6461 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z3136 121),(R Z7426 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u10 Z682 10),Z4316,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1470,Z5372,Z1470,Z1470⟩,⟨Z2401,Z6728,Z2401,Z2401⟩,⟨Z3295,Z7795,Z3295,Z3295⟩⟩,⟨⟨Z811,(R Z4600 u50 50),Z811,Z811⟩,⟨Z1630,(R Z5602 u50 50),Z1630,Z1630⟩,⟨Z2646,(R (R Z6890 u71 71) u94 94),Z2646,Z2646⟩,Z3469⟩⟩,⟨⟨⟨Z187,Z3760,Z187,Z187⟩,⟨(R u85 Z1131 85),(R (R Z4855 u8 8) u56 56),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u37 Z1974 37),(R Z6058 u94 94),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2934 121),(R (R Z7123 u71 71) u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4084,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u18 (R u10 Z1324 10) 18),(R Z5144 u56 56),(R u18 (R u10 Z1324 10) 18),(R u18 (R u10 Z1324 10) 18)⟩,⟨Z2276,(R (R Z6501 u94 94) u104 104),Z2276,Z2276⟩,⟨Z3182,Z7476,Z3182,Z3182⟩⟩,⟨⟨(R Z719 u74 74),Z4380,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1511,Z5433,Z1511,Z1511⟩,⟨Z2434,(R Z6771 u104 104),Z2434,Z2434⟩,Z3314⟩,⟨⟨Z828,(R (R Z4680 u50 50) u56 56),Z828,Z828⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5661,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2732 101),Z6937,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3546⟩⟩,⟨⟨⟨Z287,Z3825,Z287,Z287⟩,⟨(R u85 Z1187 85),Z4908,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2112,(R (R Z6126 u71 71) u94 94),Z2112,Z2112⟩,⟨(R u121 Z2973 121),(R Z7160 u71 71),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z608,Z4164,Z608,Z608⟩,⟨(R u91 Z1385 91),Z5192,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2322 101),Z6597,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3219,(R Z7666 u104 104),Z3219,Z3219⟩⟩,⟨⟨Z751,Z4460,Z751,Z751⟩,⟨(R u27 Z1558 27),Z5463,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u108 Z2462 108),Z6823,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3372⟩,⟨⟨Z936,(R Z4752 u8 8),Z936,Z936⟩,⟨Z1813,(R Z5748 u56 56),Z1813,Z1813⟩,⟨Z2792,(R Z6989 u94 94),Z2792,Z2792⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3663,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,(R (R Z4780 u8 8) u56 56),Z1032,Z1032⟩,⟨(R u37 Z1885 37),Z5852,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2839,(R Z7053 u71 71),Z2839,Z2839⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z3882,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨Z1236,(R Z5069 u56 56),Z1236,Z1236⟩,⟨Z2214,Z6302,Z2214,Z2214⟩,⟨(R Z3075 u44 44),(R Z7362 u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R Z670 u69 69),Z4256,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1424 91),Z5317,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2378,Z6682,Z2378,Z2378⟩,⟨Z3274,(R Z7770 u104 104),Z3274,Z3274⟩⟩,⟨⟨Z796,Z4552,Z796,Z796⟩,⟨Z1608,Z5569,Z1608,Z1608⟩,⟨(R (R (R Z2590 u82 82) u98 98) u116 116),Z6869,(R (R (R Z2590 u82 82) u98 98) u116 116),(R (R (R Z2590 u82 82) u98 98) u116 116)⟩,Z3434⟩⟩,⟨⟨⟨Z141,Z3742,Z141,Z141⟩,⟨(R u18 Z1106 18),(R Z4818 u8 8),(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u101 Z1941 101),(R Z5986 u94 94),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7081 u71 71),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u10 Z478 10),(R Z4020 u8 8),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1253,Z5116,Z1253,Z1253⟩,⟨(R u108 Z2264 108),Z6469,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3143 121),(R (R Z7436 u94 94) u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z686,Z4332,Z686,Z686⟩,⟨(R u85 Z1493 85),(R Z5384 u50 50),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2411,(R Z6733 u71 71),Z2411,Z2411⟩,⟨Z3300,(R Z7806 u104 104),Z3300,Z3300⟩⟩,⟨⟨Z815,Z4616,Z815,Z815⟩,⟨Z1641,(R Z5611 u50 50),Z1641,Z1641⟩,⟨(R u52 Z2667 52),(R Z6896 u71 71),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3473⟩⟩,⟨⟨⟨Z191,Z3799,Z191,Z191⟩,⟨Z1154,(R (R Z4862 u8 8) u50 50),Z1154,Z1154⟩,⟨(R (R Z2009 u71 71) u104 104),(R Z6070 u104 104),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨(R u121 Z2939 121),(R (R Z7137 u71 71) u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4100 u50 50),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R Z1357 u74 74) u82 82),(R Z5159 u50 50),(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨(R u37 Z2290 37),(R Z6512 u94 94),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3192,Z7487,Z3192,Z3192⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z4412,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨Z1515,(R Z5439 u56 56),Z1515,Z1515⟩,⟨Z2439,Z6777,Z2439,Z2439⟩,Z3319⟩,⟨⟨(R u18 (R u1 Z840 1) 18),(R Z4696 u56 56),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u38 38),(R Z5713 u56 56),(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u38 38)⟩,⟨(R u101 Z2740 101),Z6943,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3574⟩⟩,⟨⟨⟨Z293,Z3841,Z293,Z293⟩,⟨Z1202,(R Z4917 u56 56),Z1202,Z1202⟩,⟨(R u34 (R u10 Z2137 10) 34),(R Z6136 u71 71),(R u34 (R u10 Z2137 10) 34),(R u34 (R u10 Z2137 10) 34)⟩,⟨(R u121 Z2977 121),(R Z7165 u71 71),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z612 u74 74),Z4184,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1390 91),(R Z5218 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2341,(R Z6606 u104 104),Z2341,Z2341⟩,⟨Z3245,Z7679,Z3245,Z3245⟩⟩,⟨⟨Z760,Z4476,Z760,Z760⟩,⟨(R u27 Z1565 27),(R Z5490 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u108 Z2468 108),(R (R Z6831 u94 94) u104 104),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3378⟩,⟨⟨(R u91 Z967 91),(R Z4757 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1818,(R Z5755 u50 50),Z1818,Z1818⟩,⟨Z2799,Z7006,Z2799,Z2799⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3632,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z985,(R (R Z4762 u8 8) u50 50),Z985,Z985⟩,⟨Z1825,(R Z5784 u56 56),Z1825,Z1825⟩,⟨Z2804,(R Z7013 u104 104),Z2804,Z2804⟩⟩,⟨⟨(R Z298 u69 69),Z3861,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4981,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2188,(R Z6146 u71 71),Z2188,Z2188⟩,⟨(R u121 Z2982 121),(R Z7296 u94 94),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z640,Z4204,Z640,Z640⟩,⟨(R u27 Z1397 27),(R Z5241 u50 50),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2353 u38 38),(R Z6618 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3258,(R Z7699 u94 94),Z3258,Z3258⟩⟩,⟨⟨(R Z775 u71 71),Z4504,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u91 Z1580 91),(R Z5499 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 Z2480 108),(R Z6848 u104 104),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3690,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1040 u116 116),(R Z4789 u8 8),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1891 101),(R Z5863 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2850,(R Z7065 u71 71),Z2850,Z2850⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3891,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1241,Z5078,Z1241,Z1241⟩,⟨(R u108 Z2253 108),(R Z6319 u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z3106 57),(R Z7374 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z675,Z4284,Z675,Z675⟩,⟨(R u91 Z1429 91),Z5345,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2385,Z6715,Z2385,Z2385⟩,⟨(R Z3288 u56 56),Z7782,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R Z803 u8 8),Z4572,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1622,Z5587,Z1622,Z1622⟩,⟨(R u52 Z2600 52),Z6876,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3445⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),Z3749,(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,⟨Z1111,(R (R Z4832 u8 8) u50 50),Z1111,Z1111⟩,⟨(R u37 Z1961 37),Z6021,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2915 57),(R Z7113 u71 71),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u10 (R Z485 u2 2) 10),(R Z4040 u8 8),(R u10 (R Z485 u2 2) 10),(R u10 (R Z485 u2 2) 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5126,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2269 108),Z6481,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3172,Z7460,Z3172,Z3172⟩⟩,⟨⟨Z691,Z4352,Z691,Z691⟩,⟨Z1504,Z5411,Z1504,Z1504⟩,⟨Z2427,(R Z6742 u71 71),Z2427,Z2427⟩,⟨Z3306,(R Z7815 u104 104),Z3306,Z3306⟩⟩,⟨⟨Z820,(R Z4652 u50 50),Z820,Z820⟩,⟨Z1652,Z5636,Z1652,Z1652⟩,⟨Z2700,Z6920,Z2700,Z2700⟩,Z3493⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3814,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1169 u21 21),(R Z4887 u8 8),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6090,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2944 121),(R Z7144 u71 71),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u10 Z577 10),Z4124,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u91 Z1378 91),Z5177,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2307 101),(R Z6570 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3205,Z7655,Z3205,Z3205⟩⟩,⟨⟨Z731,Z4432,Z731,Z731⟩,⟨Z1520,(R Z5450 u56 56),Z1520,Z1520⟩,⟨Z2450,Z6787,Z2450,Z2450⟩,Z3337⟩,⟨⟨(R u18 Z888 18),(R Z4716 u56 56),(R u18 Z888 18),(R u18 Z888 18)⟩,⟨(R Z1786 u33 33),(R Z5734 u56 56),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2762,Z6976,Z2762,Z2762⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u18 Z1001 18),(R Z4768 u8 8),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u52 (R u34 Z1834 34) 52),(R (R Z5839 u50 50) u56 56),(R u52 (R u34 Z1834 34) 52),(R u52 (R u34 Z1834 34) 52)⟩,⟨Z2824,Z7024,Z2824,Z2824⟩⟩,⟨⟨(R Z324 u8 8),Z3868,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1228,(R Z5047 u56 56),Z1228,Z1228⟩,⟨(R u108 Z2197 108),(R Z6162 u71 71),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7334,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z647,Z4224,Z647,Z647⟩,⟨(R u27 Z1401 27),(R Z5264 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2368,(R Z6623 u104 104),Z2368,Z2368⟩,⟨Z3263,(R (R Z7707 u94 94) u104 104),Z3263,Z3263⟩⟩,⟨⟨Z780,Z4524,Z780,Z780⟩,⟨(R u91 Z1590 91),Z5507,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2516 121),Z6854,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3696,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1077 85),(R Z4800 u8 8),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 Z1896 101),(R Z5871 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2856,(R (R Z7071 u71 71) u94 94),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z443 65),(R Z3988 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1245,Z5091,Z1245,Z1245⟩,⟨(R u108 Z2257 108),Z6341,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z3117 57),Z7385,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z679,Z4304,Z679,Z679⟩,⟨Z1450,Z5366,Z1450,Z1450⟩,⟨Z2392,(R Z6723 u104 104),Z2392,Z2392⟩,⟨Z3292,Z7788,Z3292,Z3292⟩⟩,⟨⟨Z807,Z4588,Z807,Z807⟩,⟨Z1627,Z5598,Z1627,Z1627⟩,⟨(R Z2642 u116 116),Z6883,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3454⟩⟩,⟨⟨⟨Z184,Z3756,Z184,Z184⟩,⟨Z1115,(R (R Z4843 u8 8) u50 50),Z1115,Z1115⟩,⟨(R u37 Z1971 37),Z6042,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2931 121),(R (R Z7119 u71 71) u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4056,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1307,Z5139,Z1307,Z1307⟩,⟨(R u108 Z2273 108),Z6486,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3178,(R Z7466 u104 104),Z3178,Z3178⟩⟩,⟨⟨Z706,Z4368,Z706,Z706⟩,⟨Z1508,Z5418,Z1508,Z1508⟩,⟨Z2431,(R Z6747 u71 71),Z2431,Z2431⟩,⟨Z3310,Z7836,Z3310,Z3310⟩⟩,⟨⟨Z825,Z4668,Z825,Z825⟩,⟨(R Z1656 u94 94),Z5656,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u37 Z2712 37),Z6927,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3539⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3820,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1178 85),(R (R Z4899 u8 8) u56 56),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u121 Z2093 121),(R Z6110 u71 71),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2950 57),(R (R Z7150 u71 71) u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z596,Z4152,Z596,Z596⟩,⟨(R u91 Z1382 91),(R Z5187 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2316 101),Z6584,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3209 u94 94),(R Z7662 u104 104),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z739,(R Z4448 u50 50),Z739,Z739⟩,⟨Z1525,(R Z5460 u56 56),Z1525,Z1525⟩,⟨(R Z2458 u44 44),Z6792,(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3352⟩,⟨⟨(R (R u18 (R Z907 u2 2) 18) u50 50),Z4732,(R (R u18 (R Z907 u2 2) 18) u50 50),(R (R u18 (R Z907 u2 2) 18) u50 50)⟩,⟨(R Z1791 u33 33),(R (R Z5739 u50 50) u56 56),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R (R Z2778 u38 38) u50 50),(R Z6983 u94 94),(R (R Z2778 u38 38) u50 50),(R (R Z2778 u38 38) u50 50)⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3645,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u52 Z1007 52),(R Z4773 u8 8),(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u37 Z1879 37),(R Z5849 u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2831 u56 56),Z7030,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z393,Z3879,Z393,Z393⟩,⟨Z1233,Z5065,Z1233,Z1233⟩,⟨(R u108 Z2205 108),(R Z6264 u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7345 u94 94) u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4240 u56 56),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1421 91),(R Z5309 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2375,Z6665,Z2375,Z2375⟩,⟨Z3268,(R Z7720 u94 94),Z3268,Z3268⟩⟩,⟨⟨Z789,(R Z4540 u56 56),Z789,Z789⟩,⟨(R u91 Z1597 91),(R Z5528 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2537,(R Z6860 u104 104),Z2537,Z2537⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4812 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5958 u71 71),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2889,(R Z7077 u71 71),Z2889,Z2889⟩⟩,⟨⟨(R u10 Z471 10),(R Z4008 u8 8),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1250,(R Z5096 u50 50),Z1250,Z1250⟩,⟨(R u108 Z2261 108),(R Z6462 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3137 121),Z7429,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u10 Z683 10),Z4320,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R Z1473 u21 21),(R Z5376 u50 50),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2404,Z6729,Z2404,Z2404⟩,⟨Z3297,Z7796,Z3297,Z3297⟩⟩,⟨⟨Z812,Z4604,Z812,Z812⟩,⟨Z1631,(R Z5604 u56 56),Z1631,Z1631⟩,⟨(R u52 Z2655 52),(R Z6892 u71 71),(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3470⟩⟩,⟨⟨⟨Z188,Z3762,Z188,Z188⟩,⟨Z1137,(R Z4857 u8 8),Z1137,Z1137⟩,⟨(R u101 Z1995 101),(R Z6060 u94 94),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2935 121),(R (R Z7125 u71 71) u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4088,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u18 (R u10 Z1327 10) 18),Z5146,(R u18 (R u10 Z1327 10) 18),(R u18 (R u10 Z1327 10) 18)⟩,⟨(R u37 Z2278 37),(R (R Z6502 u94 94) u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3184,Z7478,Z3184,Z3184⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4384,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨Z1512,Z5436,Z1512,Z1512⟩,⟨Z2435,Z6773,Z2435,Z2435⟩,Z3315⟩,⟨⟨Z829,(R Z4684 u50 50),Z829,Z829⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5689 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2734 101),(R Z6938 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3550⟩⟩,⟨⟨⟨Z288,Z3830,Z288,Z288⟩,⟨(R u85 Z1189 85),Z4909,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2117,(R Z6133 u71 71),Z2117,Z2117⟩,⟨(R u121 Z2974 121),(R Z7161 u71 71),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4168 u50 50),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1387 91),Z5209,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2325,Z6598,Z2325,Z2325⟩,⟨Z3232,Z7673,Z3232,Z3232⟩⟩,⟨⟨Z753,Z4464,Z753,Z753⟩,⟨(R u27 Z1559 27),(R Z5467 u50 50),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2464,Z6824,Z2464,Z2464⟩,Z3373⟩,⟨⟨(R u27 Z941 27),(R Z4753 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1814,(R Z5749 u56 56),Z1814,Z1814⟩,⟨Z2794,(R Z7001 u104 104),Z2794,Z2794⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3665,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1036 u82 82),(R Z4782 u8 8),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u37 Z1886 37),(R (R Z5853 u50 50) u56 56),(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨Z2840,(R Z7056 u71 71),Z2840,Z2840⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z3883,(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨Z1237,Z5072,Z1237,Z1237⟩,⟨Z2222,(R Z6308 u94 94),Z2222,Z2222⟩,⟨(R u108 Z3090 108),Z7364,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z671,Z4264,Z671,Z671⟩,⟨(R u91 Z1425 91),(R Z5321 u50 50),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2379,Z6701,Z2379,Z2379⟩,⟨Z3276,(R Z7771 u104 104),Z3276,Z3276⟩⟩,⟨⟨(R Z798 u8 8),Z4556,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1617,Z5580,Z1617,Z1617⟩,⟨(R (R (R Z2591 u82 82) u98 98) u116 116),Z6871,(R (R (R Z2591 u82 82) u98 98) u116 116),(R (R (R Z2591 u82 82) u98 98) u116 116)⟩,Z3437⟩⟩,⟨⟨⟨Z161,Z3743,Z161,Z161⟩,⟨(R u18 Z1107 18),(R Z4827 u8 8),(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R (R Z1957 u98 98) u104 104),Z5994,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R (R Z2908 u104 104) u116 116),(R (R Z7107 u71 71) u94 94),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R u10 (R Z480 u2 2) 10),(R Z4024 u8 8),(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5117,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2265 108),Z6470,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3144 121),(R Z7438 u94 94),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z687,Z4336,Z687,Z687⟩,⟨(R Z1496 u94 94),(R Z5399 u56 56),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2414,(R Z6736 u71 71),Z2414,Z2414⟩,⟨Z3301,(R Z7807 u104 104),Z3301,Z3301⟩⟩,⟨⟨Z816,Z4620,Z816,Z816⟩,⟨Z1642,(R Z5619 u50 50),Z1642,Z1642⟩,⟨(R (R u52 (R Z2668 u50 50) 52) u56 56),(R Z6898 u71 71),(R (R u52 (R Z2668 u50 50) 52) u56 56),(R (R u52 (R Z2668 u50 50) 52) u56 56)⟩,Z3475⟩⟩,⟨⟨⟨Z192,Z3800,Z192,Z192⟩,⟨Z1155,(R (R Z4872 u8 8) u56 56),Z1155,Z1155⟩,⟨Z2016,(R Z6071 u104 104),Z2016,Z2016⟩,⟨(R u121 Z2940 121),(R Z7139 u71 71),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z560,(R Z4108 u56 56),Z560,Z560⟩,⟨(R (R (R Z1358 u74 74) u82 82) u94 94),Z5163,(R (R (R Z1358 u74 74) u82 82) u94 94),(R (R (R Z1358 u74 74) u82 82) u94 94)⟩,⟨(R u37 Z2291 37),(R Z6522 u94 94),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3195,(R (R Z7635 u94 94) u104 104),Z3195,Z3195⟩⟩,⟨⟨Z724,Z4416,Z724,Z724⟩,⟨Z1516,Z5441,Z1516,Z1516⟩,⟨Z2443,Z6778,Z2443,Z2443⟩,Z3321⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4700,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38) u50 50),(R Z5721 u56 56),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38) u50 50),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38) u50 50)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6945,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3575⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3854,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1203,Z4924,Z1203,Z1203⟩,⟨(R u108 Z2144 108),(R (R Z6137 u71 71) u104 104),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2978 121),(R Z7166 u71 71),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z618,Z4188,Z618,Z618⟩,⟨(R u91 Z1391 91),(R Z5231 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2345,(R Z6607 u104 104),Z2345,Z2345⟩,⟨Z3246,Z7680,Z3246,Z3246⟩⟩,⟨⟨(R Z771 u71 71),Z4484,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u27 Z1566 27),(R Z5494 u50 50),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2471,(R Z6833 u94 94),Z2471,Z2471⟩,Z3380⟩,⟨⟨(R u91 Z971 91),(R Z4758 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u34 Z1819 34),(R Z5770 u56 56),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨Z2800,Z7007,Z2800,Z2800⟩,Z3615⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35387 ok35387)
