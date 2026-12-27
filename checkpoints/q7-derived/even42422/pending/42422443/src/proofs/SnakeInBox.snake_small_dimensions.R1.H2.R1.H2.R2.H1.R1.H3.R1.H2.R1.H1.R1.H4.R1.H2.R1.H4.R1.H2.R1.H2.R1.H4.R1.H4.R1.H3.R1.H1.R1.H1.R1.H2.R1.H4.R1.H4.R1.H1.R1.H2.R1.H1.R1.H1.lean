import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s33445 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211631) (lf 57349) (lf 57349)) (node (lf 12148121763) (lf 116561319559252) (lf 12148121763) (lf 12148121763)) (node (lf 1794255) (lf 1080973873812209716) (lf 1794255) (lf 1794255)) (node (lf 70926084186193) (lf 9395798028) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1155211) (lf 756690508633669660) (lf 1155211) (lf 1155211)) (node (lf 7449468943) (lf 139647305891964) (lf 7449468943) (lf 7449468943)) (node (lf 1098999269653364884) (lf 1144046260170244208) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17114816731) (lf 122055723565076) (lf 17114816731) (lf 17114816731))) (node (node (lf 7822230220957885309074) (lf 963862688562855976) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416622761) (lf 774704906136551452) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701911) (lf 16577151002) (lf 69825498701911) (lf 69825498701911)) (node (lf 1157564758855909568) (lf 130856648556636) (lf 1157564758855909568) (lf 1157564758855909568))) (node (node (lf 33537050976269) (lf 1116991672963498036) (lf 33537050976269) (lf 33537050976269)) (node (lf 4228341807) (lf 8486340030305348829214) (lf 4228341807) (lf 4228341807)) (node (lf 7449976939) (lf 8117197971152999383048) (lf 7449976939) (lf 7449976939)) (lf 3522871))) (node (node (node (lf 1138823) (lf 3375485) (lf 1138823) (lf 1138823)) (node (lf 1026919682631073924) (lf 1035945571368353878) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 5302181903) (lf 1080973874214862906) (lf 5302181903) (lf 5302181903)) (node (lf 2056437) (lf 1152998479011282956) (lf 2056437) (lf 2056437))) (node (node (lf 1216014783430647814) (lf 963877533110681628) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1482931) (lf 900806797093486616) (lf 1482931) (lf 1482931)) (node (lf 16711868617) (lf 1117024657305698416) (lf 16711868617) (lf 16711868617)) (node (lf 70927023726687) (lf 8707854076080038838292) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 13745439023113) (lf 878300894926897196) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001528627387) (lf 9150422815860589019164) (lf 138001528627387) (lf 138001528627387)) (node (lf 1144036915261587614) (lf 13288529990) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3326217) (lf 1153030364848504900) (lf 3326217) (lf 3326217))) (node (node (lf 121508719730843) (lf 1035935129162006586) (lf 121508719730843) (lf 121508719730843)) (node (lf 1581121) (lf 1035937876733116456) (lf 1581121) (lf 1581121)) (node (lf 62129722662957) (lf 9127362568) (lf 62129722662957) (lf 62129722662957)) (lf 3293509))) (node (node (node (lf 4630683653) (lf 702645114081869848) (lf 4630683653) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 131954482479200) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 184724396580942) (lf 109964048695360) (lf 184724396580942) (lf 184724396580942)) (node (lf 8389566565) (lf 84671925010446) (lf 8389566565) (lf 8389566565))) (node (node (lf 1204243) (lf 878296495940796446) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759956) (lf 9150422813661565763608) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6241869851) (lf 936823494652878856) (lf 6241869851) (lf 6241869851)) (node (lf 9408965512754617893054) (lf 8117504225823265783834) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 101715094446217) (lf 107213927448620) (lf 101715094446217) (lf 101715094446217)) (node (lf 33539064438813) (lf 8486466129995403804700) (lf 33539064438813) (lf 33539064438813)) (node (lf 6778806341) (lf 16577839214) (lf 6778806341) (lf 6778806341)) (node (lf 3375385) (lf 8191345269503022563398) (lf 3375385) (lf 3375385))) (node (node (lf 10551816850382935736334) (lf 1026926277485690944) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1630403) (lf 864785694777147436) (lf 1630403) (lf 1630403)) (node (lf 1957999) (lf 8117459179931387346952) (lf 1957999) (lf 1957999)) (lf 3260753))) (node (node (node (lf 13355786375) (lf 954870333587488792) (lf 13355786375) (lf 13355786375)) (node (lf 1342130966965370924) (lf 1144039659006836836) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 8043744303020015894674) (lf 116561655332948) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974935) (lf 9445624756539425865742) (lf 974935) (lf 974935))) (node (node (lf 46731190542357) (lf 1116979578335592478) (lf 46731190542357) (lf 46731190542357)) (node (lf 2023615) (lf 7895918118056491204636) (lf 2023615) (lf 2023615)) (node (lf 68725987057749) (lf 16577052686) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889525313) (lf 15838576708) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 102815008792731) (lf 878304193998700596) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916399665309) (lf 9372062967922403770396) (lf 103916399665309) (lf 103916399665309)) (node (lf 1108012517094375590) (lf 936857586157355078) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3440927)) (node (node (lf 10671595673) (lf 13423370336) (lf 10671595673) (lf 10671595673)) (node (lf 8486466157489772093634) (lf 1117002670428586030) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 131407411994799) (lf 7305577262904345001996) (lf 131407411994799) (lf 131407411994799)) (lf 3211615)))) (node (node (node (node (lf 155655) (lf 3359091) (lf 155655) (lf 155655)) (node (lf 11611218053) (lf 1080980468130512980) (lf 11611218053) (lf 11611218053)) (node (lf 1925315) (lf 963869282746941492) (lf 1925315) (lf 1925315)) (node (lf 141303419363537) (lf 122055186694156) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1206988891270258692) (lf 878297595318222876) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 131404458745999) (lf 6420169582758764707864) (lf 131404458745999) (lf 131404458745999)) (node (lf 12618104422856248573974) (lf 1080980467123880020) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1144052309766652090) (lf 7305757411287486660628) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 1237015) (lf 1026913083346157608) (lf 1237015) (lf 1237015)) (node (lf 12953526425) (lf 8486285986010308657180) (lf 12953526425) (lf 12953526425)) (node (lf 69825364418591) (lf 936847139119169562) (lf 69825364418591) (lf 69825364418591)) (node (lf 3227907) (lf 140752387571806) (lf 3227907) (lf 3227907))) (node (node (lf 10478020865789331144716) (lf 1144013270727770164) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8523341855) (lf 109961766764574) (lf 8523341855) (lf 8523341855)) (node (lf 909419) (lf 639585918440816648) (lf 909419) (lf 909419)) (lf 3506491))) (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (node (lf 3154436131) (lf 1117010364661170262) (lf 3154436131) (lf 3154436131)) (node (lf 14027448519) (lf 963872581281824826) (lf 14027448519) (lf 14027448519)) (node (lf 2056439) (lf 9445624755439914237964) (lf 2056439) (lf 2056439))) (node (node (lf 11745353871) (lf 1026906486276390940) (lf 11745353871) (lf 11745353871)) (node (lf 1482805) (lf 9150296712871999160344) (lf 1482805) (lf 1482805)) (node (lf 14295834777) (lf 2023475) (lf 14295834777) (lf 14295834777)) (node (lf 141304358985967) (lf 108861986488346) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1261038683667218452) (lf 109964250415148) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1126004373065261234) (lf 9150449837458353291292) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 70925010329681) (lf 13959618640) (lf 70925010329681) (lf 70925010329681)) (node (lf 3260685) (lf 1153035862406725700) (lf 3260685) (lf 3260685))) (node (node (lf 12684861581) (lf 102263910531130) (lf 12684861581) (lf 12684861581)) (node (lf 1441222253865320508) (lf 6862999537914772619308) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 13429734148749317144620) (lf 122054918258696) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3227975))) (node (node (node (lf 1155205) (lf 878288798956634136) (lf 1155205) (lf 1155205)) (node (lf 11342766217) (lf 8322285635) (lf 11342766217) (lf 11342766217)) (node (lf 14027448521) (lf 9371900858127027437632) (lf 14027448521) (lf 14027448521)) (node (lf 7852564533) (lf 108861181181966) (lf 7852564533) (lf 7852564533))) (node (node (lf 10134659219) (lf 837756401438113822) (lf 10134659219) (lf 10134659219)) (node (lf 516119) (lf 109961364111384) (lf 516119) (lf 516119)) (node (lf 16846135515) (lf 806229005090111500) (lf 16846135515) (lf 16846135515)) (node (lf 70927023841377) (lf 12617023548) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1515673) (lf 878307492130979886) (lf 1515673) (lf 1515673)) (node (lf 35738221977629) (lf 1035913683048071196) (lf 35738221977629) (lf 35738221977629)) (node (lf 15906676963) (lf 17181892736) (lf 15906676963) (lf 15906676963)) (node (lf 3522841) (lf 9445732873716808532038) (lf 3522841) (lf 3522841))) (node (node (lf 10671579279) (lf 1080971125838446656) (lf 10671579279) (lf 10671579279)) (node (lf 1459212463387459588) (lf 1116987273641721900) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 61030076833839) (lf 8191291192222633558024) (lf 61030076833839) (lf 61030076833839)) (lf 3391829))) (node (node (node (lf 13355901063) (lf 107212585041944) (lf 13355901063) (lf 13355901063)) (node (lf 4094009357) (lf 126453166342246) (lf 4094009357) (lf 4094009357)) (node (lf 51132995510293) (lf 131954818023520) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023639) (lf 8707854072781503954958) (lf 2023639) (lf 2023639))) (node (node (lf 83418980732527781374738436) (lf 1144001176099864606) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515577) (lf 6641584557038233780252) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861204) (lf 9932529684) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70926620958785) (lf 120959567364166) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 6862900449933387776138) (lf 109964250480692) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557073053) (lf 7895990176750040891422) (lf 106115557073053) (lf 106115557073053)) (node (lf 8121016421) (lf 1112511167039520838) (lf 8121016421) (lf 8121016421)) (lf 3244331)) (node (node (lf 1581215) (lf 126457260564582) (lf 1581215) (lf 1581215)) (node (lf 14027399367) (lf 7896044232040197341236) (lf 14027399367) (lf 14027399367)) (node (lf 8855513644349823500462) (lf 8781316788803793485836) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3408225)))) (node (node (node (node (lf 548883) (lf 3375481) (lf 548883) (lf 548883)) (node (lf 15369412781) (lf 116557561692244) (lf 15369412781) (lf 15369412781)) (node (lf 1053962173398139018) (lf 1144013269855109172) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 1153054011731837136) (lf 7305757406889440149516) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1206988891270258692) (lf 878304192388087836) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 130854635823246) (lf 7895909108658213191704) (lf 130854635823246) (lf 130854635823246)) (node (lf 14967038151) (lf 1080981565830070358) (lf 14967038151) (lf 14967038151)) (node (lf 68726792364093) (lf 1071938082557165588) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10671562903) (lf 1080956278874701864) (lf 10671562903) (lf 10671562903)) (node (lf 16711622809) (lf 900818891990007836) (lf 16711622809) (lf 16711622809)) (node (lf 105785658228184424395685918) (lf 12617441340) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326211) (lf 891816085010546748) (lf 3326211) (lf 3326211))) (node (node (lf 10537361549) (lf 109963646165050) (lf 10537361549) (lf 10537361549)) (node (lf 17114341567) (lf 963857188119035934) (lf 17114341567) (lf 17114341567)) (node (lf 16846266603) (lf 7674512142180183867400) (lf 16846266603) (lf 16846266603)) (lf 3440961))) (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (node (lf 11342766243) (lf 1144031962425442390) (lf 11342766243) (lf 11342766243)) (node (lf 16040714439) (lf 8855464078357723643962) (lf 16040714439) (lf 16040714439)) (node (lf 2056371) (lf 9445669791436188024844) (lf 2056371) (lf 2056371))) (node (node (lf 1171593) (lf 1080971123422527516) (lf 1171593) (lf 1171593)) (node (lf 11363716797751741530132) (lf 7896017195049270280216) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 117661972889752) (lf 9127223304) (lf 117661972889752) (lf 117661972889752)) (node (lf 141304358756543) (lf 129752707727386) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10268893333) (lf 107213927219244) (lf 10268893333) (lf 10268893333)) (node (lf 1548349) (lf 109961632546844) (lf 1548349) (lf 1548349)) (node (lf 1585337444088922192) (lf 14764925020) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3211535) (lf 1062971565098647620) (lf 3211535) (lf 3211535))) (node (node (lf 121506572181645) (lf 109964048818240) (lf 121506572181645) (lf 121506572181645)) (node (lf 17248559295) (lf 810742499248603180) (lf 17248559295) (lf 17248559295)) (node (lf 132507057873069) (lf 7305757404690416893960) (lf 132507057873069) (lf 132507057873069)) (lf 3195211))) (node (node (node (lf 1543577607) (lf 878300893584719896) (lf 1543577607) (lf 1543577607)) (node (lf 3959808045) (lf 1035953267949748324) (lf 3959808045) (lf 3959808045)) (node (lf 5839167571) (lf 1144019866924875840) (lf 5839167571) (lf 5839167571)) (node (lf 16712114357) (lf 129751902421006) (lf 16712114357) (lf 16712114357))) (node (node (lf 14161207443) (lf 954849991749959710) (lf 14161207443) (lf 14161207443)) (node (lf 1515687) (lf 963853889584152600) (lf 1515687) (lf 1515687)) (node (lf 14967070875) (lf 16577036300) (lf 14967070875) (lf 14967070875)) (node (lf 70927023808577) (lf 122058407919676) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 32437539397651) (lf 95666840535086) (lf 32437539397651) (lf 32437539397651)) (node (lf 68723839311901) (lf 1144000075715575836) (lf 68723839311901) (lf 68723839311901)) (node (lf 6913024071) (lf 990895278289027123) (lf 6913024071) (lf 6913024071)) (node (lf 3277083) (lf 9445795929609149972560) (lf 3277083) (lf 3277083))) (node (node (lf 14966579351) (lf 107215269625920) (lf 14966579351) (lf 14966579351)) (node (lf 12027736550504854511682) (lf 9150666019036560490540) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 110621361578709332567638062) (lf 7674485122781442850828) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3424599))) (node (node (node (lf 1188972292462395396) (lf 1080971123154092056) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 12684992653) (lf 1117024662070427760) (lf 12684992653) (lf 12684992653)) (node (lf 12544308438262509764628) (lf 1035953272043389028) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16712114361) (lf 7674539170375017906196) (lf 16712114361) (lf 16712114361))) (node (node (lf 117108525670547) (lf 810740301231980584) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120639541) (lf 9150341751067296202780) (lf 8120639541) (lf 8120639541)) (node (lf 14832845012) (lf 846758097833058324) (lf 14832845012) (lf 14832845012)) (node (lf 141304358969585) (lf 140750776959046) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 8043618172539877081226) (lf 98965375418420) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 864795044787617948) (lf 810734800788160542) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 8121016361) (lf 1153051255569743923) (lf 8121016361) (lf 8121016361)) (lf 3391797)) (node (node (lf 1581209) (lf 136352865214584) (lf 1581209) (lf 1581209)) (node (lf 114362699792520) (lf 9150422829054728552500) (lf 114362699792520) (lf 114362699792520)) (node (lf 1974385) (lf 693631312992616460) (lf 1974385) (lf 1974385)) (lf 3539297)))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 1138821) (lf 1138821)) (node (lf 1026919682631073954) (lf 117657073090646) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 7449747535) (lf 864793389479493690) (lf 7449747535) (lf 7449747535)) (node (lf 958547) (lf 990868890010025996) (lf 958547) (lf 958547))) (node (node (lf 25840603750407) (lf 109964250284060) (lf 25840603750407) (lf 25840603750407)) (node (lf 434227) (lf 6198817661073102192664) (lf 434227) (lf 434227)) (node (lf 9076798001593970114710) (lf 136347764326496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672121417788) (lf 8117504222524730900500) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429708439) (lf 92368305881128) (lf 14429708439) (lf 14429708439)) (node (lf 4228341787) (lf 810733703155580956) (lf 4228341787) (lf 4228341787)) (node (lf 1144036915530088654) (lf 974916) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3383707) (lf 936857579513495620) (lf 3383707) (lf 3383707))) (node (node (lf 103914386186389) (lf 963877535123947578) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819226783) (lf 1080950779504492574) (lf 12819226783) (lf 12819226783)) (node (lf 62129722712165) (lf 7305604282303086018568) (lf 62129722712165) (lf 62129722712165)) (lf 3178821))) (node (node (node (lf 1409359877) (lf 3309953) (lf 1409359877) (lf 1409359877)) (node (lf 15503515811) (lf 126453166162016) (lf 15503515811) (lf 15503515811)) (node (lf 16040714383) (lf 954873085050912832) (lf 16040714383) (lf 16040714383)) (node (lf 2007157) (lf 8781650055176219508748) (lf 2007157) (lf 2007157))) (node (node (lf 14026907785) (lf 107212853706780) (lf 14026907785) (lf 14026907785)) (node (lf 16443187381) (lf 900822190256504856) (lf 16443187381) (lf 16443187381)) (node (lf 136353670561944) (lf 98415418048520) (lf 136353670561944) (lf 136353670561944)) (node (lf 9445881521099734106334) (lf 936833390257668122) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1253527) (lf 1080971124496269356) (lf 1253527) (lf 1253527)) (node (lf 68723839311931) (lf 1144024266984898588) (lf 68723839311931) (lf 68723839311931)) (node (lf 15772475619) (lf 16577822828) (lf 15772475619) (lf 15772475619)) (node (lf 3326223) (lf 8117504250012521594950) (lf 3326223) (lf 3326223))) (node (node (lf 1302559) (lf 963875882702389312) (lf 1302559) (lf 1302559)) (node (lf 1153027620231151800) (lf 837764097012875308) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1080994218402152620) (lf 990866690986770440) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3342667))) (node (node (node (lf 2617368583) (lf 878307490654584856) (lf 2617368583) (lf 2617368583)) (node (lf 7181131823) (lf 1117018061242564708) (lf 7181131823) (lf 7181131823)) (node (lf 14295916691) (lf 9372026958916594040896) (lf 14295916691) (lf 14295916691)) (node (lf 1117027413064843444) (lf 8781496933888400261134) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 15944596496403) (lf 86870747512862) (lf 15944596496403) (lf 15944596496403)) (node (lf 1466535) (lf 83571205996568) (lf 1466535) (lf 1466535)) (node (lf 1810525) (lf 999897532962947084) (lf 1810525) (lf 1810525)) (node (lf 70926889590897) (lf 13288128580) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 10404368998033204142098) (lf 1116999921649516590) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 68723570745373) (lf 9150666010240467468316) (lf 68723570745373) (lf 68723570745373)) (node (lf 131407143526567) (lf 120952453627955) (lf 131407143526567) (lf 131407143526567)) (lf 3440925)) (node (node (lf 122606218076303) (lf 116561655914580) (lf 122606218076303) (lf 122606218076303)) (node (lf 98531217821735768159698950) (lf 1144008871808827436) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507192058031) (lf 5682263784414951669772) (lf 132507192058031) (lf 132507192058031)) (lf 3195229))) (node (node (node (lf 13490004101) (lf 107212585271320) (lf 13490004101) (lf 13490004101)) (node (lf 129754989961356) (lf 136348770992248) (lf 129754989961356) (lf 129754989961356)) (node (lf 16443482325) (lf 1080990367828803686) (lf 16443482325) (lf 16443482325)) (node (lf 8523849851) (lf 9932668948) (lf 8523849851) (lf 8523849851))) (node (node (lf 117110136316053) (lf 878307491728326696) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825541145) (lf 900814493943431196) (lf 3825541145) (lf 3825541145)) (node (lf 14832795804) (lf 999880487445356564) (lf 14832795804) (lf 14832795804)) (node (lf 141304291852528) (lf 130855843250256) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 51129237069845) (lf 1035926879670681652) (lf 51129237069845) (lf 51129237069845)) (node (lf 4362592315) (lf 900822190659158046) (lf 4362592315) (lf 4362592315)) (node (lf 8121098281) (lf 6936606350433440595976) (lf 8121098281) (lf 8121098281)) (lf 3359031)) (node (node (lf 1859747) (lf 139651400097918) (lf 1859747) (lf 1859747)) (node (lf 876611) (lf 8855301945472603127860) (lf 876611) (lf 876611)) (node (lf 7584211025) (lf 8191048000041778364428) (lf 7584211025) (lf 7584211025)) (lf 3178861))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 15369347235) (lf 1026937272601968724) (lf 15369347235) (lf 15369347235)) (node (lf 1925327) (lf 109963243388980) (lf 1925327) (lf 1925327)) (node (lf 8657969233) (lf 108861046964236) (lf 8657969233) (lf 8657969233))) (node (node (lf 1171595) (lf 878296495806578716) (lf 1171595) (lf 1171595)) (node (lf 61026049777679) (lf 139651063988348) (lf 61026049777679) (lf 61026049777679)) (node (lf 1761367) (lf 1144050658216755320) (lf 1761367) (lf 1761367)) (node (lf 17114816699) (lf 129752305074196) (lf 17114816699) (lf 17114816699))) (node (node (lf 7822230218758660702340) (lf 963877533915988008) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416622745) (lf 6641611578635998052380) (lf 12416622745) (lf 12416622745)) (node (lf 53332690001951) (lf 846761396367941658) (lf 53332690001951) (lf 53332690001951)) (node (lf 141303889133760) (lf 140752253354076) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 51129237020685) (lf 1116999922052169780) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228341791) (lf 9150422816960100646942) (lf 4228341791) (lf 4228341791)) (node (lf 893035) (lf 8190984947447971807240) (lf 893035) (lf 893035)) (lf 3359035))) (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 1035945575126450262) (lf 1368103) (lf 1368103)) (node (lf 7449862223) (lf 109963646042170) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 7674737324360576057356) (lf 2007267) (lf 2007267))) (node (node (lf 1216014783430770703) (lf 85771235885084) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1532083) (lf 7822131139562495524888) (lf 1532083) (lf 1532083)) (node (lf 14430052505) (lf 9372063014101892137072) (lf 14430052505) (lf 14430052505)) (node (lf 115457138711704186634747998) (lf 9445723839029763080212) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 31337759285257) (lf 837764098019508268) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001394393243) (lf 837755300919853084) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371950412022486253726) (lf 16577511494) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3178765) (lf 990906273405468740) (lf 3178765) (lf 3178765))) (node (node (lf 10537312397) (lf 1080971125435793466) (lf 10537312397) (lf 10537312397)) (node (lf 1441187619047702584) (lf 1080973873006903336) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 68727060930605) (lf 108860778528776) (lf 68727060930605) (lf 68727060930605)) (lf 3342661))) (node (node (node (lf 10000343173) (lf 878287699444989976) (lf 10000343173) (lf 10000343173)) (node (lf 1384489) (lf 136348770959456) (lf 1384489) (lf 1384489)) (node (lf 184725470322766) (lf 1144024269400817728) (lf 184725470322766) (lf 184725470322766)) (node (lf 8389566549) (lf 7674539167076483022862) (lf 8389566549) (lf 8389566549))) (node (node (lf 1812111379) (lf 783713205909569566) (lf 1812111379) (lf 1812111379)) (node (lf 516153) (lf 837753101896597528) (lf 516153) (lf 516153)) (node (lf 6376087579) (lf 936847137911209992) (lf 6376087579) (lf 6376087579)) (node (lf 2105473) (lf 9445669799132769419290) (lf 2105473) (lf 2105473))) (node (node (lf 10268876937) (lf 1144021519279570988) (lf 10268876937) (lf 10268876937)) (node (lf 68723570860077) (lf 963856090486456348) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852630117) (lf 17180917811) (lf 7852630117) (lf 7852630117)) (node (lf 3408153) (lf 8707854103567829532742) (lf 3408153) (lf 3408153))) (node (node (lf 10551960982613777399830) (lf 1026927930309902400) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1728707) (lf 9371810775139363586092) (lf 1728707) (lf 1728707)) (node (lf 62129856929895) (lf 8191246156226359771144) (lf 62129856929895) (lf 62129856929895)) (lf 3293521))) (node (node (node (lf 10134610055) (lf 963853892469833752) (lf 10134610055) (lf 10134610055)) (node (lf 1342130966965354530) (lf 1144039662764933220) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1744981) (lf 1144030867007455316) (lf 1744981) (lf 1744981)) (node (lf 2040055) (lf 8117504219226196017166) (lf 2040055) (lf 2040055))) (node (node (lf 29138736029701) (lf 1116999920575774750) (lf 29138736029701) (lf 29138736029701)) (node (lf 1368215) (lf 711654509474201628) (lf 1368215) (lf 1368215)) (node (lf 53332555767837) (lf 891811142040076302) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889394241) (lf 15972810820) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 102814874558611) (lf 864790093830291508) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916399599773) (lf 1144000075715805212) (lf 103916399599773) (lf 103916399599773)) (node (lf 1108016365720617126) (lf 1112503470458011718) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3490079)) (node (node (lf 1302685) (lf 125357748478052) (lf 1302685) (lf 1302685)) (node (lf 7896134315035445444742) (lf 7084387492795500675124) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 140203773452463) (lf 7674512144379207122956) (lf 140203773452463) (lf 140203773452463)) (lf 3318163)))) (node (node (node (node (lf 286727) (lf 3391859) (lf 286727) (lf 286727)) (node (lf 15369347241) (lf 1080980471888609364) (lf 15369347241) (lf 15369347241)) (node (lf 1925339) (lf 963869284625989684) (lf 1925339) (lf 1925339)) (node (lf 141303419347153) (lf 129751768203276) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 147336437276676) (lf 810733704162213916) (lf 147336437276676) (lf 147336437276676)) (node (lf 104465350049934) (lf 6641530511643681980440) (lf 104465350049934) (lf 104465350049934)) (node (lf 14967038163) (lf 9372026969911710318676) (lf 14967038163) (lf 14967038163)) (node (lf 70926889492573) (lf 8117414150532183326740) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 2080579607) (lf 1026927928699289640) (lf 2080579607) (lf 2080579607)) (node (lf 16711688377) (lf 783712105391308828) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424664186958) (lf 999883785980239898) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3252619) (lf 130857722298476) (lf 3252619) (lf 3252619))) (node (node (lf 10478164998020038606868) (lf 1144021519816441908) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575611) (lf 1080973872335814686) (lf 12953575611) (lf 12953575611)) (node (lf 1007723) (lf 81372987424776) (lf 1007723) (lf 1007723)) (lf 3350935))) (node (node (node (lf 1335435) (lf 3359103) (lf 1335435) (lf 1335435)) (node (lf 6912532515) (lf 1117010368419266646) (lf 6912532515) (lf 6912532515)) (node (lf 14966989007) (lf 1080966172667281466) (lf 14966989007) (lf 14966989007)) (node (lf 2023603) (lf 8117504218126684389388) (lf 2023603) (lf 2023603))) (node (node (lf 7600842271574514024582) (lf 1026927927893983260) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11363464596172608782356) (lf 711652312329994264) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 16711852185) (lf 666607515064238088) (lf 16711852185) (lf 16711852185)) (node (lf 141304358985951) (lf 114359544709146) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 10330428896601853558792) (lf 954870334929666092) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9224227824150620029082) (lf 864776898684125212) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 70925010313297) (lf 16577593424) (lf 70925010313297) (lf 70925010313297)) (node (lf 3293453) (lf 999920069864292420) (lf 3293453) (lf 3293453))) (node (node (lf 14832345229) (lf 107214866972730) (lf 14832345229) (lf 14832345229)) (node (lf 1441222253865320504) (lf 7084360466799689891884) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 13429788193594314407980) (lf 129751499767816) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3293511))) (node (node (node (lf 1220741) (lf 756688309610414104) (lf 1220741) (lf 1220741)) (node (lf 12416524425) (lf 13087244384) (lf 12416524425) (lf 12416524425)) (node (lf 16174948559) (lf 1080969471202164800) (lf 16174948559) (lf 16174948559)) (node (lf 7852433461) (lf 114358739402766) (lf 7852433461) (lf 7852433461))) (node (node (lf 10403094675) (lf 878307491057238046) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123072213014) (lf 1080973871933161496) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832853147) (lf 9395658764) (lf 14832853147) (lf 14832853147)) (node (lf 70927023841345) (lf 108864268189756) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1269787) (lf 109964250431534) (lf 1269787) (lf 1269787)) (node (lf 68723839311925) (lf 1080949679992864796) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443613413) (lf 891816085010481203) (lf 16443613413) (lf 16443613413)) (node (lf 3162395) (lf 9445723872015111913552) (lf 3162395) (lf 3162395))) (node (node (lf 12819095707) (lf 1116998270033264704) (lf 12819095707) (lf 12819095707)) (node (lf 1459221259480481796) (lf 94566322274348) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 69826438291503) (lf 8707854069482969071624) (lf 69826438291503) (lf 69826438291503)) (lf 3490133))) (node (node (node (lf 13356032135) (lf 1026904287253135384) (lf 13356032135) (lf 13356032135)) (node (lf 7315365933) (lf 126456924438630) (lf 7315365933) (lf 7315365933)) (node (lf 12544308438262509879364) (lf 136352864600160) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2039929) (lf 84672327663636) (lf 2039929) (lf 2039929))) (node (node (lf 83418980840616371454885892) (lf 1144021518340046878) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362543157) (lf 900812294920142876) (lf 4362543157) (lf 4362543157)) (node (lf 12839366271999406669852) (lf 12013699092) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70926084087873) (lf 122059079008326) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 8043492070650799079562) (lf 954862086377865268) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 103915996946589) (lf 6862999530218191224862) (lf 103915996946589) (lf 103915996946589)) (node (lf 6913040425) (lf 1153057307581481030) (lf 6913040425) (lf 6913040425)) (lf 3309867)) (node (node (lf 1286297) (lf 131954818244720) (lf 1286297) (lf 1286297)) (node (lf 114912455614601) (lf 837768493180338228) (lf 114912455614601) (lf 114912455614601)) (node (lf 9372026984762365821102) (lf 9445399575458545303564) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3440993)))) (node (node (node (node (lf 548899) (lf 3408249) (lf 548899) (lf 548899)) (node (lf 15369347205) (lf 116561319788628) (lf 15369347205) (lf 15369347205)) (node (lf 1695823) (lf 8855464075059188760628) (lf 1695823) (lf 1695823)) (node (lf 140753663541456) (lf 8117414146134136815628) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 11611119757) (lf 864776899690758172) (lf 11611119757) (lf 11611119757)) (node (lf 1071961176664227982) (lf 702645111196188696) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14967038103) (lf 1117024657037197408) (lf 14967038103) (lf 14967038103)) (node (lf 114852675792889672658419804) (lf 1153002877057794068) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14429659287) (lf 1080971124227833896) (lf 14429659287) (lf 14429659287)) (node (lf 9150449853405299277976) (lf 810733701276532764) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202699612375) (lf 16577429564) (lf 140202699612375) (lf 140202699612375)) (node (lf 3416479) (lf 990895278289092668) (lf 3416479) (lf 3416479))) (node (node (lf 12684861595) (lf 109964250529850) (lf 12684861595) (lf 12684861595)) (node (lf 12819325103) (lf 9150548917749667250206) (lf 12819325103) (lf 12819325103)) (node (lf 16040943843) (lf 8707529810309797806088) (lf 16040943843) (lf 16040943843)) (lf 3506497))) (node (node (node (lf 1597603) (lf 3506559) (lf 1597603) (lf 1597603)) (node (lf 11745435815) (lf 1144031966183538774) (lf 11745435815) (lf 11745435815)) (node (lf 13893165199) (lf 9150620990736868098106) (lf 13893165199) (lf 13893165199)) (node (lf 1859795) (lf 8191345237617185357836) (lf 1859795) (lf 1859795))) (node (node (lf 14026924169) (lf 1116978478823964700) (lf 14026924169) (lf 14026924169)) (node (lf 12685090997) (lf 810731502253277208) (lf 12685090997) (lf 12685090997)) (node (lf 136353804877976) (lf 12013600776) (lf 136353804877976) (lf 136353804877976)) (node (lf 140204578824415) (lf 130852219371546) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 84122774184073) (lf 1026915282369413164) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738222026805) (lf 1026930676673052700) (lf 35738222026805) (lf 35738222026805)) (node (lf 1585337444088905808) (lf 14898937907) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 3244303) (lf 1071978764487606340) (lf 3244303) (lf 3244303))) (node (node (lf 121508719730837) (lf 109964250579008) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953559225) (lf 7084387488397454164012) (lf 12953559225) (lf 12953559225)) (node (lf 130307900350637) (lf 8117414143935113560072) (lf 130307900350637) (lf 130307900350637)) (lf 3244363))) (node (node (node (lf 2617319431) (lf 837753102903230488) (lf 2617319431) (lf 2617319431)) (node (lf 7181033517) (lf 1035953271707844708) (lf 7181033517) (lf 7181033517)) (node (lf 6107619411) (lf 8855473088855513284672) (lf 6107619411) (lf 6107619411)) (node (lf 16443547861) (lf 130851414065166) (lf 16443547861) (lf 16443547861))) (node (node (lf 14161240211) (lf 954870333990141982) (lf 14161240211) (lf 14161240211)) (node (lf 1515671) (lf 963853891463200792) (lf 1515671) (lf 1515671)) (node (lf 14698569883) (lf 846775145632071692) (lf 14698569883) (lf 14698569883)) (node (lf 70927023743073) (lf 129754989428796) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 32437673615379) (lf 107214061436974) (lf 32437673615379) (lf 32437673615379)) (node (lf 33538661785629) (lf 8486529180390187106332) (lf 33538661785629) (lf 33538661785629)) (node (lf 7449927751) (lf 999902477677985843) (lf 7449927751) (lf 7449927751)) (node (lf 3293467) (lf 8781713149551467921500) (lf 3293467) (lf 3293467))) (node (node (lf 12819095695) (lf 1144019867797536832) (lf 12819095695) (lf 12819095695)) (node (lf 12027664488512300269574) (lf 9372026947921477763116) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 110621361578709332299202606) (lf 8190993956846249820172) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3490135))) (node (node (node (lf 1188972293469052934) (lf 1116976279800709144) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 15906349229) (lf 131950724481136) (lf 15906349229) (lf 15906349229)) (node (lf 14832804051) (lf 1080989268317175908) (lf 14832804051) (lf 14832804051)) (node (lf 17249018041) (lf 8117261028144852451348) (lf 17249018041) (lf 17249018041))) (node (node (lf 117110136283283) (lf 878300894658461736) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543145) (lf 6641602571436743295004) (lf 4362543145) (lf 4362543145)) (node (lf 121510666338460) (lf 891794094777851924) (lf 121510666338460) (lf 121510666338460)) (node (lf 141304358969537) (lf 120960238452816) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1286173) (lf 107214464090164) (lf 1286173) (lf 1286173)) (node (lf 851282596235411612) (lf 8855247890182446678046) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 8121098341) (lf 5460866824533992112136) (lf 8121098341) (lf 8121098341)) (lf 3424565)) (node (node (lf 105563720745112) (lf 13422911612) (lf 105563720745112) (lf 105563720745112)) (node (lf 745551) (lf 837768495059386420) (lf 745551) (lf 745551)) (node (lf 7584211053) (lf 7305604284502109274124) (lf 7584211053) (lf 7584211053)) (lf 3539301)))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 1204357) (lf 1204357)) (node (lf 1026915284316078212) (lf 117660831187030) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 5436465167) (lf 8855301948771138011194) (lf 5436465167) (lf 5436465167)) (node (lf 958515) (lf 999876089398984716) (lf 958515) (lf 958515))) (node (node (lf 43433863667727) (lf 954848892238331932) (lf 43433863667727) (lf 43433863667727)) (node (lf 483379) (lf 6420178589958019465240) (lf 483379) (lf 483379)) (node (lf 14430150857) (lf 1144050653250650208) (lf 14430150857) (lf 14430150857)) (node (lf 114852565098911132447113276) (lf 8191291198819703324692) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14429642887) (lf 107213659013160) (lf 14429642887) (lf 14429642887)) (node (lf 8254873627) (lf 7084387479601361141788) (lf 8254873627) (lf 8254873627)) (node (lf 1004422578034032798) (lf 2023492) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3178761) (lf 990900775847247940) (lf 3178761) (lf 3178761))) (node (node (lf 121506572230805) (lf 102263910301754) (lf 121506572230805) (lf 121506572230805)) (node (lf 17114325167) (lf 86869740879902) (lf 17114325167) (lf 17114325167)) (node (lf 68727060930667) (lf 7674539163777948139528) (lf 68727060930667) (lf 68727060930667)) (lf 3195205))) (node (node (node (lf 4630585349) (lf 83572212391960) (lf 4630585349) (lf 4630585349)) (node (lf 11745419399) (lf 126456924258400) (lf 11745419399) (lf 11745419399)) (node (lf 8781650092566125265038) (lf 109964048465984) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389599349) (lf 9445732841830971326476) (lf 8389599349) (lf 8389599349))) (node (node (lf 1712269) (lf 1144000076588236828) (lf 1712269) (lf 1712269)) (node (lf 12685058197) (lf 7822257240352062128152) (lf 12685058197) (lf 12685058197)) (node (lf 1794139) (lf 135798813392904) (lf 1794139) (lf 1794139)) (node (lf 9445881521099734106302) (lf 990876586591420442) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10268876937) (lf 1116987274916986924) (lf 10268876937) (lf 10268876937)) (node (lf 33539064504365) (lf 954848889352650780) (lf 33539064504365) (lf 33539064504365)) (node (lf 15504007331) (lf 15972810803) (lf 15504007331) (lf 15504007331)) (node (lf 3391763) (lf 8191291226307494019142) (lf 3391763) (lf 3391763))) (node (node (lf 17044242358287) (lf 963877535526600768) (lf 17044242358287) (lf 17044242358287)) (node (lf 1597507) (lf 864785692898099244) (lf 1597507) (lf 1597507)) (node (lf 131957302050988) (lf 999873890375729160) (lf 131957302050988) (lf 131957302050988)) (lf 3178833))) (node (node (node (lf 4764852231) (lf 109961364463640) (lf 4764852231) (lf 4764852231)) (node (lf 7181131811) (lf 1117018065000661092) (lf 7181131811) (lf 7181131811)) (node (lf 14698602707) (lf 1116998269026631744) (lf 14698602707) (lf 14698602707)) (node (lf 991351) (lf 891790796243107854) (lf 991351) (lf 991351))) (node (node (lf 46730922074131) (lf 107212987695134) (lf 46730922074131) (lf 46730922074131)) (node (lf 1466519) (lf 6420178592157042720796) (lf 1466519) (lf 1466519)) (node (lf 53332555817045) (lf 9529876494) (lf 53332555817045) (lf 53332555817045)) (node (lf 70926889590881) (lf 13959299140) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 10404369013426501156891) (lf 95666840764462) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 106115557187765) (lf 1080949680798302236) (lf 106115557187765) (lf 106115557187765)) (node (lf 131407143297191) (lf 120958292295748) (lf 131407143297191) (lf 131407143297191)) (lf 3490077)) (node (node (lf 122606218043535) (lf 117661167083606) (lf 122606218043535) (lf 122606218043535)) (node (lf 127008023060679) (lf 9150422825756193669166) (lf 127008023060679) (lf 127008023060679)) (node (lf 140203907735759) (lf 81373255860236) (lf 140203907735759) (lf 140203907735759)) (lf 3277149))) (node (node (node (lf 13490135177) (lf 1144021517937393688) (lf 13490135177) (lf 13490135177)) (node (lf 1433647) (lf 136352529088632) (lf 1433647) (lf 1433647)) (node (lf 14832803989) (lf 1117019164847833190) (lf 14832803989) (lf 14832803989)) (node (lf 8389615675) (lf 108861583835156) (lf 8389615675) (lf 8389615675))) (node (node (lf 117110136348821) (lf 109964250382376) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120639529) (lf 774704904257503260) (lf 8120639529) (lf 8120639529)) (node (lf 1826911) (lf 1062930883168067604) (lf 1826911) (lf 1826911)) (node (lf 1157564758855909568) (lf 140751448047696) (lf 1157564758855909568) (lf 1157564758855909568))) (node (node (lf 33537051025421) (lf 1035935128759353396) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362592303) (lf 7822257243650597011486) (lf 4362592303) (lf 4362592303)) (node (lf 1621361844068073572) (lf 630578719186059272) (lf 1621361844068073572) (lf 1621361844068073572)) (lf 3408183)) (node (node (lf 11611218083) (lf 963886877818667092) (lf 11611218083) (lf 11611218083)) (node (lf 876635) (lf 864790092823658548) (lf 876635) (lf 876635)) (node (lf 70926084202577) (lf 8781343810401557757964) (lf 70926084202577) (lf 70926084202577)) (lf 3195245))))) (node (node (node (node (node (lf 286725) (lf 3309935) (lf 286725) (lf 286725)) (node (lf 15369412771) (lf 1026937276360065108) (lf 15369412771) (lf 15369412771)) (node (lf 1695883) (lf 1144024268595511348) (lf 1695883) (lf 1695883)) (node (lf 141303419363565) (lf 114358605185036) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1269899) (lf 783712106397941788) (lf 1269899) (lf 1269899)) (node (lf 61027123585039) (lf 5829873772398985314328) (lf 61027123585039) (lf 61027123585039)) (node (lf 12618104422856248672278) (lf 139651399532668) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846250171) (lf 130851816718356) (lf 16846250171) (lf 16846250171))) (node (node (lf 7822230220957683957892) (lf 92368305651752) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16711622837) (lf 7895990175650529263644) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701855) (lf 891797393312735258) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162371) (lf 129757271130206) (lf 3162371) (lf 3162371))) (node (node (lf 51131384569877) (lf 98965375647796) (lf 51131384569877) (lf 51131384569877)) (node (lf 4228243487) (lf 837756400431480862) (lf 4228243487) (lf 4228243487)) (node (lf 7449960547) (lf 9445363544462503018504) (lf 7449960547) (lf 7449960547)) (lf 3391803))) (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 3154452519) (lf 1080981567642140758) (lf 3154452519) (lf 3154452519)) (node (lf 6375989263) (lf 1144024268998164538) (lf 6375989263) (lf 6375989263)) (node (lf 2007251) (lf 8117459182130410602508) (lf 2007251) (lf 2007251))) (node (node (lf 9961593105864873598982) (lf 85768349966364) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1466531) (lf 711652310450946072) (lf 1466531) (lf 1466531)) (node (lf 16711868569) (lf 1144046255204171888) (lf 16711868569) (lf 16711868569)) (node (lf 115457138711704186634747966) (lf 103364428267546) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10330428896601853558792) (lf 878304193461829676) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001528610971) (lf 900825489059872796) (lf 138001528610971) (lf 138001528610971)) (node (lf 53332690051153) (lf 13959299123) (lf 53332690051153) (lf 53332690051153)) (node (lf 3195149) (lf 999913472794427460) (lf 3195149) (lf 3195149))) (node (node (lf 12684861589) (lf 1116994971498381370) (lf 12684861589) (lf 12684861589)) (node (lf 11806492703664705601592) (lf 1117002670025932840) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 68726792429613) (lf 114358336749576) (lf 68726792429613) (lf 68726792429613)) (lf 3162439))) (node (node (node (lf 1122437) (lf 711652313336627224) (lf 1122437) (lf 1122437)) (node (lf 2751782921) (lf 136352529055840) (lf 2751782921) (lf 2751782921)) (node (lf 1513271053890756686) (lf 8855392024062220468288) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8389566517) (lf 103363622961166) (lf 8389566517) (lf 8389566517))) (node (node (lf 1812127763) (lf 878297595452440606) (lf 1812127763) (lf 1812127763)) (node (lf 466967) (lf 900825488791437336) (lf 466967) (lf 466967)) (node (lf 14967087323) (lf 999873890375589896) (lf 14967087323) (lf 14967087323)) (node (lf 70927023841401) (lf 8191345245313766752282) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 12416393353) (lf 837765197531136046) (lf 12416393353) (lf 12416393353)) (node (lf 68723570860061) (lf 9371909845535072895004) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693637) (lf 17181335680) (lf 7315693637) (lf 7315693637)) (node (lf 3424537) (lf 9445723866517553774662) (lf 3424537) (lf 3424537))) (node (node (lf 10551960982613777367054) (lf 1035935129564659776) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1859779) (lf 109962706288684) (lf 1859779) (lf 1859779)) (node (lf 62129856929839) (lf 9445624753240890982408) (lf 62129856929839) (lf 62129856929839)) (lf 3342673))) (node (node (node (lf 11208351879) (lf 963877532842246168) (lf 11208351879) (lf 11208351879)) (node (lf 1342130966965370914) (lf 1080990367493259366) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 51132995625029) (lf 1144031966519083094) (lf 51132995625029) (lf 51132995625029)) (node (lf 2089207) (lf 8781587005880947834894) (lf 2089207) (lf 2089207))) (node (node (lf 46732801155093) (lf 86870747742238) (lf 46732801155093) (lf 46732801155093)) (node (lf 2023591) (lf 8486213928416270598172) (lf 2023591) (lf 2023591)) (node (lf 68725987057693) (lf 1112497969141694478) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926621089889) (lf 17180917828) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 120409073901723) (lf 878307492533633076) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115557138605) (lf 9371702681051725103134) (lf 106115557138605) (lf 106115557138605)) (node (lf 9076870067985174806694) (lf 1112510067527876678) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162411)) (node (node (lf 1302681) (lf 125357748936804) (lf 1302681) (lf 1302681)) (node (lf 8486430125394151096454) (lf 900822192135553076) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9372026984762366017742) (lf 8117234002149041668108) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3342687)))) (node (node (node (node (lf 548871) (lf 3539315) (lf 548871) (lf 548871)) (node (lf 15369412777) (lf 1117009265149542484) (lf 15369412777) (lf 15369412777)) (node (lf 1794187) (lf 1080962874132398132) (lf 1794187) (lf 1794187)) (node (lf 140753663541484) (lf 130851279847436) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 147337511018500) (lf 878300893853155356) (lf 147337511018500) (lf 147337511018500)) (node (lf 130854635823270) (lf 6862891440528599253016) (lf 130854635823270) (lf 130854635823270)) (node (lf 14430134471) (lf 1117009264142909524) (lf 14430134471) (lf 14430134471)) (node (lf 70926889492541) (lf 990873288056537108) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 5838675991) (lf 1035920282600914984) (lf 5838675991) (lf 5838675991)) (node (lf 12416524441) (lf 6862999529118679597084) (lf 12416524441) (lf 12416524441)) (node (lf 105784551419033653416149022) (lf 12616958003) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260675) (lf 140753327095916) (lf 3260675) (lf 3260675))) (node (node (lf 10478164998020038557708) (lf 864793392365174842) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12953575599) (lf 1144024267119116318) (lf 12953575599) (lf 12953575599)) (node (lf 16040960235) (lf 666607516205088776) (lf 16040960235) (lf 16040960235)) (lf 3375425))) (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 6912598055) (lf 117657073320022) (lf 6912598055) (lf 6912598055)) (node (lf 16040730831) (lf 102262903668794) (lf 16040730831) (lf 16040730831)) (node (lf 2056419) (lf 8191291194421656813580) (lf 2056419) (lf 2056419))) (node (node (lf 9597722761) (lf 1035913685531148316) (lf 9597722761) (lf 9597722761)) (node (lf 11363716799950966136882) (lf 6862999526919656341528) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16711753881) (lf 806225706286743560) (lf 16711753881) (lf 16711753881)) (node (lf 141304358887647) (lf 120956614574106) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1261038683667218440) (lf 963877534184423468) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1126003273486450842) (lf 9371810766343270563868) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1585320401457348688) (lf 14764703795) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326221) (lf 1062970465587003460) (lf 3326221) (lf 3326221))) (node (node (lf 14832607389) (lf 1144016569262653498) (lf 14832607389) (lf 14832607389)) (node (lf 1441222253865304120) (lf 810742497369554988) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 13429788191944845590572) (lf 130851011411976) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3342663))) (node (node (node (lf 1105927) (lf 878294296514854936) (lf 1105927) (lf 1105927)) (node (lf 101166412513416) (lf 139647305891936) (lf 101166412513416) (lf 101166412513416)) (node (lf 16174948553) (lf 1116998268757999680) (lf 16174948553) (lf 16174948553)) (node (lf 16712114405) (lf 120955809267726) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161191059) (lf 109961767116830) (lf 14161191059) (lf 14161191059)) (node (lf 1515699) (lf 109961364340760) (lf 1515699) (lf 1515699)) (node (lf 14967070931) (lf 12013633548) (lf 14967070931) (lf 14967070931)) (node (lf 70927023808625) (lf 114361826410556) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 32437673631771) (lf 954870335063883822) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738221912093) (lf 1116978477548699676) (lf 35738221912093) (lf 35738221912093)) (node (lf 134156258156770) (lf 891816092325429308) (lf 134156258156770) (lf 134156258156770)) (node (lf 3195163) (lf 8707863116264642429008) (lf 3195163) (lf 3195163))) (node (node (lf 14966579355) (lf 1116999922857476160) (lf 14966579355) (lf 14966579355)) (node (lf 11953940565910645915652) (lf 1144008871808598060) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 110621361578709332567834702) (lf 78074720927756) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3359063))) (node (node (node (lf 1122313) (lf 1026927927625547800) (lf 1122313) (lf 1122313)) (node (lf 7315234829) (lf 1144040762276560998) (lf 7315234829) (lf 7315234829)) (node (lf 12544308438262509879316) (lf 13422788704) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13872528070710259515448) (lf 6936669407425293664276) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 99516071190675) (lf 878296496611885096) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825639465) (lf 8412471988117571960860) (lf 3825639465) (lf 3825639465)) (node (lf 12839492374438441861148) (lf 9933086740) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 116061638510497148659695712) (lf 129755660517446) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 8043618172539944263818) (lf 954870335466537012) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 864795044787683500) (lf 900818892124225566) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 8121098343) (lf 990906279244038224) (lf 8121098343) (lf 8121098343)) (lf 3326251)) (node (node (lf 12953297049) (lf 131954818703472) (lf 12953297049) (lf 12953297049)) (node (lf 13490512009) (lf 8486340042399976734772) (lf 13490512009) (lf 13490512009)) (node (lf 9372026984762097385646) (lf 84671790792716) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3490145)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424633) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15369412741) (lf 1144030862913814612) (lf 15369412741) (lf 15369412741)) (node (lf 5436465223) (lf 1080962874937835572) (lf 5436465223) (lf 5436465223)) (node (lf 140753663525072) (lf 8781496932788888633356) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 774704907278172292) (lf 878307490923020316) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1071961176664227982) (lf 8486204919017992585240) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430036119) (lf 131949717749856) (lf 14430036119) (lf 14430036119)) (node (lf 114852675792889672658419772) (lf 8117459186528457113620) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10671546515) (lf 1116985075893731368) (lf 10671546515) (lf 10671546515)) (node (lf 1531963) (lf 8486313007608072929308) (lf 1531963) (lf 1531963)) (node (lf 140202699579599) (lf 557107) (lf 140202699579599) (lf 140202699579599)) (node (lf 3514795) (lf 1153024867290349628) (lf 3514795) (lf 3514795))) (node (node (lf 14832345243) (lf 954865384912748602) (lf 14832345243) (lf 14832345243)) (node (lf 12819325087) (lf 963857189998084126) (lf 12819325087) (lf 12819325087)) (node (lf 16846282987) (lf 84671522357256) (lf 16846282987) (lf 16846282987)) (lf 3522881))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503532199) (lf 125353654517856) (lf 15503532199) (lf 15503532199)) (node (lf 16040845519) (lf 1080966173472718906) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 9445723834631716569100) (lf 1859763) (lf 1859763))) (node (node (lf 1712271) (lf 1116999920441557020) (lf 1712271) (lf 1712271)) (node (lf 103916265447573) (lf 9150395792063801491480) (lf 103916265447573) (lf 103916265447573)) (node (lf 1117010369560772760) (lf 16577003528) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 140204578824383) (lf 140747824168986) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10268893333) (lf 1026927928967725100) (lf 10268893333) (lf 10268893333)) (node (lf 35738222026797) (lf 1117002669220626460) (lf 35738222026797) (lf 35738222026797)) (node (lf 6913040483) (lf 14899634270) (lf 6913040483) (lf 6913040483)) (node (lf 3260687) (lf 1153043558988234820) (lf 3260687) (lf 3260687))) (node (node (lf 121508719730829) (lf 954868683447631936) (lf 121508719730829) (lf 121508719730829)) (node (lf 17248559293) (lf 837764095133827116) (lf 17248559293) (lf 17248559293)) (node (lf 132507057823917) (lf 891787497708224520) (lf 132507057823917) (lf 132507057823917)) (lf 3260747))) (node (node (node (lf 4764803079) (lf 878304192119652376) (lf 4764803079) (lf 4764803079)) (node (lf 3959808035) (lf 1080989264223535204) (lf 3959808035) (lf 3959808035)) (node (lf 14430150867) (lf 9150666030031676768320) (lf 14430150867) (lf 14430150867)) (node (lf 16443547829) (lf 140747018862606) (lf 16443547829) (lf 16443547829))) (node (node (lf 7748434236364146507923) (lf 963857191004717086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2023609) (lf 1080947480969609240) (lf 2023609) (lf 2023609)) (node (lf 16846119067) (lf 1112497969007476748) (lf 16846119067) (lf 16846119067)) (node (lf 70927023743041) (lf 130854501072956) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 50031738740763) (lf 1026916381881040942) (lf 50031738740763) (lf 50031738740763)) (node (lf 68723570810925) (lf 9150611967044938924060) (lf 68723570810925) (lf 68723570810925)) (node (lf 108203214782563297027211302) (lf 135802974158916) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3326235)) (node (node (lf 14966579343) (lf 1144021520621748288) (lf 14966579343) (lf 14966579343)) (node (lf 12027736546106338197510) (lf 1116987273910353964) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 140203907735787) (lf 8707502790911056789516) (lf 140203907735787) (lf 140203907735787)) (lf 3539287))) (node (node (node (lf 1188972293469052932) (lf 1116999920173121560) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 15906218125) (lf 131954482577520) (lf 15906218125) (lf 15906218125)) (node (lf 14295916693) (lf 1117018065336205412) (lf 14295916693) (lf 14295916693)) (node (lf 1153058410315284664) (lf 9445426601454356086804) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 99516339658901) (lf 837761898996252712) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362543129) (lf 6862963500321660567580) (lf 4362543129) (lf 4362543129)) (node (lf 14832844956) (lf 936830091722645524) (lf 14832844956) (lf 14832844956)) (node (lf 141304358904001) (lf 122059750096976) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 15944730714125) (lf 1026919680415924276) (lf 15944730714125) (lf 15944730714125)) (node (lf 864795044384964764) (lf 9150395795362336374814) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7584129065) (lf 5682227753418909384712) (lf 7584129065) (lf 7584129065)) (lf 3506485)) (node (node (lf 1335331) (lf 13423370364) (lf 1335331) (lf 1335331)) (node (lf 876623) (lf 900825490670485556) (lf 876623) (lf 876623)) (node (lf 62129856946257) (lf 7674539165976971395084) (lf 62129856946257) (lf 62129856946257)) (lf 3359079)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 1026919682362589316) (lf 1026938372113596502) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 6375989319) (lf 864793391358541882) (lf 6375989319) (lf 6375989319)) (node (lf 1007699) (lf 1062926485121695756) (lf 1007699) (lf 1007699))) (node (node (lf 1215997190170861574) (lf 954870333855924252) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 417827) (lf 6641539518842936737816) (lf 417827) (lf 417827)) (node (lf 16711868629) (lf 139646433460320) (lf 16711868629) (lf 16711868629)) (node (lf 114852675792886373586534460) (lf 9445669795834234535956) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 7895918115861830975622) (lf 1144006673658003496) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 94905178124558541550665754) (lf 900822190524940316) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1144036915530088606) (lf 13288128563) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3211529) (lf 1062958370958917700) (lf 3211529) (lf 3211529))) (node (node (lf 103914386186381) (lf 107214866743354) (lf 103914386186381) (lf 103914386186381)) (node (lf 17114325151) (lf 7895981175048344272936) (lf 17114325151) (lf 17114325151)) (node (lf 68726792478821) (lf 8117261021547782684680) (lf 68726792478821) (lf 68726792478821)) (lf 3227973))) (node (node (node (lf 1409392645) (lf 86870747275294) (lf 1409392645) (lf 1409392645)) (node (lf 15503581351) (lf 131950724382816) (lf 15503581351) (lf 15503581351)) (node (lf 1712209) (lf 1080973874617516096) (lf 1712209) (lf 1712209)) (node (lf 8121131093) (lf 81373390077966) (lf 8121131093) (lf 8121131093))) (node (node (lf 1712265) (lf 1144021518205829148) (lf 1712265) (lf 1712265)) (node (lf 16443220149) (lf 7896044216647034552344) (lf 16443220149) (lf 16443220149)) (node (lf 6376104027) (lf 891787497708085256) (lf 6376104027) (lf 6376104027)) (node (lf 9445881521099733975230) (lf 1062934181703090202) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12416393365) (lf 1116999921515298860) (lf 12416393365) (lf 12416393365)) (node (lf 33539064504349) (lf 9150539909450900865052) (lf 33539064504349) (lf 33539064504349)) (node (lf 8634112179769926238370) (lf 15973376110) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3227925) (lf 8781587036667273412678) (lf 3227925) (lf 3227925))) (node (node (lf 34636696870927) (lf 105562445185088) (lf 34636696870927) (lf 34636696870927)) (node (lf 565315) (lf 8855301941074556616748) (lf 565315) (lf 565315)) (node (lf 130307833233580) (lf 1062924286098440200) (lf 130307833233580) (lf 130307833233580)) (lf 3211601))) (node (node (node (lf 10134560903) (lf 109964250251288) (lf 10134560903) (lf 10134560903)) (node (lf 1342104577880981538) (lf 125353654714468) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 14430134419) (lf 9372062987713613070400) (lf 14430134419) (lf 14430134419)) (node (lf 1040503) (lf 1152999578522910734) (lf 1040503) (lf 1040503))) (node (node (lf 46731190509587) (lf 1026907585788018718) (lf 46731190509587) (lf 46731190509587)) (node (lf 1564839) (lf 6641539521041959993372) (lf 1564839) (lf 1564839)) (node (lf 68725718605909) (lf 12013649934) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926889590849) (lf 14764703812) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 10404369013426366930962) (lf 107214061666350) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 106115557187757) (lf 9372026939125384740892) (lf 106115557187757) (lf 106115557187757)) (node (lf 1108016365720846534) (lf 129754385449028) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3359007)) (node (node (lf 122608365592719) (lf 117661167542358) (lf 122608365592719) (lf 122608365592719)) (node (lf 118210990497927) (lf 1026930677881012270) (lf 118210990497927) (lf 118210990497927)) (node (lf 140203907735727) (lf 6936642381429482881036) (lf 140203907735727) (lf 140203907735727)) (lf 3342685))) (node (node (node (lf 13490266249) (lf 711654512359882780) (lf 13490266249) (lf 13490266249)) (node (lf 3154436111) (lf 1144050654123114616) (lf 3154436111) (lf 3154436111)) (node (lf 16443416725) (lf 1117024662405972080) (lf 16443416725) (lf 16443416725)) (node (lf 8255266875) (lf 114359142055956) (lf 8255266875) (lf 8255266875))) (node (node (lf 6641530511650192507012) (lf 954855489308098600) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120639513) (lf 8855211860285916020764) (lf 8120639513) (lf 8120639513)) (node (lf 53332690034775) (lf 10335182874) (lf 53332690034775) (lf 53332690034775)) (node (lf 141304291852480) (lf 122060555403356) (lf 141304291852480) (lf 141304291852480))) (node (node (lf 51129237069837) (lf 1080962875944468532) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362592287) (lf 837756398552432670) (lf 4362592287) (lf 4362592287)) (node (lf 1621361844068073512) (lf 7305541231908302716936) (lf 1621361844068073512) (lf 1621361844068073512)) (lf 3424567)) (node (node (lf 12148088995) (lf 963886881576763476) (lf 12148088995) (lf 12148088995)) (node (lf 1486246157188972610) (lf 954873084245606452) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 8657969261) (lf 9445426597056309575692) (lf 8657969261) (lf 8657969261)) (lf 3244397))))) (node (node (node (node (node (lf 548869) (lf 3342703) (lf 548869) (lf 548869)) (node (lf 12148121769) (lf 1035944475614822484) (lf 12148121769) (lf 12148121769)) (node (lf 1794243) (lf 8855392017465150701620) (lf 1794243) (lf 1794243)) (node (lf 132507192107217) (lf 120955675049996) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1155085) (lf 783712101566103580) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 6198808653873847435288) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104419007622332438) (lf 1117009263874277460) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16846119099) (lf 140747421515796) (lf 16846119099) (lf 16846119099))) (node (node (lf 7822230220957885309060) (lf 107213658783784) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953526441) (lf 783712103512260636) (lf 12953526441) (lf 12953526441)) (node (lf 52232909938719) (lf 936833390257528858) (lf 52232909938719) (lf 52232909938719)) (node (lf 3195139) (lf 130856782774366) (lf 3195139) (lf 3195139))) (node (node (lf 51131384569869) (lf 107214464319540) (lf 51131384569869) (lf 51131384569869)) (node (lf 8523341871) (lf 900825489194090526) (lf 8523341871) (lf 8523341871)) (node (lf 8255299691) (lf 78074452492296) (lf 8255299691) (lf 8255299691)) (lf 3440955))) (node (node (node (lf 1597575) (lf 3441021) (lf 1597575) (lf 1597575)) (node (lf 6912548903) (lf 1080981571400237142) (lf 6912548903) (lf 6912548903)) (node (lf 7449731087) (lf 8486457139288823463994) (lf 7449731087) (lf 7449731087)) (node (lf 2007219) (lf 8191246158425383026700) (lf 2007219) (lf 2007219))) (node (node (lf 11745222791) (lf 107212853477404) (lf 11745222791) (lf 11745222791)) (node (lf 1466515) (lf 8486213926217247342616) (lf 1466515) (lf 1466515)) (node (lf 16711852233) (lf 135798813253640) (lf 16711852233) (lf 16711852233)) (node (lf 115457138711704186634616894) (lf 10335322138) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1261021641035644936) (lf 878307491996762156) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 855787295844221082) (lf 864776896805077020) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 70925010329693) (lf 13960110160) (lf 70925010329693) (lf 70925010329693)) (node (lf 3244301) (lf 1071971067906097220) (lf 3244301) (lf 3244301))) (node (node (lf 14832345237) (lf 1116999922454822970) (lf 14832345237) (lf 14832345237)) (node (lf 11806492703664705601592) (lf 900815594528817196) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13429788193594314408036) (lf 120955406614536) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3211591))) (node (node (node (lf 10000375941) (lf 711652308504789016) (lf 10000375941) (lf 10000375941)) (node (lf 3825541129) (lf 9329148000) (lf 3825541129) (lf 3825541129)) (node (lf 184725470445649) (lf 954868682440998976) (lf 184725470445649) (lf 184725470445649)) (node (lf 7852564565) (lf 9530015758) (lf 7852564565) (lf 7852564565))) (node (node (lf 82814444134824463330082835) (lf 810734803673841694) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 417815) (lf 963880281621315608) (lf 417815) (lf 417815)) (node (lf 14832853203) (lf 806222408020246540) (lf 14832853203) (lf 14832853203)) (node (lf 70927023841393) (lf 9445723842328297963546) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1253513) (lf 864786795295408174) (lf 1253513) (lf 1253513)) (node (lf 35738221977645) (lf 1026906483659112476) (lf 35738221977645) (lf 35738221977645)) (node (lf 13134604257418382426180) (lf 17180917879) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3490073) (lf 8781650087062056714310) (lf 3490073) (lf 3490073))) (node (node (lf 10671579287) (lf 1080969473014235200) (lf 10671579287) (lf 10671579287)) (node (lf 1459221260487139394) (lf 1080958476085887020) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 62129856897071) (lf 8117504215927661133832) (lf 62129856897071) (lf 62129856897071)) (lf 3375445))) (node (node (node (lf 13355835527) (lf 83572212629528) (lf 13355835527) (lf 13355835527)) (node (lf 1417261) (lf 1117019164512288870) (lf 1417261) (lf 1417261)) (node (lf 64327672045637) (lf 125357748158560) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023655) (lf 8191345238716696985614) (lf 2023655) (lf 2023655))) (node (node (lf 46732801187861) (lf 107212987924510) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361316282518) (lf 9371657643955939688476) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725718556701) (lf 693635709898276884) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926621089857) (lf 114362497499206) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 120409073868947) (lf 109963243511860) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115557138589) (lf 6862972508620426952734) (lf 106115557138589) (lf 106115557138589)) (node (lf 7584145509) (lf 999907975236206643) (lf 7584145509) (lf 7584145509)) (lf 3195179)) (node (node (lf 12953313433) (lf 126457260105830) (lf 12953313433) (lf 12953313433)) (node (lf 8486466157489704943750) (lf 7822257255745224917044) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9372026984762366017710) (lf 8191020978444014092300) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3375457)))) (node (node (node (node (lf 286739) (lf 3252619) (lf 286739) (lf 286739)) (node (lf 12148121733) (lf 1117009268907638868) (lf 12148121733) (lf 12148121733)) (node (lf 1925259) (lf 98964368785460) (lf 1925259) (lf 1925259)) (node (lf 132507124990160) (lf 140746884644876) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 147337511141389) (lf 837755301926486044) (lf 147337511141389) (lf 147337511141389)) (node (lf 130853629116558) (lf 900805697581842456) (lf 130853629116558) (lf 130853629116558)) (node (lf 14430134423) (lf 1144030862041382996) (lf 14430134423) (lf 14430134423)) (node (lf 70926889361469) (lf 1062930883168206868) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 5838725143) (lf 1035935127954047016) (lf 5838725143) (lf 5838725143)) (node (lf 16711622825) (lf 7084360458003596869660) (lf 16711622825) (lf 16711622825)) (node (lf 105785658228184424664121374) (lf 12617932860) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3318163) (lf 140753461313646) (lf 3318163) (lf 3318163))) (node (node (lf 10537361557) (lf 878307492936286266) (lf 10537361557) (lf 10537361557)) (node (lf 12953575583) (lf 954849988864278558) (lf 12953575583) (lf 12953575583)) (node (lf 15906726115) (lf 7305577260705321746440) (lf 15906726115) (lf 15906726115)) (lf 3408193))) (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (node (lf 6912532487) (lf 117660831416406) (lf 6912532487) (lf 6912532487)) (node (lf 14966972615) (lf 1144016568389992506) (lf 14966972615) (lf 14966972615)) (node (lf 2056403) (lf 8781587004781436207116) (lf 2056403) (lf 2056403))) (node (node (lf 1171597) (lf 1035935127148740636) (lf 1171597) (lf 1171597)) (node (lf 93091568025198314593337364) (lf 900818891721572376) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 136353804878024) (lf 693629112828510216) (lf 136353804878024) (lf 136353804878024)) (node (lf 141304358887615) (lf 122056126218266) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1261038683667202056) (lf 94567328907308) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1126004372998078618) (lf 954873082634993692) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1585337444088922204) (lf 14765416540) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3162383) (lf 1153042459476590660) (lf 3162383) (lf 3162383))) (node (node (lf 103914386137229) (lf 1144021520219095098) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575613) (lf 8855247897879028072492) (lf 12953575613) (lf 12953575613)) (node (lf 13429788193594314358828) (lf 140746616209416) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3162443))) (node (node (node (lf 1006706695) (lf 783709907374686232) (lf 1006706695) (lf 1006706695)) (node (lf 3154485283) (lf 139651063988320) (lf 3154485283) (lf 3154485283)) (node (lf 131955422773448) (lf 105561438552128) (lf 131955422773448) (lf 131955422773448)) (node (lf 16712114389) (lf 122055320911886) (lf 16712114389) (lf 16712114389))) (node (node (lf 10403111059) (lf 109964250300446) (lf 10403111059) (lf 10403111059)) (node (lf 1564857) (lf 1144024266716463128) (lf 1564857) (lf 1564857)) (node (lf 16846151899) (lf 9396215820) (lf 16846151899) (lf 16846151899)) (node (lf 70927023808609) (lf 120958896275516) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 50029859676187) (lf 963865987097739310) (lf 50029859676187) (lf 50029859676187)) (node (lf 68723839311917) (lf 85770229252124) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892455) (lf 936852081955274803) (lf 1892455) (lf 1892455)) (node (lf 3244315) (lf 8781650092559614853200) (lf 3244315) (lf 3244315))) (node (node (lf 10671546511) (lf 105562445414464) (lf 10671546511) (lf 10671546511)) (node (lf 1630279) (lf 9150620983040286703660) (lf 1630279) (lf 1630279)) (node (lf 110620845065368920025317422) (lf 639588117464072204) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3408215))) (node (node (node (lf 1188963496369373188) (lf 1035935126880305176) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 59927477723149) (lf 1117024658312331376) (lf 59927477723149) (lf 59927477723149)) (node (lf 12544308434414017740820) (lf 139651399532640) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17249018101) (lf 693635711039127572) (lf 17249018101) (lf 17249018101))) (node (node (lf 99516339626131) (lf 783718703467708456) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825639449) (lf 8486258964412544385052) (lf 3825639449) (lf 3825639449)) (node (lf 12839492372788973043740) (lf 16577101844) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 116061638510497148122693696) (lf 130855172161606) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 8043618171440365453450) (lf 963869285632622644) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 864795044787683484) (lf 7822230222052832739358) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 7584145449) (lf 1062963873282097232) (lf 7584145449) (lf 7584145449)) (lf 3375413)) (node (node (lf 1581213) (lf 136352864755832) (lf 1581213) (lf 1581213)) (node (lf 14027399305) (lf 8855274923874838855732) (lf 14027399305) (lf 14027399305)) (node (lf 9372022478413690945710) (lf 6936669403027247153164) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3514795)))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 810742502202294404) (lf 1144030866671910996) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 6376005711) (lf 9372026952319524274228) (lf 6376005711) (lf 6376005711)) (node (lf 1007733) (lf 891789696731480076) (lf 1007733) (lf 1007733))) (node (node (lf 1171471) (lf 109961632899100) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 702645113075236888) (lf 1466419) (lf 1466419)) (node (lf 122609976631447) (lf 1144046255204073568) (lf 122609976631447) (lf 122609976631447)) (node (lf 114852675792889672658288700) (lf 9445624759837960749076) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429642899) (lf 1116999921246863400) (lf 14429642899) (lf 14429642899)) (node (lf 4094124059) (lf 9150395794262824747036) (lf 4094124059) (lf 4094124059)) (node (lf 140202699579551) (lf 1466436) (lf 140202699579551) (lf 140202699579551)) (node (lf 3547567) (lf 8117459208518689669180) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 963872584167505978) (lf 86322065875085) (lf 86322065875085)) (node (lf 17114325179) (lf 1035914782559698974) (lf 17114325179) (lf 17114325179)) (node (lf 1941613) (lf 693629113969360904) (lf 1941613) (lf 1941613)) (lf 3547567))) (node (node (node (lf 872488965) (lf 3178881) (lf 872488965) (lf 872488965)) (node (lf 11745419427) (lf 125357412614240) (lf 11745419427) (lf 11745419427)) (node (lf 14966972559) (lf 1116994970491748410) (lf 14966972559) (lf 14966972559)) (node (lf 9224480056518695862450) (lf 8707863078881247084556) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1155209) (lf 85771236114460) (lf 1155209) (lf 1155209)) (node (lf 12416622741) (lf 810731504132325400) (lf 12416622741) (lf 12416622741)) (node (lf 136353804779672) (lf 846751500763291656) (lf 136353804779672) (lf 136353804779672)) (node (lf 140203773386943) (lf 8117414153830718210074) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10268893321) (lf 1035935128222482476) (lf 10268893321) (lf 10268893321)) (node (lf 35738222026781) (lf 109961632776220) (lf 35738222026781) (lf 35738222026781)) (node (lf 15504023779) (lf 15839158380) (lf 15504023779) (lf 15504023779)) (node (lf 3293455) (lf 1071986461069115460) (lf 3293455) (lf 3293455))) (node (node (lf 8117414155484147122316) (lf 954870336271843392) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17248559289) (lf 8855274919476792344620) (lf 17248559289) (lf 17248559289)) (node (lf 131957302051044) (lf 936823494653018120) (lf 131957302051044) (lf 131957302051044)) (lf 3293515))) (node (node (node (lf 1543626759) (lf 864774700667502616) (lf 1543626759) (lf 1543626759)) (node (lf 7181033507) (lf 1080989267981631588) (lf 7181033507) (lf 7181033507)) (node (lf 14698586323) (lf 1080969472007602240) (lf 14698586323) (lf 14698586323)) (node (lf 16443416757) (lf 7305757407988951777294) (lf 16443416757) (lf 16443416757))) (node (node (lf 1220629) (lf 963877533244899358) (lf 1220629) (lf 1220629)) (node (lf 1564851) (lf 1116976278525444120) (lf 1564851) (lf 1564851)) (node (lf 9224371956933029675162) (lf 936847138179645452) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70927023611969) (lf 140750105870396) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 10404224882845128286226) (lf 1116988374428614702) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 68723570810909) (lf 9150620974244193681436) (lf 68723570810909) (lf 68723570810909)) (node (lf 131407143526599) (lf 114361222430788) (lf 131407143526599) (lf 131407143526599)) (lf 3375389)) (node (node (lf 14966841503) (lf 116561655455828) (lf 14966841503) (lf 14966841503)) (node (lf 12027736550504384708614) (lf 9372062976718496792620) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 140203907735783) (lf 8781289767206029213708) (lf 140203907735783) (lf 140203907735783)) (lf 3178845))) (node (node (node (lf 110512261111943) (lf 83572212858904) (lf 110512261111943) (lf 110512261111943)) (node (lf 130304812884109) (lf 1144046259834699888) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510330785941) (lf 1144039663100477540) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056315) (lf 103364025614356) (lf 2056315) (lf 2056315))) (node (node (lf 99516071190661) (lf 864783496760524840) (lf 99516071190661) (lf 99516071190661)) (node (lf 8120705081) (lf 7084324429206577840156) (lf 8120705081) (lf 8120705081)) (node (lf 121510666338460) (lf 936847138716516372) (lf 121510666338460) (lf 121510666338460)) (node (lf 141303956250817) (lf 129756331606096) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 33537051025429) (lf 1026927929504596020) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564735) (lf 810734802667208734) (lf 1564735) (lf 1564735)) (node (lf 8120999977) (lf 76974940848136) (lf 8120999977) (lf 8120999977)) (lf 3522869)) (node (node (lf 1368227) (lf 139651399639166) (lf 1368227) (lf 1368227)) (node (lf 745539) (lf 864790090944610356) (lf 745539) (lf 745539)) (node (lf 8657969263) (lf 8117261023746805940236) (lf 8657969263) (lf 8657969263)) (lf 3309929)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 1026919682631024772) (lf 1026938375871692886) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 7449731143) (lf 1026930678686318650) (lf 7449731143) (lf 7449731143)) (node (lf 111830139851395718072385586) (lf 1071933684510654476) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1216014782356905990) (lf 963856091493089308) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 417811) (lf 6862900447727854010392) (lf 417811) (lf 417811)) (node (lf 14430150809) (lf 1080989263216902244) (lf 14430150809) (lf 14430150809)) (node (lf 2089087) (lf 8191345242015231868948) (lf 2089087) (lf 2089087))) (node (node (lf 1253401) (lf 1144021519011135528) (lf 1253401) (lf 1253401)) (node (lf 105016045559963) (lf 837755299040804892) (lf 105016045559963) (lf 105016045559963)) (node (lf 1144036915530023070) (lf 13289021510) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3227913) (lf 1071965570347876420) (lf 3227913) (lf 3227913))) (node (node (lf 121506572230797) (lf 1026922978950807610) (lf 121506572230797) (lf 121506572230797)) (node (lf 9371810785588751483038) (lf 1026930677478359080) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 68727060930661) (lf 103363220307976) (lf 68727060930661) (lf 68727060930661)) (lf 3260741))) (node (node (node (lf 4630618117) (lf 105562444947520) (lf 4630618117) (lf 4630618117)) (node (lf 15503515783) (lf 131948912312387) (lf 15503515783) (lf 15503515783)) (node (lf 1513271053890756686) (lf 1117002671636545600) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8121131061) (lf 8117234003248553295886) (lf 8121131061) (lf 8121131061))) (node (node (lf 114358739894408) (lf 774706006654812190) (lf 114358739894408) (lf 114358739894408)) (node (lf 16443154581) (lf 837753100017549336) (lf 16443154581) (lf 16443154581)) (node (lf 6241869907) (lf 1112497968739041288) (lf 6241869907) (lf 6241869907)) (node (lf 9445881518900173848766) (lf 1153006175592677402) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1253525) (lf 94567329136684) (lf 1253525) (lf 1253525)) (node (lf 68723570860085) (lf 963856088607408156) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876069) (lf 15972884590) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 9445669823322025230406) (lf 3277077) (lf 3277077))) (node (node (lf 52228882915343) (lf 107215269396544) (lf 52228882915343) (lf 52228882915343)) (node (lf 581699) (lf 9150449846254446313516) (lf 581699) (lf 581699)) (node (lf 131957302001836) (lf 1071931485487398920) (lf 131957302001836) (lf 131957302001836)) (lf 3244369))) (node (node (node (lf 11208302727) (lf 954846693215076376) (lf 11208302727) (lf 11208302727)) (node (lf 1342130966160048162) (lf 125357412810852) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14698569875) (lf 116561655103572) (lf 14698569875) (lf 14698569875)) (node (lf 974951) (lf 8191246159524894654478) (lf 974951) (lf 974951))) (node (node (lf 29139004497941) (lf 1035935127282958366) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564823) (lf 6862900449926877265948) (lf 1564823) (lf 1564823)) (node (lf 51133398294557) (lf 9530433550) (lf 51133398294557) (lf 51133398294557)) (node (lf 70926889525345) (lf 14898937924) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 10404369013426501148690) (lf 837768496066019380) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 103916399665325) (lf 1116978477817331740) (lf 103916399665325) (lf 103916399665325)) (node (lf 1108016365720846502) (lf 936857579513495603) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3408159)) (node (node (lf 8191210140077751713934) (lf 13422911584) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 127008023044231) (lf 1035937877135769646) (lf 127008023044231) (lf 127008023044231)) (node (lf 140203773485287) (lf 666609715228344332) (lf 140203773485287) (lf 140203773485287)) (lf 3162463))) (node (node (node (lf 7379454317793297612932) (lf 878288799225069596) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4228243471) (lf 1144050657881211000) (lf 4228243471) (lf 4228243471)) (node (lf 134705007206549) (lf 131954818121840) (lf 134705007206549) (lf 134705007206549)) (node (lf 17114816747) (lf 120956211920916) (lf 17114816747) (lf 17114816747))) (node (node (lf 7822122132367603810436) (lf 954870334661230632) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953526453) (lf 9150359765465805717532) (lf 12953526453) (lf 12953526453)) (node (lf 53332690034719) (lf 12013748250) (lf 53332690034719) (lf 53332690034719)) (node (lf 141304291786944) (lf 129757136912476) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 51131384569883) (lf 1080971125033140276) (lf 51131384569883) (lf 51131384569883)) (node (lf 8523358271) (lf 8412553054010376405022) (lf 8523358271) (lf 8523358271)) (node (lf 1925227) (lf 7674476113383164837896) (lf 1925227) (lf 1925227)) (lf 3506487)) (node (node (lf 15369314467) (lf 116557561462868) (lf 15369314467) (lf 15369314467)) (node (lf 1695939) (lf 109963243159604) (lf 1695939) (lf 1695939)) (node (lf 7584194641) (lf 103363488743436) (lf 7584194641) (lf 7584194641)) (lf 3309933))))))
set_option maxRecDepth 524288 in
private def p33445 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28a424d89ee92af021404181191f7524ee113896314de290c49d866512ad258e52186df14f124ee1138a4311e23ee449d895794fa1b2453c493b8cc2195c041839112c621cc086893b0d761a0c4d28979051e255a4bcc29b05f20bfc150822507020b2c3bc87190e8225e416080d7025124ee1c885dd12ae25f41b2835b127609444d2497d85fe0ee24bcc36504a224ea4b1c4a913dd245622680be90af078c45942278e2a089c33188f112e2215c326891490af1c544b8866312ea215c48ac6750616258a42bc6630c42258c4c286df0d9225f44c483910d76175c2b589789013198c32689e705a219d238ac6630ca20c1433a422780560aa400c8663044e276c33a431181ca04a2163c8250e85089e47882a9058e1984331802900320b34167830b0ce20c444d884a7020628c411389b5137a215c072810d0e2a20244c647cd8f9a1c64480c741025120264da864b137a103404284f1139e1384739831912011c56042832f0d06273c36489d2844f120c0168029081a118416782cd0cc23ecc086822713fe192c07288090c5a1c544cd8fb7148e1b2c52647158c96198438a4809810a0cbc4cd871586f22402243c7191012187a113c10d05a20b3c16682ed0cc2120c04286eb0dae089c243832f0e2a282450a85d713f51c5608686610c96039409487150e821af438c84fb0f9a3d92243c10d0cc218b4510856108a203941e78129090e0a443a04227805a00a4206846119da18b451082271f6e2452113c6e305da0a6407281290e821c6453489a90ef2089c7bc4ced810a0cbc37189a914420de432580e5120128c616389b1094e0c4418588f105da28c47d982cf05da33b451089fe9ef30de41654ced821a0a64330808508a2192c072812b0e821d0c38c87130f9a1dc43e48f65055e11b419883330a4e3e9c4cd4a318cc226d44de885708a2192c072810d02561d043a187190e261f343e48f650a4e11b2512c91d0e8527ee16882cf0d7618b42af49b1861626c24f3c5370ac126c64d889b993be25be37189f2923b20943b849118d061af2480c2ed053209147bd82b090c71c643bc82ca858f198c4f3867512020b24163830506220c2c1748911094e12844fd896f1372218c32580e5123a0ccc15783a38ee21c4c3c783a29223198c4f38675120224444ef86630cea0c44258830b05a60b3c51247f5905a1fd2512c08501063ecc0858a25139e239436b81df0a2e2a02512c6e31361288650886e31369258e4c286e312c5279e01586510032276e326821c929f00ac01086bb0d7a17742eb84931f7d240648084a7122312744ed4901922224044fd84a113ad2446182896f0942259a480c02900320c141888103120224440728cec921b1dc438987430251240618582d1059e23c4041890d13ce26e448e8901044a253c14a85d90bc6289436a8a3093cf0c2c25089e7136127de2a685b5042d279e25088f1121a0b4433189e70c5a157c4ef86eb0dc624542eb8a72922b1b8c36b8a80921b243448a49e7859e0b34042832f11e22444072864b05d20b4404189e70e2a29344cd86d5120228f411289510bb20a5238ac2990dae26b409483330e8e0abc38a877493cf0b3c1668019060a19c4331802b0d7a122c31b853704392446188830b1f652436113890d1202244448ec2cf059a02144cb832f0d0628c43658a2c922b288425089e692230b3c16680850942277c4c886d7065e1a0c4fb490d861626e425089b09203192c14c82e906f20ccc47bc2cb0ef21c643b782ac91e3245447888f691fb04a447ac2cb1ef21d02478c9051f92244433180850056008418586750c42189c31c864d0c9e1944484891911fa23c43648299123a0e4435e86bb065e13ec2ee85d711ea2434120867b0cbe14d41738109092624042288f811ec93f2e11e85d90ac53f2648286df123118c631882e69f8f00a4010849303a204727e2c14700fd3f0e206840503ca129428d4fc193961bac5214fbf84820b9a7dec7150e8d3eee28b81de9f73290c4e586e314f13ede15186650d0618da7dac49d0a3523de48c88f70dc624127d9c86710ee1b8c42b4fb19dc21a2c76e4faf828601fa7d6c0830102051c05f4291905a1f32147c28f05ba0a427d5c1f704811cfe401873e9f53132c0b54fa785460c9a7d2c37b07560b2c7bc878c9eef199c11c853b0abd328e7bb87ae9943315465086cb19453e8e329854c8fef12441f1470f8e1e1fda3fec7fd0f3b203c3ce4fa1860e09347cfc2dd0771122633084889f3b205c3be43e587820f927cdca7d14861b5c4e54f99846a158a3b2c81d0ec93e5e1de854500760f2a385c08d0e4e1c2c3ce83ca9f2b15142d44f938e523e4640187da9f1f1c3c3b54f8d8b1a10427c5c13b01f93e2626686368ecf207c3b34f8789a210427c2c05500e13e0e2428f818c3e1f3c7bfc82510151e9640e87a49efb160c2d44f7b85961dbc7bcc82d0ef13dde40e87229eeb016c0504f738e463dc640e872e826f04dc1734f6f903a1d2a7b6c74d103e1cc27b5c7ff0fc61caa7b4c2c505920e9a7b3c4e10c861a5a3c9cf5d0a621e4c3f6c7ef0fd93d9622884849ec7199c11a82e69ec30e5c341832a9ebf10e40554f5d86fa0eaa7adc23d0ac93d6611a855e8227126408984b89eaf08d41ed85609eab0bac14c8347055908260fd820900692ad617582f51569) (ReplayFast.packedGroup 6 0x1f7c40e87ba8f2b3dcc04f479380da1d1621e80be852b0a5411380850106395475a881503c61d140dd879511c91d1614a8227102a078c0f580851d6a020c72a8f790102212c4a888ef109e230c1798f5d037e1e443c98817087a1d1405f806d0259212e14a8227102a07ac6a380831caa350c13e88571f4a0bd44254815810a0a541138eb50102383c7bc840d09ea3c0c0be888110ae22123cac295044e021475a80831caa3de416281bb0f2a230c40a8951127e0434427485785e60a541138d47010a3ad40418e551a8608947d281bb0f2a28b447281e510ed1e5614a8227010639540428eb503761ddc40a89231432043449f88c906721e5240ac40d03d6079427a887d10be23623cac295044e094433d8ed7010639540428eb503761ddc7bc8fcd07561e543cb88290f22205c40a8d470742248c50c810d1ece24fc0f988d511a222fc1b5849d118e215c322866c927f10340f1895709ea217c44f4923881a211443381e3108213d442fc4e51e051fa63ca879710510a5614a80810106113403e80be852b248c14a8665061e19d432780190e2a00a43f48fad0206275c42d896701ca3a1a3f4c2950cca0c3c33a864f0c9a248c00c86210c721c543bb840d010200ac014843d017a13c4126821f05ba1af435d84fb1f86181c0818279066224fc4ff899510be25ac298829b05ea1fa23b9c8170ee524fe4ef89f310b6259c27080e51d45248e491844d1371248e14a8665061e19d432786390e2a1ddc04180811f5a02fc036807d1246264419c893e9247216c4b782f5143204b43a387ef0eea27fc4b8887381ca0aba14ac7771246269453c833913120a523c1c82d0f050a5604182950eee3f3442bc0850102020c7078eb507521e4440b874512be3eb405f887300da0bd4096812f021605d442b88e092bf11344f749238eee020c14a8fcd1f92265c226892313e524fe1998335130a081c49f492385ee196c31d866d102a205c3c883a706720d2c1a7895f040e248a7e6c37906f625124cbcfc905ee1ddc04080831f5a02fc036807d1f9a205440c88170fde1e443a3899710a621dc7e7c37906720e9a4cbc777025a04347b48a2d02160ce44cb895711913f3632d866d0c7627ca7e4c3a1094539be0be8e6e9f8308d42b04a6f871a29ba7dfc0df1f3b243415747e9855a24743f4471985360e0c0a6865b05fa042c38c4f9b8922146a7c0c14703e539b6239863694df08cc1454295873617741198294947b069c27949c7873617a24dec9bd147a29bc37489c6937b3f0473686e5137939b637386e9147929ce16e82cf04990c261848f9a949b198c18786749453198c33a49d3827e03f24c0c307122b0e441dc471983860b2c7ce8760861328a44e942ab830a37da113c719044e128c4c08a731f660c2433283910272079c48a8a4d05ce0a841554a4d844e29cc7d9871909460e440f38f790cca1034202802b0042090473686bf0d76146c31684910ab9253e45186db116d2456332840d080a188431386bd129e146a3bbc39712291c5e38b8776855f0a641574a319026279e41287c8939f28e4095492f80da02fa48cc66713cd2456042890585461a0c19748d5821a042c46a48f1810209e40158019139d1c661138081005600645188719120a219c49782fb1f6628642518a7307223de44a8822511e209e41dc85b505fe0872478ca470c76128c32d833106ca0da41ae88f11146266c14c80df07023dec1574719844e1b6c48c8f81149a0e4411386db1462196c04282fb127e29cc43b8f7912b6089451689151f7e04b43a087190ef20b2c1c089a905460d741934fbf810a0a5c14c829b11e226a41b28326922b020c040806d122a27ca516c10d021628b44ab88e49f77039c7dcc4e3029a39ca526c4a3044d274e4e986e9149928c61138a3109453a2e3c88ced902e2052518c22719da3ecc518835b1d152866086810b1432255c46c4fb39f0229343628a469f031b6c3678a809d1729cc74586db13523de4128895a9ef3020c5064e8b8106266c1288a0d12a139b601580210bae17741204a739cda28f436d8a729cdb1b643728a4699db099c67686db0d9e00ac00c8a8107220ee417f821699db28244cd8a3105fe0ee41c6825112a129f60968a399f7a2062518c2670056006410b4a298d9e1b444de4a21889a1852506c5dd051d282604289638546258a4fbc2a105fe0b024e7c5b50439260648286db123123c64b886db13091dc648e88128947128c52386dd1379128e36d86e9139d0aae2bc85710aee0aac36d8a35147a128c51c42ab94e629742518a68844f089c50482ab0e27103427a44a38a6e00ac00c89f685570aac11381f11f710aae11388f109462834439898105da05cc06f8a2105561dc43898743025204340858a2911c207a47cd8957873a255a155c33105da0a641554a2191662604510835714f128864598981010a0204014801910e603f406f8ddd142b39b40be8e8a8947089c2518a0d916628260f78fb892771c5c3ca44a3927600a400c8173094626d609f80fe894705cc49d840d09e6089c49d8a0d0946138c52144a3844e27bc49d8a0d136a21cc2518a0903ce3ee2504ca291486103420280850102238428d85031d3e3b144edc1751c6526d60708e7e936329e44c4c6e3148525f629b854c92f3205c3a2496387160c9a49dc2271276)) (q (ReplayFast.packedGroup 6 0x19cc37e480b9016187a7f5c15d001e098a7f4c02504353f9e01282168ec71fbc3b1470b807e15143854fe5804e10427f1c4eb0fb21ef203ac46309ed01ce03a800100e53f86075873d901e1cf27efc0c302b93f7667687ea8e971d2c40e87988fa3205c3e84fdb84660a32194c2a306513f6626284f49faf10447eac5950b2618da7e9c0c3062e05723ffc7ff01193f4600b802504f2086a7a3c21d056e0b9a79ec7c91e7a108c79d47c98832105c7a342c7858e1f223ffc72b0fc61ffc7ca4fcd806210427e4c11f01fd3f1e35b851e9f871ab42f54fb390fe07a444a4afd84f22bf27d6c3c50c6d3d7629384ec99470c1c1dc483f87e620fa396c78b0e592a060bd808e8fb3207c3ec4a43898a147a516c4c5135128660658fa8941300dc04649f38cd2199428c49d785b218d42af49cb8cca19cc4fd49b982ea20fa4d8c03700e11d464018750935b07544d4c6ad0a3d266e14585ee932f08f41464989931202324cac3b1076e0b9a4c8c2a7054a00d24c6c08b13133dac2d54985839e3d7a4b7c7030bba1bf24b5c6730965253e0ea851a913f00fc44f41cf839e074c173493f8fc61ffa28ec52108021472488c4030816146a474c5db0baa104246cc665072e244235ec6650d792346187824c91770214193c2a3064d22ce15a813d01f91cbe03784a38e5e207438d409b8136128c4d8488f85a60b3c0ef48818e5a160c3c587b98f720ff242bc1550f79214e01f8779811a1d1e22086758e5a1e2c3e24327872a0c9a202c40d010207bc27a8675080a1d1c3bc817f02fa37fa3bcce0702f63b3a3a3c0850102214a202c675141207a40f881ef010622dc420887d111e042c14d838310ae015c1d883b7080a1bcc459865b0c760bf43368811103220b43f787790e8e0b2c096822300da0a2c4428225049a2202202c87d1146103404284050a3e22ec2828ed1062e3aba42bc8b70d86215c425830b122919d620681ef09ea07c400c8029076a0ecc02b8675114622dc4a78841116628a4327865101fe226c44584e101ca39fa33ac675076a015c1d783b3081a07bc27a81e903e2021420288d10cca236447484e30a4e1394508887711ca26a40a68cff1d5e3f1c28d82e7093a088c38c8a7891d3021404080190052381c756817511aa39fa46cc0850102006401488d9133605346f68ead0306235473548d18cea0ed402b840d03de13d40f481f1010a020400c80291f66234447488d91486266c0a68ded1d5a060c73589238e2a03f2474c0850d92139447489ad029a3ab2468c405081a07a428f8085148e23944d48a81029a14147574675876a015c1d783b3081a07bc27a81e903e2021400c840500520a8c3bb832f06b6147c7d986290c4203f44688675148e22dc43b89850a4e037c740467580ae212c2728675148523460428081010639347038ead1dfa39fc0df817510f9232618b817b111d217e39380710e3f203c38f4857929e22ca429cea51bda061c75647fb903e1fea425c8a30d9222ea41ec6f1096d20ee25b84b10de220ae3278a4c863b0a6c0a6831c8ed70a6c18e4713905a20aa04dc4a31395022626181bf02b1015e2068085010210140418e0f1d6a395402b883b037e3c2428f8777107a24fc389817303d607bc0d681a701363b5c7438269062e030c044872b0e461f8c40e876b0e9609841fd815c8e271c4c41ec40d00ae10140428eb50106395441d81bf1e12146c781885f0102383c0428eb502fa020c72a883b037e3c241df88d09077015c0428eb50102383c49f883b107a3c0c0be84c1011621f439181a5103a3a1c3a5883f8186056241ec83b00ae212c0d6887c907720f402b80851d6a351476b831711920e4c193479b912602320aac81f0f35026e0418e55010a3ad40dd8d470102383c6a1827d0136214c18b8ed7034a3a1c01e883b0116328c0aa483b907e248c41d485390a6248c4c6415582aa215a491c2f51f4923462068057080a146c24180831caa0204707842100b60f4c3d388c3903e25aa41ec057010639540408e0f107a230c1408f0f12de3b9401f88d1017a01ec1f68efb1de2106c02d809f0e62207c392879b011605cc49148d1810639542078081080a02fc6d7844d07d2013c2f48ef10a9e1084468496f80ae23324abc15911df3dbc391489f913e022a45fc47b09e5227e1e488938e5a1e2c3d14057810a3ad40408e0f003200a402b817302ea05f47438f0303ca11ec07f40578372020c72a8d471a8607a40f181e51082224c17a896f103e1cc402b842708363c3c77d88ef117e22144ab827d113e01660868fa480af027c051805900ae3e9249fc081127e383a4b7c0811c1e25ae392895f811624fe01f8ee491df07940f181b901063954207802d0042101413d8399051608f411988ef1b5e02f477d841b01461cc43978739103e20743c5879b0f761eb422185f10bca255c1f38ef1077e016c1ea89230ade2202491c0851d6a02047078019005205d474380ff1dca118c01f83c891df020c72a80851d6a02047078019005200dc027809d0e62207c392808b02f605d476b8e8711ab0aec07e48d187aa027c463c7a9101e1cca45fc0811c1e103c20285eb0be2181c786826d0b06023c39587e30ffe3e54772485f89223bc242bc25907f9212e0428eb50102383c20681731095213e0d684f4909713d40be8f02902b) (ReplayFast.packedGroup 6 0x43e6171828c8bbf131424883e70bbe1462388c7110f460f2a87bc46307910e5e34183970d7543d61ca816ea107010484150f38e3643c63d2902ea1df108c3bd430386060b02876d0b3012143ae143828905cd43a621b8410a1cf131427850e58e3a1c9481550e390421a52870c08b21bf1c9c86ec79d1f2d436e1028034a1b31dbc15650d780c6019417350d5a15e10423e7c451090a11b44f387cea1a7009410e50bf878242fa868c14313f53ebe0218faea19f04cc17350cd80d60b9a41fc83f013d432e065804308f6050c07f50c989161182863c09f1ee6022a862c58d1f0f02147c350c3809e01ba18dc03f0a8a0c66859808a84430c6418d8220a18309d40248094a17f163481250bd912640ca40fc1bf103d42ee21281bf014542e604280cb01fa07f401a50b781fa195c07f50b5811a42ce44983caa1631c9404650af8b22163c31b50ad818605d404450ab842e086c2a582c0a1530f54853c27b0a9e17a2852cf4f0c6e164420850a38a7e0f2a3f0c77f0fc142862c4877ea13f12342305085884a421284ec02f0435426e21085530502041e1ea88c71ee90406083801b020142665048f611361425e133808ca12b152c2a4908aa1270724055509189a618da847c1c920894236025821b005e03fa845cf4f09e942262c4877aa10f060c234889ea10b06fc04f482d8e561c8c7c78f711059420e23483c8a1031c94047507f86020b0283ec723012141ee0f180aaa0f30e5c34186c08f6f1edc3a150778a6e157a83ac097017d41ce2138fc6a05f107c8175071880616e2837c75107f941b61de80550e221e8c1e4506b886e147a834c4c102b904de0a28136a0cf1e8c832c72d0115418e3d28798a0c3125408e5003a0061e9a82fc6ad0a314176061817902b1416e343832aa0b33dc404f50578ea21cd404f50558ca61202829c79909821dea7c3c4351f0d41460308034a09f12441f0504d8e620282825c5830efd412681383caa08f15d40385045831e40b2821c723011d0f662f7851d0a9e120c1ec5041897a1ee281fc27b015540f60fb8034a07713040ad5039830600f40485037831e27ea81ac4d1101940ce23483cca053012c814503189823f7a817c55307a91eae40287aaa05b032c0b5502b806e022a807c5830ef5402e027809e9fef04c409e82e69feb10c41f14fc7809e0a040504f65809e028279ec5070ef528b63f48696943310cc03380aa93f7032c07f49ad8d060e5c19449a9837e0224004809e930b00bc07e4957809e1c8c41ccf71014120b6050800b04bd20960418984904718a47fa41138cd2044a40fc03d12ad207620a900a902f1054221470b877a1c2a407c4391fed203621a89a8901710e44d647f7886a3f1a3f7c66513f51f8e21787f68a4310ac29045558cbe15521e4c3bd07910f361de83cc878f0ef41e343cb877a0f2a242c66109091f7e3308f648cdb196c33646a78cba1a9a351c65d0d451a9632e86a487b30efc1ec43d1877e0f421ebc3bf07ad0f561df83d4855b0a6415642b185320ac21e9c3bf07a51f260c78a188f2f3cf420a87c88f1710d451647498f2e1d2239dc8170e751c463c587108edb1e2c3b647558f161d5239cc78b0e711dfe40f877e8e0f207c38347d38fde1f4a3e5c7ef0f951d6e3f7875a8f6f209440540c7904a031a3dac82510451e1641287848ebb20b43ae47b38fc620e2384c80f0e111ea640787a88ef720743bd4705903a1c123d8c81d0fbd187e406861e87fb1ed41fe47af8f660ff23bfc7b107f91df63db83fc8ef71ebc1fe42cb8efe0b2a39dc77d05951c363bd82ca818f1cec06340158e1a0052383c70700291c4638880148e131c2400a47058e0a00527e5c3bd0a8a00ec8074f7588423dd27e0c6671f813ea63338fca93031bd44c04f99810a3ea27afc6671f3105b6042816c82d302140b4416f810a05ba0b8c08502e10f9e1e083e687c30f041f04f5b81063d7a055c08301551ae633286b8956b0bdc55a432f85460cba196c2a306591b0633286c08d77199435d416b810a05aa230c3c308c1025604080948d7f199435f40d5854e0352160c2a10581158633385609eb3199c7ad45658cce15922aec6670ab93d563248f549eaf199c7ac455f8cce157a2b1c6670ac50f8e1e083e28a7b0f1429e49d78cd23d5a24cc669093118ae31589d6844f1b0c113495782ea030c4ab8090a0530b9c09e82b701f9409e0aa871ca04b10c42084f4f89923d3a80cc3bd2031408e121853f04354086262901f885e3e6a50cc083143120163f18804a03b1a842e8501b886e13144a7501984da1c2a02fc05d00bd405e136808ca02b02dc1f8405f80be0b9a809c26d0121404621a84c50a35403e1e5900d8ffa16a2803c463200d402601f9008a01700dc80447218f161c82804d0050885401e241811f096140163de90038e4a022a800c69109d93dfe02a89b084430b2c30f8f7f0ef50866110801d04313d3e26386369e7b3cf420e841f1e9d1e0616587970f011d3640f874c9fff00bc0814f618e3a1c9640f87249e2b3c4c3458f1490070a8c7b047db8fb6200c3cf4ffd898a13ca762cec51c6605fc6fc4ec582f6061c7624a19839228627fdc6810d793fe634885aa9fef1abc14485ea86570a8c1ca832a9feb18b42ca85610bdd3fce151832a9fe318dc7ea83c508213fbe26288be9fdb))) (q (q (ReplayFast.packedGroup 6 0x493e0fb9028a49b00ec3de87bb0f7e05543d2871f22360f2a925c4190bea11127e6c08509aa0c8c7e651ab884246aa924c1ad212a16f2923c4190885479e8f39200a153016c7b887a5215202828ccc58304d60c5c1fe877d0ea23e3c0ae800f23314916154831506e5490e01d83c8a48300fc1e451ab8f4a3dc402d91ab013e120c8e0523f80aa0f5291ec17300e941967bd917a8fbb13b483287dca4770f043f1431185de0c42238c10f0fbd04be270864308e1049e09782c5024d48e633c86a2a46f0bc433650cd80d2433233ac03d011619d440b523585c60932919c9a90e4548c635085cca45f17c4901522d898a10bc28c522b84d20232914c04f08361c8c3938f710e3e028404f8071241a042c1c2822505f223f2913c17b13514896027841b029305240374113822612ba029c05310c5488e017801d02053ffe0258fff043d48860498278a43f17c4222521d88a211b290dc7c10881425e39290968e8f106c3a352198f7a110290bc747011540961e090248947013c20d900b094648327e6cfcd02dd485600b90d28ee31dc41585213899645f2908c04b020647d6017821c99b310848d54cc98836110263dc4cb20892ece0df900a975706040454ba58366040257bc63d0cd9196e32d82fd02161cea1a4c34d06a60d045f1433d86920cdc579833315ed0cde1a48337067a2eaa5d0cc7b174a15b45d04ba9818600f48fa815c86932bd45d483491765331e6648cd9037e331a5dcc1ad06e12ec69088bc117620ccc5dc5211a4222ecc19f8baaa4230ce41a58ba8a41f140c3e7520d807601ba905c03f0119482620d80a08e5f013c39780a0a40f06b427c520593521eec22149a99ede3dc421289a8a4071c943de8442a40315141e551ff8c0a459a51cc2fd01ca28e28fec74b02b147ee027805b1af90c6601f8318a3f3045c01a51f78aae0f9a8fac7510e5202428f9c40b080247c633386650bdd0276027809c8c3f1c5c30f51ef8a021f7a8f6c7130fcd47ae0218047017d029602d84210149308e1ab833d184547a620d8442a3cf215c22151e580820f228f1c4430082464a8f0cb13163e0cfc5a751df881618142db4c7b8af215bc63d51dd807e1e6c1e451db883639228ecc40b0802475e33386650bc947560278070a3a7013c8b451d1809603f28e7c3bd0302227a64fcea70e1637b2618cdcd0e16391a609cc9f18620cfc60951cda176472e7b68088a223012c08080ff0542444263ac05f00fd2e7e5cf8c7518e615dc63e4c758aea15e463a4b9f97462e942b98b9ea3931c8c04651c789320f6c25c51c5885a182422748a58b0210643bd459b914a166c3bd4795809e1e528e1c1b9090614428e0c1b90a3546fe0d283b503e546f60c191971f2613aa8ddc7bd2373055484151b7897a105c3bf51b5893a0f8a8d9c7270f3a0f248d8c46309f146be02d83d4a3371c947b8919b011546b6350850e9f3306547cc51ab80b60f4a8d4c4d1039a146a8d3d03101d60cfc27751a58d2213ba82ec4c120b9468e3ed84eea3430f248cfc7db09d5467633a8444856b0ad407e519b8002027a8ccc58304c5465e01e81830115465602a83d2a327215c1e4519182fa463e01f808aa31b0fb403f84a507c5462e1588a250255462638a8216a30f176411e855ea30b043417781290e821d0c148891d090a1864157518389a205b211bc035132208dc1735181821604b2352c3870d4945fe00b8025043d45f60d584f2a2f7190c17a834b10e528e631e8129147219b28bcc6cb06fe0e9a8bbc5d70d7d45d61be83a6a2e723a435d517182160c42195c161065531c66388ba5174215a45cf4c71a2e215dc2b88c70a2e331ec2b58c74a2df1d743a0516d86fa3a2e36e82f70cda3a2c1d3516b9f2e3f2c3ce83f50f7e110a8b4c41b08861f1405051678b1a16ea7aec4bd1eb9444e0df84c32226027a8b2c4c5086a10424fdc13f13f5458e20c85f9088545863e28f74a2bf01548aed02f0bf245628adc4010bdd45668988816a2af0e7436051558a5617ec21f51538afe16ea8a8c2810e623dd28a7c9110a320e7435d514d83ea086a8a5c71f1f9143d687a902ca25f13148975149881616e28a3c195228b132c2795143881613ca8a0c0470362025289fc47308f242ba89ec1972059052638684408273052409c82e6a0bf10d482f5059a0b21c6a89dc17d098213aa89cc3fd1f2213a289bc18f039a40b20fac1f50e0d44d63848726a2673dcc839512da0b21eea3e2c7390f8944ae3bd87ba8e1b1c843e240c7818e1c322d4c5830b514496356851c8b5317fc02a8415102e1ef43dd87bf0ff61e9438f85a92237446c1ea481d882a44b440e50b1882a00dc89290b1225544c63d487bea257015438e87a7225544be21b851aa25b015404587230e4e1e9438f912b87aa44a62b78f7ea24f1fec2d44f6b9ed60232892c0372247205c890c67501193df63fd8f7ca23f13043bf506b83aa41aa88ec03d0119446e2b58f849faf0f047eb51198f323dc488651178b1a17aa88ac7991f91444e39c87b8a2230324173510fa0de0572850c41f2141443602d8421013d442e3d487aea21312541f14fc980760f2403784631f91438e24390e2a20f1c542595105898a06c445f5103a01e1f5a7ebc4311fad097e2c1825ea20301841e083ed0fc543fe84190fd8f323dc487dc2811ee9) (ReplayFast.packedGroup 6 0x5f40c18173007e0ef414f829d1a0e352c920846309c633243de870700b64b6496a804321a1352e14f829d0f321e7438287bf00b6416c96c92d501960fb46a592b51acd341e9688cc1030e05f40c1817319ea341c6a7813b0086032c46a4cc1830e05f40c18173007e0ef414f829d25ba1c1438d87990f7649042718cc919ea341c66080cb25bf012c7e452dd809e33046558caf196e2844662813f20b61ef40aa924108c64b6e15d8100a5a30ef496892cf231e4b0c02787230e4a33046558f6f0f7a416c9698cc5142232ba968d2d1077a227c8c792c308c61c8c7b792d325aa4b5c96cc3ed19e54b5e021813b206d4b561f68d04a5a70a7c14d9068a5a30ef402d92cf853e0a7401f9135231d271e4e385e48e230efc14f829d007e151438852cd8a6e3d5a965c29f053200f40c180ea856b3fdc15a4faf87da3eba961c03f053e0a648cb8469258549860259260a17b00fc85e9196a59317fc8f352c7857622a4962cff723a1486e20d921aa587060c7f0cfe10e4d4b06920923da47a463a95fc3bd113d005614f829d077a4afc39f8014a57f0a7c14c846901d54af602a920ca577105491f52b990ae10fa95bc193063e072c0b452b5839a13440c9816aa56712f48de52378856113a90ec8932071486e2ff8442a28b154c1408bdea26f412c3de40ed81da00d2887c73b0fd614ba86fd0470885416e20b8525088140f6248901a9f5b0f0c7d64aaf807609b486f808c94c315ac91f4a5d8362451252cc0e7155d295613a85bc94a342a438d4a35883217d42214a1d877e12f420e877a9423134489b4a03897a13ba4f1c4eb082e3e4490d416582ca416a4e0d0830251267e24884b092eb109404f4955808e0252499d0a30b71242625e90ee8bdb17fc40b45e78bda100c2f348dd862e162488748bb819605a2454c3c100d640f2435c6bf11b20e441b8478d8c920aba30dc50308e10eae07384e3243903e632b80f90605016602c8a5c858b0bf457b429588f60b0202cc2950d86016433282c513820e4437986f514b2295431d861b0756209c676866d246e0bf417d856d12ea21ac4848a51054208d409c461b881e016414a82c513821bd42db8777133e0204198834304f224ca1d5c059052a0b144e086f314b218ec20786f50b6e295451a8777133e19ec36180810d2e1a5427285a3115224cc1b48278858b0eac30d82c510d5186e51a8059052a0eac3bb899f06f20ce433d86c305ea0e9c3c787b51ece280c25389e2875701643bb899f06f20ce47458a58858b12b44f14059880a270402c8955058a0cc419c8a1080b310144e08059058a0d3c30d8932858b0a5420286fd146a270453086790d860eac16282f510d612ac2528a03143a3d9c8f7829110410eae1d58405138245e453043ab852a101437e8a3514c227041bf878d07561c4c501929b093a140450e461b8696081c4ba43ab94c210144e0837f0cf20a54361878d0f1e1c4c3da929b1ece1414198833911ba22ec4cf4059880a2704530865d052a1b0c484822505e60eac30d863b0c862964501849d0956287402c886a875710144e0890905e629841bf82950d864acc45483ab146a1e34389929b0a0a078c46e52b3880a27041798a6106fe19e414a86c306a20e943c787b50d2e139451a429580ae297414a8a610d9228d214ac40500ae29744e086e1052a2952508ca11133d4ac625580fca55f39ac0be8ddaa55b37fc955c26d1da54aa632282aca54f191415747e985ee18ec19c867b074e1fa434a52a58c7e0ab2951cec102ea3a62950c63f246d28460428a10a53f19ec3b5529d87361afa94dc6cb253319e435352978dc20eb294ac3930bd51e563ca902a8ecb1d947b7826104ba0fec007815ca52719b434b87b51025174621385d09d1718ec74550e5806e013c8728070a52314fc18c4885928e07bc4424a47948e0562947c8f502594a3618282c0a15310848544a4787e6027a4ffc65701f627da44dc89b148e139c4ff4a1187263e9a006c00d0141226e44d84e309ca284244dc89b09c222da48ac30b0de62452945c6b103ae147a944c64d14991f9639c87e4a50f205c8d587baa50b0114159824b042d45868b08816836b06d47c240c5898a10ac28f4053818a042c0ac405180a2014a941c06700694a0624a855b05cd2ece2128bb2a4ff02ec30a4f8580923e1293ec4090bdd3e1613880948b9b01547c288168a1f019c3e1850f100a0fec2e6504f885e413a2e8c5d1014149ee248922ca4f304e425b527780b640ba932c4c124c949d62048034a25744ac21f5059a0b201ba939c391086e1afa938d133141130fe36b8c3e9fd3005c7f445d18e6e20142e8526f804a3ddc1f2526d883e48fa403c5cf0eda201a1f5c42907d649ae03083e4a4d314dc2ae50f38836013c2218f858e1a01c23a9c4430e1a26c21fcc05521e63e121fbc3f700220fe493283170ea6499e7c78262a4cb0c5c0bf815ca4c7033c0e3816aa4c30aec10b525f834a0ed41ba525d849207dc10b525b9f26023a918c589246149662a585490c6d15ee33587150afa15ec121853f0431174e8ce91968a1f10cc3e187bb100a1ec4287850b0372120c05583e704f6153c2e9525783aa124405583e70a3a09ec2a7869f0ba5495629284170889494e1da86129e67106420b8f32a4a31a442c0898ca2ab1064841885722a9)) (q (ReplayFast.packedGroup 6 0x3dfa0aec2a105460dca08ac2a7054605ba088c4191d0901d608a811123a1005600a8cdb04ba01d412e815d04ce06b401f8cfc84bb00fc1de829d053e0574133808d0e461c14026872b1f1e0a6c4778ce90392423c12e8401207d057600a815d19b533f68d9808c82bb02d40ae43fd83420a5e26584f482bb0a5c1fe815c852f0a5c6924ca989aa424214bc15d0a7e00fc14b81ad1fb234cc20b83cb0f3a1efc22185f10e2345b42dd42979952057414b88ef19d2423c26a84d324b10ff629f803f07961e8c39690ba82bb444c8658075853e0a6c01f8d0d00ea33f40bd808b0e561c8c7c78f6f02ba0fec1fe40758296065426590b9030201d438850bba1760232865cd25222616fc2f8803f1a1a34b44778ce9030e2844865808aa227444c0d685bd22db102c27a51158792215e42b8446a227444c674cce9258634b2889d11311df33f44778d2ca227423c868c40b0b79432e3928d3321931ef492a50bb84d2343285cccfd211e33a2843c1cb115240a2836d19d011540d600f8033042d40ce1598218a063100c2de50238cd20464173501d835a3f62806c423203933e601f8cf9102d3fbe1e5885720b53f8613792509ae30bbc8c54d67884a444a6afc03b20d90eae32583aa8fd31b743f44349884648c219bc349066d354e030918c903f130c40f4ba982ea2ea240ec037103935461779170913718ec8b645df885e177a1fbc1731135004e00983f69a9f01045d54a8184de2a026a5c3bd210d342e02090329a0f0bc49524d05808a497267dc37f253533c621091ae996310c48fb4caf899a43224ffc1cd2069201e0bc90308ed340341e541dd886e07741cd80aa8e130d9c4ff4265880616ea00ac03f077a0a7c14e801504ca099c0468cb10e46013c3824265802a00fc1de8cb1009e1c2469d858d22ce16f42f886070a7e201a00ac01504e632bc14d829d04ca14fc67885bb22ce15fc20587691a7533c6132853f0be202f4403c03f19e23492132c03f077a0a6c14e85bd0b7e15fc2c685f11a761c2402d8d1d0502201c132854f1f1e0fac3e191631a491da667d803f0ed23e3c3ce872b247a0f32403c42705360a74140880704c91c2621382810e1133c620d8cc199f2110a00accaf19e234746868015007e33f404284cb04d242fc6604cf990ae0f2a384c29f053a1c2439980a099eb1cac2c4926699e3343401f83bd053e0a7402d87050e4648aa660c08d1a761cac2c48f8f07fb0a6c14e826904c502660cd90ca802b00fc1de829f053602640bd80151aa610940df84c302be1d44394873507fa023412990ba802b005404c817b1aa205d467481731fdd02661de829f05360a74967918f0e561c8c7c78f6f02ae057404c83fb04c932f61338cb78a7e16f2657c0151a5932ae265819509e9329e26580748e2300fc14f82991fc2463a376c3cb10ae458a00ac6ed002a1e7c39f8cab19d11bb600a87991ede1c4467e8015077a00fc14f829d0f321c1402d8d1d19ce00543d1872d231e061c1de803f053e0a743cc8705009e016c7b78711195e32f46538cb689bb13742d34015802a02f46604015998233c400a91010dda4b0c67a46ed8dda34ec21392c319f2340e2c48525077a46dc90c4cf38b8a028200ac0151a964b0c6794015807e33d46af818300b6005267dc28104c933c66928cc1028623bc66080430dda34ec01f85f9079247a423187bd0e4a463c0b9818701fe04040658d0299cf01841f683c11a0d329e0c780cb010a329c14b92b70fc53316384873299831bb469d803f077a0a7c14e8cb1009e1c243999072995711a496547e380964b1a388c17d25a51bb647792c30fc610b41de86ed259e013402d804f0e2232f41f48297197a329c6578cab07c602140658495009622a40c7813f205226d60c781cb11760e2c0f94711817a1f8a376c18725861f8c01f86ed136a0ef414f829d19e21c441e587990e0a013c05e8caa906f19542a647118a7e151467d86070b1a09cc2dc46ed8fc610b401f83bd053e0a7402d84210e221c1438487070f3220dc39987a707920f2c7ba83d509c6139c26f827b0a9e159c2b487af0afe17a42f786070c121a7c3768d70936b05cc47787e3007e0ef414f829d017a330402589b5195e013c6628705005e1c8c38d8799011a01c41e58267204533161de829f053a013c382871b222926d60658085030e05cc01f83bd053e0a5c14e88a9136a49043cc8705009e329c65b82bb256e3fdc07e49b588c626d2660c03f077a0a7c14e8cbd1a0a013c06587050e361e6496f47e3807e330496188ef1a4a33146a58d4f1a0a339c1e080610fc6050c685905b0f7a1c940aa918f079205cc0c384630202340e15d8d029a9f4b0c6a78ce89a97106c01f83bd053e0a7402d8705259e1e643dd8d4b0791353e6628d25007e4b5c508846307921e743df905b1a6533166928d4f11de4b0c6558cc5195d353e20d803f077a0a7c14e804f0e0a4b3c3cc87bb2486352e2718440998b34941de8a111a96061c967918f009e1c9466287bd20b5352e6928cc1007e0ef414f829d1a9e1c146a591c89a9f063c065804f1a9e4adc65b4d4f852e013402d804f197a329c21883e307ca12542ad90289a97106c1de829f053a1c2439980a1013e06e482284bb04a61eba683c0430276063c85c807e91df05f48c888ef25a533069688cc1030e) (q (ReplayFast.packedGroup 6 0x18c7a3538387d2113a9a3c2a1268d4e0624183d6a6ff1c4c3534ec1830e05ec76047698b0215142f98768a0fb23bc0c3907ca6db063c9b6537d8a5210fa9bdc1cd203d3dae34585af9ed616ba9bcc4250ef54dde38a821c8607195418153759f2213ba837c4c320de42b29b9c6a10ba1414e8299082a0b3013c82c45e78cca179a274c4bd09d14dc69288a34a62b0aec98a536f805e0074082536d819640a298ad31524c14dae26291aaa6d3060404850878996498c0d3804b010a132c82280cb210d4d9e23190368b571ef43fd85aaa16b14fc85a53658cc619943805363883642ea940c26d14113dae01f8f6a87c710c438186ff0ce61abc86683e325020f929b0d0cd24754d7e01f841b25914d76218847908e63f542f585e90d52155c31b535b894e1c0a2d5c5810bea16aa9acc427105b0a04416808ca6af118c8c9d19308854d5609f89849fc3061c7f05157a2ae07ca9a9c1b903e51d9618b817b0eca41f29a8c72502aa4b02736c4791cd9487615d921ca69f46346b2534d82ea022a9a5c3170ec94cc611988d080e74cc40398ef704da01cc77b870b26614d262c085f31f294cb601f9200a433065490c51a588d212f48d2531f876a064c0f951ed88f613e2894c1a709f132c60ca84cb23152f3e09f847b265926360c1868b1319036e06d806e973b107466d4b65878a07e401a4a618542040a4dcc6a723da14ba407c1431749104e136930a80e74cc4058901900e6104c20c8415082e3c2c9a68eec80e736ac8948eed00ce4d242f8803f0bf2180c7858f0d263e3c14407826700e60f2c3ce87bf20b63bfc4dc83b5240e2ee423c84730dfe1c0c7db849d196126e61348ed280e7099c9a486031e1a14fc2ba82691da601cc38e871f02aa1efc920905b08c6481c77f4073876a0ef4039811f14c2118c920889f0f321e740b98f6f0f7e07cc82d81b903923bfc758847b098626e47414a61a40e298477f8d4b1d05203e6d591291dda4d242fc8f0b0c063c3498f8f050be234dc69c803f010e02348ee88530e4e118c292871f0f3a3bfc1e592070aea159c2b98073023e2d945ce8495091a203c8e38279179d203e24684950866019c25086730cde0f947ea855b101e0b9a5cec43300ce0f9c259855b11a209e45ce4b658866019c24185030a020f9c259855b11a219cc41281cf0bc62d92894d349007e4d2c1e587990f461e94390912925754d2e02a90470ace1c6c3d292baa69300fc9a58f0b08324d229a5c43925a23bb49a58417269b4c9c782534b807e4d2622190cb0f7a1efc133872502aa1c7c04592410796118c29f82691da629847418d4b01c205d477f80731d62090c84e931aa68f0bfc1735345890212d29a1c03f25914bde01f92f6a68317e4785533f8906159c1e85097807e33e440b853f0f7a425c10d533d8846336a998c0af26614cee21b81d501554cc69988e04a6731494275d0830fb61304234817909d54cde15b8100a66302bc99853359dd2154c78053338cd2199428e53319c164cbc98484130832105420b8e0d1c063824993c067264d4cbe0588d7693831f543a489c0a65b069c07f532b8512209298fc1d5263d4b6e09f81a525b54ca6348817f09d9446e02a911a99fb33f482d53278922075428e83e70bc602aa88dc03b22354c964ca81f2a647105c25e913720b54c8689b8442a63f1ab4248851ca63b0ef4825531b83923e6298cc38d07714c5e33184b68b5b0f2c3fe85ac921316044845315805e47427c1c46708ca3e0a91ec2bb035e01240808105023e00bc039824324794c4e1c886be995f01bc038811f0486484223ac475195d2e9623d8ba4a623120c8ca530f8f3a1efc220530d8f323e5a985c5ff22d54c2601d92c8a60f1a14196530589e2127437c53038ab60f9a657c0cd195d4c060fc853c8bbf0f042ef52d1882a4b4297fc48b20bd4bf6033849107cd35c60858d70a5f714fc1e345df8bbe459297cc105005e087a06dc0db0e094bde20a92c8a5a301549268816a333130c8cc414182824b4297ac36b04394bce26088a4a1f30b7c87c52f18986237212fc76704bd4bbe0678034a5db0a84152821ca5d7105420b8eeaa5d3160c7ca52e780824b222d7c5450b5d4b9622187bd02aa010490052e38d5a1c02970c4c30186237296fc2a1054a189c31a854d04394b760218133019203fa96cc24b04920b9a96ac58319b54b4e0cc816ea5a30adc8e852cf8266032408e52cb80820f2a963c4c102fe4662961c463078d4a9628b86fca4570114125922aa53700bc10b4ba585762e92933c2891431497692e8a19071e0e7437e525d87360e3437e518d8866463252ec47b14b9494645287baa47b09c49305231819e05c2915c2b7042d4876065819923a14866265816c832f065c45d51f789ea13e423c8f4ea1b7085486d509d803642728d7c2a1054a087a7c9cf930121467e332866903aa148a8cec40b0b754636333866900ce0f9a8c5c1c902d945c68a185bca24311a48cf9082a2270244449c893079133d601f817b062e33d4048474ba1061d2c82e50efa43a420a865c03f2177448422141db8a2e12ca09ac06303b6124c0648135023942e633383e6a12316dc20584f0a07f107c8ca4cfd882a33a602a924c99b7130c3bd4a6185763ffc10c811f048601ca477c4bd0b1243ba12ec7270e3e1c8c3d2841d14c2) (ReplayFast.packedGroup 6 0x311620d92c9000245a236acc450daa31243708c8e8dab1b1c36a8c46988b322462286cb1915503e77085fd1dc9231e4638cd88f5749dc3d585f30aa6160420f85cea81b3a9c76f81bf1c8d4bd697a821aa81717741cd86baa8133d6411e863505cd501e2c08d6698af501c6508ca518ad501e36686d50d8e316aa02c3990525329637386d11949315e36686c518ad329636e8ca4a8070e6481154018d8a1b3c62753ff860e4c62833c03f20ce0f3282ec1bf20ba3db488653fd809e01c49fdc8fd2185401e39987a90e3e1cc40aa8cd92482401c86153f980d614e29fbc4cb033613ca2f0c5e1047a14e28d2c1852349036e01c80daa7eb10d42f785e90d5a18529f9c073017d4fc601f83bd09821dec3918974a7df1d543dc53ed898a4c1682f86ad260907660ec851ea77304fc4cf539782fa40aa709c037012106760ce8f848a7708e429d856096bb1bdc51442b185de03941584b1b889a16ea19ecb5d16b21b3c5a54337867a0cdc58d8b0d066a2c3a58dc34706762c6a62ece1318ba313436a8c9a98bb1b4c3758c5c9c271b9c37286cd18a137be02582bb043d37767098ddd02f237ba947c58f0a7946d625391b484bf097c39850d384da4d627f5c04521a601fa640c04504360c0496c805f25dd2e2e6348b8b0a0a32024bac17d0115045e22e811701a91db602789748eab1d543b68feaa2b3456495d528380ce10cc1f242db834e04fc16d41598e9a05627f2c04305420a9c09d93969a9b0b64166824d250532b60d490c083bf077c68b49d3810610e47f28f5a92cf0a8415389d285b711ec08041df854634dc0ef89670be20a84659803b1a9a4a0c66686031a8a32b49418ccd19a60b6c67591dd1a96118c8488d2e9a9b0b64166824c85b70a94150826704d2087c687804b27da0b6a656c53f07961e8c396808d04ce09a468783b506d9259e0ef8d3712ce32b2669c2a50542012c10e496792ce0b64166824d087a4a0c05f496785b20b34126843d054a0a8c15080af0096085c10e896704e616d41f88c01184231fc19f8cd3212e3532656c1df1a6e0b64166824d195a4a0e15282a1009209d410b4cad999a4a0c65682d9059a09341508d3d08321bb485d853f04ce0862941ccad199a33ac9418d4b19ba34bc9b1826704d24fb4687528388720a8c6758d4b1a5e32c467f8175011619d43928d1f0f7a110c99384171a69331e13993ec995b00ec0208cac92cf020c15282a707824a0a0efc04503bd04560ca8114913f16348b241df83be02c466e485b85de4a3a0efc0b705420a9c0ef813b01fa29840b98463077a227c66641df9a6e077c05b827327da333416dcceb1a9634ba0efc0b703be3334675804105b6060468742db8632022c39187250f4a1ef48f493b91a3d077e04b82d7016e0ef416d82a120a2021467583ed2202051c4b381df10b6039446680df113e331a9f6c2a3054206b41b952b38a4a4aca9f5c27306d91b0636086f8a7d315842f751b3807e0c64046817323654f9e1a5833917dd4f963de85eca7c709b49f0c0370bfe42ea8cdc7bd23361eea9efc7bb24954f761349358a7b709a442953d98d5a1bfa90bc03d242d414615282a7078241429ebcb2b067e2c6a0a1c043028629829eac277012904562658114801f00fc134809119ea1c8c0078f6f24c941f6134907ca69300fc048872b127e4d2229cc5390abd4f4e32a8636a76b0e7450c52f388324c22878c48d27693dde97987ba8ed31da49a4800121e21fe27afcf5f24d23ddc10d53d1806e0aec02580551efe01bc121811f130b261493050a38f32428a864d1b721914f3e2319212a76b034c9da53cd8806122c8a753cb806e01bc7b0911ca7931ef43df872502aa1c7c815924301c24af289fd091227e16da9e3c53f21214f1602a902ea5a7032c96953c384d61da2288c8150a214cf62c4933ca783106420b8e389d6f05d475b53bf8cd212ca9dec6a10bf614a464b4a15942a05ec0c38e72a777132492c53ad807e1c940aa808b07960f240b993aca5f305c40b58193065118c65938b4f0d962d42314c6290c6131f623b80cd01fd098e15d826297472e8463e8c790ae22e8a86fc7310e663dc40aa871f0f76437c1e5426380964be20abc15702b6003c1fd8262a773159c6785087834e421a9dbd36b0e464b063cc92c0a76b11cc230457b8af612e29d9c1cb063e486297cc3cb079214fc23192f8a76304fc5d248bf899622fa9d7c3e9133d4eb629f846322e108ee20a8440846f08dc11d82e6a75700bc0b553a984d23b5a948c5bf233a4a4427a53a784d23b329a9c04f0f321e8c7b8872126a54e960aa93a381c20f229d0c06107da01fc52684b8a6d710ac9b5539f8b163e0a47ec2f9009e3d9404f822511f9488e065818f02dd0076017801d244607ac08243f587e60fd47f54a3d898a28f27c9c03f030e3e4c9cec68f1eb94e0620a911a99cb4e042594ce399c6339431b53598b124d627cdc4291f3523f6085838511f94e6e63486e118754a460b99290a733032c9cbc18f01f94e560a1921ca7270aec930802f1f15215e42b83caa6a7430c20d809f023e4d4a9c8c5fb248d46b621384c3037e46b27d7c0611f5d4e3e1c885ea94c30a9c5305359807e4d629c6c2a1054a085a9c5cc7b271306e4886538788c6439a9c2cf750b8e33c29c1c42927053d1e02592ed004a))))) (q (q (q (ReplayFast.packedGroup 6 0x14fc02a89b100de32bc2b5811f0e2a33924afc0571e123b94707895f0e4e1e743918421077a02247438a111d6a13043bd857f261e015c78487a500b610ac8178f0f0c0e42a24afce0f09fa257a461c1d103ae4b6227ec0571e120224743817d14223ad220ec037200633c202bd0631e06441c77d852509fa39544618eb5037e107405b80569187022474380cb00ae068c02384fd1caa418c78191071df6149420b80b71b5e013c77284410f7a1efc0aa914a883b50746d74057a0c63c0c20e8ef101123a1c6a280571a92383c461817d2499230e65b88c30f7932de8838efb20c6416c78144fd89fa32dc0588dae996f3b9401b91071df6418c7818525082e0ef4039844110a61ef41338155236e0f2c2bf8cb6a20f441c92380bd1b5d491ea018037084a107477890631e0602246a38d4324da3dc45d98eb5248e1c9c38f93fca48f022474380cb006e351402b8d490116061c923526d806e02247438d4500ae352439189750116493675a81870196491e76b87e3a56e1f8a89bd2590b79418e04491ed1d0d3f7e036843d20e93c368608f0c914b22949ef4ba5a67a1c8a2e4d0a10f7910762e48e0f01123a1c20e84bd09863c0c52e8eb4883b172470780bb174a1ef43d387311df610746d785c91fbd10762e48e0f083a46542208503015e1db472a4ba581123a1c2e48e0f008e10741df874d02aa3b940d180af1caa016c3bf80b71b5e00ec921813f08c640dc07f8eb5018206fc0af825b84b61c1a3c9d063248117260448e871dca2e94781813f0b921c8c8c79191030e3ad490e8ed68b931e4c77d80891d0e04fc5d28f031ee21e9450e85c9220f02d472a45c98afe107427d80891d0e44347ba81b9037e09ec75a89b5208a10047fd80bd1b5e48fc2a785c90bde3c3a5d2c7931df602f46d780891d0e11ec9fb8eb51dca00fc09f80b51caa2ecc3988725011a2e949d44793879e13ec0448e87027e3b943c98daf008644dc78182db08f6069c96e8c7d0932441a89bc03f01123a1c82d87bd0e4a05548c883c926ce3ad23c9c0870f263b940588daf00aa107492680891d0e1494887d1ed1e0502260448ee4a04f44c48f44f6da15a3db45d94a4789a24dea2e1c1830a4a105c90b43d3a26e17b212cd1ab0453102c854408981123bec5239402837b4f3c8f24089948e383c12c8f0301123ad40cf8296811350e46d783d31caa013c20d825900820ef46a38d430186022492185c30f321e7409081231ee21c143df8bb3013e482466481bd0452443a044d4391b5e0f4c72a80c30836291c70782591e060104231917d1e1206fc5d990590e6203843a68088948f50e46d783d31caa013c12c8f03204e3ad40618175231e1c8c7b88f6f1352291c78481b9098a407c77893b728823bea906c463228d409e12c8cab1e05170e8f2902724190f4e05a83d309fb02bc70743d39df6096478194391b5e0f4c7848417077a510c200843908664d447878ef10f4e1ef49369247232a11042e184fd0f721dec39692c0a8873beca1c8daf04b23c0c1e98f09082e01cc6a280571a92435475a914f82ea4d3418c92bf0e4a14fc23187bd088617c484850d589964c6c8a3803101a611e486a43d380e63bec02b84c5086e406c0578a8f0906383c778935100aa10543d383d2951f0f0485f8491082216448a74a59951e038452c4a8f951e0394588543984b23c0c05b8e0f28723ad41fe91471dae118c8e7544188360104a1fc08b287b50548045439816e383c05e8efb008205d40588e5501161c8c39289a90f7a3c2488091e9282a3bc2987d32d1e190966a1c82591e1211a46d7943d1df6105c292930f248550f66a594038176383a12cd40304b250ee05d8efa84b313eca1c82591b5d50e605b94039a96383a7efc0b71c1d096684187a30e421e647b78f7100820ef46a38d43015e39548ea804f2186106c904809f02420be41c282250e761d840e184c102f23f7c12c9052994b11e48734ca185123d6a4aac27712a91a760578e548d33194c24086331f450eb6119940287531a6430b869c852b0c1414a42c3875a0b0c1d447918de2502a1a9c7910f1e25e43da81271ece035c19882c086830d0419d835506a62c8a1a0c341161a0d645f9434186860d0458c4be386aa0d0c5f14c59866a0d3c1a38bf298af317462b8ca1194a3162a1bc5f10b7550d60d590c0a867019c99d52ab84d24aaa62bc69f18ad50063689400a69b00f49a64b9d877e2e72993c42f264d474e2ff91d28fd30de43f450a1877e4282a08c54928212d761858b5ca1eb032c87a42b18c960ac2878c4d321e147b60d391eca59f0174967519f886e467a6b7c1df1add495e217925687b310d41ec47e3834a1f8a110c29b0441143e211850ea49309cc924510b8b12442c9e254318e3e1e7482383caa85f19fc208542d817a3b32a15c723231d50a605d8ecca84f109476854258d521792a11c04f050248228bec4c522f949369268440a84304fca0fc047206d507620d804f225a1102a0dc5031da1506602d86ad086a041e2f585e504f6153c08354178b6e47fc29f82672365505639187270f4a1e7467885670795504e01f9122a57715bc95d541183f2155c947470d88861c348614149882a0522647c9c70515322e2f289c71ff5100e20185b69913182c2274c498e661ea4817482d84da20b2623ca111da1) (ReplayFast.packedGroup 6 0xa5c76780af1c8a106c02792c919ca3b4c23482751cee011c0d18094852f0a5c76442c3816e37fa14bc2971bfe02dc1618ecd15960a5c6ff8d9f007602bc722804f0efa45f49098ed11d4a2a3e86f8bb28efb367c14b8dff015e391402781ab0586096c765803b1d9a2b2c1de8d131a1e118c92187990f3a4d4c7b887bf03d2482404f8441088609ec2f890211da213fc294877b1dae17149ae8ed485870a5c05d8dfe852f0a5c3be82c31d911df60438d131a1e3b3405f80831d92096c9f98acb1d9647b42198e7721aa453c75242c39b3e021c05a8a8e852f02f47648ecd15961df476582c3052e39da3becec91d9a44047688acb007e02c43be8e44959b099c9d687bc959710f420c8415082e106c76a8ecb1da239141e08083113e01ca161cec9016239149a18ed3058628f4768477d85864b2476942c399fa3b2c1f6841b1a26343c0a380b723da37fc01f82c30972118c23c847307924774857879d04ce1efca1b8442858700fc73b859709b23e64361866f0ce60b045fa9007159a0ea4414893b05862b1437b877d20d22b2a5fac6c30b2e136460183a9105224ec1618bf50dee1df460090698bf23b52803c0e501be4afa7ccced70e2a180c2948bff222a03945644cfd816e37fc14b8e77013233f214bcec91a963b3c7cc817302ea0a5c7524f99a8823c3267ec0bd1d9a3a947cc8463257e05f467e4f999d4a44a4767817d1a8a3c360588e448893284476884491b3e02f496b8ecd0e3b118c781924088932844768871d1e1a10042249045200e06e43b64f0d9e1a3b54303858d0b7242a48514d119da210a41f492ad1a8e3a1c76a8ed70d7e1a842938c6e951f37fc54790631a223a92547cdff00760234133918f02e639145478ed11f321c6c3cc90c323aa0f241e5811f0486118c070853f211a39da7ccc425007602341de804f1ee22ecc3b680a11d4a06e47cc80c1049e1c12547ce450b322a3a688ce450e463dc45d98ed126d62a3e5478eca9a1b00dc7228d111a1a25d40be87230e4e26a47b8871f1da22a3c76584211efe352c9fd50638e4e1e7472290631d9e1c9c38f87231ee200dc6888d0d1a96430c8ea8e7711fa2844a135063a28e118c9204a8f885212448d48ea507d248ec01091011b3e391422780bb1bfe41a47698e87151e13147648ecf232205f4393871f20c541a68808d9f006e12448d48ea5209e48ec11f8d131a1e165c834922d0a3a146476781d703ca12ec4ba817d219a267c25b872908c619cc7c884ef0d163b5a834c5d70c1a1ac43789278a0c700dc95f90c308c6047c4cf50279ee21dec04f84bb2381400e02d902f0bf2409a787d18f04ba0c6267ec47b1d9d257e2108cd92832120c205905e8b3313149db425b9d9a367c67e881704b61c746ff8ecd082a00ec02a83bf12be3b442cc87990f461e9439090028b3317c41e483cb08c614fc90990911d4a3b4c03985991ace391267ecd9f1d9a105401d8055079e1ef43dd87bf02aa1e9438f83c9232a01bc2318483023e0fc4258471d84b633f412d8ecd082a00ec02a88171e1e39dc831871d0f4e400e8018070a0c71c940aa934d248248347524f0f84b63c3c38e81552482118c8944f0f80aa00ec0388ecd082a205c78783cb0f321e94801c56f247d3c3e02a803b00e215d440b4cfd807601543de87bf27921c940aa871f1cee02341e58071034e04fc23d82670a7e090c846425b9d9a3b3c12d8dff19fa352c73b84151da22844752939702fa3c3a12dcecd082a00ec7678055077e33f4768814904b61c743d387bd1f1b01c491f89c18ade205a12dc74d02aa0f24841846309b6138c73b81a3142204fc02380ff1d4a0304834825b0efd052620a803b00aa08ec0a487bd0f761efc0aa87a50e3e0f248ca807108ca043417c89c10909257e76691051cee257c8f2846322f9257e262841500aa0efc3cc879d0f7e02bc72291ab086a257a786d3c50f5a1ce487d80b51c8913f626584fc9e1300ec8598a08820f016c21081069e07106c3cc879d1ee21e943df8efba21a336428184408efb1634a0b45a78efa44ac3bd893f0f32169c27083c69de319fc35c4ee5898a439c27a8eb588c605cc95f4e878c164e0a72ac3bd11dd36be23491bc9a8f181c2274d43810610e47c64ce5877a490c3cc879d0f7e416c22084431da214ac76b895f19ca17fc7694ce58d5a10d4921879d0f7e110c2f887991ee216342f5827b014239124afc4430f4a3dc472280a1013e06e476a93850b8a3b2c3bd84bb203d25566078333189d1a76319862d09ad13f61e08429082102260d7895480af015ca1d8ee500ae1a7402b8089016e36ba044c0891d0e015c0d1841b0076015c9648f0c80af015c78480891a8e350c7078ee5007e257c77d90631e0613f472a8ce51de1395670790631e0613f402b8f0912be3bec77280891d0e10545088eb51a8a39540588daf20563c3e18c87230e4e1e9438f911a9a931e949884d45882a00fca1e897499cb44046d7902b19ca48a472a4ce592be3bec70790631e0613f402b8f09220236bc81587250f7a458c9938f0e996f44343e2823a92bf0224743895f221d28f623d8a3c92bf015c7848ee51c1e022474384fd12be3bc41f4813f133e118c95f495f92be395470784fd1dca00fc0448e8701161c8c39387a50e3e1e741e583c908c632dc0598dae996f)) (q (ReplayFast.packedGroup 6 0x18147e14d378bfe4ae47cb49b989c21b244dc4d3585fa18ec9494d2f9aa228944394d27861628a268fc3911ff528b62728a2d22f1345e322834b0559343e1588a250621185e30b861d08d933fe086812c88e314241c4847125321f4c4194ceb85ea1d0c3c78f6902493376328928c82c30584193411b823647e2095c10d0255333622c80f102c60352659c643055e1dd438b87cb105211b430e869698e73bc42dd4be1883610646eb47b98b12107c3dc4bdf88c64f1a5eec4bd0a4a1f725d3cf730ed9290e7b88bb28c6b42843d34077974e349c0ef8597059a0b6403b824d1486099c2ff8cb322d6345a03bcba71a4e077c2ff8d17008a165c05986350c4e15142a692df14ae0164639807713212e9e5d380bd19652e9e0598ba72706347a5d3c06d174e34dc6a68ccd17be34bc68b8d4b19d6012c5ee4bdf9a2e01b45d38d371a9a333401d80b5022a331c66e8cff1a1e1664134817b1a6a48cc0464ba797be012c6758ba7199a345c01d8be11a5e045467f817521c12f865ef804b19d62e9c6668d4b1a2d2f7e2cb806d02b92f766978d1705420a9c6a58ceb027e259c75a8102974f165c036804902bb0b64166824d25bd02e63008056816702cc13380b904d20a8c150825b06da07bc0ae40b9817202cc13382d9059a333452180b7049902e68598ccd01723532521c6350c4e0a842a68218902b00ec83987310e66055438f88150795255e21b81d514851eae1df841f22150fae4ab8a08816735bc05a80b2852700dc7b0808c816702cc5ee8d3d19ba0fac65982930f5649c466648158ad647523d5c53f10290a4e66e83eb1966013c0598d3d052634dc2c084270be22f7c05091270e610fae0598bdf01660a4c66e8d6f1a7a34dc31583eb0f56347a149c0b305b20b5c1498d6f0c4e0b34305862b14522f7c2268ba697bf34f41408cdc97bb35bc059862b059a0b6412683eb1efa3f2a5d3cbdf174e2f842da856917b93f2e16c82d7052634f466e91451a3d3df62268d6e9ec33d847bf4d6f8166349c0ef85970c1d02ce0598607216502ce69b8fcb1ade02cc2f882cd05b2093469380af19ba106c22188150f7a14fc7be4fcb817602ca6b7c0b701673f2c8598d6f0166349c66e8ccd08364d0c68b4fcb817a181c69b8ccd19662824393879d1f2e345a059c5f12146181c69b8583016632cc7e58d16a147428c859c59703be349a851c0731a2d205602492ec8a1b105c2948445102a1432848c037217541be8d8879aa0c7145c1ce81190d7a18bc24c4c8d870a042c431433d867a2cfc79a4c87a0c632342738c86a0d3144c7fd5063a0c632743668c94a0c71b1436c8c969ebb369c6bb81831b1535161368e008f3700fc3cd83cc96b70f0c27a848096b32d645a68d4516952d665ad8b5f0dbe2d6232ac215040a195415090db1eba3c3482c4b5b8dca2d6a82cc6891f59401e26892d29d9f1a047c44e0f9be238640bc8dde8f0b383c3458e0a8ebf043c28181c30ec21d7c3e88785090a187418e4c5f808a3b3a597cc5f165d3f7620d905898c305e46f64c5f98be139c2718c6c98bf31842728c5e991b32642718c8c8e1b106c3864f9980e63b827aec40f24e93c36206840700693b5626584c701a93b3e1248a149d9710948374deb9d9605f40bc8dea9d9738d40ba8ea296ab103c2de4b53881216f2578d03121a2147a4dcc6790a0a0e244dc431d87060c72577c50507124a6244ccfdd0a5d225e44b889900692bb65768af116a92bb65a98aed0ad22bba5a9c5710aee2d4a59ec3ff24f92cee59d86db16792bfe5908b5f06862bfa762c6db0d922d82599c56118e12bae5758b329b67060473f4d9d9b3a36040bd8db29d6f096c0c3817f1bd93a967628ed09cef3b5c76885291d991d9613487649c8b1b3c5b14dff969a2d3c3628b509bbb01ac218930296b71b6c5ad4d458db2351250ac1f704350aae1558ddd142a060c75b4ddd85563772416c4270b0220b2238c50908e1376633186650df1367e6cf8f151da5367e347868d1e590cf619e8d450dbe1b1c5a84d4596be1b945a74b2f965e2cdc2708b309a27147459f8ed096af19941c89346966b14fc6a28d1285572cd41558dd902fe3792155c17705552cd60c08a1495d72bac2bb8b3495e32d5c2b58af09a8b15dc2b989129a27245c538857514b5344627384e5140134362dd854c99fb09bc3488b0099cb0e2c1944b3f99ca33f459f850916a133f62828503168933965718ae10a022b9a07bcee30bea3b6a076c0f701d9311e11980a928092fd640b913119b11d1e0be8d44889312f42928dae8587177414642978b2a104212dc25b0586096ca16825b17ea3b2c14b8ecf089239148808ed10a4a1d1c76482971d9e2fd4765825b2322465c7528ce71ced2fd612d8f0d04b650b42108ec9007e2fd439187270e4a1e943ce87bd19e20f2c2b3844297eb3b2414b8ecf1a9639dc01f825b23223a9462392d70efb3c0c87b44498162096e764877d1bfe11247668d9f17ea40ac39287bd017e0a5c767825b1d96416c768932722c63b525fac77d089202fc6ff82971d9e05cc0be81831d4a39dc0e4908f117604fc26a89b5065111262248ec895971a2c7ae44499b3e1df46ff8037052e3b3c05a8e451a1a3a948319197141239dc1338acb1d9611249554acb942204fc4da8d108efb50a47648d9f0076) (q (ReplayFast.packedGroup 6 0x1e1c3b9886715664a9c1788abb15ad219e3b9852d0cf60e4437a91a700f20da406b833106ba07a434b810b0ed613ec989878d12e223a23c6c2ef254d1456444852d0f1a05341c886f5234e01e4198835d06d207a434b81f115b219ec43386f5072223a48b993130cfe13ec208876b0a2a043c56848898a5a1e340a6807906ba0da40f4816d1cd61bd41c891a700f20cc41b4852d03d20d743c6810b029a1a5c06f8c0f12e219ec3b584fb11d24c4a3c6c78d07221bd48d38079066207a40f88aa516e22e6c5c782ef01be1fd695387751f7a04a40868b9109362e223e7c3910dea469c03c833106ba0da429681e90d2e1f3a3c6c3910dea469c03c835d06d214b40f4816d03e2118c27c878d154a2e6c07084e71cfd1f3ea05867f0f9d1e360a6878d15662b6407384e71ce51e360708e6a8d2f05b41c886f503e20e84018801f01fa13d434b86bb0c422d6c3c6886911b6229c5258a0101c205346888e728f1b1e343fa4873829a23c23c6c4f5003e00c407e816d10e61e3446947f590863ecc44688b9113a0bbc6a880e5144a4a9a34bc4f5003e00c407e816d0536175c2ee86970fea21cc45788431f662234444865f045a0e0c08582ef11ea3542439c4e31cfe212607380e110a11fd634b801f006203f43fa88e710fe2124469867b16b6274c32788e28feb007c01880fd0f1a22bc44e8b5b0c9e194c45a856911551e3627a801f006203f40a68e6b0f1a21e42728eac8f1b037c4c3896d0cf62d6c4e9864f13051a5e14d88691476236c4b988a71496254c085865f045a0e0c17780df0acb3dec953452d83d201e41b4835d06620e4437a91a70d2e22642968bf1134e2e0c5908c37134a0a64177810b01be4a9c3b787751f7a0494036878d0c5a1a0433f87cf17b6155461985d722ee15947e1823f0c224cec13b80be8f9f1bd42ee931321d20a3a3c6d40b0d762f6c2eb8c330aab197c7df452d91320e4437a807906d20d7419891a704ce2a3448686390c42193c32686bd28161aec27d85c10a5a042c2aa8b0d17e62fac5f384e501c21f3c5f484a117c91556085807906d20d7437a83311a0e1e32296c64f0c9a18e45b58b7d15be2e145bf8b7b16ce0bbc27280df0a6a21cc116876f0eea1fd47de875b0fda1554093818d216214b2486c6f51a4d1e361778b1d183e037c486878c951b1bd41c88d270c72188432786bb0bae2fb45c08c2705de34ba44cc6f500f20d741c881f10d2e2b0455f91a7155a2a7c1b48a8d15861914272889915712aee3278b5c913312842538abd1576043c28180e70f9d1a5e1c886f503e201e41b4835d234e1a5c35e84fb1132341c55c48998662341c58e889902162de244cc2fd1d9e2fcc5f5863b0db6139444c866c9f7f08b4646469780f20d741c886f5234e1a5c17882fd15591a5e03c833106ba0da41c886f5234e1a5c5f58b1f16fa3efc55f4d0784e6288234bc3310d2e2c3459186db2542204c48e8d068d2f19dc8148aad158618fc36d84e50d2e209c67692a0a053274c5c28bf31f7f042c767c63f1f7d274e36d84e51a6923c6085876a80f30e4437a8981234e23c41dc80790d0219fc31081ef03e20b4c48a89d31d9e112c3094ecf882200c400f80fd16b612e4226861293a719fc34086210c5e176c3598411204a00c400f849901fa2d6c25945658bae45dc2b283c1085e104203cc3910dea469c4c081ef11e207c40f486bb0baa175c35e83b905a20b4c48a8665016646cc2da80791f5a23a49808ece80f31af44d6940b0d7616d430385d50bae02cc32c8fd92306199486089d30a2612dc90a8f5b017e01e410e802f205246de1558aec93a710d428d89d309363fac05f51b38dea46c693f8278a34f0bfc1b283b89fe3179411e85ea987b30f463f8339184122fe29d8561078a00d20cdc19b117d11de23b847f1fe12bce19f8af2978738241368f04977f2efc5e1516d896220ac25b516b8cd24c5a8a9c58d0872475c7d68f4f1a85453e15d827324bd452e26484f6a28b07540f9512d85764dbc88d4c4b9926325436e8c4aa24f0fb42ab926a9a03175c37e4a5981ae118c52c8cdd0971327e05e8d9482eb060412d817302ea326c03b80871a02449c758826d193d449e8b69248993b19a433383e0993705d40c18eac97b3326c64e86dd18a12f5607382ae97830c3418784b6977f2f545e086c5177d2f5636886cb17a92f0e5ec8bc30dba2f5a530ca611e9e13da0d7c1af1f09446e1398deea11342243cc510f8c0e16ea885c0c3098211a484187990f3e3dbc39f8f91234d42d601f85bb0b6e099c85a476b87061dac0e187630f11441e1bd8e8aa1ef454c3bf50e1897a4de286ac0012259169e1de85a6a167149425e912a9ed3160c9bc49e38076205602a92bb00e11cde29284bd13c51cce21a879904523da22e7d0730e6e20143998037009e16241408427102a50c42e750a38a4a174a5efd29104ce47745ef91b2a0931e949c04ff9a21a1f142f643a585e60e927e5c67b06393f0e2158410941b02a45064f7da3962eca7b9cbb3037e130c061815982b21cc27b4d1ab0f312d8621584cd08212d4616782dd049a3fa25a6cb5116c21b5c5a64b518da21ba45a84dd7807e375a7b0c03b2092475275ac06b0ab60f9221fcfe3087d375e85491c89adf09a485d4d4d8b0609ac7fc4a5180aa29440384d3d886a) (ReplayFast.packedGroup 6 0x1440928ae1150a461456e412580f20da437a81c11a3e144c1c886810d76175c028869703e2469c071810101ae502c27d852d05360cc41c18125152e2a2c5448a9515222114116810f0ac9049609281291606054417e82f9162e2ba4253883a82a3042c13e890082530bbc3c6876f04fa46145824125963246145a1405187221bd40f891a700f20da4071810101ae070468f84fb0a2607a4296833100a204941c1814d021614540e1861d0cf61d844bc87d1090a04a41778c0a824b1bd468f84fb0a260e448d3812516ee46145ca412587221bd468f86810d76175ca0584fb234e19ec092822b0eb210145ba41258cf6347c27d851305360bbc0a9878d07021dbc0928b971722197c116810d10c5049668f84fb0a2646144e98405172501461c886f503e2469c03c836901c6040406b81c10d021aec2eb940b1a3e13ec28981e90a5a0a6c1988267038a08bc0928aa5108e2a6c5558aa709ca0e0432f818902a2062c953876f0eea01443ad818d04aa00dc89a8a0883170bc41768aa910562a620c4d29f03161d6c3c4412581c6035c37a81c11a3e13ec289852d03e201e41988383029a049404381890eae1e0c3ae8fcb0386043c56941258a5a1bd40f880790382347c2898331024a11340a68383158e1d7c564422f83821bd468f84d10a5a08bc0a68489193e0492244c0b71b2908be03c81c10dea347c0f483691fb207c45528aab09ca08bc092844b816e369a117c44d154104961c886f503e207a40e08d1f0a261a0435d85d701c602cc33280790766502c2ed8369234e47ac05f80fd00be4b3c01782e70482341c41d40e3816619941c880790766070420086f51a3e144c34086bb0bae19fc0f4940b09f60da47ec84d10a5a07c419891a704ce17c4225871900da02dc0718125038a08bc5528aab09ca21046f586db1552122474c8e951bca504c746448981ce2a8c2538aa0845f0534420822f15a21394569422f829a0e0c08785150cf61d7c56c41c595622a7408785d4824b049411581c502ea0384117814d108237f42958df4845f2ddc5b7867b13a62dd42538b6c838b08bc0a681c516ed08be4208e750a5639c2115cb71181e0534085867c824b0a6c06f82ef024a054c1c0822b17222e6c5cb8661021a1e341168f7a8457037c8c28b95038b139473f4153a30a2da2092c2ef01be0e0c0a6810b038645bc09240e387221bd40e086810d76175ca058d1f09f6144c0f4852d053607c403c83690662469c34b87cf16062a2456d8b0b110e2c2458282ef02160e0c33d876b230a46040a980e30e821d741488863038a1224115822f198a3dd23e7c3910dea070434086bb0bae347c27d851303d214b40f8807906d2469c3e78ae5162a2a54177827d0fa51f3e296838100f20da437a81c11a3e144c1c886810d76175c34b81e9053607c419891a7045a1f3c42d8a9715162a44322810f11ee21161c886f503e201e41b491a71516070468f851305da2114543485b8aaa219c17c8ae9108b341c8b647d38e8246022aac10b05de15523e7cae1150a2b74086885a8e33112c1c880790766070437a8d1f0d021aec2eb81e92816176c20580bf04ee4fd234bc65f0cc22d0233fd0cd07cd112e37a81c11a3e144c0f8844d096e12c4202c64f1a4d0fde33082cb0fa612220e0c1c11ef21f3a0e0c6f500f20e448d3833106ba0da429681e90d2e0fdc1d981c10bb602fc2258405285e45ca308c029003203f22edc6f50722199405987f50bb649ca1fbc277017619fc30841c1863a07041c886f5234e01e4198835d06d214b40f4869702da07c405e80b724a6175c2ed84f511d200a400c80fd07ee21140a6884109ca21dc534895b045a1c6243bc5270a4a3b0a422c8e111ca211433d89d28e33053442084e514f21c6443b43f78722349c310864f0d7a0fdc28d84a1119a0534420ce7302ea37da3acca9d13a62dda2eaca9d0baa2ada33ec67b0ed5175633d8515829a1daa18ec3910dea469c03c833106ba0da429681e90d2e0ecc0f883a10a2a19f431086bd0eb20c7442088e8863b02cc33285dd0bb61fd431c867f0baa175c14d82ef111202fc7e1888510fa0c7445648898bba175c14d806d11d2221443e88ad10cf042c2aac5550e8204b23fad0d701551d6644588e88cfb0e4437a91a700f20cc41ae83690a5a07a434b85150bba175c47481e90a5a0a6c1c886f503e201e41b48331234e0e84420888b110a21f445682ef0cfa0c7233fc08111d119f6322863f16ba2d7a28ac3910dea1aec33f9313234e01e4198835d06d214b40f48697080a3f0c309427d82160e0414d875d0aaa07145a0827d0cc232320e0c3910dea469c03c83690a5a07a414d81f10382228c5498ae316261f3c08582ef160e145403680bd025a1d042aa8b490bae184a28ac07906d2070445187cf160e2d3c1c886f5234e2c4c32281f115260cc41ae852d03d21a5c14d851526261aec33f8fc30c2209dc2088437017d14561778ae30bae2d2418ec55521b1070603c81e907221bd40f883690662469c28a80d7020207045528b7117360bbc3fa41c187221bd40f891a700f20da428a810108c6035c2968331070605344338ad9181e292408588890eb21d843c3818b0382070c18e8425097a19f489c488985de25e409448678a5a05341c886f503e2469c03c83690a2a040406b83311f96)))) (q (q (ReplayFast.packedGroup 6 0x157430385d70ac2090c02b891f14f629fc36589cd122627c248fc3c1078a094417687f311ca24042ae85610c0e175c121805712e2244c48f49cf8f761e9467889778162391a48fd40117b22a0c37189d492270f041f882dd05a20b8c20383c307fe0ee40a381e903de147c27a84990966194c3ad84809203240402b48e58fe60bb4128805711ca24065338a6b0db628ea472c3c5078223942ae48f7878a0f045298fc1121523961e283c11f82175c48b891b0d8a247a3f9c3c50066007c1e087150fe63f04404821c919b27444ea86c9137d221e37186cb149d1fce128805714d61fcc53686c914751fce1288a6b05da10243f989c5025201442de47f380ae1b8c51d42ed84a2015c1e283c105da1fcc47082d1061615844e286e114d52216533857314a51fce445805685db015c12883c5078229942b082d111c2222a128c2510fe60bb4443805704a21fcc176887d119a180c2b689591db6296c1058884919b09443f982ed10fa295c204820b0b7521f643e88e514e10bb647082ed061627242b788f88fe7094402b87f305da23342b786e11235233653a86e3148122662b3856b12251fce12887f2910f15a42b38a708fe70e84443805685db0c3c470425184a20bb45a94717889a26122a3c9cd0ad2270a176c25100ae233417682511132151c4c288ac8a8f23dc12880570a8e297c3718a368a8f0bb4526863911ee226410385970a6a151c3f98717130a27d44b482eb1a2d23de2a782ed04e622643098901040e09444e689c30a6a23da480d3ff13022cf247bc59708120ffc52686390c9e151c3f9871711ee24549ff85ee91ef25944d989b7056212b442c48cd8ad228dc36d8a5e915b23dc4f2482592ee28144368a1f05de04aa176c251078220942b5857114be296c4f28715094e25dc50282ed0c8a22641f884a1095a01b450f812b10d922663038958904b00cc00f890b0ad24ddc48b46978066007c10d42518b6a226448080570d2e0944309412b81ca04aa34bc44d04fa246c48b86db120d09f62b889f084a3152c2da854f1132240446980b300ae0f1401983c3004e233459e82410cca3edc92c8697115a09f42b88251134d1a5e35a86b307860f147db8665206a02cc02b8407003e009c17f8b5703e20ee434b81ef104a1d6c427809516b6274c4e785651dba22e459d89eb89c2229a4e7cdcf1bbe386c6f8905d1c31233644c85b5206a240402b85dd119a0bfc98c835b139d2336456857114f6233453f49cf805a009c0188d1b0ca922662da805725122564303854b041a273c4c283c507863edc44c898103de0dca4e9c3c11db1273e02b898512e1269653d8a7f0d9229124cdc1a927a926161e0807d07e125c64f889f50d8a27e213ec27d129125661e08ee30aa63b62486c90d127922b6456891a921b29ec1a789cc920300cc00f918891ef15a44f848f18066007c3ac48eda512085a472c571122523862048a290c9a16da313c2cd0c4e28a2469c93d126e15c447648cd8d962732456c8f90dba245a451ca6b14f615c448d4899936627c436e89f4910f221c53a8a710dba2722445c88b148a292c36c8a409117222c53a86e514f5222e36f86db14e122264f089f50dbe27b2443c88713a21b644e648878dce1b8453d48858812443a0abc31702ad1cbe01b872e90fb15b42b7891690ef3f0447c486792ca0cfc4c7486394ae242c2bc8a5a90b7216c19a83391281216e493834313a1211e33382e105ca19944cd441da1ca10742b58318908b108401f943e907711a48f1482b82ee010488548298aa622ba14bc4370106133c14b47d58402083c01a47d3821a0bf44e7866c8f9f37d46f181791c551f2e30085fb1e151e269eb833306962c8a3b5c085099642fa3afc1930ebb07348c1475b80960aec13981a513091d6694491888eaf04fc23d81a714c11c6601d8fee8d9b43dc3de40d3854e034c92c4697838e48c233ec1f10965187620b937c8c2f3a742938e9a8bb73a8c2948e9e8bab180c02b4565993639bc746452d9fe224642f2451593c6205a252d1a31a1512262669258880b133c92c43ab875610145e686cd179111be7b68ea6880b1b4c3728bd687572f445e986cf178d016602c89eb0ae627ba164c5010e260a4494c82c923dd0e0664d8c611c0d0b1e072878c831b1b7c0c642af8c9a153213ec95d0dba2562117d22b005e0502115c63b1d1619b41648a7c80bb021402e92ee83b3134421b81d88257114409582c708dd078631d86db0cd9071617780df0c8a0d5c7ce418d89c20ea20c5c651180a193c6318c850c42062c56781c506620cfc1ab8c2516720cac5c6818d1a1d062e3288c050c9e318c64284a518de31940f08b8d0c361f5449d822b18860bac1be834b03160e9a115c64f18c6194460281e1171a321463784e1094a319431c818d241e039c0f68b3883c307840f38c4283c3193c631822b190a1944602863905d60d2c5ea81e0845712946328c6f0ca230143ba87cb075607860f08b38838b1944602864d18ee32143218acf01ca0bbc15787750e2e1f2c4148c6f09c204bc30b85450d350636085810f159e1294632418b98de1b8c642418998de310c64186e90dfa015a0a9c10d1a1d05461b18160825319345ae4125a406023a071c1ef03d22cfa028c3910dea469c03c833106d207c40f481c11a3e144c27d80e301ae) (ReplayFast.packedGroup 6 0x165c30f865b111a224444e86450cf6138434d8897104e12b43b982c71085196e272865b00a227e232dc4ad09ee39fa30fc2b100a2293a2d2c8ed06160f14019801f078208747e086150c1a02f4126823300a22cf21c1c407109d0c760f7831c86cf0f0c3278480863b053418e871506e50c760e2889481cf053453c814d06160ee42038369234e13d45248a630616094402b8d2711c2193407386df11620c7452b8d110a8a3a82073ca41114e039c51b8d110b3e3a821abc407003e00c408184f1036d0d0e1a18883068a24921a1c359068622420a6c057029a1b6c14a89bf00ae053436d8407006207b40b986cf11160e4402881e903e224c446d816b10d20d640f3899d053619ec1c18fcb10e61e1c27d865b262645dc2ee8a3b045a254a0f6c1ef114d07161c582ff06b60ee20a6c2b1052a273453f8391038a0bfc8d383b9143e0d9c45a8031080e0d6c0b789a703d2291427a88e309ca053415d8840838b260c14a89cd038a0d5c2d241c5852a27344c181c503da21d43c680df0b4b07bc45a41ed852a07c44e641e7872224120e2c295139a0ac453f8391080e00c43b78783038a21d40f381ed11c605ac45a8fcb120a269a0e2c2b114fe0f040e2810b021a238c8318a2a838b0a544e6898303de071445a42b180ae1a7c15886ce8623102420382e107164162177c57714bd0ac602b82b105de1b1c3648a4085df29d43698a4a85630ac418884ad094e21e42508a4b0e2a284c51789870a02043407282ef0f9a1f7a188c9f5056323b402b86c9146e19e402b86c90cba09443208311095a129c43484a10e2a280450d82b112e50c4602b86c913c10ac622882990a82187c158429580ae0e84188869f05290c4653e888707820c44944880911da246c535856f14e90c4602b85a5110e2a0c43b8a6b0cbe1c544c3829905d627d42538a13119a293425084ad0c4228bc43c8791021a2574188837b045a23d2466ca5f0ad6246a443c0570dc629f446688870b4a502c3108a4d11c9233653e88cd00ae1b8c1e283c1110e254c831837b143619844788715149a3f044b9864f14760a641758a01045a27842568869021a4192478c0570b4a239444348cd94fa015c37188870b4a254c46d88cd11cb239451b88ed909223c2472c90710ee15ac51d48cd86f6015c37183c507821c545268fc112e6193c51d829905d6280432f822d13c212b4434917b02163dea424c5b514411b761e283c111c9039e4b980e7140113de424896d01be218218eca0b01ce25fa128c057063a094414ac8871199094636e87150dba0a540b9801f00620944273d2b10209094618e84f712ca274436e829502e6094402b83c5078626946cf836f1f6e193c4db84e711d913de36e829502e60944203801f00622a1c54484ab09ee0414542829502e6007c54380310dba2a242558105130e284c0738e7895132a2414a8173150e007c01880fd134a0944542cee100ae1a2c14a83511d1a2a1478a4a89852a05cc543801f006203f443c898701be39e2543c7150db916962d28a750dd6292a480cf8519b91b7602b86dd063a015c4e6890113a10eee1dd83c11d4e3b7c76c8e470b06016c6b34a85852a05cc2038031150a05bc95a88d8950b3b740bc8ea691db039c746429591da0a5253ec6dd00ad20de1e2883691db0944019801f11da4ddc510c3c5055d23b65108407150d2256019801f11da087a14ac0570dba0a522d2c6e30dc2290214ac895006629f400f829525ea0c744e18a2104a2101c77085a5150a2734543ca4d0c9e13c22d2c36b13a216944934295863a29f44e1825113a23b842d28927052a273454282070aee23e2542c9c3078a00cc00f83c1043a3f04542429594fa28842038033003e13c43278295149a0872542c569138929f65108251080e0f147d184f094430c745108a7d13a128865108a7d80ae09447d84a219496015c3758a7504a228844fa4a798066007c4788715043d29a61e2854c912b0c7402b8895114e1b8c45c4a63880e193c5ad4a4980ae007c01880fd020a12ac445438d871a4e3a49ac59f1269287e00f8a1e91ab042c6874889917222d436d88a690ef0f141e08876863b09441e0831d1112503c8d888d514c602dc5244a63863a2224128827891ab0f141e0831d11121fcc2b08251281e46c453280bd1f42226443e8a570c9a349a444c31d04a223547708a210c2a02ec49488891c0129261f889ec91ab0c74128801f281e07bc49c80951c023b84444c26f1d91218e52b85a514e90d9659a8862863b094402b8407003e00c41e081ef03d207c4a07816b11aa0d9407e84f5063a159405d80b70c2a0fc4444431d880e22c445388b9063a1b2445e48d584a2007c04a88d51492220c530cd451dc1292600f80950062101c0b589a50acb159470748d5803e00c446a49a5880e13d2367c9a50d9e293c3628a4a8d9f1b3c36d8a8290e7236c453899d10e621a2512c10b0389287e0f7809493df0f141e085d91eb1221e4438a830dae292a36ec6dd14f61ba452549d3881225c613985ba923f3b8c1408e469227077c6ab49018db626fa36ec6dd0dc62912472c9e91f8223ea43bc5d70ab91fce1688f9e85db0f141e08877138909463f982ed04a2015c1e283c111ca24042ae85d71226247c2bb8a5f0d8a298a48fc9a500ad244e17683c1078a09443f988e51202)) (q (ReplayFast.packedGroup 6 0xac41d08407006202dc1da81ef03d205ac1558a6303da14147d9435b8cc61024203801f00620a843288fad0d120d6c66e81ef01fd155644a890a8a8f101c27882b1080e007c01880bb03e20ed40f781e901fe05ac1558a6310fe229c282c8bd137222e21b2c3c5078222147e083648a07113407c4501880e0ffc28c81e305f63822272c8f10aee15ac53344ab82e6099c04984ab1c5a1c2c7a644ab878212ac01f84e726c6397a255ce37188a374a1d6c2d505c20ee21d1c0f906fb0f041f8411987860f0425981f30232076c24c42c7803e00b4013803107820b6405988bf058d0dee1be837b11890a6642c89651292271446582990aa90e2643c834b10a10e1e33184090066007c0168027006216ec85582170de20d8432a42a9870e27441548964870f0e1c4c3834712810e1e1a788e086d7250c4a0892d118211c4495431185ae0c421b3c83720690bee17d8a4f0a0623aa17dc2fb11b6140446b42fb8a0a142450d42a985520d5447042af876a1c0a0c6c407031909f61d18f5483c319944908683042224920c6c65316b505461b5922081f3063413e815101f2044e378829481f309f40c68151136627844f886e905ee27d4157811303c2206c49d82fb119e45d4198834b01f225a217dc27d031a05440f282ae822727c44fa89b305ee278437489d909c22bdc40c87ed13c20f0c1e0852f09f6044a157c4b9136627d41e283c3055e0d2c19c89691326195c7db42af93e226cc4fa889b220e233c506894a82a326cc4f089f90dae015c37e8033003e009c01889f5055e0cc41a7835106960ce4494889712d2264c66e80fb13b226e40a888ce855f1b5c4fa82af106a24ec41787b50cf23d9c4ec917905ea12ac42e42af99f621cc27d8501119e23d44ee418d93c209f44d989ed0dd6015c37f827d13c226cc4f686eb00ae4d9420483c50066007c1e18027006227d43818077055e165c2db88630c9a23ec7db863705e6264c33b83391f9e1e3c3da8695031a0ea432289d909b213944b4836701f6225a157c27d13c226cc4f686eb00ae1c0c1e282af13da279417d857511f50bee4f6831d0ace27a213ec9f501ce09f437989f10c761b0c17d81f110ba23b44088783080e00cc00f8027006207a40f788cf112e05ac3e6880313250bee4fa83b501cd09f64fa80e7071223ec17d89e904fa0eb44f442fb8a8e27d407385cb13f227844ee850113ea19e407386c313e21be417d89ef03c2252c408838726fd151e4fa89f90cf2039c36189e10a8e27a42e589f10df20bec4f781e1129620441c387130d4e21cc27d88f5119d172e37b8a568a8f27d4073827d075b1bdc2b789ec871327d44fc867901ce1b0c4f08243060e151c4f680b30dee1b744f8863b071222b440887130b9621cc4a583ad119d22b647681f110b90e264f880e70d8627742808389106233b495088ad041a25a21c4c67901ce1b0c2e583892472252c46785c1188d151e4fa80e70be21be418e886313d2159c4f243898712142494c42ed939a151c4e1857705d929f633193be94f3283c5038569140925b618b8eaa8c7b4a84336863d12d929c64dd850113a9298e00f8031113a03fc1554a5b86763b4252bc3c5078224d42ae4a4984d2096a47cc9831a1e21d2478ca5b0ae2294a466c8f91236245c47882f70ad219b44858813106e247447988cd055928ae27d85050a02239c47a8a2e943f3b9c2a98ef8935f245c2b4890a934b284c2cf8a0a931b10242db82110b75262e0398e5292e701cc70049618bea383231fc03f21d90bc631f82f092a71e9491f48cd919a246a49ec87d121e29942bc8a66858f0b1c43e890e926b102400f802d004e0ffc01883c11fe222fc2f249278ada24f2490c3c507860a849e948e1924e0d2c490486791c2219a442c88514e22214532856914ad221644285670ada296a498c07301ee3b82483c2811c951d264158eaa8c3304343a087490522206c242861911d91dc6169923485e30bc43b892a0920b039c3618a45141e260c27082eb069632ca47ac3c30782046424c48f1878a18e431d86410a9a296a476c2fd0cd91f9e17e82f513991a9607386c3137e26dc27082c90fce14ba2e5c5cb0d49239647289bb14561fa44cc48e599fe216442a87e910e9238e14a83c3078204649528498852b0a5407389d08563039c1588a8290c710241e2864d041634322d0c5a1128224d449c45a190c6168c2d08a5e8a07140c51948e186960ce44b048cd91e60d2c47c489594ae15bc52942c7858e21f42bc8a648cb7131c32d42c387360b0a188c39106210b2636482c891230f0c5b047b9877e1ee2443c34f17c5220e01f83ca90e71b2457747df8862449a3e6c3451f951e362168d468f0f10c475a476f854232021f1d36507c51b4e03392568d9f1084a0c469b88464bc232dc62f2799187e01e898c8b4b01947a344e7882a40221c1c6672811003e0bd800e86d30454843435d84d233d218ec3c507823f02163c3c5078221f42b08a6681cf053438a8295029a039c16384ad13650b1e4b28859058e26dc4d984a102a626ea163c4a71365039e0a682b1080e0f0c1ff83c101ce0b7c16b8391071e0e2c18883af149e26bc475851f0ca212644c58a33067e506a073c14d06160ee400f803101ce0c741b491a709ce0da40a68a6300620d741c18331056200cc00f80270b4a) (q (ReplayFast.packedGroup 6 0x279c67541db81ce0424089829501f2128436181e303b608ac5278a4b143611c446d41db81ce0a541e283c10212044c096840701f20ffc250851903c6076c0f085610446461c17d81c10d86285c47f89b713fa253432e82f3021a34cc7d2422b81ce0a541e283c10212044c096840709e2140c07c83f107fe128428c80b30cc619bc7d681e303b607842ae85c105f619dc03686c304561a8c54184e11df908ae418883312f21fb409384690a5d078646f8a6b14da281c4dc8a3a83b7140c07c83c10212128407382950226101c27883f1081202cc331866f1f5a1a240f182fb0062009c096811f023a19dc03686730382046436180330a9e151c05881db0b7a18141b1828f04820b9c1bb8325036e035c09387410e260a443538a171466293c30d88ea83b70f0428180f907e2042425080e7052a101c08983ff0a3210240f182fb0162151c2a785f10d86183c2f7827b178612ac1b541c18e2e03e2096c0e7052a042408981190d8603e425684a1094e21e4434887b10da2194430864309c20b2433c88210a8a1a4a084c119078203e4226898507e201ec14c80e702320bb407c844d130a039c14a86fd10ee042407c8119025a126c53c412d81ce1f9c07c83c107e201b403d81db052a1bf40e081190259070607382950d860704115881906620ce41a88fbd19fe46044cc88a111ae1a0c19541db82320782084c0f907820fc403d80e7052a1bf423181db096601b408c86c305de1f9c0848819058a04b6272891682131fb47de80e7052a1b0c1e183c1025a049c084810b08d2126446d84fb0a5d0bbe07c83c107e201ec08c829990ea21b42bb884c83c3246c1778a7a82df00ec386414d888643548c9411981ce0a541e183c1029a03e40b781e10166113408c83f100f629f437e86ad0d56496430741e182de039c3818294823303e41e0844d07e201ec036898501ce0a540b7814d0066007c08c85970a9618142da81e124d2085c469867705310b1e82d8e550f750a6607382950d860f141e183c10dfa12cc0ed8fb70932228c16990f9053218ec0e088130f6a1a5442d834f131d0a6607382950d86291450789cd122e21d4486835306f60e9208cc11901f20f0422683f100f601b4073829502de053436183c30c1e20dc0f186fd096625bc43b849905320dec0848ab5058e18f447c8a0e858f039c14a86c31032206c7de893b025a0e241d341e181660f0c53e9258823303e41e0844d07e201ec0b7814d01ce0a5408c86fc82df03e40738295029a101c278853f081200cc00f83ff00620f04331866f14d212b425081e1130a05bc2f880b3022621243028fad0a32085c3cb82c701fe0ac48608cdd1f9a0bf47158de50082330217ec03f0632330495142c781ce05bc08982950cde03e453481e1130a21242508673070e068c29f8173063214020b7c0f9095a039c14a866f14d2053420384f10a7e10241e283c300621bfc4e9816f0b75078607c84ad01ce0a543378a69029a101c278853f08120f141e18031089a2c6c37f89d302df09d41088fb702de06361ab81e302e105be018801f0206101c0b78a630556191418c8dda829b0f147d180e7052a0ffc0a68c890c164d6a0a6c3c51f46165c32984630a7e039c14a86c30066007c1e183c101f212a44c283f1094e126c03686fd0e060b1c33288771f6e17c430285b51f5a085c33b86ab0f2e053407d848109b2228c0c681e1131e21544d3834f1a69063607382950d86216c1d4882712f206320e0c0e7052a1b0c31d88ed0cda0bdc42c418d91ca1f9c43a87e910b105360738371078e1e743df84431d9a0d0c42d89aa81cf07bc1e081c101ce063437b80f9089a0fc40a6849b09521bd420384f505f9153631d87d285fb101c1ff851900da1b0c01881e9076a02dc17d816b1d4a228445a884305fa186467f418d83de053407c84a9078a007c018854d031a03f44c68fa28a9b03e41b284a7029907060a681c114f60c4625380f88383053407c81c1089a261448d854d05de11344c28407078a00cc00f83c307fe0f047d185b50ca60fc41888481093648ac930821701f60ee445c80950dea07a4822851905f63a922a6c14d080e13d438480f9038211344c2891b078a11e42bb8a5f0a9a16d481a41c194ea15b453a831d0381195644e864589ee210c072888c8af321c42cf886c83b712cc0ed88f48ae70d9c1b2456d8af2246a282c2330bd10ac61588a131172138c52542b19a2227ac44e41e78be63c020e0c56d14d50536203801f006207c40f784f101fe05341da80e7142621e445c8a4b01c2138c73f414d83de101c01881e902d6007c0f880ff09e2053428283a1038203e42a382ab11123ecc42188b500ae042c37a82b1116215cc41b88aa838307bc203803103d205ac401801f03e203fc3798cdd01ce079a0a6c505080e05340e0864513a62452322c4090a0a101c0a681c10b6e07bc01881e902d6007c0f880ff09e20e8407c888b00ae0ed4108854705563ecc421810b0561151e1e080bb2029079e203803102d613c450988b91356292c4738fbb130d05360f78407006207a40b5801f03e203fc27884090b7616f437a81e70252015c0a68889142621e44d58a4b11ce03847dc450581f20f042a385050b9701ec1f845058a8e101c278801f00620f040f780ff03da0fc2158c8b51086227451c888c83db) (ReplayFast.packedGroup 6 0x4b605680f9080e12842788a1b144e28bc4fe84e103cd044e0138112805b0e8405680f901ce09441e283c3078200b403683f1089a129c256866f004e1bfc0828fb702e604ac4e9836d14d2099c049812d025e044a096c483025904be07382231c3904b605683c101f201b41f884ad094e041420383ff016a078c0c9851b01ce0eea095c3c50786039c12886ff1f6e102409585bb055229a42d08ed282570414018840701260632016c0ad01f200cc00f802d0e2e40d4424821c821303e405680e704a211341be807b094e041420484070de202cc331866f1f5a1a2438b836320690416018801f0206101c27880e70455039607c844d06fa1c5c2f8903501ca153c10d40e581f202b425380e7089a0df403d8849104a15ac535897b06963b22016c483074202b407c80e704a210241e283c3004e00b44e985b710c6193425384ad0dfe3edc072810501ce21c44bf812b141504161d0856f14d6219c12d40e5909a23cc0a988fe805b009c016810501f202b43108a6901ce007c01883c1094e12b40818825022601f46de8dbf1b6a363408489a50aa603944bd410581ce094420483ff284900b6056866301f2039c128866f14d23eb465c807d0225009e056866301ce09441e2801f005a009c01883c114ae22fc2ae82d90d5204b2056c105015a039c128870310ee1bf2082c0ad03c203e407382510d860f045338a6b138a18ec17b8703089a0fc4336806d00f620644378fbd230233fc46f88e31445037e0598702815b02b407382510812037c37a85bb0b6e0a4406f80ad01ce094437a898d0cca101c1e2801f005a009c01883c10aba22fc35482d91f5a0bb427881ef0562041474681f10591037e07c83c10536172c05680e704a20f141e080df0aba181452b40df83da04bc0f0886f12f6037c0f788ae83db0f0405681e101ce094436183c5131a18142ae8a6714d629b44378a3b0c7623b4408871310e607a446f412f815a078407382510d860f141e081ed131a18142ae82c514ce29ac4378a07147618ec4768a31025d07b60f682c5853602b40f080f901ce094436183c507820fc4036849b0df218142ae8a6714d621bc2a68a2283db007c0188103053607b41d1429b81f2039c128844d0df107b620384f103d908ae16482b11d19086e07383c11db23b6c20a89cf088502b6073829b01f211342f881e10782086c76c8edb082a45642218da10f761e9467883d51c8e000405691231c01086e07c87170066007c133822b04350a6e14d8573053607840738407078a0f047e08a65126e28ec1b28fa314d613c450385a309c23cb214dc3c307820a6c52b80e704a20f142ae86ad003e00c4013802d117e0b8c24c83651f4619f4381429b910a0a46105893c84470f040738f1d01f2090c03e8dbd00aa00dc42f8e1283c30784073829b1dc1078614881e10a9e03e411187170b6a234a111c291058a088a082c0f9003e00c408284a901f90bb620486530b6d0b2627b865485370a6c14880f901ce09442cb83c51f4600c441b801f078211341f8807b02060b2438b86c3119a15c453d89cd1306283c43a80e512090b260738251080e03e41e0844d09e20fc403d86f503d90a6e14881e1053624e4162c20b10f90a6e14881e110fa082c4934299806e294214ac0f9089a17c407383c11e3e3a4470f8f2702ea19d20f0c1e10523153c07c888509ca1c5c4d741e184ce039c12881e123fe2562115c0f90e2e0d9a111c4090b750786133854f01f2039c128840907fe0d9c38b807d0e060c1c12682330bd22562096c66f1f59046607382510d5224d2084c57910f1039e09680e700fa03e2073c0f9025a0424073829508120ffc18e8703094e12841489331044604642f484e103c10466084811914ea297c2b38a6a8447042408c8a051416159c50341e183c2039c14a812d02121c0c253840709e2090c20481190b6e0f047a98545266a23da0f0c12d0212039c14a870326620c741be84a709420a441e286ff078619bc7db843d095a101c27881190d860a6416484e1058a15e411582f511a2079c2998223144e07844d187f10cc2043414d87808593282c50385c712990a66084829914e90b160738295025a042438184a7080e13c41218409023216dc1e08f431b9600ec1fc429994d6171c4ae4291878a039c08482950dfe0f0c381866f1f6e04643618a37148226fc5258a3b1402286c4ce86410b3e197c29a8451053619ec19c90e28483149465b422b8212046407389c90b3e270a0f0c3c507860dfc1bc8a771f6e268a0edc4150476070689883d4825b039c14a810926ca04641e283c10e061bfc33781130ac2157416c86a91f59044e2aa889914ca15d4487410982120c440e080e70212044c33180b302320a54361866f1f5a19dc0ed81e1025a285c50288ff142626dc44e864105e60a42096c0e7025a076c0f08031023e007c07f829502120ac4059866301f219bc7d68677080e044c1ff84a10a3213c436182410c8608ac4dd8a3311420bd4148c3511459090654188b91456038474f422b83c2076c05981090cc6039c14a850301f20f043378fad0cee0fc403684a1025a044c361822b13aa29c4352422b85ea33fc3a0874305921ed445e83511ecd078607382950212076c15883c10a0603e41f8806d094204b436189bf1402292c50d88a70c8611441a880e108da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9c614f905a83db105497382708293052420a92e70292105498481b1016e362a0e0c597087a01cc71e414982923bfc0a481ed04e202bc7568e4d04ea012401d80c3038217c42368efd0822457c78044118b1a1ccc4994271836239fa0f6c44b029306c4138814908a23a0a0a4c0af08a209d40d883c31cd64b442f88415077e07b40a4852b03623a0402b829d22be3a12138c4111d6211c4020908308d2030c0bc882b0f321e7c7698f6f0e7e06a41388807248a03aa238c1b1016e364a208c1b1218206a405b841088db030c01d82c91e0606fc92180e11fb91146111908283db13040f6444d8f4a1c844f143c3836238f2164c05b05910ac68dd905a83630f0c52e80af089a391c2268ea7089a114476f81b1056201541df846b8b06359a228d105078511361e181b105624504133930a871317d48c941b1856206c47588ee1078602bc0d88e5100aa105401d9105151e3c12158c0b7015e01dc6c38d95036236ac02d83c3077e0ac42c18dad1ace0e246d441b1878606c486044119b16096c4158d94880f1e6484143c3880e0f0c204c0af1c8d101e20383c31db9101e1fc83c3082a0efc77085ed1ff21ef40dc85832096447c25d913d1d4d0f0e05b83f90786369c96885ff1dfd0f0e1fc843d00e60f0c20392d10bfe3942203c43d07a10ffe99b911087870fe420a805b22ba0ffc9688ce90be217fc301905b1e163c141e1805687ff10541df8dab0bfe17b42a287bd0ff605541e3858309ba412a1fcc1a321810f66961903687a3361c0398da0878b498c9b643c38d9e0f06356840b101a07a437f43a7886a0e9a1ddc4cf05ed0ea621e8931102d0e9e267859505ed0e960398f2c874737b463d8dda871310d426289f301020c442ca81b108ee450a1c3c58d0b6d0dfe6ec913e86fb163c191437b898a10dc17b437980ba0b9a1b5c65f0cc20f421b3c43523b227ca1b2c00924c90d8e21a91d71f120bda1b0c1b904f60f6200fc01f0fa9017600f805c852f007c14b435b803e3f0a11bc01f046d046e00f811a81db007c0764357803e350a1a9c01f21890d4600f876e8687007c44f432b803e436a191c01f21490c7600f89908623007c8b242fd803e3e1a17dc01f11d10bde00f84108413007c1044035803e00d217ac72527c90bce021939285db0bcc13382ec85e74eb43de88170be24a42177c7a702aa220a176c03f224617c45ef42c9a3964212162cf7714690ac687d87c514690aa64d6915a853f26a43dd429d8b1a0a720ddc41502fe016c18b829b0376090426083bf102e2fd404987bd0aa21d343bf92650b16000c7c19192853b18143674241837e090214dd05720750a56343832c8523004c96342518eaa1ee211fc6670bcd08e60bb8f7284571eec3df87a50e3e2052111c7990f461e743d287210f7e145210dc1c3097e1d843e8848483db1b3482d41e7898a417a0f0d1ff00ad070602a8415077e205c2e68cc10f7a090c29f914c831b061c80041618e4a1ef48b14153831e22ea0a8c29d053e1c12097c235123104b60df842502fa431a095c65713ed046604284d51fad044e1408f0682133b7c082c0731c9d03e645d904509aa3392073c01f072e227c46c40e5803e08e411f8034815b007c7fd942f0d79024e20a81c1102d00ce5cf8919174500c601e8175012100b66808702804f2704678401f8782007c01984070812039c12880f9015a198c0138639005a02cc38b86f11f5a1a2425384f10126288442486051ebe00c410b402d804e18e4073802d0b2e29a40728a57126a04144ac8a52820b00b42a1802681cb009c31c80f9015a00b42cb8a6901ce0944379935b0127009c0498a5f0c8e284a049c0270c861904502402d8126009c31c80ad0cc6039c204802d0b6e357408c8fac8127039c20480931e6e00b42db4093805a009c05680f901ce10241e283c10b6e3c74253855d0aa629ac3218a06805b02b4013863901f229a44e9802d094e263408281ef0255009e05680f901ce094401680270de6129c1ad81ef0209009e01389d1012602b433180f901ce094420383c507860f04253866f094213c44db89bf0dfe26ec22884e11f6e19842358f1b1ab635644c787c71f5a19ec24381190aa215744e24093815a03e40738251080e0ffc37b86f1137e274425384a109e226dc538851909c23caa016c0ad095a03e2013c0ad01f2009c17982f5005a1c5c18e84ad10c621c4436856710dd00b605680f9095a2132013c0ad0cc603e407382510812101c1e283c1004e0a843288fad005a1bc434484a709e2024c77086050aba00c601882bb06c23e1419182b1052a15944148f1a8063101c05680f90942129c25684090542198c3288fad0d12007c0188cdd01fe101c1ff851901ce058417d8ede812702b407c84ad094e1c5c00f80310b2e288434b835f19ba054407f402d804e0a8405686630ca23eb41d080e704a20f141e186ff02323edc0738ee301f202b425383c50782157401680e712b100b620384f101ce29ac5328a3b140e26842f984e106723cb44e98f12804f02b42048033003e00b401380930b76288410f409381f21c5c81a4027815a03e4013844d0e2e0df403684a1021203944814027874202b407c80270c9a29a44e984a7095a04aa013c02704ce02b407c840907fe16dc089807d095a129c99885e9020a04b40b98093025d) (ReplayFast.packedGroup 6 0x9cc2dd85f107a619d204cc09306ca0a7405c88451e160374769818102f6026206ecd39017221140b9805b03be01144078e8302ea132c9d9926325b20374301805709ee481c38e8f0481bb02e401f8415077e205c8c990970f7a03740fa40999d6202647414365812610f423b829d85da02e2049c3a31dc20e8c1b281df01723b8c76e83d91cf2024c3018057053a453c76f825b09e6061c134908081270f6473c805b012e02e420a881717ea458404987bb090609ec2a78f71221a12ac12d818704d20492255c1b9259e04ec68d921d0eb6503496c86b70a010f6605c84150306465c90b86750e4614942f882591dbd0e8e1b283a30172211477f87471a96061c75883d51d050e8e05c884507463c043a38d4b030e3acc74283d5a72a096a1d1c3a3017200fc1ea8603282a015c905829d04ce138477e43d5817221140b9803f00b610541df881722c2504c67c91930f7a093c134853f08c61c1c12d912d01ba39fa1d1c3d500ae180c1d143d5817221140c3825b04e6352c14e914f0956137474043a38172211401f8415077e205c8b0941323261eec26f82530ef50d9621e847712ee02e420a80b10746180c72680571a9638f48a7825b030e0c6495f918f0ace118c39192d71ede1e94720836507a90e8e05880b9102e139c3de81551c9a352c0c3825b1c7a04ec2aa42a99d4e487412d41b3836609cc15d837306ea0e2c197429f84e616f2115c6b3104506ee13984aa8173151c06d81bb04560a7c1548e09086a131427b80b9250d0aa606d829f0376380411585ff01b6016c20a88170f763dc4886908503724b941d1429f81b6382c15480570c060a7a154c0db1c0208ac0dd8547053a086c70491ed0a7e3c0c9658dda853f036c2a381bb1c0208ac02d8415102e2fd43dd84831ee247b48868ddb0372478c80884631c12451c120d0851bd908ae06d843d0a4606ec2a38515087a036c14f81df19a2373470083570992131c96892590c06015c10dc605070d041e359810683b7149427441bb845606ec06d8fde837706ec11580db082a0efc70385ff0bda3fe45fa916104361ef20ddc22b00b6151c06d8e0b1c0e35dc7008045028e06ec3018057053a382478185250482420c0ed8ded1bb6159c1ec41bb8a8e163406d8ccf1996016c20a844322c2024c3de87bb04f6153c0aa8f71210644346ed81b90aaa096c0dd8ded208a0aa40a9429f853e3872115c0db087a08ac291c59712e63732115c0db1c16145406d8dcd1c0e077c06d822b1bb6151c06d841519a238049688ce90be2180c82d80571c12067c09a86ad050e43ac4ca86730e0108ae06d84151c024b44841822b1a921e62115c0390a8e036c301822b00ae416c2918e088a2b14542a64555857606948e88101005e118c97d911a8aa31304994421b870a043c2c1904b223e432410d454781b638342a380b122be153606d8d768a8f036c8018dcc8a87006c8fa4535a3721e9a1ddc591077514ce2c793008a5f036c3a2452383aa449228ac0db01623732281c5f91c19140621a8523081617ba27bc78b03ce06e424188c7221913ce20a87310f4e1ef477d444d889a4902272c53f110611363cc844d0f45138625584dd9e0612fe29f8882895718142df44878a4a1de2236cea71cf2368404c8edc8823137c850440984b60f4e9d883c387fa05d473c415982b244321d2c243044d096621a82588713416c25e85c886c3030c164429f80e6375213fc3fd04b508b60be8edc8447247c05041ed8e46465a0e0c1872739067e2c68d3c8297016c7b887a501420d8488640db81b60a7c0cf90c1087a052c0e084768297036c14f814b033e43020d8c5291dbd052e05b80db053e067c26581b102963a0c7708041090a3c143be84f28297036c14f819f0092025413381b1082a08b497384111b4105261d28e6881b705240a580db0322430477f414b8296036c0f6414b9dba036e05b80db03620f4c0c890c11dc23a0c84182231b55036e20a83d3029602bc06d83c325ce391a06dc5ed0f7e1c7c3de85ff036210541df805b22d22fd4330822d25ce368468a8039082201bc06d824f01b21c1a116c5ff1b164b4473c40db8072016c20a83bf0886458404985cd0e1a1eec3df827f045a091c0908f710e3e1cec04f876103861cdc859825701b507060d8841508124b9c0e0429f87120a7c0d884151cd64b9c75343a98e364af21c4c29f1d6250d40a4429f890e0a7c0a480b708da165c20a843d07a200e425583a9098604248be80af08c6391c1c48e528753165c21e83bf07524dc44c543a98b2e0efc7238ee324a20ea2255c43d090e0524236859700ee0204255810922fa02bc18883a719c212b62c98e6c895705240da829f04b605dc2368415077e4662243c487053e030c0a481ab08da01240da809504b61214133817705924c2c76f44a98b2647da243c29f016e11b420a92e71b410a7e0a4846d03620a7c7fc81bf1d0212160d58fd888db05240d580b7036243040578dab1d063b84728846d1e0a45f4231822323c911de7cc8e5088a305dc34d4411807216a20a4c1491dba0f4e0a484111d4e13041e9441182923a9c02484110292030c4cd80b704b6368401c845124c90f4e20a83bf07a63b82238c5ff2681114602a84150e9e1d4438f87a90f823e32225c56f088510460d881491cf10a7e0d880af1c79)) (q (ReplayFast.packedGroup 6 0xbf42628ecd1d5646ac0bd942a80ab002c6d28edb079e0fc405c91ed1cfa038413391ff00aa353c8c780dd1d99015601b80550e561c9c387871f0f3a3dfc95e92411106047c23190470ad615ea070c05524160a4c8ee93cb0e46118c08f80e10f4a12c418c84830ad60f5a1eac31717510f461398365005e37ba1e1c1c902a50d8e5088eaa85db075c3fb429b874e0d8a12ec5271c6102e600580b91de5067e0709240821f06fc14d40b98172002c76d810f1b4a00ec0cf83f901b610740b981871d9a09cc1ea419f80163b6c1e18e7d05da0124860899b03221d24766410f80163b6c6928d290172016c210819f016e036c01f825d1d9a061c863918f257e0c6439184630a823dc43d28cd9021e4b5c7559085273e4fc212ec03f001609cc0d2813b04c648743d18eab0e5a46420cfc3c3016e0bb205cc0b90016101c766818707a201dc1e78d2b1db6392c01f918f257e0c64391872708c614fc3d2871f01620fc46d2805504ba3dfc95e8caf1dea15ac08f82b7026a0f5c8758483033e1c5425a440787a202e40058edb1c9600fc0058273016236940d283d5a7a21c843d1826287a70fc457c43d181720f0e00583a39cfa352c76d436b827e1552176c0b901b60bb47008d770c0e10b42c690a90f3200ec1e582f58a7e16da177c0cd0196135a176c0bd01b50aa68548406853b323c2f4425388ae116c257423b806a078622f80d4829f11a48d1908281b7002c70240d986ae0a5c24440b9801602e472580bb1b9902e605a80b8818f0b7448c89c68173002c037c0af1c09009e6ca817d1b39002e01382f50015009e05c80db2502002e00580db00de009c770406f8172015420a823a804f009c05c80db1412099c03784150886002c06d915f0c060784771406f81722824815803700aa10541df87bd0f761efc7b887a502a21c7c7ba910d06d646544d8806f044a042c1c282f904a6093c3bf870508a6053c06c80c6804f02e406d8055082a009c11dc7230e4e1c943d2871f0f7a48fc22589b0829310e46458356827b1644736402781b602e4815800b004e04f4723825b02f6060475387c91cf104f606d80b91412099c81581730016009c20a813d0e3e1efc22185f10e223b8209ec0db01722824133902b02e6002c01393d1078503761fe8174801702e420a934301ba025c005852e81bb02e401382ed087a11da06dc4090172036c0058415268636aa06dc29d004f036c06e813d1dba02e420a92d119d2009c7bf8f610e36159c4a940278172009c2ba82ee827b03741e9813d017204c406e83d3027a139206ec0dd01b6002c6d080b9108a061c6a5800b1b1612ac12d413d847602e41d1844d25a1036e09e8edd0172036c1ae80b9103a102409ec0b90552104c154813d01b602e421e83d10292061c76943d181720f4496885f109c2096c726818102f639fc756908f2292099c85843d186ba02e2154c13d01b602e4005835d1b4d04f615480b9231e105439187a506324afc23184e7001610f409f83cf07e24cfc25840dd8016369a06dc0b901b63b7406e81831cf204c609f822c81bb02e420880db81b6165c00580b9087a01cc1e88e4d1a960e8c2558e3c81b70f5426e84e51dba05cc0ef800b0172036c20a817d026200dc09e80dd1e622984243413d81721054139914f27a21c7c3df84410a56137c75f41318096362465d8d970106072484780cb243a100495b8131027a08de11b87f489cb3b7405c81831cf113761ea8173001602e421e803f09ba12ac0a4827304c61e8c39093d11b4d12ae05c803f02e6002c20a817d0956099c13187a30e424f446ca84df827e487226ec3d5087a13740a4827309be4b442f885bf09c3139405c44df8016036c7ae44dd8172002c6a58d8b25a208ec226c4e3089908ee20a8ce9047512ae8ee84e310a50f561ea80b908232074204c00b1b410f5605c92bf08c64b6c154c00b0552369c1e9c81d01710e8e05c918f0e461c9c38f904906310aa605c8d4b231e1c8c393871f0632002c8248d8a845b061c0be82a88017024c1d18415017201b400580d7045a096c0c3817b268611b2116c093001602e420a83a3027648749a18ea7101e08b21d1c00b082a02e49a185ff01b635140924365857606948e84093801602e40498e79007a02e406d84150bfe351485d409380164bdc05c400b8016024c21e900308ed01ee1e9836502e610f400580930b82183c02280b9082a0f3c2a985f922ba000485d82671ebe31e403e807b262a4aaa005c00b04b6024c05c84150bf245740008d6e80170f64407800a86bb061c12d400b87b202e41b2800b1dba05f40c383d51d4d002e05c803f02e60f6404984150bf245743769193001614fc23183a3225a4b5c12d835d1d5909fe0c0827f02e90f661e980b906ca0f640c0829d08110f661e9829d1cf10f4e1b2809307a602e48018183016239321e9c3650126400c1e980b11c7d0f4e73c83a3882a458c3de85f922ba0004208919286cb024c05c915d22c6000480241f5969a2c9a06ec18302fa3a3c5088ebc813339346a58e3c8127026477080990126077c02280b91dc6346c0588e4701ba39e40d3813b18fa4ec412d826903ea180c02b821b277613d20fac0b9082a205c09287bb02f63dc49c58ea681bb02e42c6803d01ba096c0c08675011617c4391872504b213cc76f40dd8172) (ReplayFast.packedGroup 6 0x16421880bf00ce41ec99885dd0bb209ec3028fa1031e4bf402b83350aba12aa2e6c075009616340a180590166087490a81f71fee15f490845c98862175c83483e68afb10c405f907b0bb215a228bc4310bae145a03ac04b00ea29cc30d407580ea1634025814300b218140598619043a3e8405f8575816628641438ff703e501d603a81d3017d01d603a858d0096050c02c860501660d2c7d383ab043a3e842038a4d027e11f40804407816601d41a586050862165c31d80bf0106075405681f5866a07d42dc85291d4907d62e481f4875700bc927434b8096021406588a926d90cd65ec940119321b2c62642f18cd242e2150c3551dad07d60fa8ecc828710c48c6884681eb1754204405981ea16342be80f500c20cd403e8ff50696115424e82a101e2163421881430732063c167864123ae0b5c06b94112202148c23e86370d6a17ac13d839300b2101c10482f11716300452d8c2085e32ebc5e883ab05e10d2e07a833500fa10c40a182cf0c8204ec16b8fff04ce0d2a203c5d518ba101c766434b80c23fd4218858d2202148c25c8a4d0c4215bc1a541b18362015a1a5c34b187a040c2ea850584ba139e2738eda86973b347688ed70baa14a49cd8c7e8287012c218858d23ae03d403083350492092c03e8ff5092a0b9c8288143093a016219acfaf01e9040e08189551859040e081834b067e3062081cbeb06722fda07ac4310b1a173432182a1086216348eb864702060adc07780f5219a10c42c691d7017e0cce19a907a8207190c218858d009604fc282810311a218e490841038096190c150818f1f4e04fc323810301e20cca282c2d103ee141410e433b80d24182199c4310b1a475c05f81ef0106019c83d803504f615a42f1833b03f60cca19dc06706260cd683090ea866712ac380825b0666175419a8bf90676306a199c5d5175e2edc1998bbc8ad3019c2ba92828207012c150818f0c8604fc081921100460324066858d086214141839411017e41ec25985690bca471c4eb899e8ad309ec7d387030bc615a425544079d863ca42038e308ad3096c2ea85691825190e16c8642868f3fc414585ea866b0d1c19a8bee8c8f078c1504645a38e12ca2b4c56927ce30541998c348ad331542b48c528c870b341268cd28c73234490a91b48bdb096c0bd81871d7512ae2048ecc854312ac2c6857d0542163421885cd8732499c05f42a189561634150857d8afa3eba2dcc0db1d9915f610385b8854312ac15b82a1017e156e218858d23ae073c06482e721d6156c2f441cf8106012c45481cf0af914163b88505049912ae02594110b9a0b5c25545cd886216348eb81410c721dc42f68ecd0096165c4b3813f2732474408080db004646d47d385cd0b9118e6025861a8283012c0a08249049604cc17382a71f1504ce03081328283012c976821d005e07dc07e8141219d17b602594110b2e077c2f684ab8c7204ec8e8802f019a087403e84aa8c830ec498c8391222d12ae09d84ab020118f662b863b9dae167c2e444ab8b1a10c41cc82cf05be475c255847d0c6e3e0435a93190bd518e616782dd0096093430dd35504390e661ce83990bd5186601781f7258917b62cb81df086216348eb804b027e4e648e881011f4e008c01780c9043a4b642e685cb8b9607ca2f3c59f1dad172e21891b50b9517368eb8ca3076e2654282cf630a09172e2cb80bf03d2075438185cb1d4a096c2cf85290baa312a2cfc5cd0b3e38d22e6c18702f63b1a2e5c70316b23b5c2e4c789162e2c3c58c87e9161904ce0648495026601d408e45c79c623d2c74e90bd1e5116a62d48e2b030a378a2d4c18703023a6206dcec101b638aa12ece2b04ba38b22d1c34116022bcc57a45a183c641822cfc17f1bf9162e58f8afb066a2c9a0faced11dae14a40fa457d809622a417390cd092a3fdc08e43a187422ec44438bfb067630722bdc57b06323cd479785c31d2515ee71d8e211c6a1c646c243558af60d546078347189d0d561aa834f17ed15ee5d68bcb06962eea2bccb1106aa2cda1d0c3a118b22ec22bbd023219a3fd22bac49b07cd15ce343832883b7076c82d457183c614722b7c9ad252a0ca22b6c1d70d6e14722b3c6e306723b5a2aec5290a563bf22aac33704b5154e65490be856b069415a454d80ce424a2a3c03b21bd14be027809f0372408228bc51707cd148e24a84aa8a2b120c2854501837e1494a0e44f787da3fd2279c3ed24d513a60bd9233231d139e02b8ef31f263bd2252c4690949139601f841b0baa12bc65e8cc089c312f46d7443f830610fa26ec17d2466464225ac18720d912be01f85d526c512ae2188c9d0f0e18144ca83e28913153c2be44879d2e11247a444538136015a226c525097a3f8c92a444b9dd64acc73d427182fa09c221fc527097a44820edc7bd0fb2076a209c4bd030a10fa208c4c323f9102676d8e051d56101e01f876487af09cc81943d589960d5a1e7ce411c9a38f4415825a8173130c1ea405580aa43040d580b885fb04fc1e840db82fe37d202ac05501b50a4e0ba817b1ce1038601e936881bb0d5c264821b0c0a15242a5915280ab002c76d800b00aa02e40588e4b00b6037477a80771a5602c4725858d01c2463c9058173212a0a7c9d340e18e461c9c7b8879d210a49049068eaa81bb002c02a80b11c9602e42c68435203a))) (q (q (ReplayFast.packedGroup 6 0xe3c20440e39cee194a054c01b25350166054801d0a9602fc041806701ea071402c80e319ba0b04181832b05a6045c06a84590965038e07a801d015202fc0e280590556163421884ab01fe10c42c691d70a9646742d180e31dae349c5ac40e383d2286414380670862202c4ca8ed1092a0f9c2f180e281ff03d400e80a9017e071402c858d086212ac2aa4059886216348eb854b282232a40e4918b24c605ac4d68059003600bc10b8cdd13ee03fa10bc217061e0c1c07fcc570df6015a07ac58d017e191c03380a90862475c02589670ab604fc16982b7273204041d584ab042e0c1c19b85cb1d9902a62c68431282200742a591d70b2e14fc133825d061212ac1098211040602fc04180670c8e0d5c06c803508be135c34085eb015203d408b80d505a603fc51483b90c7903fe155853f0dfe038c6898edf0c7e37e4719882b1bcd03d605f858d086200741ab82030106084c033803508be50442a591d70b2e14fc133825d0612036426b86810bd602a413d85e51fe2191c25582110416156c09f83ff08c646d418983b704b60cfc1ed832716b216e4752855d01fe03d41a28c94864f179c071833d0a1a38ea192c6c5192d0c26042855284bb077c4898cd71e12330a10fc5a91d9901662b78683064a3fc4314401d80b200740a381fd816602fc00f81e5231a07f200ec059028e163421891d7003a016405f801f038a07940feca19050e04e20e2c59703be244c66b8cf71a9635b20b1cedd030e380208cc4e71c09033e22d84570965016600e84310232018417883870c0a01640db81ef03c6097403e926b0bb2175c0678af102c6059e02b825b0c360d520b1c085008a07f41a8803502c60e7a02cc119003a01640b3825d00c2011410381fd00fa2d547fa81170069059e00e805919ba0e1c30284310b1a059c0f4812b05fe27dc0e283b9263218948c182df072205b632285ee82cf007402c8cdd070e181421881190c92081c03e926b0bae015c5df816704b60d641a68c4082cf059c12d834f16be1b445b14167965a2cac3628b2880b30e1c302811900c200740b382ab00b207a4324807d1302258c7fa811700ae05b41048af10b4639dc598416d909622da02cc01d02ce0aac08c83870c0a02cc218806105e20974125807d049249ac7fa85d90bae016424a92d9073e0cb43108a4d003a3fd408b82ab00ae0c241048bbf0af2096a02cc3270aee01640eb8ed71cee18c20b3c11901620e1c30280b308620184178825d049601f4124926b0bb2175c10f816719460e2c0b6918321a2099c02b86551cee141432bc52b0a5238cc73384af1e550cfe19f8c2317ca0d14601465597fe2e245988c6d144a2b2210fc1cb0aed059e02280cf21a24eac10f40cf810a02cc218806105e2082485f8167019e0e7c96c46538206096a326c6e50dd6316a324c11904bb0114030825c8c8f10c41cc9266895726b494a8fa684bb0fb403f4119817e0e1c3028067003a10c408c8cdd0c8612ac83d85d90bba4bf402b825d0669190e17f81e926322862255c01d19ba02fc1c3860503e607540e981c90556015c25586bd0c86188483f44ab895618c2321c5d715d9046605f838701664634033801d282210c432181b720f6176494183e70ad212842468659023218da12ec55d1db63bcc12e8d4b0c2d190e05f83870c0a02cc8c6801d282210c432081e91f4228642ec93190ad20c2c1ab8659195246da320c1f303920aac193805904b518ee625863b19321b9c627463b8dc21b7c36c8c4c8b9b2b6446a8b9a8b171b1c36f8c508a2314442c58c0f0dd62fea2c5c6c70dbe3042288cc1516e6301c60b89b9181914265628b8711aa30e2223cc03180a2db45ff89b917f90cfe59b8b1d067e2c42199c1df1226342467b8ecd105635b202cc789161a2c6419c8b0e803b04fc00e401f817e0794933401d80b2181400e82b7057e012c00f80ef01f64e840e7c1e3016610c405f8067231a0cca00fc01f028316342de40db8862175c279401f803e036c00e40ff985e2df42848c2881b7081c7d7401f817e46340338083003a0adc02c80b30096007c07988a92656073a00fc059003a007c868908f0b1a46343028715056e0afc05985f10096504407f84b3211a0324066848314e63e8487586371f4e07cca19868903721a7c0a08e77071e036c57f80570dd21b6c595438f8aba015a0a0c38f0b1616e40a08ea4871f3b347688141888e105c288401fa31a019c04186050e2a0adc15f80b3282210c42c6801f06ae032406680f321d618dc25994330d02471c2f7407597962eb419f8bb4803b0e3c0a0807505be012c00e813b2732018402c8605086201f40f781e324d617642eb839f052a0cb428f8621149a4e8466685cd054218e602b861b8aba3bcc2938ef485430cd415045cd8412168618480568a1b00fc889438f8096007409d93990b1a184402c91d1005e087c81282950976099c0808463028201d405880610c0a17c406b84310b2e01f49358ff50bb2175c241849d03ea0e3c286457d895637fa286c06d220215f42dc8ea50bce143475b940d23ba381a2bec05709562b8c5898a93168e19246b844ab9d8a39145af41f58c760e7c0eb81f482833ebc00e4075803a16340a18059016605047d792d9019204ec03085a0803b12ac539921500b2012c03a821d0afa0072255c5cd00ea) (ReplayFast.packedGroup 6 0x3fd427885d7093a168208bc54b01b600642188061008a051c9d091b508a5036e00c843100c20bc400e858d204a132426392590b7a1dac10b820900fa3fd48f6811680eb0e341a34019803a00640a182cf05ae0b7c0a082750ed6163406d941100ea18942db91ed23ee03540e74143803216340a180b30b6d050e00e801902821dac2c6827501b65044218807508f216dc8f691f70286433405f907b039e176408b867e828719c415c865880eb036ca08807481b70b840dd40198a9614fc00e94110b1a165c00c826704ea09740a180759e9e00ae1ab80be803301d406d801d05c250442a582d71e9e42fc0158019059e1d5c53990aa81b7036c0ddc4310b1a0b948c6828b23e1036e00e80770a9650447a7909506ae06ac05f4075803a331c0da854b282206b427a8f4f231a02fa00ec0db2202007406d8075008a09cc8d78c5f08620a9c12581bb075e0a9213ec2bd0cb106ee00e8075037618e403a801d0376015c06d801d04e601d421882a704fa01f493585bf0bae0cd213ec0db054e092c0228431003a09cc03a91af18be06ec198871507da0a941bb863918ce2ffc61d82eb04fa2f12153c0db042f01140a2c06107da3f1203ac01d0862036c0a2807508620ebc14380b3042e0924152c06105e20fb400f4217875e0114139938d07da085a143c27322cd085e218806105e21e1c09b807e80eb007413991ff01b6152c2188145145209cc0a3821700e90516022824b1aa6092c15983b3028a0c4a0e2cc93064a325206dc01d04e616342de801d195a007406d858d038a0a9c152814305460bb414342a5886216348eb82a4854f0b54152c0d9017d0a8e266840485430c1c1eb428788624334248851b0a2e1462126c6df0c9903be2188787193a007a06dc01d195a00740e280db04e6459c05f918d08620ebc1d981e91432176487584950cfd036e00e82730b1a16f400e8cad003a09cc12680ef23fe14fc10b80da849b0074139858d010a067485f814309a6135489b81c584e60a9416682d9038a093493040ef803a09cc2c680ef0b7908ee70283a31de503be00e827323fe459c10290bf0a96085407780ed045f1c54514836d059e1a1c1974217857606941ba4215995a02fa102c01900561d6404d41fd8e2a293410c41f583ea1f3c0ba86171d3107d60fa852b0a5221044ed85da83eb37ac0fa416b839205aa0facdfd02ea39d20e7c1eb039d07865398771049a3d8c11985ee81eb09cc1b688d900ae03b630d833481b7085c2b28deb108237f485e8e74819f1bec62b821680b3144436a864b055a24743c787751f7a173402c92970b1501665cc8d5115a9007e866910905cd007600e8081217e43042c6859701b606440d1833302860164266801e80b3036c0f086050b1a007413a8081217e43040c882950346050c2cb833303d607bc07a81f5217e0a54067905524b212cc34083dd092a016407640f5803a09d404090bf2182064414a81a303de03d40faccdd01fd03d63c380db03c218142c6801d04ea020485f90c103220a540f581a3015e07bc2a5843101fe0b0416982cf00b20a2c7fd80f50bdd07862c6801d026709d42dd4129882e013c2a38bb281df17749da8ffa81b700742c68a5480eb01841f684b91fea115482a40598656078485f401f874e496200ec01f028e016400f8061008a00742a583ed1fea123482a80770a464e8202cc01f003a036c02c801f008a00742a59411025218142da81ef01de02c44b1910104b60d042d180750b72195c2cf412980b210c400f806105e216341c681f103de04cc8e88faf054e4b6202cc059003e007406dc20d1f5d016600f8045003a152ca08858d00b204a430280ef03ea036c1d089ad052a168481241f5a5123eba06dc0db0542440473b412980b204a40c784310b1a12ac07f416d80ee496202cc01f00b20072094c01f003a152c09486050b6a08bc51481330862018417880b3045e34141739411061218142cb813b0c22036c85f83ed052a49ac2ec81f48253007400f859700b2341411781290546077c19b8ecc825304cc218806105e216341738399027607ca077c43100c20bc40429051061101661058fae803f00742a594110b1a0164059801f02860c240db82ab01de27dc30281292822152c05983090b6a02fc0f4806706ae036465085c91f4e168c76b8e771bfd03be00f801d0a9603bc1608205042a0b4c05f808300ce08ec1ab40ef803e016405f81fd0c81007e02c8605003e00742da81ef1f4202fc0f886430152474200fc01d00b2007c2da8605016610c405f818f00ce463483d835701b20a542ec85dd25060f9c250849521d60adc076c3a11cee0a8200fc01d00b2181405984310b1a02fc0418067231a0d5c06c801f005e033406482ef0d0203bc15b871501da03cc875816c81df007402c80b3017e0d5c00f94110a96463418482950b6a18140548a732512101c2ba401f817e4634033808300960cac78691d1003e186202cc05903de03ba10bc57b0b8d03d61ef84b681df007421894110b1a475c07781c50a96016418481b681df02fc033808300b2007407a80ef065503d62c6843100b2063c25580f501ff0e8412d40f580b207bc02c9411003a152c218858d23ae165c29f826704ba0c2425581b70426084410180bf0106019c83d835701b200d413d82ef0d021bfc071c0e30206)) (q (ReplayFast.packedGroup 6 0x80c2d2803284071adc1cf4033836e00cc1558b1d166e0ce459240e580f200ac0ea80d901a603741ab84cd06a609cc14b832d0b1a295404183430032485499d8fa92666096c980833f0c6e07ac0db92110c9e31c206ec01904323fa438a8133267503662c685b701a700ac03c80cd81060d0c00c80550a7e03342f880d9197e35546b1934f1ad600ec2958856819b01e42c68549010600ac2a5829a80f3163403c8a55017d01e601584350b1a02fc04082f7108e0a8a019ce111e2e3c446a58e88805701e4302858d0b6e01e415b82750a9200ac02a80190a7e09cc3028dd903de47dc15082a6805701e43029365056e080c29f802b008a09cc13a801900aa00cc9ad87030dfe128433986af0d52017c92c80dd08be034c06684f105560a9a06ecf0d08c100ce15b80790c0a4d94139825b0416084401580450dfe1abc4d6833f03d60932015c2b700f218142c6802b041616da015c0790c0a16342db802b00320adc13a80790c0a16342a4854b04260fc405f8083087203741ab91d70a5a1a0465484d708be1bcc5d180e5006500ae03c821b056e09d405f8439056e09d401580790c0a4d9400c858d0a5a1aa492c82b70426080c13a845f017e3c340328919014e17a215bd1ff00f10ab6247811c854f380c18c8ed8849b1c0c3398c7481ff338c66a8d5509ca358a03cc079016e03fa055c24d0a8602aa150ce0306ba3ba214acee71c063b64975885284a7385c0c38f1a849b150c8e841bb870239ea0c5c3a127d63c447668e111cae049425741659dce380c2258ee8824b049412d412b808a31d403f82ff1fcd04961348e0282373cfc7148f2109ca398207fc055003201e42c680f5816203b67738e031db2139472440e39e8a38a479090bd1d2d02b622e811a80f3006403c83f1286a163407185b7017e03b4041843906ae19942eb80ad098e4c0416e8a73073a32841918b330ca24852076c58d00f200641f8943501c60a7c2de80bf07aa0d5c14a805504ce03b40f784f908c60a2419f91ed025503b603c801907e250d407180570312163414f85bd003250d405f83d506ae0a5426384390106099c02a8715039e485407a907b01da015a07ac4f908c60a9a076c6630b6e0a7c1f88fa904b64c04081832303161b2436b8c4081c7006403c8055017e152c2a483571a463d3a03cc01907e201e2055c169055501e607a80e30b1a03b452a80bf03d203fc1c880ab04e601e46518b9e81570e4433284390b7e177405587f5060e3fa207fc0f50b1a03b452a81f103d202fc21c808301c6006407f82731f421fcc6388b9f166614ec7d48633096e02ac00b811a81ff03d42c680ed14aa07a405f80e30b7e03fc7d082191fd20bfc65083b881ff07a405f84390032163415081e11fd204cc7ad40f581c616340768a550032015407a80ff04ce09cc0928165040e31c42eb8b9e82cb163452a80bf0872020c0b2921514e602b20b2c27311b202fc21c808302ca1774056839d0155059612d8c3d049a18ea07fc0f511b219942c680ed14aa02fc21c80e3003216fc2eb85dd02ca03fc6388a7306021fd483181e522d905969f582b306e2078c83d8b510fe903d62c680ed14aa02fc21c80e30032015407a825304ba05940dd42a79db2477470142899c224774788425d860207820ddc0830b1a295400c8055213a3fa40dd804b142a2d94599425381ea16340768a5501c6006402a82bb0377062479f8f451c52121c79041339f5231c207ac58d01da2954071801900aa03d4099816584ce0624092cf3f1e8a38a47a48ed70baa0492099c0f50b1a03b452a80bf0872038c00c90d1043229cc3b881e1061a03fc7d38329211e18bc3108499268903d607a80e380320fc438a801900aa038c69381ef03d207c43278655165e3ce47a085291e89038e2c680ed14aa02fc38a80e302663fec5398289073a48547ad41338b1a295401540e38b1a03b452a80bf0872006402a813304ce09cc1c385f101c63cfc7a28e291e923b5c092c187082e0492071c58d01da295405f8439039e04cc38a827302ca0d5c07186250c42193c0c581bb09ad073e18781e0837702fc0e4854302d207ac223825b02061b5c28440e38b1a03b452a80bf08721c5400c838706ae293490a80e326021a747d4909281c728a4168858d01da295405f843902661c54139801902ca0d5c3318561195217bc13d80e282cb09cc1ab868702ca0ca45399215194104ce38a81fd043219c40f040ed81da43040f780ed04ea459c0408055003214fc0dd813307e2062433281cf05f506260c4822f280230fa076c055003214fc0dd813307e202fc1ab80ed1a3e186c117cc6f18da1b1463540ed803202fc1ab80550a7e036c0dd813307e203b40e7c68104a649620ddcf3f1e8a371479087191e91036e66a8d551ac6359406d8d688293031c056852c826700642a5853f00aa04cc2da81492182012451482cf133606447d381431d9a3c5c7688f110e3236c20a4c1330b6a152c69386630032152429f8055017e0d5c654822f052a050c08b41338b1a04cc00c88090b1a052405f411b823612620a1c7151a4e0e8208bcecd1c223c5c7688f1101b700fc7f7401980ee006200ec1ef09e9006600e84310032018417880db282207bc8fb40db8032036c30283ed07c5036e06d8019003a163408b85b7081a018421883ed24d6) (q (ReplayFast.packedGroup 6 0x38e836817310d6325a06dc5d31cf102a600c8ef9004a02a420b852900323b8c06d93db04b5036e0578e0c815302a400c8d41035a01dc026c04d09e902a601280af0a52006406d8e0d01c600fc20b8cc10a7e02a2071c6c30ba902a617e80a881b7006477140258d8601dc01240d9809e088a068d0b508c6450a055c00b1e023bbc67384dd1d6502a678084e11d09024e061869a80fb2e9c50440518d1e014202ec52b096901662138f7119e64de2019cbb30fca46b2015ce7d1de6352c7024025805650d4015802500660eb400e804d8816132426392590b6d00ce02b802b003200cc62b89bd0cca1ae431786210c5a0c8c21d801918ae31cc77880590b6d00ce01580250032198c019843b009a44fc33185490a96082c2d98f4f044e0bda026c5bf0b76152c02680e680670064015803300ba02fa019c2650b7e46742dd85490a96103c2c88032809b32ac98340338cc61c545268323015239b484f402b812600cc049802b004a07a40f781f100fa006498980570afa036c072821f00160134092829480fb02fc18587151a4e0ee4312854b0c9e015c16f838b093212c403e825b0156186c8f040cf87e22e8a049c02b004a00640498049218202dc13a85bb1ebe06442df8591065a152c1f880e704b60e8461e820d1741024e015801901261afc77886b9059e18843408a29003210ec02b89bd05ed024e07180cf017e011400c8267005610ec01286630e2a015c30d80ed028e024c0fd824b0492293403e86250c9e096c258810309320b7c06840938e2a02fc06c84a72422096c14a8093023103b638a85970a7e16cc2a5820b01ea28a411382cf05ee15cc08140cf8056009405f80ed003216fc2a580f10d7e41e41ce86b905be0b3c317849901f20b0409d81f301f6033a07ac0f5022d03e62cb83a1031603d603d8ecc81e3009407180ed8e2a059a015c025003200ac860827518e616ec0f781910b7e4c1c2a580e301cf050c12d40db8afa16e475285290c060712015c0bf0056085c1248403003201f493585390b6d00ae015805980b202fa068c3791f4d03262b98fa7010a0bda02ec0590806085c52683ed0c463d5c9354059808a082c0a2402b803209942df8549017e085c7ab84f2804b09cc8ce802b004a213c65682730b7e14fc2cb80bf01b601ec695402584e616fc2a480250b7606b409e9142804b32b405f8025075e07c402c92d90192017402b40c981920d9202ec025075e09cc656802b017e016496c80450b7e07fc02e820d0a96349c1d78019262616fc0f78373065e18bc82a80e680b300941d98273195a00ac05f83af00be006498985bf0a96349c934919d00b207a40f7828f1f560b9c068926320aa015c073c59716b206ec0fa8c8700f63bca012c2730b7e152c00c8025149a08341b6839701c7315c02b402584e632b401580bf003216fc2a5802505be0b3c514805900ae315c35c886b0c5e126482a80cf83d612ca02cc1a505e500961398cad005602fc2df853f0032165c35f802518ae051c3ad80e300f6171a012c273195a02fc02285bf0a9614fc1988597028e28a4182875b05d24a141ba802502e6064c03f888f094e0a9c03d85c70c360162015ccad005609cc13282f100c20852015c273233a213c06783af076643341398265017e0fb415283e5046a00aa067c2730b7e15241328019019e0b742af80e709e629ca067c2730b7e152c2a4853f04ca006435f80e71eae2934106837502e6069427980ce81cf085c05f40ad891602b2068c0d102720ab2026c04d1e72149c79d4027810e009a072c18f01f103762ff8c44815b10dc4a7401b803602b2069c54b04f903363bb80e6818f152429940a7877a414a03cc18719f9015617282e1051608fa028c1870fb900ce0f790c0805707c409540198b2e015400c80330055013629585291e8100ce0ef8d60805700642c6802b086a00cc02686050d5a0e3429691df10160d1a026c58d00a20064026805514aa03d2028c04d01620134019802b086a006402a858d016e031c08d88470a96152400c858d044e10d4124812f14de08ac2f786b7014d013600c8033005610d402a858d06a601e40418343019a29542db85bd04e601341f882731f42099c0f781f100a212e4231828901a6179c57540d38afa08bc12991dd01a501363f98d27122a0c2c311931927d100ce01580330c0a4f62019c0330b1a013402a801914aa03b2053c0a70c6d036638a81471fd5034e711852b1c4901360268033816200ca026c033016e01342da801900aa163408d8205018f152c2a4802b086a006402a858d05ee0e9c26680ff0545013601584350b1a475c00c852d0d6649640638033014e02dc02640a78496092496c88c300be04dc24b80d10239013602a8019005610d42c691d705460bdc113811a806700641f880d901ba29cc015807900660d5c0ea84350cca17742898bc10fe900ce02a8019005601e404183430b1a034c52a80d901ba03941398353052e29cc7f9803306ae13341338243086a07840e782d5014e4cec02681891b8a426471440a7840e020c7d480a704b64c04104833f0c6e03c432c40e58056075453984350b1a43448cf80e504ba0c042ee87f481cb43448bf933b0bba41aa06ec02b01b201e406980dd06a609cc14b832d06ae163452a80830686006402a81d501ca1c54099933b23e6) (ReplayFast.packedGroup 6 0x1c06e8edd015e01dc6d08e4723a6015448f40dd8396059c03b807301b903b61da81a901d9037620b93091b0e369c02a8dad05020372003c0e700ae04dc0c68167022e07146d084bd082e416c3de87bb0f7e3dc438f80af1c8e1db40dc940d263e047c00390c2838b059c1de9322822f096c08b81858d22149425e905b03b61ef423187d90aa213b47538173030a39e402389fa822f096c08b86910a4a105c82d81db0f7a118c3ec85511a6e07120e5c167082e038c00593091b4507166c594211b29063605b813682cf059c05b818c81db03b4903418d9db601cc7258da5031a06d4779418d80760ef425e8f690e361e641e4908308c648f473e416784b63b6c0398e4b016e369401d807702ce063402a93c31df1063605b8edb00e6392c12d8da5009e109401d83bd1de612f40c68e7d0346011c807871b0f321f5c7e483c90182032c755855109c63df20c6c4bd084a0ef488191a482cf36942128edb077a3b9c98681579ee21e948868cd90a0e403a0a6d00f0f3104f62ff934301b504de0ab813701ce053420b813d00ae059c0c68e070a4a380469b8d7682cf481c1578167236a019c05f418d80ae04dc09e83b501ce05340c680bf00e63b740ddc5c31cf1063620b81a5027e07cc9f980bf0392368476e8ea7006e12f4292939702fa2f74836859b0e45055e0a6818d01ce055c0a6413781ce053409e8057037604dc03b8061076a0fb41f189611c1a16040e28189a40e062415741c59c020ef48648e068377039c02b813d029a04dc0c6c00b1c0504de09b8167055e481c0ab80612369062e9ca8ea882cb3b64774816508d239ea09bc07702ae0ed420b83ed07c617fc9a18ee31dba12f4292813682af002c20b93431db105360a693f31db5053609e805701ce381476d80731c96053490382af02ae01840c4d1b502cf100442741579dce06b41da8f8103724464996414d9db601cc7258ef302ae3b9c76d80731c960ed403b83ed07c605320abc425007e016c0968eab028e4c7c0dc90c703064e5473e413d81ce04f40ab8edb082e38049f18da082af02c47008edb02ae096c72381331d4e0654700826d00da136412d846d030217fc57e41579db6380412d802f1db9050e2f98fe0827b04f4073815700e6050c6e684170bfe4b2422180010f76059c7b8824082cf002c7018cd125ce0da46ed4157a03238120a6d0d31df104f6073813d0bfe0532017c26d097a1494017414d877a050c70385832191050e20b9342827b01cc1de825b1de6381472584bd030e00fc13684251102024209bca3f114904ce9138723150104be01d90f280ab06ac0248095010210c402a91f70c66188c0fc85930aae14f47eb829d04220b8c45482db1da903b6157935b08f60f8c37f890101d904ae0df814c823b09240ca84cb24c64b644ca81cb1f01046e09f921d1da5046692a87bd082e12f498e4117a34a1f6c84141038e060e4437c40f98e461ca49bc8f910b3a280a003c007209503d687a83c481db41e41b7402f830e496c0c6401b805e006a073cef51e0a17fc76f81090a8a106c07380cf1b51039e76f935f016e3822072c47f211503461348156819f00ec66040a982c2463a037cef10d721a0417b404d8866019c35084170a521eec072850f0f6209ec2a78a1923860f9a012c04d1dea0134012806f015e3822037c04d003201bc7688edf1e0e10642fd80ec80df01bc0d68019009a3b7c78385fb083200fc068919280df013477a8025019e013476f806f015e006471c85fb1c6614ac9e080e70976423c8aa8de680df013476f80a91da201bc77e40ed84d2432a037c03f00de17ec20c805c8153013477e80a90832033c301852b009a174c26f8e80819f013477a804d004a006405780cf1c6637e49e08e1b1c7214ac26085fb01cf0ef42c4912a819f02a42c480a90832013477e8edf27e23aba054c04d00df0064783404d819e009403780cf00321b0c01280a90d4203e40738edb009a00fc1de80ed01ea3b32076c1ad01da03fe25d84f481db3b9c00c90a11002287c1a4404d81da01dc0d68d2b0099039e067802500de033c76d83bd1de602a401f80e720fa3b32073c0cf1de6186c05484bd1db63954391879901cd03e62fb80a881eb3b9c21180830b1209a40788195263607243e48cb1005e006c73e8397030202445a28ae71e7a1c8a078c2690b123aac4b684c302f60942076c4331d9a0ef421180830b1209a490587230ef6336c25d8eab05ee32c42c8832907261532073c03f231e02346d7817304ce098c73e40e58866019c2fd852908461a843e187bb0a1e20143d8854f201a0f9c1fd851481c7002c76c40cf81ca033c071802481cb033c05485fb004a1b0c00c80af1c0200ec30e87bd02aa0f2c29f93bd1de216da071c0af265d033e07180cf0032009405480b104b61a8421185290bf6039464b8cab20f2365418b8c2a819f039c071802501521a8421185290bf6039412d80cf04ce3e4c0588da6819f02a401286c300324ef435f907926261ae494e82dd03a6188431685bf074228642af80b10286083406740e7804a02a435084230a5217ec07180e701cb00dc222906d0f7a1f0c39287b3011a096c1ac834d0ddd038e07280a904e600fc2fd852908461a84361801901c5039613980a90bf614a421186a1004a1b0c00c80e501cf02c46d040e5806e))))) (q (q (q (ReplayFast.packedGroup 6 0x36e955808f807e4d8c3858476811b392c12d80030be209a49ac920b1df21cac00c893f25d23bda03fc17b2696410a030c01900ab02cc139901d24a6213c5dc90790992131c86886fd0cc64962016c3b500c210c4178804501660fb43ef8055028a49ac8c3848d092a4b642eb802c80f3265437e406d8c2a0064309405d8a7e419a016c02d0cde18dc190839f03c60dbc10383708007017403680032202009202ec06d0032000c0128079016e02c40058ed91c923bbc701841b0bf600fc02e8ee9203a4f7412d405d801614ac2e9805d20da39ec12d817d031501e6773806d0162006477c89071c96016c2108c49014101b605b8079000601b40058eed0d8644041f68f050a521754634406d80fe01e400186010d8625dc0a38e0100da106c0058ed922023b7c0d884450f7a1eec3928f711a8a023488e808f000239e4116908508d901fe03c807300fe3734001860101af106c00592c925ce110c70180011bb61eec8808ce71ee20904704407f80f2000c9af807e8157151442b407f80e600fc30092010f3a1efc30e81052202002c7244079816e3bdc702826d1dee3b6c055807f0006381473e80d71de606b403c40d78bfa11a413681830d1640e430f872907f64dd2055c0031db6381477b826d0bfa3dac8f68ef280ff000c77b85fd00063bdc766868d1c0a09b42d78eda80f315148374003816e000a00ad1971db9000e001800b00f2006400a80b1220239247018eef1db200fc2fc86ed26c614fc13385be80f7073498f40798006005403c800b22023bb203cc0150006002c05891011c0639249af8ed880870ecc1d782e6800702dc001402b877e1084963400f8a8a1292001c0150162010c02b8003203a32ac76680191df2241c20440039db63814779807900323be40588e4b22023b9c00783b5000639f493b84690f25003e76d8e051de63b3401580191df228440078eaa80f3060c0be83631cf9000e0588e4b14223aac260842100b604ec0d281f30372056400190c680eb151431f4043802a44040218ef71c0a3be47738edb04da1da2021c0150086015c9f68ef2808700541b391010162010c02b86ad00ea0ed4971866f00ee01e403d91970e463b9c7258421029501ee6e886cf1c4501e620592ff1fa901d600a805713fe010c06b84d9036e09e4766801500ea3d4403c8e3080eb02c421a86ad07820d1c03a83991f01010e73e801514223bdc7028eab1db605f418d4015816e015c00a83ed028e001c00c85970086077c03f8e011c12140c63485251c0e03b48f6837f195602c412d8ddb0a7e01ec6f68dcd0082118c0df80c302ee10441e6407f800e165c00a804303be0fb40a3916b00fe47b41bf8cab016214fc03d846308e611e485785bb04ce1e6c76f8e791c8e207c753407f8086006405583b50dfe41e48a7807f02e6036c7998edf1dc63b7473c85f92145036e05480e68157010c00c825b01563ccc0b18edf1dc63b742fc85251696036c0588ce703c650345cc40ab84b6010c00c80ab01ce03c477e8e81030e11a495f40f187da17e48b18c690f7a14943928d4f1cfd039e7428f0708923c02055c03f07da051c7d780b1048602ac20c85f922c61bb485d91930f8614fc13384630e1e41c425c926b0cd61222055ce5301563c1a03dc3ed22d613c425c8401081a131c337926b0a6e0c8a021c0191df23b6c7028ef5077a010c1da86ff20f2453c03f8e7d0162064c2c48e4b1d963aaa021c0191df23bd42118e05077a3b3402191ed195639f414992e11d55010e7668e05007e0ef477c907d1de5005602b8043000e00640a3801501da01ec76c8edf1dc60e2476e407b800e010c00a83b500321bfc83c814701da01ec03f819300163bac73d8ee926723aa203dd14f002b038c00a80190b2e077c1bf853f195647b41de8bdf00f6039c7138de11c2237cc061845081cf165c1ec407b9bd2385471c8dfb0082130c0bb83cb0f323dbc7e940158b2e005403d8e02802b096c00c8797002a039c7758e7b1dd23bbc2fc852508d2104a00ac015007e0ef40a3801900da035c0738eeb1a423ba477782a10bf2149425e90c915aa468409385850b0e119c23287b681cf165c03d4043800e015c0a380190086039c076c84f076a06b426491570dfd039e0218ecd1956006477c8e051dea03c47734043808608ea03fc27306e1017e7798d4b1cf9010e77a8043016200648a78edb0b723b3402f8dd11cc6390c0078e6480bf38148c7872313523aaa021cd2b1fca051c4da92d70196010c9cc808501ce07a40e38703060a129c02f82e700fe08c401a40e7936a032c0c78169205a4c7c2b9400781ce015c0038117026e3bdc03b84771dc2002c77680b71b5606ac69c91f701da096c0948e8302ce08e475841678c4618cc0058eed00760ef40278081082e34e426592131fae118c785924323261e643ce8f7100b21efc04f84ff088104a605b8dab14ba04a475841379dfe02dc08fcdab1dee149420b84771dc21404220803b1d621ef4912804902aa047c841924326ce3a0a08bc00700ae039c08b8ef71c1611dc77093f31dc2002c77680610312096c09b84e91d6104de1f6814719ce0654741825b14b2473a08bc0e7000e3bdc23b8ee127e63bfc7708e0b097a14946d78e8300163bb467382711d610376135829080ab018427b4007831a039c09b81670396) (ReplayFast.packedGroup 6 0x10e0198057002210f400580431dd201447808019264e3bfc9af8e4c80a3002c7748a471d5a34c46968419272217ec3de87c30f761c944028f71269a1b4c726816f11fa04ba021c03300ae004421e93f3087a006405f80111a96002c01d80431cf63a1452380608087004401d81d500a2096c9998437001601dc508813f026a06948a28043075e0ecc3fa823d00c24bf477740618a56002c20c93910bf601843e1817d100a1b4c75440518a56002c02881870976018480f8eee806710f408e8019002200ec07b8111019200cc7038503232611a48a78dda8067004408e874501ee03241da843d0032002c01d81271dd23c0421980a90dda05cc29f914f04e639fc01990d107021bf40b5854d26624272093c011023a03dc0648d4b024e10f400c914f1d09049e0088d4b087a0064088914f1a063a02064c011023a03dc21e80190192381c70682c71c11032612d8011023a1d1407b843d0032002c0938ee91e0202a40bd8ead1b6610cc09f908f078626d420580c8824f04440c3918f0e4a1ef482d84430bf23c1a088c419082e3c1a07bc745001610f408e801103aa044407b8ee9229e380c6a58e7a81ef10dc00c849128664bf428e823d058603da088c74503aa10dc005843d023a00640948111024e3ba2094c1d5086e002c21e80191c06049e0338491286614741f386b1132d044612d874503aa002c21e811d003200446a58187257e0c64231853f024e10640888eef027e1244a19901f1222147425984cf0f2216da093c01104b6061c8c787250f7a0c6429f92bf0e4604741de8443088217c426d877b0afe16da08ec011087a4fca08bce3d009a3a1207bd0770bc216da071c5891acd03860dc8547201503762a3852e809b106c02640ab807617fc0554059897a416c02c87ba809b00ec2fa91e680233684070843d01ba006477080111dba0134723841b0bfe110c3dd84851ee2402c655940c81bb0374070c0af009b004476e843d01c6380402680191dc20384723808300ce29849f084170bbe3b7a070c43d00323b84700841b0bfe2984848404d9c02004476e8d1b00ee3b8c20c85f922c642443de82670e4a40ac0b9804d1dc213d484a90d0809b3b8c8b185f901ba038c0088edd087a165c307903d009a3b7a06ecee300be391a026c04d000d026602f8f00811b09bc070407f84be0282030c4190bf641b202ac1cd243100ce83c8370802336840718011015e10f401980191dc2004470080370bfe01549938ede80ab105c292906d026204f2019c011015e3b8c20c801100663b7c8b185f90f86201436940338022149470080371dc6106401980611d4d00ce70081bb0866019c84981c91a3601dc09f83c301960cec1c9834a802300447238033087a0064770841b00aa291c75380dd04b606a47c240559c8e00cc21e80191dc2013c20d8edf01b649543dd8f71013e503421e80191dc206140ce825a806710f400c8ee11a3234540468e0080233b8c723804f083600440dc8055013d0046771874500661244723804f087a147434f80111dc203dc2c0891f0ba1004677187450066291c6568ea71dc6391c008825a8067391c76f8033037201543b640339dbe391c0198e79013201fc75340998a4a106c0828ee10132492a082c191218100ce76f85251c8e106c09f81051d4e0fe401941058346011c0cb9399012a099c1af825b07f23b8492586910b5503c60b0897481db38340268e0881cf13641c092ae81b710f42f88601000d00ce21e8bb300663dc400387bb243d035e2f8800680c305f403040b78836039a009c17d09821624134831700264fba04cc7bb001b3dc4140800d11dd023e19486850191023601b804f0836486c2ff87530e1a1ef43dd87251ee2465c47e4011898210642c494230e621d343bf801124c901fe0bc8f7280c317e4836405fa0e601563e29162808b403c3919012805f1ce49c440038162000a016c41523b5000e001802d016e3802001c02d000601b401780450032017c03080b7195637b45f08dcd0be2096c03f8ddb02ee002c2218e030f76440402a407f816e32ac6f68dcd0be2069c8948fd908c604ac704405f816e011400c802f005a000c03685f11c0e2f8402f914f1076376a02fc02f005a011400c8be11c0e373400185f10016110c70187bd0f7605548418ddb19ce44046f68eb700ab26a47044045805e000c01685f1016e373406b8e0a805f00b405b8e04805b000c03685f100be3b6c0058ed9005e00b400c8055229e3b7473c8183008900b676d800b1db2000c036802d0c1d00be02f8edb1c8e000c12d802f0032023448f8cab04d201fc753408d80163b6404385f11dba058c022d1011c8e106c76f852524aa11342e9919b08c639e496b940c805f096c76d800b1db2000c03680b31dc200bc0228d1b2202051476f811d02663a9a017c25b00163b6476e802f22023b7a02fc08d000601b402f808f003201548a78099000601b48a782730032015400583b5007e021c05985f1083647a466091930f7a14fc231872518be40c40a38a7d011605cc1b883751f020e5415982a505ce07440b2408f811a017c001806d0be2183c04780db04da11da06dc00b26be00b4776405f800601b406d801900aa453c02f40db807e000c2f88ef70b0609b43ff408d811a096c01f80030be2036c00c826926c642ec073c4191ca5)) (q (ReplayFast.packedGroup 6 0x41a002cee10003109c140882d04da0014000807e82e7134c26a9259229105be06580851b4632d43f1825a82d7000c08441699caa1e62068d3f11b290036213800c815b05ec0684029899a02b200dc0290035059e3c6801882cb181c00c40f5831e03d20b1c76502650586753913312e9056614083ea82a34d443d3414b817a000a0a3c54502aa4e1c1e34145826e0282037c9df00de31ba003c0070b7104f6003896c8277001c10f4137800e241a09ac0070f9d04ce0038ecc8263001c66b412f800e38ba095c00719ed04a60038d7e824f001c6fa4121800e14c208fc0071ded04760038eda8233001c77c4117800e3bca088c0071a5504360038d6c8217001c6e44109800e36da080c0071e3103fe0038f2281ef001c79240f1800e3ca2076c0071aad03960038e9a81c3001c74c40dd800e364206dc0071bc5033e0038e7c8193001c77a40b7800e3ae2055c0071ce102a60038d9a8133001c7554093800e388a040c0071e7101860038ee680bf001c6e34059800e3692028c0071c0901360038e4a8087016c84d4033877a16047cb879901fe1dea016c42f098a0bda00fc47909e100466f792cd24c1001e003843d0005002e91d806b002e008c2178c9d200e066418f88b3003d001e003802d008636540578d870836002c008804d1b5600cc06d84430f7a29740aa81bd1b15010e021800b036a00b2021c007005a02bc6c3841b04b6010c6c58177009a36ac0198da901b64812026c02d286a002a021c007005a02bc6c3841b00220ef40218dab006636a406d84c3264100ce01684850017001c6d38011087a00cc0398dab001636a406d81190021002e0038d870016368c0268a471b29013620d8011098215142ff85830b4d00ce0038da7009a36a4003843d003200cc6d6404d800e369c003800b1b4610f400c8dad083200b40088a471b2a010c6c58469014e478c415805080870fe4016c0071aee00b40038dab002210f4039935f1b0d00b601680071aee001c21e80191b5a1064008803f17be17c42218acd217500b6003843d003236b40168da9000e369c019c2c7002100b60038011087a00646d68da71aee00fc0058da3148e03c46ca4007802200cc0218061000e015c016803b009a4b240d5803b087a11dc7828529199250743de81bf02aa3ac465383c8808700b42628077008610d44f9804d010245f41d384ad05ed010e016800700ae10f4008803300e600ec05b87cb2326110c23187bd22fa1c94021918f02e613e2003c6c3087a0044019802d007601340d5848500c2017c003404d887a004401993f2808738349798e0a806700cca1a802c8067010c0168011009a47b421e8019022232ac02c8e091bb637340198dec80b302640b98058809b010c005802d00220134701843d0032002c08880a9012639ea054c43d003204440d3809980762f7c02fc4f90be24d5a026c43d0032010c088802d0022017c706804d1d0a024e13f805880bf10f400c8043022200b4008803b009a017c02b85fb2722464c06787bd01da118c29f87252416463c133817322e1017e0338433231a020c21e8019022200ec03b805f08c646d423984792326497419185f10c5a1b0202fccab087a006408883bd240e13e412d817300b238246f680931bb501665ef922f231d013621e8019008604440168011007601dc0d38433231a13d4894840b0ad2118c07291930a6e17c42db4043805a121401684c5087a0064008901d04b628f40218e0d1d0a060495f846309e1010e016800b0022010c026841900b2013c06e40599dca3732021c02d0016004421e8957008601367728e02808710dc00c943307360a3411e92fc806700ec5d980c3037e1cc47be93a5094500b60168033002200ec0578e4d0836010c9648efe808700b401980af1c9a10f400c8098805b00b401980110076010c03092c9087a047c7824043805a00cc008843d003202bc1fc8043009e01340828111077a3acc7578e6b00b220ea026c04f022214047838e81210611a48f180a70f32171441c40439c9e0ac471e402d8066004421e800b008601cc026805f1dda00b4984405f801613ec01d83bd087a01dc2488ddd0ada017c20d804f0152015c036852b06ce1104912941d0f7a1eec3df810b02aa3dc40a8871f079248248ea8463044a0e1417c8d0f07ee04e42598715181102a6027841b01c2449202fc4910ada377421e807300ee11dc67080ab0a56015c356912503a20b9c4ca8fec809b10f4039800b00be3bb4724804d1ddd017e21e8073016e00ec523805f015211c48c98469022e3a0a054c491087a01cc05b803b034604fc238844323261eec2318f71020212cc80587150372147437981f280bf10f403983bd08ee262c1628e408087002c0198011007610f400c80af016e010c7778a471d660fe474284691056029c8c9805184b615fc2f882770b75010e21e8019002200cc05780b7001613ec01d80431c92348468e804f07f239ec84184690f321e8c8c98f710e42402c90490c3050a0a0c2e2812302420b2c3b180a70385010e01980af00be291c019801107f232b41e74033802210f4019804327e6015c21e805080c310f420d84170211014600c86130049010e01980110076010c70380570a5610f40058e030922291c6f684eb1bb604fc03685d515aa324488a810d08c6343c25987151819) (q (ReplayFast.packedGroup 6 0x12f487091390ff2149c06b8d4c811b137c0074081800641d201cc03b007101c607c8798807315140ef402f877a4102007c0391cf2003c00c808102ca4e0c01c80f10102003c00c8165011a4e0c03880390b1a3b64188842d005e0a64121822700ad0206007801901760202046c039001e00640b280bb2706020404e8e7900e200e40078019085a16347b6808d031603c676c8039001e006421681650b1a42a43918014813b00e476f408d80723a9a040c0391c0101c60078071007200640b2923707de3682038c039001e006403880bd1b1901c601c800f003210b40b2858d00e202f49c18db5010242a40f68db88103062c9c1808d1b2e05d46da83611b7501c601c800f003202f40e84039801e020401c8019085a05942c69383013a01c48548e7a80e31c8c3cc8185141100e6007803900e20d4c0ba858d02ca0bd418c4071801e00e4040801902ca4e0c05d814f003202ec2c68311003205949c1803b009e380c12c802f0e36015c1d28070807300e400781650b1a42d201cc039001e027604e8018807302040a0800f0032059401c93831a963ba400c842d02ca163485480f10f32067c20e4039803210b40b2858d03164e0c01c8175231e1c8c7b781968283020401d800f0032059405d93830282053e7018019085a05942c690a90f32420c70341419c06006421681650b1a42a438d91d51c120064216858d031637b40a0823923fe09cc12d414184860064216858d031605946f680570472089c12d8149053d03c600c842d02ca16340ab40818102003c0788019085a05942c680bd2706363c080cdd72152099c3cc84bf028103c60078019017a02ec6b9408d87de113a040c00f003210b40b2858d01020d4c91b80bd011a05d46a5918f0e4642a407883e91b8103c69c392be811b073400c4081801e02040468019017a039e6a58da6811b006421681650b1a113c0c580bd02ea463c39190a907d2370c4d48d988103003c00c842d02ca16340408019085a05942c680bd01764e0c6c082a91af902060c580bd017635d46c180c3270635f4164817712e235e201cc019085a05942c6818b02ea42a4a15400f801e3b840078e79011a039c040800f007203c4080858304da3b641f491c51dba064c02b4101802a1c8c07c85f10c12160c1368edd0c3e015a078c435098a076c022ced9010e351450491ab0e4500e621a804f029e1c8c7b88f6f034203fc0c180390922291c05b883f037244940f080f0807300e4080815f077e108425d804483433dbc7b884c502be291c81080b702ea06e441f415fa35604020a7c039202d03e621a822903d102060078e79001e3b7c046800f0102039c21280f9010e351450487230e523b747c881831596053c2c183e9143a3b620a7d1c500ad03e665581750f2a025ca0640e78102003c04fc0bb1c01020608e800f801e3a0c04f8081001e03946a58eff01ca076c2cc8eec81cb02ec705409f801e3a0c040800f011a02ec7058f051eda352c77f8cab1d61020608f800f8102003c0468aaf013b02ec6ed4081819e003e0468aaf001e039421a808d0102136404e83e9092248ec3c38c9d0ada01dc8668139178212c425b8699060a485204ec0bb1f2e1e643d284351c06336424191a91bda039c260874b029e06e48928784810302040ed80bb1c0d020605d8f970f321e947b887a1127e00ec1de804f1c06381c66c8cab090600bc6f6901100ae030c0dc85830bfa1c14052824f1f29003e072808d010202742488a47013213040bc874b001e06e4345912500ad027604680e50102018421a80f88103020408b8a4700760ef4027902103723e5c3cc84851ee23dbc09380c30e0a013c04f809d07e609540af40818342020404941a1822e10d426291ab261903e684187990f4a33642418421009e0ef42c190268103121404040e5811a2abc07c81a101c9055e85483a881f3023455780e50176023407c8e07029b12f421283bd0299039607c83bd011a055c07280e1084a12f40a6c14d1f2d055e07c81cb022d03e607c8aaf011903e604680f9034202ec7cb8cab0f32290c6f640f982ae01dc1de808d00a203240888061086203e40ccc04f0379055e04681570332068605d8e08833302ec21083bd1f2e1e6465592d51bd9055e04680c9077a013c0de842100760ef48a384630792055c3cc408d829636840a5808d1b5503e60c592130b2a12b2046c08d039e052c07c8d8b038a369a07cc58304da4cb43fe8198811b073c0a5807700b2021c1de8d8b1b5202346d38f5d01f1023665a842d265a1e643d18f6f0e5a42b40468d950342096a0f4c42d235507862c1826d032503e623490bd232e12f407c41a18316068425441df8b0609ac2d641db87d248ec010938324f6131417d41d3817a06c20e8c0bb1af5073e0d881cd817a02ec6bb41cb8b060ef42a28d0b0f32438406441c58a8a42f20e1c0990472033a0dec46b013106ee00b8023056a43320dac421077e1dec2bf90a88363000c02c41ab8b0609b434585fd131106966a28a08834725d4753419da14e48fa0ccc4c51f2a17c42fe930500ad065e7548e7b215a3baa015ce071c0637b4015825a805f182421686ad005d064e2fe861e831b0ef46b341859106099c0c2418b810a132c17b418982ca0a1a0c2c53f0281041e04284fc805f1b3c4af840b0f5a00bc28f407f8b2a) (ReplayFast.packedGroup 6 0x1f402f803712ea013c0228edd1dfa0ef4071407d800a06b49d8807d1d06481c1398cc709ea11cc26490d119de496203ec05f009e011400285811d02063473c405f800a01f406e810b008a017c0df80a902124f7405b405f8b120a0400280dd084e028c39c8109005e4f7402f93b1026501f66d4807d1b4610a41f480bf089e47b405980bf1b4200fc1de807d008a369c046907d02dd02fe0028d8a815703946d5407d80b6011462490fb008b003c0228f01001e3c1c055800f017e066c23d81a72296032c03e81bf1d65032e134826d1e1606cc12d4045801e011405fc0051d0902de26f8132808b003c0228eb30156003c77184df016e0d748c740b78196063c025804f0e4e1c7c3ce8fc8808b02ac0078037009e04b47834021806e25d4393871f0e463dc40028421257a23f47bf4015a476008400a401f803e18da016cca5215d00160168005001e0a0408c402d805a001401ec00f023100b600280bf084e3d943988725232e03c407f80bf084e3d943988725000a00f40168bab026500b680e8005017e0ff40ba918f016e3db407b4015a09e48ec9fc802c800b0114002800f012e247c00a4045801e3b8c002c0050b9e02fa002c005001e03e200ac005017e109c7b287310e4a0052002c0f5000a10ac2629237020e040400780bf012e439c23c8473051e247c7ec801d035a078c06289ad021e32240228ee0821f02cc21589f30c1a42bc1ad895b128e25142b38950820f03d400793830852327406c80058202001476f410181ea003c08093830852327406c8005017e3c1c213810e81b302cc810904f24f603640eb87ef26c10406002800f017e04042e78eee820310842cc811301e10366810927b0922079441e4005823604048a3847308f204540078ee31a360014857810701b1046e080914708c609fc95f410182ea02fc7b6800f1d660404899918e820311bc05f40f5817e03d42138101021f0a04078410181ea0fa406cc427001e02fc04b8ed924ee1eb439c80d881eb003c07a8ee301f3352c78040f587d2003c771800f017e3bbc13f841c81e300f47b2872f0e621c940aa93a3231d039e2fb9372817f06c405e8da1029602fc07340ef8a6a40ba05fc27f017e109c1de918f0e4616249ee877b04b612ec42740e5a1fa4cb205fc1d30157003c6d6405d82ea118c02e40a589820244042c72d0f7101fe0c1817d0155011e0418236807310940bf810e8007021c00180be80571ce4017400f801e011c218813f005611d42488039014900ae03f8edf010a00ac0728037009e003c8f6807f1dba04b47534085801e0294042804681cb029405e807f1b41029603f802b010e025c497816a80ff003c09f80470862029423a849100fe00e61f48039193a4ee482784b7099e11f42ab91c50c4e18da060d10100960574248813f2772413c91d84b726c211f44be81bb0ce609e40fe40a58056011c007807f07d2059c052808501820394027803f1d6204b478240e587d2059c8f68efe818300ac55780a5801e00ac023807f010a47b405e808d9b52365426e8da6810b04fc4da83e90862327403b80ef05a60d2a03fc0190056021c00193f2808f00ac023808500fe02f400791ed0c1205947708da100ae3b7401b81aa810b047403fc04702ca01fa023c077014a3b6405280c1011a163400c842d0056003c8548723008e0d4c51e8da1006e068c76e4047811a0064216858d0056030405290a90e46003c09f91ed1b4200dc04280e50116011c2f640e5a29e003a042c037031202142f6808a814b0294046858d0056021c143812524161c9c3ce82f51105035e28982f6810b0064216858d010a05242db40a5811a029401540c1811a02f400c40a58b1a00642168100811b025c007802b010e01fc0a580bf23da10b47708edd1db236840468edf01f21c8c0d2408d805612f40da8723250101fe015800f029640647768dab083a47b477f817d030e046c7584071810e41d201cc3e92476005c011813f092212dc7cd905f03c6248a015c08d0072003c09f807102ca182401583e90922267c827923b096e45b423e897d0e2a4852015c03900e20594007808d147a284405d802b0072003c04680bd017610b46bb8e01027e0d9406092db08c647ec1de803b1c06357c1e487990f4a336424184211ee23dd412b902680e3003c025808d007202f405d813f06ce01c41f48491133e1e1c8278167247615b425b847d12fa05740dd9361061e3f42038c08d0072003c03880bb1c0616341b38475085a01fc0b685b680e3003c01c808d0176380451e8a11017601c4015c02b1c1501c605e80bb25b6118c6bb8e03007601c41e4408d807202ec700800f014a00e405e80bb085a03940b2938303120232023c1650b1a475c025818f019626d40239399216e023c0b982111952054c100928f0ab2071c9b6408d82ca1634025813f1c1235dc12d8e03007642a43cc91ed1c0e02341e493671bd9029601c80bb1c0200e400780bb23da381c0e6809d829a3822046c4bd084a05fc18b81bf02b61d3c3a887a90e6a06740524047a3ae03d491189ad1fe100e60238051023a006408f808d0266003c8828003022e1a4401c8058811b06bc0074047810204740238019023e0ef4001805903320322023c019023e02341de8133001e011c09f941f08c6032c5e78019022e03242c18691084a)))) (q (q (ReplayFast.packedGroup 6 0x1c0118455093a007424081d52666025403b90af086e012c249802907620edc0f786f507561fd4023906b1fb603cc151821c805310dc04180d70df900760ea9333098a013c00e80df0059008e0038009093e02bc2318ca508fa008c02892bf0239008e03f807b0275005e2488008800f439c058800700ce008c0048483012a005c02c800d022d005e0ea84d103b205c495a89ac801b026408c8061098218d481f4007a1ce001c045810c800f002404a80af023a01cc8738493092200a499d81d5266602c421b808300de496400384d105ee4a2c8578fdb012e19bc84e80d30b62023c38181ef2305001e003828d0736158c06386370cde01e2003d259010608cc11e81f7018e18dc337800d01a6196401a8133000e083c15f805b036e0f4a004c1d5266602540588437225e1474358800900ee005c99d80b5051a08f41f383f1096207ac5978116802f008c00b806500c6011c09c896a8117020c057831d0262012c0768d4b025500260ea912f013a02d40588059267609ec0578463086e146c25d91a90d8613ec0288117013200dc0be808b0e4e1ca439e8f91227613bc09087eb0ee6058c1988009019e030c07480eb02464aa204ec0b500ee075428e86b100c60194033933301620b9c09c867307e212da04bc4d125f1025605a8019012701cc08e407f826a05d403f80e0811b02d402140898fc2142a040c0bb007101f6136803880e309a4034803880df10dc1dd406b815e01a605d800e80bf3e5c484879880b709a4028404f81060dea000c001186101360008cde80930004728404580023932021c0011b0d00fe0008e3c807b000472c403b8002390201cc0011b9900ce0008e52805f000472e402b8002391a013c0011c9d00860008e48802b000472d400f80020132006c6250a860afc06a400983aa04fc8df400584da4d22000c015000a000405d80c8800b00142428001800a0054007800100a2334470480091c060fa406c93828013000400280151c123804004800d00b640bc0a387a6801b003c0008e0d001e02ec08c4005800a000470380bb0019005600a80bb023a06c402780210012003c1de8119280e0262010c0051956045a00ac00f000238340008e01029600046bb804f0012160400a8425077a00cc6b381951bd9005600280011c0d0026004811f010250d4006c005022d002e32d8890801302ec0008e0b000a000470380bd0016003c0008e0d00120a042c4804f0002382402180e70019002600780090002010c701400987d20052002c00501760022002c009017a001401080011aee02740008e0080430004705800f000200840028e08804313ec0138009000200840068e030d861a84293842907d201ba010c4bd00be009a006c0571d0e380a004c00100a2003401e8097026e008408f800501120324099802b013204f40bf803900124732015c03d0b12025c09b802b0019008601e8589012e04dc0068021005700f42138a1103620324027811d00560282010c1b10076013c064802f037900360068021026606c408f803b019204140e1400d804204cc067803b0192003406487d7234a0472006c00d007900be1de811c804306a401e8427012e430408f811d0b0200ec0d880c9009e00bc39c8144800b00ec0108001000a003c097803f024e284406d8a4721fe024a01fc001004200ec002804502524404049805b007d0116010803b000a013c01fc00f000204bc21383bd0502162488f904c8077008400283bd008a109c01d83f9019e041404c84c1018605e446e8cad026500ee0108045000a025c08f8581009200ec04c8a1103221d74067831521061e8404a8f8f026e00fa01dc021023e00140a58059008a16041de842700750116010803c807f099c13040218176008201dc4c121ba1eba010c021000a00fc000804f008a37b4260803a808b28445238ddb01de380a01dc005004200ec01f8427077a011484483c8808b00140008021007e118c2348ddb000204fc3d593af1c0500fe007802780023832010c0bd001700046bb4005823a027c000c00b000a052c0228001147a3b72000c14b008a0014508800b000200dc0b08020800b002c0028e78801700042e78020800300140a58d8b0002052c022800b0042170401383e909223a1c91d904f277204fc011801708fa12dc38a8a2901fa272c0f18520804f0084034807d004e118c035879324ed009e034803f029601140108a1125b6009c52480910e461e9493b806b8296368a034c14b1b41002e0a5807080030004005814b008a001451e8e828017002c01080010b9e3b82005c14b000a362c0d8814b008a00842138da100ee36ac6d3803f0b0202ac0a18da304b60fa400580d080030004010c00f0042052c6d640219dc600840028e850296011401e83e92476005c011904f092204fc9dc84b708fa01a47438715145203f43f7857080d3052c022803d07d248ec035904f092204fc25b907708563274043862b11a2124409f84b7277248ec034806b018248540eb80fb264a1c52010c0051d0a052c022807d1dde284469d8f011a7e0084759407d829628f4022405fa1424542022c07d00be173c022407d80fa3a9c02f8045084e05640028a4909be39e203ec07d011a3b440bd805f008a109c76f918f0e463dc47e3408d80be01f45d987310ece1d340df80ad04b501f602f80452266) (ReplayFast.packedGroup 5 0x9c12d81871e1d0026007800b0101000600091ed00890006015800100d2002401c400180020112003c0bd000d0006015800f010200340248001001e012405d807c801b000c0348039007e009c00a82670022003200ac0690072477465584630076481c05c825a8023213c90383fd00ba4342006c07104b5001e00380050066003401583bd00bd003600280330092001c007800d1d0e0052006c005006601a401c8049000e003c0068423097a09cc00a842907d249bc02b85270d4200ac2c483bd087e022401f848300220f8200ac4bd0f560082006c0690072012400780070066001425e87ab006e096c83e83bd030e09a404887291f2207040178e870029001e0018026800b023402c4003800e01a401c800300560014004cd4b007d00160038005001202f4021802b00d200e40018a11027e00ec260817d001a0fa401092bf08ce119401d804d00d200e48c783190e561c8c393853f0a823e3c7b787a50e3e0f447bf92bd04b6091c122856b00a601c411083f5247d0036003800500d200e40018a11007605f40158009017a010c0b38033231e4afc39184630f4a4ee49e28020800b001c00480bb0072001c02480030056001401d826d02fa01d402440058006001c024802b1422003401f803908d20104002889320710016003800d00f9000e0038017003a000c00380090046407401580050066079c8e2802909363ff2002c25b195600140bd803a8047001c01180488053007400181e30f15008e00e8003098a13d4873842b0c1607bc0f18fb50e05007600380448007001c02280070006005e01c800d800e01a2001c003000e002e1368001810e0002001c0070092000c21584c513e6002c006901d098a001c00b8ed7004600f200bc00d0006407400b8055000e00cc02b803b003a2322011c4f5003b059c0b281e303de404425089bc80170d0c00540178856033404783950189003600185c1203a10ac26289f3017a32940058057044e29347d0809a8017329403b842b098a0bdc005837c8007001c0014009801e001e05a80af00a2025408c80b1001a016401b801700c2047400390ef019e284404c817d0149001e0068095002e018420f83bf023a001c0498009072e09a409985890ebe026426080a70f5e033c3ce836a802f0254004800703aa005a006c00d015e0142006c009000e02540ea800d002f019c0ee86bb099e407a006c11703620254262901b09060464030811d02a240fa004c09512ae075428e849103b202c402c811709060032003c0b50126025400b8009000e1154011849d00ee124c0ea9333086e007437c870302061aac1db86370fea0e0c063401d8012)) (q (ReplayFast.packedGroup 3 0x34003818b0b22163c265811100ee43c400f4009802e003403580510032004c06780030012003c0058195019241e400d83fd167e06040994017800a0472009c013001a0472009c06b00a200848f68019027e000c08b81190192005c211804b229e40dc09980130131008600c8463000647b40358051022e0464064811d02d2490200bc11d002e003200ec05b0265005e036802500ad00060278000802b4bf40004011a8660002007ccb100010036039800080174c6c000400983920002003c4330001001605a8001801e0004003800500120122002c165001e4e0c015800f02ce0fbc0c4800500d200e400080030042) (q (ReplayFast.packedGroup 2 0x33c02080090002000c06480070062002c3cc83c908c6481c00e400b8132018400b800d003204642c48b9c800f002404c8017001a000403080030192130c00c808502310006004801700d6014400980cf02ea463c00b800d0012026400080c9003204641de8ba48003001c00080110bc20052004c009002e) (ReplayFast.packedGroup 0 0x50002045c00b806b00a2004c6a580ce8003005c03580510026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33445 : (runProg 6 (evenMask 217) (s33445,get4 s33445 0) p33445).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3899 := (m.poolC true [11] [4, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [14] [4, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h24 h36 h38 h52 h72 h80 h82 h85 h88 h98 h102 h108 h112 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s33445 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3820,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z914 82),(R Z4596 u112 112),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u101 Z1895 101),(R Z5613 u36 36),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2873,(R (R (R Z6972 u24 24) u88 88) u98 98),Z2873,Z2873⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4126,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1164 21),(R Z4730 u126 126),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2168 u98 98),(R Z5785 u36 36),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z3143 121),(R (R Z7233 u24 24) u88 88),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z508,Z4282,Z508,Z508⟩,⟨(R u91 Z1422 91),(R Z5100 u126 126),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2388,(R (R Z6248 u24 24) u88 88),Z2388,Z2388⟩,⟨(R Z3315 u112 112),(R (R Z7676 u24 24) u88 88),(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩,⟨⟨Z688,Z4458,Z688,Z688⟩,⟨(R u27 Z1564 27),Z5253,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u37 Z2703 37),Z6725,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3873,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 Z935 82),Z4630,(R u82 Z935 82),(R u82 Z935 82)⟩,⟨(R u37 Z1971 37),(R Z5668 u36 36),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2931 121),(R Z7000 u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4160,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4927 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2257 108),(R Z5869 u126 126),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3219,Z7280,Z3219,Z3219⟩⟩,⟨⟨Z567,Z4320,Z567,Z567⟩,⟨Z1477,Z5135,Z1477,Z1477⟩,⟨(R Z2433 u112 112),(R (R Z6459 u24 24) u88 88),(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3359,(R Z7740 u98 98),Z3359,Z3359⟩⟩,⟨⟨Z707,Z4496,Z707,Z707⟩,⟨Z1606,(R Z5377 u36 36),Z1606,Z1606⟩,⟨Z2766,(R (R (R Z6819 u24 24) u88 88) u98 98),Z2766,Z2766⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4050,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z985,(R Z4660 u112 112),Z985,Z985⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z5715 u36 36) u126 126),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2951 57),(R (R Z7056 u24 24) u88 88),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z406,Z4196,Z406,Z406⟩,⟨Z1356,Z4999,Z1356,Z1356⟩,⟨(R u37 Z2285 37),Z5997,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3263,Z7371,Z3263,Z3263⟩⟩,⟨⟨Z605,(R Z4364 u126 126),Z605,Z605⟩,⟨Z1508,Z5167,Z1508,Z1508⟩,⟨(R u52 Z2544 52),(R (R Z6488 u24 24) u88 88),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3432,Z7782,Z3432,Z3432⟩⟩,⟨⟨(R Z745 u16 16),Z4530,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5462 u126 126),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2806,Z6850,Z2806,Z2806⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4088,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4690,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z2112,(R (R Z5759 u36 36) u126 126),Z2112,Z2112⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7144,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z472,Z4242,Z472,Z472⟩,⟨(R u91 Z1389 91),Z5065,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2341,(R (R Z6124 u24 24) u88 88),Z2341,Z2341⟩,⟨Z3279,(R (R (R Z7649 u24 24) u88 88) u98 98),Z3279,Z3279⟩⟩,⟨⟨Z647,Z4424,Z647,Z647⟩,⟨Z1532,Z5191,Z1532,Z1532⟩,⟨(R Z2644 u116 116),Z6570,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3463⟩,⟨⟨(R u80 Z804 80),(R (R Z4564 u36 36) u112 112),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1812,(R Z5548 u36 36),Z1812,Z1812⟩,⟨Z2845,Z6908,Z2845,Z2845⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3833,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u82 Z921 82),Z4606,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u101 Z1899 101),(R Z5625 u112 112),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2893,(R (R Z6977 u24 24) u88 88),Z2893,Z2893⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z4136,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1194,Z4907,Z1194,Z1194⟩,⟨(R Z2195 u44 44),(R Z5812 u126 126),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R Z3155 u126 126),Z7239,(R Z3155 u126 126),(R Z3155 u126 126)⟩⟩,⟨⟨Z512,Z4290,Z512,Z512⟩,⟨(R u91 Z1426 91),Z5110,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2401,Z6262,Z2401,Z2401⟩,⟨Z3321,(R (R Z7681 u24 24) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R Z692 u16 16),Z4466,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u27 Z1572 27),(R (R Z5270 u36 36) u112 112),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6738 u98 98),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u27 Z947 27),Z4638,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u101 Z1985 101),(R Z5680 u112 112),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 Z2935 121),Z7008,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u72 Z334 72),Z4166,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1307,Z4934,Z1307,Z1307⟩,⟨(R u108 Z2264 108),(R (R Z5906 u24 24) u88 88),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3239,(R (R Z7334 u24 24) u88 88),Z3239,Z3239⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4332 u36 36),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R Z1495 u85 85),Z5145,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2443,(R (R Z6463 u24 24) u88 88),Z2443,Z2443⟩,⟨Z3376,(R Z7747 u98 98),Z3376,Z3376⟩⟩,⟨⟨(R u80 Z711 80),(R Z4506 u126 126),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R (R Z1630 u16 16) u24 24),Z5431,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R Z2776 u38 38),(R (R Z6824 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3645⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4056,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1018 82),(R (R Z4667 u112 112) u126 126),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u72 Z2044 72),Z5724,(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨(R u57 Z2955 57),(R (R Z7109 u24 24) u88 88),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z434 65),Z4206,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1372 27),(R (R Z5014 u36 36) u112 112),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2310 101),Z6038,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3267,(R (R (R Z7633 u24 24) u88 88) u98 98),Z3267,Z3267⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4380,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1512,(R Z5173 u112 112),Z1512,Z1512⟩,⟨(R u82 Z2574 82),(R (R Z6492 u24 24) u88 88),(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3439,Z7790,Z3439,Z3439⟩⟩,⟨⟨(R u80 Z752 80),Z4540,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5491 u112 112),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2819,Z6858,Z2819,Z2819⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4096 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1103 21),(R Z4702 u126 126),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z2135,(R (R Z5770 u36 36) u112 112),Z2135,Z2135⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7160,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z481,Z4250,Z481,Z481⟩,⟨Z1394,Z5075,Z1394,Z1394⟩,⟨(R Z2350 u38 38),(R (R Z6185 u24 24) u88 88),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3283,(R (R Z7654 u24 24) u88 88),Z3283,Z3283⟩⟩,⟨⟨Z665,(R Z4432 u36 36),Z665,Z665⟩,⟨Z1540,Z5227,Z1540,Z1540⟩,⟨(R u52 Z2649 52),Z6584,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3521⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4572 u36 36),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u108 Z1849 108),Z5590,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2855,Z6915,Z2855,Z2855⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z927 82),(R Z4614 u126 126),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R (R u101 Z1904 101) u102 102),(R Z5637 u112 112),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R Z2909 u88 88),Z6983,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4144,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4913,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u108 Z2201 108),(R Z5819 u112 112),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3178,(R Z7255 u98 98),Z3178,Z3178⟩⟩,⟨⟨(R u91 Z544 91),Z4298,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1430 91),(R Z5117 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2407,(R (R Z6451 u24 24) u88 88),Z2407,Z2407⟩,⟨Z3327,(R Z7688 u98 98),Z3327,Z3327⟩⟩,⟨⟨(R u80 Z699 80),(R Z4474 u36 36),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u91 Z1586 91),(R Z5285 u112 112),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u101 Z2734 101),Z6756,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z964 91),Z4646,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1996 101),Z5694,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2941 121),Z7015,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4176,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R Z1331 u18 18),Z4983,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R (R u108 Z2271 108) u112 112),(R (R Z5981 u24 24) u88 88),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨Z3247,(R (R Z7340 u24 24) u88 88),Z3247,Z3247⟩⟩,⟨⟨(R u80 Z592 80),(R Z4344 u112 112),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1500,(R (R Z5150 u36 36) u112 112),Z1500,Z1500⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R Z6471 u24 24) u88 88),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3384,(R Z7760 u98 98),Z3384,Z3384⟩⟩,⟨⟨Z715,(R Z4514 u36 36),Z715,Z715⟩,⟨(R u80 Z1642 80),(R Z5441 u126 126),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2783,Z6830,Z2783,Z2783⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4072,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1044 21),Z4674,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u57 Z2067 57),(R Z5737 u112 112),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2976 121),(R (R Z7115 u24 24) u88 88),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4218,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1380 91),(R Z5029 u112 112),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2317 101),(R (R Z6056 u24 24) u88 88),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3271,(R (R Z7638 u24 24) u88 88),Z3271,Z3271⟩⟩,⟨⟨Z624,(R Z4394 u112 112),Z624,Z624⟩,⟨Z1516,(R Z5177 u112 112),Z1516,Z1516⟩,⟨(R u52 Z2597 52),Z6509,(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3446,Z7816,Z3446,Z3446⟩⟩,⟨⟨(R u80 Z757 80),(R Z4548 u126 126),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1786 u36 36),Z5503,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2830,Z6893,Z2830,Z2830⟩,Z3719⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4108,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u82 Z1138 82),Z4712,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R Z2143 u44 44),(R Z5774 u36 36),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u108 Z3094 108),Z7180,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z492,Z4262,Z492,Z492⟩,⟨(R u27 Z1398 27),Z5085,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R (R Z2376 u102 102) u112 112) u126 126),Z6189,(R (R (R Z2376 u102 102) u112 112) u126 126),(R (R (R Z2376 u102 102) u112 112) u126 126)⟩,⟨Z3295,(R (R Z7659 u24 24) u88 88),Z3295,Z3295⟩⟩,⟨⟨Z670,(R Z4442 u112 112),Z670,Z670⟩,⟨(R Z1550 u126 126),(R Z5240 u112 112),(R Z1550 u126 126),(R Z1550 u126 126)⟩,⟨(R u52 Z2656 52),Z6705,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3564⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R Z4580 u36 36),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R (R Z1867 u98 98) u116 116),Z5595,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨Z2859,(R Z6922 u98 98),Z2859,Z2859⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 Z931 82),(R Z4622 u112 112),(R u82 Z931 82),(R u82 Z931 82)⟩,⟨(R u37 Z1961 37),(R Z5656 u112 112),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2917 57),(R Z6995 u98 98),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z317,(R Z4152 u36 36),Z317,Z317⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4921,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2222,(R (R Z5850 u112 112) u126 126),Z2222,Z2222⟩,⟨Z3182,Z7266,Z3182,Z3182⟩⟩,⟨⟨(R u91 Z557 91),(R Z4306 u126 126),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u21 Z1461 21),(R Z5125 u126 126),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R Z2429 u112 112),(R (R (R Z6455 u24 24) u88 88) u98 98),(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3341,(R Z7733 u98 98),Z3341,Z3341⟩⟩,⟨⟨Z703,Z4484,Z703,Z703⟩,⟨(R u91 Z1596 91),(R Z5294 u112 112),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2754,Z6770,Z2754,Z2754⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3891,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z977 91),(R Z4654 u112 112),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z2000 101),(R Z5708 u36 36),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2946,Z7029,Z2946,Z2946⟩⟩,⟨⟨(R u72 Z392 72),(R Z4184 u126 126),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u82 Z1348 82),(R Z4992 u36 36),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R (R u108 Z2275 108) u112 112),(R Z5990 u98 98),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨Z3258,(R Z7354 u98 98),Z3258,Z3258⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4356,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1504,(R Z5156 u36 36),Z1504,Z1504⟩,⟨(R u121 Z2525 121),(R (R Z6484 u24 24) u88 88),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3390,Z7770,Z3390,Z3390⟩⟩,⟨⟨Z724,Z4522,Z724,Z724⟩,⟨(R Z1654 u88 88),(R Z5452 u126 126),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2802 u102 102),(R Z6842 u98 98),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4080,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 Z1057 21),Z4682,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u121 Z2100 121),Z5749,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2998 u126 126),Z7126,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z460,(R Z4226 u112 112),Z460,Z460⟩,⟨(R u91 Z1384 91),(R (R Z5040 u112 112) u126 126),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2329,Z6082,Z2329,Z2329⟩,⟨Z3275,(R (R (R Z7643 u24 24) u88 88) u98 98),Z3275,Z3275⟩⟩,⟨⟨(R Z640 u5 5),Z4412,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1520,Z5187,Z1520,Z1520⟩,⟨Z2633,(R Z6545 u98 98),Z2633,Z2633⟩,Z3454⟩,⟨⟨Z765,(R Z4556 u36 36),Z765,Z765⟩,⟨Z1791,(R Z5508 u126 126),Z1791,Z1791⟩,⟨Z2839,Z6901,Z2839,Z2839⟩,Z3743⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z4116 u126 126),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R (R Z1145 u85 85) u88 88),(R Z4722 u126 126),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u108 Z2155 108),(R Z5779 u36 36),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z3106 57),(R (R (R Z7228 u24 24) u88 88) u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z501,Z4272,Z501,Z501⟩,⟨(R u27 Z1402 27),(R Z5092 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R (R Z2381 u102 102) u112 112) u126 126),Z6213,(R (R (R Z2381 u102 102) u112 112) u126 126),(R (R (R Z2381 u102 102) u112 112) u126 126)⟩,⟨(R (R Z3311 u112 112) u126 126),(R (R Z7665 u24 24) u88 88),(R (R Z3311 u112 112) u126 126),(R (R Z3311 u112 112) u126 126)⟩⟩,⟨⟨Z678,Z4450,Z678,Z678⟩,⟨(R u27 Z1554 27),(R Z5248 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2665 52),Z6720,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3572⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R Z4588 u36 36),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u37 Z1883 37),Z5604,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u52 Z2865 52),Z6927,(R u52 Z2865 52),(R u52 Z2865 52)⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z916 82),Z4598,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R u101 Z1896 101),(R (R Z5615 u36 36) u126 126),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u52 Z2876 52),(R (R Z6973 u24 24) u88 88),(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4132,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1167,(R Z4732 u126 126),Z1167,Z1167⟩,⟨Z2170,(R Z5787 u36 36),Z2170,Z2170⟩,⟨(R u121 Z3144 121),(R (R Z7235 u24 24) u88 88),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z509,Z4284,Z509,Z509⟩,⟨(R u91 Z1423 91),Z5102,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2389,Z6249,Z2389,Z2389⟩,⟨(R (R Z3316 u112 112) u126 126),(R (R Z7677 u24 24) u88 88),(R (R Z3316 u112 112) u126 126),(R (R Z3316 u112 112) u126 126)⟩⟩,⟨⟨Z689,Z4460,Z689,Z689⟩,⟨(R u27 Z1565 27),Z5255,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6726,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z936,Z4632,Z936,Z936⟩,⟨(R u37 Z1972 37),(R (R Z5670 u36 36) u126 126),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2932 121),Z7001,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4162 u112 112),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4928,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2258 108),Z5870,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3232,Z7282,Z3232,Z3232⟩⟩,⟨⟨Z579,Z4322,Z579,Z579⟩,⟨Z1483,(R Z5136 u126 126),Z1483,Z1483⟩,⟨Z2434,(R (R Z6460 u24 24) u88 88),Z2434,Z2434⟩,⟨Z3372,(R Z7742 u98 98),Z3372,Z3372⟩⟩,⟨⟨(R u80 Z708 80),Z4500,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5378 u36 36),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2768,(R (R Z6820 u24 24) u88 88),Z2768,Z2768⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4052,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z989,(R Z4662 u112 112),Z989,Z989⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R Z5716 u36 36),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2952 57),Z7060,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u1 Z411 1),Z4198,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1363 27),(R Z5000 u126 126),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2291 37),Z5998,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3264,Z7376,Z3264,Z3264⟩⟩,⟨⟨(R u108 Z606 108),Z4368,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1509,(R Z5170 u126 126),Z1509,Z1509⟩,⟨(R u52 Z2552 52),(R (R Z6489 u24 24) u88 88),(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3433,Z7784,Z3433,Z3433⟩⟩,⟨⟨(R Z747 u16 16),Z4532,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5463,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2807,Z6851,Z2807,Z2807⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4090,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4692,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z2117,(R Z5760 u36 36),Z2117,Z2117⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7146,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z473,Z4244,Z473,Z473⟩,⟨(R u91 Z1390 91),(R Z5066 u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2342,Z6134,Z2342,Z2342⟩,⟨Z3280,(R (R (R Z7650 u24 24) u88 88) u98 98),Z3280,Z3280⟩⟩,⟨⟨Z650,Z4426,Z650,Z650⟩,⟨Z1534,(R Z5192 u126 126),Z1534,Z1534⟩,⟨(R Z2645 u116 116),Z6572,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3465⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z4566 u36 36),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1813,Z5587,Z1813,Z1813⟩,⟨Z2850,Z6909,Z2850,Z2850⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3835,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u82 Z922 82),Z4608,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u101 Z1901 101),(R Z5630 u126 126),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2899,(R (R Z6979 u24 24) u88 88),Z2899,Z2899⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4138,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4908,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u108 Z2197 108),Z5813,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3172,Z7242,Z3172,Z3172⟩⟩,⟨⟨(R u27 Z518 27),Z4292,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1427 91),(R Z5113 u126 126),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2403,Z6273,Z2403,Z2403⟩,⟨Z3322,(R (R Z7685 u24 24) u88 88),Z3322,Z3322⟩⟩,⟨⟨(R Z694 u16 16),Z4468,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u91 Z1580 91),(R Z5273 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z6752 u24 24) u88 88),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u27 Z951 27),Z4640,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u101 Z1986 101),(R Z5689 u112 112),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u121 Z2938 121),Z7010,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z352,Z4168,Z352,Z352⟩,⟨(R Z1328 u18 18),(R Z4935 u126 126),(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨(R u108 Z2265 108),Z5961,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3240,(R (R Z7335 u24 24) u88 88),Z3240,Z3240⟩⟩,⟨⟨(R Z589 u44 44),Z4336,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1496,(R Z5146 u126 126),Z1496,Z1496⟩,⟨Z2449,(R (R Z6464 u24 24) u88 88),Z2449,Z2449⟩,⟨Z3378,(R Z7754 u98 98),Z3378,Z3378⟩⟩,⟨⟨(R u80 Z712 80),(R Z4508 u126 126),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R (R Z1631 u16 16) u24 24),Z5432,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R Z2777 u38 38),(R (R Z6826 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3649⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4058,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1029 82),(R (R Z4668 u112 112) u126 126),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u72 Z2047 72),(R Z5734 u112 112),(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨(R u57 Z2956 57),(R (R Z7110 u24 24) u88 88),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z437 65),Z4212,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1377 27),(R Z5017 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2311 101),(R (R Z6053 u24 24) u88 88),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3268,(R (R Z7634 u24 24) u88 88),Z3268,Z3268⟩⟩,⟨⟨Z618,(R Z4384 u36 36),Z618,Z618⟩,⟨Z1513,(R Z5174 u112 112),Z1513,Z1513⟩,⟨(R u82 Z2585 82),Z6497,(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3441,Z7807,Z3441,Z3441⟩⟩,⟨⟨(R u80 Z753 80),Z4542,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5492 u112 112) u126 126),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2824,Z6871,Z2824,Z2824⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4098,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1104 21),(R Z4704 u126 126),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z2138 u44 44),(R (R Z5771 u36 36) u112 112),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z3052,(R (R Z7176 u24 24) u88 88),Z3052,Z3052⟩⟩,⟨⟨Z484,Z4252,Z484,Z484⟩,⟨(R u27 Z1395 27),(R Z5078 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2351 u38 38),(R (R Z6186 u24 24) u88 88),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3284,(R (R Z7655 u24 24) u88 88),Z3284,Z3284⟩⟩,⟨⟨Z666,Z4434,Z666,Z666⟩,⟨Z1543,Z5235,Z1543,Z1543⟩,⟨(R u52 Z2651 52),Z6600,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3524⟩,⟨⟨(R u80 (R u72 Z814 72) 80),(R Z4574 u36 36),(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨Z1851,(R Z5591 u112 112),Z1851,Z1851⟩,⟨Z2856,Z6916,Z2856,Z2856⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3859,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 Z928 82),(R Z4616 u126 126),(R u82 Z928 82),(R u82 Z928 82)⟩,⟨Z1958,Z5639,Z1958,Z1958⟩,⟨(R (R Z2910 u88 88) u116 116),Z6986,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u72 Z287 72),Z4146,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1199 u88 88),(R Z4914 u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u108 Z2203 108),(R Z5847 u112 112),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3179,(R Z7256 u98 98),Z3179,Z3179⟩⟩,⟨⟨(R u91 Z548 91),Z4300,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1446,(R Z5120 u112 112),Z1446,Z1446⟩,⟨Z2420,(R (R Z6452 u24 24) u88 88),Z2420,Z2420⟩,⟨Z3331,(R Z7691 u98 98),Z3331,Z3331⟩⟩,⟨⟨(R u80 Z700 80),(R Z4476 u36 36),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u91 Z1590 91),Z5289,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u101 Z2738 101),Z6761,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3885,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z967 91),Z4648,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1997 101),Z5699,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2942 121),Z7022,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u72 Z386 72),Z4178,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u82 Z1344 82),(R Z4984 u112 112),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R (R u108 Z2272 108) u112 112),(R (R Z5982 u24 24) u88 88),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨Z3251,(R (R Z7341 u24 24) u88 88),Z3251,Z3251⟩⟩,⟨⟨Z593,Z4346,Z593,Z593⟩,⟨Z1501,(R Z5151 u36 36),Z1501,Z1501⟩,⟨(R (R Z2461 u16 16) u44 44),(R (R Z6473 u24 24) u88 88),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨Z3385,(R Z7761 u98 98),Z3385,Z3385⟩⟩,⟨⟨Z716,(R Z4516 u36 36),Z716,Z716⟩,⟨(R u80 Z1644 80),Z5443,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2786,Z6833,Z2786,Z2786⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4074,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 Z1046 21),Z4676,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u57 Z2076 57),Z5743,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2980 121),(R (R Z7116 u24 24) u88 88),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4220,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1381 91),(R Z5034 u126 126),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2320 101),Z6058,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3272,(R (R Z7640 u24 24) u88 88),Z3272,Z3272⟩⟩,⟨⟨Z630,(R Z4396 u112 112),Z630,Z630⟩,⟨Z1517,Z5178,Z1517,Z1517⟩,⟨(R u52 Z2600 52),Z6513,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3447,Z7840,Z3447,Z3447⟩⟩,⟨⟨(R u80 Z758 80),Z4550,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1787 u36 36),Z5505,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2831,Z6896,Z2831,Z2831⟩,Z3722⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4110,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u82 Z1139 82),(R Z4714 u126 126),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u108 Z2144 108),(R Z5775 u36 36),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u108 Z3097 108),Z7182,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z495,Z4264,Z495,Z495⟩,⟨(R u27 Z1399 27),Z5089,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2377 u102 102) u112 112),Z6197,(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,⟨Z3297,(R (R Z7661 u24 24) u88 88),Z3297,Z3297⟩⟩,⟨⟨Z671,(R Z4444 u112 112),Z671,Z671⟩,⟨(R Z1551 u126 126),Z5243,(R Z1551 u126 126),(R Z1551 u126 126)⟩,⟨(R u52 Z2658 52),Z6714,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3566⟩,⟨⟨(R (R u80 Z826 80) u112 112),(R (R Z4582 u36 36) u126 126),(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨(R u37 Z1879 37),(R Z5596 u126 126),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u52 Z2860 52),Z6923,(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z932 82),(R Z4624 u112 112),(R u82 Z932 82),(R u82 Z932 82)⟩,⟨(R u37 Z1962 37),Z5659,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2918 57),(R Z6996 u98 98),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z320,Z4154,Z320,Z320⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4923,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2251 108),(R Z5851 u112 112),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3183,Z7267,Z3183,Z3183⟩⟩,⟨⟨(R u91 Z558 91),(R Z4308 u126 126),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u21 Z1467 21),Z5127,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R Z2430 u112 112),(R (R (R Z6456 u24 24) u88 88) u98 98),(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3351,(R Z7735 u98 98),Z3351,Z3351⟩⟩,⟨⟨Z704,(R Z4486 u112 112),Z704,Z704⟩,⟨(R u91 Z1597 91),(R (R Z5296 u112 112) u126 126),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2755,Z6771,Z2755,Z2755⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3899,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z979 91),(R Z4656 u112 112),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2009,(R (R Z5710 u36 36) u112 112),Z2009,Z2009⟩,⟨(R u57 Z2947 57),Z7030,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4186,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u82 Z1350 82),Z4993,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2276,(R Z5992 u98 98),Z2276,Z2276⟩,⟨Z3259,(R Z7356 u98 98),Z3259,Z3259⟩⟩,⟨⟨(R u80 Z602 80),Z4358,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1505,(R Z5158 u112 112),Z1505,Z1505⟩,⟨(R u121 Z2529 121),(R (R Z6485 u24 24) u88 88),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3403,Z7771,Z3403,Z3403⟩⟩,⟨⟨Z735,Z4524,Z735,Z735⟩,⟨Z1659,(R Z5457 u112 112),Z1659,Z1659⟩,⟨(R (R Z2803 u102 102) u126 126),(R Z6843 u98 98),(R (R Z2803 u102 102) u126 126),(R (R Z2803 u102 102) u126 126)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4082 u36 36),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1060 21),Z4684,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R u121 Z2102 121),(R Z5750 u126 126),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7128 u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z463,(R Z4228 u112 112),Z463,Z463⟩,⟨(R u91 Z1385 91),Z5059,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2330,(R (R Z6121 u24 24) u88 88),Z2330,Z2330⟩,⟨Z3276,(R (R (R Z7644 u24 24) u88 88) u98 98),Z3276,Z3276⟩⟩,⟨⟨(R Z642 u5 5),(R Z4414 u126 126),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1527,(R Z5188 u126 126),Z1527,Z1527⟩,⟨Z2639,(R Z6546 u98 98),Z2639,Z2639⟩,Z3456⟩,⟨⟨Z768,(R Z4558 u36 36),Z768,Z768⟩,⟨Z1799,Z5529,Z1799,Z1799⟩,⟨Z2840,(R (R Z6905 u24 24) u88 88),Z2840,Z2840⟩,Z3746⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4120,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1148,(R Z4724 u126 126),Z1148,Z1148⟩,⟨(R u108 Z2156 108),(R Z5780 u36 36),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z3112 57),(R (R Z7229 u24 24) u88 88),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z504,(R Z4276 u36 36),Z504,Z504⟩,⟨(R u27 Z1403 27),(R Z5095 u112 112),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2382,Z6221,Z2382,Z2382⟩,⟨(R Z3312 u126 126),(R (R Z7666 u24 24) u88 88),(R Z3312 u126 126),(R Z3312 u126 126)⟩⟩,⟨⟨Z679,Z4452,Z679,Z679⟩,⟨(R u27 Z1558 27),Z5249,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 (R Z2668 u36 36) 52),(R Z6721 u98 98),(R u52 (R Z2668 u36 36) 52),(R u52 (R Z2668 u36 36) 52)⟩,Z3574⟩,⟨⟨(R u82 Z910 82),Z4590,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u37 Z1885 37),(R Z5606 u126 126),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2867,Z6930,Z2867,Z2867⟩,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3824,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z918 82),Z4600,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u101 Z1897 101),(R Z5616 u36 36),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2887,(R (R Z6974 u24 24) u88 88),Z2887,Z2887⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4134,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1168,Z4904,Z1168,Z1168⟩,⟨(R Z2193 u44 44),(R (R Z5788 u36 36) u126 126),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z3149 121),(R (R Z7236 u24 24) u88 88),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z510,(R Z4286 u112 112),Z510,Z510⟩,⟨(R u91 Z1424 91),Z5107,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2392,Z6257,Z2392,Z2392⟩,⟨Z3317,(R (R Z7679 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z690,(R Z4462 u126 126),Z690,Z690⟩,⟨(R u27 Z1570 27),(R Z5256 u126 126),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u37 Z2712 37),Z6730,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z941 27),Z4634,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1973 37),(R Z5671 u36 36),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2933 121),Z7003,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z326 u5 5),(R Z4163 u112 112),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4930 u112 112),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2259 108),(R Z5871 u126 126),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3233,(R (R Z7332 u24 24) u88 88),Z3233,Z3233⟩⟩,⟨⟨(R Z586 u16 16),Z4324,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1489,(R Z5138 u36 36),Z1489,Z1489⟩,⟨Z2437,(R (R Z6461 u24 24) u88 88),Z2437,Z2437⟩,⟨Z3373,(R Z7743 u98 98),Z3373,Z3373⟩⟩,⟨⟨(R u80 Z709 80),Z4502,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R Z1628 u24 24),(R Z5379 u36 36),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2771,(R (R Z6821 u24 24) u88 88),Z2771,Z2771⟩,Z3642⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4054,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u52 Z999 52),(R Z4664 u112 112),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R (R Z2035 u8 8) u38 38),Z5721,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u57 Z2953 57),(R (R Z7107 u24 24) u88 88),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z417 1),Z4200,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1365 27),(R Z5002 u36 36),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2304 101),Z6009,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3265,Z7383,Z3265,Z3265⟩⟩,⟨⟨(R u80 Z608 80),Z4374,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1510,Z5171,Z1510,Z1510⟩,⟨(R u52 Z2553 52),(R (R Z6490 u24 24) u88 88),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3434,Z7786,Z3434,Z3434⟩⟩,⟨⟨(R Z749 u16 16),Z4536,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z5466 u36 36) u112 112),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2810,Z6855,Z2810,Z2810⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4092,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4696,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z2122,(R Z5767 u36 36),Z2122,Z2122⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7150,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z475,(R Z4246 u126 126),Z475,Z475⟩,⟨(R u91 Z1391 91),Z5068,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2345,Z6136,Z2345,Z2345⟩,⟨Z3281,(R (R (R Z7651 u24 24) u88 88) u98 98),Z3281,Z3281⟩⟩,⟨⟨Z660,Z4428,Z660,Z660⟩,⟨Z1537,Z5207,Z1537,Z1537⟩,⟨Z2646,Z6580,Z2646,Z2646⟩,Z3517⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z4568 u36 36),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1814,(R Z5588 u36 36),Z1814,Z1814⟩,⟨Z2853,Z6911,Z2853,Z2853⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3841,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u82 Z924 82),Z4610,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u101 Z1902 101),(R Z5634 u112 112),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R Z6980 u24 24) u88 88),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4140,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4909,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u108 Z2198 108),(R Z5814 u126 126),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3173,(R Z7251 u98 98),Z3173,Z3173⟩⟩,⟨⟨(R u27 Z522 27),Z4294,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1428 91),Z5115,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2404,(R (R Z6449 u24 24) u88 88),Z2404,Z2404⟩,⟨Z3323,(R (R Z7686 u24 24) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R Z697 u16 16),Z4470,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u91 Z1584 91),(R Z5276 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 Z2729 101),(R Z6754 u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u27 Z954 27),(R Z4642 u126 126),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1987 101),(R (R Z5691 u112 112) u126 126),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u121 Z2939 121),Z7011,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u72 Z380 72),Z4170,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1329 u18 18),Z4979,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u108 Z2269 108),Z5962,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3245,(R (R Z7337 u24 24) u88 88),Z3245,Z3245⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4340,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R Z1498 u85 85),Z5147,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z6469 u24 24) u88 88),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3380,(R Z7756 u98 98),Z3380,Z3380⟩⟩,⟨⟨(R u80 Z713 80),Z4510,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R (R Z1632 u16 16) u24 24),(R Z5436 u112 112),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R Z2778 u38 38),(R (R Z6827 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3651⟩⟩,⟨⟨⟨Z88,Z4060,Z88,Z88⟩,⟨(R (R Z1040 u88 88) u116 116),(R Z4670 u112 112),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u72 Z2056 72),(R Z5735 u112 112),(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R u121 Z2974 121),(R (R Z7112 u24 24) u88 88),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4214 u36 36),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1378 91),(R (R Z5019 u36 36) u126 126),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2313 101),(R (R Z6054 u24 24) u88 88),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3269,(R (R Z7635 u24 24) u88 88),Z3269,Z3269⟩⟩,⟨⟨Z621,Z4388,Z621,Z621⟩,⟨Z1514,(R Z5175 u112 112),Z1514,Z1514⟩,⟨(R (R Z2588 u98 98) u116 116),Z6498,(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3443,Z7809,Z3443,Z3443⟩⟩,⟨⟨(R u80 Z754 80),Z4544,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R Z1737 u38 38),(R Z5493 u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2827,(R (R Z6889 u24 24) u88 88),Z2827,Z2827⟩,Z3716⟩⟩,⟨⟨⟨Z141,Z4100,Z141,Z141⟩,⟨(R u21 Z1105 21),Z4708,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z2140 u44 44),(R (R (R Z5772 u36 36) u112 112) u126 126),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R Z3075 u44 44),Z7177,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z488,Z4256,Z488,Z488⟩,⟨(R u27 Z1396 27),Z5082,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2353 u38 38),(R (R Z6187 u24 24) u88 88),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3285,(R (R Z7657 u24 24) u88 88),Z3285,Z3285⟩⟩,⟨⟨Z668,Z4436,Z668,Z668⟩,⟨(R Z1548 u126 126),(R Z5237 u36 36),(R Z1548 u126 126),(R Z1548 u126 126)⟩,⟨(R u52 Z2652 52),Z6606,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3525⟩,⟨⟨(R u80 Z815 80),(R Z4576 u36 36),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u108 Z1853 108),Z5593,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2857,(R (R Z6920 u24 24) u88 88),Z2857,Z2857⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3860,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u82 Z929 82),Z4618,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u37 Z1959 37),(R Z5648 u126 126),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R Z2911 u88 88) u116 116),Z6990,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨(R Z298 u102 102),Z4148,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1200 u85 85),Z4916,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2205 108),(R (R Z5848 u112 112) u126 126),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3180,Z7259,Z3180,Z3180⟩⟩,⟨⟨(R u91 Z550 91),Z4302,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1447,Z5122,Z1447,Z1447⟩,⟨Z2425,(R (R (R Z6453 u24 24) u88 88) u98 98),Z2425,Z2425⟩,⟨Z3337,(R Z7696 u98 98),Z3337,Z3337⟩⟩,⟨⟨(R u80 Z701 80),Z4478,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u91 Z1591 91),(R Z5290 u126 126),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 Z2740 101),(R (R Z6767 u24 24) u88 88),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z971 91),(R Z4650 u112 112),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1998 101),(R Z5703 u126 126),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2943 121),Z7026,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4180,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1345,Z4988,Z1345,Z1345⟩,⟨(R u108 Z2273 108),(R (R Z5984 u24 24) u88 88),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3252,(R (R Z7342 u24 24) u88 88),Z3252,Z3252⟩⟩,⟨⟨(R u108 Z595 108),Z4348,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1502,(R Z5154 u36 36),Z1502,Z1502⟩,⟨(R u57 Z2490 57),(R (R Z6474 u24 24) u88 88),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3386,(R Z7762 u98 98),Z3386,Z3386⟩⟩,⟨⟨Z717,Z4518,Z717,Z717⟩,⟨(R u80 Z1648 80),(R Z5447 u112 112),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2792,(R Z6839 u98 98),Z2792,Z2792⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4076,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1053 21),Z4678,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u121 Z2093 121),Z5747,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2981 121),(R (R Z7117 u24 24) u88 88),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z455,Z4222,Z455,Z455⟩,⟨(R u91 Z1382 91),(R Z5038 u112 112),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2322 101),Z6068,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3273,(R (R Z7641 u24 24) u88 88),Z3273,Z3273⟩⟩,⟨⟨Z634,Z4398,Z634,Z634⟩,⟨Z1518,Z5180,Z1518,Z1518⟩,⟨Z2620,(R Z6536 u98 98),Z2620,Z2620⟩,Z3449⟩,⟨⟨(R u80 Z759 80),Z4552,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R Z1788 u36 36),(R Z5506 u126 126),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2834,Z6898,Z2834,Z2834⟩,Z3724⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4112,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u82 Z1140 82),(R Z4716 u126 126),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u108 Z2147 108),(R Z5776 u36 36),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R Z3100 u116 116),Z7187,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z497,Z4266,Z497,Z497⟩,⟨(R u27 Z1400 27),Z5090,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R (R Z2379 u102 102) u112 112) u126 126),Z6201,(R (R (R Z2379 u102 102) u112 112) u126 126),(R (R (R Z2379 u102 102) u112 112) u126 126)⟩,⟨Z3299,(R (R Z7662 u24 24) u88 88),Z3299,Z3299⟩⟩,⟨⟨Z676,Z4446,Z676,Z676⟩,⟨(R Z1552 u126 126),Z5244,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u52 Z2660 52),Z6715,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3569⟩,⟨⟨Z830,(R (R Z4584 u36 36) u126 126),Z830,Z830⟩,⟨(R u37 Z1880 37),(R Z5598 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2862,Z6924,Z2862,Z2862⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u82 Z933 82),Z4626,(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R u37 Z1969 37),(R Z5661 u126 126),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2924 57),(R Z6998 u98 98),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4156,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4924,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2252 108),(R (R Z5852 u112 112) u126 126),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3184,Z7271,Z3184,Z3184⟩⟩,⟨⟨Z560,Z4310,Z560,Z560⟩,⟨Z1470,(R Z5128 u36 36),Z1470,Z1470⟩,⟨(R Z2431 u112 112),(R (R Z6457 u24 24) u88 88),(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3352,(R Z7738 u98 98),Z3352,Z3352⟩⟩,⟨⟨Z705,(R Z4488 u112 112),Z705,Z705⟩,⟨(R u91 Z1598 91),Z5319,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2758,Z6773,Z2758,Z2758⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3907,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z980 91),(R Z4658 u112 112),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2011,(R Z5713 u36 36),Z2011,Z2011⟩,⟨(R u57 Z2949 57),(R (R Z7041 u24 24) u88 88),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4188,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u82 Z1351 82),Z4994,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u37 Z2278 37),Z5993,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3260,(R Z7359 u98 98),Z3260,Z3260⟩⟩,⟨⟨(R u80 Z603 80),Z4360,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1506,Z5162,Z1506,Z1506⟩,⟨Z2537,(R (R Z6486 u24 24) u88 88),Z2537,Z2537⟩,⟨Z3415,Z7774,Z3415,Z3415⟩⟩,⟨⟨Z738,(R Z4526 u112 112),Z738,Z738⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5460,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2804 u102 102) u126 126),(R Z6845 u98 98),(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4084 u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z4686 u126 126),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u121 Z2106 121),Z5751,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7136 u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z466,Z4230,Z466,Z466⟩,⟨(R u91 Z1387 91),Z5060,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2335,(R (R Z6122 u24 24) u88 88),Z2335,Z2335⟩,⟨Z3277,(R (R (R Z7646 u24 24) u88 88) u98 98),Z3277,Z3277⟩⟩,⟨⟨(R Z643 u5 5),(R Z4416 u126 126),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1528,Z5189,Z1528,Z1528⟩,⟨(R Z2641 u116 116),(R Z6558 u98 98),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3460⟩,⟨⟨Z770,(R Z4560 u36 36),Z770,Z770⟩,⟨Z1800,(R Z5545 u36 36),Z1800,Z1800⟩,⟨Z2841,Z6906,Z2841,Z2841⟩,Z3749⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4122,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u21 Z1160 21),Z4726,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u108 Z2159 108),(R Z5783 u36 36),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z3123 57),(R (R Z7230 u24 24) u88 88),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z506,Z4278,Z506,Z506⟩,⟨(R u27 Z1404 27),Z5098,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2383,(R (R Z6245 u24 24) u88 88),Z2383,Z2383⟩,⟨(R (R Z3313 u112 112) u126 126),(R (R Z7673 u24 24) u88 88),(R (R Z3313 u112 112) u126 126),(R (R Z3313 u112 112) u126 126)⟩⟩,⟨⟨Z680,Z4454,Z680,Z680⟩,⟨(R u27 Z1559 27),(R Z5251 u112 112),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 (R Z2672 u36 36) 52),Z6722,(R u52 (R Z2672 u36 36) 52),(R u52 (R Z2672 u36 36) 52)⟩,Z3575⟩,⟨⟨(R u82 Z911 82),Z4592,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5608 u36 36),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u52 Z2870 52),Z6931,(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3825,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 Z920 82),Z4604,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u101 Z1898 101),Z5621,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2888,(R (R Z6976 u24 24) u88 88),Z2888,Z2888⟩⟩,⟨⟨Z247,Z4135,Z247,Z247⟩,⟨Z1193,Z4905,Z1193,Z1193⟩,⟨(R Z2194 u44 44),(R Z5799 u112 112),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z3150 121),(R (R Z7237 u24 24) u88 88),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z511,(R Z4288 u112 112),Z511,Z511⟩,⟨(R u91 Z1425 91),(R Z5108 u112 112),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2395,Z6261,Z2395,Z2395⟩,⟨Z3319,(R (R Z7680 u24 24) u88 88),Z3319,Z3319⟩⟩,⟨⟨Z691,(R Z4464 u126 126),Z691,Z691⟩,⟨(R u27 Z1571 27),(R Z5258 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u37 Z2714 37),(R (R Z6736 u24 24) u88 88),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3876,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z945 27),Z4636,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1974 37),Z5675,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2934 121),Z7004,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u72 Z332 72),(R Z4164 u112 112),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4932,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2263 108),Z5874,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3234,(R (R (R Z7333 u24 24) u88 88) u98 98),Z3234,Z3234⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4328,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R Z1494 u85 85),(R Z5141 u112 112),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2438,(R (R Z6462 u24 24) u88 88),Z2438,Z2438⟩,⟨Z3375,(R Z7746 u98 98),Z3375,Z3375⟩⟩,⟨⟨(R u80 Z710 80),Z4504,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R Z1629 u16 16),(R Z5421 u36 36),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2774 u38 38),(R (R Z6823 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4055,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u52 Z1009 52),(R (R Z4666 u112 112) u126 126),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R Z5723 u126 126),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2954 57),(R (R (R Z7108 u24 24) u88 88) u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z429,Z4202,Z429,Z429⟩,⟨(R u27 Z1369 27),(R Z5013 u36 36),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u101 Z2307 101),Z6030,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3266,Z7387,Z3266,Z3266⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4378,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1511,(R Z5172 u112 112),Z1511,Z1511⟩,⟨(R Z2566 u18 18),(R (R Z6491 u24 24) u88 88),(R Z2566 u18 18),(R Z2566 u18 18)⟩,⟨Z3437,Z7789,Z3437,Z3437⟩⟩,⟨⟨(R u80 Z751 80),Z4538,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5490 u112 112),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2813,Z6857,Z2813,Z2813⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4094 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1095,Z4700,Z1095,Z1095⟩,⟨Z2134,(R (R Z5768 u36 36) u112 112),Z2134,Z2134⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7158,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z478,(R Z4248 u126 126),Z478,Z478⟩,⟨(R u91 Z1393 91),Z5072,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2348,Z6169,Z2348,Z2348⟩,⟨Z3282,(R (R Z7652 u24 24) u88 88),Z3282,Z3282⟩⟩,⟨⟨Z663,(R Z4430 u36 36),Z663,Z663⟩,⟨Z1538,Z5223,Z1538,Z1538⟩,⟨(R u52 Z2648 52),Z6581,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3519⟩,⟨⟨(R u80 Z809 80),(R Z4570 u36 36),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1817,Z5589,Z1817,Z1817⟩,⟨Z2854,Z6912,Z2854,Z2854⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z926 82),Z4612,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R u101 Z1903 101),(R (R Z5636 u112 112) u126 126),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z2908 u88 88) u116 116),(R (R Z6981 u24 24) u88 88),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4142,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z4911 u36 36),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u108 Z2200 108),(R Z5816 u126 126),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨Z3174,(R Z7254 u98 98),Z3174,Z3174⟩⟩,⟨⟨(R u27 Z531 27),Z4296,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1429 91),Z5116,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2406,(R (R Z6450 u24 24) u88 88),Z2406,Z2406⟩,⟨Z3326,(R (R Z7687 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u80 Z698 80),Z4472,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u91 Z1585 91),(R Z5278 u112 112),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u101 Z2732 101),Z6755,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z956 27),(R Z4644 u126 126),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R u101 Z1995 101),(R Z5692 u112 112),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2940 121),Z7014,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4172,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1330,(R Z4981 u36 36),Z1330,Z1330⟩,⟨(R (R u108 Z2270 108) u112 112),Z5965,(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨Z3246,(R (R Z7338 u24 24) u88 88),Z3246,Z3246⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4342 u112 112),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R Z1499 u85 85),(R Z5148 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R Z6470 u24 24) u88 88),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3382,(R Z7758 u98 98),Z3382,Z3382⟩⟩,⟨⟨Z714,Z4512,Z714,Z714⟩,⟨(R u80 Z1635 80),Z5439,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2779 u38 38),(R (R Z6828 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4066,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1043 21),(R Z4672 u112 112),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R (R Z2058 u102 102) u112 112),(R (R Z5736 u112 112) u126 126),(R (R Z2058 u102 102) u112 112),(R (R Z2058 u102 102) u112 112)⟩,⟨(R u121 Z2975 121),(R (R Z7113 u24 24) u88 88),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4216 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1379 91),(R Z5020 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2316 101),(R (R Z6055 u24 24) u88 88),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3270,(R (R Z7637 u24 24) u88 88),Z3270,Z3270⟩⟩,⟨⟨Z622,Z4390,Z622,Z622⟩,⟨Z1515,(R (R Z5176 u112 112) u126 126),Z1515,Z1515⟩,⟨Z2594,Z6501,Z2594,Z2594⟩,⟨Z3445,Z7810,Z3445,Z3445⟩⟩,⟨⟨(R u80 Z755 80),(R Z4546 u126 126),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1765,Z5500,Z1765,Z1765⟩,⟨Z2829,(R Z6891 u98 98),Z2829,Z2829⟩,Z3718⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4104,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1115,Z4710,Z1115,Z1115⟩,⟨(R Z2141 u44 44),(R (R Z5773 u36 36) u112 112),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u108 Z3090 108),(R Z7178 u98 98),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z491,Z4258,Z491,Z491⟩,⟨(R u27 Z1397 27),Z5083,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2354 u38 38),(R (R Z6188 u24 24) u88 88),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3288,(R (R Z7658 u24 24) u88 88),Z3288,Z3288⟩⟩,⟨⟨Z669,Z4438,Z669,Z669⟩,⟨(R Z1549 u126 126),Z5238,(R Z1549 u126 126),(R Z1549 u126 126)⟩,⟨(R u52 Z2654 52),Z6618,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3563⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z4578 u36 36),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u108 Z1862 108),Z5594,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2858,Z6921,Z2858,Z2858⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 Z930 82),Z4620,(R u82 Z930 82),(R u82 Z930 82)⟩,⟨(R u37 Z1960 37),Z5649,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2915 57),(R Z6992 u98 98),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z300,(R Z4150 u36 36),Z300,Z300⟩,⟨Z1254,(R Z4919 u126 126),Z1254,Z1254⟩,⟨Z2209,(R Z5849 u112 112),Z2209,Z2209⟩,⟨Z3181,Z7264,Z3181,Z3181⟩⟩,⟨⟨(R u91 Z554 91),Z4304,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u21 Z1455 21),Z5124,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2427,(R (R (R Z6454 u24 24) u88 88) u98 98),Z2427,Z2427⟩,⟨Z3339,Z7699,Z3339,Z3339⟩⟩,⟨⟨Z702,Z4482,Z702,Z702⟩,⟨(R u91 Z1592 91),(R Z5293 u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2753,(R Z6769 u98 98),Z2753,Z2753⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3887,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z973 91),(R Z4652 u112 112),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1999 101),(R Z5705 u126 126),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2945 121),Z7028,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4182 u126 126),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u82 Z1347 82),(R Z4989 u126 126),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R (R u108 Z2274 108) u112 112),Z5985,(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨Z3257,Z7347,Z3257,Z3257⟩⟩,⟨⟨(R u80 Z596 80),Z4352,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1503,(R (R Z5155 u36 36) u126 126),Z1503,Z1503⟩,⟨(R u121 Z2516 121),(R (R Z6482 u24 24) u88 88),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3388,(R Z7766 u98 98),Z3388,Z3388⟩⟩,⟨⟨Z722,Z4520,Z722,Z722⟩,⟨(R u80 Z1651 80),Z5450,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R Z2800 u102 102) u126 126),(R Z6840 u98 98),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4078,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1055 21),Z4680,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u121 Z2096 121),(R Z5748 u126 126),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2982 121),Z7119,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z459,Z4224,Z459,Z459⟩,⟨(R u91 Z1383 91),(R Z5039 u112 112),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2325,Z6070,Z2325,Z2325⟩,⟨Z3274,(R (R Z7642 u24 24) u88 88),Z3274,Z3274⟩⟩,⟨⟨(R Z639 u5 5),Z4410,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1519,Z5184,Z1519,Z1519⟩,⟨Z2632,(R Z6538 u98 98),Z2632,Z2632⟩,Z3451⟩,⟨⟨(R u80 Z760 80),(R Z4554 u36 36),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R Z1789 u36 36),Z5507,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2837,Z6899,Z2837,Z2837⟩,Z3742⟩⟩,⟨⟨⟨Z177,(R Z4114 u126 126),Z177,Z177⟩,⟨Z1141,Z4720,Z1141,Z1141⟩,⟨Z2150,(R Z5778 u36 36),Z2150,Z2150⟩,⟨Z3105,(R (R Z7227 u24 24) u88 88),Z3105,Z3105⟩⟩,⟨⟨Z499,Z4270,Z499,Z499⟩,⟨(R u27 Z1401 27),Z5091,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2380 u102 102) u126 126),Z6202,(R (R Z2380 u102 102) u126 126),(R (R Z2380 u102 102) u126 126)⟩,⟨Z3308,(R (R Z7664 u24 24) u88 88),Z3308,Z3308⟩⟩,⟨⟨Z677,Z4448,Z677,Z677⟩,⟨Z1553,(R Z5245 u126 126),Z1553,Z1553⟩,⟨(R u52 Z2662 52),(R (R Z6719 u24 24) u88 88),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3570⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R Z4586 u36 36),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u37 Z1882 37),(R Z5601 u112 112),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u52 Z2864 52),Z6926,(R u52 Z2864 52),(R u52 Z2864 52)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z934 82),Z4628,(R u82 Z934 82),(R u82 Z934 82)⟩,⟨(R u37 Z1970 37),(R Z5666 u36 36),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2929 57),(R Z6999 u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4158,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4925,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2253 108),(R Z5858 u126 126),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3211,Z7278,Z3211,Z3211⟩⟩,⟨⟨Z565,Z4312,Z565,Z565⟩,⟨Z1476,(R Z5131 u112 112),Z1476,Z1476⟩,⟨(R Z2432 u112 112),(R (R Z6458 u24 24) u88 88),(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3353,(R Z7739 u98 98),Z3353,Z3353⟩⟩,⟨⟨Z706,Z4490,Z706,Z706⟩,⟨Z1603,(R Z5376 u36 36),Z1603,Z1603⟩,⟨Z2764,(R (R Z6818 u24 24) u88 88),Z2764,Z2764⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3931,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z982 91),(R Z4659 u112 112),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z2032 u36 36) u38 38),(R Z5714 u36 36),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R u57 Z2950 57),Z7047,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4194,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u82 Z1353 82),(R Z4995 u112 112),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u37 Z2281 37),Z5996,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3262,(R Z7361 u98 98),Z3262,Z3262⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R Z4362 u126 126),(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1507,(R Z5165 u112 112),Z1507,Z1507⟩,⟨Z2541,(R (R Z6487 u24 24) u88 88),Z2541,Z2541⟩,⟨Z3417,Z7775,Z3417,Z3417⟩⟩,⟨⟨Z739,(R Z4528 u112 112),Z739,Z739⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5461,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2805 u102 102) u126 126),(R Z6846 u98 98),(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4086,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z4688 u126 126),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u121 Z2109 121),(R (R Z5754 u36 36) u112 112),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7140,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z471,Z4236,Z471,Z471⟩,⟨(R u91 Z1388 91),Z5061,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2336,(R (R Z6123 u24 24) u88 88),Z2336,Z2336⟩,⟨Z3278,(R (R (R Z7647 u24 24) u88 88) u98 98),Z3278,Z3278⟩⟩,⟨⟨(R Z644 u5 5),Z4422,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1531,(R Z5190 u126 126),Z1531,Z1531⟩,⟨(R Z2642 u116 116),Z6569,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3462⟩,⟨⟨Z776,(R (R Z4562 u36 36) u112 112),Z776,Z776⟩,⟨Z1811,(R Z5546 u36 36),Z1811,Z1811⟩,⟨Z2843,(R Z6907 u98 98),Z2843,Z2843⟩,Z3750⟩⟩,⟨⟨⟨Z191,Z4124,Z191,Z191⟩,⟨(R u21 Z1162 21),Z4728,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2162,(R (R Z5784 u36 36) u126 126),Z2162,Z2162⟩,⟨(R u121 Z3142 121),(R (R Z7232 u24 24) u88 88),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z507,Z4280,Z507,Z507⟩,⟨(R u91 Z1421 91),Z5099,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2386,(R (R Z6246 u24 24) u88 88),Z2386,Z2386⟩,⟨(R (R Z3314 u112 112) u126 126),(R (R Z7675 u24 24) u88 88),(R (R Z3314 u112 112) u126 126),(R (R Z3314 u112 112) u126 126)⟩⟩,⟨⟨Z681,Z4456,Z681,Z681⟩,⟨(R u27 Z1560 27),Z5252,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2700,Z6723,Z2700,Z2700⟩,Z3578⟩,⟨⟨(R u82 Z913 82),(R Z4594 u112 112),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u101 Z1894 101),(R (R Z5610 u36 36) u112 112),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u52 Z2871 52),(R (R Z6971 u24 24) u88 88),(R u52 Z2871 52),(R u52 Z2871 52)⟩,Z3816⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33445 ok33445)
