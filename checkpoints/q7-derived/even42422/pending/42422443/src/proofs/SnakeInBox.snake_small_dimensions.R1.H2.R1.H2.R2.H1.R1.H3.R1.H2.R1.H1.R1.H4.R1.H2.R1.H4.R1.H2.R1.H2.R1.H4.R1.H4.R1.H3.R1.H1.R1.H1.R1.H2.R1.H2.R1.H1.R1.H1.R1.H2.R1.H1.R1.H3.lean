import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s24152 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1134990678310223896) (lf 90119) (lf 90119)) (node (lf 97318524477583) (lf 954855489643642920) (lf 97318524477583) (lf 97318524477583)) (node (lf 1098999269653364932) (lf 16577495108) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1693419988264583224) (lf 12617515068) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 3020005381) (lf 900827139401121836) (lf 3020005381) (lf 3020005381)) (node (lf 1515687) (lf 9150611968144450551838) (lf 1515687) (lf 1515687)) (node (lf 1826911) (lf 9529573388) (lf 1826911) (lf 1826911)) (lf 3252619)) (node (node (lf 761883) (lf 954865384912748602) (lf 761883) (lf 761883)) (node (lf 106115557138605) (lf 9371954890327439704108) (lf 106115557138605) (lf 106115557138605)) (node (lf 13208400242012120989734) (lf 107760730013708) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3342661)) (node (node (lf 8412526040113556504708) (lf 1135023663659057236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120437257) (lf 135798812934152) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203907735727) (lf 12616957984) (lf 140203907735727) (lf 140203907735727)) (lf 3408255))) (node (node (node (lf 1597603) (lf 1008893187278503966) (lf 1597603) (lf 1597603)) (node (lf 35737416605737) (lf 1135002773273673774) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711868617) (lf 16576938054) (lf 16711868617) (lf 16711868617)) (node (lf 17114816699) (lf 7231970450385677025328) (lf 17114816699) (lf 17114816699))) (node (node (lf 96766755192968) (lf 878300895061114926) (lf 96766755192968) (lf 96766755192968)) (node (lf 8120639541) (lf 9297996775047603634216) (lf 8120639541) (lf 8120639541)) (node (lf 9371950412022486253726) (lf 999883785980035084) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3326221)) (node (node (lf 34636831121423) (lf 1144021520219095098) (lf 34636831121423) (lf 34636831121423)) (node (lf 4228243487) (lf 1080987067548958766) (lf 4228243487) (lf 4228243487)) (node (lf 16711983305) (lf 9529720846) (lf 16711983305) (lf 16711983305)) (lf 3408215)) (node (node (lf 26940786663433) (lf 1026943869671735392) (lf 26940786663433) (lf 26940786663433)) (node (lf 1794255) (lf 7986216972) (lf 1794255) (lf 1794255)) (node (lf 958547) (lf 990899676335603744) (lf 958547) (lf 958547)) (lf 105562781081664))) (node (node (node (lf 1006706695) (lf 878300894658461736) (lf 1006706695) (lf 1006706695)) (node (lf 106114751733905) (lf 1144030863249358932) (lf 106114751733905) (lf 106114751733905)) (node (lf 1117010369560772760) (lf 1071931485486940168) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 1139548161054703836) (lf 999906878006476868) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 2080579607) (lf 131954482987054) (lf 2080579607) (lf 2080579607)) (node (lf 94905178124558541550665754) (lf 1117024660258488360) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7181492323) (lf 792723697592205324) (lf 7181492323) (lf 7181492323)) (lf 3408169)) (node (node (lf 999903581552459918) (lf 1116999922857476160) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115691421873) (lf 9371900862525073948744) (lf 106115691421873) (lf 106115691421873)) (node (lf 8255299691) (lf 846761396367786010) (lf 8255299691) (lf 8255299691)) (lf 3457383)) (node (node (lf 11342749833) (lf 1117018065000661092) (lf 11342749833) (lf 11342749833)) (node (lf 7449747535) (lf 98416626106394) (lf 7449747535) (lf 7449747535)) (node (lf 9224480056518695862450) (lf 103365099356196) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 136349106659448))) (node (node (node (lf 92919001325703) (lf 1035935127954047016) (lf 92919001325703) (lf 92919001325703)) (node (lf 1466531) (lf 1135043455203901560) (lf 1466531) (lf 1466531)) (node (lf 14967070875) (lf 8117306057544056471560) (lf 14967070875) (lf 14967070875)) (lf 1148555360443547838)) (node (node (lf 12416393353) (lf 1008913530995081268) (lf 12416393353) (lf 12416393353)) (node (lf 4094124077) (lf 1080973873275011116) (lf 4094124077) (lf 4094124077)) (node (lf 130307497681061) (lf 14898937868) (lf 130307497681061) (lf 130307497681061)) (lf 3424567)) (node (node (lf 24741763391523) (lf 1135017066589290568) (lf 24741763391523) (lf 24741763391523)) (node (lf 11953940559313576148996) (lf 1135039061720793172) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132507057627309) (lf 7231970438291049119770) (lf 132507057627309) (lf 132507057627309)) (lf 3408249)) (node (node (lf 103915728511141) (lf 139654084452478) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107619411) (lf 130849266098208) (lf 6107619411) (lf 6107619411)) (node (lf 16980549845) (lf 90168543985700) (lf 16980549845) (lf 16980549845)) (lf 864774700667502616)))) (node (node (node (node (lf 1204357) (lf 756691608145297438) (lf 1204357) (lf 1204357)) (node (lf 131403519221903) (lf 783720902826508332) (lf 131403519221903) (lf 131403519221903)) (node (lf 12618104419007622332438) (lf 882803945067020336) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056315) (lf 130855037943876) (lf 2056315) (lf 2056315))) (node (node (lf 9961593105863866925062) (lf 1008913530458210348) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1466535) (lf 6862963506918730334248) (lf 1466535) (lf 1466535)) (node (lf 69825364451415) (lf 999877188910170124) (lf 69825364451415) (lf 69825364451415)) (lf 3482023)) (node (node (lf 499745) (lf 1008908580441292858) (lf 499745) (lf 499745)) (node (lf 864795044787683500) (lf 1117024660526923820) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 16175128805) (lf 8590589964) (lf 16175128805) (lf 16175128805)) (lf 3342663)) (node (node (lf 3154452519) (lf 1008923973604081750) (lf 3154452519) (lf 3154452519)) (node (lf 13490495625) (lf 882803942382665736) (lf 13490495625) (lf 13490495625)) (node (lf 9372026984762366017710) (lf 14764703776) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 86871083409438))) (node (node (node (lf 73733) (lf 131954482855966) (lf 73733) (lf 73733)) (node (lf 132503030849709) (lf 131953476108340) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711950549) (lf 693629111150673928) (lf 16711950549) (lf 16711950549)) (node (lf 70926889492573) (lf 96762392526896) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1204243) (lf 878307492130979886) (lf 1204243) (lf 1204243)) (node (lf 3825541145) (lf 9298059825442386935848) (lf 3825541145) (lf 3825541145)) (node (lf 70925010329681) (lf 262156) (lf 70925010329681) (lf 70925010329681)) (lf 3293455)) (node (node (lf 52228882882575) (lf 954870336271843392) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114341567) (lf 7084387492795500675124) (lf 17114341567) (lf 17114341567)) (node (lf 16712081577) (lf 990869989521358862) (lf 16712081577) (lf 16712081577)) (lf 3539287)) (node (node (lf 10920724719606218145828) (lf 131956428857440) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1925315) (lf 1466380) (lf 1925315) (lf 1925315)) (node (lf 811059) (lf 107760730013728) (lf 811059) (lf 811059)) (lf 116557897359444))) (node (node (node (lf 4764917767) (lf 878307491728326696) (lf 4764917767) (lf 4764917767)) (node (lf 7084346957107568115856) (lf 1026943870007279712) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6376104027) (lf 693629111553441800) (lf 6376104027) (lf 6376104027)) (node (lf 1139544861982818492) (lf 1071986461069115462) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10671562903) (lf 1135014320159031342) (lf 10671562903) (lf 10671562903)) (node (lf 855787295844221082) (lf 6862999537914772619308) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1876069) (lf 90165322481676) (lf 1876069) (lf 1876069)) (lf 3522857)) (node (node (lf 4362346527) (lf 1144021520621748288) (lf 4362346527) (lf 4362346527)) (node (lf 106115624304824) (lf 9371954905720602493000) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040943843) (lf 990876586591125530) (lf 16040943843) (lf 16040943843)) (lf 3244397)) (node (node (lf 6789194545579406164104) (lf 131956831510630) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7449862223) (lf 417824) (lf 7449862223) (lf 7449862223)) (node (lf 8121131093) (lf 129753378816036) (lf 8121131093) (lf 8121131093)) (lf 139647641542782))) (node (node (node (lf 110511187435657) (lf 1116999921246863400) (lf 110511187435657) (lf 110511187435657)) (node (lf 93091568025198314593337380) (lf 6420223629252828135454) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 68725987057749) (lf 9127378952) (lf 68725987057749) (lf 68725987057749)) (lf 70927023841345)) (node (node (lf 120407194820755) (lf 1035935128759353396) (lf 120407194820755) (lf 120407194820755)) (node (lf 4362575925) (lf 7896161321232462676012) (lf 4362575925) (lf 4362575925)) (node (lf 15906676901) (lf 882802288551657484) (lf 15906676901) (lf 15906676901)) (lf 3359035)) (node (node (lf 55528894308389) (lf 963886877818667092) (lf 55528894308389) (lf 55528894308389)) (node (lf 7822338331541218279556) (lf 9150612004428334268512) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8855504637150434525356) (lf 990876586591518746) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3506553)) (node (node (lf 103365905588388) (lf 1144050657881211000) (lf 103365905588388) (lf 103365905588388)) (node (lf 1744981) (lf 846775147242684452) (lf 1744981) (lf 1744981)) (node (lf 16443416757) (lf 107763951239216) (lf 16443416757) (lf 16443416757)) (lf 954846693215076376)))) (node (node (node (node (lf 1204359) (lf 878300893987373086) (lf 1204359) (lf 1204359)) (node (lf 1071961176731410598) (lf 963864887921655852) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1108007568553951382) (lf 135802839941188) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8523833403) (lf 1048646) (lf 8523833403) (lf 8523833403))) (node (node (lf 6420178585566483398790) (lf 131954482970668) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 2023615) (lf 8412490009113151242280) (lf 2023615) (lf 2023615)) (node (lf 140202699612319) (lf 84664543035404) (lf 140202699612319) (lf 140202699612319)) (lf 3178761)) (node (node (lf 499725) (lf 1035935129162006586) (lf 499725) (lf 499725)) (node (lf 1135012671898681516) (lf 9372062976718496792620) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 16712081639) (lf 120954869743628) (lf 16712081639) (lf 16712081639)) (lf 3260747)) (node (node (lf 11745435815) (lf 131955757768790) (lf 11745435815) (lf 11745435815)) (node (lf 876623) (lf 999897532694511624) (lf 876623) (lf 876623)) (node (lf 9372022478413690945710) (lf 96761721258016) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 94567664803884))) (node (node (node (lf 2483134469) (lf 1135014319085289502) (lf 2483134469) (lf 2483134469)) (node (lf 106114751783057) (lf 131954281414720) (lf 106114751783057) (lf 106114751783057)) (node (lf 16711852185) (lf 792708304429219848) (lf 16711852185) (lf 16711852185)) (node (lf 114852565098911132447113276) (lf 8117450201319434911804) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 204819) (lf 963865987097739310) (lf 204819) (lf 204819)) (node (lf 12416622761) (lf 9298113868637915480104) (lf 12416622761) (lf 12416622761)) (node (lf 53332555735073) (lf 4697882636) (lf 53332555735073) (lf 53332555735073)) (lf 3473689)) (node (node (lf 122606218076311) (lf 1008913531800387648) (lf 122606218076311) (lf 122606218076311)) (node (lf 17114325167) (lf 9371846808334429126708) (lf 17114325167) (lf 17114325167)) (node (lf 1117024664420122792) (lf 107761669537806) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3514795)) (node (node (lf 10920724719606218129416) (lf 1135030260728823904) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8634058124478226382986) (lf 12013142028) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 2007267) (lf 130849266253856) (lf 2007267) (lf 2007267)) (lf 123154967126112))) (node (node (node (lf 11208302727) (lf 954870334661230632) (lf 11208302727) (lf 11208302727)) (node (lf 8855301943827363070096) (lf 1144037460319125600) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 6376087579) (lf 74771488571400) (lf 6376087579) (lf 6376087579)) (lf 70927023726655)) (node (node (lf 7895918115861830975622) (lf 864790093830291508) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1126004372998078618) (lf 7084387488397454164012) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13134604257418382426180) (lf 1071946878649925644) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3244337)) (node (node (lf 4362346521) (lf 1008916280780783688) (lf 4362346521) (lf 4362346521)) (node (lf 565315) (lf 1144046260170244168) (lf 565315) (lf 565315)) (node (lf 1639378441399517284) (lf 738675006653104154) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3309935)) (node (node (lf 59926672416805) (lf 1135033559263707238) (lf 59926672416805) (lf 59926672416805)) (node (lf 14966972559) (lf 107756703342624) (lf 14966972559) (lf 14966972559)) (node (lf 8389566517) (lf 8117360116132747804708) (lf 8389566517) (lf 8389566517)) (lf 878294296514854936))) (node (node (node (lf 7379454317793297612932) (lf 1144021519011135528) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 9002857885867424759972) (lf 7895981169550786134046) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12839492374438441861204) (lf 7231970428395444469768) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70926889590881)) (node (node (lf 981886983751221386) (lf 1116999922052169780) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4094074925) (lf 9298113870836938735660) (lf 4094074925) (lf 4094074925)) (node (lf 134706081079461) (lf 103358791122956) (lf 134706081079461) (lf 134706081079461)) (lf 3350935)) (node (node (lf 99517413531813) (lf 1026937272601968724) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630687899719) (lf 9298276029010826690656) (lf 56630687899719) (lf 56630687899719)) (node (lf 1957999) (lf 792723697592205344) (lf 1957999) (lf 1957999)) (lf 3375485)) (node (node (lf 129754989961380) (lf 963857191340261406) (lf 129754989961380) (lf 129754989961380)) (node (lf 6241820741) (lf 98417297113124) (lf 6241820741) (lf 6241820741)) (node (lf 974935) (lf 129754184122416) (lf 974935) (lf 974935)) (lf 1008913529116033048)))) (node (node (node (node (lf 1335435) (lf 900806796221415454) (lf 1335435) (lf 1335435)) (node (lf 1450033) (lf 1135001673762045996) (lf 1450033) (lf 1450033)) (node (lf 14430150809) (lf 1112519962998456388) (lf 14430150809) (lf 14430150809)) (node (lf 16980599003) (lf 1048656) (lf 16980599003) (lf 16980599003))) (node (node (lf 7600842271574514024582) (lf 1135014320024813612) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1515577) (lf 9371729708147047514152) (lf 1515577) (lf 1515577)) (node (lf 8265145767599913156766) (lf 882790193923571724) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3178765)) (node (node (lf 10478164998020239933452) (lf 1116999922454822970) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 4362592287) (lf 9298059828740921819182) (lf 4362592287) (lf 4362592287)) (node (lf 16711999657) (lf 1071986461069115404) (lf 16711999657) (lf 16711999657)) (lf 3293521)) (node (node (lf 15503581351) (lf 1135024763170685014) (lf 15503581351) (lf 15503581351)) (node (lf 1794253) (lf 98416625664012) (lf 1794253) (lf 1794253)) (node (lf 16175177905) (lf 103358791122976) (lf 16175177905) (lf 16175177905)) (lf 98965711314996))) (node (node (node (lf 4630814725) (lf 878296496611885096) (lf 4630814725) (lf 4630814725)) (node (lf 132503030833321) (lf 1135017066924834888) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711753881) (lf 74772159496200) (lf 16711753881) (lf 16711753881)) (node (lf 139104664527069) (lf 999906875724578884) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5704687641) (lf 1026927929101942830) (lf 5704687641) (lf 5704687641)) (node (lf 12953526425) (lf 9298167911833444024360) (lf 12953526425) (lf 12953526425)) (node (lf 15101313244) (lf 129749620097036) (lf 15101313244) (lf 15101313244)) (lf 3440927)) (node (node (lf 122608365592719) (lf 1035935129564659776) (lf 122608365592719) (lf 122608365592719)) (node (lf 70922862567473) (lf 1117024661466447930) (lf 70922862567473) (lf 70922862567473)) (node (lf 1117024664285675688) (lf 990869989521670158) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3539301)) (node (node (lf 101716705222821) (lf 1035953267949748324) (lf 101716705222821) (lf 101716705222821)) (node (lf 129757137707204) (lf 12013748250) (lf 129757137707204) (lf 129757137707204)) (node (lf 2023651) (lf 1071977664975962144) (lf 2023651) (lf 2023651)) (lf 126453502009446))) (node (node (node (lf 40134926082057) (lf 1008913530189774888) (lf 40134926082057) (lf 40134926082057)) (node (lf 417827) (lf 1144039659342381156) (lf 417827) (lf 417827)) (node (lf 16846135515) (lf 74775380885512) (lf 16846135515) (lf 16846135515)) (lf 140204578824415)) (node (node (lf 3825410057) (lf 954862086377865268) (lf 3825410057) (lf 3825410057)) (node (lf 4362575931) (lf 9150422824656682041388) (lf 4362575931) (lf 4362575931)) (node (lf 13134604257418382180388) (lf 13153894412) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3473717)) (node (node (lf 11208532131) (lf 131954818244680) (lf 11208532131) (lf 11208532131)) (node (lf 1859779) (lf 8412724220483030745172) (lf 1859779) (lf 1859779)) (node (lf 139104396091627) (lf 107762474844186) (lf 139104396091627) (lf 139104396091627)) (lf 3473779)) (node (node (lf 33538124849165) (lf 136355549569144) (lf 33538124849165) (lf 33538124849165)) (node (lf 184723389923400) (lf 16576462880) (lf 184723389923400) (lf 184723389923400)) (node (lf 16712114405) (lf 8781496945983028166692) (lf 16712114405) (lf 16712114405)) (lf 878297595049787416))) (node (node (node (lf 122891) (lf 878300894926897196) (lf 122891) (lf 122891)) (node (lf 466983) (lf 9297933719155262193694) (lf 466983) (lf 466983)) (node (lf 1135030266232520916) (lf 1071931485487415304) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 14167680482238421467232)) (node (node (lf 4093911067) (lf 1144021519816441908) (lf 4093911067) (lf 4093911067)) (node (lf 139101174472891) (lf 9371909854331165917228) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892455) (lf 990899676335603724) (lf 1892455) (lf 1892455)) (lf 3178821)) (node (node (lf 6641602578041397330052) (lf 131955623551060) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 1144050660901109880) (lf 1646665) (lf 1646665)) (node (lf 140203907735787) (lf 990882084149297184) (lf 140203907735787) (lf 140203907735787)) (lf 3473789)) (node (node (lf 61026184060943) (lf 1144001176435408926) (lf 61026184060943) (lf 61026184060943)) (node (lf 14295916741) (lf 16577331248) (lf 14295916741) (lf 14295916741)) (node (lf 2023639) (lf 120958896275516) (lf 2023639) (lf 2023639)) (lf 131951597019160))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135014318682636312) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403519221927) (lf 1026913083681701928) (lf 131403519221927) (lf 131403519221927)) (node (lf 1761367) (lf 1466438) (lf 1761367) (lf 1761367)) (node (lf 1693423836756623416) (lf 13153910852) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1206988890263601156) (lf 954857688331354156) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1515671) (lf 9298185920734395400222) (lf 1515671) (lf 1515671)) (node (lf 69825498701911) (lf 792711602964119564) (lf 69825498701911) (lf 69825498701911)) (lf 3326211)) (node (node (lf 4093861901) (lf 954870335869190202) (lf 4093861901) (lf 4093861901)) (node (lf 139101174472885) (lf 9150611975841031946284) (lf 139101174472885) (lf 139101174472885)) (node (lf 16040911075) (lf 120952453644300) (lf 16040911075) (lf 16040911075)) (lf 3162439)) (node (node (lf 8412526040113757855876) (lf 1135023667417153620) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1477224663142154248) (lf 98415417753608) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 140203773452495) (lf 13153894432) (lf 140203773452495) (lf 140203773452495)) (lf 3309953))) (node (node (node (lf 7158066364012550996100) (lf 1026907585788018718) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1369129474381430828) (lf 1144009972528431150) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14430052505) (lf 120958292295760) (lf 14430052505) (lf 14430052505)) (node (lf 9372081034554964132026) (lf 882802288686039088) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 11812348046) (lf 837765197531136046) (lf 11812348046) (lf 11812348046)) (node (lf 4362543145) (lf 7379562412976084877352) (lf 4362543145) (lf 4362543145)) (node (lf 1843297) (lf 1062934181702746124) (lf 1843297) (lf 1843297)) (lf 3162383)) (node (node (lf 52229017165839) (lf 900825487919087680) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953575611) (lf 9298167915131978907694) (lf 12953575611) (lf 12953575611)) (node (lf 16711983273) (lf 846754799298019342) (lf 16711983273) (lf 16711983273)) (lf 3424599)) (node (node (lf 26940786647049) (lf 1026943873429831776) (lf 26940786647049) (lf 26940786647049)) (node (lf 1925327) (lf 16576151564) (lf 1925327) (lf 1925327)) (node (lf 1007715) (lf 999906875724562464) (lf 1007715) (lf 1007715)) (lf 107215269789760))) (node (node (node (lf 4764803079) (lf 837761898996252712) (lf 4764803079) (lf 4764803079)) (node (lf 132504104607913) (lf 1008923973939626070) (lf 132504104607913) (lf 132504104607913)) (node (lf 1117015867253129368) (lf 74775380721672) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 1139548161054703804) (lf 1071977664975962182) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 5838675991) (lf 1116988374428614702) (lf 5838675991) (lf 5838675991)) (node (lf 11585104751532957909018) (lf 1135039058768003112) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15504023779) (lf 846766893925957644) (lf 15504023779) (lf 15504023779)) (lf 3424553)) (node (node (lf 999903581552427150) (lf 1135012668542779456) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115557171377) (lf 9371909869724328706120) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040960235) (lf 882790193923620890) (lf 16040960235) (lf 16040960235)) (lf 3539303)) (node (node (lf 101716705222793) (lf 1135032463510175844) (lf 101716705222793) (lf 101716705222793)) (node (lf 5436465167) (lf 90163376324640) (lf 5436465167) (lf 5436465167)) (node (lf 2007157) (lf 107763145932836) (lf 2007157) (lf 2007157)) (lf 136352529252472))) (node (node (node (lf 84122371432581) (lf 131952670761000) (lf 84122371432581) (lf 84122371432581)) (node (lf 1466515) (lf 1144050654458658936) (lf 1466515) (lf 1466515)) (node (lf 14698569883) (lf 96766150443016) (lf 14698569883) (lf 14698569883)) (lf 1148553160883421374)) (node (node (lf 101165338640520) (lf 1026919680415924276) (lf 101165338640520) (lf 101165338640520)) (node (lf 68723570860077) (lf 9150485875051465343020) (lf 68723570860077) (lf 68723570860077)) (node (lf 125909316706469) (lf 15838576652) (lf 125909316706469) (lf 125909316706469)) (lf 3473719)) (node (node (lf 55528088969251) (lf 1135017070347386952) (lf 55528088969251) (lf 55528088969251)) (node (lf 11953940565910645915652) (lf 9298276022413756923988) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104127590573) (lf 846761397039104026) (lf 139104127590573) (lf 139104127590573)) (lf 3424633)) (node (node (lf 130304007577765) (lf 1135043454868357240) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916691) (lf 130849870561312) (lf 14295916691) (lf 14295916691)) (node (lf 16980549813) (lf 990882084149657636) (lf 16980549813) (lf 16980549813)) (lf 878307490654584856)))) (node (node (node (node (lf 1335429) (lf 878294296917508126) (lf 1335429) (lf 1335429)) (node (lf 131403384938639) (lf 837764098355052588) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104422856248573974) (lf 1112496871911751728) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8523849851) (lf 655430) (lf 8523849851) (lf 8523849851))) (node (node (lf 87420906365063) (lf 1026927928967725100) (lf 87420906365063) (lf 87420906365063)) (node (lf 1466519) (lf 7379472340983537303592) (lf 1466519) (lf 1466519)) (node (lf 69825364418591) (lf 1062927584632881164) (lf 69825364418591) (lf 69825364418591)) (lf 3514795)) (node (node (lf 761889) (lf 1026922978950807610) (lf 761889) (lf 761889)) (node (lf 1135012671898730676) (lf 1135039059036438572) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 16711999717) (lf 999920069864292364) (lf 16711999717) (lf 16711999717)) (lf 3490121)) (node (node (lf 6912548903) (lf 1008923977362178134) (lf 6912548903) (lf 6912548903)) (node (lf 13490495625) (lf 74771488727048) (lf 13490495625) (lf 13490495625)) (node (lf 8855513644349823500462) (lf 15838576672) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 107212988088350))) (node (node (node (lf 2483101701) (lf 1116979578335592478) (lf 2483101701) (lf 2483101701)) (node (lf 106114751783081) (lf 864793392700719162) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101239449) (lf 74768938270728) (lf 15101239449) (lf 15101239449)) (node (lf 70926889492541) (lf 990888681219342384) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10403111059) (lf 900815592314437678) (lf 10403111059) (lf 10403111059)) (node (lf 8120639529) (lf 9371846801737359360040) (lf 8120639529) (lf 8120639529)) (node (lf 53332689952801) (lf 96760244731916) (lf 53332689952801) (lf 53332689952801)) (lf 3326223)) (node (node (lf 86441664369572614550798358) (lf 963875882702389312) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819325087) (lf 7379562419573154644020) (lf 12819325087) (lf 12819325087)) (node (lf 16174882985) (lf 1071934784021987342) (lf 16174882985) (lf 16174882985)) (lf 3391835)) (node (node (lf 10920688686960707141640) (lf 131956429316192) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1925339) (lf 2023436) (lf 1925339) (lf 1925339)) (node (lf 111830139851395718072385586) (lf 120952453644320) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 116561319952468))) (node (node (node (lf 4765048839) (lf 900812293779554344) (lf 4765048839) (lf 4765048839)) (node (lf 8855301943827497320616) (lf 1035951069262037088) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6241869907) (lf 738665108095631368) (lf 6241869907) (lf 6241869907)) (node (lf 2089087) (lf 999920072146010204) (lf 2089087) (lf 2089087))) (node (node (lf 14429659287) (lf 1144021519413788718) (lf 14429659287) (lf 14429659287)) (node (lf 1126004373065261234) (lf 7084360466799689891884) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 59930162520133) (lf 990882084149297164) (lf 59930162520133) (lf 59930162520133)) (lf 3375405)) (node (node (lf 6509830175) (lf 954873085252239432) (lf 6509830175) (lf 6509830175)) (node (lf 106115624304816) (lf 9371972920119112007752) (lf 106115624304816) (lf 106115624304816)) (node (lf 16846282987) (lf 999883785980084250) (lf 16846282987) (lf 16846282987)) (lf 3309933)) (node (node (lf 1417261) (lf 131956831969382) (lf 1417261) (lf 1417261)) (node (lf 6375989263) (lf 1466400) (lf 6375989263) (lf 6375989263)) (node (lf 8121131061) (lf 130852890460196) (lf 8121131061) (lf 8121131061)) (lf 139651064135806))) (node (node (node (lf 110512261177481) (lf 1134999474403246120) (lf 110512261177481) (lf 110512261177481)) (node (lf 103916265447589) (lf 9297915704756752678942) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510321749) (lf 9127460872) (lf 6510321749) (lf 6510321749)) (lf 70927023808609)) (node (node (lf 837756402512576650) (lf 131953476067380) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 68723839311925) (lf 8265096202707324796972) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443547845) (lf 990888681219162124) (lf 16443547845) (lf 16443547845)) (lf 3391803)) (node (node (lf 55528894341157) (lf 963886881576763476) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412634141899923931268) (lf 9298185957018279116896) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9298240007368015970476) (lf 1062934181703188506) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3539321)) (node (node (lf 1062952877965025444) (lf 1144052853146370172) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 51132995625029) (lf 846766897885577252) (lf 51132995625029) (lf 51132995625029)) (node (lf 991351) (lf 11811733552) (lf 991351) (lf 991351)) (lf 954870333587488792)))) (node (node (node (node (lf 1335431) (lf 837756401438113822) (lf 1335431) (lf 1335431)) (node (lf 1071953480082833550) (lf 1026915282704957484) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 15101255893) (lf 107764152664132) (lf 15101255893) (lf 15101255893)) (node (lf 8255135803) (lf 14764703824) (lf 8255135803) (lf 8255135803))) (node (node (lf 7600770206283894702214) (lf 1116987274916986924) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 2023591) (lf 1080958479843557416) (lf 2023591) (lf 2023591)) (node (lf 140202699579551) (lf 738675003700232204) (lf 140202699579551) (lf 140202699579551)) (lf 3211529)) (node (node (lf 761869) (lf 131953878720570) (lf 761869) (lf 761869)) (node (lf 1564735) (lf 9372080991117006307372) (lf 1564735) (lf 1564735)) (node (lf 16175128777) (lf 1062971565098647564) (lf 16175128777) (lf 16175128777)) (lf 3178833)) (node (node (lf 11342766215) (lf 131955758227542) (lf 11342766215) (lf 11342766215)) (node (lf 12175328519692063621130) (lf 78068748238860) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16175194349) (lf 990888681219162144) (lf 16175194349) (lf 16175194349)) (lf 107213927612460))) (node (node (node (lf 4630618117) (lf 1144001176099864606) (lf 4630618117) (lf 4630618117)) (node (lf 132504104607919) (lf 1135012668878323776) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711950537) (lf 846751500762972168) (lf 16711950537) (lf 16711950537)) (node (lf 139105067180253) (lf 8781532987974186729532) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 5704458259) (lf 1008901983371526190) (lf 5704458259) (lf 5704458259)) (node (lf 12416622745) (lf 9150548923247225389096) (lf 12416622745) (lf 12416622745)) (node (lf 70925010313249) (lf 5368971276) (lf 70925010313249) (lf 70925010313249)) (lf 3490073)) (node (node (lf 105014032031887) (lf 1026926277485690944) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325151) (lf 9298113878533520130106) (lf 17114325151) (lf 17114325151)) (node (lf 1080990369708572840) (lf 9530114062) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3375461)) (node (node (lf 92919941079177) (lf 1135030264486920288) (lf 92919941079177) (lf 92919941079177)) (node (lf 14832738501) (lf 135804450734092) (lf 14832738501) (lf 14832738501)) (node (lf 2007251) (lf 8590508064) (lf 2007251) (lf 2007251)) (lf 123158389719136))) (node (node (node (lf 10134610055) (lf 963862688562855976) (lf 10134610055) (lf 10134610055)) (node (lf 1466419) (lf 131956697333860) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 990866690986475528) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 70927023595583)) (node (node (lf 1253401) (lf 878307492533633076) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 7822257251347178405932) (lf 1548349) (lf 1548349)) (node (lf 13134604257418382426148) (lf 90168543707148) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3309873)) (node (node (lf 6509830169) (lf 1026930675532202056) (lf 6509830169) (lf 6509830169)) (node (lf 581699) (lf 9298276015816687157320) (lf 581699) (lf 581699)) (node (lf 1639370194860933164) (lf 8707601877799440515098) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3482023)) (node (node (lf 33538393350157) (lf 1135033563021803622) (lf 33538393350157) (lf 33538393350157)) (node (lf 16040714383) (lf 107760126033952) (lf 16040714383) (lf 16040714383)) (node (lf 7852564565) (lf 7231970443788607258660) (lf 7852564565) (lf 7852564565)) (lf 774702708119928856))) (node (node (node (lf 7379454317793767399558) (lf 783720902490964012) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1098981675520925874) (lf 8264916051025648255006) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 139103322218709) (lf 882780298453483528) (lf 139103322218709) (lf 139103322218709)) (lf 70926889590849)) (node (node (lf 8043618172539877081226) (lf 1135006071473012788) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723570810925) (lf 9371900847131911159852) (lf 68723570810925) (lf 68723570810925)) (node (lf 130307497435301) (lf 990895278289027084) (lf 130307497435301) (lf 130307497435301)) (lf 3408193)) (node (node (lf 125906229469349) (lf 1026937276360065108) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821735768226848834) (lf 9298276031209849946212) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 69826438291503) (lf 846766893925957664) (lf 69826438291503) (lf 69826438291503)) (lf 3391869)) (node (node (lf 1433647) (lf 1008893187614048286) (lf 1433647) (lf 1433647)) (node (lf 7852433477) (lf 98417297195044) (lf 7852433477) (lf 7852433477)) (node (lf 2040055) (lf 11812208688) (lf 2040055) (lf 2040055)) (lf 1026904287253135384)))) (node (node (node (node (lf 1597579) (lf 954849991749959710) (lf 1597579) (lf 1597579)) (node (lf 26941189365801) (lf 1144008873016803372) (lf 26941189365801) (lf 26941189365801)) (node (lf 15101255881) (lf 120958292295750) (lf 15101255881) (lf 15101255881)) (node (lf 16980598971) (lf 122060555403356) (lf 16980598971) (lf 16980598971))) (node (node (lf 97316511015049) (lf 1144008872681259052) (lf 97316511015049) (lf 97316511015049)) (node (lf 4362543157) (lf 7379535391378320605224) (lf 4362543157) (lf 4362543157)) (node (lf 9371954918371161194654) (lf 84667093172236) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3195149)) (node (node (lf 1302559) (lf 1135009370007896122) (lf 1302559) (lf 1302559)) (node (lf 4228341807) (lf 9371846805035894243374) (lf 4228341807) (lf 4228341807)) (node (lf 16712081637) (lf 129750962896908) (lf 16712081637) (lf 16712081637)) (lf 3342673)) (node (node (lf 15503515783) (lf 1135024766928781398) (lf 15503515783) (lf 15503515783)) (node (lf 1925325) (lf 135800021008396) (lf 1925325) (lf 1925325)) (node (lf 132507124990128) (lf 990895278289027104) (lf 132507124990128) (lf 132507124990128)) (lf 107214464483380))) (node (node (node (lf 11074084997) (lf 783718703467708456) (lf 11074084997) (lf 11074084997)) (node (lf 106114751766673) (lf 1144024266179592264) (lf 106114751766673) (lf 106114751766673)) (node (lf 1117015867253227720) (lf 990866690986311688) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 139104664527037) (lf 107760730030148) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 696373) (lf 1035923581135798318) (lf 696373) (lf 696373)) (node (lf 16711688377) (lf 9298185926231953539112) (lf 16711688377) (lf 16711688377)) (node (lf 1859683) (lf 130849265942540) (lf 1859683) (lf 1859683)) (lf 3490079)) (node (node (lf 855771350710796430) (lf 131954281373760) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 70922862567457) (lf 7822320312737077985344) (lf 70922862567457) (lf 70922862567457)) (node (lf 1925227) (lf 990869991937769486) (lf 1925227) (lf 1925227)) (lf 3359079)) (node (node (lf 97318121808009) (lf 131956697292900) (lf 97318121808009) (lf 97318121808009)) (node (lf 1695823) (lf 846775146571595802) (lf 1695823) (lf 1695823)) (node (lf 2056403) (lf 120954869743648) (lf 2056403) (lf 2056403)) (lf 126456924602470))) (node (node (node (lf 9740205143286557491204) (lf 1026913083346157608) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 417811) (lf 1117019161089736806) (lf 417811) (lf 417811)) (node (lf 14832853147) (lf 90169080578056) (lf 14832853147) (lf 14832853147)) (lf 140203773386943)) (node (node (lf 31338296188937) (lf 954870335466537012) (lf 31338296188937) (lf 31338296188937)) (node (lf 33539064504365) (lf 9297996777246626889772) (lf 33539064504365) (lf 33539064504365)) (node (lf 15906676963) (lf 573452) (lf 15906676963) (lf 15906676963)) (lf 3522869)) (node (node (lf 15235063971) (lf 131954818703432) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 9298167936022699835476) (lf 1613893) (lf 1613893)) (node (lf 139104396091621) (lf 10335420442) (lf 139104396091621) (lf 139104396091621)) (lf 3539315)) (node (node (lf 59926403915789) (lf 138554572365948) (lf 59926403915789) (lf 59926403915789)) (node (lf 184724396580942) (lf 12013142048) (lf 184724396580942) (lf 184724396580942)) (node (lf 16712114389) (lf 882795691616272420) (lf 16712114389) (lf 16712114389)) (lf 810731505138958360))) (node (node (node (lf 221195) (lf 878304193461829676) (lf 221195) (lf 221195)) (node (lf 93696104730989123072213014) (lf 9371720695450234617886) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1135030266232520908) (lf 693632409685573644) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 14167680482238421467200)) (node (node (lf 6241394715) (lf 864793392365174842) (lf 6241394715) (lf 6241394715)) (node (lf 103916399665325) (lf 1080987067414741036) (lf 103916399665325) (lf 103916399665325)) (node (lf 61029808136231) (lf 999906875724562444) (lf 61029808136231) (lf 61029808136231)) (lf 3195205)) (node (node (lf 8412526040113757855906) (lf 131955624009812) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535120453701) (lf 74770213339144) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203907735783) (lf 1062939679260966944) (lf 140203907735783) (lf 140203907735783)) (lf 3539325)) (node (node (lf 61026049777679) (lf 774711504548495400) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832804037) (lf 12617932860) (lf 14832804037) (lf 14832804037)) (node (lf 2039929) (lf 122058407919676) (lf 2039929) (lf 2039929)) (lf 131954482806808))))) (node (node (node (node (node (lf 1106053) (lf 1143997877564981272) (lf 1106053) (lf 1106053)) (node (lf 105015240155279) (lf 1116985076229275688) (lf 105015240155279) (lf 105015240155279)) (node (lf 12618104422856248672326) (lf 1466448) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2040053) (lf 13153992772) (lf 2040053) (lf 2040053))) (node (node (lf 1171471) (lf 954870334929666092) (lf 1171471) (lf 1171471)) (node (lf 2023609) (lf 9371972897029367824414) (lf 2023609) (lf 2023609)) (node (lf 53332690001951) (lf 846754799297871884) (lf 53332690001951) (lf 53332690001951)) (lf 3416479)) (node (node (lf 6241345549) (lf 963872584167505978) (lf 6241345549) (lf 6241345549)) (node (lf 139101174472877) (lf 9298185928430976794668) (lf 139101174472877) (lf 139101174472877)) (node (lf 16040911015) (lf 8590508044) (lf 16040911015) (lf 16040911015)) (lf 3211591)) (node (node (lf 1368103) (lf 1144030862913814612) (lf 1368103) (lf 1368103)) (node (lf 1477224663142137864) (lf 806234502379896840) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 140203773452463) (lf 573472) (lf 140203773452463) (lf 140203773452463)) (lf 83572548526104))) (node (node (node (lf 1089541) (lf 1026927928028200990) (lf 1089541) (lf 1089541)) (node (lf 1369129474381414440) (lf 864790094165835828) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16711868569) (lf 120958292590684) (lf 16711868569) (lf 16711868569)) (node (lf 2072701) (lf 8117450194722365145136) (lf 2072701) (lf 2072701))) (node (node (lf 96766755192968) (lf 878304193596047406) (lf 96766755192968) (lf 96766755192968)) (node (lf 4362543129) (lf 8265042157312772997160) (lf 4362543129) (lf 4362543129)) (node (lf 53332690051153) (lf 84670985486348) (lf 53332690051153) (lf 53332690051153)) (lf 3211535)) (node (node (lf 52228882915351) (lf 900827140743299136) (lf 52228882915351) (lf 52228882915351)) (node (lf 12953575599) (lf 9298185929530488422446) (lf 12953575599) (lf 12953575599)) (node (lf 15369576617) (lf 882783596853854222) (lf 15369576617) (lf 15369576617)) (lf 3473751)) (node (node (lf 31338833158153) (lf 1035951068926492768) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695883) (lf 98417296834572) (lf 1695883) (lf 1695883)) (node (lf 1007699) (lf 1062957271447273504) (lf 1007699) (lf 1007699)) (lf 109960827592776))) (node (node (node (lf 1543626759) (lf 878304193193394216) (lf 1543626759) (lf 1543626759)) (node (lf 132503030800529) (lf 1026938372449140822) (lf 132503030800529) (lf 132503030800529)) (node (lf 1117015867118911640) (lf 78074452492296) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 1139548161054572732) (lf 120954869743686) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 5838725143) (lf 1116999921649516590) (lf 5838725143) (lf 5838725143)) (node (lf 105016045559963) (lf 9298275998224501112872) (lf 105016045559963) (lf 105016045559963)) (node (lf 15504007331) (lf 882795691481792524) (lf 15504007331) (lf 15504007331)) (lf 3457321)) (node (node (lf 8191210140077751713934) (lf 1135014321366990912) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 869299194305118384) (lf 1080987069293789256) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906726115) (lf 84667093221402) (lf 15906726115) (lf 15906726115)) (lf 3178861)) (node (node (lf 11879653513) (lf 1144039659006836836) (lf 11879653513) (lf 11879653513)) (node (lf 7449731143) (lf 98417296834592) (lf 7449731143) (lf 7449731143)) (node (lf 8389599349) (lf 11006427172) (lf 8389599349) (lf 8389599349)) (lf 138548129915004))) (node (node (node (lf 92919001325701) (lf 131954482937896) (lf 92919001325701) (lf 92919001325701)) (node (lf 1482805) (lf 9371846792941266337816) (lf 1482805) (lf 1482805)) (node (lf 16846119067) (lf 103363220307976) (lf 16846119067) (lf 16846119067)) (lf 70927023841401)) (node (node (lf 1269787) (lf 1026927929504596020) (lf 1269787) (lf 1269787)) (node (lf 8389107771) (lf 9298059827641410191404) (lf 8389107771) (lf 8389107771)) (node (lf 16443613413) (lf 15972810764) (lf 16443613413) (lf 16443613413)) (lf 3506487)) (node (node (lf 29140078370853) (lf 1144024265844047944) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377247941) (lf 9372081013107238862932) (lf 125908377247941) (lf 125908377247941)) (node (lf 9298240007368016167116) (lf 8117414153830718210074) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3449251)) (node (node (lf 130304812916909) (lf 1135043458626453624) (lf 130304812916909) (lf 130304812916909)) (node (lf 14430134419) (lf 16576938016) (lf 14430134419) (lf 14430134419)) (node (lf 16443547861) (lf 8707854084876131860516) (lf 16443547861) (lf 16443547861)) (lf 900803497686532120)))) (node (node (node (node (lf 1597573) (lf 783713205909569566) (lf 1597573) (lf 1597573)) (node (lf 131404458745999) (lf 864785696119324716) (lf 131404458745999) (lf 131404458745999)) (node (lf 14967038163) (lf 882808893070671932) (lf 14967038163) (lf 14967038163)) (node (lf 8389615675) (lf 14764703814) (lf 8389615675) (lf 8389615675))) (node (node (lf 96217938927759) (lf 1035935128222482476) (lf 96217938927759) (lf 96217938927759)) (node (lf 1564839) (lf 7822194198753371848744) (lf 1564839) (lf 1564839)) (node (lf 140202833862871) (lf 1071934784021839884) (lf 140202833862871) (lf 140202833862871)) (lf 3547567)) (node (node (lf 4093911053) (lf 1026927929907249210) (lf 4093911053) (lf 4093911053)) (node (lf 1135012671898730668) (lf 1144046258291195948) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 15504023753) (lf 1062970465587003404) (lf 15504023753) (lf 15504023753)) (lf 3162443)) (node (node (lf 6912598055) (lf 1026938372113596502) (lf 6912598055) (lf 6912598055)) (node (lf 1646729) (lf 98415418064904) (lf 1646729) (lf 1646729)) (node (lf 9372026984762365821102) (lf 15972810784) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 92368641548328))) (node (node (node (lf 4630585349) (lf 1116999920575774750) (lf 4630585349) (lf 4630585349)) (node (lf 97318524493969) (lf 1116994971833925690) (lf 97318524493969) (lf 97318524493969)) (node (lf 16711852233) (lf 738665108095467528) (lf 16711852233) (lf 16711852233)) (node (lf 68726792364093) (lf 1071953475719970864) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14161240211) (lf 900827139535339566) (lf 14161240211) (lf 14161240211)) (node (lf 8120639513) (lf 8265096200508301541416) (lf 8120639513) (lf 8120639513)) (node (lf 70925010329633) (lf 103358119804940) (lf 70925010329633) (lf 70925010329633)) (lf 3277077)) (node (node (lf 86441664369572614550765582) (lf 963877535526600768) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325179) (lf 1080969475765305396) (lf 17114325179) (lf 17114325179)) (node (lf 16711753897) (lf 78073915768846) (lf 16711753897) (lf 16711753897)) (lf 3277149)) (node (node (lf 10920724715757726105608) (lf 1117015862219309152) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1794187) (lf 135802839924748) (lf 1794187) (lf 1794187)) (node (lf 2023669) (lf 122052099489824) (lf 2023669) (lf 2023669)) (lf 117657408987222))) (node (node (node (lf 9597689991) (lf 900827139132686376) (lf 9597689991) (lf 9597689991)) (node (lf 8855234388183685070992) (lf 131956428898400) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8255152219) (lf 9127067656) (lf 8255152219) (lf 8255152219)) (lf 70927023825007)) (node (node (lf 10671546515) (lf 837768496066019380) (lf 10671546515) (lf 10671546515)) (node (lf 9224227824150620029082) (lf 7379508371979579588652) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 55531981545509) (lf 999889283538255884) (lf 55531981545509) (lf 55531981545509)) (lf 3359023)) (node (node (lf 35736342749209) (lf 963880284506996808) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115624272048) (lf 9371981927318366765128) (lf 106115624272048) (lf 106115624272048)) (node (lf 1941613) (lf 6493992588950267789338) (lf 1941613) (lf 1941613)) (lf 3162479)) (node (node (lf 33538393350181) (lf 1117019160754192486) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449731087) (lf 2023456) (lf 7449731087) (lf 7449731087)) (node (lf 8389566565) (lf 11006902308) (lf 8389566565) (lf 8389566565)) (lf 711652313336627224))) (node (node (node (lf 6198790635083801870468) (lf 1135014319756378152) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 134702859460773) (lf 9371702681051725103134) (lf 134702859460773) (lf 134702859460773)) (node (lf 8389402717) (lf 120955406614536) (lf 8389402717) (lf 8389402717)) (lf 70927023808577)) (node (node (lf 981871590588432522) (lf 131954483036212) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4362575917) (lf 8412670155297269645356) (lf 4362575917) (lf 4362575917)) (node (lf 16443547813) (lf 1062946276330831884) (lf 16443547813) (lf 16443547813)) (lf 3440955)) (node (node (lf 99517145063587) (lf 1008922874092453972) (lf 99517145063587) (lf 99517145063587)) (node (lf 8412670170696942895236) (lf 9298194964217533874272) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9298226494919463764140) (lf 8191345245313766752282) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3187075)) (node (node (lf 129754184655012) (lf 1144052856904466556) (lf 129754184655012) (lf 129754184655012)) (node (lf 5704933445) (lf 882803944261713956) (lf 5704933445) (lf 5704933445)) (node (lf 1040503) (lf 120958090969136) (lf 1040503) (lf 1040503)) (lf 963853892469833752)))) (node (node (node (node (lf 1597575) (lf 864777999202385950) (lf 1597575) (lf 1597575)) (node (lf 1071961176731410574) (lf 131952939237420) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14430150857) (lf 135802840023108) (lf 14430150857) (lf 14430150857)) (node (lf 17114833147) (lf 14898937936) (lf 17114833147) (lf 17114833147))) (node (node (lf 7600842263877932630150) (lf 1116999921515298860) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 2023575) (lf 9297933724652820332584) (lf 2023575) (lf 2023575)) (node (lf 140202699514015) (lf 10334978060) (lf 140202699514015) (lf 140202699514015)) (lf 3227913)) (node (node (lf 761917) (lf 131954483085370) (lf 761917) (lf 761917)) (node (lf 4362592315) (lf 8412553062806469427246) (lf 4362592315) (lf 4362592315)) (node (lf 16175128745) (lf 1071978764487606284) (lf 16175128745) (lf 16175128745)) (lf 3211601)) (node (node (lf 15503532199) (lf 1117010364661170262) (lf 15503532199) (lf 15503532199)) (node (lf 1695949) (lf 78073311641612) (lf 1695949) (lf 1695949)) (node (lf 132507192107185) (lf 1062946276330831904) (lf 132507192107185) (lf 132507192107185)) (lf 95667176431662))) (node (node (node (lf 303109) (lf 1144021518340046878) (lf 303109) (lf 303109)) (node (lf 132503030849681) (lf 1008916277358231624) (lf 132503030849681) (lf 132503030849681)) (node (lf 15101141145) (lf 882780298318807048) (lf 15101141145) (lf 15101141145)) (node (lf 139105067180221) (lf 882808889648119868) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 434201) (lf 1008913530592428078) (lf 434201) (lf 434201)) (node (lf 16711622837) (lf 9298122875837170237480) (lf 16711622837) (lf 16711622837)) (node (lf 70925010214945) (lf 120952453333004) (lf 70925010214945) (lf 70925010214945)) (lf 3490077)) (node (node (lf 122606218076303) (lf 1026927930309902400) (lf 122606218076303) (lf 122606218076303)) (node (lf 1581121) (lf 1080987068354265146) (lf 1581121) (lf 1581121)) (node (lf 1117019166727536808) (lf 846754799969337358) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3391845)) (node (node (lf 11342766245) (lf 1144037459983581280) (lf 11342766245) (lf 11342766245)) (node (lf 15906480325) (lf 16576937996) (lf 15906480325) (lf 15906480325)) (node (lf 2007219) (lf 999920069864292384) (lf 2007219) (lf 2007219)) (lf 125353990381668))) (node (node (node (lf 11208351879) (lf 963877533915988008) (lf 11208351879) (lf 11208351879)) (node (lf 434227) (lf 1117018061578109028) (lf 434227) (lf 434227)) (node (lf 14967087323) (lf 1062924286098145288) (lf 14967087323) (lf 14967087323)) (lf 115457138711704186634747966)) (node (node (lf 1677910025) (lf 900818890849321012) (lf 1677910025) (lf 1677910025)) (node (lf 35738222026805) (lf 8412553061706957799468) (lf 35738222026805) (lf 35738222026805)) (node (lf 13134568224772871192612) (lf 11811553292) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3375413)) (node (node (lf 53330676293657) (lf 1026930679290298440) (lf 53330676293657) (lf 53330676293657)) (node (lf 1614019) (lf 9372081006510169096264) (lf 1614019) (lf 1614019)) (node (lf 1639378441399517228) (lf 96767358402586) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3359091)) (node (node (lf 59927477755949) (lf 1144040762276560998) (lf 59927477755949) (lf 59927477755949)) (node (lf 1513262256791076936) (lf 135802839924768) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 7852564533) (lf 846766895268331556) (lf 7852564533) (lf 7852564533)) (lf 878296495538143256))) (node (node (node (lf 7379454317793767399556) (lf 878297596391964716) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1098979476296319140) (lf 1080958479172468766) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9298167940976811344076) (lf 8191237149027105013768) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70926889394241)) (node (node (lf 270363) (lf 1135014320561684532) (lf 270363) (lf 270363)) (node (lf 106115557187765) (lf 8265105209906579554348) (lf 106115557187765) (lf 106115557187765)) (node (lf 134705543946405) (lf 107756837699596) (lf 134705543946405) (lf 134705543946405)) (lf 3440961)) (node (node (lf 125906229502117) (lf 1035944471856726100) (lf 125906229502117) (lf 125906229502117)) (node (lf 98530627489893313900199942) (lf 9372063007504822370404) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13503584176538450182222) (lf 90164651393056) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3416479)) (node (node (lf 34637904994319) (lf 1026907586123563038) (lf 34637904994319) (lf 34637904994319)) (node (lf 12544308438262509879364) (lf 990890335318802468) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2089207) (lf 107764756545596) (lf 2089207) (lf 2089207)) (lf 1026927927625547800)))) (node (node (node (node (lf 1335443) (lf 954870333990141982) (lf 1335443) (lf 1335443)) (node (lf 35737416622125) (lf 864786795630952494) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711950551) (lf 122057803939910) (lf 16711950551) (lf 16711950551)) (node (lf 17114816747) (lf 14764998748) (lf 17114816747) (lf 17114816747))) (node (node (lf 96766755192968) (lf 1144021519279570988) (lf 96766755192968) (lf 96766755192968)) (node (lf 3825639465) (lf 8412553059507934543912) (lf 3825639465) (lf 3825639465)) (node (lf 9371954918371161129118) (lf 84667764260876) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3244301)) (node (node (lf 18144022454287) (lf 1135014320964337722) (lf 18144022454287) (lf 18144022454287)) (node (lf 4228341791) (lf 9298113871936450363438) (lf 4228341791) (lf 4228341791)) (node (lf 16175112393) (lf 130850474541068) (lf 16175112393) (lf 16175112393)) (lf 3391829)) (node (node (lf 8486285992611741450374) (lf 1144031962425442390) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679499) (lf 3422814220) (lf 1679499) (lf 1679499)) (node (lf 1007733) (lf 107756837699616) (lf 1007733) (lf 1007733)) (lf 102264246198330))) (node (node (node (lf 13221568645) (lf 878297596123529256) (lf 13221568645) (lf 13221568645)) (node (lf 132504104607917) (lf 1008922874427998292) (lf 132504104607917) (lf 132504104607917)) (node (lf 1008923978503880856) (lf 999873890375270408) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 139104664395965) (lf 990899676335702084) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10182981059645284696068) (lf 1035935128356700206) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 12416524441) (lf 9150620980841263448104) (lf 12416524441) (lf 12416524441)) (node (lf 6913040483) (lf 8590196748) (lf 6913040483) (lf 6913040483)) (lf 3326241)) (node (node (lf 999886538786652302) (lf 131954483134528) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 70922862469153) (lf 8265042170506912530496) (lf 70922862469153) (lf 70922862469153)) (node (lf 7449976939) (lf 10335027226) (lf 7449976939) (lf 7449976939)) (lf 3408231)) (node (node (lf 11879653541) (lf 131956697751652) (lf 11879653541) (lf 11879653541)) (node (lf 5436465223) (lf 1112496870435356698) (lf 5436465223) (lf 5436465223)) (node (lf 2056371) (lf 130850474541088) (lf 2056371) (lf 2056371)) (lf 16107307147))) (node (node (node (lf 9740205152082650513412) (lf 1026927928699289640) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1482931) (lf 136355549151352) (lf 1482931) (lf 1482931)) (node (lf 14967070931) (lf 7231862342004387381256) (lf 14967070931) (lf 14967070931)) (lf 1148555360443678942)) (node (node (lf 10330428900450345598984) (lf 963869285632622644) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4094124085) (lf 9371783753541599313964) (lf 4094124085) (lf 4094124085)) (node (lf 15369789637) (lf 655372) (lf 15369789637) (lf 15369789637)) (lf 3359031)) (node (node (lf 1017911383462019235) (lf 1117002668079775816) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 55531042054213) (lf 9150611997831264501844) (lf 55531042054213) (lf 55531042054213)) (node (lf 132507057823917) (lf 130852219371546) (lf 132507057823917) (lf 132507057823917)) (lf 3252619)) (node (node (lf 59927477723149) (lf 138554572824700) (lf 59927477723149) (lf 59927477723149)) (node (lf 184724396580936) (lf 135804450734112) (lf 184724396580936) (lf 184724396580936)) (node (lf 16712114357) (lf 882795692287361060) (lf 16712114357) (lf 16712114357)) (lf 878300893584719896))) (node (node (node (lf 1171595) (lf 864785695783780396) (lf 1171595) (lf 1171595)) (node (lf 1515699) (lf 9371846796239801221150) (lf 1515699) (lf 1515699)) (node (lf 1135028616763703500) (lf 78067473170444) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 14167680482238421270592)) (node (node (lf 221197) (lf 878307492936286266) (lf 221197) (lf 221197)) (node (lf 139100906021045) (lf 9150593961442522431532) (lf 139100906021045) (lf 139100906021045)) (node (lf 13208400242012121219110) (lf 1062957271447273484) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3227973)) (node (node (lf 8412490009117514285188) (lf 1117009265149542484) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 40136939708425) (lf 98415417589768) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192058031) (lf 1071946878649925664) (lf 132507192058031) (lf 132507192058031)) (lf 3359103)) (node (node (lf 11142328850567662002214) (lf 837761899331797032) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16443482325) (lf 12617441340) (lf 16443482325) (lf 16443482325)) (node (lf 1693423836756623476) (lf 129754989428796) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 1116976279800709144))))) (node (node (node (node (node (lf 1138821) (lf 1144021517937393688) (lf 1138821) (lf 1138821)) (node (lf 131404458762415) (lf 1134999474738790440) (lf 131404458762415) (lf 131404458762415)) (node (lf 12618104422856248672278) (lf 16577839214) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2039993) (lf 129755526299716) (lf 2039993) (lf 2039993))) (node (node (lf 9961593097067773902854) (lf 1008900883859898412) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1564851) (lf 1135039058096914462) (lf 1564851) (lf 1564851)) (node (lf 69825498701855) (lf 882783596853706764) (lf 69825498701855) (lf 69825498701855)) (lf 3449251)) (node (node (lf 270349) (lf 963877535123947578) (lf 270349) (lf 270349)) (node (lf 139100905971885) (lf 9371972904725949218860) (lf 139100905971885) (lf 139100905971885)) (node (lf 1108016365720846502) (lf 120952453726220) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3227975)) (node (node (lf 2751782947) (lf 1144030866671910996) (lf 2751782947) (lf 2751782947)) (node (lf 1646789) (lf 12013600776) (lf 1646789) (lf 1646789)) (node (lf 9372026984762366017742) (lf 655392) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 107212585435160))) (node (node (node (lf 872488965) (lf 131951999672350) (lf 872488965) (lf 872488965)) (node (lf 97318524526761) (lf 900818891184865332) (lf 97318524526761) (lf 97318524526761)) (node (lf 15101239497) (lf 639585914816921608) (lf 15101239497) (lf 15101239497)) (node (lf 70926889607277) (lf 8781532981377116962864) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 11812348040) (lf 864786795295408174) (lf 11812348040) (lf 11812348040)) (node (lf 8120705081) (lf 9150485872852442087464) (lf 8120705081) (lf 8120705081)) (node (lf 70925010329693) (lf 90162369658892) (lf 70925010329693) (lf 70925010329693)) (lf 3244303)) (node (node (lf 52228882915343) (lf 954868683447631936) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953575583) (lf 9298276001523035996206) (lf 12953575583) (lf 12953575583)) (node (lf 16712081609) (lf 78070694543374) (lf 16712081609) (lf 16712081609)) (lf 3490135)) (node (node (lf 31339370061833) (lf 1035951072684589152) (lf 31339370061833) (lf 31339370061833)) (node (lf 1794243) (lf 135800692178956) (lf 1794243) (lf 1794243)) (node (lf 811091) (lf 1071964470836232224) (lf 811091) (lf 811091)) (lf 109964250185800))) (node (node (node (lf 4764852231) (lf 864783496760524840) (lf 4764852231) (lf 4764852231)) (node (lf 132504104607889) (lf 1144031962760986710) (lf 132504104607889) (lf 132504104607889)) (node (lf 1794139) (lf 8117206978352254140424) (lf 1794139) (lf 1794139)) (node (lf 1139548160517701820) (lf 122054381387846) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10268893331) (lf 1135002772938129454) (lf 10268893331) (lf 10268893331)) (node (lf 138001394393243) (lf 9372080988917983051816) (lf 138001394393243) (lf 138001394393243)) (node (lf 8634112179769926238370) (lf 90164651393036) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3506473)) (node (node (lf 2214846489) (lf 1144019867797536832) (lf 2214846489) (lf 2214846489)) (node (lf 869299194305118384) (lf 9298167929425630068808) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16846266603) (lf 84667764310042) (lf 16846266603) (lf 16846266603)) (lf 3195245)) (node (node (lf 12416524425) (lf 1144039662764933220) (lf 12416524425) (lf 12416524425)) (node (lf 5302181903) (lf 90167939727392) (lf 5302181903) (lf 5302181903)) (node (lf 8121131109) (lf 11006509092) (lf 8121131109) (lf 8121131109)) (lf 138551552508028))) (node (node (node (lf 92919001391241) (lf 1116985075893731368) (lf 92919001391241) (lf 92919001391241)) (node (lf 4094074917) (lf 6346436652957855711262) (lf 4094074917) (lf 4094074917)) (node (lf 1810525) (lf 107761266884616) (lf 1810525) (lf 1810525)) (lf 70927023841377)) (node (node (lf 3959676955) (lf 1035926879670681652) (lf 3959676955) (lf 3959676955)) (node (lf 35738221977645) (lf 9371846803936382615596) (lf 35738221977645) (lf 35738221977645)) (node (lf 15906676933) (lf 1048588) (lf 15906676933) (lf 15906676933)) (lf 3522871)) (node (node (lf 55528357437477) (lf 1144024269602144328) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412670172896167502018) (lf 9298167937122211463254) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9298240007368016167084) (lf 8191201130125690634266) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3473785)) (node (node (lf 130304812884133) (lf 1144050654123114616) (lf 130304812884133) (lf 130304812884133)) (node (lf 8043744303020015894674) (lf 12013830180) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443547829) (lf 103365904662576) (lf 16443547829) (lf 16443547829)) (lf 900827138058944536)))) (node (node (node (node (lf 1138823) (lf 810734803673841694) (lf 1138823) (lf 1138823)) (node (lf 855780697969049742) (lf 954857688666898476) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14967038103) (lf 107764152582212) (lf 14967038103) (lf 14967038103)) (node (lf 8523833435) (lf 15838576710) (lf 8523833435) (lf 8523833435))) (node (node (lf 113811198828687) (lf 131952939196460) (lf 113811198828687) (lf 113811198828687)) (node (lf 1564823) (lf 7895981175048344272936) (lf 1564823) (lf 1564823)) (node (lf 140202833862815) (lf 78073915621388) (lf 140202833862815) (lf 140202833862815)) (lf 3383707)) (node (node (lf 6241394701) (lf 1035930178205564986) (lf 6241394701) (lf 6241394701)) (node (lf 1135011022429913260) (lf 9298276000423524368428) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15504023721) (lf 1071977664975962124) (lf 15504023721) (lf 15504023721)) (lf 3195211)) (node (node (lf 11342766243) (lf 1035945571368353878) (lf 11342766243) (lf 11342766243)) (node (lf 745551) (lf 990890333439754248) (lf 745551) (lf 745551)) (node (lf 9372026984762097385646) (lf 882802288551657504) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 107213659177000))) (node (node (node (lf 106501) (lf 1134993976845107230) (lf 106501) (lf 106501)) (node (lf 132503030849705) (lf 900825488254632000) (lf 132503030849705) (lf 132503030849705)) (node (lf 14295834777) (lf 9126903816) (lf 14295834777) (lf 14295834777)) (node (lf 114852675792889672658288700) (lf 882808885755805756) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 945853788618670227) (lf 954870335063883822) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12953526453) (lf 1080980470076440616) (lf 12953526453) (lf 12953526453)) (node (lf 70925010313297) (lf 107756703186956) (lf 70925010313297) (lf 70925010313297)) (lf 3375385)) (node (node (lf 87421577519247) (lf 1008911878976176192) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819226783) (lf 1080973873811882036) (lf 12819226783) (lf 12819226783)) (node (lf 1117024664420122824) (lf 6493992582353198022670) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3318163)) (node (node (lf 10920724719606218145800) (lf 1117015865977405536) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1925259) (lf 12013060108) (lf 1925259) (lf 1925259)) (node (lf 2056437) (lf 129749620408352) (lf 2056437) (lf 2056437)) (lf 117660831580246))) (node (node (node (lf 10134560903) (lf 954855489308098600) (lf 10134560903) (lf 10134560903)) (node (lf 8855301943827497287824) (lf 1135030261064368224) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 6241869851) (lf 846751500763136008) (lf 6241869851) (lf 6241869851)) (lf 70927023726687)) (node (node (lf 14429708439) (lf 878304193998700596) (lf 14429708439) (lf 14429708439)) (node (lf 1126003273486450842) (lf 1080962878158569516) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 59930162274341) (lf 1062939679260966924) (lf 59930162274341) (lf 59930162274341)) (lf 3440943)) (node (node (lf 53330676293663) (lf 1008916277022687304) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115490054320) (lf 1135039060915486792) (lf 106115490054320) (lf 106115490054320)) (node (lf 68726792429613) (lf 6936714446720102334490) (lf 68726792429613) (lf 68726792429613)) (lf 3285391)) (node (node (lf 26941055082509) (lf 1117019164512288870) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 96760446189600) (lf 16040845519) (lf 16040845519)) (node (lf 8389566549) (lf 7231916400593078714404) (lf 8389566549) (lf 8389566549)) (lf 756688309610414104))) (node (node (node (lf 7379454313395251101828) (lf 1144006673658003496) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 846777897163571364) (lf 7822194193255813709854) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 8389369941) (lf 129751499767816) (lf 8389369941) (lf 8389369941)) (lf 70927023611969)) (node (node (lf 981886983952621706) (lf 1116991672963498036) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 8389140541) (lf 9150539918246993887276) (lf 8389140541) (lf 8389140541)) (node (lf 15369543845) (lf 882808885621522444) (lf 15369543845) (lf 15369543845)) (lf 3506491)) (node (node (lf 125906229436579) (lf 1008922877850550356) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412670172895966150788) (lf 1135039062526099552) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9298240007367613317292) (lf 11006148640) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3219847)) (node (node (lf 129754989985965) (lf 774706006990356510) (lf 129754989985965) (lf 129754989985965)) (node (lf 64327672045637) (lf 1112496871106445348) (lf 64327672045637) (lf 64327672045637)) (node (lf 974951) (lf 122057602613296) (lf 974951) (lf 974951)) (lf 1008889888743620632)))) (node (node (node (node (lf 1204363) (lf 878307491057238046) (lf 1204363) (lf 1204363)) (node (lf 1071961176664227982) (lf 1116987275252531244) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16711868629) (lf 1112511166905303108) (lf 16711868629) (lf 16711868629)) (node (lf 16980599019) (lf 15972810832) (lf 16980599019) (lf 16980599019))) (node (node (lf 7600842271574581174410) (lf 1135001673426501676) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 9076653869361316282518) (lf 9371720700947792756776) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9371954918371161194702) (lf 846761396367736844) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3326217)) (node (node (lf 6241624077) (lf 1116994971498381370) (lf 6241624077) (lf 6241624077)) (node (lf 4362592303) (lf 8265042160611307880494) (lf 4362592303) (lf 4362592303)) (node (lf 16711999689) (lf 122054381387788) (lf 16711999689) (lf 16711999689)) (lf 3244369)) (node (node (lf 15503515811) (lf 1117010368419266646) (lf 15503515811) (lf 15503515811)) (node (lf 1679555) (lf 135799215603724) (lf 1679555) (lf 1679555)) (node (lf 16175194289) (lf 882808885621522464) (lf 16175194289) (lf 16175194289)) (lf 107214061830190))) (node (node (node (lf 565253) (lf 774711504212951080) (lf 565253) (lf 565253)) (node (lf 106114751766697) (lf 131954818285640) (lf 106114751766697) (lf 106114751766697)) (node (lf 16711950489) (lf 74771488407560) (lf 16711950489) (lf 16711950489)) (node (lf 139105067049149) (lf 990895278289109052) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 696345) (lf 1026916381881040942) (lf 696345) (lf 696345)) (node (lf 12953526441) (lf 8412724196293774934056) (lf 12953526441) (lf 12953526441)) (node (lf 15101321437) (lf 122052099178508) (lf 15101321437) (lf 15101321437)) (lf 3359007)) (node (node (lf 122606218043535) (lf 1035933476740448320) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738221944865) (lf 9150611983537613340730) (lf 35738221944865) (lf 35738221944865)) (node (lf 1117024664419893416) (lf 8781532962685419290638) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3457381)) (node (node (lf 97318121824393) (lf 1144037463741677664) (lf 97318121824393) (lf 97318121824393)) (node (lf 15906611405) (lf 135800021057562) (lf 15906611405) (lf 15906611405)) (node (lf 2056439) (lf 1062970465587003424) (lf 2056439) (lf 2056439)) (lf 125357412974692))) (node (node (node (lf 1122313) (lf 1008898684836642856) (lf 1122313) (lf 1122313)) (node (lf 483379) (lf 1135032460087623780) (lf 483379) (lf 483379)) (node (lf 14832853203) (lf 1071931485487104008) (lf 14832853203) (lf 14832853203)) (lf 115457138711704186634616894)) (node (node (lf 2214797321) (lf 900827139937992756) (lf 2214797321) (lf 2214797321)) (node (lf 35738222026797) (lf 1080966176693501996) (lf 35738222026797) (lf 35738222026797)) (node (lf 13134604253569890156580) (lf 12616957964) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3391797)) (node (node (lf 10625756967207516225560) (lf 1035937878545055816) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1728707) (lf 9298122900026426048596) (lf 1728707) (lf 1728707)) (node (lf 1639378441399468076) (lf 103364428267546) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3391859)) (node (node (lf 59926672416781) (lf 136355549110392) (lf 59926672416781) (lf 59926672416781)) (node (lf 1513262256791076936) (lf 12013060128) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16980582645) (lf 8117414159328276348964) (lf 16980582645) (lf 16980582645)) (lf 783709907374686232))) (node (node (node (lf 106507) (lf 810742500255236140) (lf 106507) (lf 106507)) (node (lf 1098981675319574692) (lf 9150359766565317345310) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1008927827197329612) (lf 999873890375745544) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 70926620958785)) (node (node (lf 2214813709) (lf 1144013270727770164) (lf 2214813709) (lf 2214813709)) (node (lf 106115557187757) (lf 9150548925446248644652) (lf 106115557187757) (lf 106115557187757)) (node (lf 9003074083391570215076) (lf 107757508788236) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3547567)) (node (node (lf 125906229436549) (lf 1035944475614822484) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217785703672605851654) (lf 9372081021903331885156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503584176538449985582) (lf 90165322481696) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3441021)) (node (node (lf 61027123601455) (lf 1116979578671136798) (lf 61027123601455) (lf 61027123601455)) (node (lf 14832804051) (lf 12013928496) (lf 14832804051) (lf 14832804051)) (node (lf 2023655) (lf 12617121852) (lf 2023655) (lf 2023655)) (lf 1035911486507892760)))) (node (node (node (node (lf 1597587) (lf 963857191004717086) (lf 1597587) (lf 1597587)) (node (lf 35737416622121) (lf 1116988374764159022) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101255833) (lf 12013535302) (lf 15101255833) (lf 15101255833)) (node (lf 17114816731) (lf 130856782774366) (lf 17114816731) (lf 17114816731))) (node (node (lf 9731948680) (lf 810743599766863918) (lf 9731948680) (lf 9731948680)) (node (lf 3825639449) (lf 1080966176425066536) (lf 3825639449) (lf 3825639449)) (node (lf 9371954918370892693662) (lf 990876586591076364) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3293453)) (node (node (lf 18144022421519) (lf 1144016569262653498) (lf 18144022421519) (lf 18144022421519)) (node (lf 8523341883) (lf 8412724199592309817390) (lf 8523341883) (lf 8523341883)) (node (lf 16175112361) (lf 738668406630514702) (lf 16175112361) (lf 16175112361)) (lf 3359063)) (node (node (lf 1384489) (lf 1144031966183538774) (lf 1384489) (lf 1384489)) (node (lf 1695939) (lf 12012748812) (lf 1695939) (lf 1695939)) (node (lf 958563) (lf 107757508788256) (lf 958563) (lf 958563)) (lf 107214867136570))) (node (node (node (lf 13221798021) (lf 810740301231980584) (lf 13221798021) (lf 13221798021)) (node (lf 132503030833297) (lf 1135023663994601556) (lf 132503030833297) (lf 132503030833297)) (node (lf 1117015867253227672) (lf 1062924286097981448) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 139104127525053) (lf 8191345268403510935620) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1237015) (lf 131953073414190) (lf 1237015) (lf 1237015)) (node (lf 11585104751533025091634) (lf 9298194933431208296488) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6778806307) (lf 11006148620) (lf 6778806307) (lf 6778806307)) (lf 3375401)) (node (node (lf 999903581552459926) (lf 1116998270033264704) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 96716463925156082222497824) (lf 9150485886046581620800) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7449960547) (lf 792718200034033690) (lf 7449960547) (lf 7449960547)) (lf 3424615)) (node (node (lf 101716168319113) (lf 1117018061242564708) (lf 101716168319113) (lf 101716168319113)) (node (lf 6376005711) (lf 98416626024474) (lf 6376005711) (lf 6376005711)) (node (lf 1859763) (lf 96768029491236) (lf 1859763) (lf 1859763)) (lf 16107724944))) (node (node (node (lf 84122371432583) (lf 1035920282600914984) (lf 84122371432583) (lf 84122371432583)) (node (lf 1532083) (lf 139654084034686) (lf 1532083) (lf 1532083)) (node (lf 16846151899) (lf 738665110377365512) (lf 16846151899) (lf 16846151899)) (lf 1148555360443678910)) (node (node (lf 10268893321) (lf 1008905281906409524) (lf 10268893321) (lf 10268893321)) (node (lf 68723570860085) (lf 8265042159511796252716) (lf 68723570860085) (lf 68723570860085)) (node (lf 15369789605) (lf 14764703756) (lf 15369789605) (lf 15369789605)) (lf 3408183)) (node (node (lf 1351717) (lf 1117002671837872200) (lf 1351717) (lf 1351717)) (node (lf 11953868501719538221060) (lf 9298185950421209350228) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 139104396091565) (lf 8117360110635189665818) (lf 139104396091565) (lf 139104396091565)) (lf 3375481)) (node (node (lf 11068316686594672459788) (lf 139654083993726) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5839167571) (lf 129754385448992) (lf 5839167571) (lf 5839167571)) (node (lf 16980549861) (lf 990882084149575716) (lf 16980549861) (lf 16980549861)) (lf 837753102903230488))) (node (node (node (lf 1269899) (lf 878307491996762156) (lf 1269899) (lf 1269899)) (node (lf 1564857) (lf 9298113863140357341214) (lf 1564857) (lf 1564857)) (node (lf 1135030266232471756) (lf 738668406630367244) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3162371)) (node (node (lf 499739) (lf 900827140340645946) (lf 499739) (lf 499739)) (node (lf 139100906021037) (lf 9298167914032467279916) (lf 139100906021037) (lf 139100906021037)) (node (lf 13208400238163494748198) (lf 1071964470836232204) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3260741)) (node (node (lf 8412526037914533249156) (lf 1117009268907638868) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120453641) (lf 74774776741896) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203907735759) (lf 11811553312) (lf 140203907735759) (lf 140203907735759)) (lf 3383707)) (node (node (lf 91277957943850287122137102) (lf 900812294115098664) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16443416773) (lf 13154803780) (lf 16443416773) (lf 16443416773)) (node (lf 13872528070710259515448) (lf 130854501072956) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 1116999920173121560))))))
set_option maxRecDepth 524288 in
private def p24152 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31ac633837b18d10e0e007806d1392149c1ce80070036146c1b58385070601c46358c6718d20dec03e8ea0880b0b4c03f82cf0c8618543e4891f047e0b5c44d4383870a06242938511073a001c00d851b06d616643028219075a005c2128431086e0f9c3dc8e8d12560a8c0d786bf0d821b0c363868f0d0a1a1c345871f0e761c7437a870b070625d44dc8971131a26842f783df06e212a420249759d2e25d44c789a50ba60d741ef84af07e93a5e18b85ef097a393427f857306e226244ce8675096a266419f861505a6190a495c937126624ac71c89269d1b003c1ce800700360dac123806f1d2d1ee600d83af0032144428d84c70a4e17cc74643858312149c288801b075e006428d84c7073a001c1b586050be60eb400b8ea3070a1094218843707ce1ee4746c94f1d4e248c1238e8c9d4f19d4337896112ca185432f8ea5850e17023dcc0570fee1eb43d487b91c721ed23fbc07d013d1f96499816710f90e161ce800700360dac10c80190fca1fcc3fb8385097a17bc11f824702fa1f4c3f08167054606a435f868f0e7613fc1bf837d1bb93a8e02b807d00b23a8604f87a484e3097413849c993923a4603e8e909ad323ac13ac25d04e927264318189043227246b4843708523a7e3fc8e93816e25e26b4c21900fe26a4749843112f23a742358d89096a35a407e8d069d3b0eb41ce84769d27218c0c4800f000e1fe403882a9035e1b1434486b118d612d406e80b7018625e420b8990939310cc28b8439085a10844d489c90ff225e44c885ef05520f7c06181af0d7e1b1434786890e3e1ac420384ad01b901b60368e9292d30dc41ae8e22870b01643c2438387060e144b4837113720d744ba4969931a0d744b44e9b9b7e37c40ed8cd49d330c6c30682bf84ae0afa72bc6211cad3a0e0f6830102fd01b603685111d3d31d61c6806e80db3a0c03e800f000e3a6474e839d0036003c003806d0f821ee428d852706d61ed43d28c6906e21eb420b8c750f513a661ce801b001e001c74a87c10a36149c212843106d63a62741c39d00fa006c003805701421f043c6851b0a22149c1b587b50f721e9402c8785084a10c43d687a91c730dc41ae8e02842b01f410a85711d063a4c2c9857d0b023a6c02b80a10f1a38e43e087850a4e01643d24e3980fa015c05087b90f920eb41d2839d0036001c75087c10a361094218843706d6125c3d287b50f5a1ea43d8848306e20d7471c4ea180fa015c05085270f813a6e74d8e9f9d2a1f0274ec0a1071a01c274dc07d001e001c28d85271d3601c4050878d0f6a1ee42f7807d0142062c726873b0d1e1afc74e82a90f093a7603e80a1035a057c0b381ed0f213a6e007839d000e006c1b5842508623a5474cc06f0f4a3a5e3da87b90f5a1ea41ae8c7386e231ca74ac07d01453a4e03e800f000e3a5474980a300dd3a4e03e8e929d2b01f41c68e9381421ef2741c21500fa165c4eb8e831d23015c04f87bc9d1f059c0d44e838b2e218c10c85711d06256428b8521087227244dd87f90bde062c1548e4d035e3a2e39d877f0d7d3a0e2f9859710c6081c10c8571075e0e94741850b0b0e27242f7818b0f7a08c449d82a3035e1afc362868f0d121cec358850106e2264420e842513521fe433a815513b6037430a80c10cc2124c4134e8386f2165c00780070a6616144ef8e8300e201bc21b823113523a1e337893a9d07277c74389a90cde3a0a743c9bb073a0de4003801b06d610a44bc8c7586ba319a10ac3ad074a0e7403e801b001e001c1098e8b06f208542fb8199042e0c94198832f1d1e218c4eb893b13be209c2858e8706d626ec4d484370852107403887f912f22644250805906ba122c63a4e8f846a14443e04e8b80fa084c74582350f823a3629387a49d1701f410989d712b217cc21989a91d0e3a0e49d82310f79085603e821304320854741886313ae27240c585f30bde1ef4118893b05463a1c4d48437085210743fc897913220164061837107be06bc20486bf1d131dfc38f4e878cea19bc4ed89df06623a1630a865e9d0708d428d87c0842b0de410c85330a6a08d411482330f72001c00c817d06f2003c03782150f19317661b8c3998ba316a61bcc39186a0dec61b4c5d83b631ba10ac18b0bde0e741bc800700360dac3da87a10f220a8c0b381a90d7e085425e868f0f5a1cec1b884fe842b105c21287a90f0a0d7402c8c5c8427084c14682149d0305640ce474f8dfe1ab63a786ac9cff116c076426f84ba09ba324c6490b5e191a167c25f0c360b3a1a7c25f05910d2e1a7827f069539f619486608e931d2437ec75d0df9102e2f8840a83ff07fc13d86cf0eca1b8273dc9e7135a19bc49f4e5984c6033472c40c78192031c24c83ad0045025603e80948d03020c34e86810dfa0d82396c74f0e5939e61a884cf06c139de1a884cf00720d8273ac5430761020e03b80829ce701e40444e71838a01ba737c2b9069939b62038e6b8b561c843ba87568e071db43814e698efe1b72733c1bb00dd399602380889cc707040374e5b8666185472d46a38eda1a8a730c74b0e5e1a7a72fc31504ae0b5c15f4e5d87be101a72dc5f5091e198272cc5f7032a0a5a72bc32d05a10b361968621059939561e980989ca717d42c28e518332141a727c4bd09a50a6e14d825502d60b9c1344e4d897a13f22fec5eb0bf9) (q (ReplayFast.packedGroup 6 0x17d419486150cbe1b3661c8571055617ac475857b0b02239c44f818b04360c6c0fe86cd0d9e1a3c343875f0e7e3aae300859f09f93a8603686c3107e355e1818ea0907f072c00c8007129e355c338866b1d7e3aac435884310de192430a855b0c8a05f442d85e3107e0b840b58d4e9d57072c6ab86710cd63afc4a78ec11236247c1948eaa9d83072c6ab86710cd63afc00c80071d820ca475582e11d860d1c157817918b605946a74ec3848e1f126a7c07f1a9d3aae2fa86490c2a3aaa760c1cb00fe006400389eb05c219242ad817d138a059c6a7cdd71a9e04146614ebf875e0e744ef89db0c9218542b485df0c89355e4a7890900fe0b844d48ebd1d7e0abc410c347064e20840738d569d7f215c0e58019000e05e446f81651d5d3af612387b09d7719ac4ef823d11351b0e3618e9c8deb0cfc37a86870ec6180213bc25d04ed3ae63e787db0fbe3ade16d8c388d8701b41fb83fd0d853ad6335866d125d3ace2c08212929f01fc12f894e9d6318543214eaf80fe353c07e8cc29d57164c32f4ea7835e1804751c6c50ea61d9a6eac9df1baa226a0a0cea7028137562af81ee8d870eb41ce86c308f637547518e971d4e0d2c75580b51d5b1f4c11e87f89d5721dc11e88ea9d4701fc167807d04ba09cc13f8283055e04ec75387ef121224bc410815105b23a8a753c66b0cee251c43e893b0c2a157c3214dd580fe0e741d6847b059e01f400c80070396375412e827704e605f413f8283055e04ec753866b0cee251c49d86151d53156c3214ea780fe1fbc484892f10420bb40a88ea381ce35026eac39d075a11ec74b81cb0032001c0bc866b0cee3a847518dd51c713a8e30a88f705e230e26eac34b0c863a8c0b28d6f096a0bc46ea4ea391d623dc2ca85f50652197a750ce8d0f9d1b0e70186370c7e1b0c3e788570cee211c1818e8d816a20fa361c6c3102a3a3474bc8df016a1fba746c6771c720c143e980b510ed38e646880b50fc12056181830710fa19dc44346c385560b4c0e58e3904ba0c0c17e88150fde2424497866d02a20c5411089a9136a0cfc2fa86f50b821a1c3618e8d04ea3a6c13f85970cbd3a361558019000e057c0be84c3134a062c0d4481584ba072c00c80070cd619dc4a387e111f617d40a985c1102a39ae13a84df02f9205603f807d04fe0a0c09d88151caf039c69e4e3983960b4c00c800702f238e461c88de9c7330e43ed81531c1735bc6c581db1951380e1d68dc5873a11ea6b4c8570ce221aa634cc3918b7237c33888f298730aac2f582550b9605944f1c60104d222ac3b049cd828226c4339892e828319c433b8942827b04f41478140939326244dcc11302023242063c5f5018d05161998144932b178c322498f848e028a4c4c07f196a03f46a4497d86520d324a7c323059124fe2f4830308e619120a2c07f00fa033c0a248c3855e17a412e830304e522de39288b18ea61d023aac68f0eaa16aa455c7750dad21ce141827f00fe01f409d48678c421982429c68f0dba09ea207c77f0e75085600c800f0cbe19842c0857b081e0852425c27b1cd21aba419ce6b1cb9031e1948615018e19823fec07f1066226c48f80e705c2355a2dec5bd052d1ee615481af01ba1b143a986b08e1726244d28371129d031e1d683a500fe01f400d8019001e001c24c80c70275145e2f38274880b0dec5c64385816a237a1c1c09f0f410c5e0bc84f681a3034414b4215833a0a5a0a7c0f5020e30a2036c06d043208541d783a50706053c2b8859710c6275c2c5858d0c0e181428b850b0a0a0e14202893b0e1626ec18b81691ad10c5e18b82a3031206a435f868f0d9a07f2385c019000e07840bf85a384ba09ca202c23b0f790e164dd839d000e006c1b5895910c60064007888f049a092c0be816706520e143fc807110a50e162f9807d086225e404f835d01be2fb414b43838432230c41d88bf0b32146c288852711761e5411f824707060a8c4534383916e12f441d818b0bde22ac1ce800700360dac00c800f02fa21cc0b381a90d7e1a3c39d84ff06e222c421280710fae016462e414f80da01f41c189d7029e25741c6809f0f8105162498144829f1664433800f000e0de43dc835b0ffa14244e6870b070a01c403785ef0312086403f823f048e224c49f82a3062e06bc35f86c30d1e1a1c374873b0dea053c4ca83710a0213fc2b985a313ce397c48b825f1cad053e49f82190bf2107c4d68e7b0cea19bc4f186150bbe19742028493067e053c415470b87021c2a3fec7b906f2219c00c800f000e14d44df85f706ba25f43e0823f048e05f44498167109601c43fe885380b2316a425c93f075a0e9420c842b135a39ec33a89e30c2a197432f833309311ee61bc8599073a006c003884b0a122734429836909de0fec3dc492b84be17d431085c08f731ee403f8cdd01fa356a3dcc7b900fe24ac4c6ccdf12eb040464a492b925637140ed8e0e92570de4007800706e20dfc4ca8c39083201c2429c379001e001c7028e0306fe0dc4633899500e2107c6c184b51359212e1bc8867073a006c00c800706d626fc3e0823f02fa224c0b38dc28f731f0411f8892870701b41ce801b000e272428d85110a4e0dac1c1885f10b6212c3dc84250862214c71c884e8f73212c007800700e20e14363c6c71c0a1c2e1be8e0a8d8f0e041bf8e02870b) (ReplayFast.packedGroup 6 0x3442f582ab04a618043af868f0dba0b8c3e687d70fda0624062827a85c718542fa865d091a034436182e28b53196c25c42e385560cc418980d10bd601f4300875f0ed21a3c34586dd0d6609ec0c488a7101a053406e8057013e1e52129c25711f61f7c409814d179107f600b80d10c2a17d42f588830cbe19842b8857b0b02120424682e3055a1b0c0fe879104aa095c3a088fb1146204c2f1821f029a19042ca8bce83fb211c421883b1012217c12b8315029a063413d86e10d0e1ae4073812a802f034430a85f50bd601f41948e7d1d7e220c32f8481096e12342b8857b05c60ab436185a9002e210c41d885f04ae0c6c0c6827b0dc21a1c36781fd0432028c3c640178bea39f42468ebf0652220c240865f0af60b8c36182ad0ae21e441298255002e0abc3a047918bd61e4445d890f03120c6c3f747918bd6062c300875f0d1e1b7438f873b04f613f42d38407120a0c7440f47418bd6227c46681890636095c3f746478efe1d7a2d4c5c30b8e172c32286410606156c47142e38bd61f3c3e687d70fbe1fb415581890636095c062827b0dba1b94347868b0ebe1c9c30085a1080d02762fa82c900da17ac3238329013a220c25b80d11cfa198c2dd86090ae20b8c75f857b0e8217142d487cf0f9a1f5c3ef82ab03120c6c12b86010ebe1a3c36e827b017e031420887ec8b5316a4404880d10260c6c12b87b9017e104436145a98bd603043f288431146243c3c8818906421a3c3dc873b0b5213f23f2c0c1055a17ac12b831d0f7220ec42f818d0fdd1ee615685eb0f221a3c36e827b0316062445d4791855a1cfe2f5873e8e8317ac435880110ee231c48d882f13a20aac12b831d04f61b74371868f0d121d7c3a08eaa85c701b448989db04ae218c15585eb00fa1fe441380c1063a1ef43fb80a3031208ec13d888f0dbe0b8c34286eb057d191e036864713b619cc49d4647859201b43c886470fca21ac4008943044226243dc805912c2109c4c0c0b713011ee646388770f7126260a680d1105d231e03e8185031606244e888c7126f15ec19882168fcb0b24036807d0ce6171442387e1126e1f9410c821b1d66229a49bc0591246109c05b89268fcb0aac2f586010ece1a2436289470362062c3f28509126d251e15585eb1d4d1e4603687910f8a19cc3d048978ea61b12114c07d04523aca3c8c07d047e028a323c87d0ce6225a04ec07d013a191c447898f0f21191e19486470fee1ef419486470fee3afc3ca47f780fa1fdc4c788be8fef01f4118834d0502083a323c2c900da191c4a387f700fa109c05182471d251fde007800700e21fda4a3c32911060ab42f587c50f3a1714171860d06360afc3cc86e881a301fc03e848f0279005e2fa8017001e197c33082151d7a123c068488380fe20de12f862105a1191e04e83290ff23afc3eb87d30f9e086c32382470f09191e3e987cf00fe01f400c8007069a0abc43981790fb61f340b28d2f1ae204746a6409d859201f400780070396191c18088370fb63ab405d87e9084e01c404e8784906f191c180841506020bdc194807f047a0d3443980b5119a203c0a380e71312044c64847ef84f61b743ccc68f0e7f1d7c30046f5816a1e62323c3290c8e072c3fc8ead070a0abc1a346478652191c15783488d87030c060881e8c8f10541c2c23d070a07ba20ac0b511d50e1600c8007047a15740bf81e8859301b400c80070d861bd416487ef110e10541c289cd1d2e0ca411e864703de07a41a3855d055e05fa323c9cd060202d462d4385910e10543f786151352157c3238815070910564d889b51d6a10544d442c98dea1b0c03686710cd61cfc41b82c91d763a8444d83051ba920de435883710c61056182855f0c910b2639f832900da19c437a85eb00fe0aac20a88971d2e200411e8ebf118e062443b8883128e353c357868f0dba09ec18d891b04be0bdc1644d4f82a603724a3c07f04a6095412b8c5b12360c04164488380fa015c05087c490ef030c0608999028a20ba20ac73f0dea1b0c00c80070c2a10544478305129e192432289130ac6178c0bf89bb11d60b740b48d4e882b1cfc19485f50c2a197c361806d0bf6105421f85e10b26190220ac73f065217d430a865f0dea1b0c03e800f000e220c43b85e1082a19143208071060a1654050879091070ca42fa825d055e085243bc8770b26192243bc305110602ec43b473f80da19dc33586f50d86273443e893b128e157c30a8647102a38e237ac06d0e7e3ad437a8c69928e19dc4da46f580da1cfc4e686c30c2a12ec42b87ef125e26a411082ab0bd626e446f85e30c8a190416982fd0ab624244d0831502a2171c37a47638eca1d8a4dcc2e7187112ee03689cd039601fc33b893b108e12ec4688c3905a60b6c16788fa89770aac30a85f50bd60eb41d2825d0bc619042a6855b0fca24cc2e386010ec21a1439a84d3097612f42e089370af6197c32e883f8666103424c473f80da1cfc6b486c3107e0b4c63489b1055e26e24d8cea1136a19944d84ea18ce219ac4f549b99d2e01fc75086711002054c4dc8d889d7f01f41198eb29d430ca47504cd580fe086c6f68d55020a335275ec019001e15ec2c0819c9d433af41a64e97935219c44ed473f80da1b0c41f82d306060be47508e970e7e30e44664e979d7e19ac74b4ebf900a239e05a88f68e7f))) (q (ReplayFast.packedGroup 6 0x23bc4f382dd13ae090c1a383271056127424380e71acd01b62f0812d001e050432286490c2a01b20a0c00f0bc204b415b807f059e08a430a8633028209cc48482dd1352090c4104273856e19ac4ef8243068e07bc19387fc84531784096800f0c8608a4036c06d0283237c33588f680db01fc1678019000e050433589df123e090c2ad855f05ba37540c0806d1389050603f82cf0032001c48482dd028108a600782b7075e0e941ce85f50652197c1a3822b0b2a08dc2c5850f0ad104b609688df0cee2342096c65d0c2a190c03f82cf0032001c0968909125e0b540a0c9a90ab6157c0c089a100da221a096c019000e19dc0a0893b03960bc42ad8933018f0604036c16b1d5d003e03f806d001e16d41148677018e211c09682cf11f609cc468838505ba178461c8140870b249c05d88d084e709742f1814d856609ca096c5b500da04b4063865d0c2a17d41148677108e24ec00783ad073a0064003814d11a209742f182b3102a0c1c25d847707ee39ac2e0414d85a60aac2f582550b9630e4300887d0ec2157c34286d704d2057c0f6823f0f41031e03682290cd616d400782b9018e218c4ef85f506521854441865f0692244c169830506061b3444740c780da08a42da812d001e031c1c1866b10de0e1447b82d3060a053210ac5eb0b92397430081458c8e1c7a063c2b9075a0e742fa80c70652185420c81450cbe0d3410a84770b2a19021c2c07f059e19ac00c800705720d2c1a4832910de277c47b891f1d760e1416d816502f23702114c5b5025a01b411489a90d0e16d41c182288d0f215c46f8687129e0e144848eb7110d1a1e16983051872221a114c06d025a215c15585b5001e17ac32e892f0bea18544d4868704521abc30087670d121b140d4815f0d62237c4dc88870abe07b411f87b08d63057c159868a8d5f0aac2f5859f0b86171c2e485cb134225b446f855b083210bc12e82b30d1619040af83f70352170435f84c30d1e2694385873b09fd1a360d4827b1cd21afa114c21f044222cc11488868d17178c13a468780fa06140c58189134a24dc459465d9d6a31a232dc0ff0222045464f45b58cb6005a10ac5f5075a0e942d785b50cc2085424c465b825a380a2d4c32d1105168634686da859317d430a865c83fb05243d041fb8eea1c72096c12d001d053e6588caf06f632ca096c42b000e0e7400d843506d201fc03e8017096e04f409680f501fa31f46588caf196e32cc093814e825b01fc03e8017096e04f42158007073a006c21a8369025a32446508c7b1936327464c8123029f0dec40c412d80fe03460838d3c813b0e741d6847d002f01fc4e4807f0b51003e036807d001e001c164801701a204b4156809d0cda19944a1886b1302109c209807112c2266402c80c3016a053c47980dd055e17a435882750d12057c36281b10432028c3e2409d825a0ab42f5800f000e21bc4f585c5013a109c209807112ca267402c80c30c021da434586b301ba053e03f814e829b30e444d412d9002199440240d180da034409683830fb61f3c0a682d3060a07f20a6c94f06963ae4756412d81a20e0c0a680d1070604b416483e9084e07ec02c80b511a904b606883830592034403682ad025a01fc03e85a1027a0c9c25b813b017e03742d4c10701ea042c64f45a1855a02d440780c1028e0372096c06d055a17ac359868b0ed204b42e48600825b03440968383016a23621c1c25d06060abc171c5e304e504b603680d1002e0b2409688c311cd04b620986b30d161da4357868f0e3e0ab42f5807f00fa230c05a88dd018618042d0812d080e120409e41fb81a2213c4618e8c825b104c46186c3101e2374245840681a3005c164806d01a201f40078007025a1f8405b8927084e01c41c1412d80fe19b4402815113910346239812d0cda201404ec0b71309005e164806d013a005c06884731d3d04b649380b70fc1034603682c9013a005c0688481091a123c09681fb0f9e211c1948d5706920abc74641fb80da0b2404e801701a2123c240848d025a07ec41387e100fe051c4e44253828e395a0fdc1fb0c2a0ca412983490c8a0abc2f087db01761fa2129c2d306060c143ed81fd98721f4a0fdc61500fa003c00381fb084e24fc038809f0de907ee0fd832906920abc0a641fb8606053605a80b711b104b62f5807d001e001c15388270ff2264474880c1029a1ef406e809f0d5e01c434784270e3e39744bc40d18c2a17d473e86610cba0c4c1968333066215c441388630ff2030415685eb00fe03442ef86410ac6092c0968913117e095c0c4821f03fe35540938dee825b229c66a887c81a317ac48988bf1376095c0c485c70fdd005e30a807f001e001c0688017025a170c2e385c90b9607ec32286410ab624cc42d88230fe625c4471814d084e0bf40388953121601640738c4883f7034430a85f500fe12dc2398661124e1fa440d832d029a395c480412d802e034430a85f500fe04b425b84730cc21974196833103f607f43f087cd0fae1f7c10f80e70292165c69f41fd83fa02dc40d41fd828e07f405b890083fb01fc72b41fb8f9e02dc427412d802e034430a85f50bd607f4189832d066216a432e8481091a094c3e78847108620ec40482ad0d86095c0a687990d6e1b74096827b03f63632129c6150bea07f42d4865d091a0cc41968313002e) (q (ReplayFast.packedGroup 6 0x2423e9c07d1ca9026603e809885a3097c168465f8bea197a076c07f01d90f9e1ab83e686d30d541b446638bea198a057c263015d1f3e2fb8e508a0f17dc283429b8baa0a6a263c359098d0d9e1aa836686df0d541b7436b86aa0daa0aec26102b9025e03e8096812701f404944118bf21042081c45902051f361ca83a108ed1f261008e808f8b080414b47518e5e1d423e0c4dd09d617023dec3b306aa0fec1b747b98c9e15da044c04700f20d4c34986a50e0a016c02e808701120dd4061832103121a32340c03303b6133c34047ad809e1eb23dac4f90a651eb602882968f5314f42bb468d8d8e016c154868c8f4b3a2c0d447a18e92154a34bc6f10d2d1e761bf83d880eb076c6e0407380e6001403a479986aa0ecc1fd803f06d1060e02186c682f7060c005817a8f2b04bc14b410388ae170207cc0f91966040c6a346e784f61bdc37347918a7214dc26185068f1b175c3214239807607040c1410586aa0ecc1c5803d047103ee0828cad192e03ec6794105820a03dc0878d64820b366c0828d408f13075c66b47858d261a6e3b7869a8eff0d5c1d8477d86aa00fc1b547579c6218a471a42cd84be0b323a5c931129219ac4a047478c3e1982316c62d0aa91d065628ab90cd62b1a39dc51d02fd1c8e3ab85aa8e3f004c0be46bb8e621aea07cc10d01f23272368c7470ede1c5234ac6950eba1b4238ec3fb08e91c2e3b287228323064410842cb84be0b2a35ec71b0de21af22a4c54b0a92170236dc07d0db51bee00f83b08deb186c16546f386b21702374c2b7068d1b766b180f719e11b6e04b80990daf013405346d38bc2190a367c02707211ade013808287230e4435b46cd8bf217d424b46c5877a1b1425784b11b651b161de86c51c7612d46ce46c7804e0172362c3b3077a3832107c20f0b211ade35b80828d87098c13080228d6f39842aa46b38e5e1b4a358c18b1c991abe25883dc893f1cbc3a5449b893e0e8424d46a787460eac24c46a18bea0cb443346618bea19821c4c61b0c850db601e838906d9053612e814c8d1f0b3c38a468b81060f5c344c6a10de21c6a343c2bb06520d1a342c0e71abd19763ae86948c8f1dbc3a344a1883e1282301c1651b7d16d619482bb06990b0612b80e7058116a612b82c0882b0a0c13f813a88131dfc3be42e3851e0d32113c22701050b3e3b786fa84730fec1b442278d421bc438041fd8e0e1d7435341278efe1ba200cc5eb0c05003e00c807d001e0b8c1678127044e1ea43d28435016e1e12093c22705c6006400783af074a0e7403f807d0036001c1bc8369002e12dc09e82cf081207f411c81270f1108e600782e3044e08e2204c2b704860d341a58329064a18fc2cd85150b2107f60fe8788847301f4167823906ba1ea2167c245014508e628f82390f69049e0938da28473091474a412780fe01f469281271a85089e00c847309720064209842708e610ac2f0800f05c614a403e84810a3e089c11c86150b52396c32282d30b32028c3e087b50f5a1e243c2879d0bd6171c061831d055a18043af868f0dd21c7c20a82be8473003c171801908260e9429483ad094221cc11c8243048a1e843e0866d0f9108e603e80a30f821f2433682290f41089e1ce800700360e941d7851f06d614a41d6807d0c82185425085150472166c2c8832f044d08e61218239037a071416784090c8e248c336895c881321f43368892859f0b3c4b242e380320b8c0078019081224ec03f807d002e12dc09e8827029201fc4bc839d0036001c05b80bb0ff223ac15e84350d160da44ac8173029e26ec07e835d1a850cfe379833e88130b8c204834b04821ef2204c979060602ec47542e388e6005a167c647113508b626d85c0818f03141ef840880db17d42468661051e104200cc06d0b6a031c1d2800f00da16d416785f30bae146400d83af0032148c263807d05c6162c1988191041e08b43de46478d8e31722dac06d001e1ef41208e94825b09542e5812c8b4b0fdc2e044158b4a101a1c2c5df0ab61902114c3270699089e0c8820e80db01b42f08228825b17ac15089e280db006c1d78019001e147c28a84c70a5201b414282b7056204b411382e280db003c294806d052217d40968243069901b6007852900da10541c2812c89770a341a6438584860e7428f8007003614ac1b583a50a2a0ebc00c84c70a520eb41a68287051e0c9c24e84bb002e0eb41ce8384897717042088637080210ea20ac41500360ebc00c800f0a3e145426382e30b2e25f411342e38c2a197c1718ea4844f01f4007861500360ebc00c851f0a2a131c294806d0b2e164c3208e9d07ee24ac18481ed03820284113441580360ebc00c800f0a3e1454263852900da0eb41ce825d060604b430a85c105c6164c320838587ee11da171c615075a0e94164883f0cbd01b6007806d04ba0ac417142cf9352275c33b893a84e7177c754406d80da08a61d6839d08ee005a113c7c10f6219dc3d04141856e0ca41218346825b197473d40c793523a1c4ef406d8bc201fc167800f075e0e941ce807d00360064003806d025a1854322864307ee050448b88ef05ba275c2ad855f137e031c44941418bea14a428c8523098e15a42e082870512197c2c58227041d04b6007812d028239ea096c00f025a05062188529082a1fe2096c2b7075a0e9403f89ad122e) (ReplayFast.packedGroup 6 0x12f427f412182421d7237dc3c107b501fe03f8465058e1bea1bac3c706e9150629e85410e19201602386a30e06201473949e782fa05ec0ad826d0b81278e19b822493bf00b41c0835e93b700cc1af491f870e0fec4c243758e061a8c0238375010e100c48f49d7876e0eac2ac847c93a3010c1bb49cd8c4a15424e4c1d701050e460eb8390938b13a42b349bf818a1bd215ec067057a038a4acc3bd12b1237e02083c300b6197446f49bb8ed61802374c2410dd1229e453805a9373010c1be805a936b06a44d8cea30c0126b619389a889e31a6c27849a985720d2235ec65d0e2e0f720abc3db0d7a055a4d2c6010e561d8237dc6fb01e126861c083d680270014009499d87820f624ccc23b06950dbe1d9803d06dd26461e3837493130f0c1eb498587660d9a4c0ca35147a0d745244979891e0ccc33142f1851a06541a6824700dd0bb62f582ad01821b7a170c2ed05e20b84594497192e20b6416e8aca92db07744b6497195920ba4568496d83b237224b2c381005a016a4b0c3c31ce5257638983d892b31a6c38a83d88f0317a413a46558c161954317872f0f01254e1e183d8929f1a3c1ec4943806e0d7a49fc3d9006e242a49dc1270ee124de019822706bd24ce1de83d8925f17dc2fa8586924f010402e48838d36220a491c53d07821b8a48fc11b0931244e489837b12371c5416787e8922f11241df86e488ff011c1bb447988f20e6423f4375808e0dd2363c68907b51a3601380410eb2021c363805b0642030410d81890d19244e1bd889a921f010c1ba490b8d1e0d7a484c3d3012924160c581ac8adf146c0be45678ace0e6c2b7490180b2251a30cc46101dd185e30b8619076123ee1bd83d691ef0d541d983b091e7172c30048ef8c2216a2475c5cf08de18ba32ac60b0ca9239e19885810fbd238e2bd866291bf1c5c1ec48dd87860f643558e7291b3185433048c38d3a1a6c37e8e7911860d8246ac455079e0ec2468c88f0e61233625783d4888f11dc23f84470c4a1b8c3a285548d4f1a9c24b83330cbd231e38b865d1029230e02186930e0a016c02e83770552208a27ac4f50d610fbe021844907dd22fe44b86d8916706a445984d291770eac2b448b38e561b0240ac0291029229e44983d69147116c07847238e461a421c9c3930e5a11c2406c56f0ad2185c406477589ce1dd244fc3f7101d1aae355871a913712c41eb48938d2e1c6a447c7070e2d221e3448082910700bc041487d88c2050a43bc5430b1921be18d81fe90d7067c1264867865e04de09b809290c70b3c1b0444d89861702225c047078e021a1f7c44d089600b41be837500b6030c1af836106ea0ddc1f784bd1cd9217e1c6807286d70e2c1b5485b838205fa42bc621065a197a3f4c0370fd1131651a8a4306e2292a0cbc197098a0572427c4b708e9154e29e8552908f038406f829690870f24371432f81260cbc04a483f86ba24d23e2c13702720a5a197c32f0f8920ee01d804d0136399a417c16f004520ae10686da904f014c02a82968f2b04cc3ca482383161e9435848218b32028a40fc5dd0c0e09c2009c01302fd0f2e2c685090b21048e1e58123010d206e20683e69033010402d481581ae016a409c1cf01050dae1da836a82db05b4011480f8a8e20362a285c090130074054817904ca02f2402c37703e613e42c54801820617042a383b0898f01f41e985930a8613a426347fd89920d82279c3b509e51df600e817c89e713cc3be47f3839e068c3f9818283fb0ddc0fe87e0898f131c3fc47f78d6e1e1436344f18396020a270c3b709e213843fb473d897a062c27e85d30e7a1cac26947f9876e15943bfc6390c66040c3bf85c08fef040c23d84770c6616923c1c54303c61e0a3f9c7850d6d1fb634d86b68f7b0b3c32e87738ee61ada01fc03f09e61ef21b5c4e706d51fa61f8835e845b1394116470d89a61cd438647e5872a0e8c2b4479d8a861e0e2ca85688eeb150c2c9856887ff151c2a283f907fe17023b9c03306fa060c0b383608edf13a40be476d8b3213a42b44765876a166427385688e471a8c04344c782b6131a27ac7230e79138e27184f50b8104a609486e68ebb0104043475b83ae1ada263c4df0a06131a3acc0411ce51d4e0e080708e9b188419682ca8e6f07e43f041b7836e070c14b468d804e1a32398c3bd0f391a061a88680818f17c406346b18bde1ac237bc5ef1c9913fe2f784fe8a0317bc28044fd8bde13f21afc35106bd0d8e1a8836286c30d441b042c384ae0b0a203c5f1080d1bd62f88e5c8bff17ac2ff46018bd6180232bc5ed0cad19562f6865486e70d4c1b9437786a60dda134c25504d1021e03c808686eb0d4c1ba46f184be1bd2364c6f70d911b7e3b286de80071bc400146ab8de21aaa372c76f0dc91c9e39887268d6b1cc435a47358ea61cda391c7750e45114e3ba84528e5f1dd43b9472b8eea1cd2375c7750dd51c4639787828e0f1d7438346e38eda1b8a33fc76d0cfd1c3e3b6874c8b571d6c2d5470d8eb216aa229c72b08a50e4e38883928dcb1c3c1c946e38e1a0e4a13dc6e504f51b86371827a8dbf1b8413d46838dbe09ea001c683000519fe33f80028fc30f1c03c8e6486d700f41b5436d86aa0db23efc5f51d091f6e2fa8e7c8faf01fc73f40ef80fe03ba075c07f01d503c603f80f081e701fc079409180fa)))) (q (q (ReplayFast.packedGroup 6 0xb3c32e89db02b637aa375c3bd11850e4630786eb0066272434d871507ba075c49b83d9072211a449983e90c4a128c23c8dab096a3912375c60f011a1bac3d08c6f1c1e0f645fcc715059e2f664ed87170cba056a375c08d0ae2393c63744f1855e0a5a0adc0b712350236307808d17b21bac0ad81071b21056e3408dbf12e213241c6803b03823534278815902b6141a375c681184236fc1c683d3038235545fb8bf90dd5308607b8d7e97b3041c6ca408d8c1e00cc748868103ae272449b869b07d21c5449983d907ba0e44251862508d2023423c8e42811b0efc0468de11ae902361c6804d1b921d4c61084b517b236b45eb808c9843391c0268753071a372460f8c21011913c601989711266132438a84f102f93a4e25a83dc92b325640414e918c1e398e0838d8a9b9300ec7314749839e372203dc3c900f5075629e87e90e920752746c5810b0a14c2727ce0f005a2b4439881a30e791506021802d15a2243c1bb891b0186393a29fc53f0a813a2e19283468dc717cc22143ef86a21c0c1f786e29d0f14f41e286e29cab0ca4331460f8c1e3372716c3c1077a38b23d2c94f1ced036e358818b01b61e922c4c1f30b11274620685c08e7b010c1de802d0e2a1c4c38b82cf0e0619744ef836113a21cf402e4e4f8dea22dc3584de1896a378270fc4ab1c3d35460218d509c9314f42aa40b3816619fa69fc8b10ecd183e654860f1cfe30bc69f873107ba12d46824d3f8e2e197469f8cda8e7f103c39f4d51918e1cc251bc5d31287393c37b840f0e65183e5d5860f19b91d4e01d838d0ea502ae055802290670974130817e8ffb166c51b47a187820ef4724460f8c1e338a0dfc1bf03660a5a307ce7f19b60ef472e8715059e39dc65f87a1195101261bb83730aea000402489230c1e122441947a18f42336c1de8e5d0e2a0b3c0e0803b009a39fc1c6807101c21ff44a18d508ffb05640ad8507006e1ff46a64d51806e0d84264817f0b4618142cd853892870ef472e87130e061c643a88715059e0d4401b889b12860d841f484c91a9a05fc0be84f9060e0ddc1b98ce519be000429e857508f21b9424484b719c135362cd85328f43336c1de8e5d0e2a0b3c73f81c100760e341e9803706c213246a6817f04ba1e826a6c1c1071a0f4c13087a18dd603d464a46db871a3532316c53d0f4107560ea862c826b0f4409a8e5501e508366a880f51aed04e610681390fa502361e8808d0db608341058846811b07040268139011a20ac4234e7f9cfe3372742c9230e2539fe1bd8cda8dd7013401d807103820134375820b1057141474046eb81c2211c3ca882a8d071bac341445188b603ba03dc07b08a139f601d81ec8e1f1c3c3a24e7b88f611e41fe81029cf301f4026803b0d85352607e810702263522417c177105d1df60bd838304a10c36004877c826f0134186405380a604da739c1350fa600440794e71821a366a5ddc2e101fa2eea6ffc399075615aa4ebc3b70ace275c2b64d9b822604446cd4dcb9b9607646ff4e6d83ca39ae31f85669cd300cc443c88707b1316662c84af18a539461db863f1ca231a60f28c6890030edc4004e67979a2f2c4234d9d878a243a4e2cd9d1085114622886e284d716644e241b9837209aa721c3c1077a390a433c3d1009a026c4334e4b8962392a732c26304be03c2725c4ab096a392a730c093025e0cba72ec37b07b1395e1bd89329cab00440494e51875611ea564c4ab1591393634783dc9c770e6471cc3ab0ad938d62f185a29c63003401081789c1b0f4404c426b84d605ea701c395074615b26f7c5f9019e0a5a5e4c10717911ee61e487b894bf193c52f497180660dec6ce8932861b026c04a42c985920c32170c2e112e123361e088cc9ad3078c6b44c918b8e180203ac1dd00e91db60f1876c88ff0f1c23f48f3863e3242477c2a111e5206e18f88ee88bb117440d47a18f420d82659c30319651e0615987809bab36741ec4c69876e31a26e0c5a302f5367634783609ad30edc0e28599007613a43c1817d02b2056c1c68d4e9acf116c23d4d658c7e357a650c1c100e5259601d8ca08e370f0c1a8807904b609640208381005a0f64001871a9237010c4b2489b9236226a6b1c3bd06fe2742427c455109d357e22d847c9aaf00ec7334d4f8a0e14ca6a6c84700e10e2e01e838b1ce1351e3b186ec9a870dec73b4843877e210a6a0c3b10de70d5c379438f871e0f5a69fc043102934be01581a315a121ae0f9886a99e3139c48f436789ce0d9a421c4ab07ad196e22488428b1f013404d871e8b13163c1d18588861b198c3508329061918be306862e81f7196c07d45ff855617fa00cc2ab00310afe30882be99ab06240d44cb3855e09c62f18270994306ec0be4c9b8662198a32bc60b0cad325e2ff862f0aef1cbc3b043cd879a15da648c6110cad05ce15885e702e609d263dc2b50b4520161e3880498d318fc2b547b18f661ec40114c5d884a1f8a409c031102518f631e85c093c707344f14c5b89620f6a624c3a90b212b46021837f15a21cc25e7c2b304dd15de2bb8e7292130ea40114045808a047c04347238e46016a38fc20912110016002871e8aef1aa43a8857696530f0c02083d915a3224c02e4ac9877e0f6a362c3d90d8a0f7245dc3991175292e1e087e90d1e2332524c257063a1b9a4f5c18b0e1b) (q (ReplayFast.packedGroup 6 0x20ec2c7824903e2072c165807b06f6041c047432f82d204b203dcd4908f6189403d42cb81e20bfc6b3897106f6041c106cdaf1b6636b46d883931b5507c625184b90856072c019847d0c4a0bfc07886c700f5023e07e8d4480f70d44047820d099e155c03d8744811f03f46b540758ee60de404d804d038a01cc41d80e101be1c8c3c28201040a01d40478093077607c43e686d283e316dc2de408f8f0a026c1bc81c500e6081441d877303e21e74119872301c209bc06f804d00de0024047832f05960d3c5dd813f10ce115436642cb809a026c165432f809a026c25b813f0597116c0788e65059616dc197478581360de40e280730ee620ec026878501211f36251803315c21b1e36380828da70e841ca87cd0da611ea391cae11b3639c4087837b1c6d01d603a87228f3b26a41284785935a07c412447738b32026c1bc81c500e601343b9877d8efa16fe0e285991b7e026c039858f040208143c88847086e10c42df89a90f9e0944299856308f11dce1bc8599013601340e2807301c2037c3b9877d812226b4127477386f236fc1008205052e1dcc1bd811318451dce0898c1a8eb32f140878bf48e7b21f4078472392da37f234ec36106be13241f489d68007000c3474693871a211c039468f820e0fbe0898d8880071a4c00180b11ad207142cc80330d1e020c34e86fd06c2132473689c91bee361c1c68539103e371c13383ef144e08ec70c833b16551a3e34781071b0d1a3e0e58d690d1e1c060838d8103b235ba1f7ca8b02d22b3210bc1e30e0101061de88fa8007085c63583ef0066000c041869d0dfa0d8449b868106a2086402043ef9a66085e00189c9188a000c49b803301061a7432e8217022202dc48d8d34842f00cc041869d0dfa0d8426480b103ca31bc4e482168083174c041869d0cba1a6403b8040842f00cc041869d0dfa0d8434d87150cba1a643818937188e044c1f7400380062b8400180b10d2616644b88e6d013e1324083875880071a4c3918003022604446fc400380060444632400387862f240198111042e13241b08bfd0005085e05883b7039616642b3879d0c721cf40de817b0706085c2d1473d83960edc3ce80331652230c6e54723822602c434981cb0d1e31b40e5868f02261c8c6c447018b3206f4274877d04d51a4e0838d2087df34ec1f783bd1a710fbe4ce83d70952150469c421784960a0410b43eb876e37fc23d4187877a26841de803300ee1c5438987170d360b3c32e87730e7a0d841af83ef0ba60fac29f4161820e3152058c6811cc501063c28041124e0aa40598163030d000e020803306a201dc38082cf0d2e1a4c40c892702c202c40014beb8f9e14c210bc27f042d19162eb8644901b07942b3863b10191ed61d5847c897f13243da4187830e12fc4594753925e1d4a347c0330b3231bc72884c909460d84347898897b339341b04723878600cc5ec89890296054c39148638e2a059c4314b298992072c5e483c300660edc3ce8dcb133a2ca4389871702ce1a8c32e8beb0d1921ae31f83b70ad91d6601983610dfa1c5c38086970df21a8c0e58d870b3200cc1e189890946394462c892710d61d623f2c5990fc931be2cc8e6a984318fc4eb4681830630846ca868092e3044c70946818d0225c4570458989f216224b8c1111a4e1a0401980830d361c54637803312e2348a693c68103ba041c6c04753852e1d4c12783290b1931be7498e009843041c6104ae1822237da3a9c2031ae91a06083818315c236540c18ae10b1e1d4c01986811afa1ef46bb4ae1820e2b843a9803312e2361a570cc6f03c2349c3a9818300661ef46958597071a2b826dfc5f70be614da637c6811b8e1d4c01980830d361c543408c6f1d263732637c75300661a0468f89711aed1d4e63781830ea636561c6883a9b23041c6b74753820e31bc0c181cb006634846c381131b1203f469e875312a71bf438b89528ea7116c0dd803b06c21324002817d061a20ac3a9815901e20cac7334d75840e0a5a637c10718dd356e0898de29a9b1c544a94c478226311a637c1db1add13c612e84f09057078418687d68307041c0c1407b9c2e14f403d46eb8e061a620c1cd870306041c6264183830600cc3de821901061bac415869b0e2a3a4c708482b8066060c04182190f7a1bac6c2405580aa20aa0c1c107043231bc0c18d8498df36145fccbf91339318e07e8d3c98431a046b74bd987861c4c38b86a30cba1d740a38818936b18ac72441b983c206e232dc2ab13690f2625483d4867f22ac19f439387920e4a253c6291c91112627b8534872718a429e807706a2129c224865b07261d141ae853d0aa11c8e02087228d4b3a144ce46938d261a9434647858d6e1e1440c49db88ca1702485c90b07b1272601989718786221a276c4ed0bc605ea375c0330dd516961fe85a49013002440448c386c2208e1e0894e8f7b0f0444347a188c239ca307c38d1b9101ee70a807b1ab50e4619182f90de102ce059805a811b0e440468d8688d3177c27b408d811a0dec6c28391820e183a046c60f072237c404687a10ae211a46f5818392e224cc0c18bd888d300cc7348959010624dc367869b07d21c541ee84a308d2189423c8e2a811b02341c88c6283071be438087030d2e358c0c1891b0552059c411473d8e2a1c5c3de873c8f4338b41ec87150e2e) (ReplayFast.packedGroup 6 0xd3e1c0840484cf099c5f342f981ee0922137c20907a6150c2ca858a84d7026c5c3424f8136041c5be837f175d04d62308134807b013401e421789ca2002106c281051a0d220f8c035020e336a0f1c3b307f6213c0f8898483c3042c67c41b9804e1ef206cc37b0d0101261d0847c806b00d40248cdc81ab0e8c25b840d0d4d01260838d87006b085c106837b006a0f1404d80d51856078c06c8c3f006e026c5bf8b7b037a0dec4ce87150e321c4c32382cf0ea20d7c1b083f307da1324265804909f2310c0dc81cb03c226d461941b9813600143e481b9021230ca0dcc09b16fa2e040dc80f5185106e60dc879510550126381853d078a0d4c02441e38136226c61d40d5841a0dec021834f01a903660de857103c613a42cc826b076e31bc0bd84ed07061db42d1824b0a8a0be206ac20d006a085c0af8219049e09bc65c8b9d174200b41bd899d15a21c5438c87130e2e0b3c38887030cba277c1b08d631b3a246c1f983ed099613ec06c80d503521afc3648cbd1d121d543b584070c4e193430084a90cf109be01681bd06f6078c274859904d631bc0bd84ed0b46181c1e4899c849f085c106837b196a292c65e4217841a085c0838350842f0dec5fc415b8e2a1c5c167865d02b6277a106c217041a00d4127809b186a060c137424f86e6085e654820d820e00d46c183ef030713bc48f405389f20e2a01ac03500a6060c6bb81071991060e1e2809b06f6060c6168ca70086205432e87170266334a0c1c10706f6026c0c183c5189635ec2cc82171cd1014e127836700a600d4106837b013604dc61f804306f60f1440a865d0e2e04cc68d420d841a026c617837b007226744318ad0841b16641bd8039078a15c404d83bb113630ec621899d0e2a0b3c1b084c91cda0834619826706762b3c514823b16590f26021837b0e2a1c4c38b82cf0e0619741b08d6300ba132427c819f0a610eee021837b078a205432e87170266339a1b3cca900a7041c01a805306a1023e1db808e86a3026c626405386f6026c0c180531b16166410bc1cb06f60f140898d89042e18fc380421787d6055c25187151341014e1bd83c51cd100d601a80531b8d07c626489cc80a7026c0298c4b020e30b2029c37f008636441a78ca6806b00d4029824f06e607c465481db0396362c10b8765179a2f2c1ff41f186e60dfc1b38ba3173e0d541e2807d070e0d4465c8cbd077632d41d983fb123e0da426484eb09ba00242a9849f0e3207c41e8845d109e185c2e043bb919a1b44253435197462e7c10b835107f60e4e656811519690d9e1bf802b06cd0e2e1c3853286e70dfc021834e86cf0f14443420d84ee179c106405380a60d9c04d835b18550d9e04d810704df042c61d420d903e09dc13782b10a6216c4140850680a700d41068cf10136014c617809b020e0d6e0898c5280a7026c0298c2e82c3213c22e807a80a7026c0b083fb006201dc1d983c506a614f40ed84470946014a1a8c3b509ce166410b83f91019085e1da838706cd00d601a82170086093c1bf8075195e035c02d865d0e2e3a4c680434f902a224c4ce42f98c0e2faa127cd87020e337210bc09b18cd083604d8c6a840b0aac0d44201901e21aa01ec355007a1b0a099c4b507b504be6e180e183b63362058c87902d2222a04dc0b10002026c026838b19b102c6026809b00020e2c03ac1071b05014e04186890df500d601780351989002e3688552800336542c780e10016000403a8cd080170de441d80750419000607080750002365466440018162000404d804d038a31d2000c0e100ea026c005803b194e2e9c5d2800103e608140978ccd07a2014c43381b7049d04be29e88430e321d443dc8cd2800301d45d28ba7194e0f0429e8351009a026c04a809107a2331c66680f51086324c38c8713026604bc3a88703036e0e340398847033a13e42ba837706e61224000892281c307140704137904639da070c21700ea026c17c83d100a604dc1008205071a01cc070824885f301d466e8075016239dc37e87171952210c67040b180ea02c467142cb97362e6414b424997562ea414b40b18162085e03a8e7e841b33241bd8cc6838712c42528cb6816301d40588ca90216337a058c09b042e02c403a804d013608345d38ba5049239840e1809b049f038442f42498746013404d81c50b320e34634877d00e5083610683a300ea026c0e2859918d2335c133838d00e62f3c59740b18162083609b8205040201d404d81c517562ea434941f187aa07c442184b51a2d07c665e83c9196d02c61e883a3009a026c0e2859918d207c41c685bf00e602c404841f1809a026c1028091064e093a0abc033059e1a7206fc0c3042902c6064813e80eb0e3403a408f8c7e359a03ac09b038a01cc03a8201040a041c733407581360714039804d012201d42cc824d049e07944d6407580ea02c203dc6370c7901d604d8379038a01cc03a807b03ca16646df824d0402081406f407b81360de40e2807310760d6c03d8201040a023c06fc84718060dec602408f8be617dc2d685b9089101ee04d8379038a01cc06f8075009a01bc00480d30b1e025404883bb072a0e841e8811b00f60d0409f808f066a03c417c847b12e20dec1068e4b02ad023e25c842b1abe0be4078407b86f2026c03a804d012a0f441d0839507760714039806f0012))) (q (ReplayFast.packedGroup 6 0xe74030c03b00c205b2002c0050f3a02644c7436b8b460c041818e3b06d630841db842b08f50dae250836b04ba0acc2d1830305ea0c0425d86890df638ec70180ef064e37bc24b83998286026c1a6436b8b460c0c18084bb0d121bec2508e030ace0acc2cc836b069a0c9c19283990f920e346a487b50f02064c30b47c98146017c04c44a18b460c0c18084bb0d1212823dec79d04e91ed60e0879d800a3722250ce3b1c061e7419384a08f3b0acc2d183030602159c2cc834c8943128425c44bb8b460c0c18084bb0b32159a3ccca2d01ce27da3cac10b195d195e1cb83a90ad912ee15984ba8733380c1cc8e3909390b0618e82c08bff0b9431742c3873e312200cc763003102460268090824b183412b85eb03120aac2ff875f024e10244298657024a0b0a3c4cde70f1237f23c2cea30efb0aac0c481ac890f29dc2438b108eeb153c703477385560ac23b2c21b0da51d666fb8c7106fe38ba3a4c89703591d1e5018a0106ba27fa024c39500911d163a2846b08da2d7a3a2cb5908de2daa39ec0670a69168e2d1834a8c2f342c6888cf91a0e1a7c25484231301064e30b81928e472ab42378ab887330e541cc849c8d3f1a7c39189f9090627c2391c485090e291a38ec5b102b91c06193813e8df70acc071415982b205f236bcd0f1a16297c68845a38b461a9e159838d01c5168e15986a70b451b4e0c4865a8da3062410282ab0b9226c2367c03518a11b1e65d803519611b162f986c38bee14d2353c5e70d4e090c11e824705662f3c0028d5701c51abe1cd87b48d4f1a9c5e740f981f237da355c48b137d1a9e0a685e70bba1a9c15e85388d4f06f429c853702ea0664126469f94a2290c24589f28d3b0aac062848b042907760ee8e068c8f0c9c323469387ce188c2e046898bea0ca427846818cd619c45bb4199864a17dc0cc84f08c8f18cc09d436d86da038a31ecb7516e6199c5b446338e7a03aa30bc46f08da28f20c9ca3f08d6293a0c7c193031d181e49d82be8a97160410843c78a960ec20f9c047078e07ca2dfc3c30df21bf435187030e2e112c4c8848507ad063e0c780228b7b01f41e98e74819b1a84199813d02861d1c06680f08b7303242dbc48f027d163e22586ab0081156631985590c7235022a4c127057d002e00586fa8963010c258428b8a920a2a2bac3ab10090ff61fe884e80e701cc0378051108d0ac60c4821b1d1d09c6158827082e305c440f455787420e8c311455394ee2c442458af68a7714ec57a8a7309162c0229dc53b14e2120c53d453b890a121c57c412390861aac09141b582461aac5644055836a015215fc31f057d0bc601e8bda81130f1c044419b83360bc20fec83313cd07ce2c6858703e613e40fe44fb86a63a1a124c033049113d61c68ca089db00ac0d1805c842f136c10b44b1877a0dfc45344a7867a3802244c1d70e9111262c083310cbd111e004801100dd10360e781d71bc908be1178190880b33d40238c8687ff381c67481d1198902ce01480b287f3013470643bf823a112a1dac0c1149226ea1a8c269117e06b21a7c5ef097a13d2185c30b03a6073c6e9430b9c4207646e742f983b2379a145c35507662352055c03b02fa0ac40df87ad01550a2601e8c1284c723446b1426186520c8c31140018002000a127c543076e2352124c37b12b1089638a8e5c8393026c0464135870e13ca087c3b50ee900f6087803d17be041c135403d849e08640878249011a00f4127826b03ae04d44418714826b093c10c826b03ae043c124808d026a0f7449983d90d8a128c1df826317ae2e3460e86af0d9e306c31284550e3904d61bc824f0432029c135824904be098c0e48bd71592307409a80f7177d07260e483bd0e620f6c5c28b8309621e645c741c9849e09ac124807d10261a7c34d849f0e2a098413181c906f208941de873107b62e0c2588ac9171e2e4422a81e307a214ec47b4225849e09840af826b10261a7c35981d717ae0be4112833d183d0726127821904c2029c13e815f0512072413588130d361c540eb810f12660be40f689fa84c7093c10c810f049202341a78933181d09861278219021e0924046803d97fe01f401e424985120a1c13e828b04922f2c07b8262821f09841278219050e09f412f825d069a043c31f830a821f2f2c13583510d361c541fc83bd021e306a1fcc3db18b612d461243eb80ca0184011409787a6025c3e9435184d609841a8824e86e7164c51840978dae025a1a8c21910261d640f38372868b394c29b4267876a139c2b24261849e2f2c5fd83370432099c0f4828704fa0d14130825d07fe00ec1fc80a307d60d421ffc24f17962fec19b821904ce0a1c13e8345014e0d442af8a3087f3093c5e5833704c2097c12e803b1cf2234c47e82df128a0fae2b1885a84cf093c5e583eb04320a1c13e834504ba2fec19b8a0d10fe2b2c05380a31cf2099a1f5c24f07d609ac0e98bfa87d7093c10c81cb06e508e60f384e904710f5647683c985aa24521ddc6a30e2639721c5c3bd12250dce143827d04be09741a6830886cf0dfc6a8435184be09745128a2b05be28ca17ccb8d03462fc2127cbcb05120a1c13e828b05f2093c131426b850e09f414582890491098e5dc82870516097c13180eb10fa3992127cbcb17ee093c1a88d5104d50d460838bae869f0d3c5c4837f181d) (q (ReplayFast.packedGroup 6 0xc0415980050682038c03181bb085e1b0c27840058566038c2d1830100c200142f4842f0625018e01d80aa800b01843c0800506d6168c18082b3057a1064071842b00c605640928cdf0d12041c6db8bdd1b26075c2788327093614ec6da41258b460c0403082bd0f020acc186822905ea03ac089897480cb18a42598afe80c30fac35380050b460c0415980610336038c1b6806519f207ec0cb85a300c20acc071800507d601941b68cf9196a1a9c1b782f5060606dc4c0841f037e03d45228c9f01de186423287db1a16122c09241bf95022a0c07a8c9f01de186423287db1a22199454241b7829627d20cbc3a30b460c0403082b301c600141f5806517661a9c1b5825d064e06dc67581bf032d0e8e00285a30602018415980e307d601941b6819b0d4e284c67c81fb899e1ed466541b78b460bd415981b70136002432340658d4e0acc03085a306da066c1f5830303f601943ca41fb8c52042c65e41b39d36074465f406180c2066e1f5800506d632e40858d0c80c30acc071836d057a1a9c00285a306020bd418180610bba10dc1d1842504ea0d341868327065203ac24d819b031e14ec6b680f51b69066e159834d06520c9c24d83250336153c3a281b3156e2c7c10d8dec83370acc1a68329064e126c0cd8b6b03f62d7a0cdc2b3069a0ca419383250336144424d845916662d5c53f8b5b16ca120c0a580e71a9511660fd8ab9168e2c8c5b38b6d043625a20fdc46b036738746c484ad1c35066e5a78b6116de2a1c1ae814b1b05018615980e300ae0db415e83eb0d4e00142d182f506060b4c29a85390332091c4be848900c207ec3a2819b0a9e059c22c85c70eca06ca22ccb7108d62d8a0fdc1fb090e116431e8b5d166e2dd42e786070c5d11662e28459156e2a7434085fd0aee18ba22cc5c5055618043b0872f08b22c7c58a86810bfd121e5af8b7315762c942e4845883f7153c0fd8b53158a2c9c5b1821b06ba38920fdc5c703f61d045508ac70bfa15243af41fb8b8e059c15587650c022c7458c835d03f511660c4821b128d018618082f506060b4c0c7897d069a0c9c65a80f500c2186464f406188b201845718aef15fa121c1ae8e3e80c3171c03085fd0c020aac3a08665152d1226123834d09720c9c1fc80a280c31d8439785c700c22bc45698af30cca17fa030c75f024e171c0308ae515b62c4c1ae881b01ea3682030c7610e5e1d7c09384890cca189c1a68add064e0b0403044898bfe23ac3058adc88b32c145768ad516062a44583840d8b9e11bc30682ab0cca325a1ffc113020e36821fac0a70392028a1f5c11307e902461938325012106de180825d06820fac13a85ad036e01ca1fac005020e36221f5c1bb0f3907ee3b387610e6a07ec26b85a707e90ebe30682c1127617fa1d1c5dd0be6168c18082b304ba0d040db84f109120c4a1cac3a107461a4a1b7c5dd0b460c0418941bf837e1e72189c2b30f6a09d20d9cb2308d62c720c7c1b3031e2bfa0d9c46f08da2baa0cdc19b08da1c8a0cdcab108d62ae20cbc40d1a1a0744665418f88d62bc20aec3af1211008e1d683a70045049652c8a4106ba28ea032ca3f14ae0d7451c406194f6199453c400582ba116c22a8701074e168c1818061085606cc37d8049086e128421a80650a6a0664002804d0131001615985a30602018421a843705ea0c0c21586fb036605741d384a100ca14e4024845b08aa1c0429a8199000a09d42d885c308b21f6c20f836f00ae119c1b5818f00c604940c2828d069a086425d4125833217dc18082f506060b4c09284f0831f0acc2d1830100c210d421b82f5060610ac37d81b302ba0e9c25080650a72012422d84550e0214d40cc800504ea16c42e181970bee11643ed841f06de119c1b582d30336008c278805f024b0c4c1a085070ae20ffc0fe812480cb0acc03281c1031e0fac38e827482bb1bec03085a305ea0acc0ae80ef096e0e620aec061096e0572092ca091432282c50b89ef143627ec2e28665024905762d1830300c210ac23e83010df60dbc02b836b05ea1c0421a8437083e057410c8341038a14e429a82470bee238c3da839509e2170c0c284bb898a286450b8a1b0cca12ea262c4c5128e281c50187470ee913165308a0514aa1e642a781671aa512ee25d8aef15c6154c581835d1c8112ee2fe89470ebe299c5468a97151e3a24355415d80c21c0437d85a3060610ac02482b302ba0d3402683250131057603085a306021bec0518701072e0c0c21581b306de119c1b582d3056610d421b841f0f6a0d3413a828d06260ca419285b30b8616c4057815d07d614e42cd857107fe07f450c8a170976286a1ffc0a3098a0ffc50b89ef1422286c4fd869d141d0ffe74d83ff04361d1a262ca231442287c25dc6650ca90e6619383988943116c22b80ae8913018c0ac8274872b0acc21a87bc83fb122474d41b3873a0eb423e416d82061a4a030c2b301c6168c18184790f020c0401d8061015706cc0ac40618b460c0c23c878100760c041fb8431085e02ac1d683a708b61164057806103f902ae2d1830308f20acc217843107ee0fec20c86890f020dac18082f504ba11ec1ca839d072e0e6c24b862302da03c4077801d061a0c9c0a1896501560af472c808d182e30546088bd5095613120b6c03b0b460c04057816d03fb1b0c0fe416d872e) (ReplayFast.packedGroup 6 0x17c034800502de06fc00c8303004604ec323814301d202b46df806f0336188c20c86af0d1d008e0b780910c660124011409180e602ac05783f708f101ce05680ef08ca36fc037c5e704ba113407140518022017c15981970b4605b400c80050bce0bd4181825d069a0a441938329004605cc1f18199015d008e0bb816f01d605740118dc5015500462d1816d037e006400282f5060601441938329064a0d04037801101d602ac23c841901a2126c34f8ce080df05dc037842f0846143423c849b015603bc1d083ab0b22064c34783af0dad014615980910b4605b40028177037e006417a830304ba014431980110c1d01460558479085e01bc039805100920e520dbc35706aa0e5c23d84008337155c24b419985220c9c22880ef08021194271415d82ee05bc2f3825d02b905ce00c812500d210ec0028e9502e50576417815d004602720b9c05f01461f241fc839f08220f944174091813602441a6416d800a0acc28b40e384ba13c43d6819c813b188c3794019800a05cc0028019056613a428b404981fa041c5db40198032168c17a82b30092038c21a83128093168c17a82b30032040421583030d5e0124002825d0a2e038c15f8177086a12dc1cc836d08a201bc06880510d120e8c2c8859a8033066c00c842b024a00142f385a305ea0c0c159825d0a2e107c071809d02be10d40f086af009212dc20483990a6e36fc0cc810308fa0e5c0b684470f9208641a081b683c30acc07180ab03c211841cc840c83c30acc2d180050a2e02ac18182f50856066c00c843502be03bc193834d04320dac2fb81b789e206140db865a80330b2434782b30b460064002851702ee038c16480ab086a10ac25185e709920bd4181825d081a07841cc846101e202b41b585f709861704311839b06d205642128aaf08de2b0a212cd071a0600dc1bd8bd8881b10d400285e70b460bd412e80ef08c611941b585f708990b261598019086a168c20f80050a2e038c181842b013a066c2f382f504ba1abc25b839908a210246df810308fa0e5c0b680af0b761f6c0688a9f05923252068c0fd01a105b62f3825d105e05b419487ac88130acc00284df0a2d0fae2cc84f68593039c5358a6d0cca339a00cc2b30202066c00c842b000a168c17a830304ba145c07182bf02ee10d418986af009212dc1cc836d088e01bc3eb80510d1216441d7846707460b244fe43af89d2166a1d1c341075e0e5616580f517450c4e05584b908c21864078832706de111a164c41f01c610d4080810701fa0b241898aa9157e2ad41b88d8486270b4c2e2860d0c621dc40938e9910360b0454c81e114d10b260eb8bcd075e35fa0cdc12503362b0420f82bf156610d455e8aa706e2336c0838d84833700141d1850903350afe2848004833700141d18313024a168c18082f505a60acc15f834d09e208640c2851701c6057c02b82c9015612e430c81e1033606aa164c057030a0b4c25b850503560b240cdc6bf024e066c59c42bf800a0e8c2618313057e168c193832906820e5420f842b000a179c2d182f506060acc12e851701c605bc0bb805f07d6102405580ef015a276a204c0490f910fae075815d02da02aa1cac329064e0a3421a80050746130c18982bf0856179c2d182f506060acc12e841f01c6111c07583950a0e02ac35783ca874710d409285370b460bd415f82b3000a145c0bb80e300320c4c092825d075e13a41a6832707d6111c1d1879901d635521f5c05f01461f4c2cd43af8682091c03943a38436287a1b7c24706990db612387c886d7049429b4313824a0acc2fb8291069a0c4c21a82470a6d0c4e1598291069a17d42fb82bf024a168c180824d0b2e287c52d8a630ae6301a15fc2b3032e04040928a5c8453049c74c41fb8ebe0af20cbc32504620d32080c32504660d3200cc42b024a168c18082f506060b4c159801916162a545878af115b628642e48247069a25f41938b1314f2184415f4019824a168c180801902022c240cb841f15ed065e09285a306020acc17a8ad90c1a07ec1698229064e065c1a64229962229dc16086ed0e161aaa0fdc97d032f091c50b41018032168c18082f50566065c56b8a8902022b744be8247141504062d182d30cca182c08041978032173c23785a306020bd416982b30c1a08a45498313152e19940fd88eb0ee2049c2048196862725f412389fa845318342e785a305a608a415fc2c10dda1d8c15ec2ab0c0108a62d1830105a60acc15e840d04510af62d1830105660ca40f0834d14ea091c4f74229961a29ec193834d048e286a080c22911d5006621581250b460c0417a82d3151a2bbc56982ab0c1a0afc5798665057a0064080881a8033006437642bf8856168c17a830115a6095c0928aef0bd60b4c1598689083e07840c28ae914de0c7416080c50d050af621585a305ea0c04569812515de17142ff822980321dda0fdca89075e299a0f0c48f0732038a0dfc173000906de2e485c516c1066e15f8b78832f206c47980e509021c02092c2b30b4600142188437060611e4092851709de0562092c5a3000a0acc28b8173087210c421b80e3024a017c0cb84e907e9065e2f98341046213c42858e8082b30ffc0f08cae824b0c0c23c817702e617cc17a825d00e6111c19380eb015735244c640619932040467c400580c210c403087810b46))))) (q (q (q (ReplayFast.packedGroup 6 0xb6c49e8cb311d90f961aa8cee87c704441aa8df48113009c1bf86b70d36022202fc05f1c7a12d46d043b987720e9c1cb83c7885211f21dcc3a7075f0e5c23d426187520e9c15d826106910eb64ee89d90ce624f21d5c09f0f7d0e8e4d589dd0ce227621d0c9e10cda27621cdc8e10cde23e21ccc35518010e564f0866913b90e2e02c8802844b0d546c1410d9c22339c1c5822502190e2e1128e01022232f2112ce19007a0e9c1cb835906ae089465e8be5071636ec03d83950b4a11f21c5c225022632f2112c355020e3404112838b1a21089670c8355020e34041bd83bd044a0d546808037176a00f4167835f07d20e641cd439d856e08aa1c5ccbd071634221cdc0f519490e661cb835906ae01ec6af4313874e0c4a0cac1950a0d04360868e0085e720fc49441f583ea21fc16d88d283eb0b5c16a8878825304a443d82f3123904a616d82df1131038e0d081a7005a038c1af8361008e0f0c398871b04c6237438987170bde1ac40fa86a30e0619742a0874302521d721cac3a9072e0e7c08880d100fe38020bbc3a9072e07940bb439386f6221a1c7c8fd05ca2512171c3d100fa117c1e3428385060b8a189c01f01d90bae189810905d50e262d2845c86db389c1b5c1d71a6d0d962f9843a86c718543c64341856e090c4be432d86060abc1198e8a8627366c1c94311919219cc46242eb85d6041c0858cf285d7366c656414b85523242065c2eb019629945a8823d06960c040a542eb86220baa115c32504560d32175c2bb05d62b9c0658a6515560aa45a8851b020214445a58b1b169a059c1588313097a1b045aa872b0b9a153c26942c98ba20594164826886270c0c0a542c9917e0b22175c2eb0695052e05a8b30819710dc5a483131662008c06480cb14fa126c5a18485029610c45a0838308d611e46da4313886202ec5a043118a522d420f6c55d03d90bae5a8824714750b2610d8cd485470a8c25e818b02d2175413486d50db2103c39a88970d6213fc26981a901de14f41e282210f521c3c2aa42278be209ec393840a8233034408c412581ce049204bc8270131022e02c82c4810702ec05b87dc803b0ca4123834d0502007405380a30106395410883f88107160404b401d848e028c11385810652091c1a682b7050639bc4cc830505ee020c2fa808b003a1984248848f0f420b2417542b381a20acc65742eb88f602aa168c0b50ffd0b262b080a71cfa0adc14080730db50b162ea816906a10ace07a8c98803b15fc2bc861f0cb2007409f42278652091c1a682bb1cde26641828e550cbe25e41138491092616bc159401d81e201fc004801d0ac2029c0f6873b00e1089e30e861f0652091c1a688731caa125411340658bde063403242bf8b02166a15ac0b510810ace0db843e844f0ec42b0859a842f00e44854083855e0c041a340318062076404142018a86164c2c341fd888a10f430289d083c3032438041cf839e33620efc4d50b3e13620ebc1f91c1106ce0d981fd19c506ce0fe81b283a717e437141bf82f616f20cdc1e70401066619682d082b7056c39841938f82247a0c7c2d307120b820bdc457075a0e8410b4177828615aa0b9c2eb11d905be39f86f682db0ea41d3862312921bcc33285dd1281050e31a863b0de504ee0c685730ded049618e85a902561aec37740ef8312087c0d440eb8dfe1bf43968717071e11c2069c3cf0df215d406940e986fe1fca071c3c30702253a06ec60d0581034e1bd86f90dfa0dd438b84a30081033e0eb8d8b019e073c2748d6e819f074c0e781cb07de08646b78d8118c618fc4358bcd17960edc6af80cf04da227a067c31102f60c3c15b82c5069902f63e480a6815f0ad42ee8dc1103d02b622f84968153030c06e40918bba31ea047c5dd056a09d2043c55f0cca2512040c7cb00eb19b43e14073807a3012037c4930666033c33085bb082101a646e88df15a21c4c0c482a90d4606a404386bf00cb0c84060885280bf12bc2598d9e80a30a441a64023800a1bea00ccd470c01005e6f4801183ae3362002c01100d20acc0cb85a302da06fc00c8125000a0c0417a830300a20d04123809b0046017c032801707d201ca00bc479031e005a032c05f00460044028809b048e168c1a082b3032e05b4002816f037e006409284c906020bd418180d300ea01945da8d0909e2038c0858d11020a340428280371a0a34741bd862c80cb01940408d0701ea11e40828c9d07d201bc67b4081896a2bea03accbd15f62c243388b0a80e701cc2748cb880e7008c00880510136091c2d1834100d20acc0cb816d037e0064092800509920c0417a830301a6097407a810b002e041403984e1011e2e6a039ccfd194601be01b83630c661d3c404401782de179c12e80ab002e2ecc6868633015a37fc037880f0c45017e011801100a2091c2d1821905ea05b4159819702be006418182d319ce337465481df096a1b2c5b78b3504522c82011c01100a2026c12385a306820bd40b682b3032e017c034800502de06fc00c812509920c0c069826504ba008c2fa80e30986005c23c83fb1cf60fa41ce8397105e02a4039808100ea0d8c37f86ad017901ce03a8033044e0d8a00bc16f0bea02ac00b8633015a007c039806f0286124424a861d09260ec421d836509d20ee2011c01100a2026c12385a306820bd40b682b3032e) (q (ReplayFast.packedGroup 6 0x17cc23585d706aa108c294852d0a32114423886f30c2a27844ad89cb0cde0dc44d5841d132511c66048339181911461aa845088d70d54607814308f10b5616982d508f223fc4888371120d108e42083a110b210dc05c87d0874319bc43288e710e109c60328191042204341ac83a104e2239c72983310a5e236424089d9054e19dc4d58e5b091a20a44c980c5042a0fe6213897a84e30e840328191042205cc2a6810d074e0e5c1ac835500360e7c1fc80730b26157c3e7842310d222544e789e90a5619bc4af89af08d615640a1847906e2265c20f84130ffe25fc05c88f1132a09c430d81c108e22462235c3550bf230441b8899688470a9c33689c713aa171c25e89a509a10fe61d483970ad2108c4ec43a180ca0644086855b074206441aa83570bea1854244406583220844032810d07520e5c1aa835710920fe41b5846b0bea239c30a856909132ffc116446b928215344a4893d0cd6156c2958515126224d449289390b8e12f426887330e56103c3b0846a890f0ab4648446b8b8e180413c82ad0e1a1f8c1b8841f12590fe603281910657157c49e4191842201942a6810d08d60fe419583ad0b26147c295851507aa0f8c0c88941010e24d44a2825f1936173425e8671102e120426889310e661234744892d06e203142054191821a11ac19583f90322108c242c9e90cd227920c8c173042211ac086806506560eb42c9819088f30d5471183391c5d11ae10880650a9a04341ac884910da0f9421e86751ca6219442c88610b26149c28d89791936213442e880b090212342e684bd10aa13441b880c50e663a24205421180ca05cc0868355002a0e7c1088849107a11ac436843d0cea219442c859312f21192235c21110ca04340b980650422212423585f306aa01cc2af855b028620e40578df505ce2102235c83d10920d5400a839f07ca21a433b866d10b221c44328e5b0b26119604c81d688bf17cc1d4839706b2006c1cf861b0efe1912043c9411292021c49e44238ce619b44f6855f13c10db674489be84230194086821106da22a4211832b0621108e0868423119617d40398142884719b4460852911890db6108806502e604341aa836d08be108c2f9845088bf0d542fa845088470d54211893d129201cc2c98515028624e42b98c1888470d5422f866d13b201cc2af81430846225222fc35513c201cc2af8143113a108e10e8c0a86db01940b9810d06aa00541cf845f0656075c04c825f06da279433b866d136625e44f6436d821a111c339866912f227a212fc10d128a25043328671129225e4498421180ca05cc086821104bd0cae1d483970a52148c2b241d79a62075c6f4425f86aa07a4185836b07f221fc44a82710cda22743a6887b03ea37d2108c06502e6108c27481c1021a0ea41cb8015073e084412f83a9072e0d64010800d003600541cf86f10c360a44195877f013226540c0855f06d9108e0328173021a11940e0846b002a0e7c211836c88d707041aa855f0a5611ac05087a30f261e7c3d3847185ae1d62235c015073e108a232c1c109d20ea41cb8015073e08462b285290422108e053809484230284211406582e60d2c00f806504220fe417b8463874e1186078845986aa336422c8d5888bf0ea41cb839f0b26162c287856488b30d5407b8d8287f30ea41cb856b0a3e195a108c065056e05cc108834706aa0e64228436b87520e5c29485230ad108460b98015073e0a44143832506520c9c0a1809906d608440e0836d81421efa108c2870522050c0b98329064a0054193839f01320dac0f483a9072e15a4274821111210dae1aa85930abe14541b5888d113a21d42b9836c86d708440e080a106aa1e5c3dd83f90f9508461aa830a80cb05cc1ac835500420034032821110ca01cc2c9855f0ab620e442e817d196621040b58dcf17de050c1a3828d0a0e0daa228cbff028508460328173050a09f4157814310ca0d542af88391c620c2a032c173021a0d6443688650b26114443486650ce221c442c83290cbe25e4310880b108a095c4be828105320ae415785070fa2210443088ef0ebe0194108883c88a305cc432859310da15341d4839706aa144428d82bb10c215b442e84bd0b9a134439a877908a20d1c745868706d620f443885731c4d114616982f7108a1834318846d08de21642148850889b219415b893c888f19cc33a89ae887f1ffc33987e283230cc40c8436b90c20d5400a839f064a0ca4193883d10e20b0c04c857306d510f6436866910e110ee2fa86150de510961d4839f06820adc080859082830c3c0a0430b861633bc67481cd1989108e3e387c30ce61e8a206c95f12c619944b34311862222a21f2c3e510d91026291817887f315cc70443e387c6274a1f2c8490ce621a21f1c9cf0ce624e21eac92512be19cc4b141738b3205cc1cc807302ed08de4f089d90cda24f20b9c599021a05cc14282910be617d44f089d90cda0d2449e417387c616641d483970eda04341aa83e519de08dc0b983c984761efa0b9c9dd075a24f440f8172846f0d541f183e519de0ea41cb876d198a01cc2cc835900360e7c3bf8563021a26f411b893d0792276433689e10c2a1d344ca83d48793207c2eb88ed0de6186c1e44237846e32cc1fbc86502d223b21f2c0730b320ea41cb876d06ae15a42b5822d0c360f94448891505ae) (ReplayFast.packedGroup 6 0x562231c0b511e9117e4ee867513550e662f1843a839b0e643a540fd802e03f422f8945021a250433289490ce20734498446188561f8a22fc10d01fa02bc0d881cd88b203b61d3801f01e2073407641b1890a19cc33689ec81fb03f40d8801f074e01942238460881317d430a80730de506c600b835506ae06c44698409017605d44944409821a005c039845f129219ac49884730811117e30a85f50de61784204c0bb125106c6086835906aa0d5c33681b10bc2100423983990bea185403985a483630d540d8815885b30d5403041b1874e0e5c23b8409074e0d5400f83c91cb603b416684230362233c05d890283630b640d84423902202ec40e440986b20d5c1e485f500e601ea1e4c987017623e207ec017021a2504204842308e625fc1e4810d002e2504204847312fe01941d3801f088e03c407e8451816e1ffa07ec5e304ba0d641aa8357029a01ec5de80fd1759111e2f1861b05fa190a211c35506ae05d4032864907520e5c1aa839f084601fc030442392fe019432085e3079110261cc85f50c2a01cc37985e10bc625fc1e4c0bb11e10e86010800d081206021cdc9ab0cee27621ccc399136e19b44d743998cee19bc4f4438b90b219dc434436b93c219bc4d54289851201ea195c0b9086e1fea185c97301721fd217dc9a30cee27020b2c35906aa05940b388f51386179c27b4093802a0e7c04980950b0225e215fc23f0f8d0ace2ed840084e302e44c141dd8a3627720e7c35906aa13dc2918e30836f27644f0866513b905ce33589d8825f0e9c2ed81b6802f005c03281cf02e60f24448835503ba08b409741dd874e0d5400f82f503b905ce00b806506aa09c40b9889084e3073c00b83c8825f04bc703422d837a38c20e7c017069608b418081cf069a0ae413c41cf87520d5400a839f039d08b600b83a906aa00541cf822d069a073e1928329064e163404c81ce845b0cd400b82bb089a0abc1a582d3112223b461c89d8845323d461c89e481c3222442c88b511c20b244d94087816a200a00bc01700ca0d541d3801f01c20d2c04382f703bb03c4159408783ba04041428065002e03841a58073021a021c44a82291132199415f889c84530d641aa835704590776032801701c200541cf81dd012a0264193834d050a0a0415b8228845b01ec0ac422980e6003400a86db014d0776032801701c20d2c1d3801f03ba0bdc23041dd810e028c3c940e186aa381c10c823d048e08cc12187930f861e3c3cb8173025e0384155818905a638c40d4830305ea1afc3e382290f3d005e03283551c0e00840068529045a005c11e856f03b9005e1168015057604041cf80950a52144428d806506aa381c010800d069625f4161801703ae3a0c43a422d857604042888065048e25f4161859a810f0d5404341dd825e1e4a0e6c48f0d4105ce66c81dd1be9021e00b8e0680c335240304065839a0194039808702e60d541ab827105ee0c8c32b834d050a08b416382b284e3007c2314201840209c44db8665136509c6335867113d908064f289e90cce26ba0e6c08702e60d2a032c201010e01940cf855f0ab609c465980b1039908963cd80b50f0d08061d4839704021594272808702e60d5c112830b05f60e6411642fb85f60d2a185c35505110bee1d483970ad60bdc1d3897d0c4509e647680b50ff508961d48397010e05cc1aa839f050a09f4379834b00fe0aca100c065033e05cc1aa820104e20894142827d02860c2c4484225810e32cc112806502e60d5444888ed043605944608bed17de050c7454201810e05cc0efc3050695073e0eb88c082eb1784200416d91da03763fd80b912f5021e100893d00ca080406e8941055617ac08681cf010e05cc2a6855f0aba164c4a2893504be19c42e28817126205b416a8449193624e4310848d031612f447e892d09a2095c0ef416d86aa00541cf8465115103760ba81cf03ce0b4c10080650a9a04342f9827900e6157c2ae85270a22251449a89251272062c25e832b0b9a1344469873305f605b4207812711fa27ac06e8371102e01bc496432b86aa0a742e881691bb637741bf835084f3080449e41cf844a0804032887f033e09c41aa81cf039b0d546e14175844a0804032819f06aa05d443f82711bea07346e14271804200343b7417582e605d40f441df863a1cd406286e082eb0804138806502e615340af8175126a077c39c86c906d622a43d1827912821df402b80a684f30ea413c839704e205d42b2851106550dae1388175075209e41cb856505aa0cae100827102ea24d4032815f0a9a077c399840f127227ac39587610e721b2413c89450b9a0ea41cb856506560dac15e894086d7149c492837f06e2241449682a918b90cae1aa8e0485ab0d642be87ce84f30804195427180ca067c056817303d106c60738d60835706c413c81aa816302c40b2816711c908961aa81731bd108061aa8173040237a2108c38b12c50806086833d044906460b889ed0cde26ca0b8c6750cd226da057c44713ca19dc4d940ad80420034274817e80cb05cc0868355073e08440c8806504e217cc2eb80af02e210a420b842d0512050c379845f0c2a0e6c056820107422162100c355073e14a428c820105aa38cc6fd864f13c105c6057842310a214a44bd40af8be609740a1881f09d205c4057855f10c905c60b8836a8847))) (q (ReplayFast.packedGroup 6 0xb42092c89511e20084006886902f2086c30140c182e20184086815d0cca250432581b704020abc108810d0cca24641d3801f01e20afc1a68283064e008c41687ff0182051c09242bf848e1f0a108c2af06460bd41a441258c160b9416080e7024a1bbc24586b5132e0464237841312fd057608681710c96080415f898302ba10d416c415d857e260c030894504220abc08681710c9606dc039801706b20d5400d8015003e10341ae89c30bce0a941778023069a0d2414a83eb05ea0572177c98305b302dc40142bf82e201844a2810d0c9606dc15f82470f8d0afe325807300c2251410885e9054a0abc1a642a587520e9c1488323013908460b889e500c22514086864b036e23d41508211056e090c28a89d30a3e270c648875f081e04ec4648325069908464368211130605c447a8061128a043432581b704020a94213886d138605a44f285cb054214d464882d50ece1d84464889711561dcc13488990f8e0b4c4cc42a58422260c0b889e511ea172c1508255021a192c0db82010a1214744e9840d031617b421584130c02200c4cd875f01860dc420788530ca21402108c0bb11e906a6146828106dd05c632581710352077612e81dc835304340d48211044f10a44bd832b11d908464ee8667135506a6293851b0352270c3258017074e003400a839f12c60d744c182270a2214a421884171366274c43680710422266c24b848306e231da0d4c51b00e605c4325810d0cce06a44d181dd086e146c4728429061506a6293810d0cce192c2f683a7001a00541cf81a90362089c4b78431082e1fc4294898b092e144442c80710186269c02c82a906e2062c4f58b8b18ee1d0c32986e6844f01cc0b8864b03ba10dc21488db044e05a41524227885210744b5851b044e0a962948850844f1fac010800d002a067c02c817f00e2317c1b8851112ed06c64a88429129506a6086866700e605c415d864b002e0d744a885110a52255c42681dd11ae06a420e894c835305a414e818b002e0d742e6860b07be06c42d086c904d206a41698219069507762f983a9074e1774379862305ea02420d8c4bd0bda1d0c2d5813b04aa095c45688d711fe08cc17a8e8a82e3192c0308017021a05c4214893d125206be28d8433126a0d744924061802e043419a80610c9619a40b881b1072a10cc214851b01df258c054c98306ba270a030c06113da0434054833513ca0a9c07789c30b8e077439f81ae83bb01844f6810d015202bc19a89e5054e03bc4e181dd07aa106c4cd85c70bd625e442b8831123a0c6412b80c50fde04341d682a50a560f920eec9e5002e04341ae898319221d7c3b5840f1d1206bc4bc883110ae24740ee8413133507762f580c5149206160868359030a141c1f1818d06e20c442058481193506be1d685710b0215ec18883e302ab063437b40ef81de043419a80a900c227b41d6850907c602bc4f282a702aa07741f282a507aa0cc42c084490cc625e43108481091a20c448e899b0632095c1b880c5044d03be0868335015201844f683ad0a120f8c4f282a702aa07741f282a507aa005c188821f01de226416c81af05de15c415f42ef8d921dac35f840f09fa167c30042d987020df43e3823f1c5103be10f82a705b206bc077838106fa057c0b285991c510b6615386bf0d92049c3b5860106b20d5c2ce85c31cbe24ac48e42bf8aba0afc2cd42a5875a062c0c483e305aa0c420eec10d0a3e0eb20aac0a9021a0cd428e83ac815301840ee8061002e04344e180a902aa117a054c0611386005c05489b302ab10cc4b1835d0852260a054c06113da14444e989c3002e0d641ab85290a4e21b44b1835d130610c42ed88031256055448e818b0bde0c5412b843110060a9402c84171336030c42580a8858f0d3c4ab428992ce271c1ae8986845f20941ae881c8323255c28a884c82b305642bd858107c606341884159830a04341d683590a0e0f8c0c6818b06220f94198822e82a30ccc2dc4087937a0d744bd406187520e5c1cf806104ba021c2f983b90bba024437980d180fe02aa043c10d0ce602bc0d880ed01a2021c05540fd86aa0d5c2f48400810f04340578335074e0e5c1aa847d0856109c3ff83d502a2053a030c10d0cea021c0308083086e238405d896e810f19cc19a80af11e202d405d843f085625fa041c08311b602d43f5406592f602ec4764061885204ba00bc10d002e03f40ac806100ca05c404384290791021e08680650322018433488f5010e03f4086815900ca005c21b8170832303f4030801711a602d405d87e3086224a20b8c19112922514333893081ff0dac49e406582e203f42f9835906aa0d5c14480fd0bae01941d38355003e190c30d80f101a233bc07f8c9882e303f42eb806507520e5c1cf86490c8201fc16c406180ca0e9c1aa801f02e2111c078806102e203f412e85f306b20d5c03d809082e303f40ac810d074e0e5c23582ef02e20f1c16342ef821a056423580fd072a14a421e85110a4e0d54006801513da258c4e9866f136610dc20e8071042231cc4cd42c780ca0d540ac846b1c0e0ea41d380fd0be609742ee86f30c460bbc3ab82c708b111ae07e85f304ba17743798159002e019408683a9074e0e5c1aa839f12922514333893108b210a4703807f08fa18ac3ab415982b203f4232c5d70811056607e83b906aa) (q (ReplayFast.packedGroup 6 0x86412389010f0d04662e28119043208cc3ec88bd0316240208cc97d055e039c45080b50fb1039e4be82810652152a011c0e501160064060810d081a21c401188f901ce232c08082b9016a201a073c0c101ca0434045840d10e2008c47c89e90556171400c818901ce0ae408c834d069208f416982c91139046615585eb064e0c8c41a8921083e267c15e80c514921daa073c8710312003400a880700e2240410c80a70f95008e060808b13d21714039801907520e9c15782110bce040431182a511961bcc1a68189052a08640118901100d0396039808b0032030400b810d01ca27a414489c7081a21c42e280e70202232c0c4811911f217a421582a5100e0d3410c8900823305a408c812f8856201a08cc48700b21e12073c9c713d221c415c82af100e23e4243805902d21d9c29a889705aa1df446540e58116006407280e7001a005400c808b01ca0ae403880a706960b4c07282af0f861e3c3db832f0f35039e00c82af053208f4123823306861d343c787930f2e1e6c09482c881cb04044be823d048e1f0c3c787b70f261e5c2e281670ec90376058885d108205ac41c408b811610a400c80c101ba07744c388f9086e02e440340dd811603b40bc409d9172217444580e511c9023e3db87a706ba1eaa045c12f0116023c4ad80c113c20e9c1cb8475013a17641d3835906ae007c49580cb81e202aa04ec087002d023e21c8019057610b4060808b13c20ca41a48021001a027447683010a5a14840be808e813b0374045c0190182022c04e80e7019610e421688070172261a073c2bb12fa091c29387a6813b022c00c82bb0a3614a408c80e70a4e027208cc5271099022e00c82bb0a360de4045809d12fa0d0407380be813b146c03985f30032030400b83a9074e0a2447c85db04220272073c19f003204341d383970042003400a801f12fa08f4123865702fa1ec43db879302ce153c705847b09663792045c37900320aec080851b0182005c04583e906ba0a2445c832912fa0d041a4823d10ba0b4c072888a81170de400c82bb0202146c0608017011610c414488af065225f41a08349047a2144169888501cb0a74164408b80320aec08080730be6030407285290de6022c13088070fb21f44169897d053a0b2411e87d481cb0de428d80730be6005c1ac85af0bb60a240fe87da81170a7c00c82bb0202146c03985f3018214a4379851104c20b4c072808b138e22e44be82c9047a222a072c87112fa02fe123878e81170a7c02c82c500df06240c588bc80330304030801706b20d5c4a4806f11a6006449e851b0a2205c449a89390fc60a7c05f835d1252176c495852911fa212416f818b011502fe0308019017e0e9c1cb8925085a11d408c40bf8032018449e8429125206bc00b401980c201bc469810d128219c44988019125a107c20980e68033043403080c1129201bc46985d1075a25041508671126202fc35088fd05be18340a3813d04be05442c080e506220c6c00c85a8827b051c0308941021a01bc46985d1075a0a843388931027a0f5400b8817085624a41ae89350a120f8c1b880c7028a18020a3c06100de1f8c05a88d2827b10d421380e78fc602e449440bf80c204344a08671126201bc46985d101822524240848d091e24b440b80bf0fc6039c1ea80610172109c49440e780c2250412a82a101ce23f409e87270ed223ba09ec061128203142f5810d075a03044a4840b06e224e41da857b0309039e0628061128217ac08683ad018225241ac83570c4224ac42b84490ae215ec18883e306420634370827b11621c9c37b86f5126a179449440bf80c203044a4810d128219c4498848d125a123c40b80c5090201bc46982a108560854494406f818201844a485f5021a0d641ab825d02a62504338893102b21bcc495860911fa0e3c037892d017e1204247881701ce0b0406281470dda1f8c385842b0dea24a205fc06106ae0d64060894902b224ac47e825702a625042e2810d0ce224c41c785f504ba1bcc30480ed0bd60eb400b81b7102e097c1998151027a15c42c0857b027e1f8c042831107c602fc156831b031a1b9c25c81ff0ef6119c10c86310a9a02320dbc35706b20304030894902b224ac0a98941021a19c449883a7072e046c07381470fc610ac23e84b880df0d5c1ac80c100c225240ac892b02a625040868671126201bc20f881701ce051c3f1415980c2054c4a0810d0ce224c400b85e90bce24a449a835d07aa10d40ac415380c224f42938153124905e61d38397085211f4055415386f2018400b83a7072e003400a851b02e214a449a87e3109201c41ae8059125210a4498847b08da054c62941718a3624d400b843112520d7421c8924823324f428d8935002e0464494835d0a4e24920acc0b70fc504661aa83570565039e00f83a701e6018440b88fd0c1a04343388931071e0b0407386ed0dde1ad408c846f1252118418e8257018201844a4810d075a0564176415d865220da060c061021a192c0b881b702ba19944a080c1021a199415f821b064623c40bc834c8437043433288f10c1617b41d3801f12320c7c15f80f1043621a415b8515084a04041a689cf118a0c9c2b9882d01ce357210dc2df04aa0a7410d88c5031205e41a68327105a0b0407386ed1a7a1b7c0a380bb018a1ffc4bf8419132d086e08081798572) (ReplayFast.packedGroup 6 0x397a05bc01912c617cc039835906ae175c2e0861b11fe02dc2af81431102088416b8de6816f00644b185f300e60d641ab85d70b82186c47f82570c12146c4aa859b0ae2144416340a78046023e12380a681030204294895e81031454011824500e600644b1807512aa020449282b7069610941a6859b0522050a040c5c70032258c086819f0322008c1228073054e19b430089670ebe1d84473843b081e22ac45685e3031a235c37b829b0ae222042af859a80eb008c03985df0ab6043421d89670cda2494036c24707e9016603a897e80471efc02c808f00da1eac03980230bc210ec09380810219023e21480e080eb257c1ae89c080db0fa400b80b700b201b421b8075011d01b605b805902a21074036807507d2049c00b810d0f6e0a241ae866d12bd01b602c802306ae18540364075824e043403a80230bbe03920a8c0b707d21efc02c80e10881051e3f3835d0fe902de02c8433086a02da0a2c5df0bc6239205bc0bb08a2049c086866d016e01cc01187dd0732201a09fc25d0bc6170209ec2e710f504ee30a8644826719dc0864125928224d419788d280b3016408640cd86b20d542ad84f680b3016409287a3019a1eca097c39b1279049601185d7024a1eca093c0590f45049602c87a3004619bc072c4090f95033633b87c280b3008c1c18125004601643d585e1019a0e5c00683a906b2008400d8015073e007c3cd80e508e61ec40938291050e0c8c3bf879f03de0b743c48792824f049401180590f561784066810d068e09f415d843b0f8619ac3e54125804601643d585e1019a0b4c18183050f361e4c072863f0366057c1d0812d0f8503961aa8357080103360118073019a178421d87cb01ca1efc121823d00460334086800d004219ac3e184310ade32cc11240e581ca1eca08cc1731355039e2eb843a81cb01643d5802301ab0d541ab847302e9033602c87aa8163178421d409d9d121bd202cc0cd0046016404e87bf0ae2008c30a85f506b20d5c039857b0b821eec2ef85d70bc61edc3e1879b0d6234fc47740598f961efc1f480d50f66005c066802306b20d5407087c3055603942ef855b09ee1474284815f0f4e1eec058818b0ebe1d9c2078897035a0df402c85010f0e15cc15c81010f2d03961f480d50f66005c3db808f01ca1e5c073813b0a261eea073c0e50f2e0fa407087c3019a1edc01187430d921dcc3c9823d03bd03960118233064a0cb4737879b01721e1a070c0170a3610cc04740d5802e043433587c30f7e146c293808e819b0fa43c787bf0a3e005c295808e8197023467440c986b20652030c06100322512060c019018227b2063c15f02c9024e22b8092817f17640e740b5805a26e2058c5c9057901561058054813b0ca43ef40198c4a006204ac37b030d024e2dd80d4811736fc3c8406f878204ca011c7c700330064086808b00460e8c0378247012501be0378019021a022c01183a304020d044be82af06960b4c14c82810652152c04a8869112a231416488f0812b19c407040938042003400a801f0f8619c43d8406f80320434045802307460e9c1cb801f047a0d2c23d82f70195008e01184350032030403788070126084405a88f881270304049806f100e046c1d3801f124203cc129406f8126046c011806f0116006404a834b013a007417b83130f0e094c3cf409d803201bc0458023012a039c4be82af0682027409288c4813b0064045802300de0254073897d055e0d0414c85c500320d2c169802300de144c28e86010cae02743af87610b36103c4558571016221840aa883c816302c4358826911d102561a08219047a091c11987c30f1e1e5c3c9851d0b8a1b4c0b387b68127024c076802300de022c00c80c113d220d404a832706960d3416982b7055e21c447c851d025a05a44e3409380de00640608093106a0c9c04a8283027e12dc0554095848e1f2a049c01900de057404a897d06960abc187801d012610543c54095848e1e2c2cb897880df008c00c80c1002a278420d80950bd6264c0378219017e23b4108891501da095c21a87fb055a030c129882912f2123c2b880cd010a1c7c1048241118221940c4886e817f008c05f84350ff502fe01180b907f1025604589d88047022c01189d900320304045802313c20ca403083590b8a256c0378219017e0d24169809510ca0aac300875f024e031c1a288c0818f1efc11d889105923a6447682111229025600c80c113c201842e2895b00de086405f8015073e09041158095038a0eaa05fc359057211343fd89010312062c4608e53139501be00c80c113c20ca41a682b9055e09e2011c08b0032030400b807300460adc12183410a2a08ac1a689e913aa232c1938323054a17ac2e2818d106a248428f82890bd223e415083b5025d008e045801901ca008c03780bf12fa0ae415782b50fa101be037895f05561e9c123801d12fa0d2c0738881055e0b4c45682c911ad01be28483290bea01cc00b8021002a046415c841f020225f40ce8219048e0a5c06487c30b8a10ac03780c71d1207ea063c94706fa1ebc3c580c70f55046628481190ffe0aa402c82bf0a12273c0c5897d0696039c15782d3118a23c42e882c906a222540af81ec8233003400a80710b8a0aac08c8189027a25f41a582af028a029c05a879a828b0b4c15787dd05921f5400e8786827b)))) (q (q (ReplayFast.packedGroup 6 0x28421140a591b624a44b982a310a1028605d83f10d0a233a048c977017623a2045c08d0142008a03ac9d911da022c09640658bea185409980730162019200dc5f500460ea41d3839706b2006c1cf801f00ea16640398177016e1dfc09d8569021a08ec3a6812f1cb603cc07d407580a201d4295852d014a02a421a8090815317d430a813302d9029602880750a560ea41cb85250ad2072c1bc83e9016224dc1354091821a04bc1948e6e80eb049c03a85f50c2a04cc06e855f01170fdc4de40758bea185409980ad0c9601441bc862507520e5c1ac801b073e01d40a1877f021a02440458de3022a37da045c0370116375c6ef8c611ba20ce41de804307b2242c56887190e261c5c0d387110e06197433d867d121e016c25480de81230e34028408b87e21fa425780ea8103356c6644075807a2fca028c073009202042eb85f3074e0d641ab801f0b82186c078808b009202042eb843b014a014401183a906b20e7c03a82bb0696065c123824113320d242c680bf051a353a03ac0810092175c21d810d00a2024404080a5003e0e9c02485f30bae0d641ab85c10c3603c402880750046008400685290a3605fc054818f047e07aa054cdf706f61b746cc40a5814a029e1d3803d05e239945e080f717610296024808f0101024611380fe811f007c1d385f30bae0d641ab85c10c3603c400d83a9073e0e5c3bf814301f5020602485f300460204060806106520aec2da8073048e05dc1a4407f87520e5c1cf80ab00fe0baa040c051009201d4011835906ae0064060806106520aec2da8349047602fc18780a90bb624aa028c0490be609741ac83570bba17041d48397073e014403f8081011718dc0554081809217cc12e835906ae17742e083a9073e0e5c028807f077202aa028c09100930144040802306b20d5400a839f021a03042ef8049046e01cc0458241073a0adc1a6834b05220c9c0a18099014a070427b408b810201240398051021a008c11b80c107520e7c6df808f069608c41e5820d0115023e2ef835906aa008400683050606050c18b404980a2020406083a9072e0e7c2ad8049070a0344324404980a20204060855b0092021e1fa802280930204060801f00a2156c2ef80cd0a3e0124139861b114601d4011823f0b2e08b4047808701f20dec1c08c7903e23142047c00d002a05340384087813e008a024c0c100e601d4011835906aa0d5c00f807b052a0a14148829307ea08fc1168447114601240a780f5059501460408051010e02f2028c05101020ea41cf80a70a7202bc1ce858c80cf008c086808f00b304644f0405180a204a403385e106aa0d5c07380590045019e040808700ce02f60e6810c80cf021c09480510bc20d641ab80730b82186c0408023074e0e7c00f80c90832019c15c849701e214e40f08247020202f2064c08700a204a42f0835906ae01cc0408023074e0d540068015073e01c4200844300f61ba41478327093a1042043c05101aa04a202cc5f70e7a074a028c08101820434064808700e60204144805900ea008c1ac866d05e6091c0d480a70b36141c1a58535038e01440a1412981020302064c075010e020414480590046032417982470b260fd2064c66d021902be29c80c90a5d02060578081025214e4011806102820ca4120834c8283018415b8538810f021c03a413f825e0432099c35906ae04fa094c0af010201d403980b1010d02be057812780e602da073c4730801039600c8023065208ec17b8e6f050603b448e880304a616dc41840e187460432057c01913ba020601180730102091c00c80af016e279407280e111e903960118247065239bc00c8073016e200c1ac835701ca24ac2f2827081cb0994011801d003222640948141187221b2057c0810032008c12383291cde02bc40184630046091c070c2af12f902be0118081048e0ca4737801d00e601d421d80b10bc601641c880af01c20d740a380b90289038646d8973110a05ac16d812c810301cc03a802301020184473843b016202dc72d85c30bc608bc02c82f3054e0c6407080e511b625cc457814901ce221411f855f0b3615c42bd8977031a05ba073c21d067e0a6a072c07506ba02ec0a240e18bc603841ae82e911b503861748144815f240c1ae890c810301cc04080b700c10206057807500e624d41ae8081125102be0398075021a02bc21d80b10bbe0bec1ae896f0cee25fa05bc5df08750206058806080eb01cc0408075016e0384073806081c301d4040892512a204cc4af40b7924a25444b3866f0219020603a8081016e03841948e6f00e610ec2f085d70889038605b808100ea25441ac835712ce256c039810d0cd6257c2f985290576146c2eb85110b82186c1c188ff12aa2134010800d11ae05fc0b480e1060a050c0d9888081c3255c4b38e8b115a0b0c16e85731bb102de011824712b501d603a895a810300644b140758102213405b895f0556008c086801912c601d44aa85c70c021d9c44b80e101ca157c2cd85350af6259c3368925060a2662072c95f109a25544408773115a0b5429a40e1804608d411f88ad0562220205bc84d004601cc2518359001a0d5c00a85f3086e146c20e81b100321f9c0388955129a174c4b182a9018617c41ef85d7087617044b386090c3623fc12b831f014e249405b8235047e22b444081890d06) (q (ReplayFast.packedGroup 6 0x36141bf80511952000c6c1406780562b4450a816714a5019663e80031a4901460148d8500a21b1c6dc8be117c6019c6d3405380561c543898717059e19741b0835f00ba058c059402780f200ac02183bd06fe0d4c38a87130e2e1a8c381865d0fc2112c6b1890f00ba063419080c5034a1b7c37386b90e8613f426086e5122e113c095402180ca008401380290b2e361427781bd00a6098a013cd8500860ef41bf835300d236344ce82630e261c5c2f786a30cba32a403b80270372008c3468d2080d300a40288d8c8043019401482191b0a2f0c5e38ca70042347c04481cb00d235f40878e0a80d3329c6c28bc7178600a410c80211a3e009c02183bd06fe01a44ce4021994e01940148d8500a235f4010802706fe382c4ac402184de043c27c81cb004101ae02186a30e0625842c48d6280cb360c03280291b0a01ac6c540738f8a025a035c0d9195101960358029043236142a6806480cf02542578dbc80cb0ef41bf8dd51216395c1318ad1097a174c38b818b0cba22cc15480b4805335fc6c28d2f1b0a01cc033802900ca060c653407386fe009c036406586fe01ac0368caf0e620234568871318fa1a8c39b80e2805300a46bf405b83d222ea014c0291a5e361201fc00d049e368c2548da88053019c6c280291ae2056c01f8d8e805300a46c2806700b60dfc036803f194d016e2a6806b00860ef41bf873104c62b4438c87130e2e17bc0d081a70ea21c0c32e890f00b6030c0368b9d195e37544858073097a174c1ef80650a7e134c3998cbd0f7207dc42940739baa28dc48540679b0a019c039407b83b6221a039c073195601d60898d9280e7362c39887150d361d6c65440679b0a019c03a80731a5e044c65540759b0a019c039838709e6044c6534073996a364c07481351af101b6067895880cf019c035c02d1b05019e6c18d851b120ef41bf83f1121501961de837f1cae375448582630e261c5c2e984bd03161c0c32e84d31286367405a873301860272030c00d0a860f4c03e83b7037e1fe202cc0cf110d014601a8d848093026c3678c568047096412d867e8043358c37586b6803f0dfc61b401d877a0dd44ae40178bf20d92006c00d002d005602381b4801b0054006806080330ef4020888f06ed003600c801d002a00344f2842d00a1003600a801d07d217ec02480230a5610bc4368803003e14744e1814b0ebe1d9c2078735112e144c4e9818b097a1c3435883c501fa005443689c30b8e17ec02483790042003447a817f02d204b410284d3006e07544858de2803f00541d3801f075d008e2fd8067003f007421484270091007619a8015003e0ca400e806b00460164032834d0696006444c82af089a0b4c1144067802a038202cc06b002a0074070402380d600540118241046208ec033801900b22792035c015003e17d400c807300d610e4028406b93060e9c1cb8803017223d42ee86f308fa01fa00ec01f002a008c00e8247003201ac28d852701dd01ae00c801507520e5c02489e50a5614742b6859b0b020162033c02307520e5c123823b0ad50196072834a80b321b44c188c91132031c2e48764803f030400ac065003e005402883a7072e043402c85f30bae01cc379842d08ee01fa032c0510a4e019400f80150046043403681cc80cb0194028801f002a04340e6838d00cd0196028852700ca029c0474065803e005402c810c803f019400f83071c6a043403280510866007c00a802307520e7c140827f055e08dc11f855f0a260234107859a803f0194028800d07060054010810d086608dc00f851d0a5605f200fc5e304ba0e9c1ac8357003e09dc13a82fd050a03c403d80aa80cb014421a8051084e020a00dc38d013d00560288379004600840068015073e17d430a81330036019403584a31cb601d403980ed016e0fd40c082410462037404c80031992331c63f8c93194e04742c7407580d6396c032801b0bea1854099801f01020b4c03a86490fae0b32040c06b0c2a01942fa8133010203b404840818036185404085f50266190c6fe85df06c626f44ec88ed099e04b203ac1f511fa04f4467406b80a201d4296802300d6020400d808b048204fa03ac46500ea043416980650bea1854099801b1c62028406e80811122382c04384b51b8d01d605285c300ca0d64040801b06c617d430a81331c6202842988e530e9a0374448807513b223b416d88a50eca2112052c01b1d6102861ac835508d101d62fa8615026638c45f480b700e9020600d83a7072e01cc0588081014211dc32440a1810201942fa861502660144295851d01ba043471880730a4e0d641ab82d300f6021c6e384b5095e35e2043c88911c2216461c89ae810301942fa861502660144295851d01ba38c403983790c4a0d641ab808700f6128c086864b01da02041ee87190e2219f419a809183320c22043c39f11ce005472d809900ca17d430a813300a214ac28e80dd1c62006c1bc80230e9a021c123800305c2330a032c01b0bea185409980510046008400680650a56144c28e8527047e05fc0f585f50c2a04cc011823f021a0074325862505a60bfc0488e5b014a049405088f10cee2382052c38b1091028609282fb054605a409689ce8123189432585f50c2a04cc03980b105a6239c04880a5074e007c078835906ae01ec05080bb11a6210410f88a08143) (ReplayFast.packedGroup 6 0xa463f80470246163c4c88ccd0236100c22a83cf096e1262014c0410e2e197438987030e2a0b3c0e4808d185a008610c805c802f005c00dc4b519cd005e01e801700720dec2b8804100ee00ac38a82cf06c21324010801b19160edc2a185930aca18fc0848c848047028c03d401b87a6072404d83b70a86164c497801a804330fc6138b81076e150c2c980650037159431f805a802f0dec6678ba7076e150c2c98cd3096a0104389802900ca0082005c0590002006c018803f0086002c011803d008e06d429e8cd9020a0e1c61e81e3096e127c00b871900dd002e018803f008600f466c800b094612d400bc3b30a7a0fec0828387123e005c26484dd09d6040c23a86250aa2127c38c87311885002e082891f0992002c0e88061006a0d9c6134043998a041402f403f99fe04141b38c4080630dec0188137197d00c601f8cd08037338c02c806900860164000804706f6048c00d8d19199e344c0338027006212dc61f8ced071a071468d84b5146a2a945a28167047e2b7a00dc04706f6048c670801b0092009c033803906f602141de8c2f00da16640e280531d26339a029c047071a014a036c0a3096e0e346f984b51469012603b84b51a39006e1bd808519a2009c25b8cc119a6166425a8a4d00362d12021c06d000201640248cbf010634646458cfd1a2600d408284ab19da30fc1bf804281070164034ccf119b1010e0218068810333c467f406d990201fc02c8cbf06f60ef410b806d000101ce25a84ab1a2d01b61f483b701ea32540848d6519ad012665f804900da322c6788c8680db00f403e83d100e604140368cfc80e712dc22a83d10d9a01f401e806d1a3230fc67e803506fe010c1d983fb070e247c676836909ba01cc00481611bf901261bd803d096e01240408c8b071a323c25a8a3510422d12040c07d07a201b40e44049807a012403e83d100da01fe03a8d1880db12dc22a80038d9a0edc0014049991a309c024806f191d000e001806b876e01b4035407b869628ba03bc37b008e048c01c858f0082006408f87150e260b3c351870306be0d843f08991099a063437a88b709f901d601a808c80e713b434a807280630ef41bd803080e7068c4f14033806637cc19d8de6805700ac017406d8c720ff2035c093101d01a635e84ec80cf0124398402d805a00ba030c3671861017e1b38c2c80471cc41bf8047024600ac03c83bd06a61c4c38b86a30e06008c32e87e1008a04846b1890f124e17bc0c681a50dce1d0c39484070b4e0f8427d84fc80bb0dec021802d0962358c02e80db06c1016666f810b0001014e38a8713059e1c0c1b084bf06ed0126021837b118d00ce19b84a6805f035c258402998fe011c0918805079e3332010c06100b6136c31f8564800336146548021000204141f7400d801a0b8a007c00d0b79000e00683b080030004654805301b2360a000c00f195200a400080691b4900066c18ca906f600a40178001001e000c2ca854318d20d6a014cd8b195200bc01480330c7e360c02481cb049101260ab87151cad00ce1ff803300da01d2017cd83005e003c654805900d2017c001854300ce0edc3b6400386f6003c024800280cf003c627811718a50166019837b00da35fa017cd83005e003c654805906f600040334059822235ca017cd83077a0dec654802f00b200bc1bd895900da0be202cc0591ae1016e0068593076e16f40bd805a80d3017c62a4067989e0764124405f86f60002029c3bd195235fc6c18033019e0e4a013c3c3004d01460fc88dc807f0dec1de87a4806300e46ea402986f6360a013c3bb0e6d0086626800f9b0a0084007802b077a0dfc03d8ca8801f362c0138021005236141bf803d0b3201442a18c6900ca003c001805319e2150c01583bd06fe365c0ec80310d161a6401f83a51009014e1bf805e801f00f4014802700a201942cc8c7d19e200840158d8506fe32bc00784c906c2034c2df8cb6801f00346578543004e0edc0108d8500860dfc1a98565197a014c65b800f049d014e03c84a900a62622032c5430b320f4c137892f0a060182028c021005600a46c283bd06fe01a46548051110d017e678806480a30dfc654800300ae027c2cc81cb00ce139c6c140279b1600840148d8500860dfc2cc805109ce017c2b8810f0a86072c0f2826700ee01fc039802701021adc3fb8699033e01ac4028583027614c2040c1c3196901fe01583bd06fe31f4694868b095e34b202fc029004236141bf805700d2027c690805f039632a43f68d4c80bf139c2cc806680a300a42cc80211b0a0dfc02885710a86017c0e5807700ca01cc013807f094a070c0018da280ff32d40018da0804f00ac1de837f0d1626245d08b9d004e32d2039c3bd06fe0f3c40286990e2601ca03bc3bd06fe09bc27c8d630e0a1c1c34d871700e71adc1eb8cb5095e32f202fc57100560ef41bf805700e6027c032895300ee13241b08bd317a23684013805f07ad01de2a185990056010c1de837f007a22ec2b387e5100a07cc348871300ba0f5c0cf84a3049a094410182070b0a3a3429988d908420aec24c8753026202aa039c5430b32010c1de837f04120f4c1378877125e13e42828d630e0a1c2438382cf0d2e1c5c02e83d7033e092c039856709920d8402fc05f1b5101ce19483d3041200f430a866100e60d0c17540518052))) (q (q (ReplayFast.packedGroup 5 0x1402c8001007a001c051802500260e34109834b0066008450e837b03ad000e001803900b1000e6408003001633642a680050002001c0af837b00ea023468a803109560024421400b99b20014000800b0006016400a8035003600c200ac0050002002c039802d185e000401e8059000e13a41bd800502be00ec0e0838d009a01c400980330696009c59e8437085614d459f8b3b09f20aac2e4860100321d9c025874880270e3427481c10d8a0edc31f81e7047201040318e3b061a09b42a385450336169428383e708ea107429a40038006016425b8013190e005400381bd04320014646837b133a1c643888b93172a00040af83bd006e24fc1b380431baa0fcc1f68c2709960e3464784b5146a2a9411a823f03562c5c56f86bf0da2153c3aa864d0cf1005600080a3000a0dec2a68367184e0e343fe4013800633642a68075001f00146724003800a0164000803d000e000c6478b971916321c25a83b709d201ac1bd802d00821db46138033071a008a001c4b708aa01f400583d10005001602c8039002e00540028001008e048c6704005800a3362004c7150e261c5c16787030cba0022002c001002a01cc0028219077a0f6438987030e2e197438a82cf001e15c4000800702be017461781c91901001600a800f007e3364007808d07ea00046448c8f067a0004003803706ce2714613838d0c1e13d426481c1145e013c0028012802b005c1e7801d007a001c00a837b003e321c5d680550076070402681390db5005600a80590092165c25b804280930054000809b0019010e0008367184e0e345a284b5191d005600780151901007602c8455096e0072007c00700b20edc27487830002150c020834b0066003c0518372801f001c02c8001007a03d41db800f08b62e6c263404183ce21aa018c035006100fe0658c828073060c00340319882026c646402f99d60414674402b8a7a0ef464384050e6e07e435486a3079a1acc389822307b619bc6804007800e00a60838000804f00cc1a58aa2804b002c68c8cfd19da009c6454021869600cc517401b8102387c016401786f6336200ac08d19b100361b38c2e801701fc67e400980420232003c00100b2002c00b800d000201640058017000e00241d983fb020a0e1c1b48025003630f400a8c26801333ec20281b5190d001e00080590016005c01e8455079e12dc3668cd907660fec1c3891f06d213ac004800708ba0a2a006c001001a33640828387185e0ecc1fd8369004a006e039802e801b0f4c01e8455096e1b3466c83b307f60e1c48f800d06d213740c980090711005e00b801b0a9a0dec2b880410e2a1c4c16787031a86) (ReplayFast.packedGroup 2 0x1144c8847f07c215cc20387250e42225c22981ab0c262aac42b8a9a8017000c004800f000e015c042805908ce07041c6800b06f600bc008802a8017000400180850146011c00781b5000e057c1de899d00a227fc3898ce903561a8c381893f0d7e112c1b689908013001c02c80091ad2338a004c003010a)) (q (ReplayFast.packedGroup 1 0x1640c18001001a002400780570016001c0dd838d002e08640008003008e06d403c800500b2119c003815f077a0d4c4ce86a511ba1c4c3518703077e) (ReplayFast.packedGroup 0 0x1020e000a000c00119b9000e6c380018052336c0008107000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24152 : (runProg 6 (evenMask 217) (s24152,get4 s24152 0) p24152).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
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
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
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
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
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
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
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
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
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
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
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
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6407 := (m.poolC false [20, 29] [58] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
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
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h10 h14 h21 h38 h52 h56 h70 h74 h80 h85 h99 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24152 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4114,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1180,(R Z4790 u8 8),Z1180,Z1180⟩,⟨(R Z2168 u74 74),(R (R Z6412 u21 21) u85 85),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R (R Z7587 u21 21) u85 85) u128 128),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u14 Z264 14),Z4332,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u91 Z1380 91),Z5300,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2382,(R (R (R Z6888 u21 21) u70 70) u85 85),Z2382,Z2382⟩,Z3322⟩,⟨⟨(R u14 (R u10 Z678 10) 14),Z4478,(R u14 (R u10 Z678 10) 14),(R u14 (R u10 Z678 10) 14)⟩,⟨Z1537,Z5493,Z1537,Z1537⟩,⟨(R Z2619 u52 52),(R (R Z7000 u70 70) u128 128),(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3641⟩,⟨⟨Z934,Z4614,Z934,Z934⟩,⟨Z1831,(R Z5956 u70 70),Z1831,Z1831⟩,⟨Z2841,(R (R (R Z7412 u21 21) u80 80) u85 85),Z2841,Z2841⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4226,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1212,(R Z4824 u8 8),Z1212,Z1212⟩,⟨(R u108 Z2257 108),(R (R Z6600 u99 99) u128 128),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z3144 121),Z7633,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R (R Z402 u70 70) u104 104),Z4372,(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨(R u27 Z1398 27),Z5361,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2434,(R Z6927 u70 70),Z2434,Z2434⟩,Z3380⟩,⟨⟨Z732,Z4512,Z732,Z732⟩,⟨(R u27 Z1570 27),(R Z5568 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2687 116),(R (R (R Z7069 u21 21) u80 80) u85 85),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3718⟩,⟨⟨Z995,Z4650,Z995,Z995⟩,⟨(R u101 Z1895 101),(R (R Z6043 u70 70) u80 80),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2917 57),(R Z7447 u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4006 u8 8)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4264,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1244,(R Z4875 u8 8),Z1244,Z1244⟩,⟨(R u108 Z2273 108),(R Z6729 u70 70),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z3205 u128 128),(R Z7762 u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4408 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1470,(R Z5412 u56 56),Z1470,Z1470⟩,⟨(R u57 Z2499 57),(R Z6947 u70 70),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3509⟩,⟨⟨(R Z774 u80 80),Z4544,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1634,Z5760,Z1634,Z1634⟩,⟨(R u37 Z2714 37),(R Z7296 u80 80),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3789⟩,⟨⟨(R u116 Z1031 116),Z4684,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u37 Z1961 37),(R Z6262 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2945 121),(R (R Z7490 u21 21) u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4038 u8 8)⟩⟩,⟨⟨⟨Z175,Z4296,Z175,Z175⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4901 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2317 101),Z6800,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u108 Z611 108),Z4444,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u14 Z1508 14),(R Z5469 u56 56),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2574,(R (R (R Z6966 u21 21) u70 70) u85 85),Z2574,Z2574⟩,Z3575⟩,⟨⟨Z884,Z4582,Z884,Z884⟩,⟨(R Z1735 u38 38),(R Z5812 u56 56),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2795,Z7343,Z2795,Z2795⟩,Z3859⟩,⟨⟨Z1132,(R Z4720 u56 56),Z1132,Z1132⟩,⟨(R u57 Z2076 57),(R Z6341 u80 80),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2978 121),(R (R Z7538 u99 99) u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4190,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1184,(R Z4799 u8 8),Z1184,Z1184⟩,⟨(R Z2194 u44 44),Z6454,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3105,(R (R Z7595 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨(R Z323 u8 8),Z4344,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1384 91),Z5315,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2394,(R Z6896 u70 70),Z2394,Z2394⟩,Z3335⟩,⟨⟨(R u14 (R u10 Z683 10) 14),Z4486,(R u14 (R u10 Z683 10) 14),(R u14 (R u10 Z683 10) 14)⟩,⟨(R Z1547 u78 78),(R Z5503 u56 56),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u116 Z2674 116),(R (R (R Z7015 u70 70) u104 104) u128 128),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3651⟩,⟨⟨(R u27 Z941 27),Z4622,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 Z1859 108),Z5990,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2854,(R (R (R Z7417 u21 21) u80 80) u85 85),Z2854,Z2854⟩,(R Z3982 u8 8)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z4240 u56 56),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1231,(R (R Z4834 u8 8) u56 56),Z1231,Z1231⟩,⟨(R u108 Z2261 108),(R Z6715 u70 70),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3172,(R (R Z7652 u99 99) u104 104),Z3172,Z3172⟩⟩,⟨⟨Z406,Z4380,Z406,Z406⟩,⟨(R u27 Z1402 27),Z5380,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2443,(R (R (R (R Z6933 u21 21) u70 70) u80 80) u85 85),Z2443,Z2443⟩,Z3388⟩,⟨⟨Z742,Z4520,Z742,Z742⟩,⟨(R u91 Z1586 91),Z5587,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2691 116),(R Z7076 u80 80),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3724⟩,⟨⟨(R Z1011 u52 52),(R Z4658 u56 56),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1899 101),(R (R (R Z6050 u21 21) u70 70) u85 85),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2927 57),(R (R Z7452 u80 80) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4014 u8 8)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4272,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1248,(R Z4883 u8 8),Z1248,Z1248⟩,⟨(R u37 Z2278 37),(R Z6764 u80 80),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3210 u128 128),(R Z7794 u99 99),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R u91 Z544 91),Z4416,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1494 u85 85),Z5431,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2541,(R (R Z6951 u70 70) u104 104),Z2541,Z2541⟩,Z3515⟩,⟨⟨(R u14 Z780 14),Z4552,(R u14 Z780 14),(R u14 Z780 14)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5773,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u101 Z2738 101),(R Z7301 u80 80),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3813⟩,⟨⟨Z1036,(R Z4694 u56 56),Z1036,Z1036⟩,⟨(R u37 Z1972 37),(R (R (R Z6297 u21 21) u80 80) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2949 57),(R (R Z7498 u21 21) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R Z4046 u8 8)⟩⟩,⟨⟨⟨Z185,Z4304,Z185,Z185⟩,⟨Z1329,Z5194,Z1329,Z1329⟩,⟨Z2341,(R (R (R Z6809 u21 21) u85 85) u99 99),Z2341,Z2341⟩,Z3268⟩,⟨⟨Z657,Z4452,Z657,Z657⟩,⟨(R u14 Z1512 14),Z5473,(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨(R u116 Z2580 116),(R Z6972 u70 70),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3589⟩,⟨⟨Z898,Z4590,Z898,Z898⟩,⟨Z1760,Z5840,Z1760,Z1760⟩,⟨Z2802,(R Z7371 u104 104),Z2802,Z2802⟩,Z3863⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z4728,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨Z2117,Z6358,Z2117,Z2117⟩,⟨(R u121 Z2982 121),(R (R Z7568 u21 21) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4204,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1196 u85 85),(R Z4805 u8 8),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2222 u99 99),(R Z6536 u99 99),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u57 Z3118 57),(R (R (R (R Z7604 u21 21) u85 85) u99 99) u128 128),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z347,(R Z4356 u56 56),Z347,Z347⟩,⟨(R u91 Z1389 91),Z5321,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2424,(R (R Z6917 u70 70) u80 80),Z2424,Z2424⟩,Z3351⟩,⟨⟨(R u14 (R u10 Z688 10) 14),Z4496,(R u14 (R u10 Z688 10) 14),(R u14 (R u10 Z688 10) 14)⟩,⟨(R Z1552 u78 78),Z5507,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u116 Z2678 116),(R (R Z7026 u70 70) u128 128),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3666⟩,⟨⟨(R u91 Z967 91),(R Z4634 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1880 37),Z6010,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2858,(R (R Z7425 u80 80) u99 99),Z2858,Z2858⟩,(R Z3990 u8 8)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4248,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1235,(R (R Z4855 u8 8) u56 56),Z1235,Z1235⟩,⟨(R u108 Z2265 108),(R Z6719 u70 70),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3183,Z7691,Z3183,Z3183⟩⟩,⟨⟨(R u14 (R u10 Z460 10) 14),Z4390,(R u14 (R u10 Z460 10) 14),(R u14 (R u10 Z460 10) 14)⟩,⟨(R u91 Z1422 91),Z5388,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2450,(R (R (R Z6937 u70 70) u80 80) u99 99),Z2450,Z2450⟩,Z3436⟩,⟨⟨Z763,Z4528,Z763,Z763⟩,⟨(R u91 Z1597 91),Z5616,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2695 116),(R (R Z7097 u21 21) u85 85),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3763⟩,⟨⟨(R Z1015 u52 52),Z4666,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u101 Z1904 101),(R (R Z6070 u70 70) u104 104),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u121 Z2932 121),(R (R Z7459 u80 80) u99 99),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4022 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4280,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1253,(R Z4888 u8 8),Z1253,Z1253⟩,⟨(R u37 Z2291 37),(R (R Z6784 u80 80) u99 99),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3220⟩,⟨⟨Z560,Z4426,Z560,Z560⟩,⟨(R Z1499 u85 85),Z5443,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2562 u52 52),(R Z6957 u70 70),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3547⟩,⟨⟨(R u14 Z789 14),Z4564,(R u14 Z789 14),(R u14 Z789 14)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5785 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7312 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3824⟩,⟨⟨Z1108,Z4702,Z1108,Z1108⟩,⟨(R u101 Z1999 101),(R Z6309 u80 80),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2953 57),Z7506,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4060⟩⟩,⟨⟨⟨Z191,Z4312,Z191,Z191⟩,⟨Z1355,Z5214,Z1355,Z1355⟩,⟨(R Z2350 u38 38),Z6829,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3276⟩,⟨⟨(R Z669 u78 78),Z4460,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u14 Z1517 14),Z5479,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2585,(R (R Z6983 u70 70) u99 99),Z2585,Z2585⟩,Z3613⟩,⟨⟨Z920,Z4598,Z920,Z920⟩,⟨Z1773,Z5850,Z1773,Z1773⟩,⟨Z2806,(R Z7399 u80 80),Z2806,Z2806⟩,Z3873⟩,⟨⟨(R (R Z1146 u70 70) u85 85),(R Z4776 u8 8),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u10 Z2135 10),(R Z6366 u99 99),(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7575 u21 21) u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4214,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1201,(R Z4811 u8 8),Z1201,Z1201⟩,⟨(R u108 Z2253 108),Z6564,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z3137 121),(R (R (R (R Z7611 u21 21) u85 85) u104 104) u128 128),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z352,Z4364,Z352,Z352⟩,⟨Z1394,Z5339,Z1394,Z1394⟩,⟨Z2430,(R Z6922 u70 70),Z2430,Z2430⟩,Z3372⟩,⟨⟨(R u14 Z695 14),Z4504,(R u14 Z695 14),(R u14 Z695 14)⟩,⟨(R u27 Z1559 27),Z5549,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2682 116),(R Z7034 u70 70),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3694⟩,⟨⟨(R u91 Z980 91),Z4642,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1891 101),(R Z6038 u70 70),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u116 Z2898 116),(R (R Z7435 u80 80) u99 99),(R u116 Z2898 116),(R u116 Z2898 116)⟩,(R Z3998 u8 8)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4256,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1240,(R Z4866 u8 8),Z1240,Z1240⟩,⟨(R u108 Z2269 108),(R (R Z6723 u70 70) u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3201,(R Z7736 u99 99),Z3201,Z3201⟩⟩,⟨⟨(R u10 Z475 10),Z4400,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1426 91),Z5401,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R Z6943 u70 70) u80 80),(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R (R Z2485 u80 80) u104 104) u128 128)⟩,Z3463⟩,⟨⟨Z770,Z4536,Z770,Z770⟩,⟨Z1621,(R Z5702 u56 56),Z1621,Z1621⟩,⟨(R u116 Z2699 116),(R Z7139 u99 99),(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3783⟩,⟨⟨Z1026,Z4674,Z1026,Z1026⟩,⟨(R (R Z1957 u70 70) u104 104),(R (R Z6242 u21 21) u85 85),(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨(R u121 Z2936 121),(R Z7477 u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4030 u8 8)⟩⟩,⟨⟨⟨Z161,Z4288,Z161,Z161⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4893 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2310 101),(R (R Z6792 u80 80) u128 128),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3251⟩,⟨⟨(R u10 Z579 10),Z4434,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u14 Z1503 14),Z5451,(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨(R Z2567 u52 52),(R (R (R Z6961 u21 21) u70 70) u85 85),(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3568⟩,⟨⟨(R u65 Z859 65),(R Z4574 u56 56),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5796,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2781,(R (R Z7322 u21 21) u85 85),Z2781,Z2781⟩,Z3839⟩,⟨⟨Z1112,(R Z4712 u56 56),Z1112,Z1112⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R Z6316 u80 80) u99 99),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2974 121),Z7520,(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z4068⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4320,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z1364 27),Z5220,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2378 u78 78),(R Z6854 u99 99),(R Z2378 u78 78),(R Z2378 u78 78)⟩,(R Z3285 u56 56)⟩,⟨⟨(R u14 Z674 14),Z4468,(R u14 Z674 14),(R u14 Z674 14)⟩,⟨Z1530,Z5487,Z1530,Z1530⟩,⟨Z2594,(R Z6995 u70 70),Z2594,Z2594⟩,Z3632⟩,⟨⟨Z930,(R Z4606 u56 56),Z930,Z930⟩,⟨Z1818,(R Z5870 u56 56),Z1818,Z1818⟩,⟨Z2834,(R Z7405 u80 80),Z2834,Z2834⟩,Z3877⟩,⟨⟨Z1158,(R Z4783 u8 8),Z1158,Z1158⟩,⟨(R u108 Z2145 108),(R (R Z6404 u21 21) u85 85),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7582 u21 21) u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,(R Z4106 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4116,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1181,(R Z4793 u8 8),Z1181,Z1181⟩,⟨Z2170,(R (R (R Z6414 u21 21) u85 85) u99 99),Z2170,Z2170⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R (R Z7588 u21 21) u85 85) u99 99),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4334,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z1381 91),Z5301,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2388,(R Z6889 u70 70),Z2388,Z2388⟩,Z3327⟩,⟨⟨(R u14 Z679 14),Z4480,(R u14 Z679 14),(R u14 Z679 14)⟩,⟨Z1539,Z5496,Z1539,Z1539⟩,⟨(R u116 Z2621 116),(R (R Z7003 u70 70) u99 99),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3642⟩,⟨⟨Z935,Z4616,Z935,Z935⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5970 u80 80),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2849,(R (R (R Z7413 u21 21) u80 80) u85 85),Z2849,Z2849⟩,Z3891⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4230,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4825 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2258 108),(R Z6606 u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3155,(R Z7643 u99 99),Z3155,Z3155⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u104 104),Z4374,(R (R (R Z403 u70 70) u80 80) u104 104),(R (R (R Z403 u70 70) u80 80) u104 104)⟩,⟨(R u27 Z1399 27),Z5363,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2435,(R Z6929 u70 70),Z2435,Z2435⟩,Z3382⟩,⟨⟨Z733,Z4514,Z733,Z733⟩,⟨(R u91 Z1580 91),Z5570,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2688 116),(R Z7071 u80 80),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3719⟩,⟨⟨Z1001,Z4652,Z1001,Z1001⟩,⟨(R u101 Z1896 101),(R (R Z6044 u70 70) u80 80),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2923 57),(R Z7448 u80 80),(R u57 Z2923 57),(R u57 Z2923 57)⟩,(R Z4008 u8 8)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4266,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1245,(R Z4876 u8 8),Z1245,Z1245⟩,⟨(R u108 Z2274 108),(R (R Z6730 u70 70) u128 128),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3206 u128 128),(R Z7785 u99 99),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u27 Z522 27),Z4410,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1473 u21 21),(R Z5413 u56 56),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u121 Z2516 121),(R Z6948 u70 70),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3510⟩,⟨⟨(R Z775 u80 80),Z4546,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1643,Z5767,Z1643,Z1643⟩,⟨(R u101 Z2729 101),(R Z7297 u80 80),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3792⟩,⟨⟨Z1032,Z4688,Z1032,Z1032⟩,⟨(R u37 Z1962 37),(R Z6293 u80 80),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2946,(R (R Z7491 u21 21) u85 85),Z2946,Z2946⟩,(R Z4040 u8 8)⟩⟩,⟨⟨⟨Z178,(R Z4298 u56 56),Z178,Z178⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4902 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2320 101),(R (R Z6806 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R Z3262 u128 128)⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4446,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1509,Z5470,Z1509,Z1509⟩,⟨Z2577,(R (R (R Z6968 u21 21) u70 70) u85 85),Z2577,Z2577⟩,Z3577⟩,⟨⟨Z887,Z4584,Z887,Z887⟩,⟨(R Z1737 u38 38),Z5814,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2797,(R Z7344 u99 99),Z2797,Z2797⟩,Z3860⟩,⟨⟨Z1134,Z4722,Z1134,Z1134⟩,⟨(R u121 Z2100 121),(R Z6343 u80 80),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2979 121),(R Z7540 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4192,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1193,(R Z4801 u8 8),Z1193,Z1193⟩,⟨(R Z2195 u44 44),Z6456,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z3106 57),(R (R (R (R Z7597 u21 21) u85 85) u99 99) u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z331,Z4348,Z331,Z331⟩,⟨(R u91 Z1385 91),Z5317,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2401,(R Z6898 u70 70),Z2401,Z2401⟩,Z3337⟩,⟨⟨(R u14 (R u10 Z684 10) 14),Z4490,(R u14 (R u10 Z684 10) 14),(R u14 (R u10 Z684 10) 14)⟩,⟨(R Z1549 u78 78),(R Z5504 u56 56),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R u116 Z2675 116),(R Z7022 u70 70),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3658⟩,⟨⟨(R u27 Z945 27),Z4624,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u116 Z1860 116),(R Z5993 u99 99),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2855,(R (R (R Z7420 u21 21) u80 80) u85 85),Z2855,Z2855⟩,(R Z3984 u8 8)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4242,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1232,(R Z4838 u8 8),Z1232,Z1232⟩,⟨(R u108 Z2262 108),(R (R Z6716 u70 70) u80 80),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3173,(R Z7654 u99 99),Z3173,Z3173⟩⟩,⟨⟨(R u65 Z443 65),Z4382,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1403 27),Z5381,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2444,(R (R Z6934 u70 70) u80 80),Z2444,Z2444⟩,Z3390⟩,⟨⟨Z747,Z4522,Z747,Z747⟩,⟨(R u91 Z1591 91),Z5598,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2692 116),(R Z7080 u80 80),(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3735⟩,⟨⟨(R Z1012 u52 52),(R Z4660 u56 56),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u101 Z1901 101),(R (R (R Z6052 u21 21) u70 70) u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2929 57),(R (R Z7455 u80 80) u99 99),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4016 u8 8)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4274,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1249,(R Z4884 u8 8),Z1249,Z1249⟩,⟨(R u37 Z2281 37),(R Z6779 u80 80),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3211,(R Z7836 u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u91 Z548 91),Z4420,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1495 u85 85),Z5432,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2547,(R Z6953 u70 70),Z2547,Z2547⟩,Z3527⟩,⟨⟨(R u14 Z781 14),Z4556,(R u14 Z781 14),(R u14 Z781 14)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5778,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u101 Z2740 101),(R Z7302 u80 80),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3816⟩,⟨⟨Z1095,(R Z4696 u56 56),Z1095,Z1095⟩,⟨(R u37 Z1973 37),(R (R (R Z6298 u21 21) u80 80) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2950 57),(R (R Z7499 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4048 u8 8)⟩⟩,⟨⟨⟨Z186,Z4306,Z186,Z186⟩,⟨Z1344,Z5206,Z1344,Z1344⟩,⟨(R u14 Z2342 14),(R (R (R Z6810 u21 21) u85 85) u104 104),(R u14 Z2342 14),(R u14 Z2342 14)⟩,Z3270⟩,⟨⟨(R Z665 u78 78),(R Z4454 u56 56),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1513,Z5474,Z1513,Z1513⟩,⟨(R u116 Z2581 116),(R Z6976 u70 70),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3591⟩,⟨⟨Z901,Z4592,Z901,Z901⟩,⟨Z1761,Z5841,Z1761,Z1761⟩,⟨Z2803,(R Z7374 u104 104),Z2803,Z2803⟩,Z3864⟩,⟨⟨(R Z1143 u85 85),Z4730,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2122,Z6359,Z2122,Z2122⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z7569 u21 21) u85 85) u99 99),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4206,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1197 u85 85),(R Z4807 u8 8),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2250 108),(R Z6538 u104 104),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z3124 57),(R (R (R Z7606 u21 21) u85 85) u104 104),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z348,Z4358,Z348,Z348⟩,⟨(R u91 Z1391 91),(R Z5323 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2427,(R Z6918 u70 70),Z2427,Z2427⟩,Z3352⟩,⟨⟨(R u14 (R u10 Z689 10) 14),(R Z4498 u56 56),(R u14 (R u10 Z689 10) 14),(R u14 (R u10 Z689 10) 14)⟩,⟨Z1553,Z5508,Z1553,Z1553⟩,⟨(R u116 Z2679 116),(R Z7028 u70 70),(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3689⟩,⟨⟨(R u91 Z970 91),(R Z4636 u56 56),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6029 u70 70),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u116 Z2886 116),(R Z7428 u80 80),(R u116 Z2886 116),(R u116 Z2886 116)⟩,(R Z3992 u8 8)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4250,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1236,(R Z4857 u8 8),Z1236,Z1236⟩,⟨(R u108 Z2266 108),(R Z6720 u70 70),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3192,Z7695,Z3192,Z3192⟩⟩,⟨⟨(R u10 Z463 10),Z4394,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u91 Z1423 91),Z5394,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2451,(R (R (R Z6938 u70 70) u80 80) u104 104),Z2451,Z2451⟩,Z3437⟩,⟨⟨Z764,Z4530,Z764,Z764⟩,⟨(R u91 Z1598 91),Z5678,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2696 116),(R (R (R Z7099 u21 21) u85 85) u104 104),(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3775⟩,⟨⟨Z1018,Z4668,Z1018,Z1018⟩,⟨(R u101 Z1936 101),(R Z6080 u70 70),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u121 Z2933 121),(R (R (R Z7460 u80 80) u99 99) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4024 u8 8)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4282,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1254,(R (R Z4890 u8 8) u56 56),Z1254,Z1254⟩,⟨Z2299,(R Z6787 u80 80),Z2299,Z2299⟩,Z3221⟩,⟨⟨Z565,Z4428,Z565,Z565⟩,⟨Z1500,Z5445,Z1500,Z1500⟩,⟨(R Z2563 u52 52),(R (R Z6958 u70 70) u128 128),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3550⟩,⟨⟨(R u14 Z790 14),Z4566,(R u14 Z790 14),(R u14 Z790 14)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5786,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7317,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3830⟩,⟨⟨Z1109,Z4704,Z1109,Z1109⟩,⟨(R u101 Z2000 101),(R Z6311 u80 80),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2954 57),Z7512,(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4062⟩⟩,⟨⟨⟨Z192,Z4314,Z192,Z192⟩,⟨(R Z1356 u74 74),Z5215,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2367,(R Z6839 u99 99),Z2367,Z2367⟩,Z3277⟩,⟨⟨Z670,Z4462,Z670,Z670⟩,⟨Z1518,Z5480,Z1518,Z1518⟩,⟨Z2586,(R Z6986 u70 70),Z2586,Z2586⟩,Z3615⟩,⟨⟨Z924,Z4600,Z924,Z924⟩,⟨Z1786,Z5860,Z1786,Z1786⟩,⟨Z2824,(R Z7400 u80 80),Z2824,Z2824⟩,Z3874⟩,⟨⟨Z1148,(R Z4777 u8 8),Z1148,Z1148⟩,⟨(R u10 Z2137 10),(R Z6370 u104 104),(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7577 u21 21) u85 85) u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4218,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1202,(R Z4812 u8 8),Z1202,Z1202⟩,⟨(R u108 Z2254 108),(R Z6578 u99 99),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z3138 121),(R (R Z7618 u21 21) u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z385,Z4366,Z385,Z385⟩,⟨(R u27 Z1395 27),Z5353,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2431,(R (R Z6923 u70 70) u99 99),Z2431,Z2431⟩,Z3373⟩,⟨⟨Z724,Z4506,Z724,Z724⟩,⟨(R u27 Z1564 27),Z5550,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2684 116),(R (R Z7035 u70 70) u128 128),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3696⟩,⟨⟨(R u91 Z982 91),Z4644,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1892 101),(R Z6040 u70 70),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R Z2909 u104 104) u128 128),(R Z7438 u80 80),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩,(R Z4000 u8 8)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4258,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1241,(R Z4867 u8 8),Z1241,Z1241⟩,⟨(R u108 Z2270 108),(R Z6725 u70 70),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3202,(R (R Z7740 u99 99) u128 128),Z3202,Z3202⟩⟩,⟨⟨(R u14 (R u10 Z478 10) 14),Z4402,(R u14 (R u10 Z478 10) 14),(R u14 (R u10 Z478 10) 14)⟩,⟨(R u91 Z1427 91),Z5406,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2488,(R (R Z6944 u70 70) u80 80),Z2488,Z2488⟩,Z3465⟩,⟨⟨(R Z771 u80 80),(R Z4538 u56 56),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1622,Z5708,Z1622,Z1622⟩,⟨Z2700,(R Z7162 u128 128),Z2700,Z2700⟩,Z3784⟩,⟨⟨Z1027,(R Z4678 u56 56),Z1027,Z1027⟩,⟨Z1958,Z6250,Z1958,Z1958⟩,⟨(R u121 Z2940 121),(R (R Z7478 u80 80) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4032 u8 8)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4290,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4895 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2311 101),(R (R Z6793 u21 21) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3257⟩,⟨⟨Z582,Z4436,Z582,Z582⟩,⟨Z1505,Z5452,Z1505,Z1505⟩,⟨(R u116 Z2568 116),(R (R (R (R Z6962 u21 21) u70 70) u85 85) u99 99),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3570⟩,⟨⟨(R u65 Z866 65),(R Z4576 u56 56),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1712,Z5800,Z1712,Z1712⟩,⟨Z2790,(R (R (R Z7324 u21 21) u85 85) u104 104),Z2790,Z2790⟩,Z3841⟩,⟨⟨Z1114,(R Z4714 u56 56),Z1114,Z1114⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z6318 u80 80) u104 104),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2975 121),(R Z7522 u99 99),(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z4070⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4324,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z1377 27),Z5221,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2379 u78 78),(R Z6885 u70 70),(R Z2379 u78 78),(R Z2379 u78 78)⟩,(R Z3286 u56 56)⟩,⟨⟨(R u14 Z675 14),Z4470,(R u14 Z675 14),(R u14 Z675 14)⟩,⟨Z1531,(R Z5490 u56 56),Z1531,Z1531⟩,⟨Z2613,(R Z6996 u70 70),Z2613,Z2613⟩,Z3633⟩,⟨⟨Z931,(R Z4608 u56 56),Z931,Z931⟩,⟨Z1819,(R Z5953 u70 70),Z1819,Z1819⟩,⟨Z2837,(R Z7408 u80 80),Z2837,Z2837⟩,Z3879⟩,⟨⟨Z1167,(R Z4784 u8 8),Z1167,Z1167⟩,⟨(R u108 Z2154 108),(R (R Z6406 u21 21) u85 85),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z3052,(R (R Z7583 u21 21) u85 85),Z3052,Z3052⟩,(R Z4108 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4118,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1182,(R Z4796 u8 8),Z1182,Z1182⟩,⟨(R Z2191 u44 44),(R (R (R Z6418 u21 21) u85 85) u104 104),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R (R Z7589 u21 21) u85 85) u104 104),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z300,Z4336,Z300,Z300⟩,⟨(R u91 Z1382 91),Z5302,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2389,(R Z6890 u70 70),Z2389,Z2389⟩,Z3331⟩,⟨⟨(R u14 Z680 14),Z4482,(R u14 Z680 14),(R u14 Z680 14)⟩,⟨Z1541,Z5497,Z1541,Z1541⟩,⟨(R u116 Z2627 116),(R (R (R Z7008 u70 70) u99 99) u128 128),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3644⟩,⟨⟨Z936,Z4618,Z936,Z936⟩,⟨(R (R Z1844 u44 44) u52 52),Z5974,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2850,(R (R (R (R Z7414 u21 21) u80 80) u85 85) u99 99),Z2850,Z2850⟩,(R Z3974 u8 8)⟩⟩,⟨⟨⟨Z35,Z4232,Z35,Z35⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4827 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2259 108),(R Z6670 u128 128),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3158,Z7646,Z3158,Z3158⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4376,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u27 Z1400 27),Z5375,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2437,(R (R Z6931 u70 70) u128 128),Z2437,Z2437⟩,Z3384⟩,⟨⟨Z737,Z4516,Z737,Z737⟩,⟨(R u91 Z1584 91),Z5575,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2689 116),(R Z7072 u80 80),(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3721⟩,⟨⟨Z1003,Z4654,Z1003,Z1003⟩,⟨(R u101 Z1897 101),(R Z6046 u70 70),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u57 Z2924 57),(R Z7450 u80 80),(R u57 Z2924 57),(R u57 Z2924 57)⟩,(R Z4010 u8 8)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4268,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1246,(R Z4877 u8 8),Z1246,Z1246⟩,⟨(R u108 Z2275 108),(R (R Z6735 u21 21) u85 85),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3207 u128 128),(R (R Z7786 u99 99) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u27 Z531 27),Z4412,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1476,Z5415,Z1476,Z1476⟩,⟨(R u121 Z2529 121),(R Z6949 u70 70),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3512⟩,⟨⟨Z776,Z4548,Z776,Z776⟩,⟨(R Z1653 u80 80),(R Z5770 u56 56),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u101 Z2732 101),(R (R Z7298 u80 80) u99 99),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3810⟩,⟨⟨(R u116 Z1034 116),Z4690,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u37 Z1970 37),(R Z6294 u80 80),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2947 57),(R (R (R Z7492 u21 21) u85 85) u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4042 u8 8)⟩⟩,⟨⟨⟨Z181,(R Z4300 u56 56),Z181,Z181⟩,⟨Z1307,Z5020,Z1307,Z1307⟩,⟨(R u101 Z2322 101),(R (R Z6807 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3265⟩,⟨⟨Z618,Z4448,Z618,Z618⟩,⟨(R u14 Z1510 14),Z5471,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u116 Z2578 116),(R (R (R Z6969 u21 21) u70 70) u85 85),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3578⟩,⟨⟨Z894,Z4586,Z894,Z894⟩,⟨Z1755,Z5816,Z1755,Z1755⟩,⟨Z2800,Z7347,Z2800,Z2800⟩,Z3861⟩,⟨⟨Z1136,Z4724,Z1136,Z1136⟩,⟨(R u121 Z2106 121),(R (R Z6348 u80 80) u128 128),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2980 121),Z7554,(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4198,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1194,(R Z4802 u8 8),Z1194,Z1194⟩,⟨(R u108 Z2197 108),Z6494,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z3112 57),(R (R (R Z7599 u21 21) u85 85) u99 99),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z334,Z4352,Z334,Z334⟩,⟨(R u91 Z1387 91),Z5318,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2414,(R Z6899 u70 70),Z2414,Z2414⟩,Z3339⟩,⟨⟨(R u14 Z685 14),Z4492,(R u14 Z685 14),(R u14 Z685 14)⟩,⟨(R Z1550 u78 78),(R Z5505 u56 56),(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R u116 Z2676 116),(R Z7024 u70 70),(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3661⟩,⟨⟨(R u27 Z954 27),Z4626,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z5994 u99 99),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2856,(R (R (R Z7421 u21 21) u80 80) u85 85),Z2856,Z2856⟩,(R Z3986 u8 8)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4244,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1233,(R Z4846 u8 8),Z1233,Z1233⟩,⟨(R u108 Z2263 108),(R Z6717 u70 70),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3178,(R Z7658 u99 99),Z3178,Z3178⟩⟩,⟨⟨(R u65 Z450 65),Z4384,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1404 27),Z5383,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2445,(R (R Z6935 u70 70) u80 80),Z2445,Z2445⟩,Z3417⟩,⟨⟨Z749,Z4524,Z749,Z749⟩,⟨(R u91 Z1592 91),(R Z5604 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2693 116),(R (R Z7081 u80 80) u128 128),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3746⟩,⟨⟨(R Z1013 u52 52),Z4662,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1902 101),(R Z6064 u70 70),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2930 121),(R (R Z7456 u80 80) u99 99),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4018 u8 8)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4276,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1250,(R (R Z4885 u8 8) u56 56),Z1250,Z1250⟩,⟨(R u37 Z2284 37),(R (R (R Z6780 u21 21) u80 80) u85 85),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3213⟩,⟨⟨(R u91 Z550 91),Z4422,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1496,Z5433,Z1496,Z1496⟩,⟨Z2551,(R Z6954 u70 70),Z2551,Z2551⟩,Z3536⟩,⟨⟨Z783,Z4560,Z783,Z783⟩,⟨(R (R Z1657 u80 80) u128 128),Z5782,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2753,Z7308,Z2753,Z2753⟩,Z3818⟩,⟨⟨Z1106,Z4698,Z1106,Z1106⟩,⟨(R u37 Z1974 37),(R (R (R Z6300 u21 21) u80 80) u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2951 57),(R (R (R Z7500 u21 21) u85 85) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4054⟩⟩,⟨⟨⟨Z188,Z4308,Z188,Z188⟩,⟨Z1351,Z5207,Z1351,Z1351⟩,⟨(R u14 Z2345 14),(R (R Z6812 u21 21) u85 85),(R u14 Z2345 14),(R u14 Z2345 14)⟩,Z3271⟩,⟨⟨(R Z666 u78 78),(R Z4456 u56 56),(R Z666 u78 78),(R Z666 u78 78)⟩,⟨(R u14 Z1514 14),Z5475,(R u14 Z1514 14),(R u14 Z1514 14)⟩,⟨(R u116 Z2582 116),(R Z6979 u70 70),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3593⟩,⟨⟨Z911,Z4594,Z911,Z911⟩,⟨Z1762,Z5845,Z1762,Z1762⟩,⟨Z2804,Z7383,Z2804,Z2804⟩,Z3866⟩,⟨⟨(R (R Z1144 u70 70) u85 85),Z4732,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u10 Z2126 10),Z6362,(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7572 u21 21) u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4210,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1198 u85 85),(R (R Z4809 u8 8) u56 56),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2251 108),(R Z6540 u104 104),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z3132 121),(R (R (R Z7607 u21 21) u85 85) u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z349,Z4360,Z349,Z349⟩,⟨(R u91 Z1392 91),Z5325,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2428,(R (R (R Z6919 u21 21) u70 70) u85 85),Z2428,Z2428⟩,Z3353⟩,⟨⟨(R u14 (R u10 Z690 10) 14),(R Z4500 u56 56),(R u14 (R u10 Z690 10) 14),(R u14 (R u10 Z690 10) 14)⟩,⟨(R u27 Z1554 27),Z5526,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2680 116),(R Z7029 u70 70),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3690⟩,⟨⟨(R u91 Z971 91),Z4638,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1889 101),(R Z6031 u70 70),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2889,(R Z7431 u80 80),Z2889,Z2889⟩,(R Z3994 u8 8)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4252,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1237,(R Z4861 u8 8),Z1237,Z1237⟩,⟨(R u108 Z2267 108),(R Z6721 u70 70),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3193,(R Z7696 u128 128),Z3193,Z3193⟩⟩,⟨⟨(R u14 (R u10 Z471 10) 14),Z4396,(R u14 (R u10 Z471 10) 14),(R u14 (R u10 Z471 10) 14)⟩,⟨(R u91 Z1424 91),Z5395,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2455,(R (R Z6940 u70 70) u80 80),Z2455,Z2455⟩,Z3456⟩,⟨⟨Z765,Z4532,Z765,Z765⟩,⟨Z1606,(R Z5689 u56 56),Z1606,Z1606⟩,⟨(R u116 Z2697 116),(R Z7119 u99 99),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3776⟩,⟨⟨(R u116 Z1019 116),Z4670,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1937 101),(R (R Z6100 u70 70) u128 128),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2934 121),(R Z7474 u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4026 u8 8)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4284,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4891 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2304 101),(R Z6790 u80 80),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3233⟩,⟨⟨(R u10 Z567 10),Z4430,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1501,Z5448,Z1501,Z1501⟩,⟨(R Z2564 u52 52),(R (R (R Z6959 u21 21) u70 70) u85 85),(R Z2564 u52 52),(R Z2564 u52 52)⟩,Z3563⟩,⟨⟨Z796,Z4568,Z796,Z796⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5788,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7320 u21 21) u85 85),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3833⟩,⟨⟨Z1110,Z4708,Z1110,Z1110⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z6312 u80 80),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u57 Z2955 57),(R Z7514 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4064⟩⟩,⟨⟨⟨Z193,Z4316,Z193,Z193⟩,⟨(R Z1357 u74 74),(R Z5218 u56 56),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2376,Z6843,Z2376,Z2376⟩,Z3280⟩,⟨⟨(R u14 (R u10 Z672 10) 14),Z4464,(R u14 (R u10 Z672 10) 14),(R u14 (R u10 Z672 10) 14)⟩,⟨Z1527,Z5481,Z1527,Z1527⟩,⟨Z2587,(R (R Z6992 u70 70) u99 99),Z2587,Z2587⟩,Z3616⟩,⟨⟨Z927,Z4602,Z927,Z927⟩,⟨Z1787,Z5861,Z1787,Z1787⟩,⟨(R Z2827 u56 56),(R (R Z7402 u80 80) u99 99),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3875⟩,⟨⟨Z1156,(R Z4778 u8 8),Z1156,Z1156⟩,⟨(R Z2138 u44 44),Z6378,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7578 u21 21) u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4220,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1203,(R Z4815 u8 8),Z1203,Z1203⟩,⟨(R u108 Z2255 108),(R Z6582 u99 99),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z3142 121),(R (R (R Z7622 u21 21) u85 85) u128 128),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z4368,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R u27 Z1396 27),Z5357,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2432,(R (R Z6924 u70 70) u104 104),Z2432,Z2432⟩,Z3375⟩,⟨⟨Z726,Z4508,Z726,Z726⟩,⟨(R u27 Z1565 27),Z5557,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2685 116),(R (R Z7036 u70 70) u128 128),(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3708⟩,⟨⟨Z985,Z4646,Z985,Z985⟩,⟨(R u101 Z1893 101),(R (R Z6041 u70 70) u80 80),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u57 Z2915 57),(R (R Z7444 u80 80) u99 99),(R u57 Z2915 57),(R u57 Z2915 57)⟩,(R Z4002 u8 8)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4260,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1242,(R Z4869 u8 8),Z1242,Z1242⟩,⟨(R u108 Z2271 108),(R Z6726 u70 70),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3203,(R Z7742 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u10 Z483 10),Z4404,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u91 Z1428 91),Z5409,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u57 Z2490 57),(R (R (R Z6945 u70 70) u80 80) u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3475⟩,⟨⟨(R Z772 u80 80),(R Z4540 u56 56),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1626,Z5710,Z1626,Z1626⟩,⟨(R u37 Z2703 37),(R (R (R Z7294 u21 21) u80 80) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3786⟩,⟨⟨(R u116 Z1028 116),(R Z4680 u56 56),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u37 Z1959 37),Z6256,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2941 121),(R (R Z7488 u80 80) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R (R Z4034 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4292,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4898 u8 8) u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2313 101),Z6796,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z590 u44 44),Z4438,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u14 Z1506 14),Z5453,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u116 Z2570 116),(R (R (R (R Z6963 u21 21) u70 70) u85 85) u104 104),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3572⟩,⟨⟨(R Z878 u85 85),Z4578,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1726,Z5804,Z1726,Z1726⟩,⟨Z2792,(R (R Z7330 u21 21) u85 85),Z2792,Z2792⟩,Z3854⟩,⟨⟨Z1115,(R Z4716 u56 56),Z1115,Z1115⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z6328 u80 80),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2976 121),(R Z7523 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4072⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4326,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1378 91),Z5276,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2380 u78 78),(R (R Z6886 u70 70) u80 80),(R Z2380 u78 78),(R Z2380 u78 78)⟩,(R Z3288 u56 56)⟩,⟨⟨(R u14 (R u10 Z676 10) 14),Z4472,(R u14 (R u10 Z676 10) 14),(R u14 (R u10 Z676 10) 14)⟩,⟨Z1533,Z5491,Z1533,Z1533⟩,⟨(R Z2616 u52 52),(R Z6998 u70 70),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3635⟩,⟨⟨Z932,Z4610,Z932,Z932⟩,⟨Z1822,(R Z5954 u70 70),Z1822,Z1822⟩,⟨Z2839,(R Z7409 u80 80),Z2839,Z2839⟩,Z3880⟩,⟨⟨(R Z1170 u21 21),(R Z4787 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 Z2155 108),(R (R Z6407 u21 21) u85 85),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R Z7585 u21 21) u85 85),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4120,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1183,(R Z4797 u8 8),Z1183,Z1183⟩,⟨(R Z2193 u44 44),(R (R Z6444 u21 21) u85 85),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R (R Z7594 u21 21) u85 85),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R Z322 u8 8),Z4342,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1383 91),(R Z5308 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2392,(R Z6891 u70 70),Z2392,Z2392⟩,Z3333⟩,⟨⟨(R u14 (R u10 Z682 10) 14),Z4484,(R u14 (R u10 Z682 10) 14),(R u14 (R u10 Z682 10) 14)⟩,⟨Z1544,Z5498,Z1544,Z1544⟩,⟨(R Z2646 u99 99),(R (R Z7010 u70 70) u104 104),(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3645⟩,⟨⟨(R u27 Z938 27),Z4620,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z5978 u21 21) u85 85),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2853,(R (R (R (R Z7415 u21 21) u80 80) u85 85) u104 104),Z2853,Z2853⟩,(R Z3976 u8 8)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4238 u56 56),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1228,(R Z4828 u8 8),Z1228,Z1228⟩,⟨(R u108 Z2260 108),(R Z6713 u70 70),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3160,Z7650,Z3160,Z3160⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u104 104),Z4378,(R (R (R Z405 u70 70) u80 80) u104 104),(R (R (R Z405 u70 70) u80 80) u104 104)⟩,⟨(R u27 Z1401 27),Z5379,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2438,(R (R Z6932 u70 70) u80 80),Z2438,Z2438⟩,Z3385⟩,⟨⟨Z739,Z4518,Z739,Z739⟩,⟨(R u91 Z1585 91),Z5584,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2690 116),(R (R Z7074 u80 80) u104 104),(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3722⟩,⟨⟨Z1006,Z4656,Z1006,Z1006⟩,⟨(R u101 Z1898 101),(R Z6048 u70 70),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2926 57),(R Z7451 u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4012 u8 8)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4270,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1247,(R Z4882 u8 8),Z1247,Z1247⟩,⟨Z2276,Z6742,Z2276,Z2276⟩,⟨(R Z3208 u128 128),(R (R Z7790 u99 99) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u91 Z541 91),Z4414,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1483,Z5417,Z1483,Z1483⟩,⟨Z2537,(R (R Z6950 u70 70) u99 99),Z2537,Z2537⟩,Z3514⟩,⟨⟨(R u14 Z778 14),Z4550,(R u14 Z778 14),(R u14 Z778 14)⟩,⟨(R Z1654 u128 128),Z5772,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u101 Z2734 101),(R (R Z7299 u80 80) u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3811⟩,⟨⟨(R u116 Z1035 116),Z4692,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u37 Z1971 37),(R Z6295 u80 80),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2948 57),(R (R (R Z7493 u21 21) u85 85) u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4044 u8 8)⟩⟩,⟨⟨⟨Z184,Z4302,Z184,Z184⟩,⟨(R u10 Z1324 10),Z5193,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2329,(R (R Z6808 u21 21) u85 85),Z2329,Z2329⟩,Z3267⟩,⟨⟨(R u14 Z621 14),Z4450,(R u14 Z621 14),(R u14 Z621 14)⟩,⟨Z1511,Z5472,Z1511,Z1511⟩,⟨(R u116 Z2579 116),(R (R (R (R Z6970 u21 21) u70 70) u85 85) u128 128),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3579⟩,⟨⟨Z896,Z4588,Z896,Z896⟩,⟨Z1759,Z5821,Z1759,Z1759⟩,⟨Z2801,Z7348,Z2801,Z2801⟩,Z3862⟩,⟨⟨Z1139,Z4726,Z1139,Z1139⟩,⟨Z2112,(R (R Z6350 u21 21) u85 85),Z2112,Z2112⟩,⟨(R u121 Z2981 121),(R (R Z7567 u21 21) u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4202,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1195 u85 85),(R Z4804 u8 8),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2203 108),(R Z6534 u99 99),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z3117 57),(R (R (R Z7602 u21 21) u85 85) u99 99),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z346,(R Z4354 u56 56),Z346,Z346⟩,⟨(R u91 Z1388 91),Z5319,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2418,(R (R Z6900 u70 70) u128 128),Z2418,Z2418⟩,Z3341⟩,⟨⟨(R u14 Z686 14),Z4494,(R u14 Z686 14),(R u14 Z686 14)⟩,⟨(R Z1551 u78 78),Z5506,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u116 Z2677 116),(R Z7025 u70 70),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3663⟩,⟨⟨(R u91 Z964 91),Z4630,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1879 37),Z6006,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2857,(R Z7424 u80 80),Z2857,Z2857⟩,(R Z3988 u8 8)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4246,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1234,(R Z4849 u8 8),Z1234,Z1234⟩,⟨(R u108 Z2264 108),(R (R (R Z6718 u21 21) u70 70) u85 85),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3181,(R Z7688 u99 99),Z3181,Z3181⟩⟩,⟨⟨(R Z455 u74 74),Z4388,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1421 91),(R Z5386 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2449,(R (R Z6936 u70 70) u80 80),Z2449,Z2449⟩,Z3432⟩,⟨⟨Z761,Z4526,Z761,Z761⟩,⟨(R u91 Z1596 91),(R Z5613 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2694 116),Z7083,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3756⟩,⟨⟨(R Z1014 u52 52),Z4664,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 Z1903 101),(R (R Z6066 u70 70) u99 99),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2931 121),(R (R Z7458 u80 80) u99 99),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4020 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4278,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1252,(R Z4887 u8 8),Z1252,Z1252⟩,⟨(R u37 Z2285 37),(R Z6782 u80 80),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3219⟩,⟨⟨(R u91 Z557 91),Z4424,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1498 u85 85),(R Z5439 u56 56),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2560,(R Z6956 u70 70),Z2560,Z2560⟩,Z3539⟩,⟨⟨Z787,Z4562,Z787,Z787⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5784 u56 56),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2771,Z7309,Z2771,Z2771⟩,Z3823⟩,⟨⟨Z1107,Z4700,Z1107,Z1107⟩,⟨(R u101 Z1998 101),(R Z6301 u80 80),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2952 57),Z7502,(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4058⟩⟩,⟨⟨⟨Z190,Z4310,Z190,Z190⟩,⟨(R Z1354 u74 74),Z5213,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u14 Z2348 14),(R (R Z6815 u21 21) u85 85),(R u14 Z2348 14),(R u14 Z2348 14)⟩,Z3274⟩,⟨⟨(R Z668 u78 78),Z4458,(R Z668 u78 78),(R Z668 u78 78)⟩,⟨(R u14 Z1516 14),Z5478,(R u14 Z1516 14),(R u14 Z1516 14)⟩,⟨(R u116 Z2583 116),(R Z6982 u70 70),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3595⟩,⟨⟨Z918,Z4596,Z918,Z918⟩,⟨Z1763,(R Z5848 u56 56),Z1763,Z1763⟩,⟨Z2805,(R (R (R Z7398 u21 21) u80 80) u85 85),Z2805,Z2805⟩,Z3868⟩,⟨⟨(R (R Z1145 u70 70) u85 85),(R Z4769 u8 8),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z2134,Z6364,Z2134,Z2134⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7573 u21 21) u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4212,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1200 u85 85),(R Z4810 u8 8),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2252 108),Z6552,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3136 121),(R (R (R Z7610 u21 21) u85 85) u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z350,Z4362,Z350,Z350⟩,⟨(R u91 Z1393 91),Z5326,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2429,(R Z6921 u70 70),Z2429,Z2429⟩,Z3359⟩,⟨⟨(R u14 Z691 14),Z4502,(R u14 Z691 14),(R u14 Z691 14)⟩,⟨(R u27 Z1558 27),Z5544,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2681 116),(R (R Z7030 u70 70) u128 128),(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3691⟩,⟨⟨(R u91 Z977 91),Z4640,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1890 101),(R Z6032 u70 70),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u116 Z2892 116),(R Z7434 u80 80),(R u116 Z2892 116),(R u116 Z2892 116)⟩,(R Z3996 u8 8)⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4254,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1238,(R (R Z4864 u8 8) u56 56),Z1238,Z1238⟩,⟨(R u108 Z2268 108),(R (R Z6722 u70 70) u99 99),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3194,(R Z7699 u99 99),Z3194,Z3194⟩⟩,⟨⟨(R u14 (R u10 Z472 10) 14),Z4398,(R u14 (R u10 Z472 10) 14),(R u14 (R u10 Z472 10) 14)⟩,⟨(R u91 Z1425 91),Z5397,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2462 108),(R (R Z6941 u70 70) u80 80),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3460⟩,⟨⟨Z768,Z4534,Z768,Z768⟩,⟨Z1620,Z5695,Z1620,Z1620⟩,⟨(R u116 Z2698 116),Z7135,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3780⟩,⟨⟨Z1021,Z4672,Z1021,Z1021⟩,⟨(R u101 Z1939 101),(R Z6236 u80 80),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2935 121),(R Z7476 u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4028 u8 8)⟩⟩,⟨⟨⟨Z141,Z4286,Z141,Z141⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4892 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2307 101),(R Z6791 u80 80),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3234⟩,⟨⟨(R u10 Z576 10),Z4432,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1502,(R Z5450 u56 56),Z1502,Z1502⟩,⟨(R Z2565 u52 52),(R (R (R Z6960 u21 21) u70 70) u85 85),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3564⟩,⟨⟨(R Z802 u8 8),Z4572,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5794,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7321 u21 21) u85 85),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3835⟩,⟨⟨Z1111,(R Z4710 u56 56),Z1111,Z1111⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6314 u80 80) u99 99),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2973 121),Z7516,(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z4066⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4318,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1358 u74 74),Z5219,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2377 u78 78),(R Z6851 u99 99),(R Z2377 u78 78),(R Z2377 u78 78)⟩,Z3283⟩,⟨⟨(R u14 Z673 14),Z4466,(R u14 Z673 14),(R u14 Z673 14)⟩,⟨Z1528,Z5485,Z1528,Z1528⟩,⟨Z2592,(R (R Z6993 u70 70) u104 104),Z2592,Z2592⟩,Z3620⟩,⟨⟨Z929,Z4604,Z929,Z929⟩,⟨Z1788,Z5862,Z1788,Z1788⟩,⟨(R Z2830 u56 56),(R (R Z7403 u80 80) u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3876⟩,⟨⟨Z1157,(R Z4781 u8 8),Z1157,Z1157⟩,⟨(R u108 Z2144 108),(R (R Z6402 u21 21) u85 85),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7580 u21 21) u85 85) u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4222,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1206,(R Z4823 u8 8),Z1206,Z1206⟩,⟨(R u108 Z2256 108),(R (R Z6598 u99 99) u128 128),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z3143 121),(R (R Z7625 u21 21) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R (R Z401 u70 70) u80 80) u104 104),Z4370,(R (R (R Z401 u70 70) u80 80) u104 104),(R (R (R Z401 u70 70) u80 80) u104 104)⟩,⟨(R u27 Z1397 27),(R Z5359 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2433,(R Z6926 u70 70),Z2433,Z2433⟩,Z3378⟩,⟨⟨Z729,Z4510,Z729,Z729⟩,⟨(R u27 Z1566 27),Z5566,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2686 116),(R Z7068 u80 80),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3716⟩,⟨⟨Z989,Z4648,Z989,Z989⟩,⟨(R u101 Z1894 101),(R (R Z6042 u70 70) u80 80),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2916 57),(R (R Z7445 u80 80) u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4004 u8 8)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4262,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1243,(R Z4874 u8 8),Z1243,Z1243⟩,⟨(R u108 Z2272 108),(R Z6728 u70 70),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3204,Z7754,Z3204,Z3204⟩⟩,⟨⟨Z512,(R Z4406 u56 56),Z512,Z512⟩,⟨(R Z1469 u21 21),Z5410,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u57 Z2497 57),(R (R (R Z6946 u21 21) u70 70) u85 85),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3508⟩,⟨⟨(R Z773 u80 80),Z4542,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1627,Z5714,Z1627,Z1627⟩,⟨(R u37 Z2712 37),(R Z7295 u80 80),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3787⟩,⟨⟨Z1029,Z4682,Z1029,Z1029⟩,⟨(R u37 Z1960 37),(R Z6258 u99 99),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2943 121),(R (R Z7489 u21 21) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R Z4036 u8 8) u56 56)⟩⟩,⟨⟨⟨Z172,Z4294,Z172,Z172⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4900 u8 8) u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2316 101),(R Z6797 u99 99),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u108 Z600 108),Z4442,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1507,Z5466,Z1507,Z1507⟩,⟨(R u116 Z2571 116),(R (R (R Z6965 u21 21) u70 70) u85 85),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3574⟩,⟨⟨Z883,Z4580,Z883,Z883⟩,⟨(R Z1734 u38 38),Z5805,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2794,Z7337,Z2794,Z2794⟩,Z3858⟩,⟨⟨(R Z1116 u21 21),(R Z4718 u56 56),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u57 Z2067 57),(R Z6338 u80 80),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2977 121),(R Z7533 u99 99),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4074⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4328,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1379 91),Z5283,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2381 u78 78),(R Z6887 u70 70),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3317⟩,⟨⟨(R u14 (R u10 Z677 10) 14),Z4476,(R u14 (R u10 Z677 10) 14),(R u14 (R u10 Z677 10) 14)⟩,⟨Z1535,Z5492,Z1535,Z1535⟩,⟨(R Z2618 u52 52),(R Z6999 u70 70),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3637⟩,⟨⟨Z933,Z4612,Z933,Z933⟩,⟨Z1825,(R Z5955 u70 70),Z1825,Z1825⟩,⟨Z2840,(R (R (R Z7411 u21 21) u80 80) u85 85),Z2840,Z2840⟩,Z3881⟩,⟨⟨Z1173,(R Z4789 u8 8),Z1173,Z1173⟩,⟨(R u108 Z2157 108),(R (R Z6410 u21 21) u85 85),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R Z3074 u52 52),(R (R Z7586 u21 21) u85 85),(R Z3074 u52 52),(R Z3074 u52 52)⟩,Z4112⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24152 ok24152)
