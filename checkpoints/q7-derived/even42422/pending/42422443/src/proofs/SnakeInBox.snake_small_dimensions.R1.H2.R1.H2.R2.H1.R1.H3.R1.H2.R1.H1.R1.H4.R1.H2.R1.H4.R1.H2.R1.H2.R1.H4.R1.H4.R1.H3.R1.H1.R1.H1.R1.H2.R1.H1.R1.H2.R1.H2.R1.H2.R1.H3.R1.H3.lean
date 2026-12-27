import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s24098 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1026907585788018718) (lf 286725) (lf 286725)) (node (lf 434227) (lf 9372026947921477763116) (lf 434227) (lf 434227)) (node (lf 16711950549) (lf 1062946279820984368) (lf 16711950549) (lf 16711950549)) (lf 115457138711704186634616894)) (node (node (lf 1171471) (lf 1135006071473012788) (lf 1171471) (lf 1171471)) (node (lf 1126004373065261234) (lf 135804585508958) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1876069) (lf 140750776959046) (lf 1876069) (lf 1876069)) (lf 3416479)) (node (node (lf 88521357582479) (lf 1117009265149542484) (lf 88521357582479) (lf 88521357582479)) (node (lf 1630403) (lf 8707655911099364409352) (lf 1630403) (lf 1630403)) (lf 69826572574767) (lf 3359063)) (node (node (lf 3959808045) (lf 105564391079976) (lf 3959808045) (lf 3959808045)) (node (lf 6375989319) (lf 1153035863212425296) (lf 6375989319) (lf 6375989319)) (lf 8389566549) (lf 13087653934))) (node (node (node (lf 1597579) (lf 1035920282600914984) (lf 1597579) (lf 1597579)) (node (lf 134702859460757) (lf 9372081002112122585152) (lf 134702859460757) (lf 134702859460757)) (node (lf 16846151899) (lf 1062952877964492848) (lf 16846151899) (lf 16846151899)) (lf 70927023841401)) (node (node (lf 954846693886673028) (lf 1116994971498381370) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1135011022429913260) (lf 11812134960) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 131407143526599) (lf 3490073)) (node (node (lf 105563922088088) (lf 1026943869671735392) (lf 105563922088088) (lf 105563922088088)) (node (lf 56630687899719) (lf 140746616209416) (lf 56630687899719) (lf 56630687899719)) (lf 1974385) (lf 3457381)) (node (node (lf 1062952877965025420) (lf 131953073193006) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 132506252353737) (lf 7231916388498450808846) (lf 132506252353737) (lf 132506252353737)) (lf 1040503) (lf 15302418532))) (node (node (node (lf 1105927) (lf 878300895061114926) (lf 1105927) (lf 1105927)) (node (lf 1466535) (lf 87970057445384) (lf 1466535) (lf 1466535)) (node (lf 140202833862871) (lf 8781650074967428808752) (lf 140202833862871) (lf 140202833862871)) (lf 70926621089889)) (node (node (lf 14429708439) (lf 1116998270033264704) (lf 14429708439) (lf 14429708439)) (node (lf 17114341567) (lf 16577708126) (lf 17114341567) (lf 17114341567)) (lf 16846266603) (lf 3473717)) (node (node (lf 12148088965) (lf 1117018065000661092) (lf 12148088965) (lf 12148088965)) (node (lf 13490512069) (lf 140747421614208) (lf 13490512069) (lf 13490512069)) (lf 141303419363505) (lf 3441009)) (node (node (lf 1071961176731410598) (lf 131954818023496) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7852433477) (lf 130851414065166) (lf 7852433477) (lf 7852433477)) (lf 2056315) (lf 810731505138958360))) (node (node (node (lf 9740205152082650513412) (lf 1135002772938129454) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3825541145) (lf 129751768203315) (lf 3825541145) (lf 3825541145)) (node (lf 17248821471) (lf 8191291225207982391364) (lf 17248821471) (lf 17248821471)) (lf 141304224751809)) (node (node (lf 101715631349909) (lf 1117002668079775816) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115557171361) (lf 999876092217769992) (lf 106115557171361) (lf 106115557171361)) (lf 139104396091621) (lf 3342661)) (node (node (lf 11342766215) (lf 1135043454868357240) (lf 11342766215) (lf 11342766215)) (node (lf 1794243) (lf 1540236) (lf 1794243) (lf 1794243)) (lf 2007267) (lf 3473789)) (node (node (lf 11216124826914795126824) (lf 138554572243056) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14967038103) (lf 13288767558) (lf 14967038103) (lf 14967038103)) (lf 14020102025499227619436) (lf 1134990678310223896)))) (node (node (node (node (lf 9518817198302440767492) (lf 1080971123556745246) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1482931) (lf 8855446057362144362542) (lf 1482931) (lf 1482931)) (node (lf 16711852185) (lf 891820489096872004) (lf 16711852185) (lf 16711852185)) (lf 141304358887647)) (node (node (lf 9961593105864873598982) (lf 864793392365174842) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 106115557187765) (lf 2023584) (lf 106115557187765) (lf 106115557187765)) (node (lf 1603345245797105732) (lf 129756331606096) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3383707)) (node (node (lf 122608365609119) (lf 1144030862913814612) (lf 122608365609119) (lf 122608365609119)) (node (lf 55531042054213) (lf 7674728314962298044424) (lf 55531042054213) (lf 55531042054213)) (lf 110621361578709332567638062) (lf 3539287)) (node (node (lf 1417261) (lf 138549740404776) (lf 1417261) (lf 1417261)) (node (lf 6375989263) (lf 15838838892) (lf 6375989263) (lf 6375989263)) (lf 7852433461) (lf 13087752250))) (node (node (node (lf 7158066364012550996100) (lf 1135014319756378152) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 417815) (lf 9150666047623862812768) (lf 417815) (lf 417815)) (node (lf 1024097) (lf 8707746005082144538672) (lf 1024097) (lf 1024097)) (lf 70927023808625)) (node (node (lf 954862087250813060) (lf 900825487919087680) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4362592303) (lf 135802840907844) (lf 4362592303) (lf 4362592303)) (lf 1108012517094375590) (lf 3408169)) (node (node (lf 1008911880453079192) (lf 1080987065200279648) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 127008023060679) (lf 891790800940744718) (lf 127008023060679) (lf 127008023060679)) (lf 70926084202577) (lf 3424615)) (node (node (lf 61026184060943) (lf 123157785346106) (lf 61026184060943) (lf 61026184060943)) (node (lf 131956429430988) (lf 8781442890692871716878) (lf 131956429430988) (lf 131956429430988)) (lf 2089207) (lf 16107044931))) (node (node (node (lf 9597689991) (lf 900827139535339566) (lf 9597689991) (lf 9597689991)) (node (lf 1368215) (lf 12013600776) (lf 1368215) (lf 1368215)) (node (lf 1144037465621479638) (lf 891820490975920196) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 116061638510497148122693696)) (node (node (lf 153933305790472) (lf 1144021520621748288) (lf 153933305790472) (lf 153933305790472)) (node (lf 17114325167) (lf 15839158380) (lf 17114325167) (lf 17114325167)) (lf 62129722712165) (lf 3408183)) (node (node (lf 810742502202294404) (lf 1080990363735162982) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 13490512009) (lf 108862389715014) (lf 13490512009) (lf 13490512009)) (lf 132507057660081) (lf 3539315)) (node (node (lf 1071961176664227982) (lf 123159530176596) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443416773) (lf 108862389780550) (lf 16443416773) (lf 16443416773)) (lf 16980599019) (lf 900827138058944536))) (node (node (node (lf 756688309476966532) (lf 864790093830291508) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12416622761) (lf 87970460098574) (lf 12416622761) (lf 12416622761)) (node (lf 141302345490593) (lf 129755526299716) (lf 141302345490593) (lf 141302345490593)) (lf 141303956250849)) (node (node (lf 101715631349897) (lf 1144024265844047944) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115288670369) (lf 666610819303325704) (lf 106115288670369) (lf 106115288670369)) (lf 139104396091565) (lf 3162443)) (node (node (lf 8486285992611741450374) (lf 1144052853146370172) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925259) (lf 13154484292) (lf 1925259) (lf 1925259)) (lf 2023603) (lf 3441023)) (node (node (lf 132503030849705) (lf 139654889193596) (lf 132503030849705) (lf 132503030849705)) (node (lf 9076798001593970114710) (lf 14899380318) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304224719085) (lf 756691608145297438)))) (node (node (node (node (lf 1335429) (lf 1144021518340046878) (lf 1335429) (lf 1335429)) (node (lf 1482805) (lf 9150593972437638709312) (lf 1482805) (lf 1482805)) (node (lf 16711753881) (lf 999913477223727184) (lf 16711753881) (lf 16711753881)) (lf 140204578824383)) (node (node (lf 783713206178758790) (lf 954870335869190202) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 139100906021037) (lf 103366106939440) (lf 139100906021037) (lf 139100906021037)) (node (lf 16443613413) (lf 130856782774366) (lf 16443613413) (lf 16443613413)) (lf 3162383)) (node (node (lf 999887088878010510) (lf 1026938375871692886) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 11953940565910645915652) (lf 8707754990291166740488) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 140203907735727) (lf 3162463)) (node (node (lf 15906250925) (lf 109962706092076) (lf 15906250925) (lf 15906250925)) (node (lf 12396716473473078771784) (lf 1153051256375214188) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 16712114357) (lf 13423370312))) (node (node (node (lf 1122437) (lf 837764098019508268) (lf 1122437) (lf 1122437)) (node (lf 974871) (lf 9372081019704308629600) (lf 974871) (lf 974871)) (node (lf 69825498701911) (lf 108863462883376) (lf 69825498701911) (lf 69825498701911)) (lf 70927023743041)) (node (node (lf 5838725143) (lf 963875882702389312) (lf 5838725143) (lf 5838725143)) (node (lf 4228341791) (lf 13289021510) (lf 4228341791) (lf 4228341791)) (lf 7449976939) (lf 3162411)) (node (node (lf 11611218083) (lf 1135030260728823904) (lf 11611218083) (lf 11611218083)) (node (lf 1035937878814244998) (lf 10738630796) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 70926084186161) (lf 3244397)) (node (node (lf 97318524477583) (lf 109964048269376) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698586323) (lf 8191246159524894654478) (lf 14698586323) (lf 14698586323)) (lf 1693423836756623476) (lf 16912572540))) (node (node (node (lf 10134610055) (lf 1008901983371526190) (lf 10134610055) (lf 10134610055)) (node (lf 1515577) (lf 135802974732358) (lf 1515577) (lf 1515577)) (node (lf 1144036915530088606) (lf 1062958376327938118) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 141304358969585)) (node (node (lf 153935386189832) (lf 963880284506996808) (lf 153935386189832) (lf 153935386189832)) (node (lf 11806492703664705568816) (lf 17181335680) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 68726792429613) (lf 3375425)) (node (node (lf 1026919682631024772) (lf 1135033563021803622) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 14027399305) (lf 129753110642796) (lf 14027399305) (lf 14027399305)) (lf 1085498367919390896) (lf 3424633)) (node (node (lf 62125695688749) (lf 131955757547606) (lf 62125695688749) (lf 62125695688749)) (node (lf 1761367) (lf 140748226986112) (lf 1761367) (lf 1761367)) (lf 17114816731) (lf 1008889888743620632))) (node (node (node (lf 900812294652502150) (lf 963869285632622644) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12953526425) (lf 98418103058480) (lf 12953526425) (lf 12953526425)) (node (lf 141302345375905) (lf 8191291226307494019142) (lf 141302345375905) (lf 141302345375905)) (lf 9482770506747171700928)) (node (node (lf 6789122479188201341064) (lf 1008922874092453972) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9445602264933595545776) (lf 87970863448072) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 9298240007368016167084) (lf 3293515)) (node (node (lf 1333096279248805926) (lf 117658348077086) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 14027432077) (lf 999907978323411014) (lf 14027432077) (lf 14027432077)) (lf 1859763) (lf 10604339230)) (node (node (lf 132504104607917) (lf 9298167911833444024360) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430150809) (lf 15973122158) (lf 14430150809) (lf 14430150809)) (lf 1153060609606975724) (lf 864777999202385950)))) (node (node (node (node (lf 1335431) (lf 900827139132686376) (lf 1335431) (lf 1335431)) (node (lf 103916265447573) (lf 9298239982621621616704) (lf 103916265447573) (lf 103916265447573)) (node (lf 1117010369560772760) (lf 15839002732) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 9445881521099733975230)) (node (node (lf 14161207443) (lf 1026927929907249210) (lf 14161207443) (lf 14161207443)) (node (lf 139100905971885) (lf 999895882286219312) (lf 139100905971885) (lf 139100905971885)) (node (lf 1892455) (lf 130857722298476) (lf 1892455) (lf 1892455)) (lf 3326223)) (node (node (lf 106113677910169) (lf 1135024763170685014) (lf 106113677910169) (lf 106113677910169)) (node (lf 8412634141899923931268) (lf 8707863076682223829000) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1080995317913796782) (lf 3440993)) (node (node (lf 12684992653) (lf 136350985551916) (lf 12684992653) (lf 12684992653)) (node (lf 1513271053890756680) (lf 891794099609845774) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 16443547861) (lf 14362894422))) (node (node (node (lf 13221601413) (lf 1035922481624170540) (lf 13221601413) (lf 13221601413)) (node (lf 1515687) (lf 9372081032898448162936) (lf 1515687) (lf 1515687)) (node (lf 12913288357932668993614) (lf 114361021104176) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 70926889590849)) (node (node (lf 14429659287) (lf 1026927930309902400) (lf 14429659287) (lf 14429659287)) (node (lf 8523341855) (lf 13960110160) (lf 8523341855) (lf 8523341855)) (lf 909419) (lf 3178801)) (node (node (lf 15369412771) (lf 1035953271707844708) (lf 15369412771) (lf 15369412771)) (node (lf 44535120453701) (lf 108861584408646) (lf 44535120453701) (lf 44535120453701)) (lf 141303419363565) (lf 3211631)) (node (node (lf 131403519221903) (lf 138551351017536) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698569875) (lf 122055320911886) (lf 14698569875) (lf 14698569875)) (lf 17249018101) (lf 711652313336627224))) (node (node (node (lf 13356032135) (lf 1035935128356700206) (lf 13356032135) (lf 13356032135)) (node (lf 8120639541) (lf 1146931) (lf 8120639541) (lf 8120639541)) (node (lf 70925010329681) (lf 15973449838) (lf 70925010329681) (lf 70925010329681)) (lf 141304358904001)) (node (node (lf 88520954929289) (lf 1035937874786959432) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115691323553) (lf 792710509358350344) (lf 106115691323553) (lf 106115691323553)) (lf 13429788193594314358828) (lf 3547567)) (node (node (lf 6912548903) (lf 1135039056821846128) (lf 6912548903) (lf 6912548903)) (node (lf 1679555) (lf 891809492638416944) (lf 1679555) (lf 1679555)) (lf 811091) (lf 3539321)) (node (node (lf 35737416605737) (lf 138553498501216) (lf 35737416605737) (lf 35737416605737)) (node (lf 12618104422856248573974) (lf 1071953478270435376) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 9372081034554964132026) (lf 1080947482781679640))) (node (node (node (lf 94567463469188) (lf 1026927929504596020) (lf 94567463469188) (lf 94567463469188)) (node (lf 16711622809) (lf 129754385776748) (lf 16711622809) (lf 16711622809)) (node (lf 7181475939) (lf 8707863110767084290118) (lf 7181475939) (lf 7181475939)) (lf 9482761497348356702400)) (node (node (lf 4228112399) (lf 1035944471856726100) (lf 4228112399) (lf 4228112399)) (node (lf 9445602263833815416992) (lf 10738532360) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 9298240007367613317292) (lf 3244369)) (node (node (lf 12416589993) (lf 138549069316126) (lf 12416589993) (lf 12416589993)) (node (lf 5436465223) (lf 999913475881549904) (lf 5436465223) (lf 5436465223)) (lf 8121131109) (lf 11543863340)) (node (node (lf 1080969475564880044) (lf 9298023798844391161900) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16711868617) (lf 891809493980594224) (lf 16711868617) (lf 16711868617)) (lf 1153060609204256956) (lf 954870333990141982))))) (node (node (node (node (node (lf 286727) (lf 1026927928028200990) (lf 286727) (lf 286727)) (node (lf 483379) (lf 9298276000423524368428) (lf 483379) (lf 483379)) (node (lf 15101239449) (lf 1071953479075741744) (lf 15101239449) (lf 15101239449)) (lf 115457138711701987074490430)) (node (node (lf 1216014782356905990) (lf 1135014320561684532) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1126004373065261234) (lf 1310771) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 59930162520133) (lf 8781713137456840015942) (lf 59930162520133) (lf 59930162520133)) (lf 3449251)) (node (node (lf 122606352326807) (lf 1117009268907638868) (lf 122606352326807) (lf 122606352326807)) (node (lf 1728707) (lf 8781442887394336833544) (lf 1728707) (lf 1728707)) (lf 69826438291503) (lf 3424599)) (node (node (lf 7181033507) (lf 123156577386536) (lf 7181033507) (lf 7181033507)) (node (lf 7449731143) (lf 14899314782) (lf 7449731143) (lf 7449731143)) (lf 8389566517) (lf 12080734260))) (node (node (node (lf 1335443) (lf 1080956278874701864) (lf 1335443) (lf 1335443)) (node (lf 9002857885867424759956) (lf 9150666034429723279432) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 137453853434066) (lf 7674728336952530599984) (lf 137453853434066) (lf 137453853434066)) (lf 70927023841393)) (node (node (lf 954862087250813074) (lf 1135009370007896122) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1135012671898681516) (lf 16577331248) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 131407143297191) (lf 3522841)) (node (node (lf 123156108132504) (lf 1026943873429831776) (lf 123156108132504) (lf 123156108132504)) (node (lf 98530627489893313900199942) (lf 8781713103371979554824) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 70926084202605) (lf 3539301)) (node (node (lf 1433647) (lf 136351119769646) (lf 1433647) (lf 1433647)) (node (lf 1080987069898653896) (lf 8191147080333092323342) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 974951) (lf 15436177510))) (node (node (node (lf 1006706695) (lf 837765197531136046) (lf 1006706695) (lf 1006706695)) (node (lf 1564839) (lf 891811141637423112) (lf 1564839) (lf 1564839)) (node (lf 140202833862815) (lf 129754184122416) (lf 140202833862815) (lf 140202833862815)) (lf 70926621089857)) (node (node (lf 14429642887) (lf 1135012668542779456) (lf 14429642887) (lf 14429642887)) (node (lf 12819325103) (lf 1062971569863491678) (lf 12819325103) (lf 12819325103)) (lf 16040943843) (lf 3506485)) (node (node (lf 15369412777) (lf 1135032463510175844) (lf 15369412777) (lf 15369412777)) (node (lf 110514274869385) (lf 96767761809456) (lf 110514274869385) (lf 110514274869385)) (lf 132507191877809) (lf 3482023)) (node (node (lf 1071953480082833550) (lf 136352864600136) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1531287650685304900) (lf 140747018862606) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 8523849851) (lf 837753102903230488))) (node (node (node (lf 92919001325703) (lf 1144009972192886830) (lf 92919001325703) (lf 92919001325703)) (node (lf 8120639529) (lf 129751768293484) (lf 8120639529) (lf 8120639529)) (node (lf 15101321377) (lf 114362363281476) (lf 15101321377) (lf 15101321377)) (lf 141304224686305)) (node (node (lf 10805780629) (lf 1117002671837872200) (lf 10805780629) (lf 10805780629)) (node (lf 106115557105825) (lf 9396355080) (lf 106115557105825) (lf 106115557105825)) (lf 132507057823949) (lf 3162439)) (node (node (lf 15503532199) (lf 1135043458626453624) (lf 15503532199) (lf 15503532199)) (node (lf 1925315) (lf 891820487754694724) (lf 1925315) (lf 1925315)) (lf 2007251) (lf 3359103)) (node (node (lf 106114751783085) (lf 139654083887216) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430036119) (lf 1062958373643583558) (lf 14430036119) (lf 14430036119)) (lf 141304224768237) (lf 1135014318682636312)))) (node (node (node (node (lf 1106053) (lf 1116979578335592478) (lf 1106053) (lf 1106053)) (node (lf 1532083) (lf 8265105214304626065460) (lf 1532083) (lf 1532083)) (node (lf 16711950537) (lf 13154648132) (lf 16711950537) (lf 16711950537)) (lf 141304358887615)) (node (node (lf 86871016292486) (lf 900822189384204346) (lf 86871016292486) (lf 86871016292486)) (node (lf 106115557187757) (lf 130852622024755) (lf 106115557187757) (lf 106115557187757)) (node (lf 130307497681093) (lf 130855843250256) (lf 130307497681093) (lf 130307497681093)) (lf 3178761)) (node (node (lf 122606218043535) (lf 1144030866671910996) (lf 122606218043535) (lf 122606218043535)) (node (lf 11953940565910847266882) (lf 107761266884616) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 140203907735787) (lf 3178845)) (node (node (lf 7315267629) (lf 139649252048936) (lf 7315267629) (lf 7315267629)) (node (lf 7449731087) (lf 15973056622) (lf 7449731087) (lf 7449731087)) (lf 16980582645) (lf 12886040640))) (node (node (node (lf 4630585349) (lf 1144006673658003496) (lf 4630585349) (lf 4630585349)) (node (lf 516135) (lf 9372026976508780085344) (lf 516135) (lf 516135)) (node (lf 1024085) (lf 8781532981377116962864) (lf 1024085) (lf 1024085)) (lf 70927023808609)) (node (node (lf 1237015) (lf 900827140743299136) (lf 1237015) (lf 1237015)) (node (lf 4362592287) (lf 1540275) (lf 4362592287) (lf 4362592287)) (lf 1108016365720617126) (lf 3424553)) (node (node (lf 123158188531864) (lf 1080987063388209219) (lf 123158188531864) (lf 123158188531864)) (node (lf 127007083520135) (lf 936826797214531598) (lf 127007083520135) (lf 127007083520135)) (lf 70926084202545) (lf 3457383)) (node (node (lf 3154436111) (lf 131953878499386) (lf 3154436111) (lf 3154436111)) (node (lf 131956429430984) (lf 12617629710) (lf 131956429430984) (lf 131956429430984)) (lf 2023655) (lf 16107724912))) (node (node (node (lf 10134560903) (lf 954858787842981934) (lf 10134560903) (lf 10134560903)) (node (lf 2023591) (lf 16577003528) (lf 2023591) (lf 2023591)) (node (lf 1008928926708973726) (lf 13154877508) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 141304359002361)) (node (node (lf 153935386189846) (lf 954873081494143048) (lf 153935386189846) (lf 153935386189846)) (node (lf 17114325151) (lf 16577822828) (lf 17114325151) (lf 17114325151)) (lf 68727060930661) (lf 3506487)) (node (node (lf 1026919682631073954) (lf 1080990367493259366) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 14027399365) (lf 114359947853904) (lf 14027399365) (lf 14027399365)) (lf 141303419117745) (lf 3252619)) (node (node (lf 1450033) (lf 131955623329876) (lf 1450033) (lf 1450033)) (node (lf 14295802005) (lf 122056529313886) (lf 14295802005) (lf 14295802005)) (lf 16980599003) (lf 954846693215076376))) (node (node (node (lf 900803497552822404) (lf 900818890849321012) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12416622745) (lf 12013649934) (lf 12416622745) (lf 12416622745)) (node (lf 17248821457) (lf 130855037943876) (lf 17248821457) (lf 17248821457)) (lf 141303956250817)) (node (node (lf 10805780617) (lf 1144024269602144328) (lf 10805780617) (lf 10805780617)) (node (lf 141300197695665) (lf 720654014831771656) (lf 141300197695665) (lf 141300197695665)) (lf 139104127590605) (lf 3195211)) (node (node (lf 1384489) (lf 1144052856904466556) (lf 1384489) (lf 1384489)) (node (lf 1053962173263921290) (lf 1062957273595084868) (lf 1053962173263921290) (lf 1053962173263921290)) (lf 2056419) (lf 3309953)) (node (node (lf 132504104607919) (lf 8265006128515753967656) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101255893) (lf 1071978767037874270) (lf 15101255893) (lf 15101255893)) (lf 141304224719037) (lf 774706006654812190)))) (node (node (node (node (lf 1597573) (lf 783718703467708456) (lf 1597573) (lf 1597573)) (node (lf 1387172460663054386) (lf 9298167925027583557696) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 1117015867253227720) (lf 13959954512) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 140203773386943)) (node (node (lf 1204243) (lf 963872584167505978) (lf 1204243) (lf 1204243)) (node (lf 106115557138605) (lf 135802303938608) (lf 106115557138605) (lf 106115557138605)) (node (lf 15906676933) (lf 140752387571806) (lf 15906676933) (lf 15906676933)) (lf 3211535)) (node (node (lf 999903581619609750) (lf 1080981567642140758) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 125908377247941) (lf 8781541966586139164680) (lf 125908377247941) (lf 125908377247941)) (lf 140203773485231) (lf 3211615)) (node (node (lf 103915728511117) (lf 116559775957036) (lf 103915728511117) (lf 103915728511117)) (node (lf 1513262256791076936) (lf 1153052355886841966) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16980549861) (lf 14228217940))) (node (node (node (lf 13221568645) (lf 864785695783780396) (lf 13221568645) (lf 13221568645)) (node (lf 93696104730989123072213014) (lf 9298276037806919712880) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332690001951) (lf 8707755012281399296048) (lf 53332690001951) (lf 53332690001951)) (lf 70927023611969)) (node (node (lf 10268893331) (lf 1008911878976176192) (lf 10268893331) (lf 10268893331)) (node (lf 8523341883) (lf 16577511494) (lf 8523341883) (lf 8523341883)) (lf 7315742819) (lf 3195179)) (node (node (lf 12148088995) (lf 1135030264486920288) (lf 12148088995) (lf 12148088995)) (node (lf 8486466154191170060422) (lf 96766956503088) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 62129722499121) (lf 3260781)) (node (node (lf 131403519221927) (lf 123158187999296) (lf 131403519221927) (lf 131403519221927)) (node (lf 14295916691) (lf 108861181181966) (lf 14295916691) (lf 14295916691)) (lf 13872528070710259515448) (lf 16913031292))) (node (node (node (lf 11208351879) (lf 1008913530592428078) (lf 11208351879) (lf 11208351879)) (node (lf 4362543157) (lf 135803645821008) (lf 4362543157) (lf 4362543157)) (node (lf 1843297) (lf 13960183888) (lf 1843297) (lf 1843297)) (lf 141304358969569)) (node (node (lf 88520954929301) (lf 1008916277022687304) (lf 88520954929301) (lf 88520954929301)) (node (lf 1441222253865320504) (lf 639588122027474952) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 13429788193594314408036) (lf 3408193)) (node (node (lf 1026919682631073924) (lf 1144040758518464614) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 936859236700815496) (lf 130852622270574) (lf 936859236700815496) (lf 936859236700815496)) (lf 1153054011731607728) (lf 3449251)) (node (node (lf 35737416622121) (lf 139652339056726) (lf 35737416622121) (lf 35737416622121)) (node (lf 12618104422856248672326) (lf 891809493175287856) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 17114816699) (lf 1008913529116033048))) (node (node (node (lf 900812294652502148) (lf 1008905281906409524) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16711688377) (lf 135801498402864) (lf 16711688377) (lf 16711688377)) (node (lf 1153045214564843680) (lf 114362497499206) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 9482770506747171569856)) (node (node (lf 483359) (lf 1008922877850550356) (lf 483359) (lf 483359)) (node (lf 9445602264933595545760) (lf 792714907404861448) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 8855504637150434525356) (lf 3342667)) (node (node (lf 10920724719606218145800) (lf 123155906297886) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 15906480325) (lf 13288702022) (lf 15906480325) (lf 15906480325)) (lf 9224480056518695862450) (lf 13087522846)) (node (node (lf 132504104607913) (lf 9298275998224501112872) (lf 132504104607913) (lf 132504104607913)) (node (lf 15101255881) (lf 17181081728) (lf 15101255881) (lf 15101255881)) (lf 9445872513900345131196) (lf 900806796221415454)))) (node (node (node (node (lf 1597575) (lf 954870334661230632) (lf 1597575) (lf 1597575)) (node (lf 12416622741) (lf 9372026958916594040896) (lf 12416622741) (lf 12416622741)) (node (lf 1117015867253129368) (lf 15973220462) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 9445881518900173848766)) (node (node (lf 945853788350218387) (lf 1035930178205564986) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 864795044787683500) (lf 1112511165563125808) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 13208400242012121219110) (lf 140753327095916) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3375385)) (node (node (lf 123705863954585) (lf 1135024766928781398) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412670170696942895236) (lf 8781650052977196253192) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1144046262788374702) (lf 3514795)) (node (node (lf 15906349229) (lf 138550008840236) (lf 15906349229) (lf 15906349229)) (node (lf 123709085556937) (lf 9933275150) (lf 123709085556937) (lf 123709085556937)) (lf 16443416757) (lf 15033524320))) (node (node (node (lf 1220741) (lf 1080958477897957420) (lf 1220741) (lf 1220741)) (node (lf 1515671) (lf 98415687041032) (lf 1515671) (lf 1515671)) (node (lf 12913153249393488019486) (lf 8781587024572645507120) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 70926889525345)) (node (node (lf 10671546515) (lf 1035933476740448320) (lf 10671546515) (lf 10671546515)) (node (lf 12953575611) (lf 16577593424) (lf 12953575611) (lf 12953575611)) (lf 1007723) (lf 3211569)) (node (node (lf 12148121769) (lf 1080989264223535204) (lf 12148121769) (lf 12148121769)) (node (lf 40136939708425) (lf 114359142547536) (lf 40136939708425) (lf 40136939708425)) (lf 132507192107217) (lf 3260783)) (node (node (lf 131403384938639) (lf 139650862661696) (lf 131403384938639) (lf 131403384938639)) (node (lf 8043744303020015894674) (lf 8781650056275731136526) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16712114361) (lf 756688309610414104))) (node (node (node (lf 1122313) (lf 1080959577409585198) (lf 1122313) (lf 1122313)) (node (lf 4362543145) (lf 1466508) (lf 4362543145) (lf 4362543145)) (node (lf 8657838161) (lf 17181409408) (lf 8657838161) (lf 8657838161)) (lf 141304358772929)) (node (node (lf 10805780631) (lf 1035937878545055816) (lf 10805780631) (lf 10805780631)) (node (lf 141300197744817) (lf 882782501905924104) (lf 141300197744817) (lf 141300197744817)) (lf 132507057873125) (lf 3178821)) (node (node (lf 6912598055) (lf 1135039060579942512) (lf 6912598055) (lf 6912598055)) (node (lf 1794253) (lf 936845488912203824) (lf 1794253) (lf 1794253)) (lf 111830139851395718072385586) (lf 3187075)) (node (node (lf 62125695672361) (lf 139653010145376) (lf 62125695672361) (lf 62125695672361)) (node (lf 14967038163) (lf 1153018271563251760) (lf 14967038163) (lf 14967038163)) (lf 2072701) (lf 1080971123154092056))) (node (node (node (lf 112159649513604) (lf 1035926879670681652) (lf 112159649513604) (lf 112159649513604)) (node (lf 9150449853405299277976) (lf 96767761080368) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15504023779) (lf 8781650087062056714310) (lf 15504023779) (lf 15504023779)) (lf 3162371)) (node (node (lf 6375596047) (lf 1035944475614822484) (lf 6375596047) (lf 6375596047)) (node (lf 565315) (lf 7674638242969750470664) (lf 565315) (lf 565315)) (lf 1957999) (lf 3293521)) (node (node (lf 11879653513) (lf 139648580960286) (lf 11879653513) (lf 11879653513)) (node (lf 6376005711) (lf 13959790672) (lf 6376005711) (lf 6376005711)) (lf 8121131093) (lf 13087637548)) (node (node (lf 1080969475564880040) (lf 9371810775139363586092) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14430052505) (lf 936845490254381104) (lf 14430052505) (lf 14430052505)) (lf 2089087) (lf 963857191004717086))))) (node (node (node (node (node (lf 548871) (lf 1035914785042776094) (lf 548871) (lf 548871)) (node (lf 417827) (lf 9372062976718496792620) (lf 417827) (lf 417827)) (node (lf 16711852233) (lf 107764757299268) (lf 16711852233) (lf 16711852233)) (lf 141304358985967)) (node (node (lf 1216014783430647814) (lf 1144013270727770164) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 137451571470514) (lf 1466528) (lf 137451571470514) (lf 137451571470514)) (node (lf 64328745918533) (lf 122059750096976) (lf 64328745918533) (lf 64328745918533)) (lf 3514795)) (node (node (lf 105014166282383) (lf 1135023663659057236) (lf 105014166282383) (lf 105014166282383)) (node (lf 1859779) (lf 891816089439748104) (lf 1859779) (lf 1859779)) (lf 110621361578709332567834702) (lf 3473751)) (node (node (lf 1342130966160048162) (lf 131952670539816) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 5302181903) (lf 1062971567246245982) (lf 5302181903) (lf 5302181903)) (lf 7852564565) (lf 13087703092))) (node (node (node (lf 1597587) (lf 1080971124227833896) (lf 1597587) (lf 1597587)) (node (lf 466983) (lf 9372026963314640552008) (lf 466983) (lf 466983)) (node (lf 8389402709) (lf 8191237171017337569328) (lf 8389402709) (lf 8389402709)) (lf 70927023841377)) (node (node (lf 7822230218758660702340) (lf 1144016569262653498) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564735) (lf 1062947930162167856) (lf 1564735) (lf 1564735)) (lf 1108016365720846534) (lf 3359007)) (node (node (lf 1008911880453079192) (lf 1035951068926492768) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 98531217785703672605851654) (lf 81373391061006) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 62129856946257) (lf 3359079)) (node (node (lf 3288719375) (lf 139649654702126) (lf 3288719375) (lf 3288719375)) (node (lf 123159329734856) (lf 96766553096206) (lf 123159329734856) (lf 123159329734856)) (lf 974935) (lf 15436636262))) (node (node (node (lf 4764803079) (lf 864786795295408174) (lf 4764803079) (lf 4764803079)) (node (lf 1564823) (lf 1112497968739041288) (lf 1564823) (lf 1564823)) (node (lf 140202699612319) (lf 130853695766576) (lf 140202699612319) (lf 140202699612319)) (lf 70926620958785)) (node (node (lf 7895918115861830975622) (lf 1135014321366990912) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 17114325179) (lf 1112518865231642718) (lf 17114325179) (lf 17114325179)) (lf 16846282987) (lf 3522869)) (node (node (lf 15369314437) (lf 1144039659006836836) (lf 15369314437) (lf 15369314437)) (node (lf 14027399367) (lf 12617777292) (lf 14027399367) (lf 14027399367)) (lf 141303419347153) (lf 3391859)) (node (node (lf 1071961176731410574) (lf 138551887888456) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14295916741) (lf 96767761874992) (lf 14295916741) (lf 14295916741)) (lf 8523833403) (lf 864774700667502616))) (node (node (node (lf 110512261111943) (lf 1144021519413788718) (lf 110512261111943) (lf 110512261111943)) (node (lf 8120639513) (lf 135805524869228) (lf 8120639513) (lf 8120639513)) (node (lf 141302345490641) (lf 8707800059272789360708) (lf 141302345490641) (lf 141302345490641)) (lf 141304224686273)) (node (node (lf 10268876937) (lf 1135017066589290568) (lf 10268876937) (lf 10268876937)) (node (lf 141300197728433) (lf 1062926487001071624) (lf 141300197728433) (lf 141300197728433)) (lf 132507057823917) (lf 3211591)) (node (node (lf 15503515811) (lf 1144050654123114616) (lf 15503515811) (lf 15503515811)) (node (lf 1925339) (lf 936856484028481604) (lf 1925339) (lf 1925339)) (lf 2007219) (lf 3383707)) (node (node (lf 132503030849709) (lf 138555109113976) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609976631495) (lf 999913476418420816) (lf 122609976631495) (lf 122609976631495)) (lf 141304224768189) (lf 1143997877564981272)))) (node (node (node (node (lf 1138821) (lf 1134993976845107230) (lf 1138821) (lf 1138821)) (node (lf 1466531) (lf 8855337980866691924032) (lf 1466531) (lf 1466531)) (node (lf 15101141145) (lf 1062957274937262148) (lf 15101141145) (lf 15101141145)) (lf 141304358756543)) (node (node (lf 95667109314694) (lf 900827140340645946) (lf 95667109314694) (lf 95667109314694)) (node (lf 139101174472891) (lf 130853897502830) (lf 139101174472891) (lf 139101174472891)) (node (lf 15906676963) (lf 140751448047696) (lf 15906676963) (lf 15906676963)) (lf 3227913)) (node (node (lf 122608365592719) (lf 1008923973604081750) (lf 122608365592719) (lf 122608365592719)) (node (lf 11953868501719538221060) (lf 8191246156226359771144) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 140203907735783) (lf 3195229)) (node (node (lf 12685025453) (lf 95669054717996) (lf 12685025453) (lf 12685025453)) (node (lf 1712209) (lf 17181016192) (lf 1712209) (lf 1712209)) (lf 16712114405) (lf 13087801408))) (node (node (node (lf 9463472261) (lf 1144021519011135528) (lf 9463472261) (lf 9463472261)) (node (lf 516119) (lf 9298276029010826690656) (lf 516119) (lf 516119)) (node (lf 191323345518676) (lf 7674737344151785357360) (lf 191323345518676) (lf 191323345518676)) (lf 70927023808577)) (node (node (lf 2080579607) (lf 954868683447631936) (lf 2080579607) (lf 2080579607)) (node (lf 8523358271) (lf 13154803780) (lf 8523358271) (lf 8523358271)) (lf 9076870067985174806694) (lf 3457321)) (node (node (lf 1368227) (lf 1080987068958376032) (lf 1368227) (lf 1368227)) (node (lf 1035945575462789314) (lf 999877191997833230) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 62129856716849) (lf 3178861)) (node (node (lf 4228243471) (lf 136351925076026) (lf 4228243471) (lf 4228243471)) (node (lf 5839167571) (lf 107761669537806) (lf 5839167571) (lf 5839167571)) (lf 2023639) (lf 16644137080))) (node (node (node (lf 11208302727) (lf 954870335063883822) (lf 11208302727) (lf 11208302727)) (node (lf 2023575) (lf 107764153155652) (lf 2023575) (lf 2023575)) (node (lf 1144037465621479582) (lf 1153029269363884100) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 141304359002337)) (node (node (lf 1261038683667218440) (lf 954873085252239432) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1581121) (lf 15973376110) (lf 1581121) (lf 1581121)) (lf 62129722662957) (lf 3522871)) (node (node (lf 1026915284316078212) (lf 1117019160754192486) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 114912455598217) (lf 122056529248350) (lf 114912455598217) (lf 114912455598217)) (lf 1153054011731837136) (lf 3375481)) (node (node (lf 26941189365801) (lf 138552693194836) (lf 26941189365801) (lf 26941189365801)) (node (lf 16443416725) (lf 1310868) (lf 16443416725) (lf 16443416725)) (lf 16980598971) (lf 954870333587488792))) (node (node (node (lf 900812293645844612) (lf 900827139937992756) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16711622837) (lf 16577052686) (lf 16711622837) (lf 16711622837)) (node (lf 15101206689) (lf 140750642741316) (lf 15101206689) (lf 15101206689)) (lf 141303419248833)) (node (node (lf 12416458905) (lf 963886877818667092) (lf 12416458905) (lf 12416458905)) (node (lf 141300197695649) (lf 8190993954647226564616) (lf 141300197695649) (lf 141300197695649)) (lf 139104127590573) (lf 3244363)) (node (node (lf 26940786663433) (lf 94568200896536) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027432133) (lf 1153029266142658628) (lf 14027432133) (lf 14027432133)) (lf 2056403) (lf 10201686040)) (node (node (lf 106114751766697) (lf 9150449844055423057960) (lf 106114751766697) (lf 106114751766697)) (node (lf 14430150857) (lf 1153043560330690654) (lf 14430150857) (lf 14430150857)) (lf 141304224653501) (lf 783713205909569566)))) (node (node (node (node (lf 1138823) (lf 837761898996252712) (lf 1138823) (lf 1138823)) (node (lf 1387172460663054386) (lf 9371954901322555981888) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 1008923978503880856) (lf 14899478622) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 9445881521099734106334)) (node (node (lf 10134659219) (lf 1008908580441292858) (lf 10134659219) (lf 10134659219)) (node (lf 139101174472885) (lf 999895880608145456) (lf 139101174472885) (lf 139101174472885)) (node (lf 16443547845) (lf 8781713150650979549278) (lf 16443547845) (lf 16443547845)) (lf 3244303)) (node (node (lf 999903581619609742) (lf 1080981571400237142) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8412670172896167502018) (lf 114358336749576) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 140203773452463) (lf 3277151)) (node (node (lf 130304812916909) (lf 123156845821996) (lf 130304812916909) (lf 130304812916909)) (node (lf 1513271052884099144) (lf 87970863497230) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 16980549845) (lf 14228676692))) (node (node (node (lf 10000375941) (lf 1008900883859898412) (lf 10000375941) (lf 10000375941)) (node (lf 1515699) (lf 9372063014101892137072) (lf 1515699) (lf 1515699)) (node (lf 69825498701855) (lf 8781541988576371720240) (lf 69825498701855) (lf 69825498701855)) (lf 70926889590897)) (node (node (lf 10671562903) (lf 1008913531800387648) (lf 10671562903) (lf 10671562903)) (node (lf 4228243487) (lf 1062958375723958342) (lf 4228243487) (lf 4228243487)) (lf 8255283307) (lf 3309867)) (node (node (lf 15369314467) (lf 1144037459983581280) (lf 15369314467) (lf 15369314467)) (node (lf 1035945575395639430) (lf 12617678988) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 70926083956785) (lf 3309933)) (node (node (lf 105015240155279) (lf 131954281152576) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698602707) (lf 8781541969884674048014) (lf 14698602707) (lf 14698602707)) (lf 1693419988264583224) (lf 17046790270))) (node (node (node (lf 13355835527) (lf 1026927929101942830) (lf 13355835527) (lf 13355835527)) (node (lf 3825639465) (lf 122055186694195) (lf 3825639465) (lf 3825639465)) (node (lf 6510338129) (lf 14899707998) (lf 6510338129) (lf 6510338129)) (lf 141304358969537)) (node (node (lf 84122774184073) (lf 1008916280780783688) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115691421857) (lf 81373256810504) (lf 106115691421857) (lf 106115691421857)) (lf 13429734148749317144620) (lf 3440961)) (node (node (lf 1368103) (lf 1144040762276560998) (lf 1368103) (lf 1368103)) (node (lf 876623) (lf 140748226920576) (lf 876623) (lf 876623)) (lf 1153054011597390000) (lf 3473785)) (node (node (lf 62125695688745) (lf 131956428636256) (lf 62125695688745) (lf 62125695688745)) (node (lf 12618104422856248672278) (lf 11812372528) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16846250171) (lf 1026927927625547800))) (node (node (node (lf 1155211) (lf 1008913530995081268) (lf 1155211) (lf 1155211)) (node (lf 12416524441) (lf 107764153221188) (lf 12416524441) (lf 12416524441)) (node (lf 1859683) (lf 8781587036667273412678) (lf 1859683) (lf 1859683)) (lf 9482770506746634698944)) (node (node (lf 1302559) (lf 1026937272601968724) (lf 1302559) (lf 1302559)) (node (lf 9445602264933595480224) (lf 999880490264281096) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 9298240007368015970476) (lf 3178833)) (node (node (lf 11879653543) (lf 131951999451166) (lf 11879653543) (lf 11879653543)) (node (lf 13758931085) (lf 1062958373106712646) (lf 13758931085) (lf 13758931085)) (lf 2007157) (lf 11275427880)) (node (node (lf 8855301943827497320616) (lf 9372080988917983051816) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16711950551) (lf 1071986463619268716) (lf 16711950551) (lf 16711950551)) (lf 1153060609606975676) (lf 900827138461597726)))) (node (node (node (node (lf 1204363) (lf 1008898684836642856) (lf 1204363) (lf 1204363)) (node (lf 12685058197) (lf 9298276011418640646208) (lf 12685058197) (lf 12685058197)) (node (lf 1117015867118911640) (lf 17181180032) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 9408965512754617893054)) (node (node (lf 117110136316053) (lf 1080966174479351866) (lf 117110136316053) (lf 117110136316053)) (node (lf 9298023808194401697964) (lf 11811577904) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 13208400238163494748198) (lf 3408153)) (node (node (lf 123708011454623) (lf 1144031962425442390) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670172895966150788) (lf 129751499767816) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1144046262788341934) (lf 3375461)) (node (node (lf 15906218125) (lf 139649520484396) (lf 15906218125) (lf 15906218125)) (node (lf 132505178579145) (lf 792721504877281294) (lf 132505178579145) (lf 132505178579145)) (lf 9298276040562678857908) (lf 15033983072))) (node (node (node (lf 13221666949) (lf 1144008872681259052) (lf 13221666949) (lf 13221666949)) (node (lf 2023609) (lf 806222407751811080) (lf 2023609) (lf 2023609)) (node (lf 12913288357932668928030) (lf 122057602613296) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 70926889525313)) (node (node (lf 14429642899) (lf 1080969473014235200) (lf 14429642899) (lf 14429642899)) (node (lf 12953575599) (lf 1071971072536854608) (lf 12953575599) (lf 12953575599)) (lf 16040960235) (lf 3375413)) (node (node (lf 11611218053) (lf 1080989267981631588) (lf 11611218053) (lf 11611218053)) (node (lf 44535120453641) (lf 1212556) (lf 44535120453641) (lf 44535120453641)) (lf 132507192107185) (lf 3285391)) (node (node (lf 131404458745999) (lf 123158724870216) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 9445732842930482954254) (lf 1744981) (lf 1744981)) (lf 17249018041) (lf 783709907374686232))) (node (node (node (lf 40134926082057) (lf 1080971124630487086) (lf 40134926082057) (lf 40134926082057)) (node (lf 4362543129) (lf 1146999) (lf 4362543129) (lf 4362543129)) (node (lf 1585337444088922192) (lf 108864805060676) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 141304224751857)) (node (node (lf 10268893321) (lf 1080973871060746312) (lf 10268893321) (lf 10268893321)) (node (lf 141300197744801) (lf 891789701160681480) (lf 141300197744801) (lf 141300197744801)) (lf 139104396091627) (lf 3195205)) (node (node (lf 11342766243) (lf 1144046256076603504) (lf 11342766243) (lf 11342766243)) (node (lf 1925325) (lf 11812306992) (lf 1925325) (lf 1925325)) (lf 2023669) (lf 3219847)) (node (node (lf 62126769446957) (lf 138553766936676) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430134471) (lf 107764757200964) (lf 14430134471) (lf 14430134471)) (lf 8658067565) (lf 1116976279800709144))) (node (node (node (lf 918828891447050372) (lf 1080962875944468532) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 138001528627387) (lf 107764153319492) (lf 138001528627387) (lf 138001528627387)) (node (lf 15504007331) (lf 129755660517446) (lf 15504007331) (lf 15504007331)) (lf 3318163)) (node (node (lf 52228882882575) (lf 1080980468130512980) (lf 52228882882575) (lf 52228882882575)) (node (lf 581699) (lf 8191147077034557440008) (lf 581699) (lf 581699)) (lf 69826572574823) (lf 3342673)) (node (node (lf 12416524425) (lf 94569274638376) (lf 12416524425) (lf 12416524425)) (node (lf 7449747535) (lf 1062963870664851536) (lf 7449747535) (lf 7449747535)) (lf 8121131061) (lf 11678081070)) (node (node (lf 1080969475564863656) (lf 8855446056262632734764) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 16711868569) (lf 999895885037682736) (lf 16711868569) (lf 16711868569)) (lf 70927023726687) (lf 1008893187278503966))))) (node (node (node (node (node (lf 548899) (lf 1080950781316562974) (lf 548899) (lf 548899)) (node (lf 417811) (lf 9372080991117006307372) (lf 417811) (lf 417811)) (node (lf 14295834777) (lf 1540256) (lf 14295834777) (lf 14295834777)) (lf 141304358985951)) (node (node (lf 1216014783430770703) (lf 1144021519816441908) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 137451705688242) (lf 1310839) (lf 137451705688242) (lf 137451705688242)) (node (lf 1603345246266892386) (lf 8781650092559614853200) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3547567)) (node (node (lf 122606352326799) (lf 1135023667417153620) (lf 122606352326799) (lf 122606352326799)) (node (lf 1613893) (lf 12617580552) (lf 1613893) (lf 1613893)) (lf 110620845065368920025317422) (lf 3490135)) (node (node (lf 1342130966965370924) (lf 136350717116456) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 7449862223) (lf 1153043559793819742) (lf 7449862223) (lf 7449862223)) (lf 7852564533) (lf 12483387450))) (node (node (node (lf 1597603) (lf 1134999474403246120) (lf 1597603) (lf 1597603)) (node (lf 466967) (lf 8855464092651374805076) (lf 466967) (lf 466967)) (node (lf 794709) (lf 107763951239216) (lf 794709) (lf 794709)) (lf 70927023841345)) (node (node (lf 954862087049461892) (lf 1144021520219095098) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362592315) (lf 1112518862144634928) (lf 4362592315) (lf 4362592315)) (lf 1108016365720846502) (lf 3375401)) (node (node (lf 123158188531870) (lf 1035951072684589152) (lf 123158188531870) (lf 123158188531870)) (node (lf 98531217821735768159698950) (lf 87970460827662) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 62129856946225) (lf 3408231)) (node (node (lf 7449485359) (lf 131953475846196) (lf 7449485359) (lf 7449485359)) (node (lf 131955422757064) (lf 8707655914397899292686) (lf 131955422757064) (lf 131955422757064)) (lf 2040055) (lf 16107266160))) (node (node (node (lf 4764852231) (lf 900815592314437678) (lf 4764852231) (lf 4764852231)) (node (lf 2023615) (lf 1112503466297262088) (lf 2023615) (lf 2023615)) (node (lf 140202699579551) (lf 140749300564016) (lf 140202699579551) (lf 140202699579551)) (lf 70926084087873)) (node (node (lf 1253401) (lf 1144019867797536832) (lf 1253401) (lf 1253401)) (node (lf 12819226783) (lf 1153057309192093790) (lf 12819226783) (lf 12819226783)) (lf 1941613) (lf 3359031)) (node (node (lf 15369412741) (lf 1144039662764933220) (lf 15369412741) (lf 15369412741)) (node (lf 114912455614601) (lf 107762878087236) (lf 114912455614601) (lf 114912455614601)) (lf 141303419347121) (lf 3473779)) (node (node (lf 8781505959783715618958) (lf 139651399532616) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916693) (lf 12617777300) (lf 14295916693) (lf 14295916693)) (lf 17114833147) (lf 900803497686532120))) (node (node (node (lf 110512261243017) (lf 837768496066019380) (lf 110512261243017) (lf 110512261243017)) (node (lf 12953526453) (lf 140754065391744) (lf 12953526453) (lf 12953526453)) (node (lf 123710025113761) (lf 122058944790596) (lf 123710025113761) (lf 123710025113761)) (lf 141304224555201)) (node (node (lf 12416393365) (lf 1135017070347386952) (lf 12416393365) (lf 12416393365)) (node (lf 141300197728417) (lf 1152998479548645384) (lf 141300197728417) (lf 141300197728417)) (lf 139104396091597) (lf 3227975)) (node (node (lf 15503581351) (lf 1144050657881211000) (lf 15503581351) (lf 15503581351)) (node (lf 1794187) (lf 999906878811783236) (lf 1794187) (lf 1794187)) (lf 2056439) (lf 3408255)) (node (node (lf 106114751783081) (lf 139654620758136) (lf 106114751783081) (lf 106114751783081)) (node (lf 118211661586583) (lf 13959856208) (lf 118211661586583) (lf 118211661586583)) (lf 139105067180221) (lf 1144021517937393688)))) (node (node (node (node (lf 1204357) (lf 1144001176099864606) (lf 1204357) (lf 1204357)) (node (lf 1466515) (lf 8855446067257749012544) (lf 1466515) (lf 1466515)) (node (lf 16711950489) (lf 13288865862) (lf 16711950489) (lf 16711950489)) (lf 140204578824415)) (node (node (lf 95668115988618) (lf 954865384912748602) (lf 95668115988618) (lf 95668115988618)) (node (lf 139100906021045) (lf 140754065555584) (lf 139100906021045) (lf 139100906021045)) (node (lf 15369789637) (lf 129757271130206) (lf 15369789637) (lf 15369789637)) (lf 3326217)) (node (node (lf 855771900802154638) (lf 1008923977362178134) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 11953940559313576148996) (lf 108860778528776) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 132507192058031) (lf 3277149)) (node (node (lf 11879686285) (lf 105564659515436) (lf 11879686285) (lf 11879686285)) (node (lf 62128917192777) (lf 1071986463082397804) (lf 62128917192777) (lf 62128917192777)) (lf 16712114389) (lf 13422911560))) (node (node (node (lf 10000343173) (lf 783720902490964012) (lf 10000343173) (lf 10000343173)) (node (lf 319511) (lf 9372063005305799114848) (lf 319511) (lf 319511)) (node (lf 1826911) (lf 8191246178216592326704) (lf 1826911) (lf 1826911)) (lf 70927023743073)) (node (node (lf 5838675991) (lf 954870336271843392) (lf 5838675991) (lf 5838675991)) (node (lf 4228341807) (lf 1112503470458011718) (lf 4228341807) (lf 4228341807)) (lf 1925227) (lf 3506473)) (node (node (lf 1859747) (lf 1117015862219309152) (lf 1859747) (lf 1859747)) (node (lf 963880284776317062) (lf 9530605582) (lf 963880284776317062) (lf 963880284776317062)) (lf 70926084186193) (lf 3195245)) (node (node (lf 7449468943) (lf 138550948364346) (lf 7449468943) (lf 7449468943)) (node (lf 14430150867) (lf 8781532962685419290638) (lf 14430150867) (lf 14430150867)) (lf 2039929) (lf 16644595832))) (node (node (node (lf 13355786375) (lf 963865987097739310) (lf 13355786375) (lf 13355786375)) (node (lf 9076653869361316282518) (lf 135802840514628) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1144037465621446814) (lf 13289095238) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 141304359002305)) (node (node (lf 1261038683667218440) (lf 963880280748900424) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1441187619047669808) (lf 16577839214) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 68727060930605) (lf 3350935)) (node (node (lf 1026919682362589316) (lf 1135033559263707238) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 13490495625) (lf 1310860) (lf 13490495625) (lf 13490495625)) (lf 1153054011731837104) (lf 3408249)) (node (node (lf 35737416622125) (lf 123159664394326) (lf 35737416622125) (lf 35737416622125)) (node (lf 1098995421161226388) (lf 129753110708332) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17114816747) (lf 963853892469833752))) (node (node (node (lf 7379454317793297612932) (lf 954862086377865268) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12953526441) (lf 12013797524) (lf 12953526441) (lf 12953526441)) (node (lf 17248821409) (lf 8781713136357328388164) (lf 17248821409) (lf 17248821409)) (lf 9482770506747171700960)) (node (node (lf 12416393353) (lf 963886881576763476) (lf 12416393353) (lf 12416393353)) (node (lf 141300197630113) (lf 78074452492296) (lf 141300197630113) (lf 141300197630113)) (lf 9298240007368016167116) (lf 3260747)) (node (node (lf 31339370061833) (lf 131951596797976) (lf 31339370061833) (lf 31339370061833)) (node (lf 15906513101) (lf 936857583540109382) (lf 15906513101) (lf 15906513101)) (lf 2056371) (lf 13087473688)) (node (node (lf 132503030833321) (lf 9371810772940340330536) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711868629) (lf 15838904428) (lf 16711868629) (lf 16711868629)) (lf 139104664527037) (lf 810734803673841694)))) (node (node (node (node (lf 1204359) (lf 864783496760524840) (lf 1204359) (lf 1204359)) (node (lf 12685090997) (lf 9150666030031676768320) (lf 12685090997) (lf 12685090997)) (node (lf 1117015867253227672) (lf 1153043561135997022) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 9445881521099734106302)) (node (node (lf 14161191059) (lf 1026922978950807610) (lf 14161191059) (lf 14161191059)) (node (lf 139101174472877) (lf 999897535378866224) (lf 139101174472877) (lf 139101174472877)) (node (lf 1099008066820260036) (lf 9445795937305731367006) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3293455)) (node (node (lf 999903581552427150) (lf 1117010364661170262) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 7822338331541218279556) (lf 122054918258696) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1144046262788374758) (lf 3318163)) (node (node (lf 130304007577741) (lf 131952938975276) (lf 130304007577741) (lf 130304007577741)) (node (lf 1513271053890756686) (lf 103364026286094) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16980549813) (lf 14362435670))) (node (node (node (lf 1155205) (lf 1026915282369413164) (lf 1155205) (lf 1155205)) (node (lf 1564857) (lf 9372081028500401651824) (lf 1564857) (lf 1564857)) (node (lf 69825364418591) (lf 8191291214212866113584) (lf 69825364418591) (lf 69825364418591)) (lf 70926889590881)) (node (node (lf 10268893319) (lf 1026926277485690944) (lf 10268893319) (lf 10268893319)) (node (lf 8523341871) (lf 1112518863621029958) (lf 8523341871) (lf 8523341871)) (lf 893035) (lf 3326251)) (node (node (lf 15369347235) (lf 1144037463741677664) (lf 15369347235) (lf 15369347235)) (node (lf 1646665) (lf 107762072780868) (lf 1646665) (lf 1646665)) (lf 13577380161132323242032) (lf 3162479)) (node (node (lf 131404458762415) (lf 136352327729216) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134419) (lf 114358739402766) (lf 14430134419) (lf 14430134419)) (lf 1693423836756623416) (lf 17047249022))) (node (node (node (lf 13355901063) (lf 1035923581135798318) (lf 13355901063) (lf 13355901063)) (node (lf 3825639449) (lf 122055186899038) (lf 3825639449) (lf 3825639449)) (node (lf 8657838175) (lf 15839232108) (lf 8657838175) (lf 8657838175)) (lf 141304358904033)) (node (node (lf 10268893333) (lf 1026930679290298440) (lf 10268893333) (lf 10268893333)) (node (lf 141300197744829) (lf 87970326577160) (lf 141300197744829) (lf 141300197744829)) (lf 13429788193594314407980) (lf 3522881)) (node (node (lf 3154452519) (lf 1117024658312331376) (lf 3154452519) (lf 3154452519)) (node (lf 181426532761666) (lf 882802293383659568) (lf 181426532761666) (lf 181426532761666)) (lf 958547) (lf 3506553)) (node (node (lf 62126769446959) (lf 136354475212896) (lf 62126769446959) (lf 62126769446959)) (node (lf 12618104419007622332438) (lf 1062946279015678000) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16846119099) (lf 1035911486507892760))) (node (node (node (lf 1171595) (lf 1026919680415924276) (lf 1171595) (lf 1171595)) (node (lf 16711622825) (lf 1212535) (lf 16711622825) (lf 16711622825)) (node (lf 6913040483) (lf 122059079008326) (lf 6913040483) (lf 6913040483)) (lf 9482770504547611443392)) (node (node (lf 2080563215) (lf 1026937276360065108) (lf 2080563215) (lf 2080563215)) (node (lf 9445602264933327044768) (lf 9933225992) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 9298226494919463764140) (lf 3211601)) (node (node (lf 11342766217) (lf 136350046027806) (lf 11342766217) (lf 11342766217)) (node (lf 15906480269) (lf 1153030365654286406) (lf 15906480269) (lf 15906480269)) (lf 8389599349) (lf 13087604776)) (node (node (lf 1080961229026328744) (lf 9150449846254446313516) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 15101255833) (lf 882802294725836848) (lf 15101255833) (lf 15101255833)) (lf 1153060609606910140) (lf 954849991749959710)))) (node (node (node (node (lf 1335435) (lf 1026927928699289640) (lf 1335435) (lf 1335435)) (node (lf 16443220149) (lf 9372062987713613070400) (lf 16443220149) (lf 16443220149)) (node (lf 14967070931) (lf 12617908272) (lf 14967070931) (lf 14967070931)) (lf 2105473)) (node (node (lf 810731505810817156) (lf 1080971125435793466) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1135012671898730668) (lf 12013928496) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 13208400242012120989734) (lf 3424537)) (node (node (lf 123708011454617) (lf 1144031966183538774) (lf 123708011454617) (lf 123708011454617)) (node (lf 1630279) (lf 130851011411976) (lf 1630279) (lf 1630279)) (lf 1144045712696983726) (lf 3391845)) (node (node (lf 130304812884109) (lf 123156980039726) (lf 130304812884109) (lf 130304812884109)) (node (lf 132506252353741) (lf 10738581518) (lf 132506252353741) (lf 132506252353741)) (lf 991351) (lf 15301959780))) (node (node (node (lf 1613957) (lf 810743599766863918) (lf 1613957) (lf 1613957)) (node (lf 1564851) (lf 1112467182413004808) (lf 1564851) (lf 1564851)) (node (lf 140202833862875) (lf 8707863098672456384560) (lf 140202833862875) (lf 140202833862875)) (lf 70926889394241)) (node (node (lf 10671546503) (lf 1080971125838446656) (lf 10671546503) (lf 10671546503)) (node (lf 12953575583) (lf 14899634270) (lf 12953575583) (lf 12953575583)) (lf 15906726115) (lf 3391797)) (node (node (lf 15369347241) (lf 1117018061242564708) (lf 15369347241) (lf 15369347241)) (node (lf 44535120437257) (lf 129752305336428) (lf 44535120437257) (lf 44535120437257)) (lf 141303419363537) (lf 3309935)) (node (node (lf 855780697969049742) (lf 126457259802696) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5704933445) (lf 129751902421006) (lf 5704933445) (lf 5704933445)) (lf 1153058410315284664) (lf 878297595049787416))) (node (node (node (lf 9740205143286557491204) (lf 1116988374428614702) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8120705081) (lf 2023564) (lf 8120705081) (lf 8120705081)) (node (lf 15101321425) (lf 8781541999571487998020) (lf 15101321425) (lf 15101321425)) (lf 141304224751841)) (node (node (lf 88520954912905) (lf 1080973874818842696) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115557171377) (lf 936825697434468360) (lf 106115557171377) (lf 106115557171377)) (lf 139104127639781) (lf 3227973)) (node (node (lf 11745435815) (lf 1144046259834699888) (lf 11745435815) (lf 11745435815)) (node (lf 1679499) (lf 108864268763206) (lf 1679499) (lf 1679499)) (lf 2056437) (lf 3416479)) (node (node (lf 62126769446953) (lf 136355548954736) (lf 62126769446953) (lf 62126769446953)) (node (lf 14967038151) (lf 1540244) (lf 14967038151) (lf 14967038151)) (lf 8389566573) (lf 1116999920173121560))) (node (node (node (lf 112161729912970) (lf 1080971125033140276) (lf 112161729912970) (lf 112161729912970)) (node (lf 104466222637234) (lf 135802840678468) (lf 104466222637234) (lf 104466222637234)) (node (lf 8634112179769926238370) (lf 130855172161606) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3326211)) (node (node (lf 10551960982613777367054) (lf 1080980471888609364) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1614019) (lf 96766150443016) (lf 1614019) (lf 1614019)) (lf 62129856897071) (lf 3391829)) (node (node (lf 828759099802173576) (lf 95668786282536) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5436465167) (lf 1071971069919608912) (lf 5436465167) (lf 5436465167)) (lf 8389566565) (lf 11677491246)) (node (node (lf 1466419) (lf 9150666019036560490540) (lf 1466419) (lf 1466419)) (node (lf 15101239497) (lf 11812470832) (lf 15101239497) (lf 15101239497)) (lf 115457138711704186634747966) (lf 1008913529518686238))))))
set_option maxRecDepth 524288 in
private def p24098 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7c00688d908f60d0424b814909da139468889591a0e22f23e3c239046e185c2b584a6846309e41398239046e08d410882290b4a0f442d387750042007c00a800d00de0cbc11884010f8e02bc3eb805d108e212c42788ba9097017400a8021065e08e4445884b11a62364492863312a5236623d84a891a7084400f800d029d222e1af8021001a0e8c4458647124a2c3c58a84a9067211ec18c8b0a9117084400f800d1292213e69284a8909708e411b823504aa080442589250c7e033c4a7869b0b8e1a2414386170d8e226c28882a710ae055c119484b8a1a12aa423c321161d1f5e12a82011152234c31f86470c66239446e88e90b8e0a1c30b888b0a1a144415388d9108e05640e9823313da0b3a3e3c3d1002a008419787c50fc21f443e386470c661f643f285c70c2e14343eb832119fe2c3a118c015001a09e403787750422007405282310ed91b4e3af86be8da308ec11b8077021e118c08b46ab8ba61862128c15902ae23e442584ab1a2e145447e8631121108c668d878e845f1a2436382328453169c3ba801d002a003469485bf04f209b4114840107ea102c05287cf119e08b60378d1a8453169c69485bf14ee08b4114826d04e6094411b8775045e10141fc88ed10e222c448685890c7e191c31989191226247410a85c70d7e185c34085110da63462117c5a71a5216fc53b822f045a09e41398251046e1dd400a800d00de08c41f788b10f9e2434467863f0c8e18cc02e8919122624742e386170a22213c0e982cf02e61b543a986aa8463169c2df826d04f2007400680a504621f4468d88d28463169c2df8279082a09cc11d82371a5a003400e85a70b7e09b413c80a504e608c468e87c48463003400e85a70b7e09b413c80a5046208bc11682370c6634bc319864704f2094411b82350b4e34843ec87e50b8e185c30c84fb0a220f6c3de857303a611d4167849b0da234c63b287249a5f02b46978d1b11d134be2e38619088e346c3f94d2d80ee1f840568905084a230c4068633022e111c4b44905920a18fc4564d2b910218fc4344d29803e16440068d238b1a053a685c01f002a185c30c85110a1a0f846854a778b4e1dd411b825104e609e453b840507de100446788b10f9e348c486805d054e191c31f86331226246448e80cf0b8e1a7c30b86830a221b5468ccd29109d29de3ba8d1904f209cc1288237046a169c53b87cb11da22b41fc83f5119623c402e86470c7e18cc47e89051212033c2e3869f050e185c341888f0a221b54153884b1a53074c1674d1984da09e41398251046e08d42d387c110d221c41fc83f510d621cc02e86470c7e18cc43e8881110a033c2e3869b050e185c34488670a2214343638203054e20fc43d81570b4608ca53bc01d001a09b413c80a514ee1dd468c8d210b120944693c20101961b0e35082150d0a1b0a692c47b029d348613c8273046e169c3e287d70f9e0fd468fc7d10fc2191c31987d90fca171c28686169a330074006826d04f202941398237046a056468f8d191a42348e11b823511260a1c2e985cd123a189c48c4d2187ea34843e187e10b9a0a1a690c279046e08d400a800d07f20fd40378d1b11a6222c31982870ba623a268fc27904e6005400688b10f8a0fe40378d1d9152346e02e8af69a3316241008251054e08cc36386890d7a084a68bc1670a1e12aa66dc58b0b7d229616085c719b61862431c863107a06044524d158ade093a66dc36700ee008400f8015001a112c66d8119021d2bd636882ce95d301dc57480fb15e9344e2d482c90c32186c2b781b3049d344668886470c76230a688c8b30c7a24c2687c8c10c8e24ba686c0c5049d342e0b4824e9a130c8424f4d078c7e24a2682c6850d41340e22381169957082c6554d01841616a42e985728fc31f443f0863f0f8933fe02e876c9957174c65549618c7e258267ec05d0f1d33ee39287650d3533e63b2870099ef171c30b41c595be2b6c19c8adc8387070c12181c499eb04b40b445f98bf2157c2fb4a358416173414249ef841609fa4f6ccbd0da10be62d5816508fa129a17ac2f9046e0bd24f5c9ef13d618ac4f64a33942a28ac3218a2e942f285c5198627146933ce32d82c10c3133c613a817e99df00dc38742eb80ea00d403d42db85d60b6c1274ced87be0cba675c075033a0ddc01b807c8e631cc436fc74b0dbd33a6137817f19cf090c17843d98b4a0f62653c039194d0cc6180833099cb01d401c837500f9338e4b2892f0c662302670c26f04ea04a266fc18f00f933760b184aa99b702d4059844b06ce00a266cc0770119335e233844e99ab01dc045808d00da01ac06082c704ea32b2669c371196701d403d470f80ea32ca358c75b0d611ad639e870e8cfb19f435a4cd1897a0daa667c0df013d333620f85728d671d743594ccb83520212664c4b9034e0612663c27105ed33163af87448dc71d6c3714cc38a4e1352660c4b709a932fe11986bd197b1d943634cbb82f601b265cc047010932de1b7853b074d32be16585c7195d1a463ad8690996b03641274cb386e201f2658c3ad07a932be2d484430c9a1862656c5ab02c6093a655c2c5050d0a0e16285d3050532a609a81450051329e1ba8318994b16a428a8ca382ce12b2650c163094d327e23b8486993b0804109413d88ee126a098c131027a00a22d8c59f0b61) (q (ReplayFast.packedGroup 6 0x22f2486c9590c86230a430c07702aa05640ab894f10c2143416481c89103098c2cf890c907b0844356c7b10c721e2a34ec7430d59085610a877904221a7441e89250ef921f617b8239037d20f6160828b0fd706043c346bf80ee110c08844758b52007400a86170c32342c68e84431a190a2e10585d3050d08563b6847505260a2c055821104ca20f468c820310fa15f410a86bf0d021d3c3d387eb0ee921f6440863510f920f6006801d0526027c3ba883d109d228e11986c710e71a243a685b4907b003400e809f058216a400a82e108c6047430c861b00d215bc68e824f0ee2031457483f319f911d610882c108ea099c17881f10d3920c605780ad0ff511d634e807503e211d40d047eb84c6167c31a88810afa16d234ec7b10c6a1e9a23ac01f001a13940a740ab81561e6a14cc267029d02ae23a82110c8218ac05582990d06347c41e82970d390a6610886370f6202ac108864108ea007c00685c7053220ec14b85f90bea13b42cb814e853302ac2e382110b5e007c0068299082e165420485f5052e052214cc0ab0b8e11d42dd8299058216a410482671a150a6600f800d053217e42fbc4e902910a661468297106203cc3f540ab84221914315864108ea16bc4528833117a205c46384e904c6171c2fb85f10532165420b80ab0b76049223ac2111146254c23a881d918e191449a44758422228c45285c708ea2074459864312520764131859f11da21cc2cb85f50be20a3c270889512420a9c2bc82ce966b1b543a8c7530ea111d610888a50c82191445e881708ea23b4434447584c6171c2d4859f06ce08242cb85f1098e138445b85790b6a1d3c340871f090e11d423b85731176143430b861505960f6c22548a38422345c4138b3511e224c414488a29263347c49a86211261347e31b862b12d1228e68d879b0c6e228c492818110c1249603b81eb1249347600f80150a1a14440b44d1b9a3624a431b89589a3718d432089309a33228c31a889c9a2f084459a81891a23007c0068295029123e647688730c8223e443e4b3583121e6c32086370c562cd43d88189003e00346814d078312007c00689691a0717e4270814c99ff007400685c70bea16542cb80a4966b0da41af895d12b217e42e384f31663164c2fa4a77925218a449a485183022142341c6410c5625740f8883c859f0b3c36a86830ea216d2067c0cf13db34143ab49538c5618b445949258a22070a13fc20b04fd24360b985b50d5a1d0c3aa469d80ea257434e883c920b082413382228d3b13a40d040ab80ee21a441988c70f8a08042be82911112085435f80f30d021fc434e82cb021e02ac0654299852a0a644198645106923e62888181107d209e40e8637104d23c647688730c6e2202476c2630b3e08042be82138b6a084c469c6d30e9d229645289310c7222ca452c6370c8a230a08ac2bf021d044608882450229223e2d488a49117164c27084970ad617c22ddc2cb0b7521ee03a801d001a027c59a486b8b2e17d2384c5c70be91b5e38482cf0d0e1b5a427c07516611f4623d84968d3f1d4c34f427f857609fa3e0c07515c518ee2cd82950be916ee03b80c11a05102600f800d0811084610887ac88130a542fc84e109d20532114c06906a508463ba8021002a00342d3822907a2084411885bb080a10242c78401065e21ac3e0806f0b7e21cc02e823904e6211c434887b0c8e18cc255887d0a1a22122ddc231042208a42d387750b7621cc31d858d0b7e09cc4348d2b0c8e18cc43e888509c21f1e2e385f08c7708c4439886f07a2008400e83670776169c1b4801f10ee1f1c20887c1015e18ec2df8235046e09cc4348d2b0c8e18cc43e88850b8e15cc30b850d08fd18ee2d285a70abe162c69588810c76189443e88850582185c30c84fb0a1a10bc43d8cb102b204f4382c7050e571d0c39547c7846221cc43785a7082a09e42df858b084a22022ddc23110de0f441af8021002a0034207840b00de0cbc18b87c110d60174423887b0916094443b448b8b4e163446c82390b7d09461848b0a8463169c2c8826d0b7d08462d3801f001a08441188d230b7d08c63ba8255042208a42d285a7003a003411b82730b7609e4118840b080a0294128848b115a22cc3e280af0f8e231c3e885c70c3210bc65887fd8e021f5e344869b01951f4645688b3084a230a3e3c3d106ce17ec218844917d1122e1e8801d001a0844052823b046e08d43e880af091623c42c482550402169403b821517361af43448701196210bc07d81170ff9122e057823504aa0f44323863309161f5c47e89090a1a1f1a3ebc0af0fad1f8667c869a891718cc24587e1120a171c48447e184aa1f5e2c48d268917008400a8335003a0d9c1dd8369003e15cc23f863f00b61ec41af85f1091613841d483528fa3008400e836707760da400f87e10fa2347c445425184520f44010801d06ce08c420283bb081609e42dd8273046a1dd412a85a706d2007c00a87d7066a213c12887e10fa2222e32386330fb21f942e386c38ae611fc27085f084a308e411b823504aa08042d280af0d8623c412889050c66033c484869b0b8e1a2414386c7111e0a9c11946c3815e08042c486c30199213e2d288ad11661f1405780cd0d361a24380845719611f5e118840b0b7609cc11c82110b4e007c00687d7029d212e369869c8faf) (ReplayFast.packedGroup 6 0x17de05582af01c61f0c0e282110bf217dc3cd86410f4d17de00f800d0bed0abe0e280ab04222294413893104e216a416082af0d02093c10488f08d0307141088d1b126202ac45282c10d0e046449285a906ce007c00a86808d0f02ac10881c5055e229468d893105820a2c49285a904e20d9c03b801f002a0bcc17b810f03e20a84104824f0d0305a468e861b0c2e112c2b583df09490abe06d80d7109d0a962d483670abe159430c8d0b0895094634386c4838b02ac1fb840d080608440e284630236047c35682510b3e1dd43b887970f161e4c3c7826301620eb4316857b0f6a16d43eb874d0a1a1a243d1870106420f5a128c2af0f15071605583f7081a100c108801d001a0a94363884f01ca029c2cb8251038a11cc37f86808faf16a42e386148dff165c1e187b5086e3052340c8b10c5a24741e1c5a90b8e185465b85f0838b008400a832f085e117c3cb8775001a0d7c01083170f1e07143c9425181560844201840d07ee213c072800d06be008418b825108be1a043b884430dfe0f0c458862d12391bfe484862d11591a063f48817088618b441543c3885e0054010832f0ee2110c0e288e90c5a22a20e2c263075a15ec2cf80750b6a1d343a786890d021c0437f83d307860cec0e242518b3e01dc08887e90fee1fcc3fd87f104a2098c2bd862d0b6a203c3a685a90b8e1a2430c86150e4a0b2427d850d0fda20140ab8d088d8f213c0558271054a100c006801d014e0a5413f82f3057e1b1c3e7c81501e61fa2363c01d001a02ac20180a704e2165c14a82f3057a0afc160824704860bd413f8021081a0fdc00a832f0422098c1b3845106d217e42fa8473032215ac2a488630a3618a425688fd10b6201c44e8913129215ec28180b1086e080c44942a58156100c3c982110156213c3ba80e507ee1034152842b121a15ec131859f11ca246446183ad0c5a16d43eb874d0e9e1afc43086890d02203436387010dfe02c415583c307ae08cc19d8a40854b08443e782a50faf10ac4b447cf85820a2c3dec6bf0f071dc4204c0f30f0d03fe5a48b4706722d2a055c0ff0f6a084405582a58c421ec2055c76d01560a94108859f04ca10243e187bd023a1e0c2be87710f8b02b431dc63b01951ef64278409803a003404f87bd054a03fc0558211003a003405083ff08121f1402e87748f7b084413280d1042209942cf86a10d0a1d5c3de87c18af616d23dec7bd0f82007400a800d014201a457847c384120a54133859704451f060558015001a0ffc03787c08f7b02ac152811d01fe08443de87c3121218a447e47c38d421a143ab869b0d121c04132859f07d620c42da85570f96257448987c3100d1f2e31487b48f8b23a431488dc8f7b1a8434287570d361a2438082650b3e1ef42da811d0b3e007400685570aea15f43e280a110de0a5448247c587d6102441887ef10e21f0e21b83d48f7b1ef4204857d11091ef62cf863b8d421a143ab85b4859f16ac46c42a58f1603fc10882158c5a1ed207fc2110156085407f82a508c60abc31d8817059e007400687bb852a027c427463b842202ac10a80ff054a118c22182af0c7609444278cff11da21a414787b981e6222231dc5c708ea18ec352c8ed0f0511d600e800d0142213a167ccff109d0abe32187a6854b171c2d48cf30c320a9416282cb0592094416782af0f8a190c3ec42cf902e190c41142af815a099415785930be213b41678643113a216c0c0883a859f2224422818110650abe2cf82cf0c86222442282af116d0b3e2cf889d10b624ec157c20302ae15e445142518fe2190c40340ff8b8e16a400f800d01fe118c67986190c2a08fc15282c90a1a0abc16782510b2e11d2167c59f0f761f143de87cb04c6074c2bd82ce88eb164c0a74251855e0da41b3835f0042007c00e8015001a17c4270831d08fe15cc1dd83f300de1e3c3ba87930f3e017412842af8042005400683ff07d601bc197878f0f2e1dd43b687a300ba211a07fc5c70d7e03fc2ba85790afa17d42f884e1100221dc14780f3112d07fe03b8b9501f62f2a07fc6bf0b8e16a42d7859f055e0a9416282c90fae1854217844103fe1eec40a88130fd20994418820310e61a9436380ff035608ca0ffc5c70b5216bc15787d70c2a110416482c5054a07fc35f859f04c611d42da874d0d121b1c3e187b90f7a1f3c0ab80b104651f0e2e385a90c2a110435f88310f851f5e12285c70b520054309850d08e60e8429d83310be2158c2ca83e908311f0e13182c9054a167c2da874d0d121b1c11981570ef911d603b820104062224421886703a6165c53d8a690be206bc29e8a8a855f07fc35f85c70b52167c14586170c3213ec2868511085e11043e18265106211d41578201040620fc44488430b2e074c2f8853d14f511d640b88151026208410182a702b608cc3eb86c683ff1afc2e3883d0eea16a46798441124a0b04145842f0c2e14343e1883104ca13ec15781ff040211d4133883e855f167c44988571136055c15788a29127167c0ac85b50e9a1a2436387010e4a08cc24d855907aa224c15887fa907f167c41f886702ae0abc10188a292431d943a6483d8aea15e42be85f50be20a5427088768f87167c3dd87b90f7a1f0c3e7826302ae0abc10180b104661b1c36586890d0a1d3438385b50aae0f5210ac2151079243648686390c6a))) (q (ReplayFast.packedGroup 6 0x1f5c11b8243048a143419883e90ac60f0c40b817e87a707b407f83f70ed90bd61b48021003e08242cb86c281ff02ac0f481ff0fde0cdc20c81ed003a003407f81f3023e046e2f982f481ff0cdc00a8021065e07a405587ef0832167c006835f062e07b407f88b1115a15ec2fb88bb0b6a0c843ab86850e0e0eb403b86d707a61fc4217811b022117de03a85ab02c6236436888b681ff0cdc00a8021065e07a405581ff0fde1064006835f062e07b403b80750c5a1bfc3a686890e4a1b1c2fb880f0236044422f80fe8bef0cdc00a8021065e00741b383bb0b3e01dc2e382af195e17dc3f687fb0c7620142f8832102b6164c24e847710011bfe2cf86ff0b8e16d42ba85790af617c427088f48dff167c3e089088d8f00341af8021066e0c5c03a86c71212222c4a286d186122da2363c701066e0054010832f0b3e17dc3c987970f460c8436b463b8b8e16a42cf800d06be008419b831706d2007c00e84e109d211fc31d87d719ee118c11f884f0ae6165c053463b89f614f429d863b0d4220e441b882f08ee056c24d46a1839e1df231dcc3918620ce461345f78b52143466e41e9815607fc3f781ed06d2008400a859508060ffc1f5832f03d211b42fb87ad0f2e1db43cf859f04ca02bc2bc863a8a9b1a1435080ca8787171c36387d683d307b41ff84030b2a02ac0ff87ef03d211cc1e186ff08e60f0c3f7801d001a1eb43da862d0f161eec17a41e983da0fac1ff8595015607fc03b845f03d213a42a682af19561de43f5877c8a9b02ac0ff81ed07d61fbc1b384510da2153437fc1f3042b1e2c10a87ac8a9b1eb43da862d10261e2a0f4c02106d2005419785f10ace15ac2e385550a9a07a428f86bf82c612a22fbc4e10be215542a685670b8e07a42fb851e83ff07fc3d342a5803a003407180a083ff07b4055836906be01dc0108015054a07fc200859507fe0fac19786ff0d7d1c2615e881c8dff16a42e382c10bea17c440e8cf7052e13cc28c85f782c623620ffc0ab054a09bc0f6801d001a07fc2d485c7058233cc23182f30be70a54053884e83ff02ac152826f03da0da41af8021003a005400687ef03fe165c14a87c3028628d4050813b081a0fdc08f84f3065e0bd417985f303ce05d4123856b0952218c314882083ff007400680a706d201dc4278463023e04742fb887b10160b540ff881d0a3517de08f86290bed1afe3e587ac8bef24242bd859f003a003405087e50f86099444285f70b6907fe0ff846d0dfe03ec35f46ff97d614a45f246bf80ee01d459242a5854a07b405587ef118218a435f88c68daf02c41d683d68d7f32bc3f88cab0f7117de4698c9c854b07b405583670042007432182a50b52171c655870911420a9c2fb83ff081a0fcc48087dd122e0eec12e80af0b4a0eb441186190dfe090c164885f0d7e075c2b084a9063e1b5c1eb482388c611d235fc5a90b8e0da41af86190dfe08fc2b9847b0b8e17d441585f08bef16a438485c706d20d7c41181630bee118c30c823f0596202c35f85f50be2209c415c19b09e5209e010801508f623642b983dd065d1afe470835f00ee008400685950b26240418b893f06122eb407d8c668bef32ac45086bf0bed208e37f84630882208600a833111c2253448b8321181d1bfe2e385a906d21bfa3f4c5a90882186412283e8854b18c432180ab0fde25920f6c0ab03da0a943f787e8903b057c0f381be854b07b415280aa902f0054006881581d601aa152c26f0f4e0a94343c5a719b50a9615287ac83db07b4055801f001a1a1c0f98297052a205440b854e902b07b43438295052e007c0068815102f13840a8481583da1a1c14a8297015607cc1378369003e00342aa881502fe05440af81630b261f1c28f4213840215f4109481586be0d441d247f787be112a343c6870fee02aa409c2bf05ed20360af81be8fef1fbc3d642138b3e096410947cf81c6027a157c2c90a22057c0e441ed83da08c43fb80ab0f9e1fdc0f680ab04d204ec51a868103e60bc415f82bd055d201e2b685f4855f218c40385f70c560aba403c8a10c5622523fbc0ab03da050c09d836906be13cc2fc41ed815607b43f7c5a70e1309dc66d46ff8c321f5c108c2c90a3107b63d680ab04221fa4137801f001a1bfc38482c105e207b40a847e98fd224a44ab864511791fa668787e90c8222ca384c5930e121bfa3f4c6430c8a24a23ecc243046e05fa108c21101561f3e34187ad0d0f1a1c3cd468384de0b040f982f08423084405541c5838a1552108c681146a1a0c10885f88d031a0467146ff94ee1904315895c8b7f169c13b85be8d4b169c2df468384de24bc45089650c5e255c0f982f1057e17de079880a855f214441a4211803e003410886410c5607144ae4211803e003449a862904210a96320879a842324a40e2c4e109d20542055c21101561a1c35240ab84221a9431586410bee0abc0e280ab04e20a94411895d0b520b042e3828b0c2e0bcc44e8297052a23e441d42a584221a9431585f7055e176c0e280ab054a1bfc14a82f51a0e1a0a37fc62b105623b444245bb8b3e15ec65885b512421c02152c2710b52223c16085c70b76185c17b82a50d8f14f42f846c582e208cc65e86a68bef17dc352c1c50f3517de10885f70d0f19143c5468192a620722fbc0ab01c60abc10887c3023217dc14686a50f9d) (q (ReplayFast.packedGroup 6 0x126a186c2fb06190c4617d831086170bec185430f85f60c3a1eac5a507a91c6e2d28cb08b67167c2d945b58b3e16d21ebc5a507ad18062d086008c07168430145ff8b4217fa193c2fd064d0c9617e832486470bf4191428184160a0236cc7ed0d9f0de43f546a38db21a8a004c6cf00111ade36786b68d331b3c34c46e98eba1ba2383c71b0e0d1c863a187208e3f1d7c3a247178ebe1c7a388c7170ed51b9e3a586e68d931d6c364467b8eb619ea378c75b0e6d1bbe3ad87108ab71d242ad46ed8e8e156a1abc6ef06ad1bae37683568dd31bac1ab46cb8de20d5a364c6e906ad08ce36582328cff1b2411940098cfe002233dc67b001121a61c28cb890cf00cc18c46d185fe1b42361c2b70d851afe2d586be90c716a467b46838cb21a0a430c5a919e50cd61808334865b0c04196409180ee024230ac5a90c290a1e1058286850b082c142461d8b52187230bc5a90c2d0eee18183ba80ff01d403f407980ea01e218bc2ff062d186e2d4861a8137083c04d42238412088a254c5ab09511e8e2d58ca2895b16ac25644a58b56129239ec5ab1941129e2d584a6895716ac255433386020cca197c301065d11fe182847e862b0bfc18a431d85fe0c7218dc2ff06350c6617f8318811701dc045407d80ea01f21f4c5ad07d115a62b487a28cbb19743f740ab8c3e02aa39dc2ff194d1c56284843d0e761cf438a485f894605a242dc04f01be00bc42bc34900d521460d88cf4908f06c4127473f8e2e1cfa422c5fd0a111b16174804b80961b12398c2d9036e07ea362c04d049d1a3e13086c483771cc426a41538d9e1a3a039c33d072901c6038800b00e5052e119855b198a1b22008c1530022052a046c07700a606ec04648438762108a3f6c7ed07020e0c64346cd84661b64366483f8046029241ec2ff06da0c5a047c08f189e0e145d5408f989e0e0462a88230396023c4178b449077117c1d1483585fe00fc18c481d8bba3132141c20b0505023e03b8467020e023c0918127057a207441d83a9074a196441a483b88ce0d6c226844b0cb20fec1d548398ba2186241bc9f313e218ac4fa483587f6335a3c7c2c9038111963c7835b08c920ce0248831805e01a2417c37100f701d403d446588ca1a32415c3710751209e4dd89b30c5626da411cc4f06f2314a410c0eb02511d4e07181228e531d4c394481d824e048c13882f0902f002c4054813875e15ca3a2c7450ab5203e00c814c901700640a44805834603d43f9472f8e5e1d7437b47198ea21c62381c7530e0520060af81c08ff7131426185728f1f041c3c747f380ee023a0d0c00b003206840a647f185fe00cc1a783188fdb1fac63a838718e11fae1be837b18f51e3e234878e8b9b184c22642818b9a0a023f2c3050ae51f763b181288f9711c41d447c581be01aa03dc03700f51f060248cd88f7b031c02f470d8eba1c323dcc0750f711eee03b87b98092022a3dac35b0f6316b42d484488f4709042b884a68f3f0d04676479787be11223c9c10708991e3e304844c8bcb17942f585728f0f013c1a183308f0706fc28f47718b7a106a3b6c16703811d9607183cb01411d8e16e82ed049d1cd61ac835f0e4b083c10680288e0316f420b46ff8202041412746f382b204f236ec7170e69142e285836a8d5716a416286aa8c3316a430c46d180660d3c18d46c784ee05fa361c5c30b42188c28085fe8d1b14fc1d445b781c604aa17ac2f5114a25844974409847608dc08b41ef8de60d5a0f6c1ff0ded045608a81ed188e1ec40f7811d0ee210ac3c9840919561ed431084010f5909fe3a5868c83db045417381ed03df1e6c21487b083db09fc3c3811d01e61dc208ac36900ee04540f681ef0cda16dc0e182bd037e059c28b45b780ee2e741b4851b0d8507be62381ef0b6e0bdc15d87828b6f04540f682730b6e1ec20f6ccab0f79045603b8b9d03da03ec5fe8115195610220f6c077173a1dc408881ef03da045430486c38efa06bc601468992421d8a342c6930c771d7439740ff8c3e03fa0f6c07703d917de2c785be822b0d9c03b844d08920f8408a45f38582196417b45b78f5a18843da44e980ee0af443e4475847608dc08741ef80ee07ba1e1c7650ec50bd645288c083ff1d7436e41ef857e0bdc11d810e83db0b1c0df8249021d07a6373874b0d290716072806a8237167c2db40ff81fe1e3c05581ed03fe07a408d81c508c61fbc1b38021003a0fcc1dd8475042a07bc00f800d0b52171c3eb850d07860bd42c9815088eb07a4010801d06ce07b41f983bb03fe046c236801f001a154c2aa84e109d211d42d485c70a1a0bd40a84475823607b40ff80ab03d207142fb42a5858e06fa0e2c46d003e00340f982a50f86071208dc0ff03fe07b408d83a10f1d046e0f480ab03fe11d40f9811a88eb02ac07f81e90fde07b42f9842f0c7611d445488e1119618b412f88e90882233c05885ba88eb103423a463b8c761034411463b915223843f9862d195e23a22f9c47303d90f4e0a1829a81ff02ac3f780ff0f59046e00e800d023503fe05581ff03d200340f6801d01fe099412f83d30f1607cc08d43d38f16047c3b640ff8b3e07a40f6801d001a03fc1fb83d30be60284427811d0f261dc42bd87c48be707b407f83f703d211d40f680ff03fe02ac2f985f78fde08522f9c4630b5a0cdc00a85c70c32) (ReplayFast.packedGroup 6 0xcc26ccc37d0a4a0e5a692c3851a4924a602386910dc624a40424d9786ee067c03f4d9586e214da69dc45f074922960168375114934ae015833f061921f63e08c4f1a5512d623b84b510fa04f2692c6e30d22011c692808307a234ea6c9c3450749364602283249b1f32fc67f4d8d820e1d123cfc3010f3d362e02a8ced860233b26c4c5ed09e1361e16f817903f9089e12b80ca81a302c438d40c981a2089c064495386e224fa02bc05712a536161ba83169b0709240bf4d818eb216d26bfcc89067231f26bec04306fe332e665805e9af7011419d805e907f00ec41f81509af30c041b5414b88ee052a6bbc055065d35d638b874e9ae70cfc1c94961801625826b8c37d0a5a0e526b7c3851a4935b61bf83929ad715ec2d94d698886359e165861a863b125401f831c9acb064466e4d6386722aca141c2830a3535861738126816702dc05980289abf0cfc015805e9abb0dfc0424aad94920cfc5564d5b8dea0e526acc53919b9355e021804715b9355605e80289aa7128419a4d5186ca16ac2d4851e9a9f011c1c280889a9b15f45ce4d4b86f20e526a4c3651a8f16ac2d485169a8b010c0304d438076027a651c03b014602841048ca286530fa4194841c9a8314fc1d14d3f89620df43644d3d8a660e5a69dc0f5089534e617381249a6f00b40354d2d88c234b269ac37b0dd10fbe1f7832e9a67011c1924d2f858e0702696c3df116d34ae035806d02be29ea694c2e303f1349602383229a4700cc1a187429a4311bc173812a8e3f0424094467f8dea0e4a259c219013d03e6022832281ef00ac17d86f70dea1be40ff86e90d2209fc18684b3096a020c02f806107820efc38f80f701f209840ab867e9a3f07b4186419786ee065a68ec34900de0ff419744f984620522278c4f106ba13e268dc167094d218602e88808883171c22088608b9317242e5836a9a330adc2ff4d17801600640a84d0f837a343608287f29a170ce41c94d098afa16d2683c05519b133fe2c0825d193933f6027832f07ee01aa4f6c57b019627b42d9450b8a16185a67bc36d10cd33ce31c825f0b660b4e59a82d299c714cc0394cdf86fe0e54661808499bb12f427a4cdb8b8e1862658c36f07451d0629e85188e6f11541c84703996201ca2acc6c90e5a135a29bc0370e6d126e29b87410e521c0c24d855907a9335e43e86f28d831a7436046a982e21aa42434cd5820e04a2354c7170d51332e65c839281b703b406d824e86af0d5c35ac6b508593316083808a916322c437a4cc38d321bf265ec6c90de932e60a986fc996f18242274cb58926064418e88cf09e532c637386f88ebb041c3ae46b98d221ae2655c0030309329e25e851a99470254127486f90de1b2a650c3831249321e4238c7b8216022a3b3c71f0ece17fa63ac047070a020a638c4b70dd1313e3dc82c70f81313608687b8810f06a40434185896e062c0c24743809e0cc43a1832e97d7013c180834919d92f961c58cca973b09642d94b95835e21a20cbc19700f92d2e253832c95171a4c31d8a8a95e3141c574c73f0d2d2a2e2588cc294f703bc06e824e94ef0e1c36448478116211c66c4a6984d6088a520c0490d8927d6085810d049d211e163884693e700c40248cba93e304e4014496987c6093a4b2c05100a6093a4a6c3731299258600c814e82e708bc353817292bb039c06b824e92b30c046684957806201aa4a9c059049d253e1ed83ba929b124c47249498086017a4a2c457085924fe0168cb292770ddc0cb807e926b04cc01447bb820e1eea498c08d0dfe1eea497c4c1097e15ca494c3250346126428c492589721ba20f4c37303d1245e1c48916906b008c0a641e9892620d2054c32503d221a2051c0a9001e028a490c0ed0255247623b8159093616143938717090d2466161828091cb12f40c888e48ecb00f43b2491781f6020a489c69111e922ee01988ba921b0d3c035490986e60d0c2498866920b00cc07588ba81c306440704901807e124c18e461d8cf219dc2e3861c91fb0b142e9861c91f311ec25346ed890e1c8437648f5834a21a2478c08b00a2093a474c3cb0639239629e84f291130e2c44448e185f6011419d80090dc20c3246ec031009205ec46cc0eb00d1233e26084bf0e630f141e4857281c300c429e817b03ee1cc40fe81b301c2232e0748cb4918f0f8c06248c3869201b2460c037031e01e245ec3b3013522ee1a1804f00d522de3048448916702ec05f802891631a4404148ad8b320f3a26cc5dd0a621362454c01700d522961a783169147013c01448a18bba14c426b489d87e20cba44dc3df0659225e0d288970d26021244bc6b3096e06943748007030922560758070911f223c0c24893809601a2447c6b703dd222e1ba8039196522260218cca910b0bbc094487d8e3e1c9a43dc463089521de28f844f09320c9e1e8832690e704b401441fb85de15040fd4495891e12542b948718c1219d2437c73f0a0d20c6019804f068601b2362c03102f601a216cc2d90d891fb606f88308fd706e466c476b8206093a3afc04301050386362806881a7034c070824e8ebb06e43f9475b80aa02423a5c1a910d11d26011809e8e8f12c40d485088e8b0154045474380923352039c37900e51b5e2d286d68de7168c379473780ea337a09ec5a3027912762d1849c893f168c24f449b8b46)))) (q (q (ReplayFast.packedGroup 6 0x3a2601b8199043a029c743c02302a11cae39587549ce70df46b88e730de939fe37b837d1cc139de25b82fb19c60de465e4c4d896e32f2549c5850e3b327c09e8d310e3901f603e8abb00fa291c6268e77005a3a0c5494e779596393c7388379156539c62998e710729313652f807d80fa304a43ec2491ced01f603e887c837712dc66081bb0e5a0004358c6b1030901f603e8c4d01bb037473f4c4f834e268203ec049005a01a403b87b9189e2a1473a80bb00fa027c5e64c4d989a03945e64c4d805a01240348a8518993a16104820d029d30be1bc837b185d3a0e0cc80789d03083c10480a514e139fe62781130f7139f629687aa9cf70df41bc8c82989b313463d8e7480fb04cc09d802906b201f273cc209041a15942b88497029d39de121811290fb21f45c44e7582fa05dc1274e7389621b22722c0b5049d21f65ae887d16e60de42998e451ce31bdc730c2fb18e121f61808e61169e0d2443e4e6f8a4a311272fc52f188d358e2968c98955f008c0a44aad821a06f60de875a948f2ab46b18e4f1cbe291c19d8aae9cbf0cfc19c8a449ac72ab455d85ad0b560cdc02483331ac533060c58cc09b170ce45b94aad9b162ae41838339155a2ac402480770602397a736c45107ee1132735c4b10a4e1562734c1991b511aee31d86ba9a5f1d146978d069ccf3664731cd3f0de9362e6c583371cc62dec43e8e6598e60cec58a4e63866e0cfc19c8b0f16e621f6024802d10f9362e731833700aa341c3a282c7065e03043a18d8a9cc70cdc731874380621d0a731c33f15f1362e6c581129cc301dc0248e5f80621c9272ec1b50fe60afc0fc49f1828e27c241ac00f1069396e104820d02a139660bc821b002131ee0288c7a9caf16a42d6810708a1394e10e8e529cab0c041a987909ca70b8c151484780a6211a728c0550e8a04044234e4f8b5616b402a8334962706d4082809090670df41bc8b1287c3037c41940bf837238dc68784bd0a7a146c05f81f90ade0bbc30c40d780a2042c1f0809501ae031260bc45508b6305a726c5ab0669392e6768b169b170cdc58a833b1b1631ca53bc4b914ed321e0bc88f081df29040778049190d082e104820b054139261be8bf09c8f02ec05a8d429c8b0ce41ca4d4b8672352a721c17d00d1390614382c319b11f1602487c49c7f0c340f6c1ed073138f61b284f69c771bdc6cf4e3987ba15ca71bc1070fe538d60098027029123c610b80108fd70a1c14e47418dfe23c205fc1b9097a1d043f5851b03ee07e43f980bf059609bc6564e338b5a03041274e318bda336a422c387108938be2fe89e29c5b382c37a4e2b861e07b47084e29843a0042470c02b11c137fe3eb8dfe8bc315fc2f04d1d809e34724f6c26513d933f61a48cfc8d970dec36547478a4e1d1a469c25911a537862348de08e8306e43a04e1786ee385a06ac02f01a937ce12c8df29b4b00c46d24d33870a34ca6f5c2b31bd5342612c8d08929f107c4a741bb83760c3a6c2c0391b09389e2c685be93d3279c4dd863913d138961ca81ed061d388e15e81c69c4306bc0424de388da378a108c2110a2d37c60188df09c3f11ec39e44b381a612ca6d4c03b1b511bf622d839680130dfc17d8207040a010c19f802b072a002437e4e1d86ea14da433c34310cd33de1a68cf69c3701146af4e1986f20cf46c84e17833e01f23e2c02f0f89385606f86c4997700c465d432789320c9c225481580922052709c0df106605f44984cab8dea1a4437b86b3034a32ac6d14e1186f611541c947e586061f920cec19d09ed383e02a879e9c1b0df429283948a87150c1d34e0b85fa0e043644e0988861862703c481062923a601e88e89c0b12646c8490186e6240218bc03306860c5a701c6db0dc21b7c34881530df2021403081d5072924661ef841485230a4448c48d39be6234c6a64e0186ee01f2439c30100b221ca189c313079d37fe30d86ab05820a7a289c51306d5161e2c38c9c81a310cc0684a698b3602745344dfd82b613fc09e45e189a217826fdc2630b6528d61468a349bf311b41d44df7815e032a59ac2d10afa2cd26fac583193937ce2be8c9c9be305ec0a64b9d8592186a300c5c30c012cd659a8b9c8d2f0e2c34b4cf38aee33ca6f7c5e50ce537b61648cda9bd717143004d658a7a3592111c26d044524a61c289289bd30b0c4f74de7800a02126f2c79d0f3600a26f1c3450755071601781c49bc31834084844c9bbf09d41274ddd9a4a1bd26edc031042e05f40a44dd9805a01e26ebc055005137561f18dd38946093a35cc88903521ae26e8cda31b9f1a446ad4dcd9b461ae635c81e09b970dc41754dc7806e371a6e4c3630a3d371e0cc807c9b8b014c0e04dad808a0cf46d64dc380aa1d141978dc181ea36fe1e8843a9b7b11b41d24dbb88ce0e926d6cdad00e51a5e34b80849b730f4419a4db7997a0e426dac2790d0d203e005880e8d2f1a5c39f850885f3006417c8330868f0d1c6d9c04f066136c623d84a49b5f0dfc02183951b5b32e4030470f805a1c3a282c3d10a0a12641964dab832601e26d4c21d0291369e17382a29b4b05dc096814881ab025406a80a49b4706940424da1892212342b947158116336407a81a30e29367e22a837b072d1b3617382e30aa50c6e019831a8563080c15886cc893b11dc24e4d9d852e17e26cdc0550942) (q (ReplayFast.packedGroup 6 0x23e27d821918ed000666c81a3011e0dec000408f99b2068c02f808d1a1e01dc04783011c9e1c943a080db0a660c9436f86f9072a3a2c74a43259a560ef435b8be8811f0004745808e8433011410c405f8a66041c6c68463198a010402f8cc90729017e01586f904fe017a10cc53300560de403986f70dea1be40ff86e304fe34ac192830e818f00dc0468d0f05f6031c5538aa501b61d041ab8c3f06f6115434586db0dbe1b8c37786c90df212bc1c8852117ae1bfc07a843d0bf6145c24c8e191866370c10c8c208dff022c00b809f04ce0482367c46f0fb91a2e0468aa51a1e2a9c3a08d2b077a1adc5eb4357811a2a946878aa70e82036c083846302520b8461040c7811a343c27d82fb06ae148429a80c70d16115470886f70dea1b3c0ff86ef011634ac07a83bd14f2326c2378d35095e351c37f80db0b7a105c1bd8dbe8d1702346878ac51586325c06d874108de0bb409540c7820e36342318cc50082031c63e83790f71031e015868b00bf017c06381228f73041c37180f907a2112c1ad8cb28d9f00ac37b86f50df207fc371827f1a560c3c1de83c11d1a1ee21abc4fb0056042c1ab8c8f06f6115439b8e3f0dea1be41de86ef04fe1b3c3dcc0170082015402f8be3018e0282367c3bd011603d453c843b0d9e0f4404580f5087a33640468d0f1c9e370c19a80db0a1e27544b7811d081602bc4da89df0c5a27b2367c08d1a1e2adc5f180db0dfe1ade10d80a286af023468781071b1a118c55a8ab70e82036c09482e118a1042e085807286470bec25b8c710d920d5c37b86db0722132c18541bb98e23a5a000c18b096e14cc17d8c710d92223c37b872d0db600041c88eab1d25040603e80d70376040462183230d9e2c0c29282fb1a7e1bd41c8873715e6114c57e80e3020e048a191c07d01ae06ec62181010f7600b440a8349185e39bc17d8ea3187904061918aff011a01243dd80eb005a1ee440a806901ea04041a48c2f0d6e115473086f70e260e4421e85211cbe17ec54f8aa308de1d8c33b827712611ade3dd8a9b152e3a6a191cb01154e2a9402480eb005a24c440a806904de09a47448bd683770c8c0dd86b7148d1b3e1be837b1066363458d46b78d6e14cc17d86cf0e8639ac1be8b1a8d9f041c2318cc51c6e014c0e082bd024d1ade3dd802d102a0d2436785330d6d291e17d8c7916222c8c6c6852d148e2c6263cc2fb0f7600b440a8d63069231e46418a478e6e29dc37a41bb806e06ea3a1c37b1d4506ee3a18a4703760dec6648d8d162d3326741808e83771d0c523853305f606ec7518b1683771d0c0dd8a479d4e0dec750474399f62c72191c743148e3324299837905f60c8c7518e6b8a660bec58d84b1034e34fc0c5888f0db61bd4735800107223aae212830c86470bec0838463198a38dc020805303820b2422783d1064631c43724ea98b5a16a42274cc9806e1d0c523853306f20bec7518b17037714cc71b81a3198a00642318107011a343c0c581bb14962924240874101b60a666708298948f0de475387bb0a660de435bc2fb1d4612dc0c582fb03de1b2435b86db192233240008c55148e2fa2753cea10a663a9617d8ea3989a1cda750c7bb157e2b0474dc04901d600b403488150f7624c413782691d122fa274bc6f71c211d0e3a18b1d05f633ec6b18c990e6e384e65086f699f70124075802d00d2205453c8acb12622fbc134826f1d1129e639a82eb14f11d0e58e87bb191d035e06b833f06721d0a5afc6e90e711d0e19b8b7315c6296c3a1439998e21c4a14cc2990251035e5ae807d1c262e2467d837d17160dec1bc853301ae1bdc1cc845308b62dcc5c18b8d020e3a5a06bc37b06f207fc69583bd16be393c52d8b83167a2d84083846301c63a6c06b4b5f96722d7c74fc0e31ce308740514cfb9ce22e22065c6f319f6032a74ec6a301950c96015832500c13a6e1708124864b03e41928e1b015e3a6a39bc37b0e6d3a5e30483df089d218e32788629c27384c5714e43806203a4721421985c20864744c12b07fe028a709c07d01d6296c59e8a5f009200c4034817d02ee384c37f809103820af40904e778b4e106a734c7bb1705381615e81c080fb01f46094d91843a39a46a9c0231a852f2625883830dd1291e187830d09020ef4744494f8582186a073c3c7129d01f603e8a4701ce2d3a556c3d101f1039e0738bfe923b381428b459d87b615ca142c5d50509035e02a8aad07be035c127835589460cd2085c04506f200ac37b86f50df207fc371827f1a560c3c6c8891d00c1039e60c8af917920d546b88c1b0a660e541bd839900aa00dc03b83010e4a01542298e4f182a116c55683df183a0cd46a988b70c12128c20f8421089e15cc08585b9049e039c5e6435595f230645e486f706aa39dc730435583fe34ac31d85331cc20d541bd802b061e12041de818b1d26015401b807706021c947278c15179a3a242ce4e7786fa306a5e4cbc919c6303a5e4c02b0dee07fc18784811a560ef417d8e7717923a2425b8e9681cf039c1e68416929f025c4a74e9b8e361c143794e99825e11fa2cec0550bb60f7c55683351aa6128c4508c5b17be118445b80d7083e10841278573043616f42ce4e97811e1ba274ac37b18a93a4e25b818b09ad3a4617d89249d1f05ac0a74e8d86f201146c8806102da1c72745c0371d05) (ReplayFast.packedGroup 6 0x1d02176c2ed1241031e29280c688ff33ac6dc412f825e128423f4cb9872a32e44a44eb7868207a2665c379067a332a75ac517042220e2376c33b125100f601e86ec9d670db441e40878716021a1a6c34d07492436019890c98b7177462d48a9801e22a2758c5110592185a757ce8903813ab615e82c702513aae51b8a17147328dc51c4a199d56285c51b8a189d5718a43188623143928e631e8a38946f190c3168a36943318a43108a18946f18e451b4ea7858e38ca6dec6251421284e310862b14251bb61a586ec907b0d2c6de46ed879620f223cc4790dd93a9628f85190c121552751c47b0e6137a63488be4850737a41414ea199560e526acc5ed1ab13a6e1a283a69b0314ec1d443978a5a0df41cb447d809202420b2c16508fa12a2158c0ad0562360274bc2571939335e2d1847719ad3a5674a8e97142218c45174e978c5e191c50f4e958c8619043148a149d2700ec10e8150816f02d405b808a9d1b18844dc44bf952e276a23fc4bf08fd0fbe20283ee9d133364163808a9d0710fc1b54e81892600fc0a64e7f876e02f404d4981930a26040eb897e8e071c0c70c4e7b85820aec2ec4e7380aa0cc2735c37505d5398e104820f0f9d333e0178cce9cc308241078035013d394e104820f006a1f3a709c37705d537ce19f8d71198622226ebc0431ba1375603b820d041e0c046eb4dc3959236fe6758a5a9b7303740004ca1848208d46508db9032205fa6dcc20d0412124c0a74d1f848208d41068d1e937f26fc27e89c681df01dc0774d8b9be61b4c3a785b29a5f010c6d14d0b805a15c42b2820d041206646854d1f841205fc0a4421393be084c4d34d158ae215941068209031e00dc70e8d0b892e0542664c075199133ee03a82ff00721c9266ac3cb1b092fa60c78be8999300b44514cb783222fa2650c20d0412124c0a84be982f62fa264bc2fd18e1228e106820f0602228a077c04901dd32560028d3e990f0b2c3ad461d8a4a0df425882fb067e32f41ca42db85b61872641c8c1169d1d263a48da898f300d46d54c59989a1bda0c9c19319c9314629282fd1c2601ca626c2fd194130be22683eb08a12c8e06e8ae294830cf463144d38bba134a4f9c26302e12376143829e8a6f00cc1a7881489ab1cb426a40ef85fe00cc39240dd91ba2c8c01680490a6e27cc520835b0e6a03bc06e8a4081df03bc20687b096471f040da81b1006201240bd806914b62c8a610c33918fd2fa60188aa497c70bec53b8b8297b7362c5bd4bbb88aa2d325afc40300e12c8e52f8a7a910b03ac2378884900f158c4034b1b8ace345258cc21d053505d60bc8175049d2c4622c8c14960731642948c5a96030de46854ac583ea08e45624afd809e0d240378af38b7e1072562c23703912b0e171812a9233118c48c4ab78366146255ac37d17751c1601780df0e092ab6171886e954f2a6c06841ed83da0c3a382c06905b207f2068cd331ade31d4434815b027a1c140684aa38582146a0d9c1b315452a96104820d02912a8e0db824e953721a427f8d3287470d141d142b384120aca428c05502ea128c4284a978bf6209c316863313ad29e65af884494e706346434a719c6e06d423181071d52331402980db0e820ba466a4a4788b20e42522c3890d91290e118814e912b06340fa488f809e0cca437c46d0b6d134e258852309a514762d4851c9067398c70647dd8bba2782283c2e30a0d1ef619b87b982f622523b6c5a70b5219da3b3c32f1baa0cc237fc05719d91a2e2a5868a8d97063472944d58962149426a468b88e20eaa33ecd1f072917fe11c81c88a0f06340fe44cd81ea0492257c359075110ee0248e4312610a0614682808733118465b435782ce12aa192c6890bfd031e1be80c686470ce419f8b0e8567099c1274187989a0e5202fc0550662341c0b38d2e8003000402f80d7806e3a0c629407d86ba0baa02fcb7b000301f406b805f00010406258886e80bf00dc02f8339067e0cdc40a818700aa1d146838331020a1db2063c4b10a0d017e19f833900be0cdc01b8815018e2c5c1bd881508aa0bec08081879d162c12080c3991b85031e40a808d1a1e041c6c68463148a290c159405f866e2c740168814800301f406b810100be031c000818706f60bec7378ea2830f017c063800105f6061c292837d1cfe0e4469f86db084e34aa0c3cc41020e36342318cc51c6e30d40298379038231c416486e5155a113a02fc0c700be14cc192405f806e031c00082fb00be39cc648405f80be031e0638c428217101c09540c78002031c6b1837b072a1bd43778455021601540c3410b86f60e5437a82fb14ee042c64141878e8a341c69780f502ce36e421d40c7800200ac17d80c71ac6041c6c68463198a38dc73d804100a607041ca82bd0df204a413f87bc818f3254047c37d1ae212e465e4001806e031c0008357064a14841bd818700a2005c0468d0f08aa12bc0478323077a3a040718a70895f351c1ae82eb14e5023e06d852f06460ef4050808f17b50d5e61e808d1a1e041c2318ea9153e0ace06d8122830f13ec0158cc50116336407a81a3187a0c94297845506f60bec25b832318e21b2c36483c1077e1c4c33e86db087a0c3c2d08483099a223c0c38205056617143b3432586f63a92047c46f0ec604aa000c037018e0bec02f800100aa023c10cc37b0375))) (q (q (ReplayFast.packedGroup 6 0x1a14558472786e2371a244c4770e4e1c5c2444823808e37a2392c0651b86131c2a84685808e0e140d48dcc80cb01941a6cd1514b501960328a5b048208d40bf80ee841b33043428da281df0834104803702920664555406580ca296c5f48e8b1521019652d852101de0d346df8cc9005a01d44d7882300ca069404081cb048208fc0df88a50f023734020872480cb3394032813f1a7e2a12032ccfb0e7601944bc49af9a161c3e1ba8dc6869b296c29d834d1a162aaa077ca5b01de254c55c434d8e1e0d324d6c7b70d7718b43d740ef871a2a146e184c714d603bc6dc8e5314e9083e104820f199d07860d28cc10d7607824bcc03f1d0925ce0bf8e78914b05ac73c472f82f634fa387c3510e1e33dc452813f16bd0ace3978d3c8527111c16580c10c3215b41f4426b856a02b411740f193ae276431089da813b2724149826b00c603c404e82b31399018e4e48e8b01c6272417381190566018c144829512e626b47808b4092e703cc4b9842912f1264e31b811a852703ac149498b9db22ff2215c18b16ad0a4e4e4829308562d3a49ac8470be6147c2a748bd8bb21f92427c62113151c663a68718908f0af40f582f68e33098c2da42b39392047c10e8bcc80c7103c4e48063013a27320aec2c10c31018e0318411139209ac0ae82b301e11806160865505ed0ace0a381430b4e082473782d70461057665c89c880c7057404e89c905120a54135806301e2100c08c82b30c0226ba159c42912e603cc4d4406393920a4c0ae809d052a03ac2018407108e213c45e8063026600c41598de508521eca215c03700f105760ae821d139105764e48293052a264c649826b1dea03c44e482931bb23b8c0ae8295139a1c640e5842b126a2d1a215c4d1099e17746f88ef90856289a6f8c2d716a91c664e4829304d63bd40788dd9192637c4599415d93921c640ae89c9052609ac0788dd916a1380633685549327266c21589929be30a4c0bd884699730b9c1184c9393920a54206897a958f0dfc65c49dd800230a24e6c29512f525de31b8625140924d64e689dd06122712219cbdb16d10ace0188063126905764e48293056605740168e0082bb08244e48295052605747728289056610cc5a748478062203c0364433823e046416a88cb05ce38f421942b382ba3b944e4829505260a24423811f02320b541738e3d056610ce2d385ad08662b1c77f8976908f2724135821d01e105764e4829304d60574171821d025a37c407846cd8496211a0aec9c9052a0a4c135815d09e2090c77c897a82bb3bf44e48295052613c4776826b04863be40ae82890b3602740968e8101e2101c1f8811905ce1b341ad844b079e15b430c843312ee324c77fceff01e63c064d7863713513bfe4b9863712f125de4d680f312ed3bf64e4829302ba00c47784ef786b20d8c27b4e3d92e238f4226415d8282272414a829309e2090c13581f31df23bdc2cd809d02ee03c420381e90d9a05741d983ce8d9b13c427b83a5097a1b3277dce7f02b93be608f866d05ed3bde4e48295052613c40f9824304d63bd417b866d12f53bd64e48719852a047c4bd415d86be0d640ae460181e625e215cc4350572180222ec71908b9274e31589d29db311545fd49d38b621a246f549c99392047c60349c99392301a4e7c4550309272653480e30f8625ee4e48ed892e30d6c2264433939e10cc4bd843112e110ce219843513a53bce04581be86ab01641aa4ef1825a0532777c0e317bd3bb63358230939f276c4e7843712e53b7e571833f16f5207640e8c5694830c8c76f8a4118b93bae43984a69dd30bfc773c4e1092d3b962d482c105653b8e36880f09dc310ac21488f29dbf0c8c58549c9885610a44e44edd89ea125a76dc05301153b664e6842713b116ee13185ba9daf13fc38e416187f60cc41f4415d82c2057269fc0eb069e01c242bc04f01d6215a26acd3f09a934de075804f069234da76ac5110381377e262836a99970f441b288b699570de4015833b008a2c0466586f70dea1be40ff86e304fe0c3407c8061077e02bc13087fd07a902a60238385015106161bf8cab1a79001e0038184816f0124046806b00da3a2405b8dde9adf0dfc36d86df0d221b8c37c8c751ade10cc1c94579884a0c2a0aec15d005114062bc85b2856f140431482b70b661a243014ed38b9e1852768c54507453b3e17d8a76996314ec6584ecd82be071a668c07719a13b2e1a583a69d9311ac6c94ec78712010c44b40f7872a03dc66f4ec598ea330c5804ec3821239d2760c51b0a2e059c2544ebf86e60c5a753c36d069634ea74bc365125136061b78d809cdf01c4036804d14f53996225844f08423ac270fc157039a05c251bc15f1d4d286e1048269049d285e74a88bb9432285c51b8a1a911f013c1a18033117601b41f88e1f111d397e0198343009e01ba176c46f05d90d361b6834c943317ec50c4a138c5a284a650c03f1941358e2998d629ca314cc7374d878a66397a191c3231cc906360c68d869a47393c728474787161d1a097c48d025d150e1b885429a2b33ac68a45898b123a5a38ac0ef1a4512d61c38714890b121425a4cb586e632d244bc18b112d3af62e7836a9a8311ac6a040d18d221b8c06848b186fe010c4588d729d77011c30480a98a36145c0d1849901513ae603888a90276027a490c08d1a1e) (ReplayFast.packedGroup 6 0x1943f24de1860a0bfc2c684968f8f162c3e3442b88562daa6efc36315470af45514ddd815a089a6e6c4430d551a9e35382ff16d1369e0098025013e100c0534da386b212bc20583a69ad70c141808d6a8e9323643a4472580361c926c5c90311fe18a448547a3860a0c0428787a2974305644404937926e25ac3198932926f18fc313893692c7259c3138962931b26340d781a7174135b631c87ae9ad714342524ce78472339a6aac305060224e435f881e89530d8c18283010951349e2d485c70fc934561298df49a170d8c579826f108e147a67bc353081a01a2667c41100d132e6013801306152ebe1b1836104e639ec1794a9b95361eaa4afc95f0c6218f44b5495f92be189c4ad4a9b8f5e18d43d949ef84de1b0242dc0270026006c0128de4904716643ca47cb86c239b2256c6910dc62a6a0b1c163095913f63d284fd0f6d1e0e2d58247049616a43c146a786b2004c659426b84d61a9c0b847c586c60d640ca8cb88e0b0bfc18087488dbf1b7c17f83010e0a1d265208e548e0b0d6449f8b8c8dbf004c6698b8c8db301dc2108dde819f02bc13280cf0b65035606a8b3c8bc70dbc2a287ca87c300ec10e819b0e91035606a8b4e8617389c27c40d581c6035427184db09c213941858b6087232d744448b8a861700ec52f8a5b043a0a8404f8965004a025c6d085d706d503562498b6914be038c06a8a5b07220c2c5ae83e1078e36845b085e70d950f86051821d16c10e465718edf06760dbc23683a316e50c2e2498b6906162e3406a8ae3005612041c88b8307c22dec22d853503d90f8623183e087230e445bd836f1bf10c2e1858b8301aa2b8c2498b6908de12041c88b7b07c30dbc1d4439180560cfc715430b942a11bc52f8a5b0922039c4978da10842178c30385d90cea0b744f740d594be296c24880d501ce2fac4978da116e610845d78b4f08c60eac3dd8b7b165e0de4185845b171a0e445ae83e11d762e2c3a58cc31ae10f861bc85210a720e545c588230de90e460c8817b0a8e1c12185c7bb165e37746b640d589262da42408baf10b603541de830b0dbe1be45a780dd16ba2e0c52f8a5b0f8a0eac21d834916f62e2c36c84550a5a0e4206ac85b0092297c52d8b4f07c2390c0a1817701aa3a24127485b90b630ae1d58b4e90b72cbc5c18b4f16f6124c5b4845510b62dcc07d8ec4975f124c5a783ab10b610ca523c37b148d28160b382cf0a2d280601d8037167927fe20f8da093fb10846d0498d985606945d7470d8e1a2654317864114091c364ff8a010c5627f20eac99712fa07544c644a9848612a410843898712225a216c70d08b61774216458985f607ba13ac2750b112bce13781f30be528be13280cf145d2bc615f82bd0fe528be2bd85b48eb302b4155822e8d830af40f382f68b07160c64e86c11c3d1a8e0ad8ed68d371984425455788de08c2017c02f1d710f56132862b015e37dc34d86a319f21d641ea85570b6515f62be862b1b151c1e02b833487b3163c42542338b4a08cc38383d88a173af42854965803a003404f46cf84ae1b3a048c965012127ee12b8df48d9f15f469341678a2e059c28d456386e6124c279416582ca12a4182802882e70aa40ab825b02e5136644481a907162bc21d5c0eb08da0d44517807109b233841d5806514621b3c025895689b311b41a883ab01d601c426c85f715e6106a26cc46d06a20eac03280eb00e228bc26c8563018200c473a885702120fa226cc46d06a20eac07589fb09b22bce335812a946300c442b44d986a227ec23683ab0182019426c80eb00e228bc20e83af1d6628c41f48de11ce927ee060846d06a20eac03280eb00e228bc75985bf083a0ebc5188ec307d127de4fb89fa9463216c1e746cf88da1364121823f048e091409486cf058217dc5188563075e2bca518c44d07d117de20a85f7083528be2d68e7689b30d6c1d242b388b60acc26c4a158bda08740cd8da68b13057c2c44a0793b2275c31c89b294071a4425886c9000a2f92196c5ad0b560cb24fcca2f146218e450a44df89be13ac1b549f7940627e431089f6940718b43138a0293f7281c4fd8639140932e665c84f4999332e40cd8ef69977066c74945e98bc617a43f24cb98bce17bc3f249458bba2512649c53306fe3a825f4c15b0a0604f20b0c0b902c12d7e1548cf283cb002c0f28cd895931b6c74b8a9e95630ef47034aab80860dfc015833f1c052a7e19c86db0dbe349437c845316012a461db83348e670d2c0f444a380b2128c19846b589b2177422b86b50e651ae629386b894eb013c1a48cba944f336402881f71cba05d24f5c201055632fc6fa42d38c8a0b4a425c2730d490b4e12f82d31ad516261638e44844f16244258226939b108422449c98c9e0a5417842238b22088a061c0c31aa91f8614a866105e102ce059809c819b02bc06643d7815e0eb41eb87e1019926be258838b03dd269623383a893470db40328eca869b0d3454f497988c21e5a4b9c46d06960eaa452c241046a25ca41bca191d562882392c11d011501961a68a9f00ca36fc0c58ac880cb0d3403240ef93d620dc31386390c7e28ba032ca5b0e4a03bc11f80650482070466c800b19a51a161a28e72868f267c4d1862b134903be1a380ef14b515a608b8120868f1c940328521048208d40b5856902fe0d1c54f8acd14d6)) (q (ReplayFast.packedGroup 6 0x1b7c10080b5004e004c00d80250f5e18dc6f240b5816a10340a787b7029605a40e980b515e60e8417f801300360c0411440b5816a05a636f8201153502d6100814b03a6053c3538363060a0c0403280b504de07cc57986bf0d820bdc4b3895510ca0afc15d81730b3e15dc0ad8811114e05a4154859b110e0964158822e82d307cc1378491126902d6100814b03a6096c3bb87911ad60b042d480650d4e009c00d81eb04e20fdc42385f302d2072c12780b50f5e15dc201820304aa33e438c425591020cec3cc87730dae1e520f5cd6b0f5e15dc13181eb02ae09542f982670ede16d43a786d313f61e1212ac1cb10c21dba0f5c57704aa072c0f587bf10b2056443042558be6099c12a88ed108109562f9823905823b52117c4030fcd0806353822f08020804111c4e50816095a100c22f0802052c13985a703a6053c3538201175e0bcc11f82c10fca163420582a8840308bc205822f0802052c0a786a706020a2c10089c70552242c4438e2709160fd4207882d12aa247c3f3825504450a2e0e9814b045e09cc30085a70d4e072c1a687c50802378412bc7a10f220c243ca422f82960f64770420382ae056442c41d38296074c1018401045e095c12dc14f0f6d095e16a811d05161e240798772845f0094009811f045b02845ef42038852216a0a5c14b0f19074e0a5878d0dbe1ebc31b814f004e004c00d80251bca04743b987b701e61e24160828a829f053c3d986df0c421eba0b9c36306c2091c15d88bc829f17ec36f8173029e074c2008203040208b444186a706020fd4205840f1236239c3f1830904ae250c713848b1052088c4a8420188020824100422d8dbe188c0a781d30802080c353830110fe0fd4205840f122a237c3ed8df104ae389c24588251296088e02e832107ad080e483862311fd074e0e986230c4a24b20e9c95b0c5e24ca0a7c1d3029e104420584050fc60fe44998231120e246c4418431015e095c3fe871a829f13940e9814f11cd074e272806502e617ec36f862503a6248c2008201081e139420584010026009405287d511ae0c041fa8911040608bc6aa42038026006c0b5822c83a7074c20584051dc1074e36f862502e6074c101822307b223ca111c06502e617ec2008201081e10041fa88ef0026009405284e5060a0c04111881b0d7e23ec117c32117c1088e01380131d1d080e46a84011199074e2e186df0c4a1684353830903a62352100c5a706c60d840098025081e16443f285d90512028411141d38d4e0c241de857f09ca01942d38013004a103c11883f50f9221b405288d104020eb40e9855b09062fbc6648bde83a709444fd41738bf6052c35386df118a22d43118401117e22bc272840b11720c24455414b8d4e1b7c166814b0bf6189c45a896312be102c20084e511ce241c18489428297052c3d9414f8462250c353802700260c24483858f0b7e053a0a5c6df0c7e35b40b9814b126e25ac758855f0b7e1fd20a5c1731ada1a9c20081d3045e102c3d182a907ea0b242888eb11ad2186c2af85c10ba610bc20785bf02961fe4155825b103623ec3e688ef0406224212dc309103e24e43ea89111132080e12d8159015e0c8410182328297206446688d70f92234444688db04b605642c080af0b4a0eb410182a7029508be0e986df0c7a1a9c6f88e0283a71b7c31e830506060c04713858d0916103c272895f11fe20943ed894b07ea34042c0825b0b46056448a889f015e080c153822f0d7a3274118887e82e735b436f86a70b060a4c200875902e6257c20584e5055105ce36f863d0d4e0d8c18083f51b9a35a46fa85c1081e102c0b9848b09ca14620b9c4fb02e6237c40c88cd11ae2344446850d0b020eb41018cd711b505ce6f8850d03a60c2442a881f12721f5448881731131074e426881b11f61f34477889102e7074c2d1805d015e05ca3acc6a71c4e102c1548df50abe16fa154c8eb128e0c2448542938dbe18fc3538305060224dc42982930552243c2d287591c4e08c42df86bf124621d42c789270402094c479815b0612235420887d3015e363a3acc6df0fea25aa2c1cd6d0dbe18fc2c1896b10a61ffc3ac87f58fea248c272c4e5197105ce10181728feb1204013801314851d6615486df0c7e1a9c18283011c4e08c42df86bf124621d42c789270402094c47985a302b60c2446a841110121f4a2c1cd6d059a1a9c18283010eb2102c6fb818919723bdc200858304621afc207880309a2315c14e87f5061235fc485845f0d551fd642487f511b621b43e485a302b6094c05689ea900723dc42a8803127221e43ea82a90b46056c1008253101333fc0568cbe8b071d646fb81891ada32e477b840b059a1a9c1ac801300360c042078231080201bc40484d118ae0a742c183090646242c69d86aa8b072064424886d04b6160a404c8f710061f546ee88788eb335b436f863d060a0c0c4af885d101210041fa82a911fe24542d28e07127a389c2c68825081e340412d815703a61f6c44f82030eb22bd2703c6df0c7a1a9c1848e038816237a6fbcd6d08161e4420086a70ef61e5418487a109cb13946f047f990060c243fc4df5859638226f8c93d061223fa6b6cd6d0dbd232617f83030b360f3a45ac9371192231431288b492d725ac4ad8647126525ae31e863f1259258e4b186390c5a25aa6f4c5a90b8e) (ReplayFast.packedGroup 6 0x9543db81f30cca19740ef86df0d4e1ebc12b862b0f3a0e842a940fd8eee019c182830101fa019435f86650cba342c36f87af03c605a469341e38f6e372431587090e4a1e7207ec7770042377c0f1826f00ce0d8c182801b0602193c66d82f7198a1c2407e41e386c60c1418081f303ce03f20efc4e10a9d05a603385970b26009c0098683052e05420b2cd63029f39446214067829e019c0138013003600943d981690cd205920b4c0670f66009c009801b004a1ebc0b4878d02ca195c3db82ad19e505a63d98067004e004c00d80250cda05962148de4818310bc21880c10f3105560008ba8816b047c66340678f6602d4033801302aa0d646598b4e82ab0bfc009801b060205543a440cd886a1dca010c3630026008400d80250602059c0b2851680db1ddc3d581df0f19019e03387b300da05a403687b300ce03320b4c13f04a503363d584cf0ef501b63d980b50c3e019c03681e302861ebc469878480db1ecc6e1827500da05a405a861f060a0c0c3b7878d0f421e9412e857f193e1c8c38b872104a21d3c3b08d150a021e143d785910276169c2b9877b0b821782036c36300ce0d64277828b019a057c03682ff044a388c0008c2918de39f463242258f66019c3d08169044909d60338dc3019a01b415382bd04e908962bf84fb016a0d8c01380130036009428b87a50caa196c64f87af1bca1c7438b82250e9e264a13ac15f06c6006c77988011a8e09d2153c01b00ce370c06682a70b4e09d4045815f00da06fc25481c2854f019c6e187b3016a03340af806d003619c42d482c9054d0a2e3d980b500ce0a2a153c2751de5094e3d084cb0f55058e1928d4c82c310dc62a40cd80ce0d8c066851b02961ecc3db87810f561e9431186c30ed21ca43a88dfd0f42078c3d78d4d02861e12066c0670f6602d4066865b0caa12bc05a861f0b52006c66c836105fe009c00980250f021eac6f287af0aee058c0a581610f4a181c27f815b0b621d346988dfd093e1e84129838f178231ac54f857884a70c141818abd0ae61094411416386c60c1418080fc82c315dc05a861f11fa1e240a587a50b621d346988dfd0f42060409f877a82970c14180816281fb1afc28c40cd8f021e3403387ab03ae0d343d980b50b520c1418180cd0c0e15cc2308067016a009c009801b004a19e46f2858f07ad03363c0878d00ce1eac0eb80b5003633640368363004e004c01280cd02aa03f46f281690a321e9427f8c3b08aa310207ec46f016903360338b9f051601b45fe80270026006c0128bfb019a262c6f240cd86022fe417f8bf706721e4430f84530ca60ffc2068ec50f5e1e543b780fd13d9019e3d980b500ce11ac06640cf8476360a066c35900ce0e941a880cd055e019c05a854500da02d430f830506021afc3d2878d0ede09bc335865902fe05843d787b702be09942d985c3054e1e02066c35900ce0e9401380130036009406780b5059a019c2a28161060a0c0435f80cd0f0a050c09d814a819b02d430f82531a2a1b4c3a780cc855f0d6403383a5004e004c00d802507b23792060c303060203041f442a78d120eb20b0c30505fe15d42bb857f092e2502066c5b30f5d019e0b080cd055e17ec05a80270026006c01280670ce6033e6f2840507ad019e0b080670ede0bfc180835300b602d430f866907e61ebc3cc8577019d0586157830506021afc03285fb06c60bfc009801b06021e943c8870500d60a9c0b082750a3e1e0428181eb18d505863d285fb0606006c18087730f9605843cc8321086e31da153c3010b5a1e641908ab2819b0abc2e185fb016a187c18283010d7e01941b080270026006c012826f0cd619b4066870500d61e943d78de50aee16c43a683c3054e0eb43b98781146e09d43cc844908622b02066c0b50cda19ac13782af0b86187c18283010d7e019417f80270026006c012835300ce016c3d287af1bca1dbc13289930e9a1d5c1e18d05054e0eb43b98781146e03343cc43ad8a063462157c0b508060aba033c2ff0602019c1a942af875a1edc05a8651055e1ebc3c68b5f0f010eb6036801b19b2057c1d687b6880719643db414b8296187c3d987a50f5e1e843c6877b0aee097c26884770b6635d424343f786b20c0419b83a70645078e1b18359060a0bfc2c6813f1db9055623884ae80db01b43d980b502aa078c145870483c705ec03641558a9605ec382406d8f6602d40aa87af00da1c142a58da280db004c00d806c82ab1ecc0aa80b50eee072c2d7857703c619e4338846b07ee1c1402d888083c71ddc0e58305060215042a584a50e0a1e9402d8ba082ab02d40f181550f5d078e009801b0cd6368c382806d999e01b20aac0b50c3e1ddc0e585771bf61d343aa83c30d3a05540f881e30f561e040ab86c311021edc02d865b095e1c120aac777004e004c18089f3029a05540ac82cf0f490fde182830102ae05643c08ca50f490f6620383d7884a1e52145c46b095d080e1458202875b0b2476a4313805635ea179c2c113910ae613687e0833b0ddc0ce42b1809e0cba155c36f1da108063188200854f189415c429384e61802145ccb71941096e2c5869a84ab0b0443140b58bb602d2117c3851d7508a62588484840700fc65a42018a4228e20f5cc211915074e17e8bc882e7166418940e1996e03820b4c30506021afa0a7c7b3016b))))) (q (q (q (ReplayFast.packedGroup 6 0x88e1bc833d1c4a19f46a587031b5a11dc2c286f902b209fc35482610625081e7128a930cf907c65ff8c0f03be07c2102cce303e71bdc1bc8c9683e3078c1bc82fd00e61bdc6388c1883c714cc60c40cb819638920efcceb169d06b60158379067a352c6d68e250cfa1c0c37a86f90b0a11dc371827f090e03e41898723015e098474e41ab883a058c20d408380860dfc37a86f90d2209fc04280831a8a25240d681ab015a1a3a0ebc4b9034e29e20e2c205040e19ea0b4c3b5076e256477541638b32204a0b0c02b0621052e1de831a827b30940008ba28277189c31689e4823712c429384d881fb004c41c8ebd0c3103361b6834b1a8103060538407013d02c61bc8d251ab501b622a8ec480cf3844013cecf0de900960af85188043011c1c4401b8e12146a009c0130042006c03680250f2a004c03280670b2a349c0138021135a1b7a036c40102d100961de86a7004a006c036840f0162095a036c025003601b41fa80c101620ef401380210d4e1b7c3d082a9061218b447140c18042006c03383030602171c3f440b1804e008436f86bb0026019c2c9814a80db00941de80130042006c0b48418804b009c00d840b081a009412e825f0fbd0096033806d004a164c3d04025804e004c01086df00ce0c1417f80250c5a3b9c4a04025802601940338d27004a251a036c01300ca019c03687af0162030469340b180421b7c013862d0f6d01b63d785850b6a1d3c3698586804b004c03383051dd1004e01086df003602c40338013004a03343c687ab00da190c3d784010b16103c69380a5047e336c2318a6e819b019c10485971a4e01b601086df01621e343d586310f6d008600d80670c3e1934013813b04be00843db82ad05a21b543a88027023604ea010c021004e019c00d8663016201b2010c01b00ce19343db813b00421264013801b00ce1934331861f055a04f406680fd0b8a1eac3c284fd02c504f601382ad0276187c3c2825f166904ee00d80670cbe1eba036c06d0276033208dc25f0c3e046a010c01b00ce193433180210f49006e00983591966006a07ec0670f121eac14881d70f0103363bd81dd0f5503062cb8784803702c4033801b0256033406085eb1689030606680b1003604ac542806706c2349c3ce87b701fa03043d88a8081fb0c1418185e5168903363ce86df0162006c0958067004e191406681e30c662a140338d27084e242a066c6df00ce16540b0402781621e3200dc0cd0026006c032834d0f5612bc5428dc31cc614cc59d401b804e0094009801b1bca03f40b086df01621e340338361060a0c0c2f28d270b4e1ec43db87af055a03041698a810f2a038c464813c82c302c43c680670c8e18cc3d5814b9bd21eda07ec0b10f1a019c2f5858b0dbe19143d740cd9dde2d12058c0cd0162019c0138013003600943ca814b01fa29a413382f30ede1edc0b082b905e21ebc30f86650cce09943d58de501820f543cc83ed0f220e3c22e811a82c3033403380fd04ce0bcc3db814b01621e541b083030602091415f8c2f0ee60fa40b0879881fb03f403380b10f2a165409e414b81fa019c05887950b2a0a5409ec2ff00260c0c01287cf079d03f603380cd06b2004c6598b45051a0a5c3c4877b01fa04f417b82bd03021e0209ec297052a09bc71a40fd80ce02c43ca859506b2004c6598b45150a349c3db82950f0a009c00d80250cce19846f287af04b215f2066c359002632cc06682ef05ca2d12066c1cb00ce0d3406685951a4e1edc09e80fd03e607c436f8013004e18ac27c87ae827b04f43ce40fd829604f436f80fd0f39052e0e5834d00ce03342ca8d270f6d04f60588795029604f40e586a7069a019c17f8303003616541e78d2707fe07141fb88ea8297019c17f802700260c0c0f881f3019a16541e78da7052a340a09ec5fb0dbe0d640098cb3027a18a40a582e3169d052e36f80b100ce0bfc181801b0296077c6c58595079e0ffc0e241df84b6019a0a5c013016200940a58903081e08b20a5c6a708020ffc1fb88e2827b1a9c058806705fe0c0c00d88ff0b2a0f3c1ff81c507ee237a07ec62f0f550336058879480430c141808021094902c607e8067060a009c00983030036009406686df027a16a42e382c104aa02c46f281df0f56052c320857303c7162c3d741df89f6019c2e385a9060a0c0c032850d0ae61e942c9858b0b2e1e843d787850de61cac68440b180ce04f416080cd19b610bc07e83bd195e11043b987990162078c3d5816903bd078e033813d195e1dcc220879901620b040668cdb085e171c2d480fd060a0c0c0a585730b16077e2dd87ae8297019c11a834d0396076c17882970ef504f606686df00ce1edc0a587ab0c5204f20a5c067060a0bfc0a585931dcd052e1de80cd02961e7435380fd02d60bfc009801b0602095c1d08cf682d3088c353414b8dbe019c315813d84b61eba066c0fd00ce009c009801b004a199432786670cc21eac3db8de50f5e098c2bd80c1056e274c3c08789057a0a02060c0c1019903f61de8067060a0bfc0138013003600943bb80fd04aa052c3db81690f5613f40ef861f0cce19846f287af0af616c43a68d31078604f43d08593159a2b3c2f48496827b052c3d2806704aa1edc00d8be9027a1e0411581e7057a3b3430180c10115077e03386df0c521fbc3d7416980ce) (q (ReplayFast.packedGroup 6 0x35401b800905a2061c12c853517122da41598b8c84b3002412c82d1871a0c7c21940d580122b8c5c480d506b1081e52a8a5705a10816231860f0f2500de1038037001208145ae422b879639c2103c037098e061c18f80b700120e341038b2f00022934527843b15b5081e0048b2f063e02dc004853715c500de0048b891b8600dc115833d030e12f427d800906f20bf452e8a5916ba2da410385210a6a2e341808e1105a22e0c372860912390c0619e837905fa0b4437b42658bce0a8a115c373092623a40048b3c806f00dc0048b2f030e0c7c05b800914be10ea0c3c0091716061c18f80b700120c041158b2f1712314401b87bd04c908ae00482fd01ba08aa180c00906220c040308b88862300241c6836300020c445b4436380122cba188c00905fa14dc115c037067a20cc5c44187830e0c44004822b165d0c8606a880e860300245ae42d1805607fc18082d10dd1056e260815a86230c440048b8b00120cf425c83211706131c6e1831f016e0de417e8a7116ba32f46b84311863e02dc00483111cd200da188c03708aa0374004831117150d865b3825716d90d661b987f086a314e46c4432781d62432117c2ef0c1208bc33b8365098a130c2dc859d116d07de12b81f715cd0c960e5834d14e10c2629489d4832b065469442b9864e1462159c25700da2e0a12fc339001235bc5648b86845300245c441ad9a6a38ea0c3c0091715052e29a86fc810b011c34886e3010a0ae463a40d188b634f437b82b3085a12040a5403795c6002646081ad0012034419c830880130c7c05b8009035a034419b8339184e018401b8186835b0c7c0048165016d002600480d1067a2bda0c3c815175905664ee8ba681a3034470e815881a30344745800917b90596672834f1a7e04fc39d415980122f540048ceb06f20bf40b78bee81a3230406884c700120e3400081591d162e5a0acc0d100c2054e7458c1e80c3011c1bc8896808b1b6c3718e1900560114370815300c205646af837901f202bc55584ad09350346675800917dd00be34986e50dee2a9c6a54009863e00d40048337016e034406f802f00f1034619b838d063e3354520400982ca002406841658012384c0b28e6b06f20bf4613816f8a66061a0b2ce6b18d103467358035019736ac625404d84be3842004c04d071a00240658db91d162eaa026c38d0012032c6dc805b063e02dc49f80df1bb20d74460802f01a2114c3a9812b01ea0afc63a86950d221b9c37a8d331a96126429081650a3206fc384804d0fd903461c68ec501a203d42a881650ea625bc1ff840b015a272c51789de81a30de41c683931d8a1bd407a89290ea6380409040cb8012020e1bb893e80fb1adc65140099182384c1c6800100122efc5778ba50a66314406540099c260de417e81ad005601f40b28d4b1b5e1c0c0048e250cfa05642d183bf084e36dc114816e80fb00ac27d832518862a8454e80d10a42361c0418e1100fa30f2192c4fb019614d4290853302de326c708807d191d06b657f8c93163905be01586f70dea07fc34886e3035a34ac18788691a660f0435140cb86f20e5437a86e301f21c0c37c827f0056386c6d680af02de032a03ec07d045d0c867168e1082b7108413a40d18056011419e8379072a337c712867d02b61bd40688ec4840f081c381431b833638a2189c421098a09d2188cb5d18b20e5a103c02b067a0de46d68159040d0c266758c68849b00045df410f849a091c0878ea8860b0ef44a243039a921ec2180c4bb0dd10bfe14582d285e717ec4b842d39a8e333413a42d1861e0c342c283bf08f103961a7803301c90af629e81950bce3372072c3cb01ca1b4403888a90286029215cc0f5034621da15bc28b0845004e00986d8855f004c26f42ad8026142a154c013116502ce00980b28187004c06142a78026334214bc0131d050a4600989f0851b004c289428b80261722140c013195109d6009836a8263004c0984029802600a2135c34f03d1098e0188da900320394034425d813236820fbc929032f116c37a8b00816f02dc5a7418f86fe14bc22d8db682e314b413140b7816e0dd46e38c06816f303c12e80b718f22f3205bcc0b02e202dc12e819705fa0dfc63886930dee21a46a581a30a4205ec0c781f6832f00b40cb8c5684bb303c5ff826b04ba02da135c171005a385c6034265972a330c70642638352337a112c2250e9509760f1825d04b1097e48986f4816f02dc5cf425d8672302a12cc3791b9e23d212bc4bd0a7208ba036c0fb00d902de641888b04ae05c40168a85071a096470b8001181a30245fb8a7f0a66062c25b82fd06f202dc19b86c91b6e1cb421484d684b30e340b8847f1809095e12b825502e2303c6728c1b05fa062401c837509aa12041a7831884af0e3412a84c70002302a12acceb183105c60b88af884a70ee46d041f18b5614720b8cb4f03e238740b842518c9e336a0adc70302b60cf46d68ac704c209aa0b8c171169d08b64fa809082e3302c60781f1045a05c41288c1b0a4a3062128c02b0a42072c1bc833d05fa2a1460c852f150e2a245418c1d04a22e7c0418d731c22114c6388c150dca08bc66580f884a3063c0dc8a2682e3072c605833d06f201cc37a86e301f21be413f870300560c4c6d68261015e05640b8854d0d5d08b649d81f084572e54112cc4d0d25) (ReplayFast.packedGroup 6 0x174c10d41b3836e06cc02b80c3065d0b7e12889e30c4a2782128c6410c5e279a10dc2e30fd5082e1bb8b4f0a0e10ea0dcc1b916f5074602b835882230f1c1dd40d383b607444bf40bf85de276204bc43b043a066c06982a105460aec04b853d09c60c6c7498287019e09bc0968b1a812f10ec0cd821d01a60a841af803b025e12f427880bf0922059c43980971a01034e21d821d033613ac12840bf897a351c21d821d0336082c15180bf004a0daa05fc43b0336087415182a10576082c069821b05be02fc0888338887733ac5b044378a22321c41c4253809e0f5401888a30052094c4ac4435809e0d2420e832f075e22b2219ca7b009e0f54018806f065e04d40618e74813701dc02a809b054d04563bc81150eea07343be436b801e029a060ce270f59029e01d80a70182350c2518cf10292006444e40c587ce031217fc78b0ef207743d342b1807612f46a38491025e13ac15782ff0516065c1b580a4801f003c55740258fb209bc012406b809e0d2403583fd05610f061e084330c8618c44f3443393be18b44f143f98d8e0d541fc84a2886327844ef8639136910b63218c468853013c01888c2884f003c7434425801a007c0a64409876a0ec420b44079cfe00a20dec2c70379100e02a8cd90a1e0c7a09dc9e902763a344db44019312213c4c343f7866a0fcc19842cb859603f21f4c3e5083e0cd4286845085b3143416c43d9879a028a1ebc9f9142628b43138a1087ab16b472643cf9c9e1e0a169c47305a626cc0ec89948797305c64641cf9366267c0e789948787375421d43c1936a26dc31489ba877f02343a043ad82ce06fc28d4393952e278a012c0cf004a05fa163c2cb058e146a1c7c3ff065d0096656802486d70f1c6d04363828607f21b0c057066e1d9a1acc969065d0d462758a0116620a2c00f814881a700ec0e5834d0436027c06084a301a50cf674a8a33145218b4507425180763a1c128421b8076005c011809502ea052410d824f0366217a06fc19101bd0ce6127805707c6257406242518076350c68b80a707e203041974201943220dc45d82010c6a287a116c17900ae0a020dcc45508b62fb2089c53d036e329c16081f481bf14f40db8ca7058207e205fc1b90eb614f465382cb10a2064405f8077097a351c0e5834d0226183c11680df1cb1044e01d82cb0322044c1548e47027204cc278825103e90c7e02a8e7307e60cd2188c1090c26113a180c2cb19b50bbe4ea863513ad0b66223833485a711cc4c142d181f6115445842cf869236ca159c355049d097e1bd837f176109660758d2082531024094425780960264014422f833623c2115c0e30453066c04280231d25088e08485cc84230c4c1694207801230e20fbcceb029507ce3ec880c837727dc0ec8a1d1b7a287a09fc0ff015604fc66e4197812e108a0c7cdcb1711061e235868c813700a41dc809a829700245bd40e7854e004c4ff40df81ce368206ac243059e0842058c0e3045502a60008ba4810b08746a1407384fa1762026ceaf19b1011665d821d01be354a01bc19b06a100be0f483ff12010026026802f001200dc03981f3005d00de01b8045009a0cf406a4037808a00dc0c3831f016e00241b1875d17050116026833d008901ce03980618a5e2e32026c037063e02dc0048061009901b6398860f13990136054804700da00bc01b81cb069a061c18f80b706f203540a5803102f603ac034804d031e118c0cb852f19be02c40d183651aa2352c16c86f510421114042419780122e320c7c0091705013618f80b7006e05ec69f804c829701b405480d5005e002417e8ae7096e063a06ac03703960d340c3831f016e00242a082ef08de1db41178b82815301b401b8187063e02dc00480a9001200dc06e8b2e81532b4c3ae8ae080db002418f80b7006e0114030c3370f722b8a022c2fd06f206ec017c06d01aa0ce4004802f14c2298c1808e1116022e1422d81f7172100be01b8187097a01b406a81cb0056088c2908061005e1bb40cb402f805e052c01b8191030e12f403680d5039600ac11185210672018418f80b70012097c5c38d2b061e2d041de84810152038c41f821d09e2183c435402f829600dc0c3806d01aa072c015822306720184004837905fa187c12b80451a560c3c6558207005d052e01b8187097a01b406a81cb0056088c290833900c21bb437a8e1080db0354030803703960d3418f80b70012052c5328ae500da2e140fb8b9108b63b1407a8b3f1c2a037c16c812083ef002453280d50672018401b81cb069a061c18f822f016d052e06a833900c200dc0c3831f016e002425e853d01c201b40fb8ae081c314f425e8d4701c101b6030806d01ab002418f80b7030e00dc0a5833d01a9052e030800904522dac0048a6500c200dc0e5834d030e0c7c05b837902962e14231822f1722116c1c986f50dc63494699835b06ca108420f8499063a125474c8730845f118c2a0822e8297052c0304229806e061c0048379129a12f429e814b06c2116c494867e8297011c70886f50d22245a06ac14b129a293c06a414b96d61cbc57240d5929a038456d4061806e061c18f80b7001208a40c880bf165d01360048b68806f002401b80d516ba01840c3800917120cf4004837911ea1a4402686f51706052c12b8b8c81ab00245ae80d500c200da06ac00916ba))) (q (q (ReplayFast.packedGroup 6 0x36fc25e82d505c2029c07e80b301822d0405e80f0818308741b540a7803a1e6c05380bc8137025c21d82e303bd025e21d819b001e356425e80c5012e11cc675802f013613cc27b84030bce030421183b506aa033c14d8355019e2c64229821702fe203c197840d024203d459b8b3b15aa22c459240cf851e00443ec80cf19e215a2060c4bd033613dc6bc80ff0221026e04b843b0336003c6ac847319d6030404d8b4101c62c6404285d7032d0306248843b018a025c0cd800f1ab233ac6df812f097a03042f38a0109c203fc6a389590ae63ad41dc83b501fe04a4089840b06560f0414886ab0535044e19789c1136200643218113138608c414d4129866e0cbc00c81130536050c11882d30781044e14786ab02921fbc1e040c1892210ec0cd800f1ab202ac4ac80c104620a7c09d40c1853a1aac094813a815702ac35680c0822312f40cd8d591af2007c03a8cbb1681025e062843b0336003c6ac8097013604442f38423077233ac5a080a7843a029a088c43b1b2e10ec0cd800f012e35645a0821d0545026e21d819b001e35640628c47097a35e4153801f00ea2d043c587791b5207cc3504097818a10ec0cd800f1ab212f404b84f309ee17bc2f380ef0136256421183b506aa1024678880f066a143405fc827152e12fc32289e68137003400f8681029a1f6466d4097818a10ec0cd800f1ab212f404b85e71402138468f8d47027e36844ac83b91d6a21cc04d8055037a0a4471880bf12ba0ac205fcceb0372022a04dc4e11402066c25e8e1701361a1c11b80a59c620eb204dc3c119b614543ec82c2812f025c21d819b001e35640858959013600ec10e829d0bae1aac2118197022204ec1d884110149026e007843b0336356466e810b12b2025c24880c5022610dc09480bf028a04d4067809a825308c4352829d046e175c14341139b2e077c08881130372281a089c6a5082204a2088c9c5137a18fc4d84097818a10ec0cd800f1ab20cdc19681110bce28042708d1f1b4204fc4ac83b507620cdc04b8db508290446007843b0336356466e810b12b2077c0328337065a0cdc248819b022236841da83b1082a025c07686a4822317442eb813b04620a72085c00d003e0c2c17a40c58876066c0078d59097a072c29e82bd11ca35941a68d471b42280470b83dd018a00741b380df81fe04445a040c5897a14f46a388e5057a36846b2819b1ab2256475a83b9018a0cac14081fc818b12f429e8d471b420f74500819b065e0064062851b036e06cc1438217053503160cd8cdb0d560f4c0894097866e104a007c43b033612f400785e709d6139c2f68097052a057400881670a3609bc0f3817e812f10ec0cd800f0bda139c1bb809719b60b2406f87d903a9025e25e800f09ce351c21d84eb0bce17bc1ad819b025e059c04b8dbf0ae603141ee810b019e1f6450d8d17065e0ffc21383ba82170d6c41a880f071e0eea062c0970876066c00785ef09d617b407784e7018a0f0462383cb13aa26cc0ee899481df08c42df8010818b10ec00785ef097a139c6a385e7025e025c6df857309d60d6c0cd80c5016620d440783dd065e042c1dd40c58876003c25e84e7012e059c275822f013333c40954097897a003c273851b02ce351c21d85ed09d6179c2f7809706ee0d6c09781cb14e606dc1a6868700ae093c2b983e701320cbc1dd83ff16820cf405ecb3b08b62d02007c09706be10ec0cd812f097a003c032853d09c602f410f821701de0f3c06285110a1a0b0409c870700ae04cc0a08406818b12f4007853d087602f40778289079e14e41188217043e138c032809706ee0d6c0cd812f0166176441a880f0ae606ec239811f05aa04741fb80c51ba506ee0328b4f05aa0efc5a0840101e2006c1ee8355037e0d1c0e68977133503be00780bd0876085c10f84e30a7a019404b819b025e03bc2d485110a1a04e40a087d902fe3bec3834173932a06044d441398b52203c67a833507c60f7412786110ae503be0078539017a08c404b837702762d0205fc9f707ae03bc00d81bb03b2284c31b8a20817b003c271853d0a72019421d819b097a0044105826f017e02ce3ec80cf02fe32b40af851e8037115c22d8c36801f025c1bb835b06be10ec0cd84bd1a8e13c4248800f0412085c0a18139028e006c1448aa30166015c014822d017a0acc0ae856d02e625ec1fb851503ab2d7405ac0b503a902f66a382e505c6212c239815d0ada05cc20b80bd06522ada116c4bd1a8e059c2ec825d049d006e21d819b09e2003c0a381390286085c10484bd1a8e025c1bb835f003608b414f82b38c0a182c6d08057005202641db82b2853f1aac14f42d38a2a0b0e5ae81db930207540e681db134108b61048d4702ce146c11682d30cea19c420581d105860a7a169c4730462285c6238b81182e0b4a116c22d0cea155c338422d8462034e1008b40803710ec0cd84f106c6003e21d819b097a006c6df800f004a0a8a05ac0d3130a07344d0400f86ee2d3c21d819b001e025c00d8dbf09e2124425e820b05aa0b8417386a5016a02fe35582a0816b351c02b8167049e02fc08e80b5118d02fe5f982df017d082e21d819b0545022e4d989d50c62276a00dc43b033613c425e8d4706be072c1a6820b02f2037c116817500ae026405d8da101160a8415185d300350b16171829d058a) (ReplayFast.packedGroup 6 0x2ae01283531321029611e824b02fd026e2b0856b0be9026616487f280d300c4118868712c209e4034406380c6368204bc10710f501ae0cd8bde80c700c40be813504ae39d2006cceb001900462d485d10ae60ed41d88418801b00340084037880a2402012c33703d2290200ec9c51386270431a8c80802307dc5b9400f95460eb2006c00d17d6007421d800f006e00340cd847300de009404d801102f627bc17b899f057605ca008c19b097a004418d87c3033a2d3a012c00d069210ec0078037003a01bc239800d00c605ec027806b0062066c72d83d5025e36cc197809709e2009428781cf188d01ae006803100d5025e2f785e71c710096278850d07ad0076518800c801f00345f58025001a003c21d819b1ab212f400e806302f6050c0be82f705762a8c27082a080df0f2c58884571821007621d819b001e35640128473001a013c0188063028604d4713806f012e094c00e8de50f161eb432283ca812f179c13e829c80df066c037817702fa0262037c03100ca0d3417f88a280c710a40064025801a2fac21d800f001a009403180e10062013c1ea83c305aa025c032806f02ee026602783d506920742037c2d50062066c552834900dd025e0cd84bd014a13d2031c00d006233f4031406f809e0f5425188cb00dd018e21d819b001e3564031800c80e70774623406389220094352804f07aa00c4484819b025e0d240758afd086a0cbc10e820f04ca058a012c03102fa34740be821705c203a413d401f81b2018c6d288ca801f003421d800f0062013c39a84eb06b60f5425e83490946074419783dd1b421844039400f801a08dc11c8031009e1cd41af83d5069210ca006c43b033604bc25e800f012e026400680370166007c27984f700ca17bc2f380ab01360092055c0cf07ca107c1aa8d7902fe1092012c4bd033613dc2f385ef09e60194097823d042e15cc68b841f07d235e408884430429007e1bb8099001e118c5a7400d8132025c007843b033603046ac8dbf001a0094270801f08c617cc17b8247057e0f7c06f8450803f066c6ac84bd047a0b8413780df1af213a408a400d8876003c04b80c11b7e066c6ac8491013204bc25e800d0d4a007c270846307be0d540bf80ab12b20a5c06f813b151d02ae3bc878b0eea02ac0ec8c46803f084417f87a70f1610b43d6400d81ce066c6ac84bd047a08e411b821701be35e4006801f0ef21e2c0df81490d421b1c62387ad0d5a190c27087a68183026404b800f097a0d6c1bb84e301822a8c078846305ee196c4bc40f188760b845a740c189c613ac1ad8491001e03041ef8d2d0876025c6df84bd001e040c1aa817f03361a9405e8c4701e2076a081c2c70c261142078c3551a8e093c3838c7b0a2a0eb2060c43b09d6066c10b82a2817b10c405e863d0c86279205ec9b70c6a26e204cc097001e10ec0cd812f097a026405e84f309ee01942f785e70182033e1e7857281830f9420f844b1af2112400a82d8817b10ec0cd80991ab2025c0078dbf017a009406080cf05ee091c15f80df0b99033e21d800f012e02646df80bd004a030425e80f081831384073819b097a08f4170826f08ea037c2268d790a220452012c491033604bc25e802509ea344410840bd8206003c04c843b0336356404b8dbf019e02f4073810f09c2039c25e80df1af2030408587790f16090c2e68c47054a1a82081c43b033602646ac8097001e12f46df80cf017a03c61e780df04460302073ce4f01cd02f609780bc819f04bc25e823d047208dc07380bd09c2033c06fc41f13f9033e6bc810b0ef21e2c0df86a1188d02f624884bd042204fc17f8c46813709bc117409986ee2d3c21d809b1b7e003c3da835b0132088c05e80c180ae0f7c22582d9089102f60cd822f042e338468b82d90f2d02ce11883f90021026621d809b012e36fc00787b506b6066c09784f10bde179c2b983e506aa112c1888103049e08bc170809881370ddc5a7843b012e36fc00787b506b6026c309860f1b420f941aa844b0206093c170843b001e025c6df809b0c261ed43078da107ca0d541ad844b0206093c10b84eb03361faa04dc4e306b612f40b389710a361e4c1524097801e072c1a6809b012e118c04d8b4e814f050c151409b897a14f46a3807506ee256418989ff11c9025e21d800f013612f429e8d4703960d340978097057a23946b28da109220f9420f8211003a037a04dc53d05ca17b44384097801e10ec0e5834d169e0d6c25e853d1a8e066c097809709e229cc2f785e70ae60f941aa844b06221daa04bc4bd0a7a066c275835b012e059c4b88449058e0634719409785c6184c30788dc801f10ec0cd84bd001e356404b809b014e11cc08e82d505c21d146df80bd07e60d540bf80b3052a38c400884e1075902ce04d80970876066c0078d59014e11cc17082d519d636fc05e83f306aa05fc01780b308a612f427b8cdd090214840608b37018a07b45f340c580562b5205ec4a3065a0742059c337065a0d82053c43b1b2e026c04b843b0336003c6ac84bd1b7e029c27b85e7052a05740598010814f10ec04d8dbf012e066c0078d59025e12f4248884b014e179c50084e1052a05746a38aa3004a05240b385170ae60eb400f8169054e0ec420b827101b60bda053c0a7169d02ce13780b2814f026c21d819b001e356404b84911096)) (q (ReplayFast.packedGroup 6 0xfac1f8847b002206aa053c375062e0d0c66a886700ea029a037c06f13a902ae61e8c8f016a02bc0558c84816b222c5c140af990a30545c180091a6e31da055cc67162e000419f8c931771029e027832f014b013c1f88e7f0502397a043c1a9018d004614583eb0cde173c008827480e7070c5044069810e00be34c89ae804f0dcc433888f1d7d007e0138459005e01a4006801e80d3009c0348459005f00bc4ea4069804e00342948acf0405009e0138c85004e006c30f806f08e600341848c90804f006c0138c1280c73b4c30a85d104e9009e013853508b2006c30f847313a9009e00d861f08e6009c22c89d4804f006c0068529180614a449d8b528037006c62a801b1b2e2e0a00dc02705f601cc00e801a804b0bec00ec52b070e075a00dc02500d2029400d806300e6007461683870bfa12e462687130e7210f44028508814b018c012807318c60bec6298387032a068c25c8a7880d3018c03985fd003a0154034801b097212d2034c0550bfa187c0068b130c36278a031c02518a600741a6802515760034034801e804f318c012c063004a01cc22c8027072d018e00e861f001a018c30d8b9d020a1d6c0048c491b2e2d8a04dc34900bd018e0318072804b009403985290bfa007430f800d19d6026c56c80a713c5026e6758b22804b009460f8ceb0322007402d80730a5211642fe861f001a2da4015833f148e1bdc37d81ff0e220c3c24084f10bb61f5c04d864914562894166835303f2346c18f402580e6007400680251b2e14a42638dc30bfa187c0528ad90092278c744861a804b016c6cb80730a52131c6e1802516ae00ac19f8a470dee07fc187848104562cca012c01d0c3e0034171819500d22e742d38e4f004a0d4c07940a78c362e74082847c814b0374525806880e700346758b8a80d306540da81b1031a1d0200ec61f098e370c00e40638a5238ba022cb2f05a22e0a00fc073014a30e200ecceb003a007c01888570155007600f8069006200740228857014d0076034801f003a018c0a1821d10d61fb42e58015055d018e00680d3018600742768069003e018c131835080d30074069800d018602f43e1801f003a01a41094063817a050c00e84eb003e01a407f80eb016a0a2c16a80630b5a277c4d3896f13a202bc36740bd803a007c034800d0fae0f02034c0bd0fde01a205ec03109da389c34382310179031674a8392818701cc5bd40b589d60a2c59840a58a56322a035c2071861007e00f819b16c1007e00f80d3001a070c00e87d7018601ac052822b19d20752052c00d0fae01ac51a825b0222047c05a8c53092212342f3821d07c2021405180a5076615ca05ac073132e26840c089aa80d70f043f781db0226307a00fc06b01a600340e1801d0fae0314480801f005e158c0888c47016a029446740c581a6003400e87d7018a120407780c307821f0c08b8be68187070c62380c3191903be2c580ee818b070c3eb8b7b018a096c3e18115022f0444039811d023e277c4d3897512de02b436740c58386031408ac0c3188d03160e187d7078201cc3f78687134226140ed80ed131a39244b780c51c4a017457f40f3941a288c3168a2481a72e34006801d0fae034c51a82e318a6045408e8b0301e5045612d811081e725d407989aa81a7003400e87d70322034c1e0411381c60f82069c7ef158a1a1a061cb93189e14b45c940bd9016390a053cb730012314a045c009190101ce29a8529188900de0a58b72803b33ac00e8b60803f00dc0f4401d811600746cb8a510012294a00ec08b0336030c00e807305aa007c0538e75017a025404240bd9b2e022c59c80091675029e03982e10336022c061801d05aa007c018889280e7066c27880a70336365c04584f1092201cc11b86a5017a02aa039cd970116003430d8073040202ae5bb8009170101ce0cd80c3003a00c427884910d4a376c00c88d8803b13c40068db10922124c5208353015627144e080731362212c4a7801d137e002464540738c7a01ca061c19b09e200346cb84910d960b8c08a861b018616fc06940c38c360b8c06182011719030e17188950bfe1a92045cd9701160f54027824b048e365c00680c3014a071c09040c38b52169c171820114cd022e0cd84f109221234006811306d224bc06181c301160b8416a8057022e0482045c0c30115045e39e8a910501030e08984c1033613c4248892f06d2123400686cb05c60454061821b112a051c10b8d1b0392015c19a83b710e5044e006819b09e2044c08b82d503860b8402b84f506be123409081350e7a051419a833107ee0fec05981228243066c0ea41178226022e0cd84f10922123400681170486129c0e1808b059e1f62045cdff0115045e0cd84f109221234006861b0386029c045c0b5188e080400d86a5011608e41fa840b1695044e0cd84f109221b2c1718113022b0b8c27882370d4a04540fa8143058a034a08ac237048a0b8c68980d28227066c27a835f09e21244246800d0186044c44a40c3826a05e439e8175028a030c38341138c36072411c86a501a5025e1ed80968223044412889df0c56278a088c9db13ae18a44ea410f850a0a0a085c4210409040e2d68162819f090406740f186f2097a074c46b0555039e0c581e081c3003475240d98c3e2072067c2490d9903061258247037e07c2059c2a9022d) (ReplayFast.packedGroup 6 0x7c058811500d604442318009085e00ac19f82fb071a0d341ef8355062202a41bf80430212311c01b845b060635cc6be88b10dee1bd437c80ad03fe1a440e2827f061a35746a283bd02ae0ad413082270466036c20b8231141504261bf802b067e0bec1cc80f50ebe1a4c34881ff0dd21bd4621830f09920e52054c38d015101ae004806b1866187461a406b867e0484035810917ad01ae1ef838d000201ac231802b067e038c0a783950cfa1bd41de86910146105c3af823101ea113c32a812482430e3418382fb02b220cc0aa411599d6045208ec38d06fe0dec09e4115803e2d72084c61d17b1030e0da8d0c80cf00345c540458dca03e200fc8c10162007c022838d001a019c5c4833f05f608645c140678eba2d3a022cb4f01620114004801f01620d345b9838d001a2e2423183df06aa0c44033837f165d019e17d8b2f14be036c6388b610d260b8c266875e803f030c058801f171600245b9837d022a2eec0908d72803f2e2c06180b1023a019c0588009067e0d345b98a7106fa393c02a8d231626042400f839502432f8c37a4109847208ec23785bd0211019e19f8b8f16a200245ba8d8d00ce2e12061cb8b01620df417d80c3023f2494349411d816218745c541159b1a2d3a087c1af0a4a383466f8c950de904262a382da81ff16b407f401f8a420e345c1801f1719030e5c580c3165d00fe01f831d092a0fb418c40f186b6371a058c0f10162309a014c029026e3392079c34100bd03c6058888b16b901b61c685210a5e003a035c37f00d50166036805881cb115458b40d78d2206bc6f38a768107175404140c9868203243cf405986821e7c1ef846311360cb4005805911f2129c18c856b06b61fdc22481090c2e1bfc06d8770817b387406940b1816202f2036c06d06820cb2058c0d71c3a2d840588b3c80db0d04251846307be226c18884a101b601b448c40dd801a2e2206bce1d169d03461a0879f0e76032644d805911f103161a08d850e760dd403a889b06263a8a061c043035e357205ec8c116d1020e2eb827480df00dc239806e80f3222c0694011946201e4041801b11160042041c0bd003501e6072801a80d70df45d4404b86f601aa00dc08300f2012c024801b00ca33ac7458e43155224c42a8408380f211fc025c0791a6e01e467580790096020c0048be080970bac1ae801b0aa21e0c02540af86fe367c50186f480f3020c51880d28097006c01b802d00ea019402540378aaa00342a9401b803601e448480ae803702bc03c803717d6006a057c0af00f2030c6758114818730e4057c07904d601e4006803700361eec05785350012070c4d081a5034e2ed2057c07919d62dea03cc079120a01e444580c3015e00245ba40c380f205945be80af80f2059405780790066030c42b8114818730e4057c0370bba01e469f80af006e14c430f89e10fde00cc42b853113c2062c1a7853701d6030c23180f101a102be01b80790066187c0758537069e215c69f80c50fde062c0618463015d031601b85310fb902be5958b6f015e2de2061c61f083a0f242f885c70e1a3674062408b86fe0dec596407980f2054c045407980f2020c06e808a80f3022c01b8e8b0106187c2fc807881172d745c48b691b72020c01b808b17d62e0c22c80c2811736e40418bdb0012324c594408381ae2dea01bc11f02ca00da03cc53318b6278201bc037023e03cc69b808a806f047c04180370f7603cc08f8d3700f203240048b98819300dc08f807901e634dc064800917a503260798037023e03ac69b8469005a1eec004810f0192047409081a902e226840208ead1d9a2362090c00918fd0476079800901d6047c69b80370f760cdc08e8071035226847568ecc819334dc004810f01d610bc02d86090191043e2998c7c819325bc4f18e8b021e26ac6f587690d3e032208fc03717d6034c079411d83d6317a08bcbeb01a5044e19782f9080d03ce646825918a501e60758469005a01d473082eb0f6a012e025807881570bf4089409b84420f6201bc00f19d600da039c00916e101ae1bf8ab4806f2e3401b800f16ba2dec237800d01362e2c5c1852d165e1154039401180122ce2007c021188600845ff81170042311c055811d007201ac1a08d8500ea0dd439d83c9002230e422a846f069a003c0798c44823b02ac010811d184e30e408f82fb0431047e19f8afe823b008408b8c391a6e044208bc02116b903ce29280f2822b00245ac4111801230c207fc5ab066503ce4958e668177000457740b580122eca001c20d0e5a000c358402181fe008405a8c6880e706a403940b5816a008460c40b5815602d4000802101762efc1688b1c817702ec05a802101bb34dc08840bb80422e22025c0eb08de0bb4091812b05ba012c4498131017639d205acc89004302ac06e80ff0042318a017c2fb005e2222010c0ab0042000405a402181fe318c01080f31a6e304a010cc73000202ac0108bb6822700bc3a540f381e62dea088c00918f903fe44580fe801f0d046c2873b0b320f1403a8375091e003a07fc0ff1711041637d8d9e81ff02f4079c0ab01bb14cc3d484b70359034e0048b728187061459740c19aee37043ad40b5816a2c5205ec88b16f502d67638bb6801f03042b987fb0c0a0a2c00786748023393c6ea8010815f011c1c48b2a802301546bb8e7307de)))) (q (q (ReplayFast.packedGroup 6 0x1be0028be680db0014644406b800a308a033c00516f101860028b0880b30014632404f800a3182025c00518c501060028b3a806f001461c4033800a2c52018c005190900b60028c12805300145b74027800a2bea00fc00516c900560028b5a802700145bd4007976e0016002838d002600440ef80068027001c6758005006205ec0c88a75016e0c8446c400780260e3400281cb0022001a009c0131182005200dc4630e3d001e0038c18802b001c5c44013800e00141c680111801001e0098007002a006c1c68005118200446dc8bff139e2e7a00dc8c1071a00140088c14802b00141c68015039600445a7401596ba2d3c002817b00620e340038db9002603ac36280150032006c2928061171622140fd81b70165006e00287b9066e001c17d874300260014018885700e5001e00f801b000e302a00dc005005a001c1c680cb0035007e0038b688027001400f8beb071a004c002401f9182007a010c2c912e1007e08b8004800f001403c80a7000e0e3400f80dc801325c4004401f871a001400f8011150a001c0068033016e0d0c027832f01fe1e1c250802112ae20c405c8e7517d60f7467e83fd00da01bc30582d71bdd00861c68005003e004405b804f06860cbc010838d000a00445a2402180ea1cec6c28cd50149007e002801f032602f40278327169d007e4458b608027004405b400780f200140138013000e3062009c9050009001e60d8005000e004c00f804b1776366437a8b4d01ae2c9a00fc3430e76223c6c240138e2a0012003cbeb000b001c00f800516150026226844f083e00a2003c00700120014587400780260014003803715c22b4c00f80b1139e008201bc00500d6008400f80b10a6600dc1a0873b0902000a01bc00515dd000e0d280031981004e0028007002628ec02c8ad68027004c1a08ced0e760104240808a802703440028a3d147e0312003c341000a008400f80b10a6635dc0038d9b14922b8c1ba873b1b0a12040818cc100261b740828b16800f00140438ae2800b001c00280668053108401f4007800a034c0148007000a007c058802114b62cbc021805907122e0a014c029000a008400f80b10a66383c1a08b831ce60dec22a873709321bdc37d86f50e7e1bbc06081a3018e2e2c28784b7006d00a619b8e730932001400f80b1004214cc0e584c7071a383c5c1837b08aa367c37b86fb0dea18ec39f86ef0182068c0638b8b0a1e003c0c584b71141001e5a78005803e002403e8021003e02c4002804306fe225a002c007000a007c5d64005800e00143878028800b001c00f80b1004214cc19b873b0902023c04a8041000a010c67d8059096e06b45dc4095800e0cdc39d8481011e007c05880210a66330436e86fb011629ac02c8d9f1771022e010801f016214cc045408f803e02c40108533173e010c045c37f041900a600f80b10042324c5d540078052007c05880210a66022c6c68d0718ce068c6cf84b70dee06b43598006811700a400f8c0a80fb222c62e406989121272010c009004231f4675800916e600860458b1d00d20254045807d003e02c46e18341177e0dfc010832d018a023c69786910dea367c6474021803e02c4034808b012a0d0439d81cb071a15440648020812b2e24045ceb700d101f6034807d005300e402a80770682335439d8d771cfe00a2043c03900aa01dc1a08cd5022501f65c4801f0162072c034838d001a03ca034c069003e31a2034cceb00cf007c5b440378f5234d200fc067006e01a4043838d00fa0c8c03e8337085e019c01b806906fe007c7258041112d01f603e8066810f061400f80e480fb00dc649806880cf019c00f8b1c80d3019c00f838d017600da00fc01f00ce01a403e833f00860dfc0f18dd080d3007c03e806700d20dfc19f808f1bad01a600f807d067e019c0348c93001231f46e18463155634ac1de83df1712326418883551596036c5f78417006a0284051809504da093a03ec01f00ce01f41c681cb00022e7a03ec067003e0e340e580011736007c033838d03960004043807d011601d4299802b067e038c01a8bab043a02146c880a300461f641de80b31c7e114c69c845508b62ef2045c067067e007c043807d071a072c00082fb011605ba03ec0a900d2019c1c6801f0396000404380ad00fa0e340e58001016901f623183df06aa0c445368a6b01b62e6c53683110a6600ac19f807d077a38fc22d8bc3116e03c45d540ad871a072c0008bc08153019c1c680a9003d023e0e5838d0a420082043c067003e0e340e5824c80d304440878337006e044400481a900d203dc296808f06fa0bec0578b0d135e040434c84991aba01041984069806e01a407b80ad02120cdc04380b6821301a408780ad806e072c033838d00020422034c0370222002407b84b1011e02b41be82fb021e0cdc23180870dd201a439c80f5160a1d1c1798dc6810f33b444d804109322f9457480868223019c1c68037039600040478aee821f043c07b4109811e2baa07bc067011e2c72056c067006e02b457140bb839602ea056cdf3071a02a60e58001165d019e6758ae3011e33ac1c68066811f007c19f82fb011d01ae1bf80a8806f00dc745806a81530dec576406b803e2b8a01bcb07003f00dc00f8bfe806f00dc00f80b1022a02a40218307023a0cfc1688a95153230fc03680f6806f) (q (ReplayFast.packedGroup 6 0xdd40094029816e1eec662805500320f44006804b006601e4014838306763134022403981b61c0200cc325198a11a4083844f0c1a00346e28e36801b003400c800d1d6601040068cc5002e1d92006c04f001a00e2027c04f06b6041c232846707520e9471b8e6507f6048a027c1071cae013c2338027124203b4091404f814a00e63ae800100950066027810b020e118c75480970072248466280ed0032125414c404f804e021a023c2e110dd010e1248051009900f630b810d0131009e013845f007a01941d4403d86e2296a013c065004e02d452d402794b60d340e5802700ca15c42b78565047e08d44158371074e061c74d840b0c320bdc76084bd0be208045684027869a09040e5823f0382019401e80270f82090411a81cb02fe15c42b2820907520dbc1b68cd9092e258201ec9a3157e00f42358ad0807b11b41a68a8d004a29f201ac2c901f900be00380039b96000c5cd4027800629aa00ec98703b22662003c003000d006e00b800b013d00560018b2e801f041c4d284671b7638dc76d8e65038238141fd801a800b10842e78274800700740018005006a009c58b801d19d62c74017801d006202bc236800f163e2c3c0d481d30d261ce45838d4f002a03d46b08b20805f013c57f4027803a00c40138d9502a60072013c027005e222434c81a903960e2c007808103861dfc25c81ee805f003c00e80311b9633ac5fa40278006009c021801d000a003c1c48c90804f0074018838b0236222425885270d261a6431d8cef03121ae401384d702da177c2c480ab00d1000e02b804f008e00f41c58035006200741b8802f00720c64240800317fd015e0278047007a00d4018834b005f302c57c802f17fd013e0188d950039011e12a801c807b003c60d4035803a254c01840038a4e000a00ec031185600d400e8ae30086011c1c584b116d2162434c8e20806b00d400ec01d171100d60078b8b00623a9c258838b00620d2c1b68b83007a00d47598b550a4617f422b804f0dde1bc42828438807b0e2c6ab803d00ae225c5ac4057807a355c00781d30d26015c5f28ad880af074c3498390807b00f45c1404f8e161cb42698ab1128900f6258803106960db45b98e0b007a1c2c5a784810d160c541828b8c807b12c40188e0b0e5a2d3c269868b171900d61b68ec8804f2a2c444401d801e00740138b82803b013c5ae803d003a013c0088b8b09722e3457185fd0a5600d201ec0310e662da400e804f00222e2c01880e9007a089456e401d971600740188733168d00760278b4305f60e2c01884b9003a16245aa869901d22e545a4404f808e013c013c027169d013e5c1804f008612e40d7838b006203ec04486990b122da42a48973169d013e0188c2b15c500562588014806302dc0094027800a00c40094005800a00c44608036800b00c40078005009e009c01ec2fb0079013e01881cb002200ca01ec38b023e2222018c00f0062372c057803d009e33ac5f080ab17dd013e6e58bf0807b372c6ca8bd48063003c01e803107221a4c023838b1d22009a023c00f171500f659e8aad16c100c61d58ae2804f00c47538031004e004a01ac04303521a5a018cb6900960eac05780311b2a309a018cceb161631a40e580ba805b08744b2822902b6368200ac5231089003e00780151d66004c00780278e1e01f2011c4b70ab1005600780151d4e00b200ac00f005a033401e834b002a2d3c01c8d850e7633941de848103122f2c5e88bc5178e1ad470b8bce802b003c016834b0a862d3a008c3ab0021003e01180c5001e11b403780e3002a023c29f8027068a0f7c48c889b19da106c2fb83cd0fa208c44b04027801e01bc6e58b61001e01bc06283ab1b962b8c5b480e3010a024c74f83bd05f600ac5b9833b11c20c3436d83850d2221a40c186c8802b0054037803b00460314007846d0756372c0718303004e0d141ef89190946226c0508ced0622106c1e687d1114a015c37f82770341009e03780c5001e008c6e58b691b962d841d58dcb1d3e0ef45718b7300560cec023830c804701bc01180c5001e11b46e5818f011e0dbc1d18b61045628540544023818a01bc00a800f0756372c571804301722e0a00ac0c5001e11b403780e31586372c5b0400f818a003c059801300fa01bc071809b08c600340408dc703323644042835b06ba008c1118e930fa22034070400f801a03140598015001e016402780611d8e01aa007c07d001a01b403782fb006a004400680e3033208746c88e9f010a05ac1de802302a2120400781610db612dc5228030801f009c00780e6802b03140598011001a019c00a80751d8e01ca062cb4f018301bc05ecdcb016f3a2c03e4047808e1b6a05ac3711bf1011e05b804706ca02d205dc0bb070a317205dc043112e309a037c06f167a1c9c5ef40b987122d7205bc45f1a4a0cdc02340b5866e24a2023c45f10760d6c1ae8047070a1a443718c7510d203d40d182b88167230400940af86e211b46c9400f8a4214c400740578016005c25980568153023c25e80a90336022a056c2b704e902a650280d519b501860088060807f16b401f4097883e025a053c239019d022e0458cdc814b022c15340a19962003204acd810019023e29d800c81170dbc0064005800a322a043c005157101f60028c5280f300145bf4075800a2df2039c00515bd) (ReplayFast.packedGroup 5 0x263c12d899a801b0034150402580522da200fc049006a345c4078269007d00460348042801301a402b4001905e004402d807d169e00245c180010bc600945c6400189f600045c44009803e00240298de2803f11b400f8b8b012a2e2200fcb731716297c0278051098e11b419d802b05f6009c02f802d096e2e0c70583810db61bac00f830d0dce2e341de80f907a200e200fc531003d016e0018b4e8003131c01b8b4f00fa131c01b8b8b00062e0c0128b8d16c2131c01b82e7000211c42db8b3c8097006401f4037905e0004445804a805b00b4036818b006d00b6016818919dd00b65c4818b00590036006807880a7014c287807a808b08e411b8044804701cc011403f80b600fa003c071000d00460088006806b00d40034039847a00e2002c00500c5020632587c680ff0b0402bc26f008500261a28056800b00140044055887e110c02a803280fb00dc417802c80cb359c5ce8032809b023c045403d80ca003a006c00d0105002601e8008801f003c026800880f71a1400440799c820022002c00d00090046007801080ef00340564063801a018a03ac00f085501ce007880080df003c673406b801a0ab2034caf10011019e007829280cb029400440619db6002202fc92100110166744800880af003c02f800880030024007800080ab003414640539a0e0022028cd0f0011013e04680088093014c0044047801a09d2022c00f0381010e00782f68083003c1784037801e00da01fc00f02fd00d6024800880671fcc004402f99b20022016c00f16b900a61b6883d11162d3a011c009001e3bc4407804c80430024007804280330024029815f19b10056007823904860bda009c00d00120b2c01a87f2801f320c00a8013003200240598c83002a072c1a680a705d21d040078a5e80330064641812b016611b46414019801202cc64180150026072c1a680a7001e297c06d401581860022009c0b3190637e400480b31906072c1a680a706e2004c52f8740802702cc1b88b6101660dc464180471679003e004837119a6079403f400d80ee00260178014800f2b8c01983711b8e2c1a001c0070012000c00a4007800e002619280191c6e119c004800d020e004c010800e803300340838019064a3b6c3c78e36803f1774011401988c61e4c2108107089e025c4b88019007e3aa4192807b00fa0104071802d0002007a00cc34d039608fc0094009820e11a475480091db631ec0138763024d004e71b81071db600340e040098052004c00c800d07920f7c1d7810708d23aa404380090c0e183401f84950ae60d7474c8357095608e40484013820e11a47548029012e021c0048607063a))) (q (q (ReplayFast.packedGroup 4 0x1d4236800303120dbc6fc84e109ba011c03b80ef0811002630f8031000e0024236800300261a1c05f400988da0024001800100520a5401581190072026c051801b078e00fc1258567003a210c01e403f8006009c016836f125e01da01cc0290067000459b402b8246038c59b40098006201c2fc836f1bf2137403b40078062002400380bd004b00040124009800e00c46e58b4e800f001c015803300122d3a019c02b01822d12015c0310002001c014802b00122cda015c031000200a4625401d8aba159c2f840139bda0c040194009833e00da003c03100262674004898f0c62189c319862d132e266c4ca89990cba103c1d080068013004c4ce801d0062187c008800904e209cc00389990c5218ac4cb83a11329004e018861f00560016002801280570074018861f0056265c1ce8039131e01fc0088271000d00e6018802b132e0e7c4ca836f0c8a18fc01c402b80620dbc015898f0c8618f401cc9990102266a015c01d0062187c033807f002209c44cc80070c820e6c4ca400792da25f44c8805d000d001600280550c260ea40358511088a00ca00ec031004e00a430f8003000202c4015899d0b521aac032801300a2017c1b78cdb13360364170829d131e09a41368639003900ae2fd802b08da00c2015c995133a18ac31986251332) (ReplayFast.packedGroup 3 0x1600381890062000c30f802d06de01342488005002600440058147005e003c0228015001a01ba00ac61f0d4a0052009c61f0062001c016836f000a000c0c4804d003216fc0078035009609bc09d40118062000c0038189005a0134010836f19de00a430f8013001e005c40b8231003601a4133809d0082004404280328037187c0188005002b000c09d40138062001c0c4802d19de00a409681490026000459b80310052087462540138922187c11c86a500620184125836f000a000c013801510fa080406f84db008d000e00180098062001c0c48cef169d000e0038189006233bc018861f000e0004014800901da)) (q (ReplayFast.packedGroup 1 0xc400280010052000c2f180368007000c63640058062009406240038006001c0c48031005233bc0028009000200b4026801f005e0164011803b166d) (ReplayFast.packedGroup 0 0x18a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24098 : (runProg 6 (evenMask 217) (s24098,get4 s24098 0) p24098).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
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
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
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
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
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
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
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
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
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
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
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
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h13 h14 h21 h38 h46 h52 h72 h77 h82 h85 h103 h108 h110 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u16 := (R u46 (R u14 (R u13 Z675 13) 14) 46)
  have u10 := (R u46 (R u14 (R u13 Z678 13) 14) 46)
  have u6 := (R u46 (R u14 (R u13 Z680 13) 14) 46)
  have u30 := (R u46 (R u14 (R u13 Z681 13) 14) 46)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u45 := (R u46 (R u37 (R u13 Z2285 13) 37) 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have good : Claims4 f s24098 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4230,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5505,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2261 108),(R Z7431 u16 16),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3234⟩,⟨⟨Z300,Z4462,Z300,Z300⟩,⟨(R Z1495 u85 85),(R Z6332 u16 16),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2541,(R (R Z7793 u52 52) u116 116),Z2541,Z2541⟩,Z3331⟩,⟨⟨Z755,Z4610,Z755,Z755⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6826,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2815,Z3716⟩,⟨⟨(R u21 Z1044 21),(R (R Z4788 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1969 37),(R Z7015 u6 6),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2952 57),(R (R Z3996 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4294,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1352,Z5752,Z1352,Z1352⟩,⟨(R u101 Z2316 101),(R Z7640 u30 30),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3265⟩,⟨⟨(R Z507 u78 78),Z4502,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1551 u78 78),(R (R Z6479 u52 52) u116 116),(R Z1551 u78 78),(R Z1551 u78 78)⟩,Z2632,Z3437⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4650,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1773,(R (R Z6880 u52 52) u116 116),Z1773,Z1773⟩,Z2859,Z3780⟩,⟨⟨(R Z1145 u85 85),(R (R Z4822 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2054,Z7108,Z2054,Z2054⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z4028 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,Z4372,Z88,Z88⟩,⟨(R u91 Z1384 91),(R Z5969 u16 16),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2414,Z7680,Z2414,Z2414⟩,Z3281⟩,⟨⟨(R u91 Z557 91),Z4542,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1586 91),(R (R Z6676 u52 52) u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u101 Z2734 101),Z3568⟩,⟨⟨(R u82 Z923 82),Z4684,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨(R u108 Z1846 108),(R (R Z6916 u6 6) u10 10),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2894,Z3828⟩,⟨⟨(R Z1196 u85 85),(R (R Z4864 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u46 Z2134 46),(R (R Z7168 u52 52) u116 116),(R u46 Z2134 46),(R u46 Z2134 46)⟩,Z3105,Z4070⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4414,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u27 Z1402 27),(R Z6089 u6 6),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2467 108),Z7743,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3303⟩,⟨⟨Z603,Z4578,Z603,Z603⟩,⟨Z1644,(R Z6726 u6 6),Z1644,Z1644⟩,Z2790,Z3641⟩,⟨⟨(R u91 Z970 91),Z4722,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1898 101),(R (R (R (R Z6988 u6 6) u30 30) u52 52) u116 116),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2932 121),Z3877⟩,⟨⟨(R Z1224 u8 8),(R (R Z4899 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u108 Z2203 108),(R (R (R Z7261 u10 10) u52 52) u116 116),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R Z3180 u30 30),Z4114⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4240,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5568,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2265 108),(R Z7444 u16 16),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3245⟩,⟨⟨(R Z326 u5 5),Z4470,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1527,(R (R (R Z6336 u16 16) u52 52) u116 116),Z1527,Z1527⟩,⟨(R (R Z2565 u18 18) u52 52),(R (R Z7812 u52 52) u116 116),(R (R Z2565 u18 18) u52 52),(R (R Z2565 u18 18) u52 52)⟩,Z3341⟩,⟨⟨Z760,Z4618,Z760,Z760⟩,⟨Z1726,Z6840,Z1726,Z1726⟩,Z2830,Z3724⟩,⟨⟨Z1095,(R (R Z4797 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u37 Z1973 37),(R (R (R Z7031 u6 6) u52 52) u116 116),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2956 57),(R (R Z4004 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4308,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u27 Z1369 27),Z5847,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u46 (R u14 Z2345 14) 46),Z7649,(R u46 (R u14 Z2345 14) 46),(R u46 (R u14 Z2345 14) 46)⟩,Z3269⟩,⟨⟨(R Z511 u78 78),Z4514,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u27 Z1558 27),(R Z6496 u30 30),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R Z2644 u116 116),Z3509⟩,⟨⟨(R Z828 u72 72),Z4658,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1799,(R Z6892 u6 6),Z1799,Z1799⟩,Z2867,Z3787⟩,⟨⟨Z1158,(R (R Z4842 u8 8) u72 72),Z1158,Z1158⟩,⟨(R (R Z2061 u72 72) u103 103),Z7116,(R (R Z2061 u72 72) u103 103),(R (R Z2061 u72 72) u103 103)⟩,(R u121 (R u91 Z3038 91) 121),(R (R Z4035 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4384,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z1390 91),(R (R Z6014 u52 52) u116 116),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2429 u103 103),(R Z7688 u30 30),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3288⟩,⟨⟨(R (R (R Z587 u10 10) u16 16) u44 44),Z4552,(R (R (R Z587 u10 10) u16 16) u44 44),(R (R (R Z587 u10 10) u16 16) u44 44)⟩,⟨(R u91 Z1597 91),(R (R Z6690 u52 52) u116 116),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2754,Z3574⟩,⟨⟨(R u82 Z930 82),Z4694,(R u82 Z930 82),(R u82 Z930 82)⟩,⟨(R u108 Z1853 108),(R (R Z6937 u6 6) u16 16),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2901,Z3841⟩,⟨⟨(R Z1200 u85 85),(R (R Z4869 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2157 108),(R (R Z7193 u10 10) u16 16),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z3136 121),Z4084⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4426,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u91 Z1422 91),(R Z6109 u16 16),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2471,(R (R Z7763 u52 52) u116 116),Z2471,Z2471⟩,Z3307⟩,⟨⟨Z608,Z4586,Z608,Z608⟩,⟨Z1649,(R Z6731 u10 10),Z1649,Z1649⟩,Z2794,Z3661⟩,⟨⟨Z985,Z4730,Z985,Z985⟩,⟨(R u101 Z1903 101),(R (R (R Z6997 u6 6) u52 52) u116 116),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2938 121),Z3883⟩,⟨⟨Z1234,(R (R Z4903 u8 8) u72 72),Z1234,Z1234⟩,⟨Z2222,(R (R (R Z7283 u10 10) u52 52) u116 116),Z2222,Z2222⟩,Z3195,Z4190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4252,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1307,Z5735,Z1307,Z1307⟩,⟨(R u108 Z2269 108),(R Z7463 u16 16),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3252⟩,⟨⟨(R Z352 u103 103),Z4480,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1535,(R Z6450 u30 30),Z1535,Z1535⟩,⟨(R u82 Z2585 82),(R (R Z7844 u52 52) u116 116),(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3382⟩,⟨⟨(R Z772 u77 77),Z4628,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R Z1737 u38 38),Z6853,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2841,Z3750⟩,⟨⟨(R u82 Z1134 82),(R (R Z4803 u8 8) u72 72),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R Z2032 u38 38),(R Z7035 u6 6),(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u121 Z2976 121),(R (R Z4012 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4322,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u27 Z1376 27),Z5852,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2388,(R (R Z7656 u52 52) u116 116),Z2388,Z2388⟩,Z3273⟩,⟨⟨(R u27 Z531 27),Z4522,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1565 27),(R (R Z6586 u52 52) u116 116),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u37 Z2703 37),Z3517⟩,⟨⟨(R u82 Z910 82),Z4666,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1814 u103 103),(R (R (R Z6902 u6 6) u10 10) u16 16),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2874,Z3813⟩,⟨⟨Z1180,(R (R Z4849 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u121 Z2096 121),Z7140,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R (R Z3073 u44 44) u52 52),(R (R Z4042 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4394,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1394,(R Z6068 u6 6),Z1394,Z1394⟩,⟨(R Z2434 u103 103),(R Z7702 u30 30),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3295⟩,⟨⟨(R (R (R Z591 u10 10) u16 16) u44 44),Z4560,(R (R (R Z591 u10 10) u16 16) u44 44),(R (R (R Z591 u10 10) u16 16) u44 44)⟩,⟨(R Z1628 u30 30),(R (R Z6698 u52 52) u116 116),(R Z1628 u30 30),(R Z1628 u30 30)⟩,Z2771,Z3614⟩,⟨⟨(R u82 Z934 82),Z4704,(R u82 Z934 82),(R u82 Z934 82)⟩,⟨(R u108 Z1862 108),(R (R Z6943 u6 6) u16 16),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R Z2908 u116 116),Z3860⟩,⟨⟨Z1205,(R (R Z4879 u8 8) u72 72),Z1205,Z1205⟩,⟨Z2170,(R (R Z7201 u10 10) u16 16),Z2170,Z2170⟩,(R u121 Z3143 121),Z4094⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4438,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u91 Z1426 91),(R Z6186 u10 10),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2481,Z7771,Z2481,Z2481⟩,Z3312⟩,⟨⟨Z612,Z4594,Z612,Z612⟩,⟨Z1654,(R (R Z6749 u10 10) u16 16),Z1654,Z1654⟩,Z2801,Z3668⟩,⟨⟨(R (R Z1011 u18 18) u52 52),(R (R Z4776 u8 8) u72 72),(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨(R u101 Z1935 101),(R Z7004 u6 6),(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u121 Z2943 121),(R (R Z3982 u8 8) u72 72)⟩,⟨⟨Z1242,Z5401,Z1242,Z1242⟩,⟨(R u108 Z2253 108),(R (R (R Z7288 u10 10) u52 52) u116 116),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R Z3205 u110 110),Z4210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4276,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1345,Z5748,Z1345,Z1345⟩,⟨(R u108 Z2273 108),(R (R (R Z7483 u16 16) u52 52) u116 116),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3260⟩,⟨⟨(R u65 Z447 65),Z4492,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1544,Z6475,Z1544,Z1544⟩,⟨Z2594,(R (R Z7849 u52 52) u116 116),Z2594,Z2594⟩,Z3390⟩,⟨⟨Z809,Z4642,Z809,Z809⟩,⟨Z1761,Z6875,Z1761,Z1761⟩,(R Z2855 u103 103),Z3760⟩,⟨⟨(R u82 Z1138 82),(R (R Z4810 u8 8) u72 72),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R (R Z2037 u8 8) u38 38),(R Z7044 u10 10),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u121 Z2980 121),(R (R Z4020 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4350,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z1380 91),Z5872,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2403 u45 45),(R (R Z7663 u52 52) u116 116),(R Z2403 u45 45),(R Z2403 u45 45)⟩,Z3277⟩,⟨⟨(R u91 Z548 91),Z4532,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1572 27),(R (R Z6614 u52 52) u116 116),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u37 (R u21 Z2716 21) 37),Z3545⟩,⟨⟨(R u82 Z918 82),Z4676,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1819,(R (R Z6908 u6 6) u10 10),Z1819,Z1819⟩,Z2887,Z3820⟩,⟨⟨Z1184,(R (R Z4857 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u121 Z2109 121),(R (R Z7163 u52 52) u116 116),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u108 Z3090 108),Z4054⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4404,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1398 27),(R (R (R Z6085 u6 6) u52 52) u116 116),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2443,(R (R (R Z7728 u30 30) u52 52) u116 116),Z2443,Z2443⟩,Z3299⟩,⟨⟨Z596,Z4570,Z596,Z596⟩,⟨Z1640,(R Z6719 u6 6),Z1640,Z1640⟩,(R Z2779 u38 38),Z3620⟩,⟨⟨(R u27 Z945 27),Z4714,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1890 101),(R Z6973 u6 6),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z2926 57),Z3864⟩,⟨⟨Z1212,(R (R Z4887 u8 8) u72 72),Z1212,Z1212⟩,⟨(R Z2195 u44 44),(R Z7236 u10 10),(R Z2195 u44 44),(R Z2195 u44 44)⟩,Z3155,Z4106⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),Z4448,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u91 Z1430 91),(R Z6222 u10 10),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u57 Z2493 57),Z7788,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3316⟩,⟨⟨(R u13 Z738 13),Z4602,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨Z1658,(R (R (R Z6789 u16 16) u52 52) u116 116),Z1658,Z1658⟩,Z2805,Z3691⟩,⟨⟨(R u82 Z1026 82),(R (R Z4782 u8 8) u72 72),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u37 Z1959 37),(R Z7011 u6 6),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z2948 57),(R (R Z3990 u8 8) u72 72)⟩,⟨⟨(R Z1251 u72 72),Z5462,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 Z2257 108),(R Z7425 u16 16),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R Z3210 u110 110),Z4220⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4232,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5506,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2262 108),(R Z7432 u16 16),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3236⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4464,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1496 u77 77),(R (R (R Z6333 u16 16) u52 52) u116 116),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2547,Z7794,Z2547,Z2547⟩,Z3333⟩,⟨⟨Z757,Z4612,Z757,Z757⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6827,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2824,Z3719⟩,⟨⟨(R u21 Z1055 21),(R (R Z4792 u8 8) u72 72),(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u37 Z1970 37),(R (R (R Z7027 u6 6) u52 52) u116 116),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2953 57),(R (R Z3998 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4298,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1356,Z5783,Z1356,Z1356⟩,⟨(R (R Z2325 u77 77) u110 110),Z7644,(R (R Z2325 u77 77) u110 110),(R (R Z2325 u77 77) u110 110)⟩,Z3266⟩,⟨⟨(R Z508 u78 78),Z4506,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1552 u78 78),(R (R Z6480 u52 52) u116 116),(R Z1552 u78 78),(R Z1552 u78 78)⟩,Z2639,Z3439⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4652,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1787,Z6881,Z1787,Z1787⟩,Z2861,Z3783⟩,⟨⟨Z1148,(R (R Z4823 u8 8) u72 72),Z1148,Z1148⟩,⟨(R Z2058 u103 103),Z7113,(R Z2058 u103 103),(R Z2058 u103 103)⟩,(R u57 (R u27 Z3014 27) 57),(R (R Z4030 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4374,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1387 91),Z5994,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2418,(R (R Z7682 u52 52) u116 116),Z2418,Z2418⟩,Z3282⟩,⟨⟨(R u91 Z558 91),Z4546,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1590 91),Z6678,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u101 Z2738 101),Z3569⟩,⟨⟨(R u82 Z924 82),Z4688,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1848,(R (R Z6934 u6 6) u16 16),Z1848,Z1848⟩,Z2895,Z3830⟩,⟨⟨(R Z1197 u85 85),(R (R Z4865 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R Z2141 u10 10) u44 44),(R (R Z7169 u52 52) u116 116),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,(R u57 Z3106 57),Z4074⟩⟩,⟨⟨⟨Z175,Z4418,Z175,Z175⟩,⟨(R u27 Z1403 27),(R Z6091 u6 6),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2468 108),(R (R Z7744 u52 52) u116 116),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3304⟩,⟨⟨(R u108 Z604 108),Z4580,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1646,(R (R (R Z6727 u6 6) u52 52) u116 116),Z1646,Z1646⟩,Z2791,Z3642⟩,⟨⟨(R u91 Z971 91),Z4724,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1899 101),(R Z6992 u6 6),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2933 121),Z3880⟩,⟨⟨Z1229,(R (R Z4900 u8 8) u72 72),Z1229,Z1229⟩,⟨(R u108 Z2205 108),(R Z7262 u10 10),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3186,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4242,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5625,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2266 108),(R (R (R Z7449 u16 16) u52 52) u116 116),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3246⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4474,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1528,(R Z6341 u16 16),Z1528,Z1528⟩,⟨Z2573,(R (R Z7813 u52 52) u116 116),Z2573,Z2573⟩,Z3351⟩,⟨⟨Z768,Z4620,Z768,Z768⟩,⟨(R Z1733 u38 38),(R (R Z6844 u52 52) u116 116),(R Z1733 u38 38),(R Z1733 u38 38)⟩,Z2834,Z3742⟩,⟨⟨(R u21 Z1099 21),(R (R Z4798 u8 8) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1974 37),(R (R (R Z7032 u6 6) u52 52) u116 116),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2973 121),(R (R Z4006 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4310,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u27 Z1371 27),Z5849,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u46 (R u14 Z2348 14) 46),Z7650,(R u46 (R u14 Z2348 14) 46),(R u46 (R u14 Z2348 14) 46)⟩,Z3270⟩,⟨⟨Z512,Z4516,Z512,Z512⟩,⟨(R u27 Z1559 27),(R (R (R Z6518 u30 30) u52 52) u116 116),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R Z2645 u116 116),Z3510⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4659,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1801,(R Z6893 u6 6),Z1801,Z1801⟩,Z2868,Z3789⟩,⟨⟨(R u21 Z1160 21),(R (R Z4845 u8 8) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z2062 u72 72) u103 103),(R (R (R Z7124 u30 30) u52 52) u116 116),(R (R Z2062 u72 72) u103 103),(R (R Z2062 u72 72) u103 103)⟩,(R u121 (R u91 Z3040 91) 121),(R (R Z4036 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4386,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1391 91),(R (R Z6016 u52 52) u116 116),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2430 u103 103),(R (R (R Z7693 u30 30) u52 52) u116 116),(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3291⟩,⟨⟨(R (R (R Z588 u10 10) u16 16) u44 44),Z4554,(R (R (R Z588 u10 10) u16 16) u44 44),(R (R (R Z588 u10 10) u16 16) u44 44)⟩,⟨(R u91 Z1598 91),(R (R Z6692 u52 52) u116 116),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2764,Z3578⟩,⟨⟨(R u82 Z931 82),Z4696,(R u82 Z931 82),(R u82 Z931 82)⟩,⟨(R u108 Z1855 108),(R (R Z6938 u6 6) u16 16),(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2905,Z3854⟩,⟨⟨Z1201,(R (R Z4872 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u108 Z2158 108),(R (R Z7197 u10 10) u16 16),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u121 Z3137 121),Z4086⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4430,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u91 Z1423 91),(R (R Z6154 u52 52) u116 116),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2478 108),(R (R Z7764 u52 52) u116 116),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3308⟩,⟨⟨(R u108 Z609 108),Z4588,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1650,(R Z6733 u16 16),Z1650,Z1650⟩,Z2796,Z3663⟩,⟨⟨Z989,Z4732,Z989,Z989⟩,⟨(R (R u101 Z1904 101) u103 103),(R Z6998 u6 6),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,(R u121 Z2939 121),Z3891⟩,⟨⟨Z1236,Z5366,Z1236,Z1236⟩,⟨(R u108 Z2250 108),(R Z7285 u10 10),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3197,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4258,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1329 u18 18) u30 30),Z5736,(R (R Z1329 u18 18) u30 30),(R (R Z1329 u18 18) u30 30)⟩,⟨(R u108 Z2270 108),(R (R (R Z7464 u16 16) u52 52) u116 116),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3257⟩,⟨⟨Z406,Z4482,Z406,Z406⟩,⟨Z1537,(R Z6452 u30 30),Z1537,Z1537⟩,⟨(R u82 Z2586 82),(R (R Z7845 u52 52) u116 116),(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3384⟩,⟨⟨(R Z773 u77 77),Z4634,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1755,Z6854,Z1755,Z1755⟩,Z2847,Z3752⟩,⟨⟨Z1135,(R (R Z4804 u8 8) u72 72),Z1135,Z1135⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z7036 u6 6),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z2977 121),(R (R Z4014 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4326,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u27 Z1377 27),Z5869,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2389,Z7657,Z2389,Z2389⟩,Z3274⟩,⟨⟨(R u91 Z541 91),Z4526,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1566 27),(R (R Z6588 u52 52) u116 116),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u37 Z2706 37),Z3519⟩,⟨⟨(R u82 Z911 82),Z4668,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1815,(R (R Z6905 u6 6) u10 10),Z1815,Z1815⟩,Z2875,Z3814⟩,⟨⟨Z1181,(R (R Z4852 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u121 Z2100 121),(R (R Z7141 u52 52) u116 116),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R Z3074 u52 52),(R (R Z4044 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4396,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z1395 27),(R Z6072 u6 6),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2435,(R (R (R Z7708 u30 30) u52 52) u116 116),Z2435,Z2435⟩,Z3296⟩,⟨⟨Z592,Z4562,Z592,Z592⟩,⟨(R (R Z1629 u16 16) u30 30),(R Z6713 u6 6),(R (R Z1629 u16 16) u30 30),(R (R Z1629 u16 16) u30 30)⟩,(R Z2774 u38 38),Z3615⟩,⟨⟨(R u82 Z935 82),Z4706,(R u82 Z935 82),(R u82 Z935 82)⟩,⟨(R Z1867 u116 116),(R (R Z6944 u6 6) u16 16),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R Z2910 u116 116),Z3861⟩,⟨⟨Z1206,(R (R Z4882 u8 8) u72 72),Z1206,Z1206⟩,⟨(R Z2191 u44 44),(R Z7229 u10 10),(R Z2191 u44 44),(R Z2191 u44 44)⟩,(R u121 Z3144 121),Z4096⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4442,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u91 Z1427 91),(R Z6188 u10 10),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2485 u110 110),(R (R Z7772 u52 52) u116 116),(R Z2485 u110 110),(R Z2485 u110 110)⟩,Z3313⟩,⟨⟨(R u14 (R u13 Z621 13) 14),Z4596,(R u14 (R u13 Z621 13) 14),(R u14 (R u13 Z621 13) 14)⟩,⟨Z1655,(R Z6752 u10 10),Z1655,Z1655⟩,Z2802,Z3670⟩,⟨⟨(R Z1014 u52 52),(R (R Z4777 u8 8) u72 72),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 Z1937 101),(R (R (R Z7005 u6 6) u52 52) u116 116),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2945 121),(R (R Z3984 u8 8) u72 72)⟩,⟨⟨Z1245,Z5415,Z1245,Z1245⟩,⟨(R u108 Z2254 108),(R (R (R Z7289 u10 10) u52 52) u116 116),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3206,Z4214⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4280,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z1347 82),Z5749,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u108 Z2274 108),(R (R (R Z7484 u16 16) u52 52) u116 116),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3262⟩,⟨⟨(R Z455 u77 77),Z4494,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R Z1547 u78 78),Z6476,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R Z2616 u52 52),(R (R Z7850 u52 52) u116 116),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3432⟩,⟨⟨Z810,Z4644,Z810,Z810⟩,⟨Z1762,Z6876,Z1762,Z1762⟩,(R Z2856 u103 103),Z3763⟩,⟨⟨(R u82 Z1139 82),(R (R Z4811 u8 8) u72 72),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z2048,(R (R (R Z7049 u10 10) u52 52) u116 116),Z2048,Z2048⟩,(R u121 Z2982 121),(R (R Z4022 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4354,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u91 Z1381 91),(R Z5954 u6 6),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2404 u45 45),Z7665,(R Z2404 u45 45),(R Z2404 u45 45)⟩,Z3278⟩,⟨⟨(R u91 Z550 91),Z4534,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1580 91),(R (R Z6616 u52 52) u116 116),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u37 (R u21 Z2720 21) 37),Z3546⟩,⟨⟨(R u82 Z920 82),Z4678,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1822,(R (R Z6909 u6 6) u10 10),Z1822,Z1822⟩,Z2888,Z3822⟩,⟨⟨Z1193,(R (R Z4858 u8 8) u72 72),Z1193,Z1193⟩,⟨Z2112,Z7165,Z2112,Z2112⟩,(R u108 Z3094 108),Z4058⟩⟩,⟨⟨⟨Z141,Z4406,Z141,Z141⟩,⟨(R u27 Z1399 27),(R (R (R Z6086 u6 6) u52 52) u116 116),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u46 Z2449 46),(R (R (R Z7729 u30 30) u52 52) u116 116),(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3300⟩,⟨⟨(R u108 Z598 108),Z4572,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1641,(R Z6721 u6 6),Z1641,Z1641⟩,Z2780,Z3632⟩,⟨⟨(R u27 Z954 27),Z4716,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1891 101),(R Z6974 u6 6),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2929 57),Z3866⟩,⟨⟨Z1214,(R (R Z4888 u8 8) u72 72),Z1214,Z1214⟩,⟨(R u108 Z2197 108),(R Z7237 u10 10),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3158,Z4108⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u78 78),Z4450,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1446,(R Z6301 u16 16),Z1446,Z1446⟩,⟨(R u121 Z2516 121),Z7789,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3317⟩,⟨⟨(R u13 Z739 13),Z4604,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6821,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2806,Z3694⟩,⟨⟨(R u82 Z1027 82),(R (R Z4783 u8 8) u72 72),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u37 Z1960 37),(R (R (R Z7012 u6 6) u52 52) u116 116),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2949 57),(R (R Z3992 u8 8) u72 72)⟩,⟨⟨(R Z1252 u72 72),Z5463,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2258 108),(R Z7426 u16 16),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3211,Z4222⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4234,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5507,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2263 108),(R (R Z7434 u16 16) u30 30),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3239⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4466,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R (R Z1498 u77 77) u85 85),(R (R (R Z6334 u16 16) u52 52) u116 116),(R (R Z1498 u77 77) u85 85),(R (R Z1498 u77 77) u85 85)⟩,⟨Z2558,(R (R Z7808 u52 52) u116 116),Z2558,Z2558⟩,Z3337⟩,⟨⟨Z758,Z4614,Z758,Z758⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6830 u30 30),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2827,Z3721⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4795 u8 8) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1971 37),(R Z7028 u6 6),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2954 57),(R (R Z4000 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4300,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z1364 27),Z5785,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u46 Z2341 46),Z7647,(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3267⟩,⟨⟨Z509,Z4510,Z509,Z509⟩,⟨Z1553,Z6482,Z1553,Z1553⟩,(R Z2641 u116 116),Z3460⟩,⟨⟨(R Z826 u78 78),Z4654,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1788,(R (R Z6884 u6 6) u10 10),Z1788,Z1788⟩,Z2862,Z3784⟩,⟨⟨(R u21 Z1151 21),(R (R Z4825 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R Z2059 u72 72) u103 103),(R (R Z7114 u52 52) u116 116),(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,(R u57 (R u27 Z3015 27) 57),(R (R Z4032 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4378,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1388 91),Z5996,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2424,(R (R Z7683 u52 52) u116 116),Z2424,Z2424⟩,Z3283⟩,⟨⟨Z560,Z4548,Z560,Z560⟩,⟨(R u91 Z1592 91),Z6680,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u101 Z2740 101),Z3570⟩,⟨⟨(R u82 Z925 82),Z4690,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u108 Z1849 108),(R (R (R Z6935 u6 6) u16 16) u30 30),(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2899,Z3835⟩,⟨⟨(R Z1198 u85 85),(R (R Z4866 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2145 108),(R (R Z7190 u10 10) u16 16),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u57 Z3118 57),Z4078⟩⟩,⟨⟨⟨Z177,Z4420,Z177,Z177⟩,⟨(R u27 Z1404 27),(R Z6092 u6 6),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2469,Z7745,Z2469,Z2469⟩,Z3305⟩,⟨⟨(R u108 Z606 108),Z4582,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1647,(R Z6728 u6 6),Z1647,Z1647⟩,Z2792,Z3644⟩,⟨⟨(R u91 Z977 91),Z4726,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1901 101),(R Z6993 u6 6),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2934 121),Z3881⟩,⟨⟨Z1231,(R (R Z4901 u8 8) u72 72),Z1231,Z1231⟩,⟨Z2207,(R Z7267 u10 10),Z2207,Z2207⟩,Z3188,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4246,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5713,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2267 108),(R Z7450 u16 16),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3247⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4476,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1530,(R Z6342 u16 16),Z1530,Z1530⟩,⟨(R u82 Z2574 82),(R (R Z7814 u52 52) u116 116),(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3353⟩,⟨⟨Z770,Z4622,Z770,Z770⟩,⟨(R Z1734 u38 38),Z6851,(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2837,Z3743⟩,⟨⟨(R u82 Z1132 82),(R (R Z4799 u8 8) u72 72),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨Z2011,(R (R (R Z7033 u6 6) u52 52) u116 116),Z2011,Z2011⟩,(R u121 Z2974 121),(R (R Z4008 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4312,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u27 Z1372 27),Z5850,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u46 (R (R Z2350 u38 38) u45 45) 46),Z7652,(R u46 (R (R Z2350 u38 38) u45 45) 46),(R u46 (R (R Z2350 u38 38) u45 45) 46)⟩,Z3271⟩,⟨⟨(R u27 Z518 27),Z4518,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1560 27),(R (R Z6554 u52 52) u116 116),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2646,Z3512⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4660,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1812 u103 103),(R Z6896 u6 6),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2869,Z3810⟩,⟨⟨(R u21 Z1162 21),(R (R Z4846 u8 8) u72 72),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u57 Z2067 57),(R (R Z7133 u52 52) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 (R u91 Z3041 91) 121),(R (R Z4038 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4388,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1392 91),(R Z6062 u6 6),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2432 u103 103),(R Z7696 u30 30),(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3293⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4556,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1606,(R (R Z6694 u52 52) u116 116),Z1606,Z1606⟩,Z2766,Z3579⟩,⟨⟨(R u82 Z932 82),Z4698,(R u82 Z932 82),(R u82 Z932 82)⟩,⟨Z1857,(R (R Z6941 u6 6) u16 16),Z1857,Z1857⟩,(R Z2906 u116 116),Z3858⟩,⟨⟨Z1202,(R (R Z4874 u8 8) u72 72),Z1202,Z1202⟩,⟨(R u108 Z2159 108),(R (R (R (R Z7198 u10 10) u16 16) u52 52) u116 116),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u121 Z3138 121),Z4088⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4432,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u91 Z1424 91),(R (R Z6156 u52 52) u116 116),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2479 108),(R (R Z7765 u52 52) u116 116),(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3310⟩,⟨⟨(R u108 Z610 108),Z4590,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1651,Z6743,Z1651,Z1651⟩,Z2797,Z3665⟩,⟨⟨Z995,(R (R Z4736 u8 8) u72 72),Z995,Z995⟩,⟨(R u101 Z1932 101),(R Z7000 u6 6),(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u121 Z2940 121),(R (R Z3974 u8 8) u72 72)⟩,⟨⟨Z1238,Z5370,Z1238,Z1238⟩,⟨(R u108 Z2251 108),(R Z7286 u10 10),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3199,Z4198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4266,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1330 u10 10) u30 30),Z5737,(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨(R u108 Z2271 108),(R (R (R Z7479 u16 16) u52 52) u116 116),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3258⟩,⟨⟨(R u65 Z434 65),Z4486,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1539,Z6473,Z1539,Z1539⟩,⟨(R u82 Z2587 82),Z7846,(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3385⟩,⟨⟨(R Z774 u77 77),Z4636,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1759,(R (R Z6859 u52 52) u116 116),Z1759,Z1759⟩,Z2850,Z3754⟩,⟨⟨Z1136,(R (R Z4806 u8 8) u72 72),Z1136,Z1136⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z7038 u10 10) u16 16),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u121 Z2978 121),(R (R Z4016 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4342,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z1378 91),Z5870,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2392,Z7658,Z2392,Z2392⟩,Z3275⟩,⟨⟨(R u91 Z544 91),Z4528,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1570 27),Z6590,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u37 Z2708 37),Z3524⟩,⟨⟨(R u82 Z913 82),Z4670,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R Z1817 u103 103),(R (R (R Z6906 u6 6) u10 10) u30 30),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2879,Z3816⟩,⟨⟨Z1182,(R (R Z4855 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u121 Z2102 121),Z7143,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R (R Z3076 u44 44) u52 52),(R (R Z4046 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4400,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u27 Z1396 27),(R Z6081 u6 6),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u46 Z2437 46),(R (R (R Z7723 u30 30) u52 52) u116 116),(R u46 Z2437 46),(R u46 Z2437 46)⟩,Z3297⟩,⟨⟨Z593,Z4564,Z593,Z593⟩,⟨Z1635,(R (R Z6714 u6 6) u10 10),Z1635,Z1635⟩,(R Z2776 u38 38),Z3616⟩,⟨⟨Z936,Z4708,Z936,Z936⟩,⟨(R u37 Z1880 37),(R (R Z6945 u6 6) u16 16),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z2911 u116 116),Z3862⟩,⟨⟨Z1208,(R (R Z4885 u8 8) u72 72),Z1208,Z1208⟩,⟨(R Z2193 u44 44),(R (R (R Z7234 u10 10) u52 52) u116 116),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z3149 121),Z4100⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4444,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1428 91),(R Z6194 u10 10),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2488,Z7774,Z2488,Z2488⟩,Z3314⟩,⟨⟨Z724,Z4598,Z724,Z724⟩,⟨Z1656,(R Z6759 u10 10),Z1656,Z1656⟩,Z2803,Z3689⟩,⟨⟨(R u82 Z1016 82),(R (R Z4780 u8 8) u72 72),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u101 Z1938 101),(R Z7006 u6 6),(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z2946,(R (R Z3986 u8 8) u72 72)⟩,⟨⟨Z1249,Z5417,Z1249,Z1249⟩,⟨(R u108 Z2255 108),(R Z7290 u10 10),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R Z3207 u110 110),Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4286,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z1350 82),Z5750,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u108 Z2275 108),(R (R (R Z7485 u16 16) u52 52) u116 116),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3263⟩,⟨⟨Z501,Z4498,Z501,Z501⟩,⟨Z1548,(R (R Z6477 u52 52) u116 116),Z1548,Z1548⟩,(R Z2618 u52 52),Z3433⟩,⟨⟨Z813,Z4646,Z813,Z813⟩,⟨Z1763,(R (R Z6878 u52 52) u116 116),Z1763,Z1763⟩,(R Z2857 u103 103),Z3775⟩,⟨⟨(R u82 Z1140 82),(R (R Z4812 u8 8) u72 72),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z2049,(R Z7070 u16 16),Z2049,Z2049⟩,Z2998,(R (R Z4024 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4366,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z1382 91),Z5958,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2406 u45 45),(R (R Z7678 u52 52) u116 116),(R Z2406 u45 45),(R Z2406 u45 45)⟩,Z3279⟩,⟨⟨(R u91 Z554 91),Z4538,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1584 91),Z6622,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u101 Z2729 101),Z3563⟩,⟨⟨(R u82 Z921 82),Z4680,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1825,(R (R (R (R Z6913 u6 6) u10 10) u52 52) u116 116),Z1825,Z1825⟩,Z2889,Z3823⟩,⟨⟨Z1194,(R (R Z4861 u8 8) u72 72),Z1194,Z1194⟩,⟨Z2117,Z7166,Z2117,Z2117⟩,(R u108 Z3097 108),Z4066⟩⟩,⟨⟨⟨Z161,Z4408,Z161,Z161⟩,⟨(R u27 Z1400 27),(R (R (R Z6087 u6 6) u52 52) u116 116),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R Z7737 u52 52) u116 116),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3301⟩,⟨⟨(R u108 Z600 108),Z4574,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1642,(R Z6722 u6 6),Z1642,Z1642⟩,Z2781,Z3633⟩,⟨⟨(R u91 Z964 91),Z4718,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1892 101),(R (R (R Z6978 u6 6) u52 52) u116 116),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2930 121),Z3868⟩,⟨⟨Z1216,(R (R Z4892 u8 8) u72 72),Z1216,Z1216⟩,⟨(R u108 Z2198 108),(R (R Z7238 u10 10) u30 30),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u46 Z3172 46),Z4110⟩⟩,⟨⟨⟨(R Z296 u72 72),Z4454,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1477,(R Z6310 u16 16),Z1477,Z1477⟩,⟨(R u121 Z2529 121),(R (R Z7791 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3326⟩,⟨⟨Z742,Z4606,Z742,Z742⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6824,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2811,Z3696⟩,⟨⟨(R u82 Z1029 82),(R (R Z4784 u8 8) u72 72),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u37 Z1961 37),(R Z7013 u6 6),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2950 57),(R (R Z3994 u8 8) u72 72)⟩,⟨⟨(R Z1253 u72 72),Z5490,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u108 Z2259 108),(R Z7429 u16 16),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3219,Z4226⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4238,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5508,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2264 108),(R (R (R (R Z7440 u16 16) u30 30) u52 52) u116 116),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3240⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4468,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R (R Z1499 u77 77) u85 85),(R (R (R Z6335 u16 16) u52 52) u116 116),(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,⟨(R (R Z2563 u18 18) u52 52),Z7810,(R (R Z2563 u18 18) u52 52),(R (R Z2563 u18 18) u52 52)⟩,Z3339⟩,⟨⟨Z759,Z4616,Z759,Z759⟩,⟨Z1712,(R (R (R Z6835 u30 30) u52 52) u116 116),Z1712,Z1712⟩,Z2829,Z3722⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4796 u8 8) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1972 37),(R Z7030 u6 6),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2955 57),(R (R Z4002 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4306,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z1365 27),Z5803,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u46 (R u14 Z2342 14) 46),(R (R Z7648 u52 52) u116 116),(R u46 (R u14 Z2342 14) 46),(R u46 (R u14 Z2342 14) 46)⟩,Z3268⟩,⟨⟨(R Z510 u78 78),Z4512,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u27 Z1554 27),Z6484,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2642 u116 116),Z3508⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4656,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1791,(R (R Z6886 u6 6) u16 16),Z1791,Z1791⟩,Z2863,Z3786⟩,⟨⟨(R u21 Z1152 21),(R (R Z4834 u8 8) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R Z2060 u72 72) u103 103),Z7115,(R (R Z2060 u72 72) u103 103),(R (R Z2060 u72 72) u103 103)⟩,(R u121 (R u91 Z3029 91) 121),(R (R Z4034 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4382,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1389 91),Z6000,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2427,(R (R Z7684 u52 52) u116 116),Z2427,Z2427⟩,Z3284⟩,⟨⟨Z565,Z4550,Z565,Z565⟩,⟨(R u91 Z1596 91),Z6688,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2753,Z3572⟩,⟨⟨(R u82 Z929 82),Z4692,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1851,(R (R Z6936 u6 6) u16 16),Z1851,Z1851⟩,Z2900,Z3839⟩,⟨⟨Z1199,(R (R Z4867 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u108 Z2147 108),(R (R (R Z7191 u10 10) u16 16) u30 30),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u121 Z3132 121),Z4082⟩⟩,⟨⟨⟨Z187,Z4422,Z187,Z187⟩,⟨(R u91 Z1421 91),(R Z6100 u6 6),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2470,(R (R Z7759 u52 52) u116 116),Z2470,Z2470⟩,Z3306⟩,⟨⟨(R u108 Z607 108),Z4584,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1648,(R Z6730 u6 6),Z1648,Z1648⟩,Z2793,Z3645⟩,⟨⟨(R u91 Z980 91),Z4728,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1902 101),(R Z6996 u6 6),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2935 121),Z3882⟩,⟨⟨Z1232,(R (R Z4902 u8 8) u72 72),Z1232,Z1232⟩,⟨Z2211,(R (R (R Z7268 u10 10) u52 52) u116 116),Z2211,Z2211⟩,Z3193,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4250,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5734,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2268 108),(R (R (R Z7457 u16 16) u52 52) u116 116),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3251⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4478,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1533,(R Z6348 u16 16),Z1533,Z1533⟩,⟨(R u82 Z2577 82),(R (R Z7843 u52 52) u116 116),(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3359⟩,⟨⟨(R Z771 u77 77),Z4624,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R Z1735 u38 38),(R (R Z6852 u52 52) u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2839,Z3746⟩,⟨⟨(R u82 Z1133 82),(R (R Z4802 u8 8) u72 72),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z2028,(R Z7034 u6 6),Z2028,Z2028⟩,(R u121 Z2975 121),(R (R Z4010 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4314,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u27 Z1374 27),Z5851,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2382,Z7655,Z2382,Z2382⟩,Z3272⟩,⟨⟨(R u27 Z522 27),Z4520,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1564 27),Z6572,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2700,Z3514⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4662,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1813 u103 103),(R (R (R Z6897 u6 6) u52 52) u116 116),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2873,Z3811⟩,⟨⟨(R u21 Z1164 21),(R (R Z4847 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u121 Z2093 121),Z7135,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3052,(R (R Z4040 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4390,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1393 91),(R Z6064 u6 6),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2433 u103 103),(R (R (R Z7701 u30 30) u52 52) u116 116),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3294⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4558,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R (R Z1627 u16 16) u30 30),(R (R Z6696 u52 52) u116 116),(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,Z2768,Z3613⟩,⟨⟨(R u82 Z933 82),Z4702,(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R u108 Z1859 108),(R (R (R (R Z6942 u6 6) u16 16) u52 52) u116 116),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R Z2907 u116 116),Z3859⟩,⟨⟨Z1203,(R (R Z4876 u8 8) u72 72),Z1203,Z1203⟩,⟨(R Z2168 u110 110),(R (R Z7199 u10 10) u16 16),(R Z2168 u110 110),(R Z2168 u110 110)⟩,(R u121 Z3142 121),Z4090⟩⟩,⟨⟨⟨Z191,Z4434,Z191,Z191⟩,⟨(R u91 Z1425 91),(R (R Z6174 u10 10) u16 16),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2480 108),Z7766,(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3311⟩,⟨⟨(R u108 Z611 108),Z4592,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1652,(R (R Z6744 u52 52) u116 116),Z1652,Z1652⟩,Z2800,Z3666⟩,⟨⟨Z1006,(R (R Z4747 u8 8) u72 72),Z1006,Z1006⟩,⟨(R u101 Z1934 101),(R Z7001 u6 6),(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u121 Z2941 121),(R (R Z3976 u8 8) u72 72)⟩,⟨⟨Z1240,Z5372,Z1240,Z1240⟩,⟨(R u108 Z2252 108),(R (R (R Z7287 u10 10) u52 52) u116 116),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3202,Z4202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4270,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z1344 82),Z5747,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u108 Z2272 108),(R Z7482 u16 16),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3259⟩,⟨⟨(R u65 Z441 65),Z4490,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1541,Z6474,Z1541,Z1541⟩,⟨(R Z2588 u116 116),Z7847,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3388⟩,⟨⟨(R Z776 u77 77),Z4638,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1760,(R (R Z6874 u52 52) u116 116),Z1760,Z1760⟩,(R Z2853 u103 103),Z3756⟩,⟨⟨Z1137,(R (R Z4809 u8 8) u72 72),Z1137,Z1137⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7042 u10 10) u30 30),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z2979 121),(R (R Z4018 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4346,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u91 Z1379 91),Z5871,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2401,Z7662,Z2401,Z2401⟩,Z3276⟩,⟨⟨(R u91 Z546 91),Z4530,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1571 27),Z6592,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u37 (R u21 Z2710 21) 37),Z3525⟩,⟨⟨(R u82 Z916 82),Z4672,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1818,(R (R Z6907 u6 6) u10 10),Z1818,Z1818⟩,(R Z2881 u52 52),Z3818⟩,⟨⟨Z1183,(R (R Z4856 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u121 Z2106 121),(R (R Z7148 u52 52) u116 116),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R (R Z3077 u44 44) u52 52),(R (R Z4048 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4402,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z1397 27),(R Z6083 u6 6),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u46 Z2438 46),(R (R (R Z7727 u30 30) u52 52) u116 116),(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3298⟩,⟨⟨(R u108 Z595 108),Z4568,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1636,(R (R Z6716 u6 6) u16 16),Z1636,Z1636⟩,(R Z2777 u38 38),Z3619⟩,⟨⟨(R u27 Z941 27),Z4710,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),(R Z6972 u6 6),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45)⟩,(R u57 Z2917 57),Z3863⟩,⟨⟨Z1210,(R (R Z4886 u8 8) u72 72),Z1210,Z1210⟩,⟨(R Z2194 u44 44),(R Z7235 u10 10),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 Z3150 121),Z4102⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4446,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1429 91),(R (R (R Z6219 u10 10) u52 52) u116 116),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u57 Z2490 57),(R (R Z7787 u52 52) u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3315⟩,⟨⟨(R u13 Z735 13),Z4600,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨Z1657,(R (R (R Z6760 u10 10) u52 52) u116 116),Z1657,Z1657⟩,Z2804,Z3690⟩,⟨⟨(R u82 Z1018 82),(R (R Z4781 u8 8) u72 72),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u101 Z1941 101),(R Z7008 u6 6),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 Z2947 57),(R (R Z3988 u8 8) u72 72)⟩,⟨⟨(R Z1250 u72 72),Z5461,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 Z2256 108),(R Z7424 u16 16),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R Z3208 u110 110),Z4218⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4292,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u82 Z1351 82),Z5751,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u101 Z2313 101),(R (R (R Z7639 u30 30) u52 52) u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3264⟩,⟨⟨(R Z506 u78 78),Z4500,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1550 u78 78),(R (R Z6478 u52 52) u116 116),(R Z1550 u78 78),(R Z1550 u78 78)⟩,(R Z2619 u52 52),Z3434⟩,⟨⟨Z822,Z4648,Z822,Z822⟩,⟨Z1765,(R (R Z6879 u52 52) u116 116),Z1765,Z1765⟩,(R Z2858 u103 103),Z3776⟩,⟨⟨Z1141,(R (R Z4819 u8 8) u72 72),Z1141,Z1141⟩,⟨Z2051,(R (R (R Z7078 u16 16) u52 52) u116 116),Z2051,Z2051⟩,(R u57 (R u27 Z3003 27) 57),(R (R Z4026 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4370,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u91 Z1383 91),Z5960,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2411,Z7679,Z2411,Z2411⟩,Z3280⟩,⟨⟨(R u91 Z555 91),Z4540,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1585 91),(R (R Z6674 u52 52) u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u101 Z2732 101),Z3564⟩,⟨⟨(R u82 Z922 82),Z4682,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1831,(R (R Z6914 u6 6) u10 10),Z1831,Z1831⟩,Z2893,Z3824⟩,⟨⟨(R Z1195 u85 85),(R (R Z4863 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u46 Z2122 46),(R (R Z7167 u52 52) u116 116),(R u46 Z2122 46),(R u46 Z2122 46)⟩,(R Z3100 u116 116),Z4068⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4410,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u27 Z1401 27),(R (R (R Z6088 u6 6) u52 52) u116 116),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2466 108),Z7739,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3302⟩,⟨⟨Z602,Z4576,Z602,Z602⟩,⟨Z1643,(R Z6723 u6 6),Z1643,Z1643⟩,Z2784,Z3635⟩,⟨⟨(R u91 Z967 91),Z4720,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1893 101),(R (R Z6983 u6 6) u30 30),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z2931 121),Z3875⟩,⟨⟨Z1219,(R (R Z4898 u8 8) u72 72),Z1219,Z1219⟩,⟨(R u108 Z2201 108),(R (R (R (R Z7244 u10 10) u30 30) u52 52) u116 116),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u46 Z3175 46),Z4112⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u78 78),Z4456,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R (R Z1494 u77 77) u85 85),(R Z6312 u16 16),(R (R Z1494 u77 77) u85 85),(R (R Z1494 u77 77) u85 85)⟩,⟨Z2537,(R (R Z7792 u52 52) u116 116),Z2537,Z2537⟩,Z3327⟩,⟨⟨(R Z749 u16 16),Z4608,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6825 u52 52) u116 116),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2813,Z3708⟩,⟨⟨(R Z1040 u116 116),(R (R Z4785 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1962 37),(R Z7014 u6 6),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2951 57),(R (R Z3995 u8 8) u72 72)⟩,⟨⟨Z1254,Z5503,Z1254,Z1254⟩,⟨(R u108 Z2260 108),(R (R (R Z7430 u16 16) u52 52) u116 116),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3233,Z4228⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24098 ok24098)
