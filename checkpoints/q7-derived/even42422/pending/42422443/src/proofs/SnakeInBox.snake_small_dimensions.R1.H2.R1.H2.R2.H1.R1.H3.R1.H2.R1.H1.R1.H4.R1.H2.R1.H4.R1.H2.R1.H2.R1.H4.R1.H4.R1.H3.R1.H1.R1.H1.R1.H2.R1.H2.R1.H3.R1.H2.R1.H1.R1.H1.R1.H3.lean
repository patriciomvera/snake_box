import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s24431 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 94568470110236) (lf 1138823) (lf 1138823)) (node (lf 11879653513) (lf 102265856147496) (lf 11879653513) (lf 11879653513)) (node (lf 5436465223) (lf 1112496871106445348) (lf 5436465223) (lf 5436465223)) (node (lf 991351) (lf 108861986488346) (lf 991351) (lf 991351))) (node (node (lf 14161240211) (lf 98967590363188) (lf 14161240211) (lf 14161240211)) (node (lf 93091568007182266614972436) (lf 7895918118056491204636) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430052505) (lf 84671522357256) (lf 14430052505) (lf 14430052505)) (node (lf 70926621089889) (lf 108864268189756) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 33537319477275) (lf 1144021520219095098) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738221977629) (lf 1144031964640034902) (lf 35738221977629) (lf 35738221977629)) (node (lf 15101321377) (lf 7674584201973245181964) (lf 15101321377) (lf 15101321377)) (lf 3178813)) (node (node (lf 10625612834976808796184) (lf 1035951072684589152) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1026932878649893058) (lf 1112470481216372748) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1941613) (lf 9530507278) (lf 1941613) (lf 1941613)) (lf 13087473688))) (node (node (node (lf 303117) (lf 1116978478823964700) (lf 303117) (lf 303117)) (node (lf 130304812884109) (lf 16912842876) (lf 130304812884109) (lf 130304812884109)) (node (lf 1513271053890756686) (lf 1112497972765573188) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8523849851) (lf 8191237162221244547104) (lf 8523849851) (lf 8523849851))) (node (node (lf 954862087519273109) (lf 136350985707640) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1515687) (lf 9150593952646429409308) (lf 1515687) (lf 1515687)) (node (lf 1117015867253129368) (lf 103363220307976) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3244303) (lf 13154385988) (lf 3244303) (lf 3244303))) (node (node (lf 10537361557) (lf 1116999922857476160) (lf 10537361557) (lf 10537361557)) (node (lf 139101174472877) (lf 9298239976024551850036) (lf 139101174472877) (lf 139101174472877)) (node (lf 13134604257418382426148) (lf 891789700623810572) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3391829)) (node (node (lf 1008911880453079192) (lf 1144039659006836836) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 44535120453641) (lf 98415686975500) (lf 44535120453641) (lf 44535120453641)) (node (lf 1974385) (lf 87970862596116) (lf 1974385) (lf 1974385)) (lf 13422911560))) (node (node (node (lf 92919001325703) (lf 1080950781316562974) (lf 92919001325703) (lf 92919001325703)) (node (lf 104465417232526) (lf 136351925076026) (lf 104465417232526) (lf 104465417232526)) (node (lf 1531287650685304852) (lf 14899634270) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 14020102025499227619388) (lf 8191147092427720228900) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10330428900450345598984) (lf 878304193998700596) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4362543145) (lf 8855301933377975222302) (lf 4362543145) (lf 4362543145)) (node (lf 1135030266031145164) (lf 6936615359831718608908) (lf 1135030266031145164) (lf 1135030266031145164)) (lf 3490077)) (node (node (lf 18144022454287) (lf 1135017070347386952) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953575583) (lf 9371954905720602493000) (lf 12953575583) (lf 12953575583)) (node (lf 15504007367) (lf 6936669404126758780942) (lf 15504007367) (lf 15504007367)) (lf 3539301)) (node (node (lf 1026919682362613922) (lf 1144052853146370172) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 14027399305) (lf 1112477078823108628) (lf 14027399305) (lf 14027399305)) (node (lf 2007267) (lf 8191237155624174780436) (lf 2007267) (lf 2007267)) (lf 16912572540))) (node (node (node (lf 918828892453707914) (lf 900827139132686376) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 132503030833321) (lf 139652339056726) (lf 132503030833321) (lf 132503030833321)) (node (lf 12618104419007622332438) (lf 5460875831733246869512) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 70927023841401) (lf 11006902308) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 32437673631771) (lf 1135014320561684532) (lf 32437673631771) (lf 32437673631771)) (node (lf 1531963) (lf 1080966176693944378) (lf 1531963) (lf 1531963)) (node (lf 9371954918371161194702) (lf 7231817308207136849932) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3178801)) (node (node (lf 8191075032088930599054) (lf 1144030862913814612) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557171361) (lf 806232303356608520) (lf 106115557171361) (lf 106115557171361)) (node (lf 16711983273) (lf 7231970431693979353102) (lf 16711983273) (lf 16711983273)) (lf 3375481)) (node (node (lf 1384489) (lf 138548935098396) (lf 1384489) (lf 1384489)) (node (lf 1925315) (lf 738678303241830432) (lf 1925315) (lf 1925315)) (node (lf 8389566565) (lf 8191075029336124031002) (lf 8389566565) (lf 8389566565)) (lf 963853892469833752)))) (node (node (node (node (lf 1204363) (lf 878307490923020316) (lf 1204363) (lf 1204363)) (node (lf 19999309870) (lf 131952670539816) (lf 19999309870) (lf 19999309870)) (node (lf 6375989263) (lf 12013830180) (lf 6375989263) (lf 6375989263)) (node (lf 2040055) (lf 10335813658) (lf 2040055) (lf 2040055))) (node (node (lf 46731190542357) (lf 105564660129856) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702859460773) (lf 774711505353768988) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101239449) (lf 7674566185375712411656) (lf 15101239449) (lf 15101239449)) (node (lf 3318163) (lf 12617515068) (lf 3318163) (lf 3318163))) (node (node (lf 18143888187405) (lf 954870336271843392) (lf 18143888187405) (lf 18143888187405)) (node (lf 11658630518499585720348) (lf 1117024660526923888) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 15101206689) (lf 7231970430594467725324) (lf 15101206689) (lf 15101206689)) (lf 3547567)) (node (node (lf 10625756967207516209176) (lf 1117015865977405536) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 56630687899719) (lf 806234502648332300) (lf 56630687899719) (lf 56630687899719)) (node (lf 139104127639725) (lf 7231817312605183361044) (lf 139104127639725) (lf 139104127639725)) (lf 13087522846))) (node (node (node (lf 565285) (lf 756691608145297438) (lf 565285) (lf 565285)) (node (lf 1062952877965025420) (lf 105564793733166) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1008921229322191048) (lf 1112511166905303108) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17114833147) (lf 8707755003485306273824) (lf 17114833147) (lf 17114833147))) (node (node (lf 5838725143) (lf 139649520590974) (lf 5838725143) (lf 5838725143)) (node (lf 1466535) (lf 9372062967922403770396) (lf 1466535) (lf 1466535)) (node (lf 1794259) (lf 107761266884616) (lf 1794259) (lf 1794259)) (node (lf 3227925) (lf 129755660517446) (lf 3227925) (lf 3227925))) (node (node (lf 88521223348365) (lf 1144021520621748288) (lf 88521223348365) (lf 88521223348365)) (node (lf 139100905971869) (lf 9150593972437638709312) (lf 139100905971869) (lf 139100905971869)) (node (lf 130307497681061) (lf 936825696897597452) (lf 130307497681061) (lf 130307497681061)) (lf 3359063)) (node (node (lf 1017911383462019235) (lf 1135033563021803622) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 14027399367) (lf 806234502782550030) (lf 14027399367) (lf 14027399367)) (node (lf 70926083956785) (lf 8191093040436098662420) (lf 70926083956785) (lf 70926083956785)) (lf 14362435670))) (node (node (node (lf 109961364447366) (lf 1135014319085289502) (lf 109961364447366) (lf 109961364447366)) (node (lf 62125695688745) (lf 125357211287616) (lf 62125695688745) (lf 62125695688745)) (node (lf 14295916741) (lf 129754385612908) (lf 14295916741) (lf 14295916741)) (node (lf 16980549869) (lf 7305793448880598712356) (lf 16980549869) (lf 16980549869))) (node (node (lf 88520954929289) (lf 900827139937992756) (lf 88520954929289) (lf 88520954929289)) (node (lf 8120639529) (lf 954857690277511208) (lf 8120639529) (lf 8120639529)) (node (lf 1135026967093543068) (lf 8707502790911056789516) (lf 1135026967093543068) (lf 1135026967093543068)) (lf 3490079)) (node (node (lf 86441664369572614550798358) (lf 963886881576763476) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819226783) (lf 9372026976508780085344) (lf 12819226783) (lf 12819226783)) (node (lf 16175128805) (lf 693632416530776078) (lf 16175128805) (lf 16175128805)) (lf 3506535)) (node (node (lf 3154452519) (lf 102264782405656) (lf 3154452519) (lf 3154452519)) (node (lf 876623) (lf 936847138716516372) (lf 876623) (lf 876623)) (node (lf 2023651) (lf 8707754996888236507156) (lf 2023651) (lf 2023651)) (lf 878287699444989976))) (node (node (node (lf 148439304617999) (lf 963877533915988008) (lf 148439304617999) (lf 148439304617999)) (node (lf 1080969475564880040) (lf 136354475212896) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14967038151) (lf 7305550239107557474312) (lf 14967038151) (lf 14967038151)) (node (lf 70927023808625) (lf 7674728336952530599984) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 10404369013426501156891) (lf 878307492936286266) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 855787295844221082) (lf 954873083708735560) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9371954918370892693662) (lf 84671790792716) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3391797)) (node (node (lf 8191210140077751713934) (lf 1026938372113596502) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 869299194305118384) (lf 1112496869227397128) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16174882985) (lf 7674728318260832927758) (lf 16174882985) (lf 16174882985)) (lf 3473785)) (node (node (lf 10920724719606218145800) (lf 102265185058846) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8634058124478226382986) (lf 882793492458659872) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 7852564533) (lf 7231862351899992031258) (lf 7852564533) (lf 7852564533)) (lf 1026927927625547800)))) (node (node (node (node (lf 1597587) (lf 963856091493089308) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 12886310976) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 12013928496) (lf 14966972615) (lf 14966972615)) (node (lf 2039929) (lf 738678308409212960) (lf 2039929) (lf 2039929))) (node (node (lf 99516071190675) (lf 116561320181844) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759972) (lf 1116987276057837596) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711950537) (lf 7305649318299359805448) (lf 16711950537) (lf 16711950537)) (node (lf 3547567) (lf 108864805060676) (lf 3547567) (lf 3547567))) (node (node (lf 10478020867438799962124) (lf 1008913531800387648) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 103916399665325) (lf 8265006131814288850990) (lf 103916399665325) (lf 103916399665325)) (node (lf 15772475619) (lf 8191237151226128269324) (lf 15772475619) (lf 15772475619)) (lf 3260747)) (node (node (lf 123708011454623) (lf 1144037463741677664) (lf 123708011454623) (lf 123708011454623)) (node (lf 8486466157489772093634) (lf 891811141905858572) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 139104396091565) (lf 693635715065659412) (lf 139104396091565) (lf 139104396091565)) (lf 1597612))) (node (node (node (lf 13355786375) (lf 878307491057238046) (lf 13355786375) (lf 13355786375)) (node (lf 3288719375) (lf 102266661453876) (lf 3288719375) (lf 3288719375)) (node (lf 1080987069898653896) (lf 107764153057348) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 17114816747) (lf 936836692013875232) (lf 17114816747) (lf 17114816747))) (node (node (lf 10671546503) (lf 900827139535339566) (lf 10671546503) (lf 10671546503)) (node (lf 2023615) (lf 954857689606422558) (lf 2023615) (lf 2023615)) (node (lf 16846151899) (lf 108860778528776) (lf 16846151899) (lf 16846151899)) (node (lf 3473689) (lf 129756331606096) (lf 3473689) (lf 3473689))) (node (node (lf 10805813389) (lf 1008916277022687304) (lf 10805813389) (lf 10805813389)) (node (lf 9298010295745849426076) (lf 9298239982621621616704) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15369543845) (lf 9396289548) (lf 15369543845) (lf 15369543845)) (lf 3490135)) (node (node (lf 99517145063587) (lf 1117024662070427760) (lf 99517145063587) (lf 99517145063587)) (node (lf 13490512009) (lf 1112497969141694478) (lf 13490512009) (lf 13490512009)) (node (lf 16174948529) (lf 8707655917696434176020) (lf 16174948529) (lf 16174948529)) (lf 15301959780))) (node (node (node (lf 1155211) (lf 107213927809064) (lf 1155211) (lf 1155211)) (node (lf 1369155862660497448) (lf 139650862661696) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1745045) (lf 5682227753418909384712) (lf 1745045) (lf 1745045)) (node (lf 1139548161054703804) (lf 107763145932836) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10805780629) (lf 1008913530995081268) (lf 10805780629) (lf 10805780629)) (node (lf 12416622745) (lf 8265006128515753967656) (lf 12416622745) (lf 12416622745)) (node (lf 53332690034719) (lf 6051198665889813790732) (lf 53332690034719) (lf 53332690034719)) (lf 3326241)) (node (node (lf 122606352326807) (lf 1035944471856726100) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738221944865) (lf 9298276037806919712880) (lf 35738221944865) (lf 35738221944865)) (node (lf 16175128777) (lf 87970459942926) (lf 16175128777) (lf 16175128777)) (lf 3309933)) (node (node (lf 11745435815) (lf 95667980976156) (lf 11745435815) (lf 11745435815)) (node (lf 1794253) (lf 846775146571595802) (lf 1794253) (lf 1794253)) (node (lf 1859763) (lf 114359142055956) (lf 1859763) (lf 1859763)) (lf 878297595049787416))) (node (node (node (lf 927828394254614662) (lf 1035935127954047016) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1482931) (lf 131956831289446) (lf 1482931) (lf 1482931)) (node (lf 15101255893) (lf 7305577260705321746440) (lf 15101255893) (lf 15101255893)) (node (lf 70927023743041) (lf 108863462883376) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 6862900449933387776138) (lf 1008913531397734458) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1126004372998078618) (lf 1080973873275338824) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332689952801) (lf 7231844329804901122060) (lf 53332689952801) (lf 53332689952801)) (lf 3359031)) (node (node (lf 53328528793629) (lf 1117010364661170262) (lf 53328528793629) (lf 53328528793629)) (node (lf 869298094524989600) (lf 936847137911209992) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1080990369708572840) (lf 8191246159524894654478) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3219847)) (node (node (lf 11342766217) (lf 123155906297886) (lf 11342766217) (lf 11342766217)) (node (lf 14027432077) (lf 891811143248035872) (lf 14027432077) (lf 14027432077)) (node (lf 16712114389) (lf 96767358402586) (lf 16712114389) (lf 16712114389)) (lf 1116976279800709144)))) (node (node (node (node (lf 172041) (lf 1026906486276390940) (lf 172041) (lf 172041)) (node (lf 130304007577741) (lf 15033794656) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 891816092325429308) (lf 1712209) (lf 1712209)) (node (lf 1693423836756623416) (lf 7231970441589584003104) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 810733705035423890) (lf 125355869429860) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 466967) (lf 9150539909450900865052) (lf 466967) (lf 466967)) (node (lf 1117015867253227720) (lf 7674638242969750470664) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3244301) (lf 8707863109667572662340) (lf 3244301) (lf 3244301))) (node (node (lf 103914654638235) (lf 1035935129564659776) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557138605) (lf 8855446057362144362542) (lf 106115557138605) (lf 106115557138605)) (node (lf 59930162520101) (lf 7674737324360576057356) (lf 59930162520101) (lf 59930162520101)) (lf 3260753)) (node (node (lf 123708011454617) (lf 1080989267981631588) (lf 123708011454617) (lf 123708011454617)) (node (lf 8486466157489704943750) (lf 1112511163147206668) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8855504637150434525356) (lf 7231844334202947633172) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 13087703092))) (node (node (node (lf 13356032135) (lf 963857191004717086) (lf 13356032135) (lf 13356032135)) (node (lf 105015240155279) (lf 105565599039546) (lf 105015240155279) (lf 105015240155279)) (node (lf 8043744303020015894674) (lf 13289021510) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2072701) (lf 1062937481580478496) (lf 2072701) (lf 2072701))) (node (node (lf 18143619751945) (lf 1080971124630487086) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362543157) (lf 1116987276192055326) (lf 4362543157) (lf 4362543157)) (node (lf 16980386005) (lf 129751499767816) (lf 16980386005) (lf 16980386005)) (node (lf 3195163) (lf 14899216478) (lf 3195163) (lf 3195163))) (node (node (lf 12684861589) (lf 1080973871060746312) (lf 12684861589) (lf 12684861589)) (node (lf 4228341791) (lf 9372081002112122585152) (lf 4228341791) (lf 4228341791)) (node (lf 1892455) (lf 7231790287708884205582) (lf 1892455) (lf 1892455)) (lf 3539297)) (node (node (lf 125906229469349) (lf 1144046259834699888) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646789) (lf 98415821193230) (lf 1646789) (lf 1646789)) (node (lf 811091) (lf 8191201126827155750932) (lf 811091) (lf 811091)) (lf 16107266160))) (node (node (node (lf 17985404941) (lf 837761898996252712) (lf 17985404941) (lf 17985404941)) (node (lf 132503030849709) (lf 123159664394326) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761367) (lf 7305541231908302716936) (lf 1761367) (lf 1761367)) (node (lf 140204511772894) (lf 936838891037130788) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 12416458905) (lf 1080962875944468532) (lf 12416458905) (lf 12416458905)) (node (lf 16711688377) (lf 900818893063913524) (lf 16711688377) (lf 16711688377)) (node (lf 69825364418591) (lf 8191020978444014092300) (lf 69825364418591) (lf 69825364418591)) (lf 3162411)) (node (node (lf 87421577519247) (lf 1117009265149542484) (lf 87421577519247) (lf 87421577519247)) (node (lf 96716463925156082222497824) (lf 806221308240166920) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16712081637) (lf 8191093037137563779086) (lf 16712081637) (lf 16712081637)) (lf 3359091)) (node (node (lf 11745419399) (lf 125354795368476) (lf 11745419399) (lf 11745419399)) (node (lf 1794255) (lf 936847139119169562) (lf 1794255) (lf 1794255)) (node (lf 8389599349) (lf 6936696432321592819738) (lf 8389599349) (lf 8389599349)) (lf 878307490654584856))) (node (node (node (lf 10134659219) (lf 1135014319756378152) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 139654620758136) (lf 1482805) (lf 1482805)) (node (lf 15101255881) (lf 6936669400828223897608) (lf 15101255881) (lf 15101255881)) (node (lf 70926889590849) (lf 129754184122416) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 8043618172539877081226) (lf 1116994971498381370) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723839311931) (lf 1117009267364134996) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843423) (lf 87970325725196) (lf 1843423) (lf 1843423)) (lf 3359035)) (node (node (lf 35736342732825) (lf 1144031962425442390) (lf 35736342732825) (lf 35736342732825)) (node (lf 1859779) (lf 16577003528) (lf 1859779) (lf 1859779)) (node (lf 893035) (lf 114358739402766) (lf 893035) (lf 893035)) (lf 3441021)) (node (node (lf 101716168319113) (lf 139648580960286) (lf 101716168319113) (lf 101716168319113)) (node (lf 1941709) (lf 16577200160) (lf 1941709) (lf 1941709)) (node (lf 16980549813) (lf 7674728324857902694426) (lf 16980549813) (lf 16980549813)) (lf 1143997877564981272))))) (node (node (node (node (node (lf 1204359) (lf 783712106397941788) (lf 1204359) (lf 1204359)) (node (lf 12416524425) (lf 105564391079976) (lf 12416524425) (lf 12416524425)) (node (lf 6376005711) (lf 891811143516471332) (lf 6376005711) (lf 6376005711)) (node (lf 1040503) (lf 114359544709146) (lf 1040503) (lf 1040503))) (node (node (lf 7748434236364146507923) (lf 107214464712756) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 8264852999531353325596) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711868569) (lf 6051252706886319079432) (lf 16711868569) (lf 16711868569)) (node (lf 70926621089857) (lf 114361826410556) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 15944730714125) (lf 900825487919087680) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311925) (lf 1080987067414872160) (lf 68723839311925) (lf 68723839311925)) (node (lf 123710025113761) (lf 90169349013516) (lf 123710025113761) (lf 123710025113761)) (lf 3350935)) (node (node (lf 10625756950164884652056) (lf 1080987065200279648) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1026937276696404162) (lf 806229005090111500) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1639371844329750628) (lf 5903651739295679725588) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 10470121500))) (node (node (node (lf 565261) (lf 1116999920441557020) (lf 565261) (lf 565261)) (node (lf 846773498580074636) (lf 17047060606) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1513271053890756680) (lf 936856486645727300) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 8389615707) (lf 8707745996286051516448) (lf 8389615707) (lf 8389615707))) (node (node (lf 1237015) (lf 136352529481848) (lf 1237015) (lf 1237015)) (node (lf 1515671) (lf 9371954881531346681884) (lf 1515671) (lf 1515671)) (node (lf 1117015867118911640) (lf 7305793433487435923464) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3260687) (lf 114362497499206) (lf 3260687) (lf 3260687))) (node (node (lf 103914386186381) (lf 1135012668542779456) (lf 103914386186381) (lf 103914386186381)) (node (lf 139101174472861) (lf 8265006138411358617658) (lf 139101174472861) (lf 139101174472861)) (node (lf 13134604253569890156580) (lf 8191291194421656813580) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3473749)) (node (node (lf 1008911880453062808) (lf 1144039662764933220) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 44535120437257) (lf 806225706689396750) (lf 44535120437257) (lf 44535120437257)) (node (lf 70926084186193) (lf 720657312829931540) (lf 70926084186193) (lf 70926084186193)) (lf 13423370312))) (node (node (node (lf 110511187370119) (lf 1080971123556745246) (lf 110511187370119) (lf 110511187370119)) (node (lf 104465350049934) (lf 138550948364346) (lf 104465350049934) (lf 104465350049934)) (node (lf 12544308434414017740820) (lf 135804585246814) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980599021) (lf 96768029491236) (lf 16980599021) (lf 16980599021))) (node (node (lf 10330428900450345582600) (lf 864790093830291508) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4362543129) (lf 8265042151815214858270) (lf 4362543129) (lf 4362543129)) (node (lf 1008926177527169180) (lf 7231763265011608305676) (lf 1008926177527169180) (lf 1008926177527169180)) (lf 3359007)) (node (node (lf 52229017165851) (lf 1144024265844047944) (lf 52229017165851) (lf 52229017165851)) (node (lf 17114341567) (lf 9298239994716249522262) (lf 17114341567) (lf 17114341567)) (node (lf 15504007335) (lf 7305604285601620901902) (lf 15504007335) (lf 15504007335)) (lf 3359079)) (node (node (lf 1026919682631049378) (lf 1144052856904466556) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14027399305) (lf 846775146168942612) (lf 14027399305) (lf 14027399305)) (node (lf 2007251) (lf 8707745989688981749780) (lf 2007251) (lf 2007251)) (lf 16913031292))) (node (node (node (lf 1171471) (lf 954855489308098600) (lf 1171471) (lf 1171471)) (node (lf 132504104607917) (lf 125359358771296) (lf 132504104607917) (lf 132504104607917)) (node (lf 12618104422856248573974) (lf 5682236760618164142088) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 70927023841393) (lf 7231970450385677025328) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 50031738724379) (lf 1144013270727770164) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124059) (lf 1144016571477246010) (lf 4094124059) (lf 4094124059)) (node (lf 8265145767599913156766) (lf 7305604284502109274124) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3211569)) (node (node (lf 8191210140627843104918) (lf 1144030866671910996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557105825) (lf 806234502379896840) (lf 106115557105825) (lf 106115557105825)) (node (lf 15369576617) (lf 7305757407988951777294) (lf 15369576617) (lf 15369576617)) (lf 3408249)) (node (node (lf 26940786647049) (lf 139648446742556) (lf 26940786647049) (lf 26940786647049)) (node (lf 1925339) (lf 806234503990509600) (lf 1925339) (lf 1925339)) (node (lf 8389566549) (lf 87971265249306) (lf 8389566549) (lf 8389566549)) (lf 1008889888743620632)))) (node (node (node (node (lf 1335435) (lf 900805696709787676) (lf 1335435) (lf 1335435)) (node (lf 163834346553390) (lf 11678351406) (lf 163834346553390) (lf 163834346553390)) (node (lf 14027448519) (lf 98417297588260) (lf 14027448519) (lf 14027448519)) (node (lf 2089207) (lf 7231862355198526914592) (lf 2089207) (lf 2089207))) (node (node (lf 46732801155093) (lf 107215270019136) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702859460757) (lf 783720903631814684) (lf 134702859460757) (lf 134702859460757)) (node (lf 16711852233) (lf 87970057289736) (lf 16711852233) (lf 16711852233)) (node (lf 3416479) (lf 7674737355146901635140) (lf 3416479) (lf 3416479))) (node (node (lf 33537319477269) (lf 963875882702389312) (lf 33537319477269) (lf 33537319477269)) (node (lf 106115557187765) (lf 1135039059036438640) (lf 106115557187765) (lf 106115557187765)) (node (lf 15101206689) (lf 7305757406889440149516) (lf 15101206689) (lf 15101206689)) (lf 3162439)) (node (node (lf 106113677910173) (lf 1135030260728823904) (lf 106113677910173) (lf 106113677910173)) (node (lf 1468220762757857351) (lf 846775145632071692) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 139104396091621) (lf 7305604288900155785236) (lf 139104396091621) (lf 139104396091621)) (lf 11275427880))) (node (node (node (lf 9597689991) (lf 878294296917508126) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877763625100) (lf 109962840309806) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1080978823360118984) (lf 1062957276212330564) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16980599019) (lf 108862389141536) (lf 16980599019) (lf 16980599019))) (node (node (lf 10268893331) (lf 139651064365182) (lf 10268893331) (lf 10268893331)) (node (lf 1466519) (lf 774711505487986718) (lf 1466519) (lf 1466519)) (node (lf 2056411) (lf 882780302345797640) (lf 2056411) (lf 2056411)) (node (lf 3375385) (lf 1062958372301406278) (lf 3375385) (lf 3375385))) (node (node (lf 103914654638229) (lf 954873081494143048) (lf 103914654638229) (lf 103914654638229)) (node (lf 139100905906333) (lf 9298167925027583557696) (lf 139100905906333) (lf 139100905906333)) (node (lf 16443613413) (lf 122055186694156) (lf 16443613413) (lf 16443613413)) (lf 3408215)) (node (node (lf 1351717) (lf 1144040758518464614) (lf 1351717) (lf 1351717)) (node (lf 114912455614601) (lf 846775145766289422) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175177937) (lf 90169885884436) (lf 16175177937) (lf 16175177937)) (lf 14362894422))) (node (node (node (lf 109962438189190) (lf 1144001176099864606) (lf 109962438189190) (lf 109962438189190)) (node (lf 62126769446959) (lf 131954281152576) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916693) (lf 1466496) (lf 14295916693) (lf 14295916693)) (node (lf 139104664527037) (lf 7674728330355460833316) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10805780631) (lf 954862086377865268) (lf 10805780631) (lf 10805780631)) (node (lf 8120639513) (lf 963864889532268584) (lf 8120639513) (lf 8120639513)) (node (lf 1135030265628426396) (lf 78074720927756) (lf 1135030265628426396) (lf 1135030265628426396)) (lf 3178785)) (node (node (lf 86441664369572614550765582) (lf 1008922877850550356) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325167) (lf 9298276029010826690656) (lf 17114325167) (lf 17114325167)) (node (lf 16711999717) (lf 6051252710184853962766) (lf 16711999717) (lf 16711999717)) (lf 3539303)) (node (node (lf 6912548903) (lf 131951596797976) (lf 6912548903) (lf 6912548903)) (node (lf 181426532859982) (lf 12013699092) (lf 181426532859982) (lf 181426532859982)) (node (lf 2056419) (lf 108861583835156) (lf 2056419) (lf 2056419)) (lf 878294296514854936))) (node (node (node (lf 1216014783430770703) (lf 1008898684836642856) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1080969475564863656) (lf 138553498501216) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14967038103) (lf 78074452492296) (lf 14967038103) (lf 14967038103)) (node (lf 70927023808609) (lf 8707746005082144538672) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1270064576834273307) (lf 900827140340645946) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1126004373065261234) (lf 963880282963492936) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9371950412022486253726) (lf 6051252709085342334988) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3473717)) (node (node (lf 1318945) (lf 1026938375871692886) (lf 1318945) (lf 1318945)) (node (lf 869299194305118368) (lf 891787497708085256) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16711753897) (lf 8191237152325639897102) (lf 16711753897) (lf 16711753897)) (lf 3506553)) (node (node (lf 97318121824421) (lf 105563719991326) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027432133) (lf 882803943993278496) (lf 14027432133) (lf 14027432133)) (node (lf 7852433461) (lf 90170288537626) (lf 7852433461) (lf 7852433461)) (lf 1035911486507892760)))) (node (node (node (node (lf 1597603) (lf 963877533110681628) (lf 1597603) (lf 1597603)) (node (lf 130304007577765) (lf 13423181896) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893165199) (lf 16577331248) (lf 13893165199) (lf 13893165199)) (node (lf 1693423836756623476) (lf 7231916398394055458848) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 99516339658901) (lf 117659288035414) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424759956) (lf 6862999529118679597084) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101141145) (lf 90169080578056) (lf 15101141145) (lf 15101141145)) (node (lf 3383707) (lf 8707800059272789360708) (lf 3383707) (lf 3383707))) (node (node (lf 10478020867438799912972) (lf 1026926277485690944) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 139100906021045) (lf 8265042160611307880494) (lf 139100906021045) (lf 139100906021045)) (node (lf 8634112179769926238370) (lf 8707745985290935238668) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178833)) (node (node (lf 106113677893785) (lf 1035953267949748324) (lf 106113677893785) (lf 106113677893785)) (node (lf 7896134315035445444742) (lf 936847138179645452) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139104127590573) (lf 6051252713483388846100) (lf 139104127590573) (lf 139104127590573)) (lf 11678081070))) (node (node (node (lf 10134610055) (lf 900806796221415454) (lf 10134610055) (lf 10134610055)) (node (lf 26941189316623) (lf 105565196386356) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839167571) (lf 936857586157355078) (lf 5839167571) (lf 5839167571)) (node (lf 17114816699) (lf 8707863089876363362336) (lf 17114816699) (lf 17114816699))) (node (node (lf 14429708439) (lf 963865987097739310) (lf 14429708439) (lf 14429708439)) (node (lf 1368215) (lf 963864888861179934) (lf 1368215) (lf 1368215)) (node (lf 14967070875) (lf 891787501600555016) (lf 14967070875) (lf 14967070875)) (node (lf 3490073) (lf 1062963869859545168) (lf 3490073) (lf 3490073))) (node (node (lf 12684894365) (lf 1008916280780783688) (lf 12684894365) (lf 12684894365)) (node (lf 4362592315) (lf 9372026958916594040896) (lf 4362592315) (lf 4362592315)) (node (lf 134706081079461) (lf 5682263785514463297550) (lf 134706081079461) (lf 134706081079461)) (lf 3318163)) (node (node (lf 99517413499043) (lf 1135039056821846128) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027399365) (lf 936847138313863182) (lf 14027399365) (lf 14027399365)) (node (lf 132506990543024) (lf 96766955749396) (lf 132506990543024) (lf 132506990543024)) (lf 15302418532))) (node (node (node (lf 1171595) (lf 878297596123529256) (lf 1171595) (lf 1171595)) (node (lf 1369155863667154990) (lf 123158724870216) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14295802005) (lf 6051162634893771505672) (lf 14295802005) (lf 14295802005)) (node (lf 2089087) (lf 8707755005684329529380) (lf 2089087) (lf 2089087))) (node (node (lf 10268876937) (lf 1026919680415924276) (lf 10268876937) (lf 10268876937)) (node (lf 16711622837) (lf 8855446054063609479208) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701911) (lf 6936642381429482881036) (lf 69825498701911) (lf 69825498701911)) (lf 3375401)) (node (node (lf 105014166282383) (lf 1035944475614822484) (lf 105014166282383) (lf 105014166282383)) (node (lf 70922862567473) (lf 9372063014101892137072) (lf 70922862567473) (lf 70922862567473)) (node (lf 16175128745) (lf 720654014295048206) (lf 16175128745) (lf 16175128745)) (lf 3342701)) (node (node (lf 11342766215) (lf 109961632350236) (lf 11342766215) (lf 11342766215)) (node (lf 1925325) (lf 882803943590625306) (lf 1925325) (lf 1925325)) (node (lf 1728691) (lf 122055723565076) (lf 1728691) (lf 1728691)) (lf 810731505138958360))) (node (node (node (lf 927837190347636870) (lf 1080956278874701864) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1532083) (lf 136355548954736) (lf 1532083) (lf 1532083)) (node (lf 14430150857) (lf 8191020976244990836744) (lf 14430150857) (lf 14430150857)) (node (lf 70927023611969) (lf 114361021104176) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 8043492070650799079562) (lf 1026927929907249210) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1548349) (lf 1117002670294368328) (lf 1548349) (lf 1548349)) (node (lf 70925010329633) (lf 7305631306099873546252) (lf 70925010329633) (lf 70925010329633)) (lf 3408183)) (node (node (lf 35736342749209) (lf 1117010368419266646) (lf 35736342749209) (lf 35736342749209)) (node (lf 1614019) (lf 1112503466297262088) (lf 1614019) (lf 1614019)) (node (lf 1117019166727536808) (lf 108861181181966) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3375485)) (node (node (lf 101716705222821) (lf 131951999451166) (lf 101716705222821) (lf 101716705222821)) (node (lf 1679557) (lf 936847139521822752) (lf 1679557) (lf 1679557)) (node (lf 16712114357) (lf 7231970438291049119770) (lf 16712114357) (lf 16712114357)) (lf 1116999920173121560)))) (node (node (node (node (lf 303113) (lf 1035935127148740636) (lf 303113) (lf 303113)) (node (lf 103915460010125) (lf 15302230116) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192777) (lf 1062952878165819452) (lf 62128917192777) (lf 62128917192777)) (node (lf 2040053) (lf 8191201133424225517600) (lf 2040053) (lf 2040053))) (node (node (lf 954848893111279762) (lf 125357413204068) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 93696104730989123072213014) (lf 8265105201110486532124) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1008923978503880856) (lf 96766150443016) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 3293453) (lf 122058944790596) (lf 3293453) (lf 3293453))) (node (node (lf 10805813403) (lf 1080969473014235200) (lf 10805813403) (lf 10805813403)) (node (lf 106115557138589) (lf 8265006135112823734324) (lf 106115557138589) (lf 106115557138589)) (node (lf 64328745918533) (lf 8191246158425383026700) (lf 64328745918533) (lf 64328745918533)) (lf 3293521)) (node (node (lf 864779649745649816) (lf 1117018061242564708) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1646665) (lf 1062947927746248716) (lf 1646665) (lf 1646665)) (node (lf 9298240007368015970476) (lf 7305631310497920057364) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 13087752250))) (node (node (node (lf 7305658333200028598407) (lf 1008893187278503966) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 855780697969049742) (lf 109963645616186) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1744981) (lf 16577511494) (lf 1744981) (lf 1744981)) (node (lf 70926889607277) (lf 10738466848) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 10330320810210796666888) (lf 1116999921649516590) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3825639465) (lf 1144008873956327454) (lf 3825639465) (lf 3825639465)) (node (lf 15101239453) (lf 9127854088) (lf 15101239453) (lf 15101239453)) (node (lf 3244315) (lf 15838740588) (lf 3244315) (lf 3244315))) (node (node (lf 12684861581) (lf 1080973874818842696) (lf 12684861581) (lf 12684861581)) (node (lf 8523341883) (lf 8265096218100487585864) (lf 8523341883) (lf 8523341883)) (node (lf 1612353544697692198) (lf 7674512145478718750734) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3375461)) (node (node (lf 125906229502117) (lf 1135043458626453624) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490495625) (lf 806229005626982420) (lf 13490495625) (lf 13490495625)) (node (lf 111830139851395718072385586) (lf 103364025614356) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 16107724912))) (node (node (node (lf 94568470126730) (lf 864783496760524840) (lf 94568470126730) (lf 94568470126730)) (node (lf 106114751783081) (lf 131955757547606) (lf 106114751783081) (lf 106114751783081)) (node (lf 52232641372183) (lf 7674476113383164837896) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204511772862) (lf 122056797306916) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 12416393353) (lf 1080971125033140276) (lf 12416393353) (lf 12416393353)) (node (lf 12416524441) (lf 1080962878159061044) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862871) (lf 81373255860236) (lf 140202833862871) (lf 140202833862871)) (lf 3195179)) (node (node (lf 105014032031887) (lf 1117009268907638868) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115691421873) (lf 806222407751811080) (lf 106115691421873) (lf 106115691421873)) (node (lf 16175112393) (lf 90169483231246) (lf 16175112393) (lf 16175112393)) (lf 3391859)) (node (node (lf 15503581351) (lf 126454307012636) (lf 15503581351) (lf 15503581351)) (node (lf 1925327) (lf 1112511164086730778) (lf 1925327) (lf 1925327)) (node (lf 8121131109) (lf 7231844337501482516506) (lf 8121131109) (lf 8121131109)) (lf 900803497686532120))) (node (node (node (lf 10403094675) (lf 1144006673658003496) (lf 10403094675) (lf 10403094675)) (node (lf 33538661720085) (lf 900814493675225112) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711950551) (lf 7231817306008113594376) (lf 16711950551) (lf 16711950551)) (node (lf 70926889525345) (lf 11812208688) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 1286173) (lf 1116999922454822970) (lf 1286173) (lf 1286173)) (node (lf 33539064504349) (lf 1144030865128407124) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101321425) (lf 720652914783420428) (lf 15101321425) (lf 15101321425)) (lf 3391803)) (node (node (lf 53328528777241) (lf 1144031966183538774) (lf 53328528777241) (lf 53328528777241)) (node (lf 1613893) (lf 806222408020246540) (lf 1613893) (lf 1613893)) (node (lf 15906726115) (lf 936826796409225230) (lf 15906726115) (lf 15906726115)) (lf 3359103)) (node (node (lf 12416524453) (lf 11544100904) (lf 12416524453) (lf 12416524453)) (node (lf 1679501) (lf 98417029152800) (lf 1679501) (lf 1679501)) (node (lf 16443547829) (lf 8191237158922709663770) (lf 16443547829) (lf 16443547829)) (lf 1144021517937393688))))) (node (node (node (node (node (lf 1335431) (lf 878297595318222876) (lf 1335431) (lf 1335431)) (node (lf 6789194545579406164104) (lf 117659019165736) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436465167) (lf 936847139790258212) (lf 5436465167) (lf 5436465167)) (node (lf 974951) (lf 122056126218266) (lf 974951) (lf 974951))) (node (node (lf 1220629) (lf 102266125246522) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 9150296715071022415900) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101239497) (lf 6936696422425988169736) (lf 15101239497) (lf 15101239497)) (node (lf 70926620958785) (lf 122058407919676) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 33537051025429) (lf 900827140743299136) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723839311901) (lf 1144037462198173792) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843409) (lf 7305703363693911605260) (lf 1843409) (lf 1843409)) (lf 3375425)) (node (node (lf 10625756967207516225564) (lf 1080987068958376032) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1026937276964839618) (lf 1112473779751305228) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1639378441600868458) (lf 6493947549655459119124) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 13087506460))) (node (node (node (lf 303125) (lf 1135014318951071772) (lf 303125) (lf 303125)) (node (lf 1062952877965025444) (lf 98967723868206) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 132506252353737) (lf 1112503470323793988) (lf 132506252353737) (lf 132506252353737)) (node (lf 8389615675) (lf 107762877497376) (lf 8389615675) (lf 8389615675))) (node (node (lf 2080579607) (lf 138550008963196) (lf 2080579607) (lf 2080579607)) (node (lf 2023609) (lf 9150611967044938924060) (lf 2023609) (lf 2023609)) (node (lf 6376087579) (lf 8191237149027105013768) (lf 6376087579) (lf 6376087579)) (node (lf 3293455) (lf 936857582734803014) (lf 3293455) (lf 3293455))) (node (node (lf 10537361549) (lf 1135014321366990912) (lf 10537361549) (lf 10537361549)) (node (lf 103915996946589) (lf 8265042170506912530496) (lf 103915996946589) (lf 103915996946589)) (node (lf 15906676963) (lf 8707800028486463782924) (lf 15906676963) (lf 15906676963)) (lf 3490133)) (node (node (lf 11208532131) (lf 1080990367493259366) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 806229005224329230) (lf 13490512069) (lf 13490512069)) (node (lf 70926084186161) (lf 6936714443421567451156) (lf 70926084186161) (lf 70926084186161)) (lf 14228217940))) (node (node (node (lf 110512261111943) (lf 1116979578335592478) (lf 110512261111943) (lf 110512261111943)) (node (lf 1450033) (lf 109964048269376) (lf 1450033) (lf 1450033)) (node (lf 1531287650685190164) (lf 15839158380) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 139105067180221) (lf 7231970443788607258660) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 88520954929301) (lf 878307492533633076) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120705081) (lf 8855446048566051340318) (lf 8120705081) (lf 8120705081)) (node (lf 1135030266031145116) (lf 7305550241306580729868) (lf 1135030266031145116) (lf 1135030266031145116)) (lf 3408159)) (node (node (lf 52229017165839) (lf 1144024269602144328) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819325087) (lf 9150666047623862812768) (lf 12819325087) (lf 12819325087)) (node (lf 15503777959) (lf 7674539167076483022862) (lf 15503777959) (lf 15503777959)) (lf 3408231)) (node (node (lf 1026919682631073957) (lf 92369177608216) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1646729) (lf 882803943187972116) (lf 1646729) (lf 1646729)) (node (lf 2007219) (lf 107762072190996) (lf 2007219) (lf 2007219)) (lf 17046790270))) (node (node (node (lf 148437157003279) (lf 954870334661230632) (lf 148437157003279) (lf 148437157003279)) (node (lf 132504104607913) (lf 126458870415456) (lf 132504104607913) (lf 132504104607913)) (node (lf 14967038163) (lf 6936615357632695353352) (lf 14967038163) (lf 14967038163)) (node (lf 70927023841377) (lf 103365904662576) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1270046982769180699) (lf 1144021519816441908) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 94905178124558541550665754) (lf 1008911881190768704) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9371954918371161194654) (lf 7674539165976971395084) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3309873)) (node (node (lf 8191210140627843104910) (lf 1008923973604081750) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115288670369) (lf 846775145363636232) (lf 106115288670369) (lf 106115288670369)) (node (lf 16712081609) (lf 103363622961166) (lf 16712081609) (lf 16712081609)) (lf 3424633)) (node (node (lf 10920724719606218145828) (lf 11544018974) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1794187) (lf 738678307805233184) (lf 1794187) (lf 1794187)) (node (lf 8389566517) (lf 720660611364814874) (lf 8389566517) (lf 8389566517)) (lf 1008913529116033048)))) (node (node (node (node (lf 1597579) (lf 954848892238331932) (lf 1597579) (lf 1597579)) (node (lf 19999309882) (lf 12081004596) (lf 19999309882) (lf 19999309882)) (node (lf 14966989007) (lf 882803945067020336) (lf 14966989007) (lf 14966989007)) (node (lf 2023655) (lf 7305649331493499338784) (lf 2023655) (lf 2023655))) (node (node (lf 46732801187861) (lf 109964250415176) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322458773) (lf 954857689472204828) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295834777) (lf 720650715760164872) (lf 14295834777) (lf 14295834777)) (node (lf 3482023) (lf 8191246189211708604484) (lf 3482023) (lf 3482023))) (node (node (lf 33537319477261) (lf 963877535526600768) (lf 33537319477261) (lf 33537319477261)) (node (lf 106115557187757) (lf 1144050656337707128) (lf 106115557187757) (lf 106115557187757)) (node (lf 6913040483) (lf 103363488743436) (lf 6913040483) (lf 6913040483)) (lf 3227975)) (node (node (lf 106113677910169) (lf 1135030264486920288) (lf 106113677910169) (lf 106113677910169)) (node (lf 1468229558850879559) (lf 882803942651101196) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 132507057823917) (lf 8191048004439824875540) (lf 132507057823917) (lf 132507057823917)) (lf 13087604776))) (node (node (node (lf 10134560903) (lf 878300893987373086) (lf 10134560903) (lf 10134560903)) (node (lf 8707709976289488437388) (lf 131953073193006) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1080987069898670284) (lf 13154803780) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16980599003) (lf 891800695740088352) (lf 16980599003) (lf 16980599003))) (node (node (lf 10671562903) (lf 878300895061114926) (lf 10671562903) (lf 10671562903)) (node (lf 1564839) (lf 783720903766032414) (lf 1564839) (lf 1564839)) (node (lf 1794203) (lf 8191246156226359771144) (lf 1794203) (lf 1794203)) (node (lf 3408153) (lf 13288603718) (lf 3408153) (lf 3408153))) (node (node (lf 10805813397) (lf 954873085252239432) (lf 10805813397) (lf 10805813397)) (node (lf 7084401006900703232156) (lf 9371954901322555981888) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15906676933) (lf 999876091680899084) (lf 15906676933) (lf 15906676933)) (lf 3424599)) (node (node (lf 3557105701) (lf 1144040762276560998) (lf 3557105701) (lf 3557105701)) (node (lf 1646791) (lf 882803942785318926) (lf 1646791) (lf 1646791)) (node (lf 16175177905) (lf 7231916391796985692180) (lf 16175177905) (lf 16175177905)) (lf 15033524320))) (node (node (node (lf 900812294652502150) (lf 1144021518340046878) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 62126769446953) (lf 136352327729216) (lf 62126769446953) (lf 62126769446953)) (node (lf 1745093) (lf 5239505895649074839560) (lf 1745093) (lf 1745093)) (node (lf 16980549821) (lf 8191237164420267802660) (lf 16980549821) (lf 16980549821))) (node (node (lf 10268893321) (lf 954870335466537012) (lf 10268893321) (lf 10268893321)) (node (lf 12953526453) (lf 1008900885806055464) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 639588121490604044) (lf 1826911) (lf 1826911)) (lf 3211553)) (node (node (lf 88521357615247) (lf 1026937272601968724) (lf 88521357615247) (lf 88521357615247)) (node (lf 17114325151) (lf 9372063005305799114848) (lf 17114325151) (lf 17114325151)) (node (lf 15504023753) (lf 7231844330904412749838) (lf 15504023753) (lf 15504023753)) (lf 3178861)) (node (node (lf 6912598055) (lf 92369446043676) (lf 6912598055) (lf 6912598055)) (node (lf 1695949) (lf 1112477079225761818) (lf 1695949) (lf 1695949)) (node (lf 2056403) (lf 8191291198819703324692) (lf 2056403) (lf 2056403)) (lf 94568201674776))) (node (node (node (lf 1216014783430770703) (lf 1008913530189774888) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 434227) (lf 139653010145376) (lf 434227) (lf 434227)) (node (lf 14430036119) (lf 5682263782215928414216) (lf 14430036119) (lf 14430036119)) (node (lf 70927023808577) (lf 107763951239216) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 1270064576834289691) (lf 954870335869190202) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 9224227824150620029082) (lf 1008916279237279816) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 6493974566855176880140) (lf 1843297) (lf 1843297)) (lf 3506485)) (node (node (lf 18144022470681) (lf 1080981567642140758) (lf 18144022470681) (lf 18144022470681)) (node (lf 869299194305052832) (lf 891811141637423112) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1117024664420122824) (lf 8707745986390446866446) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3539321)) (node (node (lf 92919941079177) (lf 109961766567966) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712333) (lf 882793495881351200) (lf 1712333) (lf 1712333)) (node (lf 16980582645) (lf 7231916395095520575514) (lf 16980582645) (lf 16980582645)) (lf 1080947482781679640)))) (node (node (node (node (lf 873787397950750854) (lf 1008892087766876188) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 103915728511117) (lf 14228488276) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972559) (lf 882808893070671932) (lf 14966972559) (lf 14966972559)) (node (lf 13872528070710259515448) (lf 8707655924293503942688) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 117110136316053) (lf 123156846174304) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002839869819446395028) (lf 7084360458003596869660) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711950489) (lf 7231916385199915925512) (lf 16711950489) (lf 16711950489)) (node (lf 3178765) (lf 114362363281476) (lf 3178765) (lf 3178765))) (node (node (lf 88521223397525) (lf 1026927930309902400) (lf 88521223397525) (lf 88521223397525)) (node (lf 103916399599773) (lf 8855337970971087274030) (lf 103916399599773) (lf 103916399599773)) (node (lf 1876069) (lf 107761535320076) (lf 1876069) (lf 1876069)) (lf 3211601)) (node (node (lf 123705863938201) (lf 1035953271707844708) (lf 123705863938201) (lf 123705863938201)) (node (lf 8486430125394151096454) (lf 1112503466565697548) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9298240007368016167116) (lf 6493974571253223391252) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 13087653934))) (node (node (node (lf 13355835527) (lf 954849991749959710) (lf 13355835527) (lf 13355835527)) (node (lf 3154436111) (lf 131953475846196) (lf 3154436111) (lf 3154436111)) (node (lf 6107619411) (lf 1112503470458011718) (lf 6107619411) (lf 6107619411)) (node (lf 16846250171) (lf 122056528871456) (lf 16846250171) (lf 16846250171))) (node (node (lf 7895918115861830975622) (lf 1008913530592428078) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023591) (lf 1008900885134966814) (lf 2023591) (lf 2023591)) (node (lf 16846119067) (lf 114358336749576) (lf 16846119067) (lf 16846119067)) (node (lf 3522841) (lf 13959692368) (lf 3522841) (lf 3522841))) (node (node (lf 103914386137229) (lf 1026930679290298440) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592303) (lf 9298276011418640646208) (lf 4362592303) (lf 4362592303)) (node (lf 130307497435301) (lf 5903624714399380570126) (lf 130307497435301) (lf 130307497435301)) (lf 3490145)) (node (node (lf 125906229436579) (lf 1135039060579942512) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399365) (lf 1062947927880466446) (lf 14027399365) (lf 14027399365)) (node (lf 958547) (lf 7231970434992514236436) (lf 958547) (lf 958547)) (lf 15436177510))) (node (node (node (lf 1269899) (lf 810740301231980584) (lf 1269899) (lf 1269899)) (node (lf 1369155863667154984) (lf 139651399532616) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 14295802005) (lf 6936606350433440595976) (lf 14295802005) (lf 14295802005)) (node (lf 70927023595583) (lf 108862657576996) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 101715631349897) (lf 1026927929504596020) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526441) (lf 9371954888128416448552) (lf 12953526441) (lf 12953526441)) (node (lf 53332690001951) (lf 7231790286609372577804) (lf 53332690001951) (lf 53332690001951)) (lf 3457321)) (node (node (lf 122606352326799) (lf 1080980468130512980) (lf 122606352326799) (lf 122606352326799)) (node (lf 70922862567457) (lf 9372081028500401651824) (lf 70922862567457) (lf 70922862567457)) (node (lf 16711999657) (lf 6493992582353198022670) (lf 16711999657) (lf 16711999657)) (lf 3285391)) (node (node (lf 15503532199) (lf 116558702215196) (lf 15503532199) (lf 15503532199)) (node (lf 1679499) (lf 1112496870435356698) (lf 1679499) (lf 1679499)) (node (lf 9224480056518695862450) (lf 129752305074196) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 878300893584719896))) (node (node (node (lf 927837191354310794) (lf 1080971124227833896) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1466531) (lf 138554572243056) (lf 1466531) (lf 1466531)) (node (lf 16711868629) (lf 81372987424776) (lf 16711868629) (lf 16711868629)) (node (lf 70926889590897) (lf 8707863098672456384560) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 8043618172539944263818) (lf 1080966174479351866) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738222026805) (lf 1144024268058640456) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010214945) (lf 7674566187574735667212) (lf 70925010214945) (lf 70925010214945)) (lf 3506487)) (node (node (lf 53328528793625) (lf 1135024763170685014) (lf 53328528793625) (lf 53328528793625)) (node (lf 1630403) (lf 1062947927477813256) (lf 1630403) (lf 1630403)) (node (lf 1117024664419893416) (lf 891790800135438350) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3391869)) (node (node (lf 97318121808009) (lf 136350046027806) (lf 97318121808009) (lf 97318121808009)) (node (lf 15906480325) (lf 1062947929088426016) (lf 15906480325) (lf 15906480325)) (node (lf 16980549861) (lf 8191201130125690634266) (lf 16980549861) (lf 16980549861)) (lf 1134990678310223896)))) (node (node (node (node (lf 565257) (lf 1080949681804935196) (lf 565257) (lf 565257)) (node (lf 130304812884133) (lf 16107536496) (lf 130304812884133) (lf 130304812884133)) (node (lf 1513262256791076936) (lf 12617932860) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2039993) (lf 103364830920736) (lf 2039993) (lf 2039993))) (node (node (lf 954862087250813074) (lf 131952939196528) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1515699) (lf 9150548916650155622428) (lf 1515699) (lf 1515699)) (node (lf 1117015867253227672) (lf 7231970428395444469768) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 3162383) (lf 999906878006476868) (lf 3162383) (lf 3162383))) (node (node (lf 86322065875085) (lf 1080971125838446656) (lf 86322065875085) (lf 86322065875085)) (node (lf 139101174472885) (lf 8855301945472603127860) (lf 139101174472885) (lf 139101174472885)) (node (lf 59930162274341) (lf 8707754992490189996044) (lf 59930162274341) (lf 59930162274341)) (lf 3342673)) (node (node (lf 1008894837821505688) (lf 1117018065000661092) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 44535120453701) (lf 12013633548) (lf 44535120453701) (lf 44535120453701)) (node (lf 9298226494919463764140) (lf 8191075026037589147668) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 12886040640))) (node (node (node (lf 1122313) (lf 1008913529518686238) (lf 1122313) (lf 1122313)) (node (lf 104465417232550) (lf 123157785346106) (lf 104465417232550) (lf 104465417232550)) (node (lf 1531287650685304900) (lf 1062963873282097232) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 68727732019261) (lf 7231916400593078714404) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10330428900450345598996) (lf 1135014320159031342) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3825639449) (lf 6862999530218191224862) (lf 3825639449) (lf 3825639449)) (node (lf 16980385949) (lf 5682236762817187397644) (lf 16980385949) (lf 16980385949)) (lf 3277083)) (node (node (lf 6936696433977169445004) (lf 1117002668079775816) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953575611) (lf 8265105225299742343240) (lf 12953575611) (lf 12953575611)) (node (lf 13208400238163494748198) (lf 81373390077966) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3391845)) (node (node (lf 810742502202319010) (lf 1144050654123114616) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 13490495625) (lf 1112473780288176148) (lf 13490495625) (lf 13490495625)) (node (lf 2023669) (lf 7305793440084505690132) (lf 2023669) (lf 2023669)) (lf 16644137080))) (node (node (node (lf 112160656171146) (lf 878307491728326696) (lf 112160656171146) (lf 112160656171146)) (node (lf 132504104607919) (lf 136353804124246) (lf 132504104607919) (lf 132504104607919)) (node (lf 12618104422856248672326) (lf 76974940848136) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1148555360443547838) (lf 999889285820432420) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 6789122479188201341064) (lf 1116991672963498036) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622825) (lf 954865387127341114) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862815) (lf 5903651734897633214476) (lf 140202833862815) (lf 140202833862815)) (lf 3309867)) (node (node (lf 122608365592719) (lf 1135023663659057236) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115691421857) (lf 806225706286743560) (lf 106115691421857) (lf 106115691421857)) (node (lf 16175112361) (lf 8707655914397899292686) (lf 16175112361) (lf 16175112361)) (lf 3539315)) (node (node (lf 15503515783) (lf 131951865233436) (lf 15503515783) (lf 15503515783)) (node (lf 1695883) (lf 12013748250) (lf 1695883) (lf 1695883)) (node (lf 8121131093) (lf 7305631313796454940698) (lf 8121131093) (lf 8121131093)) (lf 900827138058944536))) (node (node (node (lf 14161191059) (lf 1144021519011135528) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 1080958478770372632) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101255833) (lf 7674539163777948139528) (lf 15101255833) (lf 15101255833)) (node (lf 70926889525313) (lf 7305793462074738245692) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 18143888236565) (lf 1135014320964337722) (lf 18143888236565) (lf 18143888236565)) (node (lf 68723570860085) (lf 1008923975818674262) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101321377) (lf 7231862344203410636812) (lf 15101321377) (lf 15101321377)) (lf 3440955)) (node (node (lf 53330676293661) (lf 1026943873429831776) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042054213) (lf 1112467182681440268) (lf 55531042054213) (lf 55531042054213)) (node (lf 16846266603) (lf 122055320911886) (lf 16846266603) (lf 16846266603)) (lf 3383707)) (node (node (lf 11342749833) (lf 95668786282536) (lf 11342749833) (lf 11342749833)) (node (lf 15906480269) (lf 846775147242684452) (lf 15906480269) (lf 15906480269)) (node (lf 16443416757) (lf 107762474844186) (lf 16443416757) (lf 16443416757)) (lf 756690508633669660))))) (node (node (node (node (node (lf 1597575) (lf 864776899690758172) (lf 1597575) (lf 1597575)) (node (lf 19998916654) (lf 123156577386536) (lf 19998916654) (lf 19998916654)) (node (lf 5302181903) (lf 1062947929356861476) (lf 5302181903) (lf 5302181903)) (node (lf 974935) (lf 129752707727386) (lf 974935) (lf 974935))) (node (node (lf 29139004497941) (lf 107214867365946) (lf 29139004497941) (lf 29139004497941)) (node (lf 103915996881045) (lf 9371657643955939688476) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711950549) (lf 7305631303900850290696) (lf 16711950549) (lf 16711950549)) (node (lf 70926084087873) (lf 129754989428796) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 33537051025421) (lf 954868683447631936) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570810909) (lf 1117018063457157220) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843361) (lf 96766418878476) (lf 1843361) (lf 1843361)) (lf 3408193)) (node (node (lf 10625756967207516225560) (lf 1117015862219309152) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1630279) (lf 1112477078286237708) (lf 1630279) (lf 1630279)) (node (lf 139104396091627) (lf 6936669407425293664276) (lf 139104396091627) (lf 139104396091627)) (lf 10604339230))) (node (node (node (lf 565269) (lf 1144000076588236828) (lf 565269) (lf 565269)) (node (lf 1062946280693858444) (lf 102266258800686) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8855446076609906966728) (lf 999906881429028932) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8523833403) (lf 882793496485330976) (lf 8523833403) (lf 8523833403))) (node (node (lf 5838675991) (lf 138551552737404) (lf 5838675991) (lf 5838675991)) (node (lf 1564851) (lf 9298239962830412316700) (lf 1564851) (lf 1564851)) (node (lf 1827035) (lf 8707745983091911983112) (lf 1827035) (lf 1827035)) (node (lf 3326223) (lf 122059079008326) (lf 3326223) (lf 3326223))) (node (node (lf 12684861595) (lf 1144019867797536832) (lf 12684861595) (lf 12684861595)) (node (lf 139100905971885) (lf 8855446067257749012544) (lf 139100905971885) (lf 139100905971885)) (node (lf 15369789605) (lf 114358605185036) (lf 15369789605) (lf 15369789605)) (lf 3539285)) (node (node (lf 15235063971) (lf 1117019164512288870) (lf 15235063971) (lf 15235063971)) (node (lf 14027399367) (lf 806232303759261710) (lf 14027399367) (lf 14027399367)) (node (lf 62129722499121) (lf 7231862348601457147924) (lf 62129722499121) (lf 62129722499121)) (lf 14228676692))) (node (node (node (lf 92369178402950) (lf 1116999920575774750) (lf 92369178402950) (lf 92369178402950)) (node (lf 35737416622121) (lf 123158187999296) (lf 35737416622121) (lf 35737416622121)) (node (lf 1745107) (lf 16577822828) (lf 1745107) (lf 1745107)) (node (lf 16980598973) (lf 103365099356196) (lf 16980598973) (lf 16980598973))) (node (node (lf 84122774184073) (lf 900818890849321012) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825541145) (lf 9298239963929923944478) (lf 3825541145) (lf 3825541145)) (node (lf 1135030266031079580) (lf 7674485122781442850828) (lf 1135030266031079580) (lf 1135030266031079580)) (lf 3440927)) (node (node (lf 52228882915343) (lf 963886877818667092) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325179) (lf 9298240000213807661152) (lf 17114325179) (lf 17114325179)) (node (lf 1108012517094375590) (lf 84671925010446) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3457383)) (node (node (lf 1368103) (lf 98966247473176) (lf 1368103) (lf 1368103)) (node (lf 745551) (lf 1112496870032703508) (lf 745551) (lf 745551)) (node (lf 2056439) (lf 882786899415564308) (lf 2056439) (lf 2056439)) (lf 17047249022))) (node (node (node (lf 148439304486927) (lf 963862688562855976) (lf 148439304486927) (lf 148439304486927)) (node (lf 1080961229026328744) (lf 131956428636256) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14430134471) (lf 7231763262812585050120) (lf 14430134471) (lf 14430134471)) (node (lf 70927023841345) (lf 7305793455477668479024) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1270064574955225115) (lf 864793392365174842) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 138001394393243) (lf 1080969475228827712) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371954918371161129118) (lf 8191048000041778364428) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3375413)) (node (node (lf 8191210140627843072142) (lf 1008923977362178134) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 7121298999747529801888) (lf 882803942382665736) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16712081577) (lf 7305793436785970806798) (lf 16712081577) (lf 16712081577)) (lf 3449251)) (node (node (lf 10920724715757726105608) (lf 95668115193886) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1925259) (lf 846775146974248992) (lf 1925259) (lf 1925259)) (node (lf 7852564565) (lf 6493992588950267789338) (lf 7852564565) (lf 7852564565)) (lf 1026904287253135384)))) (node (node (node (node (lf 1335443) (lf 954870333855924252) (lf 1335443) (lf 1335443)) (node (lf 103915728511141) (lf 12483657786) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448463) (lf 1112496871911751728) (lf 14027448463) (lf 14027448463)) (node (lf 2023639) (lf 90170691190816) (lf 2023639) (lf 2023639))) (node (node (lf 10182981059645553180693) (lf 116559776407636) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 6936804533563976614036) (lf 1080958479038808092) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711852185) (lf 7231862342004387381256) (lf 16711852185) (lf 16711852185)) (node (lf 3514795) (lf 8707755023276515573828) (lf 3514795) (lf 3514795))) (node (node (lf 10478020867438799962132) (lf 1008911878976176192) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 139101174472891) (lf 7084387489496965791790) (lf 139101174472891) (lf 139101174472891)) (node (lf 15504023779) (lf 7674728317161321299980) (lf 15504023779) (lf 15504023779)) (lf 3195211)) (node (node (lf 123705863954585) (lf 1144037459983581280) (lf 123705863954585) (lf 123705863954585)) (node (lf 127008023044231) (lf 1112496869495832588) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104396091597) (lf 84672327663636) (lf 139104396091597) (lf 139104396091597)) (lf 1409163))) (node (node (node (lf 11208302727) (lf 864777999202385950) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 136351119769646) (lf 1433647) (lf 1433647)) (node (lf 1080987069898670280) (lf 16577495108) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16980598971) (lf 114359947362336) (lf 16980598971) (lf 16980598971))) (node (node (lf 10671546515) (lf 878307492130979886) (lf 10671546515) (lf 10671546515)) (node (lf 1564823) (lf 900814494077878302) (lf 1564823) (lf 1564823)) (node (lf 14967070931) (lf 8707754990291166740488) (lf 14967070931) (lf 14967070931)) (node (lf 3424537) (lf 122059750096976) (lf 3424537) (lf 3424537))) (node (node (lf 103914654638221) (lf 963880284506996808) (lf 103914654638221) (lf 103914654638221)) (node (lf 9298023808194401697948) (lf 9150666030031676768320) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15906676901) (lf 129751768203276) (lf 15906676901) (lf 15906676901)) (lf 3473751)) (node (node (lf 55528894308389) (lf 1117024658312331376) (lf 55528894308389) (lf 55528894308389)) (node (lf 13490512009) (lf 891811142040076302) (lf 13490512009) (lf 13490512009)) (node (lf 132507057660081) (lf 7674638249566820237332) (lf 132507057660081) (lf 132507057660081)) (lf 15033983072))) (node (node (node (lf 109962438312073) (lf 94569275416616) (lf 109962438312073) (lf 109962438312073)) (node (lf 11216124835161333678120) (lf 138551351017536) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 2007253) (lf 5460866824533992112136) (lf 2007253) (lf 2007253)) (node (lf 16980484285) (lf 8707745998485074772004) (lf 16980484285) (lf 16980484285))) (node (node (lf 88520954912905) (lf 1008905281906409524) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416622761) (lf 1144008874627416104) (lf 12416622761) (lf 12416622761)) (node (lf 53332690034775) (lf 5903624713299868942348) (lf 53332690034775) (lf 53332690034775)) (lf 3277089)) (node (node (lf 88521357582479) (lf 1026937276360065108) (lf 88521357582479) (lf 88521357582479)) (node (lf 1581121) (lf 9372081019704308629600) (lf 1581121) (lf 1581121)) (node (lf 16712081639) (lf 7674566188674247294990) (lf 16712081639) (lf 16712081639)) (lf 3195245)) (node (node (lf 11342766243) (lf 11544002588) (lf 11342766243) (lf 11342766243)) (node (lf 1679555) (lf 806234503587856410) (lf 1679555) (lf 1679555)) (node (lf 2056371) (lf 8707800032884510294036) (lf 2056371) (lf 2056371)) (lf 107213927677976))) (node (node (node (lf 783713206178758790) (lf 1026927928699289640) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 483379) (lf 131956697071716) (lf 483379) (lf 483379)) (node (lf 9076798001593970114710) (lf 5903624711100845686792) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70927023743073) (lf 8707755012281399296048) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 102815008792731) (lf 1008908580441292858) (lf 102815008792731) (lf 102815008792731)) (node (lf 1126003273486450842) (lf 1026930677746794568) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 70925010329681) (lf 6936696424625011425292) (lf 70925010329681) (lf 70925010329681)) (lf 3522869)) (node (node (lf 35736342749213) (lf 1080981571400237142) (lf 35736342749213) (lf 35736342749213)) (node (lf 869299194036617376) (lf 1112497968739041288) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1117024664420122792) (lf 107761669537806) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3187075)) (node (node (lf 11879653543) (lf 117658348077086) (lf 11879653543) (lf 11879653543)) (node (lf 15906513101) (lf 1112496870838009888) (lf 15906513101) (lf 15906513101)) (node (lf 16712114405) (lf 8707655920994969059354) (lf 16712114405) (lf 16712114405)) (lf 1080971123154092056)))) (node (node (node (node (lf 106505) (lf 1008913529384468508) (lf 106505) (lf 106505)) (node (lf 130304812916909) (lf 14362706006) (lf 130304812916909) (lf 130304812916909)) (node (lf 999913480378695822) (lf 1112496872717058108) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1693419988264583224) (lf 96767761055776) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 117110136348821) (lf 123158389948512) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857884217955877012) (lf 8855301932278463594524) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711753881) (lf 7305703361494888349704) (lf 16711753881) (lf 16711753881)) (node (lf 3195149) (lf 936856483223175236) (lf 3195149) (lf 3195149))) (node (node (lf 88521223397517) (lf 1035933476740448320) (lf 88521223397517) (lf 88521223397517)) (node (lf 139100906021037) (lf 9371846805035894243374) (lf 139100906021037) (lf 139100906021037)) (node (lf 59930162520133) (lf 882782501369053196) (lf 59930162520133) (lf 59930162520133)) (lf 3244369)) (node (node (lf 123708011454621) (lf 1080989264223535204) (lf 123708011454621) (lf 123708011454621)) (node (lf 8486466154191170060422) (lf 999897532962947084) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9298240007368016167084) (lf 6936696429023057936404) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 12080734260))) (node (node (node (lf 13355901063) (lf 954870333990141982) (lf 13355901063) (lf 13355901063)) (node (lf 97318524477583) (lf 138550545711156) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430150867) (lf 1062958375723958342) (lf 14430150867) (lf 14430150867)) (node (lf 9372081034554964132026) (lf 129753110380576) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1253401) (lf 1035935128356700206) (lf 1253401) (lf 1253401)) (node (lf 9076653869361316282518) (lf 1026915283644481566) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16980336797) (lf 122054918258696) (lf 16980336797) (lf 16980336797)) (node (lf 3162395) (lf 129757271130206) (lf 3162395) (lf 3162395))) (node (node (lf 10537312397) (lf 1035937878545055816) (lf 10537312397) (lf 10537312397)) (node (lf 4362592287) (lf 9372062987713613070400) (lf 4362592287) (lf 4362592287)) (node (lf 9003074083391570215076) (lf 6936642382528994508814) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3514795)) (node (node (lf 99517413531813) (lf 1144046256076603504) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912455598217) (lf 12013649934) (lf 114912455598217) (lf 114912455598217)) (node (lf 1007699) (lf 7305757411287486660628) (lf 1007699) (lf 1007699)) (lf 15436636262))) (node (node (node (lf 1155085) (lf 878300894658461736) (lf 1155085) (lf 1155085)) (node (lf 106114751783085) (lf 123159530176596) (lf 106114751783085) (lf 106114751783085)) (node (lf 16443416725) (lf 7231754255613330292744) (lf 16443416725) (lf 16443416725)) (node (lf 115457138711704186634616894) (lf 114360215797796) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10805780617) (lf 1035926879670681652) (lf 10805780617) (lf 10805780617)) (node (lf 12953526425) (lf 1008901985586118702) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701855) (lf 7674512144379207122956) (lf 69825498701855) (lf 69825498701855)) (lf 3522857)) (node (node (lf 122608365609119) (lf 1080980471888609364) (lf 122608365609119) (lf 122608365609119)) (node (lf 70922862469153) (lf 9372081032898448162936) (lf 70922862469153) (lf 70922862469153)) (node (lf 15503794345) (lf 7231862345302922264590) (lf 15503794345) (lf 15503794345)) (lf 3482023)) (node (node (lf 15503515811) (lf 123155772080156) (lf 15503515811) (lf 15503515811)) (node (lf 1695939) (lf 891811142845382682) (lf 1695939) (lf 1695939)) (node (lf 2007157) (lf 9933160468) (lf 2007157) (lf 2007157)) (lf 864774700667502616))) (node (node (node (lf 7600842271574514024582) (lf 1116999921246863400) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1466515) (lf 139654083887216) (lf 1466515) (lf 1466515)) (node (lf 14430150809) (lf 5903651732698609958920) (lf 14430150809) (lf 14430150809)) (node (lf 70926889590881) (lf 122057602613296) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 8043618171440365453450) (lf 1080971125435793466) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738222026781) (lf 963886880033259604) (lf 35738222026781) (lf 35738222026781)) (node (lf 1585320401457250336) (lf 8191075021639542636556) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3522871)) (node (node (lf 53330676293663) (lf 1135024766928781398) (lf 53330676293663) (lf 53330676293663)) (node (lf 1728707) (lf 12013600776) (lf 1728707) (lf 1728707)) (node (lf 1117024664285675688) (lf 8707800029585975410702) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3416479)) (node (node (lf 11879653541) (lf 138549069316126) (lf 11879653541) (lf 11879653541)) (node (lf 13758931085) (lf 12013797408) (lf 13758931085) (lf 13758931085)) (node (lf 16980549845) (lf 7305793443383040573466) (lf 16980549845) (lf 16980549845)) (lf 1135014318682636312)))) (node (node (node (node (lf 172045) (lf 1080971123422527516) (lf 172045) (lf 172045)) (node (lf 130303739076749) (lf 16644407416) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513271052884099144) (lf 891820490371940420) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 2056315) (lf 7305793446681575456800) (lf 2056315) (lf 2056315))) (node (node (lf 954862087519248530) (lf 131954482970736) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1564857) (lf 9371909845535072895004) (lf 1564857) (lf 1564857)) (node (lf 1117010369560772760) (lf 7305757404690416893960) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 3211535) (lf 129755526299716) (lf 3211535) (lf 3211535))) (node (node (lf 103914386186389) (lf 1116998270033264704) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557073053) (lf 8855446060660679245876) (lf 106115557073053) (lf 106115557073053)) (node (lf 13134604257418382426180) (lf 108861046964236) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3375445)) (node (node (lf 8265006124671624773784) (lf 1135032463510175844) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 40136939708425) (lf 16577036300) (lf 40136939708425) (lf 40136939708425)) (node (lf 9298240007367613317292) (lf 8707583860102396117012) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 13087801408))) (node (node (node (lf 40134926082057) (lf 1026927928028200990) (lf 40134926082057) (lf 40134926082057)) (node (lf 96768768655502) (lf 131953878499386) (lf 96768768655502) (lf 96768768655502)) (node (lf 1531270608053633044) (lf 13960110160) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 70926889492541) (lf 7674638258362913259556) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10330428896601853558792) (lf 1144021519413788718) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8120639541) (lf 8265006123018195828766) (lf 8120639541) (lf 8120639541)) (node (lf 16980287645) (lf 5903597691702104670220) (lf 16980287645) (lf 16980287645)) (lf 3293467)) (node (node (lf 1302559) (lf 1117002671837872200) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 8412724213885960978504) (lf 12953575599) (lf 12953575599)) (node (lf 1612353544697462822) (lf 666610818766503950) (lf 1612353544697462822) (lf 1612353544697462822)) (lf 3457381)) (node (node (lf 1026915284316102818) (lf 1144050657881211000) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1712329) (lf 806232304161914900) (lf 1712329) (lf 1712329)) (node (lf 2056437) (lf 7674728321559367811092) (lf 2056437) (lf 2056437)) (lf 16644595832))) (node (node (node (lf 112161729912970) (lf 900812293779554344) (lf 112161729912970) (lf 112161729912970)) (node (lf 106114751766697) (lf 138552827412566) (lf 106114751766697) (lf 106114751766697)) (node (lf 12618104422856248672278) (lf 630578723212591112) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204243140798) (lf 129753378816036) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1269787) (lf 1116999922052169780) (lf 1269787) (lf 1269787)) (node (lf 9150449853405299277976) (lf 1008908582655885370) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202699579551) (lf 6936669403027247153164) (lf 140202699579551) (lf 140202699579551)) (lf 3326251)) (node (node (lf 7010483411371519295630) (lf 1135023667417153620) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115691323553) (lf 806229004821676040) (lf 106115691323553) (lf 106115691323553)) (node (lf 16711983305) (lf 96766553096206) (lf 16711983305) (lf 16711983305)) (lf 3252619)) (node (node (lf 8486285992611741450374) (lf 136349911810076) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794243) (lf 16577151002) (lf 1794243) (lf 1794243)) (node (lf 8121131061) (lf 7674566195271317061658) (lf 8121131061) (lf 8121131061)) (lf 954870333587488792))) (node (node (node (lf 10403111059) (lf 107214062059566) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025198314593337364) (lf 9298239960631389061144) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711868617) (lf 8191047997842755108872) (lf 16711868617) (lf 16711868617)) (node (lf 70926889394241) (lf 107764756545596) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 18143888236557) (lf 1144016569262653498) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570860061) (lf 1117010366875762774) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101321425) (lf 7305649320498383061004) (lf 15101321425) (lf 15101321425)) (lf 3506491)) (node (node (lf 53330676293657) (lf 1035951068926492768) (lf 53330676293657) (lf 53330676293657)) (node (lf 954875284611965122) (lf 806225706555179020) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 137454793089250) (lf 129751902421006) (lf 137454793089250) (lf 137454793089250)) (lf 10201686040)) (node (node (lf 12416589993) (lf 98967321215016) (lf 12416589993) (lf 12416589993)) (node (lf 1695823) (lf 882803944261713956) (lf 1695823) (lf 1695823)) (node (lf 9298276040562678857908) (lf 8191246166121964421146) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 878294296783290396))))))
set_option maxRecDepth 524288 in
private def p24431 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x239e2c58650918703846ec417b82f6021c435c05500a2333c6c181071b2d028e7a484bf014621ac342885b0642213a051c2f30c020b247a980a3119e1f8c40a826d0bbe021c356c27f035b1ba434587630c2d028e164800b0cd61a14051832110021f3444081bd02f6021c0d68d9281470bcc02a80531186222449387d7100e09b42ef8317010e05ec473827f1b061ba4070868b105e1ab41a6815f014602f27a9c31d064e3d46444868511293d261f283d5098e3d2c18f8f489e9f185c13e8f4d9dba1d8a7a5c923131619e448749238cee1a144914f49912a19dc4524f47869a057a39cc6b509ee1a4439c416588a2027a0b0c161055e0592055c60b01553d16219868f0e4a1102790c34d1e4137861718de09e870d0c1b74f418a0a130a79fc50509811abe3b386ae9e7b0cf41744f2180aa014c0598f209e770b342fe8271063a114414947478eae1d1a79acf3501793ce63bb86ac8eb31a4c3ac85ba8d573c243554f358d5a3b763bb86e88f6b18cc32e46f18d261bc414d47438efa1d0a134c29b1dba1aaa121c2430f1502ae1a1862901561972121c24304d21ef43da8f349e6f1a1c33789269e6b1e7433887c48f6b1ed424a897f8f8a19bc3d647b592fe1ed2630c8a90cde22523dac77f0f8a19bc33187ad0f82121c24887a1007e12f43d2877f00121e0c04d87b5011214040c88c610f0d3cce1f283d5098531b62e782b68d631b543ab86b084d331b413482430f5a19ec62d86290f81316e1a18f2892ff000462d49658c16197a498c96512fe0e2449840ab87ca0f7402a8053001a002c00084e3015606340af4c6d9e6631b2639c5fb052931b60008c5b04d2090c2d084f900a631cc1a1805502ca1ef430e8c6d06de0dac787831f04cd31ce2808191032e1ef4636c009090e124404d877f0f421e943c38783007e022463047058e0a0d62630c05500a63184639814718d93cce24a87bc9e630f14797c0d700993cae3148f298c16196a789c39d16d909a61218f2f04d213e4787c60b1e51326627c865c84d33cac12185a104d23cbc3de83dd07aa00340008495090e11ec78984910f3a0dfc1c987a1049a3c3c64c8c97073a3252797c79d0d0e1eb2796c91f0d0e261a795c2430b420f741ea83bf1e493ca61a5865e8f6b022402a805118da1ed46374c5181fa04246284c4f8712372a3dac0ff189d090e1ee83d504861ed4793c3bf0b623c9628284269e471a3c35947b58f6a1ef2790c4df02d1328e1398ca298af11341bf487384e6182c31985d48f6b1e2c3dc87b500021594439804d196a0f540068559070232a41ee854f072a32c41ce8c5690e71ed42b2854f0ab2120c247887318ad3c7e219843c9e2f181429d4f15922e244c4858f19120d21ce00083dd072a0f540068381009621ca3dac00107ba15942a78395001a15641ea83811e2a3c5c241848f0f6a315a78ec65b1e370a9c2ea47b58f521e943da87b11e330e241be8e90913322640d788809e2f3c3c3ed4f15807e1e824cbc27105210a5613882948487090c4cb87b89e2700046334f1188ee130a787c03f0efd3c364b4837d128d3c2e1f283d509913b1618d84c6994b034c0264ca38c663b12634c227063207024cbcf0d132d319e1e2804a932f328c4cb83dd07aa014c0068001008e1e4c3de87b50ab215941c087b1072a1e8463483890f5211d43d2837d18ce08c464a4c6980a631a41188c96932f0f741ea800d00021ef42ac85650906123c1c08395132d328e1ee83d500a6003400087bd0f161e4c2ac854f0aca0e043d887b5072a1e8401f877f0906123c3d487a507120df46b382311ccd316e1e2804c932f012c3d088738f621ed43d487a506fa0e2465148418ce6246a12cc5790b09090e1f283dd07aa014c00680011e160e6c12c860d03b6090c19f834b06923c3443989af123626dc420854b18b60e044cb8983092a121c23d804d0fda25544b684eb007e0df426c8ca49e1b153c3de4f0b8f721ef462bc5650f410966029823f04b2315c3dc4f098efa1ca262dc67f0ce626cc4db834b18b318a432d4c578ab21ef212cc39b0ae209643c7424198b6315c1ce8c58847f08fc15682409e0f12b4079428f84e20a3a782c2730c5e0bba1b8c27305d10db61b8829f06d93c0e5968b490d062d325a8cb2f16a2199c5a9405d82620172780c3430cb93bfe0948efd80a2017277dc46907253be6028821f07fa017a77bc2ad06d1118e30384629deb0fec09b805c872b0dd41ca4ef380a20fdc02f4ef1937a261c339891e85b70b5416d81a09ddf084402f40af84ee02bc0ea40ab815a02ac27183e5002901ce02980729ddb014c038807300960124059834905b60752765c0511d951b763b786d88d131a2436e4eeb819e0262774c5af08591b6e3b886da9dcf01a4766cecd0db53b96100804a9dc70b5c1b74ee18eee1d6a385c76f0e153b7e2bc85829dbb1df43784edb83ea012a76cc6d90ede1a5276bc1fd00953b561a686291d8d0f2603483c904113b4e34a869d8ede1a72064c0c9056d3b463b786b69d9f1ae4766c7710d3d3b2e1f8805e8863103c039442f885e0f3421847358e6e1cd2764c43308bd3b1e30584dd0cb9075630681d5056d3b161a382f085db0d1c31982ec9d870fdc1c04ec18c163afe0ed85468a4314342904ebd83fe07bc15b453b8a1a14ea309c6010c25) (q (ReplayFast.packedGroup 6 0x17742ef88ca835b197c30081ad10c61fd443341ad8cbe1e5c300826d0d2206b417986ac835b09b430084bd0b1a06b4140458d8c0206ac0d787f500a225d444989690cea08ac2c6896c8d2309b430080510c2e1d8c34586e904fe0a0417981ab035e223c4a684bd045616344aa468d8d221bba32fc2c9057e215222ec26d04fd0a5e12180a309120a5c40685dd08fa2044219865f0ffa0b2430087d6852f028c12182970a0206644c5879d0cda1f043e242978cbe028c23e84930912090c14b868d08ba14143c587a907aa00341bf87a50f4202a4300805500a6177421984410e3e1a4c39484610d661dfc6ed839d1bbd1e2e0b7879c88bb028c1218489092611f43c580d307aa00341bf880709fe20a43c384dd106a1174485866d12f120d64b0866d120d20a6414885b09ba19b443d445d899a0f74000800d07261e1c26e845d128619b4481445d859210cc2ee860100aa014430b87610ec61a4c34587290e421174221839f073a090463e80ff1911201e02a805302c220bc336884b0f83182c3e0478b8c020154029878a8d1b197c051847d0912090c300805500a61a343c5c4f902c21e2c16486d5106a177430b87630eee20e4219872108811b5602a80511b061b5466c80ff1b191b5602a8053028a050c699468d81460b5c14b848907aa0034249837f08fa0f74000839307ca015400480d3013e0c74669836b06860d04275868d10be219c42c887b1052038426c8dfb1bfe0e7c63f468d8012028c244809f04e20b5c2fc831d052206ac1b5833f06da091432f847d04861e9416486010bba185c3b187690d161a3439086d50882079421981c911651fd621987d78c2e11043b187cd8eee1c8232fc0a30cbe1e0a3e0c6290cb11dfe05481471d911ace6a7839d1a991a3e6798cf1073a33d232fc48907aa0034249837f08fa0f74000839300aa014c02885070a0a13e40b0865f01fa040c65f8cf319e233dc67a81470d1d197e02a850700a613e40b0850509120f54006849306fe11f41ee80010726014432f8cdd19ce32f46718ce519c20514347c39d1065197e249847d07ba0004006839309120f541bf850709f2197c02a8109009631da32fc0550d1e1acc0848ddb0cbe3772359c05500a605840288cdd19ce32f40a287868d1f014407e810319e633c432fc39f0f410a5e05184891e15028e12180a30cbe1dfc3e687c10fae0b2c300800110f6270433c85d9124e1fd42428471052e01344a18979007e029c30b876b0d1e1acc06088070976209a403c05500a231423fac05500a23c2c0cb813d063e22a23e6c2430cbe1dfc3eb80a300120214403887b138219e433a85d9124e26dc3fa82970136065c18d87cd06d90a5e1658601090a11c44a18979007e029c30b8297017d1fd600487f4900f090c3bf87c18cc21f023fac099097602723ebc7f50cc21fe23bfc77f01461f5c25e82430c020b2c79d8dd91e4205ac0c887970bbe1e0c3c38087014a201c05e4f218fae3cec6ec80a3097a0154029878309f205843cb80871e421e1a79dc0a3097a002404c87d70146002425e8f3b01353c860b68d829bb309c418e82cd0bf20a4a49cc9430cd224e23ebc0a30a0e1f5a403c6b30d1e1dac30b47d78cbe028c121805500a6002427c84bd0972058404d87d70cda1fe441389611e42212a3ebc009013601540298161100e241c3eb8dd9105d197e0518da50cbd37660b68dd89e4305cc6ecc0891b053696314860b09f219626c1c05500a634d46ce81471b05364e314860b09f23c026c3c77d0ec1197e30580a31b0e0d0c27c865e91330b2430088989b0f090c4c5c7c10cf21e724aec7570da925564ae867512a90bc6139863305e1230e16683689113249c342898e8ecb1d9c3b24885869a119427148819102263c330898a910319dc33589c0893b260c334898e8147090c1f283d50012028c261849d027204b404e83d507ca13042fc88851002220444a890f131e1a0c3148d93130522161b682cd06d60d0c3d6886b8d0219ac4db87cd84c622a224ec2430c22028c24e83d507ca1304261805500a21f3409e88890f5a1a043c78051110a08a432488c310d522264008881131e3c840d0488180a2002c34288a5111217e42fa8649038208aa3e6c32306563d4214bcf230ed505ee13882968147090c228844f014605ec0998f490f9a068a400c66b0cda243a3e6c2f30486180418e8321100222043e6808704da0afc2ef86ac99a701544d9c2731e79248e314865082f705ec3d6489983d2185c427c6d50eae1da20bdc3e507aa1a0433b866b114a230c0bd80fb098e213c3c7888584c61ee2427c0551e0a002c41d86290ca221ac42787cd110a227444081bd010e0bec2c588991b4921ae028800b0446164c0e0483b80a226dc43588a882f705ec41d48c384e20b3414948a59bb2248a41dc051107612fc40e880110d71644114483b80a2002c45289b3044608a42c681c082f7361c25f88a504c626ca051c3e507aa015402880a3027a131c782883b10d61a046ec836d1186334c0bd8d87903a098c4004cd38f9a098c3f648c39102098c46c486b80aa014409e88cf0fc62054477808705f621ac66980ff1b0d20ee02a8f0500a204f4029827105260a7c15182cd02be37643f1881511de243c41d817905ee230a6ecc6810cd61a144938889123618a46c9c5910ca1) (ReplayFast.packedGroup 6 0x27c1ee84eb00aa014c05180ab097a141c27c836d02c2097c45486690efe21121eec0a3035a02ac0cc83dd09d70c84450866911510f7616a836d06d6080415780dc848717d416a8271063a06e41484001814606b416a80ab097a0f540068009070a0004334882712c226841218493033224e41be83dd013e09c42fc831d052207dc1b643dd80aa01446ec869104ff366466a80ff1b11090e4b085dd104e180402a800901361fe46ec82cb0112238c30b826d0ec61a2c374827f05e60bec78288fe800312f41f283dd0012000409f85570f52026c6ec877f0ad611ec275879d0daa25344958243128d1e7625e88191016090c40846d580aa1ef436a816b1ba6363c0a3879c8f7b022404687d28f3b014c2838d348eff002404d805500a6256441087f109f202246c78d3d028e374a2abc00d07aa0e1425e805500a600242aa855712b2266c410893d06fa1dfc04d87f109f202246e08d89028e34e23bfc9bd027e0f941ee805500a211f40cc897109d613646fd8d1101fe3882000c05500a600042aa879c800312f400487a9013637641ee80010efe0e6c1ca856d08f61ef412188d3132625343f3808b189d1ef6004809b001a0f541c287e11022251c78680891b891ea624a84930ad91dfe25e805500a6002404d8dd90efe12443cec84509f206440b0477f8012026c02a8051118e24ac40588330fb6022c0c88da119b603fc6c7424387ba0034000845907320f541c284bd00120e6c2b68495013637643bf838904851dfe46b89510fd6022c1be8dc4848701540288d1f1d2238046e5837d020620320d6c1ad0156028c1ee83d5001a0004121882f1daa249c334891f0ad61554243847b0ac2240c1c9837f1e29090e0d680ab01460f9c1f283dd07aa00340058009000204fc3bf891f0ad61554243847b0ac2240c1c9837f122e241c485824312260e2449384eb06fa1364746477f835a02ac3348da5124d1bbe29285d48d6702a42198460835b02ac6d281ac893b182c26d865d055e11ba14bcf3508b9090e314860b0a2615b42f6848708f610e42ea82a7193106b633886830156028c1ee83d5001a00044de856b0aaa121c23d85610702250c1ca89ab12c225e478c89a08157090c05582970146090c055877f0c1217b42aa800d07ce002c2b081ac8157090c05180ab0ac21acc4d7832309391ace05180ab0ac2090c191849d0d650c8e305834318b102ae05583210486227405583210646228434088948647028c0558321063a0c8c304856b0dde1e741ae8c5918c11e7600581c301460b541f283d500020dbc15682050092123c26146ef8c120d6c62c897e8d6726f433789868cb709b42ef865a8d2711a4271465f888e1752121c0ab0c9a090a32dc601057e3d3a121c0a30ace090c305865a8487028c2b382430cb7197c3de458d81ae012216ec64f0b65090e00683e70016028c2ae8553035b144c314865b1e3618a41f283dd0f82221432d40ab8146090c2b38243014606b413882cf0bf20a4c05584510ddd090e05181ad04e20b3c2fc8291037206dc1f383d50b3219443148242835b028c1f383e5001a002c00481ad0d260b742f685670ac216343ce89830d661ea444e479d8f3a1ea4359890f0ce2263a2c6c5ed0c52163421c84650f811ea612f83690686090a3cec3d507ce166432888950c5219bc45446938f7a028c349877f05aa12741a1836904be1e723bfc77f130626bc342891a8eff3cb43bf8681121d1e7634988a1112a1a0444e477f8d061a144c146ad8bea239a349c69301461dfc3de86ad0f591dfe16a834304ca0da2349c1ad01461a4c132836d1e66064c377c56909451a4e3498ef0835b12fc0d6449d893a1a0433589b6852f1acc4878297131d1ace79b8841136d090e3d687c50cde1ee20d6c5f700aa3c1405183e7001a002c0d682430c52111c3de858d8c1615542b085131e39090e05183e507ba00241218ef10916123c23a809909c2159c2aa86b30b1a243c14bc6711305090e05183e507ba00340008243052e122c2478475072613842b385550d66163447788cf102a1f8c49882fb010e36da359c3dd000200341c988ff11c6209c4bc89430ff226ac17d8087071236da2c6c66f0fda25b446c881d11ea021c26982fb1b710a5e16a83e507ba01544c388f911ba20844de82fb0cde26bc13283690682211427384d701c237d2121c0a30012026424780d1130e26f41b6866f04ca26ba0d6c0a30bee090c02881ad0c52190c14b898f0cd2260c132822911290a5e02886810cd626dc1328229115106b62fb82430146194462d81ad0d0219ac4db8265107506b64c786690359090e34986290ca222944878683035b260c2c8889481570f941ea82710bf20b4437782928147090c05186ad0d65028e12186b30b1a0a5c0d680a3015619ac3bf832111511e5e30085dd1d92185c394cd870e5102ae16b834301560c8c1b540ab87ca0f54055477f85ae0db41b5834310d51bbe0498095098516362c686b3835a1eb22c6c2430b1a1ab6342879c8d272004444469191c602344b040ab9e2202aa2c6c0a3052e06b4121858d0156197e3d6866b0f8916360518193035a0f941ea8f10852f090c0d68f4b11020d0c05182d707ca0f5426381931e920daa0d6c0a304860a5c0ca81ad097a014402a813d13160c7c3c741ad88fa12240428093035a))) (q (q (ReplayFast.packedGroup 6 0x1144069809a88af0fe432484570991338e26480f719bb0d1438149c19382175229ac5351235336607d8058879308c41e44cd387fa087c0304cbf87fa08640304cbd8a8a0e5a64cc4590876127a644c3f5132531fe204814700d531f60d8801498ef02642fe809a98c3066c62dc33f06d11fc60aa84150fe131662be8c578af61752628c8c70baa15f41f449b787ea26da4cdc4091335313e0d385410a25270603e8438937b003c0df49b78a6a0e024d0c3f90a6614a44d049af87f2165444ac6490c86231c44a85d493570fe429585251343231c26384c30c86197a4cdc14700cd264e2968380931f1dd434bc6970d3d25462968950870b14d41c246ef8a561bba4c5c34b1e51261e1d6875693070f344bfc3db0b3125e60388033056d239e1fa853511cd032606a80c892eb0e6c2c649718a5e06fa4b6c5ad0a5e16624a3c453128d25a6108805a92c307f402349598d3a019a4aac06d1d9a08224a8c3fb11cd25360018048928f0eec1bf49438062005249ec469072124e62bc86f4841708c4773820a92630f3477e492b81ae013a413c51d0412209c2c147458e7a1d12493c1a50029247e03d80f292370fcc22a8384922f1a7446bc23100d5082e2bc8231041520e6319834705d51df61d683948eef104c01a80708eeb08c448747718d3a1d7e11880688ebb00ac77643c781fa0f1a3adc40111ad1ace30386b28a77181429d475788223bea39bc0511ddd14f6302853c8a7f181429f445f8c0e117a384c6071d91185630086148c2f180430b44618c0e118232bc6030cad09f6136827c850309b4140470384e620e236bc7090dad1ad638486b48dbf1c0c36f46a78e061a9a37ac7710de91cc639b87308e4b1cdc39246c18e6e1b0239fc7570e7d1cf63bb875a8e231ddc3ba470f8eee1cf237dc7770df51b0e3be86c28e1b1d7c38645bb8eba16ea1e5c71107951bd638783ca85371bd414d46f38de60a6a489c1171dfa0f44079490f880e01a23dec3730f79242e3058f00920f015478340f580aa03d2078c05501e103de02a80f681f3015407c439986ea0e621c8c375072101be029806e80ef014c03b46598c161962177c27305dd03ce02a80f288730ddc21c406180a2018202dc05100b50dfe1b9837e810709dc041429384e20a4a481c60d1d7d151e3068546872f0dd41cb439386ea0e4a289c3790a250e161b9838487070dcc1c141a984ea06a2038c05300e110c6029843080bf014402f446f8c1e11ba3dac3730f6923fe0288ef491f30dcc76148c78956231a40ac3f310291a4e208869291eb0f341ec84c291df08dc15b48e786e611341c248d3878a234a46ec02d11b9238e255865091bb00bc15b48d9883e1c5434bc7710d2e016202ec3f300b9235e1d0841e91a7035c100804e919f0dcc1f98c5691970a6c2dd8ee10de5231e25485d491670f14024476f84060ada35fc6bf021a1dba35fccf5020e377a344c6890d7d1bde14d87090ded1ae63b886b8915317b432848a583fa0712450c37307e60ef462b489d8ee21a5a44ac37707d10e061b9838085db09cc1764893894e130a447c3bf10a922260158046910b2144445824710fd2206150823c8f3b0ffc1f6879c90f70d44129486b8a6207022abc4f90aad1d6e3ad85ba90cf00140df46c98e6e1b223b7c10119c91c0676887008ecf001c1f4474f8e9e1dc438a46a98ebe1aa2396c7670e591ade0e8823c85d709cc17543c781720f1c0c086b70ede1b2a431c02b0095217e38e86d18e061b4203ac05300e9216e1a8818490b30a1415b47219e721c8242ac3ed0a1210a2425c3f100bb014402e484580a20fec02e484180220fa241dc229151d20e631782ea906b0fa4419c3790ba920be118825290530b5c1b348278dba1d321e3c3c701cd2076067804890330fc477e4815889a130a408c02b00e51d5622880a08d9f1d54367480b8d9a1dc435c80e68db31b643b786e0900f129c27348018bee19423f6c0510fd91fe61b983f70a620e023fac05500f63c1a3f8c0530fdb00ac03847eb821a01623f3c3fb00a60172211c3a303c6108c12a87e38dca1c6a3f0c3d1079a1f6e307860b09c11af63aa86bc8faf114c04d47d3879e0f543e2c27704ea0052399c1e104a91b9639986e4801300241fe80608f6b0fcc22a837e8ea3053c0a982b68a77072c29d44e98e661d42272c4e907b2139232ec3db07c6138a188c60b068e1ed2174c60b0cb90a46139831105260a4417481b300f600523dec3bb07051ee6138809305a20a4a3d2c2730f491ec61f283d508a213220b4c2a3053e05a23d4c507098d1e961a282e88f430b641a183688f3b0efc214478b8d3e1e1e3b8874e8eff159c250477b83fa06f2172c26f01c20b9237cc26f05c91ba6151829f02bd1b563be877a8d2312940a380e68d170abc1b74619832e0db22abc451098513ae386875f0d410f76769806685bb034c024424381161172055c77d0df1028e3008618800302ac3d080a30ad200020d6c349047502ae0d680010156028c1ea805500a600341cd837f0a0e141427c84bd02c20b7427583dd04861e1a1eec0a3000206b41ee44eb89d61e0a16ec26505ba0db2275c78b0f0d0f761ee837d0f490f762ae87b08487388402a80531a9a051c6ed41ad897202aa000c7b9015612e40d680ab1b2602ac0d684bd0146002400085610486) (ReplayFast.packedGroup 6 0x1fd609087f487030edc1c0501788020e841c6490787da14144834dff894e37fa80ac22100bd1e761f6879ca02710347925011878616c4807c505085d1636015858c9ddf054c3b7493180563bf449883cd1ddd1c6638c80e68ee31dc43894ee987de3ba242cc09100291076201841c807300e442c500d881e402e1df8f249e6b0fa4419c3771065338e1fd813700f612b46718f3481cf03f40735009843e1672803c40b1e490ed61da8531070140160f189fa86ff0ecc1bf452d8a5a3eba4c9c3f5076a264a801c50b1ead0e161fa8384874b0fcc1d2441d89e21072800c39f07153eae2268faa9fff0ecc3da4ffd8a1610ba367c1450d9d140e20685029ff70f0c1f88f949ff306347cd4ff787fa0182493c07b01e100e61ba8039124d11ae23584e28c8318943204ff58bd211727f9c5fd012a37d20cac09303293fc60e68f169fdf0b240514fed88a20a4a7f5c48f013107a601f81e89fd3179422e4fe7859a3f962fc89969fc7024c09e400b80163f860fa81be8f27189437c471184621e4a32bc6dd040d185630a86410e221d8a313c6270cad3f7e16785fb03720a52489c2d305251d3e3a78584832b0154028813d032a244a7b0c64f0b35244e04983e507aa0b4409982931ec217f426047ad8f5e1eb400a4117829a045c4898efd00060f340384f15863e0db2035c06b1e2a094a7eec35708421f8c1294fdb8c9a17527ecc4a7081a3f620fdc28303f606f27ecc4fb09cd0f1e082814106a202e41e34fd784621d7c78a8250878f0f1c0c086a300cd3f561f88efe9fa7086c02f4fd184360182281c50308513f3e168828e927b104449e4fcd8062012a7e5c0d3009d3f262f987b89f8f102c1d5803107293f160a98ebc9f8700ac2184fc1859e0a3a7dfc5330a5217527dec41500e13eee20184209e7b0f4479e4fb984de0ce437b4fb7839614f6286853c9083015425a82e710811af62d583ef08550f2e0df81c5034e0a242ea40eb8af20b8c1e586bd01d53ed61fe822100c13ece1a882549f630fc439b4f9589fe3e527b9c5a70af210843a7858290232044777ceef1ee53ebe1dc844d07053d2e7a58f169e4b0fb47924fad87f20f8c2c384c88f3b102c28283a7085111162228dd10a0a1e727afc52f0b2d1d5e01a85b586ea1d5a222c4011b96101469e80350806261c6e9443f888a16d421f4299857a3d7a061c0a90e1102ee0618299017532f601c8cbc9a6b00dc69a4fab87ee0dfa7d4c40b081a11ba3b6c76d0c2d3e9e253841109c13e960fb81c49f4707947d0c84f0c2d11062198440919714344654f9f806a104c1c94f9d89b236360548d8c9f370b5c1b5482f8dca20ba7ccc6170e1e1d8a420c84101ed3e5e1d1841c9f2b10342144a6386a220ba52bc4070715294e5298a5706fa298a7c9c13901413e4626e834d12c93e3e50c841b14253e3651a8a4b05ea28fa7c5c27104ee05927c1c0951f053e26096845588aa027a7c3c40500d13e1600e801b17fd1c6635e87189f0717f414a4f81880a01aa036c40700d93dfe202841e9efb100420f4f7b8b4e3d6a767cecf0d213de646e804c8997169c21044c5898a0f442654f77869208f27bac0ff00b13dce024804b03a2036a483c40f08510d1609d821500c108362bc820c862f000c256812501ee241c03084c7068a0c5c38149319262204210cc3fd04313dc61d7804d09060e4a316c1cb03cd167e2ac81be8b2f165c1e9859e82eb00fc44c40c1814a05d4060462b8c5618b41f44f6f873a10727b6c3fb0262130a2efc5df0c2d3dae0cb831b06d53da601a841300e53d9e2f182c30606090a7b2c34b1e550e061f583809ec70ca43dc4f618bf21ee27afc08b01793d762d3875a9eb7101420f86a700d13d6631482e89eaf16ac7aac3ef084d3d4e38b875a9ea308440304f4f824a018232ec65d09c20d347944f4b839a08227a4c49309851bae4ae86ea9d873b0c48f4f3d87c6166279dc11b095a130a79cc3e309853cde223844f18b13cd608e891e81b304c465f40cb81b2032c15b40e38db622742bc86f500b2038c1064f338c1215ba62bc59f0b3218ac62b4f2d8a62246a790c1f7042609aa78ec41502aa01c278dc9590e251a9e353871c9e33050403347178e1a1c5a78ac69d0dc13c46204814500d53c36001804c9e0f12cc0b34ef58bf63bd2459c0d311653c0620380669df70f140274557894e04dc2ab42b38566059a77ac1bb132d32261de8c889b070ee46c14ef187721ed2777c7ed06922042776c41502ba1fb2773c5790411337607b8cdd01e53b860fe81c08ebb0ebc2098031072a1d741c94ed980620dd41d787569da70fec0928efc9da3131c26185f70c561752764c035130f0dd44c343478c660d1c7944ec3868a03da532ca5314b20e2453242198432017a1d2c44d074a0dfa75fc3f7089a0ee41bf4dff89f213023b7c1f10edd036e06d80cd056d20d625383f909f2130c263844f088e190c62c883491df01c447780729bf710e42ea4df585a20a4a6efc5b30aed37062258c5891df0d244774acd848e2b326dcc1211b4b01ec07b4d9387d203dc31a82ea9b1f06d400a40e7828612940734d8d8866117c22087cd0e55361e2f9861d132d360e229837e8da71bc436981e89a9f15e41068ed900b11b3e67a818383061a8e36786a29a6b00e415b4cf5881205140334cf380f6)) (q (ReplayFast.packedGroup 6 0xefc803500d8b624032250c2710941424624984c4a11f0b8c1064fa385923e8a5efcbdd17be0ada846c5370ae5422e28483ed098d29ee2838a7aa0df0344096845120de40da844c5b11ffb0efc7fe4fcd87623f32287c5770aea143c29b465f889e197a843c0ff028624c2842c4ad024e131a841c139098942061e28ed6a0ff034c4b050438236418281bc50708a21312187c33d061e1c0a811c0d10a0e04b4262819f1fce028216fc61d05bd1d4606884510ea13dde1bc81a700293c8e1658616986f09c404e4b998b4a408a5c4c4ad01f12bc646380f895df17d429b4aed89de32ea0adc0d302b52b660698451094529ee09984c489430b3415b40c1804603020ffc61d094104a60688129013103060ff87e71a4e07fc3f380c08efb00d43be8f689167183c30584e4818307fc06083a3073a0e6c68f8c5d01ae013c0f88f76818303046834751825a026a060c01d018231720a9cff3052617e426240d581aa410a060c1ff01ae34bc2d3802b0a0e30dc0a9822d11660f1456c804f15e22bb453d82bd040607c42b3855d09422bcc577860f0bb6185c28e876b17123c8c3a880c1155d054e61b81ff0a0e035c6978133033a068c1b0814f02a6035c3f8837b078a013c0f88b99206e17142e88b89174214dc28e84ef167d40de0f883c50ede40dc83ec60909412e665cc8b970ea141be7f280a095b30f140278ad904060a3a61bc1ff0d9b00ac06b896083ff30dc0ff906e81d304045b786cd0d7203a22a6c54d073141be00e8cb484830d0c4b2415b88a2056a0ffcc37048207fc837507b930e39c283cc0291c8507fe0ff801d193530ce2bc8c32a0ef11942ea46358c6a0bba83ac10101d30b8c07450738b5238e27d9c5a71f6541c631c825883ff00740ff474583c2070221ac4350e8907fe64581ff1d9300a46494da5859e08120ffccb90b4e369420e841f03fe3b2465b4da5a05a1c5436d8027041a328463a82e105c636e4640411d823a36923bec4131eee076c3be506f803a30dc62e45218a423c5c3a1873aa0db00ac4595051864a070261bd051186d41ae3a686dd1dcd41468339050a0d30d0418f8366a0cf0f14832c1fd10c501fe03f8014a0bf09c413a81c081d712940754811878a2042828c3fb044b3bf402f80c78276089203cc0c700f2026a7b9c5a9204534b61ab8b2483f307e40f682b6994b0f146524c37986e216a08fc11f01ed327e0e085151dbd30de0fe802b078a329461ac02719b52dce27a84f11a592dbe0a181588ebb00ac02983750f8a1d7242dc0291a05056e1438f9282b3040442d403980a604843fa807b013e05640ad80388483090461b897916de2dcc1cf8c3496df0e8c1ce8b6e92f3104c4bc4c37848218242e485bd0c1a0e6c1bd886303fa14dc2d9856c986718fc2c2424180a6090461b8b93193e2dc41cf8c331d470dd4657c0350f89327e61e85d10b8a09c41cd837b00a600ac43180490f8a1f4c77e80d303fa2f2460285370a3a327c46a4c3787360e8c1ce8b770ba217141bd8053005632bc61b88630f8a07f460185370a3a1eca657c02b00a60dd43e24241a0be09046578ea3073e32d2671c451205a338a7a7c3fb1e9d32be120839b10c607f464b4c9f84f604ec7414c978052395a413c579104d24c61ab84f30309090682f83a3073a32c482f8241073a0e6c20a88111a3d09061ce83a320be0dec4988241190e32bc64b9051195a169c7dd87151ee6327c6484f7389e214747b95063824a12b42644c9f8f0e169c2bc8585205a327c31f8cb29263417c831839b10220f3402f893110c607f4015839d11664194738839d1d520e742d38dcb1c563a9c70087198e323eea832c1230449418e1ce905f1a3d03ae08080ea8caf0d4417182530cae1b82587c35105c62c3a379c6fb0de54176209905ca0c312b407a505f88260e6c82ec035072a416e2a28f778eee3ddc7b4505986820d9a408c02b1021415e26384c5089e231a6dcc4ad1b7141561aa8184a0a7014c01587c49f8b09c413a81c29f5b0f441f1859a91df00d43bb814f11dd25e6306860f006a0e62019c2130b5a14bc0fb8f33038a09c4019423987f2165c7d6859c83ff10046584033930600cc11b823912f20d940ff826a806701cc03a826700663f12444c0cf1111414620084031959321e1d1839d190d413e71d84ef1c6931461fc8c50a09b16b47af40e9894a050c0744ee580563b92198c27104e60cc2825c27704e603da824c39d083d411e1ce8f7ca08b046c25687a8a08707e40234f3f918e3cfa40ec02b10393eee2788fbaa0830f441f1859ca07f004c0de503d879a0f6c2ce503b8bf6265a4bcc75112f140e622384c8a06f183c05982b69e6718347995035881e1af61e186bca0670a1c0e2431787f60c5a7b8c0311ee140a61099028a0630f0c7725001880e4002817c5db0c2d3c862d68f209ed70b347b5496d842625b280ac3fd20293fe61a08ff88c4f101c1c6433b8676189a1a2c3fb0689177e15f85de8aaf0fec2ab415d882a05741a58076a05b0fec7e94fe7863a3f9a7c1c2d11f053d8e2fc8f62a057085c7b0c3f91ec140a61fc82010b5a25b429781bf034a069c1ed83c5000a409e2b885771ee2151a812c33f1f3533ce0908cf2a0470d5c129502183fa013a1d5c40b0756215280fc4a7203b13f4261501b87ee1cda80cc13700b5) (ReplayFast.packedGroup 6 0x27fc022802b0f8a40543cd879906ce1e7c17a8c19073a174e1e287a2808b060475f89c5044a27fc365804517e22e9c20087750d3a1c4c82485a917f501160c0824505520a9c11d8ebf138a08944ff86cb053a436c1b38045046228a41a88c19073a0f14515404583020914153829d044a3afc4e289ff21b60d9c1fe86cb00a217442e785c504ea174c138827717622eac1ce835100be1e7c4f48a45002a164c0228959149127fe12282a9054e0aac5f589ff175a08ec1188c27144e2d7c110815f1559289e5f58245054e0a741b38c1514370d4451449ff97d6014412282a7053a00ac3e2901506ce30544aac3510f3d08960d589c50d963afc0c0824500522fac6158c1f0af210044aa8bad00561f4c11249558462309c4aa49c59d7e06041228419144e27fc50d8221138a2d8c5b38b750182169c5ad88278462209a4e2c1811d7e289c4ff8a1b0442091420c89c517fe301c1d180c116fd271675f8a27030227fc14e82a9048a081415581e300522fac4e288ff01b927161388277138a02e45e281350131286e4ff829d055206041228a27040a3afc2e885c504e2293c5b189fb141a06bc50d90db0a6d293e4ff829d055206041228a27040a3afc8028bff0746436c5278c0716ff2ea45b0c5a704623d6a4ffc1811d7e289c5b08245054e0a741b382a9040a27fc5f38bfd03c6280c500c3571d1127fe0c08ebf144e2d8414e82a9048a0814139827116fe0d445f181e313fe0bd45004b7f83023afc5138b61048a0a9c14e8367055208141398a3914060b8c0f190e5179d2d8612282a7053a0d9c15482050ba217141388b6116c62d941a88a1112b227a452485930a6d2dee153829d04e609c41b7832c949f06041228a271d7e10640608bff00362d9a513c181048a0a9c14e902d06ce3afc1398a2717d630541a88a3921ca0b8c5e94a279df20604122841905520a9c060823b0302091477c841901820a9c14e902d06ce289c1d18b6116ca2d6c1a88a4e944f0604122841901820a9c14e836716f609cc1388a25144e28a417a8c1b1ef62eaa5bdc245054e0a741b385cf0b8a08c45d38bab06a219444f44b5f82463c1a5accecd1dcd293e1188a2893d309cc13889c9946628e417e8a4e938f2ddc0f18c0892b3280c0d78a32830330445ef8bf716f60602365c05112850f7602890c283032edc36583dd03011b2e0c08959002e1b2c5af4959830210144ac86950d3a019c0c080231142309a365c4051e0e03ec02c86950d3a019c09f86ca92b3256466c8f0692b300845e7909d041e1fac5e846cb84e609dc5c444b3842242720c0c18113d22f720c0c9e9080a0a9c155827304ee2e6c5c184b31e0e03ec6dc84ad024e03e45c5816712b21b2c389818111423b645c68b9121da41220c0cb7f053a0aac139827116b2037405c89c903020bd44e349e9854e0aac06f815f13d22e725cbc21121a927a61a283fb028209cc47f89e90e6e0b8c5fe802517852dee5fb8bdf21de2f2c5ce8bb707bb03fc202814107ba0162198c139066112ce09f827304ee2dec5c1814501f212cc5cb4f07854e0aac139827701e23c1c8254bcba1de2f2c00f8b9c97972f2c1398db9054e0aa4155829d170a30dc00b8b5ea1df08646084bdda1ca2f72870c02716b9309e1398277027e05040a28bd321c2309a875c1371f1521ae13a827110d542760fa909c97bf2fdc6088bdf21d543b62d18ba09e273c4c5b383a1183d3c4e1d18f12995f0dd40298cae8663193c19850e780462e725efcc1121ca0aa4153829d05562f7c47f90e71dca0a74155827301ba2f2c05c89c905c60d1460e50eba1ce43a600b8b9ca1cf3b945bb494384ea09dc1ba8942a1cb049486e4c3788a230da871c02b2185438625980f8a1bf049c86e4c3781a630da86ec4ad2095436e09d864f04420cc286cc0c11142303286bc3f918ae19242cb42e78a56314208fc07b05ce047a040c467010143560fb909ca1a73afc65350d187363eaa859c3fb0e6d020604090b282a70b440a9446587b613e4232865ca19f14c47d74f8f87f23e3a866c2c903c9432e62c8ad2a193007c6e250c780423942549c27b05c62a4a862c0251ca1430e1b987c4a18313d421050bf910606bc44d50bda17633540128cfca177008400f8da6a11b168c6984b85970a2e0c15b508584023bea7edcfcf009d3b961e28ee4988f311462382b69f1f193c84246478c8e3f6a70dcf8f1439366e304860d0b7a17248464d8b9b36042407f8d8a9bbb06bc32d4d9b9bba040c6cd4c6d8b8e31b2225ce1b1d0501f6225807d013542e6095864f206d42de78380f6a16b0c9404e50b3888e10e20f9c4a70d2507ae0f981eb056d42c61f684ad1e8311447a04f6f88023dba509ca1304c62912857c5af215b0f048074e1b9d1213d42778e1a93830fe422b84c90c86270280ec4a7025a4072855c3bf081a13fc7ab50a9877e403a5d8cbaf17621752853c3e309912b5628288f51e49224e27d8892822b045404c4ad38c9e0fe42ce49838b5a260a568cad315aa19c456842398c9e08e2135c267204a09aa852c3c50ae1428e1d8803100913f2e1e28fca994b00c46524c3784ee30da850c3c10855427e30686090ae9427613882750379426e1e08fcaa13302042ea50979e66425a809c3bf2025425e25081c0920f0efc48350958b62402a849c5b1200f)))) (q (q (ReplayFast.packedGroup 6 0xf4c79c46898db6423a106c2e320ea1a241064bb99c8a0b8c6f445cb8b7e172c29b4bb5815a13740b14767881e1d9c21844b5871232c209ac1351f6901561b882eb00f612d402a4bb1855a0a7c1024baf9faa38ea2c3c6430b0e192479a46e388a2407203cc451025a141c03c807d08de1b8a5d5c34106d10fae1f583b31f29109e27d840d084d19761ba846907d215f432e4b51889e37fa582c04f009600bc06d4b01859e3f9257fc2d31fd92bf61718de495770d040c88166957306dc6c34ab595722c3426c8afe95672acc57e8ab509b22c12559cb011566134c55d4b0189aa135c5804a49949e2d445248b32883b10743538cf4975333d43538fba974f0fc48504a4f8ca6293a288c66d0a2123be2289022830325e4477412f825e06022f5c07b1d850a062f58280974b0fb47ca4ba3804642ea5d0c12d206d2e6e109904c971701145f94b8382fa30f202ac0551b250f2e82f83ca96ff078c7eb48d7828a235a16ec3af05b92dee2028f1b1f2d2dd626a8e8496db16c48544b6580623b5a5afc0d7078a40823fcc3bd0ff124ae77c84e88a4b0e6c49542e78a4a0b9a5aec13119a52d6e1d18b6096af087c2cc4b5587b6165259ac3b31f5513ae2758a56966341440df4b2b8006012a587ca4916a22ab65248aac949f2c3c5a88a49149d2c3e33486710cc62cd2556c67d16ad2926341866d1491293e33486611661292633c8b548a2319843358b2a81030dd40288125095a141404083e9062e3b442888394823f12d408f4a2f82823c023b6c0a51f721db222ec45d021e1b0437646eb84fa1bac0f34281857a022c1404a2b85620a9c62b4a27944e28ac5948671169928ae3378687166d289e34186810cd22cb250dc57b0a2528262d18e8894070db427a8d2c83f301cc1a4807080ff06fc16781f911ba01fa477c41311dd27f65048a03049627f2435c04518451d4e7a990168dbf0d0c196c33d0c6d045643580231859038e0108023022a0cb401180e2865b05f42d18c0b10d630c2071c17d080a3dfc38a80e3143504560be8bb91752168c1968bab0c7e05f412c87530dbe011400b801f16b608345d182e3022a2e92196c04502660cb2435c1f710d5286e022827504e209dc5e98f89003e2eea4ffc03508260e523aac12d01a21d5208ac27104ee033c08a417d82fa1b2c61649c5842607dc29781c4825309c413b812892b30ff477f4943825e3ed2452c01d21c11b2e36590e68e8b035c371c3c509351b2e42280448d37234c02244e99dca0302196c27304e20d8c107832c830309cc13882150301115609883fb203d09d608d90dc83030d8c196417d8a5a0aa4153829d0556311a022c6cb04ea01140c0824508320304615817d16ea005c3a24275830209143658419008a030413a82710b4e1b8c22a817d17fe229434d84e903fa327a452c04508aa060412286cb083203040be905307be2fac3a280591eea03ec8258bd288ab06043a282450d96106402280c104e209dc4528715113a016400f801701f62d7422a8b66914b06043a285a7008a22947be8caf002e2db2452c04500a63a8c1cd81810b4e233c0c082450d96106402280c11e263df460f46e380421d120bec05321c501160c08711008905de34e8f86808b060436589ff02ee05f4371889d0302091415482a704760a741b78a29008a22920bec6e10d3a3e1c5d34045808a06041ab817d00b22e820bbc181048a011415482a7047628b43658a0b04520aac129825103c222944a1817721be057a4a1c181048a1b2c02282a9054e08ec505822704ea09c45fd8685145e15640e048a58302250c1ab88a5174d250e0c08bb9114b10143b8842082ef094c0bb89e68d97250c44e8715114a1d143658bf703020914153829d04e609c41b78959065e04e44e2842109ea312a4e2c01f0889256632786ca92871d143658bf70302091402c802101f603fc86f8b7b043a2f3a452c1810b52312a3bdc04100291d160228b9c8e2308c45db46cb83022fdc3888351008a09143658223054e0a741b3827504e21dec3a289e88ef706045fb871106a2091436582a7053a0d9c4f48591149606042d480451742005c5bb47458b263b82388c04503022fdc5c587450e2230643bd80530056430c0118c148ef72eac4c780fb01fe3c1c5e84711848a0aa415383751286414c11d871117551d160228b8b002e2d92365cc1d03022fdc12282a7053a0d9c1a88a10844b13d42788eb880d7087429788a4808b27143658ebf0302091420c8045044a01ac5f18beb17e22e9c20087750d3a1d143898bf50b4e4122035c06b21b601ac1fe8181048a0aa415384191d7e2714022822504760a741b3877b04622ea410f805e8ef71d1450d8bfc8e8b09d4138821f0a5e070a035c4190302091475f89c5008a089436582a7053a25643bd8367144e10043a28c2b182a2eb42d383510462309c0354a27848a0aa4153823b04e62ebc60c8231161e43945eb474584ea09c42008a27176a2eac2d390490e2a1c6c3c386e51dbe3ecc28a8744944f10043ba869d0e2641244ffc5a90b4e31224accbff1806301c5d487d3873a2d823bdc27504e2086c3bd422580a20a74139827100561f4c3e28efd00be0f5c3cd87990fda41a43cf82f5044a03045ff8fd31829089677c901517f901164e286cb1d7e01440c08245054e0a741398271044a) (q (ReplayFast.packedGroup 6 0x156021805506ce3762037c02b00dd015602a815302e2010c0ed8ff309890d9e068836c86771b5419d417183263f8a0a9c04302e2054a12fc84f04230b240e481e682a708440cc88ff02a50846021836c83d73a0c64e83a11cf907764ae81e680ab010c02a817183260db202ac05502e20d0483041db83320db20ecc4f10a75065624c819513f2134c4f741b39d123a142778e82832b135426b8a6082e30b44021836713a6128209ec5c1035103c60c6834102c5010e0218fe701e215d2021c195027a05c430881ab012203c402182451fe607dc0ec81db03ba21640d981ea83b709740ed856f0f06363a0cac1f702e218440d580f1008609147f98211032a219a108c13d01a240941688ef502e206ac0788043048a3fcc0f541d98ffe203c0ec85dd03b63e8c0e5881a83d72a2454683a31515076640287ff0746203a0b8c13d01e2010c0b88ff305a2125c54c81d90bce2a9477a8a9083b303c40218171092e124c5508481153a07644ec8aa909a63fcc54c808503d60d046c68a8483d703447cd41d981a20ab47cd413d81e2010c1228ff305a209c47e78293035616f42eb85f3027a03741af80cb03d6071c0ec8a911f462a220eec80d10421ff41d18802827b0f140b840f181e2064c049813d21663f3a078c05501e2024c7fc892681e305c416880f1072d07660d58245032b095c20d40f180aa0634821404381f605c40ec80d101f6010c0ca805b00aa097c0b8855b1ff203c40ec891b0b6216b42a8825d1fe60b447cd84f70686084426288f50bf23f94328807510ce12ac273848106e20e640ee8ab319ce040467b426b821a041c6ed41dd8b421a9a0ecc49302a503c649380f1137a3f3a0dac1a5037d0656168825f03ba40ec2fd81950422171c29780fb1fe61944262419585a2097c0ee85fb052640ec29381b50086065407d81711fe609c44638267067e12840ec8859079e3d2212fc0fb02e23fcc0fb8b01212107760b881dd092e15ba0eec1dd008709ac1e783cd04c6095c12f819501f605c47f982d1042213140a98fe5037606cc42c8043092e0eb42b781d3212e00ec1a0807484d709ac07d857582e23fcc8484397878a0372135c0fb05a23f9410882130bf23fcc47184c28423124c0b8419582e2124c1f283d51fe603ec261417182e23fcc1ea819507ca130c0b88ff307aa065410883e505a213247f2849504d50846131878e82e30b44108829301a6034402a817104c609741688211132e1ee44b481ab052609941228ff3069e16c47fc8f9b124e0d0c2ba8483092a15642a784e50706219c1cb89cf143227943478a128aeb27ec5058a1f07462852225c1c91f45106e4e689d513a2277c1d1c1c9219a0b242ee8fa0871f1824146c60d0ae508462fd85bd02e20994131805505a209c41468fcf0422054c43381991db60372146c5fb1fe60e0c2f985f90b82175c0b8826504ba098c2d08055010a024c1468db911fe13140cc8ff91f360ab41a181a9139e16c42b984f70a8e0dd47e68f6910b200dc1c7844b0d7e3a1420d83a318aa31e407f8c84883735845d48e1885d70f4c853417180aa3fcc13881710b7a17e42f985fb05d63f3c0498db911fe106c2bb825f139d106e26281990aee106c12f83410686165c56a84f908fa13dc51185750d7e282474346bf94420bfc50745758aea2c2c17f8ae08aeb3a147448575158e13645a145758cc22c2227bc6bf1d05030e26c80c288972abc5748af51f3a2baa20dcebd0aed0bae0b885f304d508460c980dd03ea2c145958edb0682219c108891e82e30b4414980d105a2265c4e0826b090612540b8426b83ee15dc2ba81bb03bb076c133417180aa0b444cb8ff30f7223d4262896903ee2b5414987b51b7202147fc8f9b0ca20d0c255826b09c206ec17581dd0836112c4f68a3b14aa05c426b8de088372cfc59d8ac3167a2d042f38f9c83bb077424c844b0d7e13bc20d84f115fa28fa24cca6d14b213644f841dd9d0a1afc24c8a5303ba344224cc41b147e27cc0b88de085d7126417584f713ad1a3e0b8868f08961afc0838c871bb52706168829301221ee44cb8ff304e2084c1fc89c11e7a130c7cd847d087228aa4e0c5291f360ac446389c11341278e16480a909b21e5a4e0c47d1381276e21c86370ba9276630583430941076e19f860d03b612824e9c5bd01a20a4a48fcb8902790dc6272802315660776742810d1c41075e85b80f083a7075c0ee885880ab0cf47cd818d0326074c19e8055123e0dc202ac3d907be0152175c2eb13a62a6c26c8aa293a7135c26a8a9e85d72a0c54084d3150d074e168833d052616fc175401583a600523a4c0d71df51cd62b3842e8d27142c74145b581ae428a02ac3d100a907fe23485b50d26055c0ff453b880a1dc426541ff997a34d406581fe839f06dc5804015839e005227bc7c11d72278c33789dd0a7613dc71a836d09ea16c4757453b8642273a27bc16b0f82278c75c866f13ba15644ec8567139a153c4ed853b0e921cd42b289d317863ebc27b848f1d36013c1d18cb6978727545e18bcb13bd2f0e3e08bc297971f0475c89e30cde27742b2855913a627647d7837d1d352f0e75c866b13c518c6318865888230ff402884110cbb13e4253865c806f13e425384690b6a1a4c7d380371e8d1a9e6848cc119be342c6778405028241243538f009777) (ReplayFast.packedGroup 6 0x1945bb820100e90196874805500ca30fc022812f183a05f42c085cf0b8a09cc1388c4b0ca218fc5108a371486098c17a89e880eb019461f817d0b02011402a8245021201d44228b9c80eb011429280e280cb16c402ac1a90b56015415382a9047a06a420780750b9e17442bf805307da1d9c25682ab094e223c0b14055982201945db81a90b56152402a81d720be0e046228c09185a14740c641d796ee015487485490aa2417c47c8f8480cb2edc38881d716ee075c0d485a100ca09444e383b5003a30b2032c2a70b9e3ca4370869d00ca01a409f84091fb231020ebc1a90b563f1c0eb41ef83961baa0c6c5a1031a311202ac5530352173c2e282a7053a15742d581ef03fa30446258b7704720da43288055183908e6874821b1f89075e15482a7053a075a0f7c2a9053a08147e382a703af0aac6088c47176e010c61c41d58b22198449241d386a6094a0dac27104ee3baa0d8c6d9049d06a62d9858102fa30fa0d2c7c7032b19b43df40dd87da03720c6cedf0e9a1a7436e83c882133b9486c40dd8782141421440a390d604bc60a407f946e0bd4521405586a627a2021c23116b21dd2020c4df069a02cc17485cd08dd00560208055034a0054021831906360c2c18e82f305a213147c1809501ba11dc0c6904302d6131422381b90bf609c403f85270baa187c4f28a0f139e03840b886fd0eca028c5348a6b140e0b242ec861681470ce40ca8a0514ba297c16486770145010606b804080b704246e24041808601540d2831906360c2c18e82f300b60d0c26284770081016e16881d500860c6c18c81b500b607bc14381a900aa0c2c18e82710362075c001908083631314246804b160a00bc0e981b083df010c18c831b139d07b61e784c683ab3b9407a836e836b005416880d318e5032631b883280ff182c03f4055802a01547ef80d3002a015416881b9033203240f782d100aa010c00a81b9033203241ad8fdf092607542fd84a10b9206d20eac043063a0c6c18c8489002a01542ae815283a7074c07f81031781074e5de8109179906d63da853683632e145c380fd1701054e1758f60827b1d8408f405580860c6418d8055139d03c619f825d06dd01560218319063a288402a81a500860c6450f405580860c641858a0f00aa010c18c89fb0c4a178c02182f301e205c437e8765023f0b2430b40f180860c6417980f1027a288a078c04306320b4407889e480ab12240d2804306320c2c5648af915ba0b24312811f15f6198402a411f8912010c185831915ba09bc0d28af90c020bcc16889d908fa03c40e38af715620ce40b880a90de50156244804306160c6456e81a515f2176402a81530ef103c61a1819909ba06c417480f1023e03720d4c01501a63f7a0d2c04306360c7424784950989065605484d502921b1c362872d0df6117c2db8170827b178c31282c90cc2185207ac341067e01ba061c7630c2d020e3b487630e7e1f3429185b90879010650b8a21141e2864041804114461dcc269833a8123030473540838cee199458640419442283c50f85d90c81005604880d300860c640208495063a0c6c24480911e16020c1ef81a5002a12b425380f10956242c23e81b4802b0b440fe80150ef604f414a4083812201040cc804306360c2c168808301ea13e40d84083808213e4021831d0082122418d84c9063202443de803d01e2124c24a847d010609141ad82010ae618344b281950942175c0e38a21143e288c33080c315f22bcc55a8b0706fa3a72061c61311321d845558ac9159e2b2c78480c2810701040cc80430632024407883cf063a0c6c2448f0b05a2034c249849508fa0e8c1b78295055a0d0c2e185c1010606a43bd81b5943e279450b8a2313f6278c50a41b18682120455d41a5895a12a4041419585a2034c24983e68123010c020819904720b4413880dd09260a1c24a8505032a377c13882d1008601040cc831d0636122424980dd01220a1c48d849508fa1ec427c830b032a0a2c175823906b615cc6cd89650942074c2a183df13b50656064835b04ca07542b640c997620dba020c23900860c6c185831d05a209c42628f83012a010406e8447091e123423b818d06ba410c04180c9036207540ca82b505ca0d9c289905681930c2c821835d06360c74064819593b21284272819481930d8c18d831d098a17f413880c92116377a064c1a5056a0f8c46385430a250106021831b063a13147c18319008202be0f681b48083010c18d831d061609c44ec8041031a0d74064904300ff22cc0ca404180860c6c18e84c51f06025418c8447091e123403f83e507be12b4255808300820a3203fc04306360c7426282d1012a12342478447089a11dc4ec8f8304720c641858271098e0f341ea83cf07a60fb42708637079603dc07a8003001e26f41a0816707263f8403f80af018230a46128c2117de13c453243cb80860c640418499051b0a341e54499879e0f54020c04118f908e6021831906360c74820823907f2122426344819dca0dba20dc1cd0a410f9e1cb8294874707f41cbc8671dad0656304860f032a2f6c621839707460f9c07089d70cee27821f3ca430cee28f21d1c9f10cee27da1cbc9df148203844fa4371879e0f842ce436787aa0f3c00a42e587ce0f8400a417186720b9202ac2ff0c81010e021805505a23bda0a9c7651fdd))) (q (q (ReplayFast.packedGroup 6 0x22522bac5750ce21a0c4df45b78b6e19c433e89c28b6f26e433389b48aeb24a433489208adb00fc3fb45438a86249433a89208a871a0c33e89ba8a171a0c4c4437f8f7e19d43e14315945e0c1e344869e84370f5c805421587be0c52104c5a711b103be2fc81c08127024c1b980231d41024e698809301de08241e782150e6e00a472c4215812603bc10a8eb306ea3a941048e7b0182010c6bd421581de024c2858e310432405410a85431cf508561e7805f1dfa086478a40c787be0044404830706fe2492049c56d0126142c1e7805f1dfa3c543cf409381260824285856d018e3a2473d8351003a3232063c13b1031024e0498e89042a3b2c10d901506e6001c1eb83c3174e031c025409381260f5c35e4093800e024c1e18ed6812720642858ecb0aea3c5473d809312aa2ebc6d140938412206476585751cf6142c78a85b704f60bcc00383d707862e9c024804b0126157446288d506a2147471c45b79032142c76585751e2a39ec4aa8e108aeb001c818420981de0dcc0038e97041215d48188e7a8aeb03bc1b98e9704123b2c40c850b1c4e0f3c00383d7048a3c543cf835107823a24025842b202a086c063456d87ae0f3c793420986e632ac10480191b8d14961e78efc84130dcc0778e9707be04dc10440ef81de39ec1e7873706e63a840148e608a43222c17a888281df10642858373048a1494713856d0aea142c1b985251c4e0dd471684010a42168412283cf07ae4124389869d202a3a241b687751aa616dc646805f0fda3bf43cf859101de1f0c17c879a8b6f142c2928373003a389a292c521048a106429285b28aff0f3c02f831f1df914962858245202a14922bace3901822d846a845218a421eea2b6c50b06e60dd4716839d1c4d150e4aa8e888a430dcc2908ea08a4b3a241b689548a43169c0148ebb1cc20f841e7852f16ad0e061f083cf042e0e0216fc0cb05bd13961ef84e48a17142c4228d308a17142c00b8373004632aa285c5d3000e25d227bc80911d20bfc49242a385461a2a18ac01101e60c5407c44e587f2190c3d444df8982025c26344d59cda08c46b743a3813a0e8c6c344c58c5222a2259c08b07ed12c616a82651e8512be18e82cd04ba316a251c0a3025200ec5f544a1869e168412689fc893322f433c88ba891b177430b4443814a0cdc37840bf886602fc390844284b70cfc12d836e852f0af404385e5060e0a5a20dc5e9083512067a286ec8533029c14c445f864e073a22ec1b71f81115e0c98828889b129c263410f821e1e4a223c60705361cc4231414981c20522216c03f07c9103e35780bc821f1bfc360810e87ef0af47f443e78dfe1b04088c111003e043a1eec08d01121f5213fc27f003e0f7467843e58bd206bc37543dd81fa33821eac0e107a90316062801487ab021c2f2830708b90f4e3749058842b085476543cb866a072416086d28757128c24d861b20ed0b6e09090b084130fb47a041b1846215e41048ecd0ebd031e0f0856703623b2c0638818836306c41e08ba30a0a2b620d8c1a11a0616846978d07036208bc1188fc3199506c62bc80290412345c6788357036106861d5850b078210bc06b804f07960f4416d80550342237402443cb8a160f0421780d7009e1dfc059850b078210bc06b804f0ace128c21b8fa910a9068628583cb085e0abc0d083430efe0f4c21b856709450f4e2378fa909cd0f46307907c87970f641e8842882a7193c0a943c9843a432a0a9cf610556054a0aac155033d053e0a78eee875316ac21743918c1e18341c843958b56102c1d48f5483ff141c25381fe800b0fe432789ab20ae131c2a083d9143600141ca43b7969a2d3c33c8b2c853f0a8c14f81668767193c0a943a3a16a026a1c0c3390b350dfe66e8f0486cf1244482435b9f22244219cc6450c9620ca18bc62b1001024e0498fce82930ce437c81490d921bfa01bc4f9006e0c5c4c3433b80620ec4026431b8c4a05c2175c31f06d50ba6767899a85cb103425783e8855b0ecc4db42ab87c6115c6e042a983f2058a146c21f203109de2ee84330e7909d62f2830304f909460df8d86849f10cc0458442847312c427041d78be6244a077c0ef0f4906a62f982d3052902fe05380be831b029c219808b08c21aac05f415f84023f32097c4051995028e01d812904e20634094803b0146007c5c640a3825200ec13a8bd302be30441398271014604bc098810515262ffa0c6c755178904a609480552151057e02a8ffc825f2e5c6084129987e008c5ce8045022a04a44524115825e04540c6412f825e015480986cb187d04be0af812e831b304401d869b1845057e4698c10825f2fdc62082ab18223b941538167008a00ec2e885c5025e06340a281a9022a2e4c25982190a6e30145c1851d02be2ada0d4c03b185906366088ee5176d04be61b804500aa007c8568bc88077228401d411580aa42b201dcc110076045400b802116c500ee097803b17260ecc097803b00aa403c5c9403b87ee0f741d2818d1dfa0dfc25d805505520aac217842d076e103c01d418d80ba06347728b71172e006c602418d874a0f7415482ab007612cc6028ef302bf085474190e517662e2c15382ab04e609c45ec815f02820b8c55e90eb04f62f22097c04500ba2e72084c0fb1029038e5278b0f167101d602a900a80cb0644038405580aa) (ReplayFast.packedGroup 6 0x184c04983e1079e0de41b9800d07ae0d4c39040f98c120f841e78379001a0f5c07c8271112903e62f6860900ee0784309858101260dcc00880f903a2073c2488497078a0efc04e86c7067220cc0ea862906a6170c6d6827b1c79073e03b81e103a203e404986130c1210ac1b980070022073c24a809d009a08ec0ea8339049730345b381e317fd08ee1b983d70df60d4c8018e69192a36b471e83a104f623220eace63193a078c72241d1802614bc0e041cf8b020dcc1eb81d481f316041b983d7047501de309858101260dcc1eb8077039e092c07c81d10477121c24581d59eae1b1c29041d183aa182421581d110ca159c2b5855512ae24b44a986870712252c23d894883ab17b4304801304e20ce44198d870c5214bc0ea825110fa1644338887483ab2ae436c41d18c1218741b981d50db2074473f83730d1108166068353182907460e8858106e60ce410e82a70d8e081481a823a88570dcc1ba8c1f0672158a0eac60906e6004442b842b10da12543e5809d011607541a98dac885719cc7b2887c83ab0dcc6da8bc5067103e60e780771eca075412581cf00ee10ac2c0809307be0f3c1bc800d07ae0dd42ba80f900aa240c28f8877134e15a449f858706e60dd43078c21071225ca28fc2c50cda268c4d685db0a1a3e6428f40f987c20f3c2cc80f91361075612581cf0856024c2c585c5039e01dc2c0837306ee182c1a586291eb20754377424b8856092c4454543859640ba125c42b10ba073c049837306ea164448e824b0aea24a42b585550cde241448c891108f63a441c4890c849710ac0e7885d08be23142c989150bd201dc2c0837906e60dd43058ec1069618a448c8f590a1a147c38787630bbe24842f6883303ab42ac36341cf80ee10ac2c08093049616f40e785d10aba15a42a986150c56150c49081d5122a24941398f0f0bc2143433b8831099a147c488873b09b63c2448683890152118a2a1c0930856092c0e785430b7a16e407c868f937e199c4dd45b98c2601dc357824a8ac70dcc1ba8e6706a639f2125c07708561604049837906ea217443c86410d4e19f433f8ec110ea21b443885650ab23e44787886110de20ac26684db0bc21434434851f071202a439d8f0908c501de215861301260dcc00383d700ee2174429824b10f21a9c33f886d1f221b22125c0930c2610ac03b885d0ac6182442983730bda16e443a8671049621f4606868e8b7301dc362456390a621741b9800707ae190443b86850cda21b443e8ed50d91148630485b883ab24842ba892903aa247207cc6790cda270c2c889b880ef10ac04980f900ee22bc29081cf093114860498521117e182c19c82a71e551486338866d1172159c45d407781f210ac04983730a4201dc2b18609185a0ce203bc61306e6001c1eb860b0d260ce403b8c0d04622eb22b1c3730aea1ba42b1891c8dd315d4374866d1362164445146e9937216444554693869a3caa290c42b0c26024c1b9800707ae073c26a807704e60d6c4dd86850cda26347c889c286b7024c35f86790cce3e444df42738126249449086610cee0d6c49440f98856184c049837301f2073c24c86b709a9073e1f083cf0ace15842ca40f9839e024c309842b01f20f3c02f861301260f841e7837906e600341eb859104e61cb43cf427386e6398c3cf809306e60d5c70c87bb01261a1c2d4824b0d2622d207cc3df06e6004411186d90b7a222c4518b010d0a19b444b88ab10723b5444380f90a422ee40108d08839f10ac13981ce8d130d4c73642738a5e024c1f083cf0d1209cc1f083cf06f200341eb8703056222520e7c42b0c26024c374852f07c20f3c3798599039e1be2396c353181a1c8660788948e231bec73183571c311bee1a983551c251be61b9879f0f761e543cd879904960bd473146f38b221e42374c52f07c20f3c344c5950ace1a2236fc6790f7d10ae309809307c20f7c1e7837306ee0dd43c682d5085616f436f836906da0ac41538343067a18dc37785950b5615a42b3864b0dd207f40db81eb0f861e6c17e87988dd30f3c003822317623bf40c980488dbf1e3421585bd06e60874728878d085616f411083730dbb008468a46d586e630ba2dec3e1079e166c2ae837088571e3416a861301260dcc36a8369064210ac2b1c055185e0ce2215c6d90b020f841e7837307ae16642b185bd067210ac36345bd8c1616f236cc3e1079e159c2b085988dab184c1b9800707ae0cfc1a080770da713543ca46cb89aa21fa364c07709a91b1e0be8c228d8b164442846bf8cf219fc4c446bd8fe619e43ec46b7800e0f5c03946af86961ada355c2a11ded1a9e43c866710f91a6e305868f8c5220ca13ac2b904e91a2e0458da68d131f0c3df86790f3d192e49f89410cc2251224cc499115d190632088788c8b125c02341bd8ac206f2315c62b1351190642e867910ed18ae4d3867912311856482893f0cf22502309c61306e6086468a461387c20f3c4b6802106e6005c3098c8e8b730f841e785b88c230f7c1e7848f0c21184e100800718cd184624a84c08ba70f841ef82d90dbe0daa2e8c543136a26c433c891c8b8f171c4c4898d0cea26122e4c825103e19d441145c78b8e26d434089ba8b8f19ec33b89b08b8b15d44dc866d1361170e468867311c91706051886a8b7b22ac44f8669114516e61bc800d07ae)) (q (ReplayFast.packedGroup 6 0x194419590be886317b4304837906e60ddc3238833098a18bc2e181af1c8a0bd447886731201093e29085750f0a019404983730a32238415c85e90b7210f443c81af1c9e093c2a789a90396143429187410d1a1b5c13e835303c9093e1b9837510f206bc28a8379000e16dc4da85710d0e168c760898d114e392c21884bb049e142427d8d57016e382c3678e4c887b17a42ba82b90f0a024c1bc83770ada12ec4af85670b6e11ec4bb8433087a1c9c346861b0c2221cc3fb88fd05ea090a2b6c0930ada26322dcc3df079e122c24884c08a331464049806506e63a7c31f85210f0a1e641b981af1c8a164e09c813b2179146629085e10aea024c33f867d0f0a146446d898508f612ec4b78957086610f4393868d1ece12543f745198a4217842ba80930cfe1e1403283731d3e18ec2b3885710da09b425d847b10ca21a43038433087a1c7c39387590d1a146413a45218aea1e1403280930b260de41b984bd0a422bbc2cec97d0d0a2672290c37906ee1824126897d0d0e19cc4cc85211345164e3d98065049a1efc2c8c0930aea15fe33c87c28aeb07ec3cf456f864a222a2b1c50d0a45157e00985590ace2cc21d1c38908f625aa127c7f706e600444af83a30d1509361bc83730ac505fe049837906e60ddc003817f037615842f788e110f215642af85b7136a21cc343824d11fa263417a849503a2013464e820f192905fe0d58013133e05fc47081c10bd215bc4c6848712be12543fb82810dda1c9423d824f12ed15be049856d8d0e159c4da417f8356024c19281b703ae3f2443c8085012e1fdc160895f0bce15b44c6868702fe26d42b2854f03a226a405d86b10c5915b63fb849108f6074405f89768ac717bc29b452b86f20dcc29b8561207d148602a86470989139623a84c083db0f7c0f6421b978a191a0fdc21b03f61eea077c0130bea03ba10dc06501260dcc21481fb043510a674f85a31d290cb624384c883f70cb421481fa82c713e40b1433980220f7c07b882311f6211c3f9827f81c205b46f141fb89ca0cb404983df0022147c1b6833901e20b340fd8f1504fd07ee196833901e20b54152842b00ca139428f836d00aa024c1b9801303f6228c29088a70cee198444b88ab131616cc21285cb0ae514861bc83770c8d0ce600383d700e60cb4272851f06da024c1ef801106723c5418c827f861a0c8407b827e89cb139428fc2630f2113961968429000e0b6407883d700e6159c2ac806506e6004c1b684d518d221fa214c3cf0afe017c1eac26306d90cb603283cf07ae0cb42b2879104c60f542bf8efd0c3210a42d943d58f22019419682630452004c2ac856718d10cb6196879086730dcc365432d80ca098c196884504510cb60b58319063e0c34190832d032206643df87850f861e6c3cc87810f120afc1ea432d863e0f7c19081ec84ff0dcc00887bf0f861e14330827f0f8e026416b8f428497137418840f98a0e09fa03bd0bf10a1019603286130671019603b832d049603e430980650d6e0cfc44080f080cb024c27280650a3e14844c886611319148633586771385147e4dd89bf0cca2622032c00707ae0192272c0071e3a090219cc37309c901de125805501f201dc0f083df079e0dcc00683d70b22162c28f8fe7217e30042c3432d8496015407c861306e6182416c832d0b220ce462d86b70d950cb6125860900aa0cb430d8832865b092c07c855907c20f3c2ce82d90c260f7c1b98007065a0c3431b8f4304823c74272c23f0da5092e07c86130b020f841e7837307ae14842ca824b05b2157c27282a70d8e400c1b744e587c20f3c29085950a56092c07c86090b36184c1bc8833065a0c7c82b8319092a1392196c2d907c20f7c3d0832d06d1139616c83e107be0c7c18686371e8605ac0c887c30f321e043c2856d0f11092e1f083cf0a421654295852f01f2184c04983770b8e158c12584e50daa1bba272c56f09c9092e07c807703c2184c1b98007054e092c1b78199008d15be1f083cf0b360c3418f83190126171c1ef863706860dbc0b5819903220dfc4da88db0fde207c421856d814a0a5a2b1c3e1079e166c07c861301260dcc1eb8011054a0a7416b82cd1066139418f822106c2210404c827f0b91139604985c706da186427245218f2203e403b81e10c26024c1bc837306ea164c19086ab0a420b643d08c5b0d6e151c26a8571117222fc248866f1169148630980f906421aac03b81e10b260de41ba85470add147e009897088570de41ba890281f303e43cf42b581c237ca128c9250126174448e854b0cf62464488838908f624320eac90503aa157c2e8423b83aa17442af893a83ab156c2ac861481f30dcc30980f91cd907462b6894081f303e404981d103a908160f189c30ce626320f1c67f0cce26420eac7c30cce1f1a0e8c09301f2074433f87c283a3004c00380110f5a01dc12386131f22001c1eb8071047e1e520e7c6bf13761a144c640f980ee184c049837301f2073c13885f903a207544198629069e1ba20eacc0f06a6305a0e8c271069e07841b9832706720ac415a8c0f047a22120e7c07703c2184c049837303a2073c0ea81e3040a0ce4606835717d50816607835717dd078e0f0823a83ab0dcc1258339181e2da40f18c00839f01dc0f081d10c26024c1b98205039e075473183571c3208ee0038f30839f) (ReplayFast.packedGroup 6 0x57605f80fb012601840e78083018e07ec0b280ef01f20a1c7c88083039e059407780fb02ba3e0c0bfc3cf01f60f7c264415d833615fc19c40f9817e03ec0498061039e020c0638f9106e603e433c88fb03c6211a07cc37311fa078c42440ef86f20ddc176828b10e5031e1ef801101ee092c07940838d1e19e433689c280c302fc07d806501260f7c1b9801101de031c13885f9035203dc34d815d00c2142407c80fb0a49018613885f90d3602fc07d81fb01260f3c494866b122205fc030845f064e21740bd82c9097206ac0dd8909122a12342ee808282ff07ec04982710bf21a6c494866b1222004405f80fb07be01940d480f702cb0dcc07c415d80ca06a405f81fb01261e7c13885f90d36004407d83df01ee0f3c1b9866d0a12240425c82f701360b440ae8df303c6265c0bf884c82bb09c42fc869b064e22aa063c0bf01f600440b280c68207182c31480551065031e0fd815d118a024c03281fb017e077407d8373038624a433589110972242404681031b6a0bec06388e883bb03ec1ef837300aa30ac8258bc517a6247407e85a50945070e314860b01f60f7c1e7837906e60ddc0088647106617dc48484c3011a3b546da80f305f60bb4474415d81260de4342866d0d06057425c8509130a182c31480550cbd057605f80fb01260f7c1e783730986070c0ae8db506aa0c0417b8d9911ca230427e831082bb03ec1ef83730022057476a80f305da07740f188c1011a23b20f1c2f705690776416808d106d070e1ef83cf01f6130c1bc837306ee0044326810302ba182c76a88730c8e03cc02a8bd31086038447b415d92c60234472410386f20dcc1bb8bc7043503be05f80fb03f6024c1bc837306ee004449080ef0972256c08188df013e0c040468bc7178a070a081c093017e07ec49080ef0972256c07d806507be0de41b98377002209c40d480f711f60bdc0ae81030fe602245e381c38c8e36d2081c5f904e203ec1e7837906e60ddc1688df5052a191c7e88bd5178e040c5c7415d81f600440ae809a835317e431783130ca1057616885f901de03ec1ef83cf06e6004407b88fb05ee05744cb8df301c2211c0bfc18f0e2238647a880ff1a11057619388a281df03ec1ef83cf0a12262430586290656015441985f7098502fe0fd806501260f7c1bc837300260ddc3c2857502ba02fc0bf81dd097a12fc284860b0c52078c4c4832b00aa191c41986ad01de070c0fb81a883c7024c0fd87850aea057405f817f03ba12f428486290c1612fc0d5837906ee0b143428683130a252c02a85dd0c8e1ab42ce80830c2d07760d580130ba2073c25d81dd0c8207042a4862b03961efc33c895f11c217747d183530cb507762e8855d0aa618ac0ee87410e1e1a343b181e311be09d44dd41e38cf2177c47041dd83ba19e44af899f0a1a177429141dd933a26ec2f0856283531c447b6822882ff019404980bf0f0a093c2ba40bf82ba15d43c2806501260dcc0098007035207bc05f8e9f0b3e15640e081d71f9207744b08137098a05fc31f8c9d002e34220eec0bf03ba12442ba80930f0a004c0ae81ef0b3e06a425e817f0cce251403283731d3e18fc25d80550c120f3c1bc800706ea17cc7e489611e7e07aa0eec01302ba07bc05f859f035206ac2ba87850126078c0bf84bf0ab207040eb8fc90aca153c04281dd0ce61f1a0eec94b10da0b043f28933130210fc01f81cb03ba1c8a05fc1a90aea1e140328093017e12f426281bd887a1a1c3388990817f07bc0ae81ab0aea1e140fd8093002602fc0de81c102fe152c33e8611134a236c3f788750476072c15c83030bca00fc37540bf812615d40f781a902ba1e141ef83cf0be6075c7e48aff010a137c23d849104c206ec0bf867d13321fbc4ab887512de24ec2f082c3007e02fa130c8a70cfa227a0f7c1a903de2ae43c841ef8126159c2ba84290ac205740d58785037a05fc33e867f04c106a6192857501261e14218815d035206f40bf867d05e606ac0fd80131662152c308855f04761fbc46d8875134a00fc16185e503dd0c960ae87850abe15842ba80930f0a10c40ae81a9037a05fc33f867d0356098646d8985133217a413a84bb08f61bb44ab896f0e4a3c7a0dec013037a070a0d4c785064a1e420aec78502ba09846c38139035109860ae85750f0a0194049824f8f7e19e43e18093097a0ca42fc89230a1105762ba878503f6019404983730a42093c0ae85d11d3e112c4dd88df0c7e228c2858e45035e0984320450b86e6164a225c59102bb093c2ba8785012612f40ae832b0a162612195c6870d0a26c20aec0930aea093c3c284bd0a12182c25f852100ca0de41b9837700aa191c0ae868511be112c0d7832b11460986130822d02621c42225c509079e0dcc722835505ea382c47d8f3b05d9057602a80930a12182c31488330bae3d944688989116a057443681af048e112a0aec0650a2a3d9445a8373000e3cac3e0815d0b62135228ac89704c216ca284c509132219b44c445098d0a19cc4df432b90da1a1443b424f8aea1e140328093049e12f41958431098a10a42b3886d0ce621f2214c065086213143c284bd0aea024c1b983d7087a402c214443d937219cc4c244318c121e141bc837306ee0f5c09980758c8e01d4435432b849e17b43c284bd0a4214542ba806501260dcc21885cf17fe))))) (q (q (q (ReplayFast.packedGroup 6 0x1c1eb837512820df44af810f0a9e159c2478475131a26a443c804d03a225dc27084d3071232b205ec55900aa01d432980930cca02f44be8487013612542ac88d5092224d4243894f000e00441ba87e9013a022c2a78567132a0134437803f074631c205ec56501261994329860307be001c1eb8375017a03bc087894b091e11d43f2856712ce13842a7886d009a029c4c0803f058e0e240e58fb716d632b43a586550ded043e02a80750ca6121c04d8495090e233408781af0221043e243847b1292156408781118ace2192087c7df0026001c1ba81e1007e07040268c910712153c4a940ef9266121c49640bd8126199402a807505b2194c030843b06fa24cc2a78567126e218404d88c9017a11ec49740bd835e0aec0e580930cca01841be89330bc2188421980ef0d1a1b5c05e827d03ca1f74179824503b5026e30483e107be004424a85f3106618dc19e830b1ed6026c0eb40ef8a1a180c3a585bb1fe209b413788b1119223ac12e830b18b502f6030837d0d1a1ad42598299111a0bcc0b583d480eb194c02080610126249403a8663090e2474484809f8ab2124448a808386fa2412020c06101260d3c02086530cce01d404185b70922121c2ac894112be0df44cf409781260de41ba81c70a8e18ac0e683890932118c2668f0e808301043e1409583960724315842b093101962f880968083024c1bc83750cfe019404a8041013e205c10281111d82262c2ac89810b7e18cc4be856711e221b417c82c10396159449981a9091e1f9401f83e511a2025e16980970526157c14a409f808202540308487017a03bc248842b01ee11ec1a5898b1f22259430f8633099a12542b3810f013e0cdc0a5886512a61f7c4a4811311d9052e1be886f132a1fa44b588f302270b040e580a7071209bc223410f90c224b449a87dd125e23ac49b82c10396178c0538607086609bc19988ca81df02f4049867d00c2066c07740bd812619f41a7837906ee15842f7854b092a15642db895710ea1fbc4d2847b10e60b0430281cb12de23dc21980a704de0ccc14d873108c20e2411d4041812a024c03080bd0082121c7c885b70922156407bc94513460df44b14041812619fc1ba8205022222d402089670ace024c088886d05820724123854f0ab215944c0897d126606a41c4848f0a7a1f943a586d703d102f604a80930cfe02f408888b5107a159c436824701260444102837906ee153c2b28981126618140d4848f0be21f9443980a5007e23c413783ca817b02f404a80930cfa0de41bb85b71172210c243847b066a255c4b7860701ee26642b085ef10ea125443982c10392091c3f788f702e609bc17c84430e0903de049867d00c20df4077c491127502f604a80ab89221e8c24380610f4e0df42ac87b2813f20fc1be8836812b1b7c0494065812619fc33c801101f60c140328085017a073c04180c7012a02643f980ef058605e447d809f06b6211a04fc0a50636103c37e409581f6024c33f80bd039e020c063834f010a0c1433c80f7108e05bc04f8337012a11dc46f80ab12e609b415c8fe911f6181c05486e71dba18cc18886f10d861c1c4c584cd02960d641198498813f05bc042830501f6004404f80ef11f60ccc070810e817b02f42478495092e06a449940bd810a03ec049837906ee004463b809b090e122c23a820502221f943bf896710e6153c161817910da181c05388f11302072c05e826f066609a2055c085060a03ec00888df01320ae47f486e701560c6c42380f7869a063c5da40bf869a3b1a032c065038605fc0498679017e03dc46f40bf8126073c1a780bf060a0ae47f486ed0d82024c33c81cf01f6020c063817902260dd428384f908e20a5c6c58d9d08b625ca0ddc3df079e13220d4c061012604444a5855906fa25f20cdc99906fa255a032c0fb00ca066c049867901ef03ec04981cf0106031c1ef83cf06f20ddc26485fd10e623ec28384890fe605e46f180e11f22211a05fc4890d79019607d80930cfe03dc03280bf092a2344046894a81ef19e41a781cf11be021c04686bd0912256a05fc3dd119a021c3ef4065890e07b2030c0bf01f60184032819a80eb081449489250cca2442032c1bb0352018430480bf01f607ec032809307be0f3c1bc837306ee00442f68075037a20cc32380f6837b01540de81dc80eb0184304837906e60ddc1eb850700ea01842f681bb017e03ec03283df079e0dcc008865101ef18bc07b8efd03c6007c684810519c1078e6da8d89020e33520ddc1bb00c202fc07d801103c506ee0dd80610be609c430480bf01f60f7c1e7837906ee004432381d715fe026c24a84c283c73fac04f41a9835206ea0e1c0fb033506a603080bf01f6019404983df079e0dcc1eb85ed0d3609c4153805518563d648058f8b09f217045e284c30b4a123c0d441bb817e03ec0cd80608353236c04387ee83370f7c1e7832d098d044608889b50d0e2632088c67d0cfe261207cc5f90d35018605f80fb03f6024c03080f9124224943308677125224440638ca3017e07ec07c809300c224944908677122201941b98e9f0c7618fc088816584e620c2088c8e901f60f7c1e780e102e21bfc26486c1022205b424487d881f302fc07d83cf1dfa03e20aec5fd099103e605f80fb012601840e78083018e328c0ae8061017e03ec0fd832f01f1) (q (ReplayFast.packedGroup 6 0x184049809b137e03dc4d1864b10fa176405380f1117e072405488e50bfa122407787fb06de09140ba40a9835e02a405ac4890ff502a62a1803f04bd029e4d189bf10fa0b5c16687fb11ca150c01f81af0ed215cc4ae842b042222fa04dc0a700820294041836d05e6026c16687bf0f1a1ecc6ee8798814f147c020409b8a3e3d0a041c0610106121c04d809f8ab2124404a409b8106121c02082d90c12029403a80610136174c1b582a7068620cc2f7849101ed026e04184910106121c020807500c2027c04d8a5501ee258c47285610a9611ec24a887d135a25ec3fd82bb0221027e052804101060b647a1860900c209140948381013e121c0538257012a020c02083430bde14ac7b580b4814f182412281290702099c107824d0129027e2438061012f158404ac7b30f460df43d340838082029416c809300ea020c0b7834303da0bac0a44083810615943d1408380820b641cd8083012a156402a86090082029403a806107c20f7c07b88e50be2044c0644095808202941ef83cf06860dac762879881070e6c02082d9014a156403a8061010610ec1be809501ed020e1cd804105b202942ac807500c2020c24780f71e86098c448408380820b640528075012e020c3fd8f4304c61f3a04bc39b0ab20154304806106f216fc2f880f70756242a041c04105b20294078855900aa182403a85671066153c2e982f30f1a020c4d180959e86098c44d4083857a00fc1f280658392072c45b404180ea0104030809306f20ddc4948065118a020c04a89110cf624742ac854f0296245448c87d9057a025c1be89090be221cc2b388e910ba0bf40e5842c812f0104041809507be0f3c482848b09810256041804100ca23141b38041012a11ec4868487121201841be89150ac2094442e849505761f6401f818c812b121c484809f00c1020e020807512520ddc1ba8083012a243423782af12c902560208273012e0104490809300ea24a403288c50bca174415f86771222020c18888e905fa025430a806110621224484837d122a152431583890d661ca430b40978126010403a892900ca23142f28921057e19dc4888083062223a417e80950c2a01843ec8c99121223141ba850509761144404832f010e36dc1ce8e82812b11e44868493090a1f64484808b0902090a041c0410126248433b891100ca23142f280751252133426d84dd121a20c4054809511d20bf404187d9012e185405f8709014d02fe0208921057e1cac76e8243014f121448440978082248415f809511d2025c398876b0bbd025e02089210152180403a8929012e1db204ac04100ea0d1c4944083808201d44948093124219dc48884db121a137441880a9099a019446282bf09121e5c4844065808201940b2837706f201d40208929012a21cc03289210bb2024c33b8911010620241ef83cf027e03840b687d90912132204ac04100ca24842ec80930cee244404183df079e0572041c0411242024c03a892909762424041861508f2243404a85bf017e20c405484930fb20b2c3cb84cd0cb10256490861508f2243430085d104e2182c1bc8377106621cc30f88e904de07542b48551122a1904315850d059209dc0614083808212ec484804100ea24a4030837906ee0df448a85fb10e623a404187d90ade1ee2041c0930ba2157432080950082248416486010eda0592032c04100c2024c0a88065123a19ec488848708f612542488909121a1f64482837d0866029c48a85610a96094442e891908c2072c39787470a7d019603085590aca0194041891482a3010404980b5122219ec48e8565120a010403083df079e156448a837d1212121c2634083810624220a5c559122a0184247890906fa125c48240a5808202943cf40b5890e06ea052c0a507be0f3c05a8487021d02d6052807507be0ddc1eb8375016a0abc153834306820cf4077835d1322240442684e70be611bc472897b05fa2dd205ac0b5014a0b641b483df079e04cc2634149912e19ec44f40b5908a024c03a80b502de0184122812906c60d7c05282d90c123ca44b285bf02a23af4636814902e20b641ef83cf0026001c12b822b03be152c0a581c082e30f841e78013000e166c2ca82570a96077a0a8c3df07ae0544235416f937219ec4c8414b89be0a4a0a4c0a500ea0f7c1eb88ab03da062c0a4847509c609020a4c3df079e130205ac061048a04a41af80a505b218241ef83cf0026001c008825d04ca05bc0f6818b0a9e077c15b84e50169029602080a50f3d0386020883111d2189440484f701c1029604987bf0cee01d4009800700221eb4049867702e203ec0b583df002206440cc80f30f121f1c3c080a502961e6a052c0a50c4a0bfc0a484cd048105c60b881970f0905c6009800700221eb20b7c3df079e064c263414b86860bc203ac0750f86024c33087be82270b3419e830b06d503860b880e107cd043e0cb84c881df0f841ef82b1067a032205ec39f0a7d01d6329809300ea02f40778487021e026c08988e100c211ec248849512ee25043fb837d057a267c2b0854b10f204444d4409b890e09c404d41138126198c05e80ef090e043c03088db08f6124424a896f12761fbc0cd82bd0ac2152c43a89a5022300fc1c4818c821f257c331895681df03bc3318665130903be4da866f131902f62b28559017a267c329806107be) (ReplayFast.packedGroup 6 0x3c5c31e8434815b13bc0e987e3084102a617184a5028e31fc34f86b901d9023605487750d3a1c4c0468e2481533544045c093011602ac20c80a90b02030471240a9815202ae4508093191502a605480291c49023604690468153383c77c8e36813f168c31f874f0eb502660148d4c8127006c0494095820a0ba2049c093219e383a049c09307f6025439b801d1c15025e2d18e10812b025404b801719d9025e04a801d1d7e384a04ac0970b4e02548394097803638ac00b8095012e02648678cea813338ac04a8ebf012f10041d0801d1c462fb45f48f5d0ea61c5438987870db61c2c2bc82591dbe24e47a5838b0c4617842868434812b006c04a8093002e00646758535199d02564a8801d0032382c1468d988127005c00e8cf0811b16a471d408b9dca322a044c0bf044501ee09b901900a212b4003807b023a03cc2f58167053e02b40588c770522026203bc3271f25018651f89dd05f628d2025c2cf037240ea020c697145d00fe2008f6f0e2e0e32009c2a505620da2008c1231f69001e0038013015600443d3800700aa01042fb869b00ee069404940118876018400880130096125401f809480970044009804b08f6022401f843b00ee018404987b301ee0df4336893e8113004c020837706ea18a424e403f80ee024c0ca8007008217d401f404b802210ec0038013013e127a008c0770026124423c849300220b0c16287f280230104008804b0bea1eca025c077000e024c025866d0ab62672025c00700aa010434d855b1345004600980410022012c046808b097a1f22025c0110026010402587f3011212f4411404b80ee024c336804b000e015402087d501f21fea025c0130082022425e87848023001c02a804100221efc02580970d35012e04980770cda1f1a008c7bf0bce01dc00980410c2e1d8c76e87cd1fea0c0406484bd1025001e0498013000e010400880a90f3e1eec3cc804b0d063b543df8789090e17b424a87a70d361e0404e82a7011605cc7ac8501177d02a602082710bf21a6c025c093000e1e7c3dd86710f8d004e049800700961e7c00987ae809701042f6804b0f5d025e2fc879880ef001c3cf404b800e1e7c02086870ce61eec01fc1030f8d004e34287be801b030468740078096010401f87a7012e01dc1e78efd07c20de4009800d000e0f5c00884b90f5a02a415882a7112a08a43c840a98096010401f87a70bee01dc0498369053a0b6434d87bf0cd61f1a025c04b008101de122804100c204a405485f70d361f1c07783d7016a0994131824500c204a402080a90bee1a6c05e8093012e0de40098377002219ac3df86090ab2123c23a859f0baa08e47f3807701321e0405987990f0a021c6d440ef817a1eba05ac0ef017a024c05a87ae81df09140308129008202a42fb869b0f8d02f601f87a70972010205ac66f0f7502a601f87a6812f010401f84bf0f4d00fe0208323007d012e1908790807f0184049809703c210ec1ba87c701de1ebc05487bb0cd21efc24a804b092211ec3c080950f461eac01f854b096a1eda054c43b01de1ebc030809700820de41b9809f0f7e0b2405a85f50b1614dc2ad854903561e8c3db80a903961d843b4874312ba02f40f340b5887603bc3d780610f6602540788795016a3fc42a887b6816b10ec04f87bf00821d0c3b080b50f221e04131832103b503c621d809f0f7e025c2ee81e10082097419f84af02221e64078878105023d34791409f813e0182077c061012619ac33787bf0f7615642b28094816702cc0774097887601043c683230f8e044c3dd809300c219a43df856b012d044e2ae80610ad20252059c4cd09a602cc3d5411183323b8a078c78d0f3206bc3d940ef89ae1e22070c0c11d2502ce1bb8375016611ba025c0070c8a012a03ac4a900e903262ee8440818f0ddc17240c387fa4022032c67100c902fe2938c4e816b0b2c24640a98bba047a053c4f903e502961f68892813704a42e04081874e0202041c4a9207101d62e6846480cb168455640418f860104049808300ca228c33b889680830104049808300ca171c05283df079e098c78a84c680cb01942498075027e026c02080a50a3e0db40538f15061a08543c0879b04fe1e12053c0410136147c032809b084a156c1b885b280eb026c02080a5015201d428f80c7024e0db203ac0650136020c02080a500ea26fc42680a706820db41b782f305aa0b3443e88e50ab6196c0d789a28153026c02080a500ea02a44268341014e0a8c0b140a99f221e2204dc0a90136024a054c08301260dfc4d8406580ca020c3df40658126019404dc6750f7501960418041014a01d4030805500ca0b5413284b10aa6096c1b789bf135a22fc1a0833d01de18042ec81cd109a24042ae80f70bfa239415f876d016901960418041014a026c054878d0f4615241a1860b00aa01840098007017e0b5c23e80f11e86077c12282b7015a1efc2ec848900ca030c784813c818722641cf87ab0f121acc3d340bf8a921efc2ec82c9017e07240618f4306da0b343c086170ec63b7417987990f220fdc18f80870f09030e12281750f0102fe2ec80bf048a09743e888b7039605d205fc2c90bb23d0c1b682cd05e602fc45687d10c2e1d8c43f8edd063e0fdc0438804817f3d0c1508343047902a603a87c6814f098c455409b80aa020c02080a500ea))) (q (q (ReplayFast.packedGroup 6 0xe740b740f9a1a20022076c78b04b1017641786a480133b4c004404787f63bf2004c3fb008e1cdc0044047808e015c1c3814900ba37f40148dea801300246f8804787f6011c04fc0f901d9011e0b9800901da011c0ba85810832027c6af80c1114239b204fc16b013d05fe4508dac82eb03b40b5804700120fec02b838702921cdc0b5838700ae052481683151cc905c628381a2812323fc6d9404781da05ac02b83870292024480d809101da05ac1c380570292002447f8ef91b621fe400c8046812303b40b5838700ae05241fd8737012103e60b5838700ae1cdc0a440918012106407c809101da05ac1c380571df2052207cc00901da05ac1c38057029240b47328a2f0d3e1ae407240ed870e2114045409181223572073c0191935002675f84010012169c20f87130d3a1c5436d884502e6039c01e80ed0012039c00c824511fe05d2073c173205a100400485a7083e1c4c34e871b0dca1c5436d8581108a10640b880e701f237cc2748b611a8103e60b9841901f224ac6fe40f98012169c200841f0e2a1e1c5b082590c7e3522073c17f108a002420085a7083e1c5436d871b0dca1c4c34e817302e240b435c8045070e022c20c80e7145e03e4742818b1256105460b8810831740b40138d6081f3100400485a7083e1c4c34e8387108a022c38a817f0db61c6c372817302e20d4443d80f9048a009c26a417f8012091447f817f02eb05d46c4417f908a002420085a7083e1c5436d871b0dca1c4c34e817302e240b41c3808b11fe1064517817f1a6e24ac6da417f908a002420085a7083e1c5436d871b0dca1c4c34e817302e20e1c045835102fe03e61e280f882ff00242d38401083e0e1c422808b0e261a7451788ff1a7905c681685a70b020e1c0458245083203b463d8c79018221ec1188c6281db40b41c3808b048a23fc517908f0b0210640b880c101d9002675f817300123be400c88ff031500260b980091df2381a004c00902e63be4450804786f6434a004c845001240b41c3808b048a0fec20c817f1df203047438ca706a20b8c08e802b1dfa07f474c80471f7a3bb422b87a51471027e1c3809e82ff21140c6817f00123be40138d6c82ff06344228009048a23fc69e88ff08323be40bf418d908a0e1c0458057031a05248168a2f0d3e1ae407280271cfd06361c38845011628bc34f86b911fe015c0a4902d01ca36ea082c10513b9062e00e8dc282ff03046e1417998ea00746e241758b0223fc20c80c11b0a2d846994009870e0022072c14105c604040724173870e211400441698dc623bc0b4906e82cb00a46ac414b86da02ac5224127803a049a04fcebf216640b4045809f11fe3be4769814b02ca059e0138db28297018c0a585a70fa613540b3865702e1052e74f80271ba9027e0458ef9013e23fc69e801918d503b663280191a6d027e04f8419018203b204fc4190182052c04f8dc5003232a204fd02d19c6027a0b8cdb50032327204fc4010aae39fc74d809f1bf9052e20c814a82df0e84654411f882a047a0b6c21d2065059e63d80191b1105966d680191929058e3ba8d0682bb34540a8c01d18b9052e0608e9e8293002442d8d1507e622846c18c5d0032336a09ec1271a5d04a667487f519b5049e2968d148247014c20a8d2f023f13e425387db07f202c403ac3f901e601d2081c6b901c9027e27884cb10be2dba004c009013e23fc0128ebf1b8903b675f8e6c813f3afc72840098012022c04f8029073a107472d8557004e36aa04fc02906f6160420c8d5b01da030464983451c8e15e404f8e608013002408f80291cbd03de1b68a448013002407b8123011608640818ebf00c6135448786a50dca3dcc7504123811600a475f8e5104320e7420e839d1926390c72d8e61078a13e480a8a0281ef006c75f80f68013002408f84191cbe006c6bf84e91971047e75f8e9e823b13c407440ab815639ec1aa8e6482270fec02884a7082a02c2024c66714ed0026024800882233cdc26040498432022c00d8029008a012207cc73310c5012607c81031d7e0124654410392a239b207ccc6b114235ba079c64916a101d603a8c588013086404580091d7e3b4c72880f31ede1c7436890151c8603cc72d8deb16de391a07bc01d1ca103ce27a84f11cb9002610c84f901e2129c1fd805101e604942268cdd0012162405884151ab503ce1b6805101e6379c6aa8e7b1c8e105427a835505c602c431a8b2281e739841ab84f5148d03c61fd864f02761132077c5a71a0d03b672884e91ab5036e6bf84e91d3d02ae1a88a008093322461783fd078a00ac836886300be40540248dc503e2117473f80db06a209ec07a8a32813b0eec04e408b8156022a04ec45301a61ef4027894d03720272064c3bb01a625343eb4007800e0c5a05fc00705cd02f60038c50816b001c3e240b1800e0fa204cc21d1ebd022e71280230115025e0fe8fca812700ac83f408d9f823f6a045ccf90126023404583fb0e6e23fc4508c6f004a320a045c08d07f61cdc04580971c3e00a47064097868a0fec39b88ff043202d404c80bd017e00a45f08be5012e02c205fcd97004a391a05ecd99004a382a04cc0991a9502d671180271b3d0236055808d1c5502ce11880a8811b023470b40b1873a15e420090471eb61c5438982350f0e24e438585830b0a189c52b85170a36) (ReplayFast.packedGroup 6 0x3946ec816d038a15ac2838e1b038d039608a860903ae141c32f816f1e7606cc78280e4818b16a40ce8a6f145a117c2aa8a35083629c204cc193093501fe10980490a5e07dc4e28f3321ae3c846ec812d018a01f2024cb9b009239ec04c8e890a5e0fe42ca857b0afa0f8c7af823f021e06740db807f208a18d2024c52f07f21654318857b0afa0f8c5cd8099009107262d481c682b739c40048e7280930124087c0130cbe043a024c04902b606f20e3c1bb1d29070e74180091d0106764fe81c3094206720e1ca4b048e28b20e0c3f907c612ac2548fbf0b29043e08784c0837b141c0b741bb8046349a0dcc3cd16a905b628381b902da29cc3358a76837329b4534866914cd04e61988138806f0eb401b41af844a413a0adc67b02b503de20980f681e70fe407941a988a2420a002c3ad0009054e02a85868103102c04041398272054a0d2c3ad03fd00de3ab8036807325e401c419d849228a20cdc6870cde29420ccc507164d065e7bb8dfa832b075c16980cf1ef1063e68d84ef1a31063601883af1e5d058e5a28163168d05ce5398a770cc229d20b7ca4714ce19c4536416d8d0219bc53c40499496012453a41638cc22d2208ac11502c61a0c3388a7882c729cc3368a7682b71a1c3378b38829306745d581a282530edc2888b4b0cce2ca208aca4b149a19a4528407f939201fc17c83031461038e5138f03168a19b45934065949e038c52480650cea2cda07bc03513fe11e41cc40e5941a283c17a8a1081430514086805880e30aa4038409b83c22222049c03105b9023e026806b84f601760858a9480b713d42d48fdc807f05bc1fc811b095a00fc2ca405989e6415201dc03b013501361fc817b0bfa1924264404184423d8201fc6490c86426466e400b80ba1d7a004c0e5219e002400b800b00d632a2005c0e500163cb401f838701ee002c004802301ca0284094400b914200fc1c380f70012007c00580090126008c2008db50fd6227438a81491b8d002e450803f070e03dc004802300b600fc1c380f701ca00fc0fa8129077a083c2988867009a02dc7d28279001626f47bb83830bfa10ec1c7815b048a045404980090802353c02c804105c21a5434c889d0d3a1aa438a8f01011e052409f8af11b2104a6004809300461004094415b81ca00fc1078ee503ea024c004840102b60ef4298838310ce3e9421d804d04f202dc02c8699113a1aa438a808f029234fa0adc03f0012008c772801f1a7100fe0728097007d028608680ff01f6034c050815b19e637ca050c3bb08a61f5c05087bd03723c3201fc8a1007e2d7c072403f807e01ac004838700b6022a01fc009004600fc736412381ae141c0ae80ee807f00fc091415d82660d740cf412382460e741cd815d0b1a35ba0aec09308020024091839d070e022c094c059113a1c54093c1491d41048e049800908020824035801f1b5903de469808a8127024c07b800911420632049c8a10125028622980d30141024e0358e9f00d639b4049806301ca14bc0fe8009080213544c7875f0d3e1b6c00f8dc5040e05b41708e7f1b72041c6fe409381ca00246b78093219103be0fe83c501ae25847bc802f06c20a0c16f406b8046002201fc98f0013039486780091a2a0574004806b1a5e423400480ef007e411c389869d1e0228bc09f8027025101ae03580f7a0520392035c39d001203dc697806b032a317207bc0091a0e1f4c01f406b81de05ac02280e5070e01ac07b403f82c605cc004818f001234540048d2f024600fc0938190807f00240778d2f16e6007462e80ef02d60114072852f073a0e1c0fe83c50056013403580ab06da2c9424a85730a7200fa035c3c50a5e07f41c783f90c9e0874035816f015e41044de82890afa15ec1e4865f0a8e10e4260847b0ae5048e0048ccb024600240c7cd150b02002420c80c102eb00740c8412381de05ac02280e50012048c5be8cc919860fe42978075073a00740b7896d189a03de05580f682df0874569413d89a2133c0c740ef81ca03bc00483870116433c469815c81df04f41c3808b001234bc07780e50802433c68a839d208e1c4c385838b08b205d40b7815082eb114461a4163a19e039209ec0e5001216040be8175173e332c297813d042616b481490d718ba058c00e8d1482c711241c2413d801204f468a81510012039409e8d15073a14bc20081fd02c61a8434e870d0e260e3482385390b42429209ec58106f604f20bac175032b00240934175870e022c07286cd02e9064662e8ee51995063e2758f00831b008c74f418b8cb218c425580b082df141c3a240e582de03940048d0282eb002462e40e5805203920b9c009199505be01180e481ef0f1407b40e581ca00840b78e5082d333cc1fc90b9103a05a20b7c0e5002e228464940e581ca002468a40e581ca002400d88a118b903960048cfd1de2228407241498b46430207cc3b9119d03960048c530032334204fc22d143900261fd809f001203941ce80f91cd90396004839d0736015c1c380f902de21140a4817502e600241c38057108a0524816808b01f20e740c581250eea1a7c35c8dfd01ca39fa0c5ccd31d3d05ce004838700ae05bc422814901f20e741cd817302eb41946b741738b4e0e1c422808b00c6002402b8149205a03e41ce840109aa01a435286e510f639fa0b7c0f90012)) (q (ReplayFast.packedGroup 6 0xd4c61b86e317421d541e687e10bf219443148239100e055c461804915ce2ae423f819480db01e40368d25003e373a036c079010e03a400f8ce51a4634642528409028e08c449c869f00d9033e741863f019d021e09c85a500f2035c0a480e90232272c50e89dd010e28d418c817082c7058c1908dd914fa2a3c0438ada82c729fc5858aa7010e0c64590414981ae141c08d81a302920b543a440cf8b4a033a074c06301d2373203cc0d700f1050e69280231d2504e675a81431db204e20adc36106ba0ada0a1c845028505660048d1e829f10146be414381ae050c01883af12c234c40908169029b007c6eb41439d6a04e60048eac8243034473d41178362359a07ac0ff04d637ca068c0d101ea3a8208ac247164d034675d80c11b023ad40688eb9108a076471d40d19d6a03040688eb9004633ec0ec8ccc81a303440608d8081a33ad4068802316b6317a068cb5f1d6a169c06840779742114403b410f894a0404087411183fa0cea087c80b02b104163ae8d6e81ef06b41a482b281eb3afc45080f501ee00241d28d2081ef03d400483a5002e32ca07acebf219e34a40108e5881d334ec20481b081cb0ec45b240e383fa063206ac51d1dbd03461138a1c819f0964118906a814739540108d1e81373954740827b1b950196296803380663abc04d80a30026020c03280ab06da00cc73b85a91495028e10c8082813700cc0098e34810700cc74d80231a5500e61fc864f042e40ac7d681108067004c01980390136020c0328e8306da02ac05184ad024a334c47f804d1cae01ac6e840bd824a3fda051ce8309e639cc0748e0280cb193c86d80410c120a94158860b06de019204dc219010700cc0dd80828133007c6e8408380663a5202fc14519ea1a8c02c4045875a3e7a01cc033002638ba019c03300be00241ab80390b52091400980450106026402080a2813325e461d40838066017c1ab80390b5209142778013202a0db47dd871b0e3a1b943688083158206140c38161053e03ec03d8cd3051e3dcc58e8087046234f2041c143028a351c6b2807b024a34f40858a9680bf004c01c80330b5209140228bf900820db470e8353149500e6019801300be00e42d4824506ae020c00484ef0046347c04d809881470db4525409ba0b603da04cc09901362c9c329864f1f1e058c67482d902860dbc1a08ac48073004c01982450b52017c1ab8083008a014c00483f90b5234547488c2f0042104c7dd8e510e3a1b4400f90871b8a37f4256812100720aac058408389de299c52582a306da090455d864f02e629dc4f9847b09b2296a02fce25004633e2019c3f9006613bc00980a3019e341c068805f043e0114609804106da014470b80091ce2104c04180f7075a20442a285411f3e119c23d8471017a02fc2bb86491b4a17fa041c0ab148d010602883f90082193c09d822107b6020c05f859681a3385c6af80d1043e41e2068d0151cca05147fb8f4f01f637c402c84a51015033e067821900c605d2067c21909de033c665814516f63174814885a819f086467c40a39a2a0864736409b86da02ac5934033804600ca037c0211ab500ce7368017195200848148e50802701bc7578013006601bc0a680090eee3a9a019c06f0136028c74280330b5234ac7028959026204146e940a3928634aa04dc06f00463a6a039c3af20b901be0378e9500e6325a044c701061101ce0378e951df206ea037c033002616040be85a9011201cc010809b108a16a42778021048a2e7c6868353084631740378d0d0356336c13d85070e923f0458f409b9cfe34541a981171bfa0b8c51f89b3149501ce2d4840309de026c01180731c8e340c08b8959026237ac0828daa80e716a420184ef048a3be4686835300e6317401580d5033203d41b440739df23e5c004871b1a3e1b9401a841304a608bc039409b8b52394473f83531df23454210871b0dca005c00f82551952026c6e240899286022401080a28113250c2c0817d019e0fe432781330046340c5cf8088819f250c6178e511a2a087409c90c88067004c019802901a101be444812d019e080c0a78c6100dd03467368ee501b232a403fc0171a2900ce009807f0066390c01180d08067004c06c80230065034677c8d06811307043d440338066340a03fce6d00663942009c845038e21142c0817d002601fc72d80211a5501fe2c0817d002601fc04440999692090459340898132022420180d10b5200840518d0d046202b2051c0091a3e2e7c05140d19cda03160118d06814716040be80058266141c00240999a06008c72840898042332a03fc0d900fe022400d88d318b9022603f82450146004c67e88d3003a314a03fc023048a028c00990c680c3006c728401396ba2d7c0094049944e038c02486850ce62d4a024c0e3144e2ccc3358b2e807f07f41e28396802701fc024864f002604b4283875501a20a140a4401391ce004c69880171975004e29780490c9e01fc072803f1bb2004c18785890c92193c32183f90002022420b815b0386072405884b700c102262838089075a175432f89af08ce026447a403f81ca14bc024864f00fe08fc3e081ab0b0204540eb803f018a3a0c1a985071496066c523403f80921f0403f81150c121624297864f1cca056c044803f1e0a3e340cd81bc81cb14bc024864f0c860fe43e085990af6) (ReplayFast.packedGroup 6 0x29e0208d14813f02cc6f140998082002474685a708320034122800501163eec38e86d109e20024020902d1cfa2dbc7698df6810f234c006407f8b4e021a03ac003001a3b6404540458006003400880451db2106403a80c100f200242d3807f205a022c7408d73010f08c443d81770dc101fe20c80750182003403c8ed90b4e01d40048e55104e35ca03cc00d00123b647384075801a01040048ed91d2101a609284c6802300441a28045801a3b640ac40118022000c045800d1dca056476983fb1dfa03ec0048d731c02101404382e31d01004e020801280070034020841911a6000a020c8a10019004676c800d802200346548041001b003400b8159001a01fa017c09f15ad003604c8ebf008a01d4022802f005a3afc008800d00f2169c12284d500d21a7c35287870dca40b41298e7f04160be412c4099808a3afc04c4075802235ba022cebf0022002403a8e90805f011403f80450022029c1d68037185a00ba053c3a500890266008800d00f2169c6b780991ca1011600b80091a3e00440224099880a2dfa03fc3a500fd01e6008800900f202647478ebf014e0264008800900f2433c74740a78132002403c8d1d0042394a04cc011001201e42968e9080f301e41d28098813f2b345724099802232a203cc3a500223a7c03f8ef900f101fe008807e80f3004403040778dba394203ac01100ee0032008c011003a026465b807500f22bb429d4099803a00246588099004600dc62e4099803a00246588b7916ee0692008c01d002232e203ac01d0022106403c8245018231aa02ec245083216842d480d0806316cc0904011803a0044018403586da0172008c099202a00740088c6b013201e46508245006a3204256812519a6324c47f8c75009a09ec11f8231144900d603c801d1942004463580990166104465b4011803a026403a80350022320201ac01d013201d44a18c8b026a31d42098b7900a216040be813b006a20d42d08719196d01d6209801d16f202641fe80510b0205f404f801d194201e404c8c810fce322c08e8075196d027e25680bd016216242bd857d0cbe418a04cc01d013100d609d82210c9e165c01a83b280ef09143be4035806a104c4bc8053017e10dc03b40878282040c34f8f1880f3003403c8087013e0fec39b8ec8813f01e4006809980463172043c079193501f61cc8551072501e600e800c80e3129c089841500e101ce01b8d7280cf16b4025c0831a6100360068c9b001a39b475f800d002e00241d28d04801b012c0068ca880970034020c3a5006100ee1838f18801b012c02280410096106401d8ed3001a104c7b48237006a07e44bc818102620d9406581708083012c02080459d7e004a020c04b083200ec1d2806700fa30bc6b78e9f1b8a036471280b9006e16b474d804109e2011473f4067874a35bc20280791c4a01cc033869d0e26049a03cc3fb1dfe1cdc03c407d826e32fc74f4079a18a371203ac3f9082601d203bc54d1f3d01d6029865c80e704fc0a280a71d3501c627c87db00e9012e025807e805f00bc0d2406d803e372a02ac0091a39012e1d2801702b101260048ea6808b042c367403f883216842d1812080630024658402f8c1a24f2006c045082600d4236846900e1001645080038006001400685b51ccd00360028003001239a2002c845018a000e001800d000a00240718e90805b100c0a7400f986635d2006c003001a211468a400d8006431a002ce9500070034011884500e6332c0018073108a349c2d080550462003c4228d311db221145cf812f1a5602b40028d0c80270024748400f8b66000e0078c890005003e007800302723b64009400f80063224006c00d0012211468f80231d21003642281c68007228442280031cda0314001c003001e035c006811100123aa2007c003001e344c0108e4e801f000c0118d2e8007000c68a800d0012000c06b800f005a0444748402d805e01cc016402f80120084724400f81ae018c20290c70222003a016c0211aad003e00481168007008c06b80030062258442d4003878a035c0118003001a04e42d4800f12c207f4017802d213e00245c8815b01de141c091815706920d340c78b19022a2b42007c023001a04e427485a9001233144138cfe8007003c68a80d7001a0024007803f12c204440018751003e36f201fc139001a16a404f400f801a008c007813909d216a40048cc501c6027a007c50701ae04e42d48009001e342c0188ed912c206cc1168b02801f04e41a984050b52002a006ce73108a012400680e11aed0036024800d007e012c099850701ae2e843aa800f063a01e40aa80231ad100360068cc6807f0124036803f009735e4060807c807f32945d0875500962c0422f803e80db04e42d2804900ee01b203ec01f1b7d01de7418079025a33cc3f88d45020e20ea024c5b5009101b600f80231b7d003e09581b501ae32941d785070ea22e842288ad900fa0f440078647177615842aa85128093050c024808700da01dc68c81390a02026431c8d0f172a2e4c05d815701de00a468040bb878a29ec22781330a0211341e684a701ae057423584e302461dbc23a850e813304cc66b85a501ae058c0cf813f01da3c02043c049013101de0678138809304e42d2806d0a02133406b816b007a0214024807714fa2c0c39c80ba809304e42d285011d06)))) (q (q (ReplayFast.packedGroup 6 0x421c75040818a0a020204bc409002e06c404b40999b2a3ffc709409781223ffc7364091803e05fa047cded05b636b2045c3bf0b56403a040c64f0351005e00b8031003e31d47ff808080e701cc3518cf4810f008c01e408387de3d5c2d5852f12fd02060118ca880ff228401e407d834232e203dc005006101e60d0800480ef13cc1ab8abe8017101c005407581fa0ba2039c145126101be0c18f00808f263c023406d87860ea2003c40d000d01a6872806880d7163c0a9406987f60202033c3fb02f617e42fe906280bb0bcc0b5814113ce0f4c514405b89f61132003c4fb014a001c22640098012138a001c0031d6101660018e8280af000c6934055800638ba026c003187d012e0018e688093000c739404780063a2a022c0031b7d01060018dd0807f000c6d7403d80063a52019c0031d5d00c60018cb4805f000c75a402d800637e200ac0031c0500460018e3e801f000c72b400d800635e2004c69309c1000e00180230021000e20c800f00220024001805300ae16040be8041001a3a441d889ff023e3a840418553194a4322001c011001200340018d7301ca01ba008c00d005a1d740168053001e16040be811f002a00440048d1f1d4e40547698e81023a3802016c419001a005412280050006003c6658d51202a00246b2835100e600b46be82251b020db42d484210e3a1b445b78d47024a12b447f8cd3009a34f40358d5a802b0054011800d002a00bc772906d02cd00be001800f199608646af4015800601040068d6f1dca39b2008c419001a3b94002875d0115000e00680030022002404b80e500d90046006800300c6003c2c0817d0832004412280050a5e07f41e2823f071e00cc0288cd3043e02bc43381bf137a07144b081a7019a3d8c00a8f5f208240f4061857d006215cc2a38ed900fa06bc23e802e8067003400180e502b1004600680030832003c29781fd002200146838e7b1c2e01441fe8cd3043e13d443381c50012258473880cd1ec641ec00a8f5f207a062c03e8f7108fa04a2008c011001900c630d848f0906065a009c3570015004600781f5042614bc2d689831fc2069c007852f10ce003405783c5204d000e0018013007a16a40108e608007000c0098011006200f420c8041001e1684019816b007e4054112836d01563a247308eb9028a043c70488ff095a04940478dd6807f003c0098031083201042d0804a807b1064020800f0026168401880331cf6004620c8041001e004c2d0803d00660044004800d04023ab4652814c807b0044004803f0019004600782190026168420c80410022012a009c013004600f4009c031000610140098045044a108438d87130dca1a7446b800f202a298c74240458006101469581451f76245c38940138062004c0018405001e39dc68384f1028a40542108e650e3a1b4473d805902160242018c009001a00c401fc0571db2028a018c013000600240b5800f001a01e476c84f901e6347c07885571d02026c0bd83511d5a0db427a8b1a8027004c011800d001e086420c804102b23b640334013801e086402080768007004c01080031c1d004e20c800f0082004c2d0800300ea00cc71d401380ea000c0098031080a003c80a8e351c2e387411880ad1c7500c60018cf8802701d4001800f0432106402085ad010633ea007c013001a1064007804101b5004e022803f080a003c0068013048a3b6402e803108421c4c34e88d71d6d011601f8405001e004c00482311d56016c009403f802610640068245000a003c71b4013801e39e40098023007e42cc023403f8026008c0078e7900920024022803e80930034004815f001e00947294047801e34ba022c15f001900fe007805511fe3722009c0411d3e003e006801301ca003c011800f007b00840434013801e008c009400f80d201240228047007e10640068005007a40b4053800f02221d7405b8d7d1aa235942788fbb06a2047438e8d470da201ec0c4810b1a79003e053803d009240b4034800d008a011c01f8419000a026404584e9001235c46b18fbb0e2a1e1c0074069814e01240228047007e00f403481d900d240b403f4069a05a106400680051c3a38d405982310a7605dc6f184ed0e9a41c4034407f80fe3a12034c3fb00d1029e0538049008a011c01f803d205a399473b8fbb0e2a1e1c0228047007e30cc73d40a7808e106400680051c2d01260248045008e00fc0068419014e02c42748d7d1f761c543c380d51ab502c60048041001a041474840a788320034002808b0eba3542043c0411ca10126024840500c60114023803f010e05147dd87150e261e1c34e8f81014e1dc406a8e42814f010426a4087801a0114023803f083200140208e251c2e209c7074069895a01a2024c045008e00fc0438049080a00c421087150f0e035429d8e408063106427a8030810f010474d4049883200340028e34808f00f4859803d068a011401e8047009200340af8ee5010e022c76980091ac608346a14049801a3b9402081651ad5011e022800d007a057c0248087011613c484280b70d9e03ec0234049801a057c024403d801a106405384e919961064006803d000a011401f8d2b016203945d4808a81630114053803d083200340028d2b007e33e47dd8d030e2a1e1c06a403d801a00f405880bb032242345d440bb808a34aa058c08719f1) (q (ReplayFast.packedGroup 5 0xe0058041006a000c1ab8dd6800700a40208b6d000600d40b58ecb1e2a206201cc3c10119000e0018041006b00a46d081a1166a05e2014c01119b5002e6d98b6d0081000e0088cdb028a05ac26680631da605844f54001800614140408001000601f40058003197238dc7fd8ed311fe3adc70380751ba9000600d8000801700446978003000200444c980291a29000e00880570002000c0058219003601ea005c055007208640d5816b202a016400588ff00ce0124020835104f600d2005c219202a002c02c4039807204ec02c81250432002e0058014807304c402a40018002020c0018ef9006f004402b400b80c608fc024835104620172000c0830002002c282804a8017002c0008fb1007239bc425902d006e011c70a8e871cea37bc080804e8073016c01c8e8680b740b400040398072381c000800b1d52011e034840b074e0e4201cc231001600047d8884b00c608fc01c8e29006e02a4719403981be018c1a8805c801700047d883f100723f4c743884b1da63fec1e08505085e168473c800b06a2027c719403999720ed474f839f077e00047d8884b205a052c71b4001802234bc01c801118ba42bc2828047002234c401c8c5d03420f045cf850507de193c000836d00b61034253806b084d016e0088cf91a0e0d5c0318d2b09e6051403b80f704622c4201cc505055a00440318d150072341c1df90ab0b560e5402387c11a3e34c411f8231073e2c54589866f162d00e6282803907b63ba201cc0111a620fbc5cf85af200e347c2828b9d0072343410982ad1a2a16642cd85290a66268432180010baa03ec0638d2b0f82017c67c811b05de33a434882e30d761c348008adf09a62b8a004c4a709fe0fc420685030262115402d84730011020e007808b1cbd02061df83a88097087c025404f80be39ea025c3bf0105011e1df85ab0a5e06e47ab4045877e2e92021c40d212900fe1f58dc48023005c008802d804601fa008d01100460042010d09b0782141439a8ad8802301fc0108c8900420684008801f1d3639b47128dc51db23a44679808101ea263a010c01100423a6c7368e9f1db2010c7484021803e3ffc2228db303623752008c08f000a0154047801f0022228402240118022023c010803f01fe33cc016403f8126011a010c0d3099a251c1dd845301920e0c1fa804f01f601cc2ae81208023023c00f803f009602740108010811f068404d8091012e3ffc735801f0132051404784a501fe202c0408e65014239ea04dc1a1012e026c05181a11ffe3892051c01f1b3232246cf409b802e025c04d801f1142371204dc1451ffe3a7c0408e7f021a33cc6fe84a51016) (ReplayFast.packedGroup 4 0x34000c0110002002400381510002004402b80010016091403c80031db20f042068f250b42002c0088cf91a3e34c420380128007000c00880011a5500260008003002234ac000801107d6015a003c02900030084000801d00962cd47fd8e7f195240b40304001803a155c1fd8051001600042c082f30042012c59a8ffb001200fc7128ca9078e37f409280068043008400e8557004e0102010c045003b002c1228003000200740198cb700f2206406e8ed31c6a04ec1ff8e0500763a1200ec00300662cd400e8e9a801700440058d070022000c695804300ad002e001800b009239dc2ab8ffb01ce36ca005cb6d000600cc2ab80412166009400740038006002c010801100ae3ffc68a4021803a002c01b801118ba0084001400b91fe000e00580270005002e0238b6d006a011c005881901f6013c7128e6d00e63a82027c047166a002a023c00b07f6000c7698efd0276011a025cebf0079011e02c8095002900d6422800b8022015c3ce800b006a01e40088063000208fc28284091a0e347c62e82310af21d7c00d869f1a060ed41df8d15073e1bd409e8b12806b002c00080111a0e33e41188f110d4a1b945cc8d308053004468a400b800600448088d3118ba14140089089212616c48058cf91a3e0f640a284f30172009c03781091a29))) (q (q (ReplayFast.packedGroup 3 0x2a009c0450005004600f801c800300044838030800b3be4007801b0009001e0038001003200a2003c02900063b2c10c821f0442004c003802704f600ac00880031d96088410c88190c3201b2015c085007100465198353002100a647f801c800b00140184001800231aa013c0011ac900960008d4680430004665401d800234f200ac0011af9004e0008d5e802300046c0400d80023542005c0011add00260008d7e800f00046ad4005805a015c003800f00063b94024800300fe13a480a80591dca001402a835107fa3bf407d906d1da600240208015006609ec171808920e900260158053016a01c2003d0670007) (ReplayFast.packedGroup 2 0x6c000400b9dca005a003c0070006047c0324009920e000a003c0530007000c45080108007001c006800303420042003c011000e000c0058013004600847698819027603741ff8009002a00940758026800f002c003802300410046000801100320072008c01111fe0082008c01f00063ffc008401f8046)) (q (ReplayFast.packedGroup 1 0x1c2968086800b022c0024007800616ac02b4003811600bc0268006800300f400180c10006002c001900d001a0004007400da166015a000c0031dca) (ReplayFast.packedGroup 0 0x901f2000400185ab000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24431 : (runProg 6 (evenMask 217) (s24431,get4 s24431 0) p24431).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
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
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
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
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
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
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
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
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h2 h8 h21 h22 h38 h46 h52 h55 h72 h85 h108 h110 h116 h119 h128
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24431 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4130 u22 22),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u116 Z1034 116),(R (R Z4787 u8 8) u72 72),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u37 Z1959 37),Z6364,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7368 u55 55) u119 119),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4318 u22 22),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1331,Z5065,Z1331,Z1331⟩,⟨(R u108 Z2258 108),(R (R Z6777 u55 55) u119 119),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3281,(R (R Z7703 u55 55) u119 119),Z3281,Z3281⟩⟩,⟨⟨Z674,Z4512,Z674,Z674⟩,⟨Z1512,(R Z5487 u22 22),Z1512,Z1512⟩,⟨(R u108 Z2468 108),Z6951,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3598⟩,⟨⟨(R Z798 u8 8),Z4656,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1761 u66 66),Z6036,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2753,(R (R (R Z7172 u55 55) u119 119) u128 128),Z2753,Z2753⟩,(R (R Z3976 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4178,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1141,(R (R (R Z4811 u8 8) u22 22) u72 72),Z1141,Z1141⟩,⟨(R (R Z2035 u8 8) u38 38),Z6536,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u57 Z3106 57),Z7448,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z511 u66 66),(R Z4358 u22 22),(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u91 Z1380 91),Z5175,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2274 108),(R (R Z6837 u55 55) u119 119),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3385,(R (R (R Z7768 u55 55) u119 119) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R u110 Z704 110),Z4544,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1541,Z5648,Z1541,Z1541⟩,⟨(R Z2563 u52 52),(R Z7008 u128 128),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3708⟩,⟨⟨(R Z828 u72 72),Z4690,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1825,(R Z6098 u128 128),Z1825,Z1825⟩,⟨Z2859,(R (R Z7200 u55 55) u119 119),Z2859,Z2859⟩,(R (R Z4010 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,Z4238,Z175,Z175⟩,⟨(R (R Z1198 u85 85) u119 119),(R (R Z4846 u8 8) u72 72),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R (R Z2140 u44 44) u46 46),(R (R Z6682 u55 55) u119 119),(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R Z3181 u46 46),Z7507,(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨(R Z590 u44 44),Z4424,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1399 27),Z5264,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u110 Z2376 110),Z6890,(R u110 Z2376 110),(R u110 Z2376 110)⟩,Z3456⟩,⟨⟨Z726,Z4584,Z726,Z726⟩,⟨(R u91 Z1585 91),Z5773,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2623 116),Z7057,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3783⟩,⟨⟨(R Z933 u66 66),Z4730,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u108 Z1862 108),Z6176,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u121 Z2932 121),Z7252,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R Z4042 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4276,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1240,(R (R Z4882 u8 8) u72 72),Z1240,Z1240⟩,⟨(R Z2194 u44 44),Z6731,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3265,(R (R (R Z7566 u55 55) u119 119) u128 128),Z3265,Z3265⟩⟩,⟨⟨Z621,Z4464,Z621,Z621⟩,⟨Z1447,(R Z5450 u22 22),Z1447,Z1447⟩,⟨Z2429,Z6922,Z2429,Z2429⟩,Z3545⟩,⟨⟨Z772,Z4618,Z772,Z772⟩,⟨Z1644,Z5970,Z1644,Z1644⟩,⟨(R u116 Z2688 116),Z7118,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3858⟩,⟨⟨Z989,(R (R Z4766 u8 8) u72 72),Z989,Z989⟩,⟨(R u101 Z1899 101),Z6293,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2951 57),Z7302,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4148,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R Z4795 u8 8) u72 72),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22)⟩,⟨(R u37 Z1973 37),(R (R Z6394 u55 55) u119 119),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7397 u55 55) u119 119) u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z472,(R Z4326 u22 22),Z472,Z472⟩,⟨Z1351,(R Z5073 u22 22),Z1351,Z1351⟩,⟨(R u108 Z2262 108),Z6785,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3326,(R (R (R Z7732 u55 55) u119 119) u128 128),Z3326,Z3326⟩⟩,⟨⟨Z682,Z4520,Z682,Z682⟩,⟨(R Z1521 u22 22),(R Z5503 u22 22),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u110 Z2476 110),Z6982,(R u110 Z2476 110),(R u110 Z2476 110)⟩,Z3620⟩,⟨⟨(R Z803 u8 8),Z4664,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1773,Z6046,Z1773,Z1773⟩,⟨Z2788,Z7178,Z2788,Z2788⟩,(R (R Z3984 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4190,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R Z1145 u85 85),(R (R Z4815 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z2059 u72 72),Z6552,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨(R u121 Z3132 121),Z7458,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4366 u22 22),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1384 91),Z5191,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u110 (R u101 Z2307 101) 110),(R (R Z6846 u55 55) u119 119),(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨Z3415,(R (R Z7794 u55 55) u119 119),Z3415,Z3415⟩⟩,⟨⟨Z708,Z4552,Z708,Z708⟩,⟨Z1545,Z5735,Z1545,Z1545⟩,⟨Z2574,(R Z7015 u128 128),Z2574,Z2574⟩,Z3716⟩,⟨⟨(R Z878 u85 85),Z4704,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u116 Z1850 116),Z6114,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2879,Z7210,Z2879,Z2879⟩,(R (R Z4018 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z4248,(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,⟨Z1208,(R (R Z4853 u8 8) u72 72),Z1208,Z1208⟩,⟨(R u110 Z2148 110),(R Z6706 u128 128),(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨(R u110 Z3201 110),Z7522,(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨Z596,Z4432,Z596,Z596⟩,⟨(R u27 Z1403 27),(R Z5318 u22 22),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u110 Z2380 110),Z6898,(R u110 Z2380 110),(R u110 Z2380 110)⟩,Z3465⟩,⟨⟨Z747,Z4592,Z747,Z747⟩,⟨(R u91 Z1596 91),Z5849,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2674 116),(R Z7067 u128 128),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3791⟩,⟨⟨(R u27 Z941 27),(R (R Z4739 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1880 37),Z6202,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2936 121),Z7262,(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4052⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u8 8),Z4284,(R (R (R Z323 u3 3) u5 5) u8 8),(R (R (R Z323 u3 3) u5 5) u8 8)⟩,⟨(R Z1252 u72 72),(R (R Z4886 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2201 108),Z6739,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3269,Z7644,Z3269,Z3269⟩⟩,⟨⟨(R Z642 u5 5),Z4472,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1494 u85 85),(R Z5464 u22 22),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2433,(R (R Z6930 u55 55) u119 119),Z2433,Z2433⟩,Z3564⟩,⟨⟨Z776,Z4626,Z776,Z776⟩,⟨(R Z1654 u128 128),Z5992,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2692 116),Z7129,(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3862⟩,⟨⟨(R Z1014 u52 52),(R (R Z4772 u8 8) u72 72),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 Z1904 101),Z6309,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u57 Z2955 57),Z7310,(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4158,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1133,(R (R (R Z4802 u8 8) u22 22) u72 72),Z1133,Z1133⟩,⟨(R u101 Z1995 101),(R (R Z6486 u55 55) u119 119),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z3052,(R Z7410 u128 128),Z3052,Z3052⟩⟩,⟨⟨Z488,(R Z4336 u22 22),Z488,Z488⟩,⟨Z1355,(R Z5099 u22 22),Z1355,Z1355⟩,⟨(R u108 Z2266 108),Z6797,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3339,(R (R Z7739 u55 55) u119 119),Z3339,Z3339⟩⟩,⟨⟨(R Z695 u46 46),Z4528,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1531,Z5535,Z1531,Z1531⟩,⟨(R u121 Z2525 121),Z6996,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3666⟩,⟨⟨Z813,Z4672,Z813,Z813⟩,⟨Z1812,Z6066,Z1812,Z1812⟩,⟨Z2794,(R Z7187 u128 128),Z2794,Z2794⟩,(R (R (R Z3992 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4212,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1151 21),(R (R Z4826 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z2063 u72 72),(R Z6566 u128 128),(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨(R u121 Z3142 121),(R Z7467 u128 128),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4384,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1389 91),(R Z5213 u22 22),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2316 101),(R (R Z6854 u55 55) u119 119),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3436,(R (R Z7815 u55 55) u119 119),Z3436,Z3436⟩⟩,⟨⟨(R u110 Z712 110),Z4562,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1551,Z5748,Z1551,Z1551⟩,⟨(R u116 Z2583 116),(R (R (R Z7036 u55 55) u119 119) u128 128),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3722⟩,⟨⟨Z911,Z4712,Z911,Z911⟩,⟨(R u116 Z1854 116),Z6136,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2904 116),Z7235,(R u116 Z2904 116),(R u116 Z2904 116)⟩,(R (R Z4026 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4256 u22 22),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R Z4858 u8 8) u72 72),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u110 (R u108 Z2156 108) 110),Z6715,(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,⟨(R Z3206 u128 128),(R (R Z7529 u55 55) u119 119),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u108 Z604 108),Z4444,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1423 91),Z5366,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2386,Z6903,Z2386,Z2386⟩,Z3475⟩,⟨⟨Z757,Z4602,Z757,Z757⟩,⟨Z1620,Z5869,Z1620,Z1620⟩,⟨(R u116 Z2679 116),(R (R Z7080 u55 55) u119 119),(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3816⟩,⟨⟨(R u91 Z967 91),(R (R Z4754 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1891 101),Z6250,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2943 121),(R (R Z7270 u55 55) u119 119),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4068⟩⟩,⟨⟨⟨(R Z348 u72 72),Z4296,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4894 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2250 108),Z6755,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3273,(R (R Z7658 u55 55) u119 119),Z3273,Z3273⟩⟩,⟨⟨Z665,Z4488,Z665,Z665⟩,⟨(R Z1499 u85 85),(R Z5469 u22 22),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2444,Z6936,Z2444,Z2444⟩,Z3572⟩,⟨⟨Z781,Z4638,Z781,Z781⟩,⟨(R Z1658 u128 128),Z5998,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u116 Z2696 116),Z7140,(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3868⟩,⟨⟨(R u116 Z1025 116),(R (R Z4777 u8 8) u72 72),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1935 101),Z6314,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u121 Z2975 121),(R (R Z7341 u55 55) u119 119),(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z4166,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1137,(R (R (R Z4806 u8 8) u22 22) u72 72),Z1137,Z1137⟩,⟨Z2011,Z6498,Z2011,Z2011⟩,⟨(R (R Z3077 u44 44) u52 52),Z7434,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R Z506 u66 66),(R Z4346 u22 22),(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u27 Z1365 27),Z5162,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2270 108),Z6821,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3375,Z7760,Z3375,Z3375⟩⟩,⟨⟨Z700,Z4536,Z700,Z700⟩,⟨Z1537,Z5568,Z1537,Z1537⟩,⟨Z2548,Z7001,Z2548,Z2548⟩,Z3692⟩,⟨⟨Z822,Z4680,Z822,Z822⟩,⟨Z1817,Z6084,Z1817,Z1817⟩,⟨Z2802,Z7192,Z2802,Z2802⟩,(R (R Z4000 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4222,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1182,(R (R Z4838 u8 8) u72 72),Z1182,Z1182⟩,⟨Z2112,(R (R Z6594 u55 55) u119 119),Z2112,Z2112⟩,⟨Z3158,(R Z7487 u128 128),Z3158,Z3158⟩⟩,⟨⟨Z576,Z4408,Z576,Z576⟩,⟨(R u27 Z1395 27),(R Z5219 u22 22),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u110 Z2367 110),(R (R Z6881 u55 55) u119 119),(R u110 Z2367 110),(R u110 Z2367 110)⟩,⟨Z3443,(R (R (R Z7848 u55 55) u119 119) u128 128),Z3443,Z3443⟩⟩,⟨⟨(R u110 Z716 110),Z4574,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u27 Z1565 27),Z5752,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2594,Z7043,Z2594,Z2594⟩,Z3764⟩,⟨⟨Z924,Z4720,Z924,Z924⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z6166 u128 128),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u57 Z2926 57),Z7243,(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R (R Z4034 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z4266,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1231,(R (R Z4876 u8 8) u72 72),Z1231,Z1231⟩,⟨Z2170,Z6722,Z2170,Z2170⟩,⟨(R (R Z3258 u119 119) u128 128),(R Z7545 u128 128),(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨(R u108 Z610 108),Z4454,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1427 91),(R Z5433 u22 22),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2401,Z6912,Z2401,Z2401⟩,Z3517⟩,⟨⟨Z761,Z4610,Z761,Z761⟩,⟨Z1627,Z5954,Z1627,Z1627⟩,⟨(R u116 Z2684 116),Z7090,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3833⟩,⟨⟨(R u91 Z979 91),(R (R Z4762 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1895 101),Z6262,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2947 57),Z7296,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4080⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4308,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,(R (R Z4902 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u108 Z2254 108),Z6768,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z3277,(R (R Z7685 u55 55) u119 119),Z3277,Z3277⟩⟩,⟨⟨Z670,Z4502,Z670,Z670⟩,⟨Z1504,(R Z5478 u22 22),Z1504,Z1504⟩,⟨(R u110 (R u108 Z2462 108) 110),(R (R Z6944 u55 55) u119 119),(R u110 (R u108 Z2462 108) 110),(R u110 (R u108 Z2462 108) 110)⟩,Z3589⟩,⟨⟨Z789,Z4646,Z789,Z789⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6024 u55 55) u119 119),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7150 u55 55) u119 119),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3876⟩,⟨⟨Z1029,(R (R Z4783 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u110 (R u101 Z1939 101) 110),(R (R Z6344 u55 55) u119 119),(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨(R u121 Z2979 121),Z7354,(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4134,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 Z1035 116),(R (R Z4788 u8 8) u72 72),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u37 Z1960 37),Z6366,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7375 u55 55) u119 119),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z455,(R Z4320 u22 22),Z455,Z455⟩,⟨Z1344,Z5066,Z1344,Z1344⟩,⟨(R u108 Z2259 108),Z6779,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3282,(R (R Z7710 u55 55) u119 119),Z3282,Z3282⟩⟩,⟨⟨Z676,Z4514,Z676,Z676⟩,⟨Z1513,(R Z5490 u22 22),Z1513,Z1513⟩,⟨Z2470,(R (R Z6957 u55 55) u119 119),Z2470,Z2470⟩,Z3613⟩,⟨⟨(R Z799 u8 8),Z4658,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1762 u66 66),Z6038,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7173,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,(R (R Z3978 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4180,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R Z1142 u85 85),(R (R (R Z4812 u8 8) u22 22) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6538,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u57 Z3111 57),Z7450,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z512,(R Z4360 u22 22),Z512,Z512⟩,⟨(R u91 Z1381 91),Z5177,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2275 108),Z6839,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3386,(R (R Z7774 u55 55) u119 119),Z3386,Z3386⟩⟩,⟨⟨Z705,Z4546,Z705,Z705⟩,⟨Z1542,Z5656,Z1542,Z1542⟩,⟨(R Z2565 u52 52),Z7011,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3712⟩,⟨⟨(R Z829 u72 72),Z4692,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1831,Z6102,Z1831,Z1831⟩,⟨Z2873,(R Z7201 u128 128),Z2873,Z2873⟩,(R (R Z4012 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,Z4240,Z176,Z176⟩,⟨(R (R Z1200 u85 85) u119 119),(R (R Z4847 u8 8) u72 72),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R Z2141 u44 44),(R Z6688 u128 128),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u110 Z3192 110),(R (R Z7510 u55 55) u119 119),(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨(R Z591 u44 44),Z4426,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u27 Z1400 27),Z5270,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u110 Z2377 110),Z6891,(R u110 Z2377 110),(R u110 Z2377 110)⟩,Z3460⟩,⟨⟨Z728,Z4586,Z728,Z728⟩,⟨(R u91 Z1586 91),Z5833,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2624 116),Z7059,(R u116 Z2624 116),(R u116 Z2624 116)⟩,Z3784⟩,⟨⟨(R Z934 u66 66),Z4732,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u116 Z1863 116),Z6190,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u121 Z2933 121),Z7254,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R Z4044 u8 8) u72 72)⟩⟩,⟨⟨⟨Z300,Z4278,Z300,Z300⟩,⟨Z1242,(R (R Z4883 u8 8) u72 72),Z1242,Z1242⟩,⟨(R Z2195 u44 44),Z6732,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z3266,Z7633,Z3266,Z3266⟩⟩,⟨⟨Z628,Z4466,Z628,Z628⟩,⟨(R u21 Z1455 21),(R Z5453 u22 22),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2430,Z6923,Z2430,Z2430⟩,Z3546⟩,⟨⟨Z773,Z4620,Z773,Z773⟩,⟨Z1646,Z5974,Z1646,Z1646⟩,⟨(R u116 Z2689 116),Z7119,(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3859⟩,⟨⟨Z1001,(R (R Z4767 u8 8) u72 72),Z1001,Z1001⟩,⟨(R u101 Z1901 101),Z6294,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2952 57),(R (R Z7305 u55 55) u119 119),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4150,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R (R Z4799 u8 8) u22 22) u72 72),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u101 Z1985 101),(R Z6398 u128 128),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7401,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z475,(R Z4328 u22 22),Z475,Z475⟩,⟨Z1352,(R Z5088 u22 22),Z1352,Z1352⟩,⟨(R u108 Z2263 108),(R (R Z6791 u55 55) u119 119),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3331,Z7733,Z3331,Z3331⟩⟩,⟨⟨Z683,Z4522,Z683,Z683⟩,⟨Z1527,(R Z5504 u22 22),Z1527,Z1527⟩,⟨(R u108 Z2479 108),Z6983,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3642⟩,⟨⟨Z806,Z4666,Z806,Z806⟩,⟨(R (R Z1787 u3 3) u33 33),Z6058,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2790,Z7179,Z2790,Z2790⟩,(R (R Z3986 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4192,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1146 u85 85),(R (R Z4816 u8 8) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z2060 u72 72),Z6558,(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨(R u121 Z3136 121),(R (R Z7459 u55 55) u119 119),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4368 u22 22),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1385 91),(R Z5193 u22 22),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u110 (R u101 Z2310 101) 110),(R Z6847 u128 128),(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨Z3432,(R Z7795 u128 128),Z3432,Z3432⟩⟩,⟨⟨Z709,Z4554,Z709,Z709⟩,⟨Z1546,Z5736,Z1546,Z1546⟩,⟨(R u116 Z2578 116),(R (R Z7029 u55 55) u119 119),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3718⟩,⟨⟨Z883,Z4706,Z883,Z883⟩,⟨Z1851,Z6126,Z1851,Z1851⟩,⟨(R u116 Z2897 116),(R (R Z7213 u55 55) u119 119),(R u116 Z2897 116),(R u116 Z2897 116)⟩,(R (R Z4020 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z4250,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,⟨Z1210,(R (R Z4855 u8 8) u72 72),Z1210,Z1210⟩,⟨(R u110 Z2150 110),(R (R (R Z6710 u55 55) u119 119) u128 128),(R u110 Z2150 110),(R u110 Z2150 110)⟩,⟨Z3202,Z7523,Z3202,Z3202⟩⟩,⟨⟨(R u108 Z598 108),Z4434,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1404 27),(R Z5319 u22 22),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u110 Z2381 110),(R (R Z6899 u55 55) u119 119),(R u110 Z2381 110),(R u110 Z2381 110)⟩,Z3469⟩,⟨⟨Z749,Z4596,Z749,Z749⟩,⟨(R u91 Z1597 91),Z5850,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2675 116),Z7068,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3792⟩,⟨⟨(R u27 Z945 27),(R (R Z4747 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R Z6226 u55 55) u119 119),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨(R u121 Z2939 121),(R (R Z7263 u55 55) u119 119),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4060⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z4286,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1253 u72 72),(R (R Z4887 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u108 Z2203 108),(R (R Z6746 u55 55) u119 119),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3270,Z7649,Z3270,Z3270⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4476,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R Z1495 u85 85),(R Z5465 u22 22),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2434,Z6932,Z2434,Z2434⟩,Z3568⟩,⟨⟨Z777,Z4628,Z777,Z777⟩,⟨(R Z1655 u128 128),Z5993,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u116 Z2693 116),Z7132,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3863⟩,⟨⟨Z1016,(R (R Z4773 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u101 Z1932 101),Z6310,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u57 Z2956 57),(R (R Z7318 u55 55) u119 119),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4160,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1134,(R (R (R Z4803 u8 8) u22 22) u72 72),Z1134,Z1134⟩,⟨(R u101 Z1997 101),(R (R Z6488 u55 55) u119 119),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7424,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z497,(R Z4338 u22 22),Z497,Z497⟩,⟨Z1356,Z5115,Z1356,Z1356⟩,⟨(R u108 Z2267 108),(R (R Z6804 u55 55) u119 119),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3341,Z7745,Z3341,Z3341⟩⟩,⟨⟨(R Z697 u46 46),Z4530,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1533,Z5544,Z1533,Z1533⟩,⟨Z2537,Z6998,Z2537,Z2537⟩,Z3689⟩,⟨⟨Z815,Z4674,Z815,Z815⟩,⟨Z1813,Z6070,Z1813,Z1813⟩,⟨Z2797,Z7188,Z2797,Z2797⟩,(R (R Z3994 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4214,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1154,(R (R Z4827 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u57 Z2067 57),Z6570,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z3144 121),Z7480,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4390,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1390 91),(R Z5214 u22 22),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2317 101),(R Z6855 u128 128),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3437,(R Z7816 u128 128),Z3437,Z3437⟩⟩,⟨⟨(R u110 Z713 110),Z4564,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u27 Z1554 27),Z5749,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2585,Z7037,Z2585,Z2585⟩,Z3756⟩,⟨⟨Z914,Z4714,Z914,Z914⟩,⟨(R u108 Z1855 108),Z6138,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2909 u119 119) u128 128),(R (R Z7236 u55 55) u119 119),(R (R Z2909 u119 119) u128 128),(R (R Z2909 u119 119) u128 128)⟩,(R (R Z4028 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4260,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1225 u8 8) u22 22),(R (R Z4861 u8 8) u72 72),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u108 Z2158 108),Z6717,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z3211,Z7536,Z3211,Z3211⟩⟩,⟨⟨(R u108 Z606 108),Z4446,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1424 91),Z5399,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2388,Z6906,Z2388,Z2388⟩,Z3508⟩,⟨⟨Z758,Z4604,Z758,Z758⟩,⟨Z1621,Z5870,Z1621,Z1621⟩,⟨(R u116 Z2680 116),(R Z7081 u128 128),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3817⟩,⟨⟨(R u91 Z970 91),(R (R Z4758 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1892 101),Z6254,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2944 121),(R (R Z7285 u55 55) u119 119),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4070⟩⟩,⟨⟨⟨(R Z349 u72 72),Z4298,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4898 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2251 108),Z6759,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3274,(R (R Z7665 u55 55) u119 119),Z3274,Z3274⟩⟩,⟨⟨Z666,Z4492,Z666,Z666⟩,⟨Z1500,(R Z5470 u22 22),Z1500,Z1500⟩,⟨Z2445,Z6937,Z2445,Z2445⟩,Z3574⟩,⟨⟨Z783,Z4640,Z783,Z783⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6000,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2697 116),(R (R Z7143 u55 55) u119 119),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3873⟩,⟨⟨Z1026,(R (R Z4780 u8 8) u72 72),Z1026,Z1026⟩,⟨(R u110 (R u101 Z1936 101) 110),Z6318,(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨(R u121 Z2976 121),Z7343,(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4172,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1138,(R (R (R Z4807 u8 8) u22 22) u72 72),Z1138,Z1138⟩,⟨Z2028,Z6522,Z2028,Z2028⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7439,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R Z507 u66 66),(R Z4348 u22 22),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u27 Z1377 27),Z5165,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2271 108),(R (R Z6827 u55 55) u119 119),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3378,(R (R Z7761 u55 55) u119 119),Z3378,Z3378⟩⟩,⟨⟨(R u110 Z701 110),Z4538,(R u110 Z701 110),(R u110 Z701 110)⟩,⟨Z1538,Z5601,Z1538,Z1538⟩,⟨Z2558,Z7004,Z2558,Z2558⟩,Z3694⟩,⟨⟨(R Z824 u72 72),Z4682,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1818,Z6090,Z1818,Z1818⟩,⟨Z2803,Z7193,Z2803,Z2803⟩,(R (R Z4004 u8 8) u72 72)⟩⟩,⟨⟨⟨Z139,Z4226,Z139,Z139⟩,⟨(R Z1195 u85 85),(R (R Z4839 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2117,(R (R Z6596 u55 55) u119 119),Z2117,Z2117⟩,⟨Z3160,(R (R (R Z7488 u55 55) u119 119) u128 128),Z3160,Z3160⟩⟩,⟨⟨(R Z587 u44 44),Z4412,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u27 Z1396 27),(R Z5221 u22 22),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u110 Z2368 110),(R (R (R Z6883 u55 55) u119 119) u128 128),(R u110 Z2368 110),(R u110 Z2368 110)⟩,⟨Z3445,(R (R (R Z7852 u55 55) u119 119) u128 128),Z3445,Z3445⟩⟩,⟨⟨(R u110 Z717 110),Z4576,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u27 Z1566 27),Z5754,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2616 u52 52) u55 55),Z7045,(R (R Z2616 u52 52) u55 55),(R (R Z2616 u52 52) u55 55)⟩,Z3775⟩,⟨⟨Z927,Z4724,Z927,Z927⟩,⟨(R u108 Z1859 108),Z6170,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2929 57),(R (R Z7246 u55 55) u119 119),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R Z4036 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z4270,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨Z1232,(R (R Z4879 u8 8) u72 72),Z1232,Z1232⟩,⟨Z2188,Z6723,Z2188,Z2188⟩,⟨(R (R Z3259 u119 119) u128 128),(R (R Z7559 u55 55) u119 119),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨(R u108 Z611 108),Z4456,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1428 91),(R Z5439 u22 22),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2414,(R (R Z6915 u55 55) u119 119),Z2414,Z2414⟩,Z3519⟩,⟨⟨Z764,Z4612,Z764,Z764⟩,⟨Z1634,Z5958,Z1634,Z1634⟩,⟨(R u116 Z2685 116),(R (R Z7093 u55 55) u119 119),(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3835⟩,⟨⟨(R u91 Z980 91),(R (R Z4763 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1896 101),Z6276,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2948 57),Z7297,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4082⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4310,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1324,(R Z4956 u22 22),Z1324,Z1324⟩,⟨(R u108 Z2255 108),Z6769,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3278,(R (R (R Z7687 u55 55) u119 119) u128 128),Z3278,Z3278⟩⟩,⟨⟨Z671,Z4504,Z671,Z671⟩,⟨Z1506,(R Z5480 u22 22),Z1506,Z1506⟩,⟨(R u110 Z2463 110),(R Z6945 u128 128),(R u110 Z2463 110),(R u110 Z2463 110)⟩,Z3591⟩,⟨⟨Z790,Z4648,Z790,Z790⟩,⟨Z1712,Z6030,Z1712,Z1712⟩,⟨(R u101 Z2732 101),(R Z7151 u128 128),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3880⟩,⟨⟨(R u116 Z1030 116),(R (R (R Z4784 u8 8) u22 22) u72 72),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u110 (R u101 Z1940 101) 110),(R Z6346 u128 128),(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,⟨(R u121 Z2981 121),Z7357,(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4136,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1036,(R (R Z4791 u8 8) u72 72),Z1036,Z1036⟩,⟨(R u37 Z1962 37),Z6370,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7390 u55 55) u119 119),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z459,(R Z4322 u22 22),Z459,Z459⟩,⟨Z1347,Z5070,Z1347,Z1347⟩,⟨(R u108 Z2260 108),Z6782,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3283,(R (R Z7725 u55 55) u119 119),Z3283,Z3283⟩⟩,⟨⟨Z677,Z4516,Z677,Z677⟩,⟨Z1516,(R Z5493 u22 22),Z1516,Z1516⟩,⟨(R u110 (R u108 Z2472 108) 110),Z6973,(R u110 (R u108 Z2472 108) 110),(R u110 (R u108 Z2472 108) 110)⟩,Z3614⟩,⟨⟨(R Z801 u8 8),Z4660,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1763 u66 66),Z6040,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7176,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z4184,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R Z1143 u85 85),(R (R Z4813 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2054,Z6540,Z2054,Z2054⟩,⟨(R u57 Z3112 57),(R (R Z7451 u55 55) u119 119),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4362 u22 22),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1382 91),Z5180,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2291 37),Z6843,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3388,(R Z7775 u128 128),Z3388,Z3388⟩⟩,⟨⟨(R u110 Z706 110),Z4548,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1543,Z5710,Z1543,Z1543⟩,⟨(R u116 Z2568 116),Z7013,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3713⟩,⟨⟨(R u65 Z859 65),Z4696,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u108 Z1846 108),Z6106,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2874,Z7204,Z2874,Z2874⟩,(R (R Z4014 u8 8) u72 72)⟩⟩,⟨⟨⟨Z177,Z4242,Z177,Z177⟩,⟨Z1201,(R (R Z4849 u8 8) u72 72),Z1201,Z1201⟩,⟨(R (R Z2143 u44 44) u46 46),(R (R Z6702 u55 55) u119 119),(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨Z3193,Z7512,Z3193,Z3193⟩⟩,⟨⟨Z592,Z4428,Z592,Z592⟩,⟨(R u27 Z1401 27),Z5294,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u110 Z2378 110),Z6892,(R u110 Z2378 110),(R u110 Z2378 110)⟩,Z3462⟩,⟨⟨Z733,Z4588,Z733,Z733⟩,⟨(R u91 Z1591 91),Z5847,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2630 116),Z7060,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3786⟩,⟨⟨(R Z935 u66 66),(R (R Z4735 u8 8) u72 72),(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6194,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u121 Z2934 121),(R (R Z7255 u55 55) u119 119),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R Z4046 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u8 8),Z4280,(R (R (R Z321 u3 3) u5 5) u8 8),(R (R (R Z321 u3 3) u5 5) u8 8)⟩,⟨Z1245,(R (R Z4884 u8 8) u72 72),Z1245,Z1245⟩,⟨(R u108 Z2197 108),Z6737,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3267,(R (R Z7641 u55 55) u119 119),Z3267,Z3267⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4468,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1470,(R Z5457 u22 22),Z1470,Z1470⟩,⟨Z2431,Z6924,Z2431,Z2431⟩,Z3550⟩,⟨⟨Z774,Z4622,Z774,Z774⟩,⟨Z1649,Z5986,Z1649,Z1649⟩,⟨(R u116 Z2690 116),(R (R Z7126 u55 55) u119 119),(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3860⟩,⟨⟨(R Z1011 u52 52),(R (R (R Z4769 u8 8) u22 22) u72 72),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1902 101),Z6295,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2953 57),(R Z7306 u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4154,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R (R Z4800 u8 8) u22 22) u72 72),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22)⟩,⟨(R u101 Z1986 101),Z6454,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7402,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z478,(R Z4332 u22 22),Z478,Z478⟩,⟨Z1353,(R Z5093 u22 22),Z1353,Z1353⟩,⟨(R u108 Z2264 108),(R Z6792 u128 128),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3335,Z7736,Z3335,Z3335⟩⟩,⟨⟨Z685,Z4524,Z685,Z685⟩,⟨Z1528,(R Z5507 u22 22),Z1528,Z1528⟩,⟨(R u57 Z2490 57),(R (R Z6990 u55 55) u119 119),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3645⟩,⟨⟨Z809,Z4668,Z809,Z809⟩,⟨(R (R Z1788 u3 3) u33 33),Z6062,(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,⟨Z2792,Z7183,Z2792,Z2792⟩,(R (R Z3988 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4204,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1147,(R (R Z4822 u8 8) u72 72),Z1147,Z1147⟩,⟨(R Z2061 u72 72),(R (R Z6562 u55 55) u119 119),(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨(R u121 Z3137 121),(R Z7460 u128 128),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4372,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1387 91),(R Z5208 u22 22),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u110 (R u101 Z2311 101) 110),Z6851,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨Z3433,(R (R (R Z7796 u55 55) u119 119) u128 128),Z3433,Z3433⟩⟩,⟨⟨(R u110 Z710 110),Z4556,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1547,Z5737,Z1547,Z1547⟩,⟨(R u116 Z2579 116),(R Z7030 u128 128),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3719⟩,⟨⟨(R u2 Z897 2),Z4708,(R u2 Z897 2),(R u2 Z897 2)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6130,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u116 Z2898 116),Z7228,(R u116 Z2898 116),(R u116 Z2898 116)⟩,(R (R Z4022 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4252,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1219,(R (R Z4856 u8 8) u72 72),Z1219,Z1219⟩,⟨(R u110 (R u108 Z2154 108) 110),Z6713,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,⟨(R u110 Z3203 110),Z7526,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨(R u108 Z600 108),Z4436,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1421 91),(R Z5320 u22 22),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2382,(R Z6900 u128 128),Z2382,Z2382⟩,Z3470⟩,⟨⟨Z752,Z4598,Z752,Z752⟩,⟨(R u91 Z1598 91),Z5851,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2676 116),Z7072,(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3810⟩,⟨⟨(R u27 Z954 27),(R (R Z4752 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1889 101),Z6236,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2940 121),Z7267,(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4062 u22 22)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4288,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4888 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2205 108),Z6748,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3271,(R (R Z7650 u55 55) u119 119),Z3271,Z3271⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4480,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1496,(R Z5466 u22 22),Z1496,Z1496⟩,⟨Z2435,Z6934,Z2435,Z2435⟩,Z3569⟩,⟨⟨Z778,Z4634,Z778,Z778⟩,⟨(R Z1656 u128 128),Z5994,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u116 Z2694 116),Z7134,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3864⟩,⟨⟨Z1018,(R (R Z4774 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u110 (R u101 Z1933 101) 110),Z6311,(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,⟨(R u121 Z2973 121),Z7333,(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z4106⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4162,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1135,(R (R (R Z4804 u8 8) u22 22) u72 72),Z1135,Z1135⟩,⟨(R u101 Z1999 101),Z6494,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z3074 u52 52),Z7431,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z501,(R Z4342 u22 22),Z501,Z501⟩,⟨Z1357,Z5116,Z1357,Z1357⟩,⟨(R u108 Z2268 108),Z6819,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3372,(R (R Z7746 u55 55) u119 119),Z3372,Z3372⟩⟩,⟨⟨Z698,Z4532,Z698,Z698⟩,⟨Z1534,Z5547,Z1534,Z1534⟩,⟨Z2541,(R (R Z6999 u55 55) u119 119),Z2541,Z2541⟩,Z3690⟩,⟨⟨Z816,Z4676,Z816,Z816⟩,⟨Z1814,Z6072,Z1814,Z1814⟩,⟨Z2800,Z7190,Z2800,Z2800⟩,(R (R Z3996 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4218,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1160 21),(R (R Z4834 u8 8) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u57 Z2076 57),Z6572,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z3149 121),(R (R Z7481 u55 55) u119 119),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z560,Z4396,Z560,Z560⟩,⟨(R u91 Z1391 91),(R Z5215 u22 22),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2322 101),(R (R Z6861 u55 55) u119 119),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3439,(R (R (R Z7817 u55 55) u119 119) u128 128),Z3439,Z3439⟩⟩,⟨⟨Z714,Z4568,Z714,Z714⟩,⟨(R u27 Z1558 27),Z5750,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2586,Z7038,Z2586,Z2586⟩,Z3762⟩,⟨⟨Z918,Z4716,Z918,Z918⟩,⟨(R u116 Z1856 116),Z6158,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u57 Z2917 57),Z7238,(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R (R Z4030 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4262,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1227 u8 8) u22 22),(R (R Z4867 u8 8) u72 72),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u110 Z2161 110),Z6720,(R u110 Z2161 110),(R u110 Z2161 110)⟩,⟨Z3221,(R (R Z7537 u55 55) u119 119),Z3221,Z3221⟩⟩,⟨⟨Z608,Z4448,Z608,Z608⟩,⟨(R u91 Z1425 91),Z5402,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2389,Z6907,Z2389,Z2389⟩,Z3512⟩,⟨⟨Z759,Z4606,Z759,Z759⟩,⟨Z1622,Z5871,Z1622,Z1622⟩,⟨(R u116 Z2682 116),Z7083,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3823⟩,⟨⟨(R u91 Z971 91),(R (R Z4759 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1893 101),Z6256,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 Z2945 121),(R (R Z7290 u55 55) u119 119),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4072⟩⟩,⟨⟨⟨(R Z350 u72 72),Z4300,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4899 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2252 108),(R (R Z6762 u55 55) u119 119),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3275,Z7679,Z3275,Z3275⟩⟩,⟨⟨Z668,Z4498,Z668,Z668⟩,⟨Z1501,(R Z5472 u22 22),Z1501,Z1501⟩,⟨Z2455,Z6938,Z2455,Z2455⟩,Z3578⟩,⟨⟨Z784,Z4642,Z784,Z784⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6018,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2698 116),(R Z7144 u128 128),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3874⟩,⟨⟨Z1027,(R (R Z4781 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u101 Z1937 101),Z6338,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2977 121),Z7348,(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4174,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨Z1139,(R (R (R Z4809 u8 8) u22 22) u72 72),Z1139,Z1139⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6526 u55 55) u119 119),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R (R Z7442 u55 55) u119 119),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R Z509 u66 66),(R Z4354 u22 22),(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u91 Z1378 91),Z5169,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2272 108),Z6829,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3382,(R Z7762 u128 128),Z3382,Z3382⟩⟩,⟨⟨Z702,Z4540,Z702,Z702⟩,⟨Z1539,Z5604,Z1539,Z1539⟩,⟨Z2560,Z7006,Z2560,Z2560⟩,Z3696⟩,⟨⟨(R Z825 u72 72),Z4684,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1819,(R (R Z6094 u55 55) u119 119),Z1819,Z1819⟩,⟨Z2804,Z7197,Z2804,Z2804⟩,(R (R Z4006 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z4228,Z141,Z141⟩,⟨(R (R Z1196 u85 85) u119 119),(R (R Z4842 u8 8) u72 72),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R (R Z2138 u44 44) u46 46),Z6618,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨Z3167,Z7502,Z3167,Z3167⟩⟩,⟨⟨(R Z588 u44 44),Z4416,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1397 27),Z5235,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u110 Z2371 110),Z6885,(R u110 Z2371 110),(R u110 Z2371 110)⟩,Z3446⟩,⟨⟨Z718,Z4578,Z718,Z718⟩,⟨(R u91 Z1580 91),Z5761,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2618 u52 52),(R (R Z7051 u55 55) u119 119),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3776⟩,⟨⟨(R Z930 u66 66),Z4726,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u116 Z1860 116),Z6172,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2930 121),Z7248,(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R Z4038 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z4272,(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,⟨Z1236,(R (R Z4880 u8 8) u72 72),Z1236,Z1236⟩,⟨(R Z2191 u44 44),(R (R Z6729 u55 55) u119 119),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R Z3260 u128 128),(R Z7560 u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z612,Z4458,Z612,Z612⟩,⟨(R u91 Z1429 91),(R Z5445 u22 22),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2418,Z6917,Z2418,Z2418⟩,Z3524⟩,⟨⟨Z770,Z4614,Z770,Z770⟩,⟨Z1635,Z5962,Z1635,Z1635⟩,⟨(R u116 Z2686 116),Z7115,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3841⟩,⟨⟨(R u91 Z982 91),(R (R Z4764 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1897 101),(R (R Z6286 u55 55) u119 119),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u57 Z2949 57),Z7298,(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z4084⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4312,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1329,(R Z4962 u22 22),Z1329,Z1329⟩,⟨(R u108 Z2256 108),Z6771,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3279,Z7688,Z3279,Z3279⟩⟩,⟨⟨Z672,Z4508,Z672,Z672⟩,⟨Z1507,(R Z5481 u22 22),Z1507,Z1507⟩,⟨(R u110 Z2465 110),Z6949,(R u110 Z2465 110),(R u110 Z2465 110)⟩,Z3593⟩,⟨⟨Z793,Z4652,Z793,Z793⟩,⟨Z1726,Z6032,Z1726,Z1726⟩,⟨(R u101 Z2734 101),(R (R Z7165 u55 55) u119 119),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3881⟩,⟨⟨(R u116 Z1031 116),(R (R Z4785 u8 8) u72 72),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1941 101),Z6358,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2982 121),(R (R Z7360 u55 55) u119 119),(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4146,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R Z4792 u8 8) u72 72),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22)⟩,⟨(R u37 Z1971 37),Z6390,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7395 u55 55) u119 119),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z471,(R Z4324 u22 22),Z471,Z471⟩,⟨Z1350,Z5072,Z1350,Z1350⟩,⟨(R u108 Z2261 108),Z6784,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3284,(R (R Z7730 u55 55) u119 119),Z3284,Z3284⟩⟩,⟨⟨Z679,Z4518,Z679,Z679⟩,⟨Z1519,(R Z5496 u22 22),Z1519,Z1519⟩,⟨(R u110 (R u108 Z2474 108) 110),(R (R Z6980 u55 55) u119 119),(R u110 (R u108 Z2474 108) 110),(R u110 (R u108 Z2474 108) 110)⟩,Z3615⟩,⟨⟨(R Z802 u8 8),Z4662,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1765,Z6044,Z1765,Z1765⟩,⟨Z2781,Z7177,Z2781,Z2781⟩,(R (R Z3982 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4186,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R Z1144 u85 85),(R (R Z4814 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2058,Z6550,Z2058,Z2058⟩,⟨(R u57 Z3118 57),(R Z7452 u128 128),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4364 u22 22),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1383 91),Z5188,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u110 (R u101 Z2304 101) 110),Z6845,(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨Z3390,(R (R Z7789 u55 55) u119 119),Z3390,Z3390⟩⟩,⟨⟨(R u110 Z707 110),Z4550,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1544,Z5734,Z1544,Z1544⟩,⟨(R u116 Z2571 116),(R (R Z7014 u55 55) u119 119),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3715⟩,⟨⟨(R u65 Z866 65),Z4700,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u108 Z1849 108),Z6110,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2875,Z7205,Z2875,Z2875⟩,(R (R Z4016 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z4244,(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,⟨Z1206,(R (R Z4852 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u110 (R u108 Z2144 108) 110),(R (R Z6704 u55 55) u119 119),(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,⟨(R u110 Z3194 110),(R (R Z7520 u55 55) u119 119),(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩,⟨⟨Z593,Z4430,Z593,Z593⟩,⟨(R u27 Z1402 27),Z5308,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u110 Z2379 110),Z6893,(R u110 Z2379 110),(R u110 Z2379 110)⟩,Z3463⟩,⟨⟨Z739,Z4590,Z739,Z739⟩,⟨(R u91 Z1592 91),Z5848,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2646 u119 119),(R (R Z7066 u55 55) u119 119),(R Z2646 u119 119),(R Z2646 u119 119)⟩,Z3789⟩,⟨⟨Z936,(R (R Z4738 u8 8) u72 72),Z936,Z936⟩,⟨(R u37 Z1879 37),Z6196,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2935 121),(R Z7256 u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R (R Z4048 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u8 8),Z4282,(R (R (R Z322 u3 3) u5 5) u8 8),(R (R (R Z322 u3 3) u5 5) u8 8)⟩,⟨(R Z1250 u72 72),(R (R Z4885 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 Z2198 108),Z6738,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3268,Z7643,Z3268,Z3268⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4470,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1483,(R Z5460 u22 22),Z1483,Z1483⟩,⟨Z2432,Z6927,Z2432,Z2432⟩,Z3563⟩,⟨⟨Z775,Z4624,Z775,Z775⟩,⟨Z1653,Z5990,Z1653,Z1653⟩,⟨(R u116 Z2691 116),Z7128,(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3861⟩,⟨⟨(R Z1013 u52 52),(R (R Z4770 u8 8) u72 72),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1903 101),Z6306,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2954 57),Z7308,(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4156,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1132,(R (R (R Z4801 u8 8) u22 22) u72 72),Z1132,Z1132⟩,⟨(R u101 Z1988 101),Z6456,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7409 u55 55) u119 119),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z482 u9 9),(R Z4334 u22 22),(R Z482 u9 9),(R Z482 u9 9)⟩,⟨Z1354,(R Z5098 u22 22),Z1354,Z1354⟩,⟨(R u108 Z2265 108),Z6796,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3337,Z7738,Z3337,Z3337⟩⟩,⟨⟨(R Z694 u46 46),Z4526,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1530,Z5521,Z1530,Z1530⟩,⟨(R u121 Z2516 121),Z6993,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3663⟩,⟨⟨Z810,Z4670,Z810,Z810⟩,⟨Z1811,Z6064,Z1811,Z1811⟩,⟨Z2793,(R (R Z7186 u55 55) u119 119),Z2793,Z2793⟩,(R (R (R Z3990 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4210,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1148,(R (R Z4823 u8 8) u72 72),Z1148,Z1148⟩,⟨(R Z2062 u72 72),(R (R Z6564 u55 55) u119 119),(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨(R u121 Z3138 121),(R (R Z7466 u55 55) u119 119),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4380,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1388 91),(R Z5212 u22 22),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2313 101),Z6853,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3434,(R (R Z7810 u55 55) u119 119),Z3434,Z3434⟩⟩,⟨⟨Z711,Z4560,Z711,Z711⟩,⟨Z1549,Z5747,Z1549,Z1549⟩,⟨(R u116 Z2580 116),(R (R Z7034 u55 55) u119 119),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3721⟩,⟨⟨Z898,Z4710,Z898,Z898⟩,⟨(R u108 Z1853 108),Z6134,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2901,Z7230,Z2901,Z2901⟩,(R (R Z4024 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),(R Z4254 u22 22),(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,⟨(R Z1223 u22 22),(R (R Z4857 u8 8) u72 72),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u110 (R u108 Z2155 108) 110),Z6714,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,⟨(R u110 Z3204 110),Z7528,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨Z602,Z4442,Z602,Z602⟩,⟨(R u91 Z1422 91),(R Z5326 u22 22),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2383,Z6902,Z2383,Z2383⟩,Z3472⟩,⟨⟨Z755,Z4600,Z755,Z755⟩,⟨Z1606,Z5852,Z1606,Z1606⟩,⟨(R u116 Z2678 116),Z7074,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3811⟩,⟨⟨(R u91 Z964 91),(R (R (R Z4753 u8 8) u22 22) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1890 101),Z6238,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2941 121),Z7269,(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4064 u22 22)⟩⟩,⟨⟨⟨(R Z347 u72 72),Z4292,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4890 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2222,Z6749,Z2222,Z2222⟩,⟨Z3272,Z7657,Z3272,Z3272⟩⟩,⟨⟨Z647,Z4486,Z647,Z647⟩,⟨(R Z1498 u85 85),(R Z5467 u22 22),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2443,Z6935,Z2443,Z2443⟩,Z3570⟩,⟨⟨Z780,Z4636,Z780,Z780⟩,⟨(R Z1657 u128 128),Z5996,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2695 116),(R (R Z7135 u55 55) u119 119),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3866⟩,⟨⟨(R u116 Z1022 116),(R (R Z4776 u8 8) u72 72),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1934 101),Z6312,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u121 Z2974 121),Z7340,(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4164,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1136,(R (R (R Z4805 u8 8) u22 22) u72 72),Z1136,Z1136⟩,⟨(R Z2009 u119 119),Z6496,(R Z2009 u119 119),(R Z2009 u119 119)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z7432 u55 55) u119 119),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z504,(R Z4344 u22 22),Z504,Z504⟩,⟨Z1358,Z5144,Z1358,Z1358⟩,⟨(R u108 Z2269 108),Z6820,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3373,(R Z7747 u128 128),Z3373,Z3373⟩⟩,⟨⟨Z699,Z4534,Z699,Z699⟩,⟨Z1535,Z5550,Z1535,Z1535⟩,⟨Z2547,(R Z7000 u128 128),Z2547,Z2547⟩,Z3691⟩,⟨⟨Z819,Z4678,Z819,Z819⟩,⟨Z1815,Z6082,Z1815,Z1815⟩,⟨Z2801,Z7191,Z2801,Z2801⟩,(R (R Z3998 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4220,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1180,(R (R Z4836 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u121 Z2093 121),Z6590,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3155,(R (R Z7486 u55 55) u119 119),Z3155,Z3155⟩⟩,⟨⟨Z565,Z4404,Z565,Z565⟩,⟨(R u91 Z1393 91),(R Z5216 u22 22),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u110 Z2365 110),(R (R Z6876 u55 55) u119 119),(R u110 Z2365 110),(R u110 Z2365 110)⟩,⟨Z3441,(R (R Z7846 u55 55) u119 119),Z3441,Z3441⟩⟩,⟨⟨(R u110 Z715 110),Z4572,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u27 Z1559 27),Z5751,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2592,Z7042,Z2592,Z2592⟩,Z3763⟩,⟨⟨Z920,Z4718,Z920,Z920⟩,⟨Z1857,(R (R Z6162 u55 55) u119 119),Z1857,Z1857⟩,⟨(R u57 Z2924 57),Z7239,(R u57 Z2924 57),(R u57 Z2924 57)⟩,(R (R Z4032 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,Z4264,Z247,Z247⟩,⟨Z1229,(R (R Z4869 u8 8) u72 72),Z1229,Z1229⟩,⟨(R u110 Z2162 110),Z6721,(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨Z3234,(R (R Z7544 u55 55) u119 119),Z3234,Z3234⟩⟩,⟨⟨(R u108 Z609 108),Z4450,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1426 91),(R Z5424 u22 22),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2392,Z6909,Z2392,Z2392⟩,Z3515⟩,⟨⟨Z760,Z4608,Z760,Z760⟩,⟨Z1626,Z5872,Z1626,Z1626⟩,⟨(R u116 Z2683 116),Z7085,(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3830⟩,⟨⟨(R u91 Z977 91),(R (R Z4761 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1894 101),Z6258,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2946,(R (R (R Z7292 u55 55) u119 119) u128 128),Z2946,Z2946⟩,Z4078⟩⟩,⟨⟨⟨Z352,Z4304,Z352,Z352⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4900 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2253 108),Z6764,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3276,(R (R Z7680 u55 55) u119 119),Z3276,Z3276⟩⟩,⟨⟨Z669,Z4500,Z669,Z669⟩,⟨Z1503,(R Z5473 u22 22),Z1503,Z1503⟩,⟨(R (R Z2457 u44 44) u46 46),Z6941,(R (R Z2457 u44 44) u46 46),(R (R Z2457 u44 44) u46 46)⟩,Z3579⟩,⟨⟨Z787,Z4644,Z787,Z787⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6022 u55 55) u119 119),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2699 116),Z7149,(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3875⟩,⟨⟨(R u116 Z1028 116),(R (R Z4782 u8 8) u72 72),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1938 101),(R (R Z6342 u55 55) u119 119),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2978 121),Z7353,(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4176,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1140,(R (R (R Z4810 u8 8) u22 22) u72 72),Z1140,Z1140⟩,⟨(R (R Z2034 u8 8) u38 38),Z6534,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z3105,Z7444,Z3105,Z3105⟩⟩,⟨⟨(R Z510 u66 66),(R Z4356 u22 22),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u91 Z1379 91),Z5171,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2273 108),Z6830,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3384,(R (R Z7766 u55 55) u119 119),Z3384,Z3384⟩⟩,⟨⟨Z703,Z4542,Z703,Z703⟩,⟨Z1540,Z5634,Z1540,Z1540⟩,⟨(R Z2562 u52 52),(R (R Z7007 u55 55) u119 119),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3707⟩,⟨⟨Z826,Z4688,Z826,Z826⟩,⟨Z1822,(R (R Z6096 u55 55) u119 119),Z1822,Z1822⟩,⟨Z2805,Z7199,Z2805,Z2805⟩,(R (R Z4008 u8 8) u72 72)⟩⟩,⟨⟨⟨Z161,Z4232,Z161,Z161⟩,⟨(R (R Z1197 u85 85) u119 119),(R (R Z4845 u8 8) u72 72),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R (R Z2139 u44 44) u46 46),(R (R Z6622 u55 55) u119 119),(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,⟨Z3173,Z7504,Z3173,Z3173⟩⟩,⟨⟨(R Z589 u44 44),Z4420,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1398 27),Z5261,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u110 Z2374 110),Z6886,(R u110 Z2374 110),(R u110 Z2374 110)⟩,Z3447⟩,⟨⟨Z724,Z4580,Z724,Z724⟩,⟨(R u91 Z1584 91),Z5768,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2619 u52 52) u55 55),(R Z7052 u128 128),(R (R Z2619 u52 52) u55 55),(R (R Z2619 u52 52) u55 55)⟩,Z3780⟩,⟨⟨(R Z932 u66 66),Z4728,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6174,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u121 Z2931 121),Z7249,(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R (R Z4040 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4274,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨Z1238,(R (R Z4881 u8 8) u72 72),Z1238,Z1238⟩,⟨(R Z2193 u44 44),(R Z6730 u128 128),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R (R Z3262 u119 119) u128 128),(R (R Z7564 u55 55) u119 119),(R (R Z3262 u119 119) u128 128),(R (R Z3262 u119 119) u128 128)⟩⟩,⟨⟨Z618,Z4460,Z618,Z618⟩,⟨Z1446,(R Z5447 u22 22),Z1446,Z1446⟩,⟨Z2427,Z6921,Z2427,Z2427⟩,Z3525⟩,⟨⟨Z771,Z4616,Z771,Z771⟩,⟨Z1640,Z5966,Z1640,Z1640⟩,⟨(R u116 Z2687 116),(R (R Z7116 u55 55) u119 119),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3854⟩,⟨⟨Z985,(R (R Z4765 u8 8) u72 72),Z985,Z985⟩,⟨(R u101 Z1898 101),(R (R Z6288 u55 55) u119 119),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2950 57),Z7299,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4088⟩⟩,⟨⟨⟨(R u65 Z443 65),(R Z4316 u22 22),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1330,Z5052,Z1330,Z1330⟩,⟨(R u108 Z2257 108),Z6774,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3280,(R (R Z7695 u55 55) u119 119),Z3280,Z3280⟩⟩,⟨⟨Z673,Z4510,Z673,Z673⟩,⟨Z1510,(R Z5485 u22 22),Z1510,Z1510⟩,⟨(R u108 Z2466 108),Z6950,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3595⟩,⟨⟨Z796,Z4654,Z796,Z796⟩,⟨(R Z1760 u66 66),Z6034,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R (R Z2748 u85 85) u119 119),(R (R Z7170 u55 55) u119 119),(R (R Z2748 u85 85) u119 119),(R (R Z2748 u85 85) u119 119)⟩,(R (R Z3974 u8 8) u72 72)⟩,⟨⟨(R u116 Z1033 116),(R (R Z4786 u8 8) u72 72),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1958,Z6362,Z1958,Z1958⟩,⟨Z2998,Z7365,Z2998,Z2998⟩,Z4128⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24431 ok24431)
