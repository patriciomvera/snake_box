import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s19258 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135006071473012788) (lf 57349) (lf 57349)) (node (lf 434227) (lf 9150593962542034059310) (lf 434227) (lf 434227)) (node (lf 140202833862863) (lf 103362683502652) (lf 140202833862863) (lf 140202833862863)) (lf 3490079)) (node (node (lf 7600842271574581174410) (lf 139654083993726) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 4094124059) (lf 81369229582356) (lf 4094124059) (lf 4094124059)) (lf 1974441) (lf 3359079)) (node (node (lf 1286173) (lf 8486511163792654336024) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 84667764260872) (lf 17114325167) (lf 17114325167)) (lf 1728691) (lf 139647641542782)) (node (node (lf 10773132748219717271556) (lf 9298167905236374257692) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8043744303020015894674) (lf 693635711039127572) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1139548161054703804) (lf 107213927809064))) (node (node (node (lf 1204363) (lf 1008911878976176192) (lf 1204363) (lf 1204363)) (node (lf 134702591025317) (lf 9150620990736868098106) (lf 134702591025317) (lf 134702591025317)) (node (lf 1585337444088922192) (lf 129749620490308) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3408183)) (node (node (lf 46731190542357) (lf 1134993977180651550) (lf 46731190542357) (lf 46731190542357)) (node (lf 33539064504349) (lf 98417297195044) (lf 33539064504349) (lf 33539064504349)) (lf 16846282987) (lf 3473779)) (node (node (lf 17044242358287) (lf 7084306414808068325404) (lf 17044242358287) (lf 17044242358287)) (node (lf 1459221259480481796) (lf 122052099473416) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16980549845) (lf 1116999920173121560)) (node (node (lf 6912548903) (lf 9150422816960100646942) (lf 6912548903) (lf 6912548903)) (node (lf 1761493) (lf 81369229738004) (lf 1761493) (lf 1761493)) (lf 70927023841377) (lf 131954482937896))) (node (node (node (lf 1105927) (lf 1117009268907638868) (lf 1105927) (lf 1105927)) (node (lf 1515687) (lf 1144046261780856928) (lf 1515687) (lf 1515687)) (node (lf 13134604257418382180388) (lf 122054381387856) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3260741)) (node (node (lf 5838675991) (lf 131953878761530) (lf 5838675991) (lf 5838675991)) (node (lf 106115557138605) (lf 135805658841156) (lf 106115557138605) (lf 106115557138605)) (lf 9298240007367613317292) (lf 3309953)) (node (node (lf 122608365592719) (lf 9150368772665060474908) (lf 122608365592719) (lf 122608365592719)) (node (lf 1794255) (lf 666610815545278478) (lf 1794255) (lf 1794255)) (lf 13872528070710259515448) (lf 1008913529384468508)) (node (node (lf 101166412513444) (lf 8486340035802906968104) (lf 101166412513444) (lf 101166412513444)) (node (lf 2039961) (lf 846761397710192666) (lf 2039961) (lf 2039961)) (lf 3514795) (lf 125355869429860))) (node (node (node (lf 1269899) (lf 1135030260728823904) (lf 1269899) (lf 1269899)) (node (lf 4362543129) (lf 7986610184) (lf 4362543129) (lf 4362543129)) (lf 16175128805) (lf 3424599)) (node (node (lf 12416393365) (lf 8412417942723020161048) (lf 12416393365) (lf 12416393365)) (node (lf 4362592315) (lf 130853897093200) (lf 4362592315) (lf 4362592315)) (lf 16175194349) (lf 107214867136570)) (node (node (lf 15100747921) (lf 9297996768450533867548) (lf 15100747921) (lf 15100747921)) (node (lf 7449731143) (lf 78070023749646) (lf 7449731143) (lf 7449731143)) (lf 16980598971) (lf 837756401438113822)) (node (node (lf 3154436111) (lf 1135002775152721966) (lf 3154436111) (lf 3154436111)) (node (lf 6107602973) (lf 90168543969316) (lf 6107602973) (lf 6107602973)) (lf 3326223) (lf 1026927929101942830)))) (node (node (node (node (lf 286739) (lf 1008908580441292858) (lf 286739) (lf 286739)) (node (lf 1482931) (lf 8486340042399976734772) (lf 1482931) (lf 1482931)) (node (lf 140202699579599) (lf 1071960072789737532) (lf 140202699579599) (lf 140202699579599)) (lf 3195179)) (node (node (lf 1812127763) (lf 1144052853146370172) (lf 1812127763) (lf 1812127763)) (node (lf 105016045559963) (lf 81372450807828) (lf 105016045559963) (lf 105016045559963)) (lf 7315742819) (lf 3178861)) (node (node (lf 237595) (lf 6420178592157042720796) (lf 237595) (lf 237595)) (node (lf 8657575997) (lf 90165322481672) (lf 8657575997) (lf 8657575997)) (lf 8121131109) (lf 878294296514854936)) (node (node (lf 99517413531813) (lf 9150620974244193681436) (lf 99517413531813) (lf 99517413531813)) (node (lf 5704818709) (lf 6936714443421567451156) (lf 5704818709) (lf 5704818709)) (lf 2089087) (lf 878300894658461736))) (node (node (node (lf 1597587) (lf 131954281373760) (lf 1597587) (lf 1597587)) (node (lf 134702859460757) (lf 9150593972437638709312) (lf 134702859460757) (lf 134702859460757)) (node (lf 6778806307) (lf 122052099571782) (lf 6778806307) (lf 6778806307)) (lf 3359035)) (node (node (lf 99516339626131) (lf 136350985748600) (lf 99516339626131) (lf 99516339626131)) (node (lf 68723839311925) (lf 103359462211635) (lf 68723839311925) (lf 68723839311925)) (lf 200119438647396) (lf 3408249)) (node (node (lf 10551960982613777399830) (lf 9150341751067296202780) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12027736546106338197510) (lf 122052099489800) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16443416757) (lf 878294296783290396)) (node (node (lf 11745419399) (lf 9150593953745941037086) (lf 11745419399) (lf 11745419399)) (node (lf 2040023) (lf 999880487445594132) (lf 2040023) (lf 2040023)) (lf 70927023611969) (lf 1144021519011135528))) (node (node (node (lf 4764803079) (lf 1144030866671910996) (lf 4764803079) (lf 4764803079)) (node (lf 1466535) (lf 1135043461646352504) (lf 1466535) (lf 1466535)) (node (lf 16443613413) (lf 1071978765695696990) (lf 16443613413) (lf 16443613413)) (lf 3211591)) (node (node (lf 10671546515) (lf 1008922874427998292) (lf 10671546515) (lf 10671546515)) (node (lf 139101174472877) (lf 122057803939910) (lf 139101174472877) (lf 139101174472877)) (lf 140203907735783) (lf 85771571781660)) (node (node (lf 12953313433) (lf 7084360458003596869660) (lf 12953313433) (lf 12953313433)) (node (lf 1925315) (lf 6936669404126758780942) (lf 1925315) (lf 1925315)) (lf 16712114361) (lf 131954482839580)) (node (node (lf 163834346455074) (lf 9298113868637915480104) (lf 163834346455074) (lf 163834346455074)) (node (lf 745555) (lf 999883785980379162) (lf 745555) (lf 745555)) (lf 3211529) (lf 16107724972))) (node (node (node (lf 17985404932) (lf 131956697292900) (lf 17985404932) (lf 17985404932)) (node (lf 8120639513) (lf 98415820718094) (lf 8120639513) (lf 8120639513)) (lf 16175128745) (lf 3277149)) (node (node (lf 32437673631771) (lf 6862900447727854010392) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341791) (lf 16576938064) (lf 4228341791) (lf 4228341791)) (lf 1007699) (lf 116561319952468)) (node (node (lf 1008893188419813520) (lf 9150449837458353291292) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 7449731087) (lf 999877188910628878) (lf 7449731087) (lf 7449731087)) (lf 16846250171) (lf 954870333990141982)) (node (node (lf 131404458745999) (lf 864793394579767354) (lf 131404458745999) (lf 131404458745999)) (node (lf 8389304349) (lf 1071946878650204196) (lf 8389304349) (lf 8389304349)) (lf 3408153) (lf 1135014320159031342)))) (node (node (node (node (lf 1138821) (lf 1116994971498381370) (lf 1138821) (lf 1138821)) (node (lf 1482805) (lf 1080987067951611956) (lf 1482805) (lf 1482805)) (node (lf 9371954918371161129118) (lf 1071960072789819452) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3211569)) (node (node (lf 10403094675) (lf 94568470151196) (lf 10403094675) (lf 10403094675)) (node (lf 1126004373065261234) (lf 98416626008090) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 8255299691) (lf 3309933)) (node (node (lf 4093878293) (lf 8264852999531353325596) (lf 4093878293) (lf 4093878293)) (node (lf 106115624304824) (lf 103358656905224) (lf 106115624304824) (lf 106115624304824)) (lf 8389566517) (lf 864774700667502616)) (node (node (lf 6641602578041397330052) (lf 9372080982320913285148) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1761367) (lf 8191093040436098662420) (lf 1761367) (lf 1761367)) (lf 140204578824415) (lf 954870334661230632))) (node (node (node (lf 2483101701) (lf 1135014321366990912) (lf 2483101701) (lf 2483101701)) (node (lf 9002839869819446395028) (lf 1135039060378615872) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 55531981545509) (lf 1062971565098647622) (lf 55531981545509) (lf 55531981545509)) (lf 3277117)) (node (node (lf 7822122132367603810436) (lf 131953073455150) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11658900734477227950108) (lf 999902477677985843) (lf 11658900734477227950108) (lf 11658900734477227950108)) (lf 132507057627309) (lf 3506553)) (node (node (lf 12819095707) (lf 1008900885000749084) (lf 12819095707) (lf 12819095707)) (node (lf 876635) (lf 122052099571720) (lf 876635) (lf 876635)) (lf 974951) (lf 878297595318222876)) (node (node (lf 1384489) (lf 1135001675372658728) (lf 1384489) (lf 1384489)) (node (lf 16711950549) (lf 999880489727410196) (lf 16711950549) (lf 16711950549)) (lf 70926620958785) (lf 107214867365946))) (node (node (node (lf 11208351879) (lf 1117010368419266646) (lf 11208351879) (lf 11208351879)) (node (lf 1368215) (lf 12013461572) (lf 1368215) (lf 1368215)) (lf 1099008066820260004) (lf 3342667)) (node (node (lf 1253401) (lf 1135030261064368224) (lf 1253401) (lf 1253401)) (node (lf 139100905971869) (lf 8590508083) (lf 139100905971869) (lf 139100905971869)) (lf 140203773452463) (lf 107212988088350)) (node (node (lf 15101075615) (lf 1080962877084827676) (lf 15101075615) (lf 15101075615)) (node (lf 8634058124478226382986) (lf 738668408778031118) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 8389615707) (lf 1144000076588236828)) (node (node (lf 12617883812) (lf 9298167911833444024360) (lf 12617883812) (lf 12617883812)) (node (lf 14967070931) (lf 1071941381092147226) (lf 14967070931) (lf 14967070931)) (lf 3195149) (lf 139649520590974))) (node (node (node (lf 1216014783430770703) (lf 1144039662764933220) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16711622837) (lf 1062947927880466446) (lf 16711622837) (lf 16711622837)) (lf 16712081637) (lf 3375457)) (node (node (lf 10404369013426366930962) (lf 6862999526919656341528) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12953575611) (lf 738671705165299720) (lf 12953575611) (lf 12953575611)) (lf 2056437) (lf 125357412974692)) (node (node (lf 1008911880117485712) (lf 8412670146501176623132) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 130856783569038) (lf 999877188910710798) (lf 130856783569038) (lf 130856783569038)) (lf 8658067573) (lf 1008913529518686238)) (node (node (lf 130854635823246) (lf 1144019870012129344) (lf 130854635823246) (lf 130854635823246)) (node (lf 1567320846086340636) (lf 1071946878650286116) (lf 1567320846086340636) (lf 1567320846086340636)) (lf 3522841) (lf 878307492533633076)))) (node (node (node (node (lf 1138823) (lf 954868683447631936) (lf 1138823) (lf 1138823)) (node (lf 93091568007182266614972436) (lf 8486511182484352008250) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6510338129) (lf 129749620408388) (lf 6510338129) (lf 6510338129)) (lf 3391797)) (node (node (lf 1220629) (lf 131951865495580) (lf 1220629) (lf 1220629)) (node (lf 1548349) (lf 846766893926080548) (lf 1548349) (lf 1548349)) (lf 16040960235) (lf 3342703)) (node (node (lf 103914386186389) (lf 9297870667660967264284) (lf 103914386186389) (lf 103914386186389)) (node (lf 1728707) (lf 1062952873400696840) (lf 1728707) (lf 1728707)) (lf 16980582645) (lf 1008913529116033048)) (node (node (lf 8412526040113556504708) (lf 8486313008707584557086) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14967038103) (lf 846758099175309332) (lf 14967038103) (lf 14967038103)) (lf 1148555360443678910) (lf 1026913083346157608))) (node (node (node (lf 565253) (lf 1026937276360065108) (lf 565253) (lf 565253)) (node (lf 319511) (lf 9372081002112122585152) (lf 319511) (lf 319511)) (node (lf 13134604257418382426180) (lf 129750962896966) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3547567)) (node (node (lf 7822230220957885309060) (lf 864790094165835828) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 139101174472891) (lf 16576544836) (lf 139101174472891) (lf 139101174472891)) (lf 9298240007368016167084) (lf 3416479)) (node (node (lf 12819095695) (lf 7822203199355556839452) (lf 12819095695) (lf 12819095695)) (node (lf 1794253) (lf 130850474541064) (lf 1794253) (lf 1794253)) (lf 2023655) (lf 878307490923020316)) (node (node (lf 2751766537) (lf 9371729708147047514152) (lf 2751766537) (lf 2751766537)) (node (lf 16711852185) (lf 738675006653104154) (lf 16711852185) (lf 16711852185)) (lf 3227907) (lf 116561320181844))) (node (node (node (lf 1188972292462395396) (lf 1035951072684589152) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 4362543157) (lf 16576446472) (lf 4362543157) (lf 4362543157)) (lf 13208400238163494748198) (lf 3293521)) (node (node (lf 1261038683667202056) (lf 6198808653873847435288) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 9298023808194401697948) (lf 122057803939920) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 8855513644349823500462) (lf 13087637648)) (node (node (lf 12953297041) (lf 8264979100320919928860) (lf 12953297041) (lf 12953297041)) (node (lf 6376005711) (lf 846754799835119630) (lf 6376005711) (lf 6376005711)) (lf 8255135803) (lf 94568604327966)) (node (node (lf 385063) (lf 1144046258022760488) (lf 385063) (lf 385063)) (node (lf 16846119067) (lf 90164651655204) (lf 16846119067) (lf 16846119067)) (lf 3326221) (lf 878304193596047406))) (node (node (node (lf 96217938911367) (lf 136355549110392) (lf 96217938911367) (lf 96217938911367)) (node (lf 16711622825) (lf 738671706172063764) (lf 16711622825) (lf 16711622825)) (lf 16711983273) (lf 3375461)) (node (node (lf 8043492070650799079562) (lf 9297969744653746339864) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325103) (lf 1062930883167813640) (lf 12819325103) (lf 12819325103)) (lf 2056439) (lf 136349106659448)) (node (node (lf 11208532131) (lf 8412724189696705167388) (lf 11208532131) (lf 11208532131)) (node (lf 184724396580942) (lf 8781650056275731136526) (lf 184724396580942) (lf 184724396580942)) (lf 8389500989) (lf 1116999920575774750)) (node (node (lf 20401471528) (lf 8486313017503677579310) (lf 20401471528) (lf 20401471528)) (node (lf 69825498701855) (lf 103358791188540) (lf 69825498701855) (lf 69825498701855)) (lf 3326235) (lf 1035935128759353396))))) (node (node (node (node (node (lf 286725) (lf 1135014320561684532) (lf 286725) (lf 286725)) (node (lf 483379) (lf 1135039059170656302) (lf 483379) (lf 483379)) (node (lf 140202833862815) (lf 103359462293564) (lf 140202833862815) (lf 140202833862815)) (lf 3227941)) (node (node (lf 7600842271574514024582) (lf 139654084452478) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4228341787) (lf 98416223453204) (lf 4228341787) (lf 4228341787)) (lf 2039977) (lf 3408231)) (node (node (lf 1946378261) (lf 9150593950447406153752) (lf 1946378261) (lf 1946378261)) (node (lf 17114325151) (lf 1062934181702746120) (lf 17114325151) (lf 17114325151)) (lf 9224480056518695862450) (lf 139651064135806)) (node (node (lf 10773348921001831055364) (lf 9371954881531346681884) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1744981) (lf 693635711844433940) (lf 1744981) (lf 1744981)) (lf 139105000128700) (lf 783718703467708456))) (node (node (node (lf 1335435) (lf 1008913531800387648) (lf 1335435) (lf 1335435)) (node (lf 134702591025301) (lf 9298194943326812946490) (lf 134702591025301) (lf 134702591025301)) (node (lf 1843423) (lf 130849266335812) (lf 1843423) (lf 1843423)) (lf 3424567)) (node (node (lf 46732801155093) (lf 105564660170816) (lf 46732801155093) (lf 46732801155093)) (node (lf 68723570860085) (lf 90167940087844) (lf 68723570860085) (lf 68723570860085)) (lf 1941613) (lf 3539315)) (node (node (lf 34636696870927) (lf 7822176177757792567324) (lf 34636696870927) (lf 34636696870927)) (node (lf 11953940565910645915652) (lf 129749620391944) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16980549813) (lf 1135014318682636312)) (node (node (lf 6912598055) (lf 9297996769550045495326) (lf 6912598055) (lf 6912598055)) (node (lf 14430150809) (lf 1062930883168223252) (lf 14430150809) (lf 14430150809)) (lf 70927023841345) (lf 1116999921246863400))) (node (node (node (lf 1006706695) (lf 1135023663659057236) (lf 1006706695) (lf 1006706695)) (node (lf 1515671) (lf 9298276029010826690656) (lf 1515671) (lf 1515671)) (node (lf 15906676963) (lf 1071986461069115472) (lf 15906676963) (lf 15906676963)) (lf 3293509)) (node (node (lf 2080563219) (lf 1135009370343440442) (lf 2080563219) (lf 2080563219)) (node (lf 106115557138589) (lf 5369282611) (lf 106115557138589) (lf 106115557138589)) (lf 1957999) (lf 16107266115)) (node (node (lf 8191210140077751713934) (lf 9297942725255005323292) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1925327) (lf 8707529813608332689422) (lf 1925327) (lf 1925327)) (lf 1693419988264583224) (lf 1026927927893983260)) (node (node (lf 7181131823) (lf 1080966176425066536) (lf 7181131823) (lf 7181131823)) (node (lf 1117015867253227672) (lf 8781496940485470027802) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 3547567) (lf 125357413204068))) (node (node (node (lf 17985404932) (lf 1135030264486920288) (lf 17985404932) (lf 17985404932)) (node (lf 8120705081) (lf 12013535240) (lf 8120705081) (lf 8120705081)) (lf 15504023721) (lf 3473751)) (node (node (lf 1253525) (lf 1080949682676662296) (lf 1253525) (lf 1253525)) (node (lf 4362592287) (lf 8590590003) (lf 4362592287) (lf 4362592287)) (lf 16175186156) (lf 105562781081664)) (node (node (lf 15101075609) (lf 9371783744745506291740) (lf 15101075609) (lf 15101075609)) (node (lf 5302181903) (lf 78070694838286) (lf 5302181903) (lf 5302181903)) (lf 17114816747) (lf 864777999202385950)) (node (node (lf 7449468943) (lf 837768498280611892) (lf 7449468943) (lf 7449468943)) (node (lf 8389402709) (lf 90165322760228) (lf 8389402709) (lf 8389402709)) (lf 3358995) (lf 131953073414190)))) (node (node (node (node (lf 548899) (lf 1008913531397734458) (lf 548899) (lf 548899)) (node (lf 1532083) (lf 9150422829054728552500) (lf 1532083) (lf 1532083)) (node (lf 140202699579551) (lf 103362683519036) (lf 140202699579551) (lf 140202699579551)) (lf 3309867)) (node (node (lf 5570256915) (lf 1144052856904466556) (lf 5570256915) (lf 5570256915)) (node (lf 138001394393243) (lf 81372451364884) (lf 138001394393243) (lf 138001394393243)) (lf 8255283307) (lf 3195245)) (node (node (lf 4093878299) (lf 6641539521041959993372) (lf 4093878299) (lf 4093878299)) (node (lf 11806492703664705601592) (lf 1062939679260966920) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 8121131093) (lf 107213927677976)) (node (node (lf 125906229469349) (lf 9298194926834138529820) (lf 125906229469349) (lf 125906229469349)) (node (lf 14295916693) (lf 738671707312914452) (lf 14295916693) (lf 14295916693)) (lf 70927023726687) (lf 878304193193394216))) (node (node (node (lf 1597603) (lf 131954483134528) (lf 1597603) (lf 1597603)) (node (lf 134702322458773) (lf 9298167925027583557696) (lf 134702322458773) (lf 134702322458773)) (node (lf 8634112179769926238370) (lf 129749620490310) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391803)) (node (node (lf 117110136316053) (lf 138550009004156) (lf 117110136316053) (lf 117110136316053)) (node (lf 68723839311901) (lf 103366106153020) (lf 68723839311901) (lf 68723839311901)) (lf 139104396091621) (lf 3424633)) (node (node (lf 10551960982613777367054) (lf 9297915703657241051164) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12027736550504384708614) (lf 129749620408328) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 9298276040562678857908) (lf 94568470110236)) (node (node (lf 15503581351) (lf 783720904437121064) (lf 15503581351) (lf 15503581351)) (node (lf 1761433) (lf 1062930883168305172) (lf 1761433) (lf 1761433)) (lf 70926889590881) (lf 107214062059566))) (node (node (node (lf 4764852231) (lf 1008923973604081750) (lf 4764852231) (lf 4764852231)) (node (lf 1564839) (lf 1144050660901109880) (lf 1564839) (lf 1564839)) (lf 15906676901) (lf 3227975)) (node (node (lf 10671546503) (lf 1135023663994601556) (lf 10671546503) (lf 10671546503)) (node (lf 139101174472861) (lf 129754385449030) (lf 139101174472861) (lf 139101174472861)) (lf 132507192058031) (lf 85771571191836)) (node (node (lf 15100797081) (lf 8264952078723155656732) (lf 15100797081) (lf 15100797081)) (node (lf 1925339) (lf 693632412638461966) (lf 1925339) (lf 1925339)) (lf 2039993) (lf 1116999920441557020)) (node (node (lf 163834346553390) (lf 8486511172588747358248) (lf 163834346553390) (lf 163834346553390)) (node (lf 1007707) (lf 84667764621338) (lf 1007707) (lf 1007707)) (lf 3227913) (lf 136352529481848))) (node (node (node (lf 1171471) (lf 131956697751652) (lf 1171471) (lf 1171471)) (node (lf 12953526453) (lf 78070694699022) (lf 12953526453) (lf 12953526453)) (lf 2040039) (lf 3293533)) (node (node (lf 50031738724379) (lf 8264852997332330070040) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341883) (lf 78069889089544) (lf 8523341883) (lf 8523341883)) (lf 811091) (lf 117660831580246)) (node (node (lf 1008911880251736216) (lf 9298023790048298139676) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 16040845519) (lf 1062927584633339918) (lf 16040845519) (lf 16040845519)) (lf 16846119099) (lf 963857191004717086)) (node (node (lf 104465350049934) (lf 1135009372222488634) (lf 104465350049934) (lf 104465350049934)) (node (lf 1567320846489043028) (lf 90168543985700) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 3424537) (lf 1144021519413788718)))) (node (node (node (node (lf 1204357) (lf 1116999922454822970) (lf 1204357) (lf 1204357)) (node (lf 33538661720085) (lf 9150620987438333214772) (lf 33538661720085) (lf 33538661720085)) (node (lf 9371954918370892693662) (lf 103362683600956) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3244337)) (node (node (lf 14161191059) (lf 837755302262030364) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150620029082) (lf 84667764465690) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 909419) (lf 3211631)) (node (node (lf 499741) (lf 8412426952121298173980) (lf 499741) (lf 499741)) (node (lf 1597507) (lf 103358791122952) (lf 1597507) (lf 1597507)) (lf 7852564565) (lf 878307490654584856)) (node (node (lf 8412526040113757855906) (lf 1080956280149180446) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12618104422856248672278) (lf 8707601874500905631764) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 140204578693311) (lf 963877533915988008))) (node (node (node (lf 4630585349) (lf 1144019867797536832) (lf 4630585349) (lf 4630585349)) (node (lf 9002857884217955877012) (lf 1144046259633373248) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64328745918533) (lf 1071978764487606342) (lf 64328745918533) (lf 64328745918533)) (lf 3309885)) (node (node (lf 7822230220957885309074) (lf 1116988374764159022) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11658900736126696718364) (lf 12013060164) (lf 11658900736126696718364) (lf 11658900736126696718364)) (lf 139104127590573) (lf 3539321)) (node (node (lf 14966579355) (lf 131952939335708) (lf 14966579355) (lf 14966579355)) (node (lf 1486246157188972610) (lf 129749620490248) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 974935) (lf 878300893853155356)) (node (node (lf 2751782949) (lf 6641611585233067819048) (lf 2751782949) (lf 2751782949)) (node (lf 15101239449) (lf 6936714446720102334490) (lf 15101239449) (lf 15101239449)) (lf 14167680482238421270592) (lf 105564660129856))) (node (node (node (lf 91269532598407) (lf 1135024766928781398) (lf 91269532598407) (lf 91269532598407)) (node (lf 2023591) (lf 84665818103816) (lf 2023591) (lf 2023591)) (lf 1892455) (lf 3178833)) (node (node (lf 1261021641035644936) (lf 136355549151352) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 139100905906333) (lf 12013535302) (lf 139100905906333) (lf 139100905906333)) (lf 131407143362735) (lf 107213659177000)) (node (node (lf 10537345169) (lf 9150395794262824747036) (lf 10537345169) (lf 10537345169)) (node (lf 1933517) (lf 738668409583337486) (lf 1933517) (lf 1933517)) (lf 8389615675) (lf 1144021518205829148)) (node (node (lf 15839109284) (lf 9371954888128416448552) (lf 15839109284) (lf 15839109284)) (node (lf 16846151899) (lf 84670985928730) (lf 16846151899) (lf 16846151899)) (lf 3244301) (lf 139651064365182))) (node (node (node (lf 96216999387271) (lf 1117019164512288870) (lf 96216999387271) (lf 96216999387271)) (node (lf 12953526441) (lf 693635709898276884) (lf 12953526441) (lf 12953526441)) (lf 1974501) (lf 3440993)) (node (node (lf 10404369013426501148690) (lf 8264952076524132401176) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12953575599) (lf 81368424022024) (lf 12953575599) (lf 12953575599)) (lf 2007267) (lf 126456924602470)) (node (node (lf 1335331) (lf 1080980469271134236) (lf 1335331) (lf 1335331)) (node (lf 184724396580942) (lf 1062927584633421838) (lf 184724396580942) (lf 184724396580942)) (lf 8658067565) (lf 1026907585788018718)) (node (node (lf 1071961176664227982) (lf 1135043457082949752) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1826911) (lf 90168544067620) (lf 1826911) (lf 1826911)) (lf 3162395) (lf 954870335466537012)))) (node (node (node (node (lf 1204359) (lf 954870336271843392) (lf 1204359) (lf 1204359)) (node (lf 103916265447589) (lf 1080987068354265146) (lf 103916265447589) (lf 103916265447589)) (node (lf 8657838175) (lf 130849266253892) (lf 8657838175) (lf 8657838175)) (lf 3473717)) (node (node (lf 29138736029715) (lf 1116978479159509020) (lf 29138736029715) (lf 29138736029715)) (node (lf 35738222026805) (lf 98417297096740) (lf 35738222026805) (lf 35738222026805)) (lf 15906726115) (lf 3482023)) (node (node (lf 12684861589) (lf 774711505353768988) (lf 12684861589) (lf 12684861589)) (node (lf 1859779) (lf 103362683437064) (lf 1859779) (lf 1859779)) (lf 16712114389) (lf 1035935126880305176)) (node (node (lf 8412526040113757855876) (lf 9297969747952281223198) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 122609976631447) (lf 81368558632980) (lf 122609976631447) (lf 122609976631447)) (lf 1148555360443547838) (lf 1035920282600914984))) (node (node (node (lf 4630683653) (lf 1035944475614822484) (lf 4630683653) (lf 4630683653)) (node (lf 93696104730989123072213014) (lf 9150621006130030886998) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 13134604257418382426148) (lf 130850474541126) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3178821)) (node (node (lf 1237015) (lf 131953476108340) (lf 1237015) (lf 1237015)) (node (lf 139100906021045) (lf 122057803939908) (lf 139100906021045) (lf 139100906021045)) (lf 8855504637150434525356) (lf 3359103)) (node (node (lf 14966579343) (lf 7895990175650529263644) (lf 14966579343) (lf 14966579343)) (node (lf 1925325) (lf 5682263785514463297550) (lf 1925325) (lf 1925325)) (lf 2023639) (lf 954870333855924252)) (node (node (lf 3825541129) (lf 8486313014205142695976) (lf 3825541129) (lf 3825541129)) (node (lf 2040033) (lf 8707601877799440515098) (lf 2040033) (lf 2040033)) (lf 3252619) (lf 117660831809622))) (node (node (node (lf 1188972293469052934) (lf 131956428857440) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 3825639449) (lf 12013060104) (lf 3825639449) (lf 3825639449)) (lf 16040911075) (lf 3342673)) (node (node (lf 10268893333) (lf 6641530511643681980440) (lf 10268893333) (lf 10268893333)) (node (lf 9298023808194401632412) (lf 129749620490291) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 9372026984762365821102) (lf 107214061830190)) (node (node (lf 15100780689) (lf 8412553052910864777244) (lf 15100780689) (lf 15100780689)) (node (lf 7449747535) (lf 846754799969337358) (lf 7449747535) (lf 7449747535)) (lf 17114833147) (lf 107213927727134)) (node (node (lf 516143) (lf 9298275998224501112872) (lf 516143) (lf 516143)) (node (lf 1126021967331868826) (lf 90165322743844) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3162383) (lf 878307492130979886))) (node (node (node (lf 6420178585566483398790) (lf 136355549569144) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9150449853405299277976) (lf 846758097833058324) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1876137) (lf 3391845)) (node (node (lf 8043618172539944263818) (lf 8264979098121896673304) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325087) (lf 81372450553864) (lf 12819325087) (lf 12819325087)) (lf 2056419) (lf 136352529252472)) (node (node (lf 15235063971) (lf 8486511165991677591580) (lf 15235063971) (lf 15235063971)) (node (lf 22549364817) (lf 1071934785230585870) (lf 22549364817) (lf 22549364817)) (lf 139105067180221) (lf 1135014319085289502)) (node (node (lf 20401618990) (lf 9297969756748374245422) (lf 20401618990) (lf 20401618990)) (node (lf 69825364418591) (lf 103359462277180) (lf 69825364418591) (lf 69825364418591)) (lf 3359007) (lf 131953476067380))))) (node (node (node (node (node (lf 155655) (lf 1144021519816441908) (lf 155655) (lf 155655)) (node (lf 417827) (lf 9298276001523035996206) (lf 417827) (lf 417827)) (node (lf 140202699612375) (lf 999902477678067772) (lf 140202699612375) (lf 140202699612375)) (lf 3309861)) (node (node (lf 1187982) (lf 1135043458626453624) (lf 1187982) (lf 1187982)) (node (lf 8254873627) (lf 81371847065620) (lf 8254873627) (lf 8254873627)) (lf 1117024664420122792) (lf 3457383)) (node (node (lf 1946378261) (lf 9150620972045170425880) (lf 1946378261) (lf 1946378261)) (node (lf 1581121) (lf 90164517175304) (lf 1581121) (lf 1581121)) (lf 2007157) (lf 878287699444989976)) (node (node (lf 10773348927598900822020) (lf 9150611967044938924060) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5704933445) (lf 8191048004439824875540) (lf 5704933445) (lf 5704933445)) (lf 139105000063164) (lf 878297596123529256))) (node (node (node (lf 1597579) (lf 1026927930309902400) (lf 1597579) (lf 1597579)) (node (lf 103915996881045) (lf 9298276008120105762874) (lf 103915996881045) (lf 103915996881045)) (node (lf 6913040483) (lf 8590590020) (lf 6913040483) (lf 6913040483)) (lf 3473719)) (node (node (lf 46732801187861) (lf 123156846215264) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723570860061) (lf 103366106054716) (lf 68723570860061) (lf 68723570860061)) (lf 200118431989860) (lf 3252619)) (node (node (lf 52228882915343) (lf 8264898035527627112476) (lf 52228882915343) (lf 52228882915343)) (node (lf 12027736550504854511682) (lf 8590491656) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16443547861) (lf 1144021517937393688)) (node (node (lf 11745435815) (lf 8265105202209998159902) (lf 11745435815) (lf 11745435815)) (node (lf 1843415) (lf 1071938082557181972) (lf 1843415) (lf 1843415)) (lf 70927023808609) (lf 1134999474403246120))) (node (node (node (lf 1543577607) (lf 1135023667417153620) (lf 1543577607) (lf 1543577607)) (node (lf 2023609) (lf 9372063005305799114848) (lf 2023609) (lf 2023609)) (node (lf 15369789605) (lf 129750962896976) (lf 15369789605) (lf 15369789605)) (lf 3342661)) (node (node (lf 2080563207) (lf 131954281414720) (lf 2080563207) (lf 2080563207)) (node (lf 139101174472885) (lf 12013142086) (lf 139101174472885) (lf 139101174472885)) (lf 69826438291503) (lf 83572548526104)) (node (node (lf 10671595665) (lf 9371729701549977747484) (lf 10671595665) (lf 10671595665)) (node (lf 1695883) (lf 666610818766503950) (lf 1695883) (lf 1695883)) (lf 1693423836756623416) (lf 1035935127148740636)) (node (node (lf 7181131811) (lf 1080969474959999016) (lf 7181131811) (lf 7181131811)) (node (lf 1794139) (lf 84667093516314) (lf 1794139) (lf 1794139)) (lf 3383707) (lf 126456924831846))) (node (node (node (lf 2195460) (lf 1144037459983581280) (lf 2195460) (lf 2195460)) (node (lf 3825541145) (lf 666610813599121422) (lf 3825541145) (lf 3825541145)) (lf 16712081639) (lf 3539287)) (node (node (lf 12416393365) (lf 9150287705672744402968) (lf 12416393365) (lf 12416393365)) (node (lf 8523358271) (lf 12013535312) (lf 8523358271) (lf 8523358271)) (lf 958563) (lf 107215269789760)) (node (node (lf 15101075601) (lf 7896071240443822080028) (lf 15101075601) (lf 15101075601)) (node (lf 7449862223) (lf 1071934784022282254) (lf 7449862223) (lf 7449862223)) (lf 17114816731) (lf 878307491057238046)) (node (node (lf 7449468943) (lf 864790096044884020) (lf 7449468943) (lf 7449468943)) (node (lf 6510256157) (lf 999889283538534436) (lf 6510256157) (lf 6510256157)) (lf 3227925) (lf 131954482987054)))) (node (node (node (node (lf 9518817198302440767492) (lf 131953878720570) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1466531) (lf 9297996781644673400884) (lf 1466531) (lf 1466531)) (node (lf 8265145767599913156766) (lf 999902477678149692) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3326251)) (node (node (lf 82814444134824463330082835) (lf 711654512695427100) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 138001528610971) (lf 738675004706947098) (lf 138001528610971) (lf 138001528610971)) (lf 893035) (lf 3244397)) (node (node (lf 4093878293) (lf 6862900449926877265948) (lf 4093878293) (lf 4093878293)) (node (lf 12953575613) (lf 1071946878649925640) (lf 12953575613) (lf 12953575613)) (lf 8121131061) (lf 783709907374686232)) (node (node (lf 99517413499013) (lf 9298275991627431346204) (lf 99517413499013) (lf 99517413499013)) (node (lf 16443416725) (lf 738671707447132180) (lf 16443416725) (lf 16443416725)) (lf 115457138711704186634747966) (lf 878307491728326696))) (node (node (node (lf 7158066364012550996100) (lf 1116999922857476160) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9002857885867424759972) (lf 9371954901322555981888) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1876069) (lf 130849266335814) (lf 1876069) (lf 1876069)) (lf 3440955)) (node (node (lf 99516339626117) (lf 139649520631934) (lf 99516339626117) (lf 99516339626117)) (node (lf 68723570810909) (lf 103362079621180) (lf 68723570810909) (lf 68723570810909)) (lf 132507057823917) (lf 3449251)) (node (node (lf 10671579287) (lf 9371702679952213475356) (lf 10671579287) (lf 10671579287)) (node (lf 745551) (lf 130849266253832) (lf 745551) (lf 745551)) (lf 991351) (lf 107213927710748)) (node (node (lf 15503515783) (lf 1008900885806055464) (lf 15503515783) (lf 15503515783)) (node (lf 16711868569) (lf 1071938082557263892) (lf 16711868569) (lf 16711868569)) (lf 70926889590849) (lf 98967590363188))) (node (node (node (lf 4764917767) (lf 1008923977362178134) (lf 4764917767) (lf 4764917767)) (node (lf 1564823) (lf 1144052859924365436) (lf 1564823) (lf 1564823)) (lf 16443547813) (lf 3162443)) (node (node (lf 14429708439) (lf 1135024763506229334) (lf 14429708439) (lf 14429708439)) (node (lf 103915996946589) (lf 135805524607046) (lf 103915996946589) (lf 103915996946589)) (lf 140203907735759) (lf 107212853870620)) (node (node (lf 12953313425) (lf 8412526031313100505116) (lf 12953313425) (lf 12953313425)) (node (lf 1794187) (lf 693632413309550606) (lf 1794187) (lf 1794187)) (lf 2056315) (lf 1134992877333479452)) (node (node (lf 163834346553378) (lf 1080987067146305576) (lf 163834346553378) (lf 163834346553378)) (node (lf 745499) (lf 999883785980477466) (lf 745499) (lf 745499)) (lf 3326217) (lf 138550008963196))) (node (node (node (lf 1216014782356905990) (lf 1117018065000661092) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 12416622761) (lf 98415820800014) (lf 12416622761) (lf 12416622761)) (lf 16711999657) (lf 3342685)) (node (node (lf 10404368998033204142098) (lf 9297870665461944008728) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4228243487) (lf 78070023307272) (lf 4228243487) (lf 4228243487)) (lf 111830139851395718072385586) (lf 123154967126112)) (node (node (lf 1008911880251736208) (lf 9371810766343270563868) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 14966972559) (lf 1071934784022298638) (lf 14966972559) (lf 14966972559)) (lf 9372081034554964132026) (lf 963877533244899358)) (node (node (lf 130854635823270) (lf 1116998272247857216) (lf 130854635823270) (lf 130854635823270)) (node (lf 1567305452923551772) (lf 999889283538616356) (lf 1567305452923551772) (lf 1567305452923551772)) (lf 3473689) (lf 837768496066019380)))) (node (node (node (node (lf 1335429) (lf 1135014320964337722) (lf 1335429) (lf 1335429)) (node (lf 93091568025198314593337380) (lf 9298276004821570879540) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9371950412022486253726) (lf 5369282628) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3309873)) (node (node (lf 10403111059) (lf 954848892573876252) (lf 10403111059) (lf 10403111059)) (node (lf 1126003273486450842) (lf 98416626106394) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 876643) (lf 3285391)) (node (node (lf 10537361557) (lf 1080950782456741916) (lf 10537361557) (lf 10537361557)) (node (lf 565315) (lf 103359462211592) (lf 565315) (lf 565315)) (lf 7852564533) (lf 954870333587488792)) (node (node (lf 8412490009117514285188) (lf 6862999530218191224862) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14967038163) (lf 846758098370002964) (lf 14967038163) (lf 14967038163)) (lf 140203773386943) (lf 1008898684836642856))) (node (node (node (lf 172037) (lf 1144021520621748288) (lf 172037) (lf 172037)) (node (lf 466967) (lf 9298276011418640646208) (lf 466967) (lf 466967)) (node (lf 59930162274341) (lf 122054381387846) (lf 59930162274341) (lf 59930162274341)) (lf 3350935)) (node (node (lf 7822230218758660702340) (lf 1144009972528431150) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115557187765) (lf 16576462916) (lf 106115557187765) (lf 106115557187765)) (lf 139104127393965) (lf 3187075)) (node (node (lf 10671546511) (lf 1135001674567352348) (lf 10671546511) (lf 10671546511)) (node (lf 1695949) (lf 130849266335752) (lf 1695949) (lf 1695949)) (lf 2040055) (lf 878304192388087836)) (node (node (lf 2751782921) (lf 7084333443002902364200) (lf 2751782921) (lf 2751782921)) (node (lf 2040021) (lf 738675005847797786) (lf 2040021) (lf 2040021)) (lf 3162371) (lf 107215270019136))) (node (node (node (lf 9740061028098481635332) (lf 1144031966183538774) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 9076653869361316282518) (lf 98417296834568) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 61029808365639) (lf 3211601)) (node (node (lf 1261038683667218452) (lf 138554572406908) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 7084401006900703232156) (lf 8590909510) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 9372026984762366017742) (lf 11543904395)) (node (node (lf 12953297049) (lf 9297969746852769595420) (lf 12953297049) (lf 12953297049)) (node (lf 1695823) (lf 8191093037137563779086) (lf 1695823) (lf 1695823)) (lf 8523833403) (lf 756691608145297438)) (node (node (lf 15839232173) (lf 1117024660258488360) (lf 15839232173) (lf 15839232173)) (node (lf 14967070875) (lf 846766894463025188) (lf 14967070875) (lf 14967070875)) (lf 3260685) (lf 810743599766863918))) (node (node (node (lf 96217938927759) (lf 1135033563021803622) (lf 96217938927759) (lf 96217938927759)) (node (lf 12953526425) (lf 806229005626982420) (lf 12953526425) (lf 12953526425)) (lf 16175112361) (lf 3490145)) (node (node (lf 102815008792731) (lf 8486313005409049673752) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953575583) (lf 81368558239752) (lf 12953575583) (lf 12953575583)) (lf 2007251) (lf 16107307147)) (node (node (lf 303139) (lf 9150539909450900865052) (lf 303139) (lf 303139)) (node (lf 184724396580942) (lf 1071934784022380558) (lf 184724396580942) (lf 184724396580942)) (lf 70926889492541) (lf 131951999672350)) (node (node (lf 4362461225) (lf 1144050656337707128) (lf 4362461225) (lf 4362461225)) (node (lf 69825498701911) (lf 8781650068370359042084) (lf 69825498701911) (lf 69825498701911)) (lf 3195163) (lf 1008905281906409524)))) (node (node (node (node (lf 1335431) (lf 963875882702389312) (lf 1335431) (lf 1335431)) (node (lf 103916265447573) (lf 9150593969139103825978) (lf 103916265447573) (lf 103916265447573)) (node (lf 70925010329681) (lf 8590508100) (lf 70925010329681) (lf 70925010329681)) (lf 3522869)) (node (node (lf 46730922074131) (lf 1134992877669023772) (lf 46730922074131) (lf 46730922074131)) (node (lf 35738222026781) (lf 135800692441124) (lf 35738222026781) (lf 35738222026781)) (lf 16846266603) (lf 3359091)) (node (node (lf 103364630364308) (lf 6420223628153316507676) (lf 103364630364308) (lf 103364630364308)) (node (lf 1459221260487139394) (lf 4698177544) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 16712114357) (lf 131951597019160)) (node (node (lf 1368103) (lf 8264979101420431556638) (lf 1368103) (lf 1368103)) (node (lf 1108007568553951382) (lf 81369229721620) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1148553160883421374) (lf 1035935127954047016))) (node (node (node (lf 4630814725) (lf 131955623551060) (lf 4630814725) (lf 4630814725)) (node (lf 1515699) (lf 1117024664016584800) (lf 1515699) (lf 1515699)) (node (lf 13134568224772871192612) (lf 1062971565098647632) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3195205)) (node (node (lf 1677910035) (lf 1135006071808557108) (lf 1677910035) (lf 1677910035)) (node (lf 139100906021037) (lf 129754385449028) (lf 139100906021037) (lf 139100906021037)) (lf 9298240007368015970476) (lf 3383707)) (node (node (lf 122606218076303) (lf 8264925057125391384604) (lf 122606218076303) (lf 122606218076303)) (node (lf 1679499) (lf 6051198666989325418510) (lf 1679499) (lf 1679499)) (lf 2039929) (lf 963877533110681628)) (node (node (lf 11342766245) (lf 1080962877890134056) (lf 11342766245) (lf 11342766245)) (node (lf 1843353) (lf 846761396904886298) (lf 1843353) (lf 1843353)) (lf 3318163) (lf 123156846174304))) (node (node (node (lf 1188972293469052932) (lf 131956429316192) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 8120639541) (lf 16576462856) (lf 8120639541) (lf 8120639541)) (lf 16040911015) (lf 3359063)) (node (node (lf 10268893333) (lf 6862891440528599253016) (lf 10268893333) (lf 10268893333)) (node (lf 9298010295745849426076) (lf 129750358917200) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 9372026984762097385646) (lf 98965711314996)) (node (node (lf 15101075613) (lf 8486340029205837201436) (lf 15101075613) (lf 15101075613)) (node (lf 5436465167) (lf 846754800640425998) (lf 5436465167) (lf 5436465167)) (lf 16980599019) (lf 810734803673841694)) (node (node (lf 385039) (lf 9372062974519473537064) (lf 385039) (lf 385039)) (node (lf 6510305365) (lf 999889283538518052) (lf 6510305365) (lf 6510305365)) (lf 3211535) (lf 1008901983371526190))) (node (node (node (lf 7600770206283894702214) (lf 138554572365948) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1531963) (lf 98416223354900) (lf 1531963) (lf 1531963)) (lf 2040049) (lf 3457381)) (node (node (lf 8043618171440365453450) (lf 8486340027006813945880) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17114325179) (lf 84666958954504) (lf 17114325179) (lf 17114325179)) (lf 2056403) (lf 138548129915004)) (node (node (lf 1351717) (lf 1080987066340999196) (lf 1351717) (lf 1351717)) (node (lf 5839167571) (lf 6051225691885624573972) (lf 5839167571) (lf 5839167571)) (lf 139104664527037) (lf 1144021518340046878)) (node (node (lf 20401618984) (lf 9150422825756193669166) (lf 20401618984) (lf 20401618984)) (node (lf 140202833862875) (lf 999902477678051388) (lf 140202833862875) (lf 140202833862875)) (lf 3408159) (lf 131954483036212))))) (node (node (node (node (node (lf 286727) (lf 878307492936286266) (lf 286727) (lf 286727)) (node (lf 417811) (lf 8264979113515059462196) (lf 417811) (lf 417811)) (node (lf 140202699612319) (lf 1062952873400778812) (lf 140202699612319) (lf 140202699612319)) (lf 3162411)) (node (node (lf 1812111379) (lf 1144050657881211000) (lf 1812111379) (lf 1812111379)) (node (lf 94905178124558541550665754) (lf 1071938082557026324) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7449976939) (lf 3539303)) (node (node (lf 4093878299) (lf 9298194924635115274264) (lf 4093878299) (lf 4093878299)) (node (lf 4362592317) (lf 90164651393032) (lf 4362592317) (lf 4362592317)) (lf 8389599349) (lf 756688309610414104)) (node (node (lf 99517413499043) (lf 9371972895929856196636) (lf 99517413499043) (lf 99517413499043)) (node (lf 7852433477) (lf 8707556838504631844884) (lf 7852433477) (lf 7852433477)) (lf 139104597409980) (lf 810740301231980584))) (node (node (node (lf 1335443) (lf 1035935129564659776) (lf 1335443) (lf 1335443)) (node (lf 134702859460773) (lf 1080987068756918336) (lf 134702859460773) (lf 134702859460773)) (node (lf 7181475939) (lf 1071978764487606340) (lf 7181475939) (lf 7181475939)) (lf 3522871)) (node (node (lf 83418980840616371454885892) (lf 16107536528) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35738221977629) (lf 135802303053884) (lf 35738221977629) (lf 35738221977629)) (lf 200119438647402) (lf 3375481)) (node (node (lf 52228882882575) (lf 1080956280014962716) (lf 52228882882575) (lf 52228882882575)) (node (lf 12027664488512300269574) (lf 5369282568) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16443547829) (lf 878288799225069596)) (node (node (lf 11745419427) (lf 8486511167091189219358) (lf 11745419427) (lf 11745419427)) (node (lf 16711950551) (lf 81372450963476) (lf 16711950551) (lf 16711950551)) (lf 70927023808577) (lf 1135014319756378152))) (node (node (node (lf 2617319431) (lf 1144030862913814612) (lf 2617319431) (lf 2617319431)) (node (lf 1564851) (lf 9372081019704308629600) (lf 1564851) (lf 1564851)) (node (lf 130307497681061) (lf 130850474541136) (lf 130307497681061) (lf 130307497681061)) (lf 3162439)) (node (node (lf 5838725143) (lf 1135012668878323776) (lf 5838725143) (lf 5838725143)) (node (lf 106115557073053) (lf 7986610246) (lf 106115557073053) (lf 106115557073053)) (lf 13503584176538449985582) (lf 107212585435160)) (node (node (lf 15100797085) (lf 6862999529118679597084) (lf 15100797085) (lf 15100797085)) (node (lf 1794243) (lf 6051225688587089690638) (lf 1794243) (lf 1794243)) (lf 2040053) (lf 131951865454620)) (node (node (lf 163831125229602) (lf 8265096200508301541416) (lf 163831125229602) (lf 163831125229602)) (node (lf 778331) (lf 84667764604954) (lf 778331) (lf 778331)) (lf 3178761) (lf 16107536523))) (node (node (node (lf 2195484) (lf 1144037463741677664) (lf 2195484) (lf 2195484)) (node (lf 8120639529) (lf 693632411363393550) (lf 8120639529) (lf 8120639529)) (lf 1974503) (lf 3195229)) (node (node (lf 1515673) (lf 9297861658262689251352) (lf 1515673) (lf 1515673)) (node (lf 4228341807) (lf 8590909520) (lf 4228341807) (lf 4228341807)) (lf 958547) (lf 116557897359444)) (node (node (lf 864778000343957648) (lf 1080969474154692636) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 6375989263) (lf 78070694854670) (lf 6375989263) (lf 6375989263)) (lf 17114816699) (lf 954849991749959710)) (node (node (lf 131403384938639) (lf 1135006073687605300) (lf 131403384938639) (lf 131403384938639)) (node (lf 8389402653) (lf 1062939679261245476) (lf 8389402653) (lf 8389402653)) (lf 3375385) (lf 1116999921649516590)))) (node (node (node (node (lf 1106053) (lf 131954483085370) (lf 1106053) (lf 1106053)) (node (lf 1466515) (lf 9298023803242437673012) (lf 1466515) (lf 1466515)) (node (lf 9371954918371161194654) (lf 1062952873400860732) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3178801)) (node (node (lf 10134659219) (lf 756690508969213980) (lf 10134659219) (lf 10134659219)) (node (lf 855787295844221082) (lf 846761396367941658) (lf 855787295844221082) (lf 855787295844221082)) (lf 7449960547) (lf 3260781)) (node (node (lf 237589) (lf 7084261378811794538524) (lf 237589) (lf 237589)) (node (lf 12953559225) (lf 90168543707144) (lf 12953559225) (lf 12953559225)) (lf 8389566549) (lf 878300893584719896)) (node (node (lf 125906229502117) (lf 9372062967922403770396) (lf 125906229502117) (lf 125906229502117)) (node (lf 134154714497172) (lf 738671708118220820) (lf 134154714497172) (lf 134154714497172)) (lf 115457138711704186634616894) (lf 954855489308098600))) (node (node (node (lf 73733) (lf 1135012668542779456) (lf 73733) (lf 73733)) (node (lf 9002857885867424759956) (lf 1117024661869101120) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 59930162520133) (lf 8590590022) (lf 59930162520133) (lf 59930162520133)) (lf 3506491)) (node (node (lf 6641530511650192507012) (lf 1008901983707070510) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11658900736126696767516) (lf 135802303152188) (lf 11658900736126696767516) (lf 11658900736126696767516)) (lf 139104396091565) (lf 3473785)) (node (node (lf 10671579279) (lf 954857689472204828) (lf 10671579279) (lf 10671579279)) (node (lf 876623) (lf 8590508040) (lf 876623) (lf 876623)) (lf 1040503) (lf 783712106397941788)) (node (node (lf 8486285992611741450374) (lf 1116987276863143976) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1843413) (lf 81372451045396) (lf 1843413) (lf 1843413)) (lf 70926889394241) (lf 107214464712756))) (node (node (node (lf 10134610055) (lf 131955758227542) (lf 10134610055) (lf 10134610055)) (node (lf 2023615) (lf 9372081032898448162936) (lf 2023615) (lf 2023615)) (lf 134706081079461) (lf 3195211)) (node (node (lf 7895918115861830975622) (lf 131956428898400) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 139100905971885) (lf 135805658841158) (lf 139100905971885) (lf 139100905971885)) (lf 140203907735727) (lf 86871083409438)) (node (node (lf 15100797073) (lf 8486313007608072929308) (lf 15100797073) (lf 15100797073)) (node (lf 1925259) (lf 8707556835206096961550) (lf 1925259) (lf 1925259)) (lf 8523849851) (lf 1135014318951071772)) (node (node (lf 130304812884133) (lf 9150593959243499175976) (lf 130304812884133) (lf 130304812884133)) (node (lf 6376087579) (lf 1062934181703188506) (lf 6376087579) (lf 6376087579)) (lf 3178765) (lf 138551552737404))) (node (node (node (lf 1216014783430647814) (lf 1135032463510175844) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 12416622745) (lf 999877188910473230) (lf 12416622745) (lf 12416622745)) (lf 1892521) (lf 3318163)) (node (node (lf 10404369013426501156891) (lf 1080956279746527256) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8523341855) (lf 78070694395912) (lf 8523341855) (lf 8523341855)) (lf 2023669) (lf 123158389719136)) (node (node (lf 1008911880251703440) (lf 8265096193911231774748) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 16040714383) (lf 78073916080142) (lf 16040714383) (lf 16040714383)) (lf 2072701) (lf 1008893187278503966)) (node (node (lf 130853629116558) (lf 1135012670757371968) (lf 130853629116558) (lf 130853629116558)) (node (lf 1567320846489042972) (lf 1062939679261327396) (lf 1567320846489042972) (lf 1567320846489042972)) (lf 3490073) (lf 878304193998700596)))) (node (node (node (node (lf 1597573) (lf 1144021520219095098) (lf 1597573) (lf 1597573)) (node (lf 93091568025198314593337364) (lf 1080969476167958586) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1843297) (lf 122052099489860) (lf 1843297) (lf 1843297)) (lf 3375413)) (node (node (lf 14161207443) (lf 1008892088102420508) (lf 14161207443) (lf 14161207443)) (node (lf 1126004372998078618) (lf 84670985691162) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1007723) (lf 3309935)) (node (node (lf 12684861595) (lf 9150296715071022415900) (lf 12684861595) (lf 12684861595)) (node (lf 581699) (lf 999902477677985800) (lf 581699) (lf 581699)) (lf 7852433461) (lf 1008889888743620632)) (node (node (lf 8412526037914533249156) (lf 8264952079822667284510) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14430134423) (lf 846758098504220692) (lf 14430134423) (lf 14430134423)) (lf 1148555360443678942) (lf 1008913530189774888))) (node (node (node (lf 303109) (lf 1008922877850550356) (lf 303109) (lf 303109)) (node (lf 516119) (lf 9372062987713613070400) (lf 516119) (lf 516119)) (node (lf 64328208785445) (lf 1071986461069115462) (lf 64328208785445) (lf 64328208785445)) (lf 3522881)) (node (node (lf 7822230220957683957892) (lf 837768496401563700) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115557187757) (lf 12013142084) (lf 106115557187757) (lf 106115557187757)) (lf 9298240007368016167116) (lf 3219847)) (node (node (lf 14966579351) (lf 6862972507520915324956) (lf 14966579351) (lf 14966579351)) (node (lf 1679555) (lf 8590589960) (lf 1679555) (lf 1679555)) (lf 2089207) (lf 864776899690758172)) (node (node (lf 3825541157) (lf 9297942731852075089960) (lf 3825541157) (lf 3825541157)) (node (lf 1745049) (lf 738675005982015514) (lf 1745049) (lf 1745049)) (lf 3187075) (lf 116559776407636))) (node (node (node (lf 1188963496369373188) (lf 1026943869671735392) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1515577) (lf 12013043720) (lf 1515577) (lf 1515577)) (lf 13208400242012121219110) (lf 3244369)) (node (node (lf 1261038683667218440) (lf 139654084034686) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 9298023808194401697964) (lf 16576938054) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 9372026984762366017710) (lf 11543904323)) (node (node (lf 15100780697) (lf 7084387479601361141788) (lf 15100780697) (lf 15100780697)) (node (lf 5436465223) (lf 8781388847497343172622) (lf 5436465223) (lf 5436465223)) (lf 8255266875) (lf 878294296917508126)) (node (node (lf 1433647) (lf 1135039058768003112) (lf 1433647) (lf 1433647)) (node (lf 14698569883) (lf 846766895268331556) (lf 14698569883) (lf 14698569883)) (lf 3293453) (lf 878300895061114926))) (node (node (node (lf 113810124972175) (lf 1144040762276560998) (lf 113810124972175) (lf 113810124972175)) (node (lf 16711688377) (lf 1112473780288176148) (lf 16711688377) (lf 16711688377)) (lf 2040037) (lf 3514795)) (node (node (lf 6862900449933387776138) (lf 9150395792063801491480) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17114341567) (lf 81369229328392) (lf 17114341567) (lf 17114341567)) (lf 2007219) (lf 16107724944)) (node (node (lf 811043) (lf 9298113862040845713436) (lf 811043) (lf 811043)) (node (lf 22549241934) (lf 78073916162062) (lf 22549241934) (lf 22549241934)) (lf 8658067517) (lf 131954482855966)) (node (node (lf 167130062766120) (lf 1144052855360962684) (lf 167130062766120) (lf 167130062766120)) (node (lf 53332690001951) (lf 999889285820432420) (lf 53332690001951) (lf 53332690001951)) (lf 3277083) (lf 1008913530995081268)))) (node (node (node (node (lf 1597575) (lf 963877535526600768) (lf 1597575) (lf 1597575)) (node (lf 101716973625493) (lf 8486529196882861523002) (lf 101716973625493) (lf 101716973625493)) (node (lf 8657838161) (lf 122052099571780) (lf 8657838161) (lf 8657838161)) (lf 3359031)) (node (node (lf 29139004497941) (lf 1144000076923781148) (lf 29139004497941) (lf 29139004497941)) (node (lf 68723839311931) (lf 98417297113124) (lf 68723839311931) (lf 68723839311931)) (lf 16040943843) (lf 3391859)) (node (node (lf 1302559) (lf 6862945485923151052828) (lf 1302559) (lf 1302559)) (node (lf 1459212463387459588) (lf 5369266184) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 16980549861) (lf 131954482806808)) (node (node (lf 3154452519) (lf 8486340030305348829214) (lf 3154452519) (lf 3154452519)) (node (lf 15101255893) (lf 1062930883168206868) (lf 15101255893) (lf 15101255893)) (lf 70927023841401) (lf 131952670761000))) (node (node (node (lf 11074183301) (lf 131955624009812) (lf 11074183301) (lf 11074183301)) (node (lf 1564857) (lf 1135039062526099552) (lf 1564857) (lf 1564857)) (node (lf 13134604253569890156580) (lf 1071978764487606352) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3227973)) (node (node (lf 2080579607) (lf 864793392700719162) (lf 2080579607) (lf 2080579607)) (node (lf 139100906021021) (lf 130853897093188) (lf 139100906021021) (lf 139100906021021)) (lf 9298226494919463764140) (lf 3441023)) (node (node (lf 122606218043535) (lf 8412499009715336232988) (lf 122606218043535) (lf 122606218043535)) (node (lf 1695939) (lf 666610814739972110) (lf 1695939) (lf 1695939)) (lf 1693423836756623476) (lf 1008892087766876188)) (node (node (lf 12416524453) (lf 9297969753449839362088) (lf 12416524453) (lf 12416524453)) (node (lf 16711950489) (lf 846761397039104026) (lf 16711950489) (lf 16711950489)) (lf 3416479) (lf 123158389948512))) (node (node (node (lf 1171595) (lf 1117015865977405536) (lf 1171595) (lf 1171595)) (node (lf 4362543145) (lf 12013142024) (lf 4362543145) (lf 4362543145)) (lf 1108016365720846502) (lf 3408215)) (node (node (lf 1253527) (lf 8264843990133075312664) (lf 1253527) (lf 1253527)) (node (lf 1564735) (lf 135805524607056) (lf 1564735) (lf 1564735)) (lf 9372022478413690945710) (lf 107214464483380)) (node (node (lf 12953264273) (lf 9150422815860589019164) (lf 12953264273) (lf 12953264273)) (node (lf 6375989319) (lf 8707709957593427836942) (lf 6375989319) (lf 6375989319)) (lf 16980599003) (lf 878300893987373086)) (node (node (lf 909359) (lf 9372080988917983051816) (lf 909359) (lf 909359)) (node (lf 8389353557) (lf 1071946878650187812) (lf 8389353557) (lf 8389353557)) (lf 3244303) (lf 1008913530592428078))) (node (node (node (lf 7600842263877932630150) (lf 138554572824700) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 67624193466427) (lf 98416223371284) (lf 67624193466427) (lf 67624193466427)) (lf 16712081577) (lf 3539301)) (node (node (lf 8043618172539877081226) (lf 9297996766251510611992) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819226783) (lf 84667093172232) (lf 12819226783) (lf 12819226783)) (lf 2056371) (lf 138551552508028)) (node (node (lf 55528894308389) (lf 9150593952646429409308) (lf 55528894308389) (lf 55528894308389)) (node (lf 6107603027) (lf 6936669407425293664276) (lf 6107603027) (lf 6107603027)) (lf 139105000128748) (lf 94569275416616)) (node (node (lf 1466419) (lf 8486511175887282241582) (lf 1466419) (lf 1466419)) (node (lf 140202833862871) (lf 1062952873400762428) (lf 140202833862871) (lf 140202833862871)) (lf 3440927) (lf 1116999922052169780))))))
set_option maxRecDepth 524288 in
private def p19258 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x187617e87d08b87170c30e46c58402085a2c2c3bd05cd141629b855b0b2d0b9e37c871705ce14142c285a70b3e20bc0b286fc8b0b22242d68833075e161206bc5c10bde035a2c2c15d108e22241f487508a0b1c5c2c286c50e2e16140ae86f90a5a09a436a85c502ca054436e850d0d921b3c04f80bf0a0a035236ac5850e2e0084008815d075e02c22e2c209058a09ac291822e8b0b0b9c37c85850b4e017c04287008b0b1c5c17386f90a5a20cc3888269075e206439b86e30bce053c1d285c50ec620743b5865d07f63172282c5ef0b821ac42a142e78df21c5c3bf82e70846156c29b859b05be0bf418183010eea1e7c38e80bf04d2141428f857f09661f1a282c52d101a1f8c4348203033e142430f42e78ab614dc01180210022108c64d859b0b2e0b7c17e83030602132467c85050f6e0b9c291851f0eaa1d8c3b087670eba02d43b981970536028c0bf875917120b4c25787d48a0b1c1c38881f50e190b9e67c84c30a5a00840088269017e1edc291851f016a0b9c3c1878f0f361e643c380a30346109406a8ca908ad0b9e01185230022147c0cb850504d20b9c39785850faa056c16986d48fab074c16a472f8402147c291850500c212bc2be87ad023a1cbc04f8b7c8e5f099c296872f033e187a173c52d0faa1fb40cf82e70406187a3fac6bd0d4d1dfe3bf87f48f7b14b43de47378dc60ebc1d28819103a056c06080d501421cda3fac6f919561bf42d686e28eff1c5c3bf81650da91f4603087a58416159c14b46c582ca1b123bfc77f0e2e1e943b7461f8476187c2e287bd8d4e150a3d2c02105ee14dc00c830f084605442cd859d09fe33c412a83a5019d1dfe17b87170efe09ac188476b818202fc3b5477f8ede1cae39581d48edf059437a472b80460044256819703a11c5e37c802300221cac3ca87170f7a099c3bf876f0f4a334443e82f719ce1f740cf87d103aa074418884ad04d6065a3e8c8610a0e3344296829905820b1c15b88010e7e2024100809f05ce31c410b47a58f7a1dfc38b879500460084008855b10b612bc2c2857f19b6336428f87f50e7e02bc0cb8857013e05fc5be477f99ea21946748bb310b51cae37c85ab0b4a32c43bf872b19e61f441648ce28eff1e943bf879f17670b2466f472b8df216ac395805f010a1bf2395ccb100c2008c008855b0e561f1c1648ccd0b0e33b42c1811d101a12cc2918747032e21a43fd82a102fe2eca395ccb105ee14dc2ad85990df214f439583c319f314843dbc4e10afd1cae65882f70a6e156c2cc86f907421cac27085868e57336416487b707ca1caa658c6f90b62169429e8cd10f6620a441984af0ab616142bf82d30a420f0c658816a99ef20cc2d888648d571ab4355484b86060e54206476f818202fc4258cb10edd33d667988650b3e2182679c5ab0b4a2222673c05f19cd33c601180190992133c0d7487d90b616ac43e4cef8e7e16943a84b7d80c204245be4bb380c204245d94ced804200442ad85830a42148c05a4cd985960b4c66c4ceb99661ac2119c209046533a62d285a71041339e26781ee999b01841058ccc99cb01845c481031765338e4408cdf0fa13386104826b045d337e25781d499bb12ac2c04cdb858a0b3c66cc7b30b621ef266bc7950b561e92400c7f50b56200266ac543042a334e66386a899a3334443085ad104133462d585b1105d1f363de85ab0f9932e629b8cb899630c0c6584b7f82122dfa667c5230b0518de2e186368bd71ab42f54ccd85e20a3a658c06100be033465846858d361a12665ccc901a91a762e2869d09d933262f48cc78d721862662c5670b35330e2e2861f04751a0635e86809983107c5c74cb5804600642cc859b099e13241cc8cb4997f0354637c23b18de179a65cc2f70ab632e42cd4cbd89fe095265dc2c90da932e61a683450292103265bc527046132d60d78254996717042f74cb18816050a62cc20b18b132be10585370ace140a3e0c2470a051eb63e0817f0f5932b6104822c846308241184ca78ab615fa62cc56718b11be6653847d00be021437c4cab80be0212653c05f194d32a634086bd0bcd329e04286f4994b16a44144ca3891a129a650c6bd0cb907c62ad859883df07bc12581f0993f05e40d7412d826204b407e820b052213e412a45878b0e13c42c242958416158414a4c9d84160a3a524ca2f1492168c5254c9b85ee166a346c68d0c7f1a9431f4c9984960c4264bc6ad0c45325602f807e992700dc0328c9183f2323e2e886b70c21323635a86068b7701942e985bb0c7e0c82645c06719130fbc643c5d5190b1a54334460b862a10d401e83208b7b16f43054c8389320d42302c66f0c0932061c483f098ff0f4428146098d6e182263ec1e300dd318e631860898f70f541a84c5f806e317c0324c79807a06e4024805898ef124c0ef81c88cbf0e4c276865f18eb1ae434f46478d6a191a639c48d094931c611d861718df1af430f4c6d8c0e1ad42e74c6b809601ba62dc3030ab6316a634c06f18cf0cbc0e445db8d6a176a632c6b50be5318e35b85dc98c31a4433785d698bf060c2e986038d4a180a33ac6770ce931761be839298b714dc201859a98b30bf414b4c5785fa159c1494c5586de020a629c53709a231460d5845e989f109421d4c4d8a6214cc51d4c4b884a115a29fc52d0a7d23de12c826111ed) (ReplayFast.packedGroup 6 0x31d43104193837e095200ac19b002a064a03fc05f00a2079c03f47d1801203c23d6c7ad06be0d8461f4627847618e431345f58d6e17d23e6c07509b51d862e485d18d6e17423aec57318011cde030875c8e5f082c62b4695904620d42d2882c8cd319a434a86408d1700e403446158aca166a2bcc9db13a216944ef43558f021ed40fa87aa8527082c14942b38d160d5c1598c0f06ae2c543e887608567044c345836306ae0acc5b9832f06aa2dda173c579094d0ace345835f06ae0acc08f813b025e2f34083832d05cd0ace089868b06ae0acc599832f166e0d562ba872e85671a2c39b835700be0d543ea80670bae19bc30a863303f607f40eb81b10372020c5f7800f003a1f3415947d58af21d8239bc68b06ae0cbc3ea873716651f56345835706121f543b08c448fab0d5c2bc8c448d23175c3378691094e1f462b98c128d3f1a7c27647cd8aee31123acc0f10012073233bc01d0329180633b86008d171d643e68c070ae6302a333c6670ca9017634586b70ca9016e02e800100b51f363ac8577187215e43ac47c7814e179635285e48f83021c07846618d5a19823dbc1a503d90a4610582908f67128424f85028f5b1e7c616836518511e7e1ad835918651e6e2eb87998cde18540ef81fa8f2b00a41a8478f8b2a10423c3c727029a1ce23c1c56105211dfe18d85028eeb07745b3477388360fba3b7c27306211d9e10f80b48eb31d643b3476b860a07ea3b3cc2b0ec22c9a318c6950c61176631a85d88ec718440fd46078c0e1ad430746678d6e199a3acc759165e1d643b08c388eb30cbc3ac87630e6e2c4a3b1c7590ec300bc3a64759883e1d62159c2b3042207540c8475d81220f5407c4759980e0cb40898c8a8eab00bc03247518e0e19623a6c32f0e7d16de08185b68a93152428145f7805e01622f9c6950bed0b9e03385cf0d6a17cc14080ee818703bc07880c305ce04aa3a3c1eb09bd1cfe38b80648e6f15e4089872f894e3184033471d841e0834016471798c2129a388c1b903011c3609a8c548e0f19bc30a434f80720d3a09ac13502720952380c1a11895104e3378690881f104c1a0840e8dfb14dc17e8cc48b3714dc2cd428f84160a3a371c17518bd194632883328dab151432a46c380721aee032863d86ea18a62ec86350cb50a3e17d828e8a0309dc28045cb8d4a172a30ec7f50d750a1e10180e9050d17be10182868b831af435d45bf879e049407645b7810e03b22abc34500c9151635b863c89ef31942e7434f80c60c7c1a2c5d90c6a191214ac10900c508b605186c483171af431440238a5a151200cc0190902008a0a3c2ff03d5049e0848b808047008c00c834f067a1dbc41481470762148443c85a71102156c2c1857f024e0b4c25d842308c60d12093c3b30e3a1dbc4148c5b0eea187440682e10a42156c2c182990afe14dc1d8887904d20d3c19e874701d208b4211859b024e08fc04f87fb09ee0b3c0c5422d8a42156c2bf85830a6e0ecc1a7833d004200441c585bf015d051e41e80230ede20a40308295045a04740a3815705320b443ba871d0ff6098405f851701460d32116c2950032008c1a7833d004200440ab811b016a161c104826d0a4608b40c4818b831612ea14ac74700c21b542ab880d052a0af43e345578046043c211876f10520b8414e83bd0e3a098409380e90eea053c37a412784061b0c20b806100be2e145c18b3b06b20f1c1bc86f50ca6053c2db87750c9a049c19980d50aae17bc14385c10c5d1b56010801101c602c230cc2f30df916fe16784bb0412110e22185028b0b334c36243458ab614dc1a783450dc511b604f834d99961b12011c6190b7e16141a280190c3216fc36a85350a3211b4012834f004611e4215805f069a136418086fc8b7f16fc16486190f8d1be610086f888c3080c17480e908c11be628686f888c314b413480bf08c11bf60d281ea8df314b412e8cd4869b156c2cc87c10ab60d341a2850510961662373c4fd0b0516fe00c84830b7d1b8e2cd85050dbb0c0426c45bf8032186436a827310f214042df46d590b621e42d888288d9f147c66e465d84e6140230cc481003116fe42d85a51101161642d8ca51101140617b8310842f038c05741af8a5a142c62e85430fea197200cc5850df206bc10b80190f2a208442d81f519ce1f7227bc5230461006637c85b1035e161400c82171052156c01180110f6612bc0ea81d30afe336c226819688c304a4173c23b192e17fa10bcce919ed06be173801902be32ec173814902aa039c00c85850df206bc67782f70ab61d1c27b8582835f0b9c0af80190b0a1be40d78cb90dda169438041af85ce057c00c80e30b8a16141d18587042e06bc37a42178f2a0f943c741af8046004425584af032e1eb4672811116f900662c282e70df214b46688cd710fa33d413a82670a6e0bdc36a86dd01be038c0af814909ee006412a82090a0220041c7850d0a861aa42df8619042e1cac3e640198b0a1be443e8cf505ce334413a82f7029213dc0af80e30daa1b74673853719ae099c296834d068a008c00c81af19e2167420683a30d9e11842a186a90b7e186437188010622085e1008299042e029437346e38046004467082310582065236ec73f0b561d3236ac6f90b0a33440aa82e689ef14dc1a6834509e213dc2cd8cb508191b3e283850b1085)) (q (ReplayFast.packedGroup 6 0xcc193805701820c7c190832706520e1c212865e955f2abc1a8418f831e32b264dc1dd038d325e24681c8980703f460180f8955309742a0425184a207b217ec56705fa166201dc03b1551129624384a499170d943104c7d84de08ba63dc1e703d2095263ac13f02820952635c36d06a115a61a880fd0ad20a423b3c5c90ba21e3a072c0e50ecd31a61b7807c98bb013c028825498af14742a58cac98ab00740cb4381872a0e02432c49900c22192601c2fb0c71018e6018062900300e4032428588360faa141c1dd02ea31a20cdc283050a066a04dc1750302026c0064345868a2002221c03908851af618a86bc8d471a8c4144c3986ce04940384c0d85e60c42603c06518070d14190449b8936140a221c44300c9210e249817510852fee61c875497af009c0ca4bc186d231f25ccc1b90fdb301c3ea40b98fda08ba059c0b9002602ca5aec1b9162b1d543b085f68d4717742e880648d2304bc04145df87ae140a056cb15005e300c2ef8b5d17f62f040568c790ec20192056c69109c20dbc24c84c300920c5c01780ad09462f5c22586bd1732038c3aa85cf0ba6314432385cb0c7e0d7c3ea8057063e30340d886a30276108c24284d902d6152c0f4831098a3012401785cf0ba6191c2e5863f189b0ca4608c7d506420c7c21281a108ae144c341864d08752f066018c11181e0c5c01786bd1732038c0568bd7007e2f040588383063e191632285d90ea92f0618b86bd17320d840488bc102120f340318c399872173a625c12f109530e624986208bbf300c58a8bfb0bbe303e63c8c078ec21d5235ec10f07120d3a312c5d10ea9177e0ee8363162a0124017869109461c3435e85dd0bbe15142e5862506420c7c02b87d5064e0ca4212851301820284132843b01aa17c433f4bb38eaa173c3c1c5db0f052abe1e985028d73175c2e785bd0bb61ae2556c03702ea01a4555cc6d18ed2aa61c4831e90fb1ad42ee85d100cd1ade2da81768ab321f403741778b9e01a2056c0ad162a00bc080869115562abc601804902ee304424c855916ba0dbc5fd80690b9e174c32385cb0c7e0c7c190842d03a21f5402b81b101a2138435184d9090a07a40f3854b0752151c09a8255009e033c0098027011e08bc0cb46a381a20e0c229832906560d7c1c88c0d084611ac1e14559962a00bc080806908871adc2e74177962a300c18b802f02021a442518aa9155a2fec03485d70ba617642de85cb0c7e0c7c1908c7902ed051664a8145010502b658a8bfb015a300a10fc449088505e61808598815b040401780690ba618fc2e585cf0bb6175c2de85d9062a1a442518aab15522ab4557804918f20c7c19087d500ae2f5c21681b1036a06ec00a86b516ba05dc6088389015a2e640b9801d02f2045410f800d17821a8c05e81d701aa071c2f38283198505de289849306c2077c63b8651039605dc1bf85590c4710ec3378622970b0cd41a184ba96fb01f402782548f070da43c149df8932138425d40ad820200e403185d30c7e172c0248059063e112c0d88389002a06540568b9893b70db420848f7879a03c2444c5d900c51e7e22581948d7b2c5435e879e8fbb1f7432448818a42160a065c4230821032606480cb005921f663181c890f314941c7486982ea0722432c36b18f521862b984a690b7123419947fb8ff60c82215c17b0855215e3278682909704543d6484788461032421c1e5039120f60848833879a03ba348c6910eaa2c52417c10f006a01a2380c1150e0120061c483228d23303c24686908c6f18dc27647e3807e20023e0c3cd0f811eb604880f88f3f2c543c7c02f00c5111606d80e104a910ae222845b08551e0e0218c7c8e1b010c0374701812202c2360c56705fa0a422dfc1250b7e001403646bd8086173c2ed806e8d7301bc00381c88d6f176c35ac1dd10511ab62ed80430d4b0774037412d80c204b2351c05f0e1916ee01c85ba8d430d5c3f1469f86ae0dda34dc36b0f1d19f629887008cf714c462544598a62116222bc53108ad0c7e18a831e86470c54191431d862a0c72190c31506410e4e29983928b1f14cc62e45418a5a15022a1c52d0a8514be297858e8b1b14bc2c64325862e0c92195c31706550ca618b8328842b080410a421984020862193c317064d18e610587828c6b1eb41ab879e8be318e42f845e38d5a178a306c6350c1917e631a85f88bc318d42f043338d6e0cca337c69b0cf9193e35c869e8c9b1ae433d462b8d7218aa046c6bd011917ee35e85fa8c9719bc36046338cde18ca006c6a500191896352864a8c431ad431045b58d6a16d2276c6a309d9188e35084ec8667193c19946218c9a0cca11dc6250475178e311823a8b73188411d408d8bc60232006c5b9001916d62da800c90530d8c63541f18a6e07c2410c537193503ee03080fa81ef018407b40fd80c203f207fc06101fd01ee02f807a903b017c62a408380be020a2cbc5370b2d206613188f6852f082c14b45998a6e166207cc06101f10e0618c83808b3b14dc2ce422f841208ba406c53918a1117e29c845e88570c6c215408180be020203ec05f00f90e7629d839c80ff0dbc03f48098a5a3132400c25501c2087c05747fb8a8a172234bc66f0d2d1fd62c584c68fdb00fc0ca47e3805e1f8a2e6c6350b991f8e1bb86550fbb174403147d5809217da0cdc23b09da) (ReplayFast.packedGroup 6 0x1b563e386d514f60ac42bb8a888dab00e462581150b8e024419c834b097e15bc1588ab10832344432a86d50ba20e0c0718cc5016200fc54c46d5863e1b541bd4a5394a62a3425c87c714e52a360978a87840e080c1028039062a019463685d70b9e124c2de85b5150e071c02081d71039294e08d8d510e2200fc1128199004e038c677471189722a3466285d70c0a1c445294d51840e080c1028039062a04bc62583411002175c2e785bd0b6a01043fa808298db080c102803918da01926a7c339069612fa6a6c6551a210ac610182010072044c1584d33990a1dca698c36d02760202695c0170056064267ec21b00290d0e19a8343097d2df609a8b7c950f1f1c54347f583ae071a35bc3650fe917ce01b86b68207040c2f94cd584b63352676c35b06e51c46018871099c3097469940f1879a03c266dc5090a850236103808c99b30d8c67042eb85d634aa3cac50d0f29326e12e8cda992f0bac66c413986de04e21c0c3d107011f0608287c082830db40a083010105127e1628d308857127c21541cd8406081424981cc817302e400a4c6d98da0732293c5d70926149a47bccab1a0113de27b8c8d192d13de01c8cec8973042425c84f7040e080c47b46dd8dba13523e3c039040e080441783890f8d0d1601c8345105d1f1e08787c70ba50d3e18a834e8e2308141008710992f080c1028c9a9827012467e4c0b86ae342a098c117051204c407b4b1b82660f5408b80f88ec31d8458d4c018ca6176c32a860903ba1a9664b86a48ec33004609405b8ec2016a600cc01006632ac1bb8357181501be019806f00c9352e1c18cf48eff0c643bf4d49865a0dd26a3c1b91973077c64945c9862e0f1c1af86208b8f0f5465c42838372010c01880590b8e176c2e48609050513761e38c8a89af13741a184d69a6734cc6698aa89a8b024407b4d43873210326a0c5150d8903661fb80d898fb14a40558c7c9a7f142469ec2670a8134ee1dc80ae9a73030406a4d378316185a69ac5110d8934ce28682149a6309ac697c523195934b6180859c8a9f153c29747d185f20a5a198c2f909b5072e6468c650396071c19887d09a5715542974767805e010c3b380588c6309c411742b180d20ac431885d48ddb1bbc376802c991f07ec64780689a5307f46478066984330845914d27861215dc2d9425f83f2097c0fd4d25837207f2610c7550ba219546104d23862e0d845fd4d218d8a145c28883f081db022405f80ec808f01140234c2198421a7c60c4d1f8bb61a9267dc6a50bb633ea652c1dd0d4a32940fc40ef879a0a04078800901dd137e1a484de9a2b0c2468a4cdd892633722e6c0490b9a1a7a68ec2810399199e33383ee9a0b1c340cf804300da00bc02b80bf05da341268dc2f706da167233bc00f0ced34661b08d0a8d33183434c4d1786ba010c1bb85cd8b9a0162648cc9100cd34562bb82ae8a4f16f40e640f18502042c078444f8232149a223c44f088e140a689c083029e3252688c41906b20de2687c35b06b2309a65dc33919751e5612e82188cb70d6c01d86d506e5188e10182e90c4d11660d0842508b1124603083d905161e52113c4870922188a0bdc195002a05ec113850281df319464680ef038e047c32d4d0d80660c7a42bc039063d122e212848b10ae19ea685c04906513346225833a91130fbc336c8890cd9321e6438066846b096c66840d9818e163a069c0d9046a034a684c13d01fd341e359854280df010c1ae85cf0ba6176c2e5806f00da016467e80bf05da067c682c265197d011e0238cc29a07150c32686a88f2b1e5407e4c55801e3152680c35b06ed33fe01f80b513d7009c0cb432786c60c9a4f4c40313cf0c0c2ce45e38a5a09a405f85e293cb22ec462829b118117ce04380350be603c24f1c9e313de279c14d89ea93c7278c4f482a313c9278e14f82a913c533f6019805699f7194c1bb45bf98ca176c1b385be99f3174432a837680c700e403145f38be6175403444ed8b8613b267bc5c10ce12aa62868aa899eb00e42ab831e99e714e429b84d499e300c4021805899df00fc05745bb862a16ea485c91912160a8c486482994e220a45654ced8b9e0192674c10f105e321e64383ec99cb0f341f74ce3878e0d641994ce180960ca238bc71700d10c9e02583268e3b0f54099840c8b6f0f342db44c1863e19a41f64489843a02ba091c049064d04860198315079a195432986570a8a0ccc2ed85cb063e1224245806d00ae01641c383850c9e04840918265033e16e225cc1090d150cee25c833b0981139e060825b01aa179c2f48ca1198e0e4c27386c4834f00b438e81a704a915762ae855f06a10076007801d033104e60f48139010133760ef81ca99b714342a14cd98aaa17ba2c6c54f0b190c2e18084cf03e10b962d182e50615335e264859c99ab02fc668c0a301a933361ae83770bc201ba665c55b0b351dce1e38772998b00dc0324373883e0dca1e4c049078e0f22654c0d5195219f265dc34b0975037e07380df04a932e608a81330f59126e26084bb0aba126a65ac5c500291ade0ba86b699630db409d807c8cb7075c04045e18bc2196a2e6c5cd0cb5060e0ba8182995718a403249db8276276a652c5db0c1d325e0038c968e6f126426d4527827a1cda03bc34100ee1eb20c7c527031d1fee0198c79086a1fea1e4c3cb0792))) (q (q (ReplayFast.packedGroup 6 0x29fe35e8a7e94a70f545294c4392d60a8c4ab4c3789c21662293c03900d2149c2e7800918ca03c2618c02f06c21b525f3c5e719420e4a5ebc411073e10522a2c6550cae17442a285cb0f1e34340508c128be7021c2f94b7f85022f1a373c7af02fe1f0a27ac4f50dcd2b6e0898b7e852f0bec14b44f989f232f20d4c11b044a0b520d3c1a7035209521c0c3810a051c361ab862586ea189432a406d84ca010c386806d033e2b6a5d1c5190b0504b609680f896570cb419787588cdb00e4089866d15b92c2e20f857700f52b762bb87728d7300e435c46a589261a9256dc0bf05da32fa566c0930a052b2e17b84da8d4b00e43524a9986da04f403e4a938d7a2e3a543c2091aad29ee028845c82ef12e40898176895304542544a6f8eaa044c69985d494cf01941ae85d10caa0dca3fdc53709ad1ef62b987bc8fc71af45d744a981221f8a21ac4350952182a3dec7550bae1ece2098ca28ed70e0c38046b986ba1b52352c36903ca137635c806488af177c07f444d80ca175c2e785bd0bb61a921efc35908321b0a1a9c3df0c410ae608d8225186d0ace22685230029097e1408107039605da08cc2250231016e0dc805b1989089e14081ca839b084400a417385e20ae431c409d844e027412f8039062a01942eb85cf0e0e05cc61684870d7a2e8407181cd0c420acc31a811b0276108c0b581df0ed507361e28c4b079a2f2a065c13b019505ce1a98039013a01942e985cb0b9e097c11383150ff601243ea85bb19ea015c0dd81b5085e03440e6809908ae0d840b98bf088af191c6858123018203542f386811942115c26e858e839b02741a985bb085e10cc01c8cf5044e0c543d980650b9e191c2eb85bd0d2e1c1c209836103991ece12f86bd1759089e3d9809d04be089c01c80650bae18142098a6f0ff6123462647b3813a00e403283530bae104c3d980e30986097c0b987bc84f7152c13d4173807201942e985cb0b9e191c01f8099062a01243ea85bb19ea015c0d881bb085a0e0c67f8a93044a05cc15985b5065202f465447178ae61c5a3dec48d14f51ece04e803900ca175c209825f0d7a2f5a314c2c902d50d4e01c809d00ca175c209825f091a299a113c03904be019454385d681cb00fc072409d84be2ccc615809d18862ccc56e8adb00720d84607875519ea173c2e986470b9618fc68c84f7064210941be8513044e313a04ecc2b181e2fbc0248039062a130c0328cf50b9e174c1c186470b9618fc3ea8057064231440d881b501a210b4289835f0566190c195837d01820e4c331866f087610a42da809d06a517de134854286a71ef45d5425f807235541a98a99098618a412f8be70372331464985d30e22075c2e583590bee30c4020868c8c532cac585869f0c5233121a9ca99098600e46ac825f15962b3403287110bae0d641598707186204ec21183530d1a075c0f381e903f60c143d980df02d51ece08d8ba286a710ac5658acd06de017c00d800f003e0d4c3d98ba38d7a2e8a6acccab1655355e135825495332a643884d5580ca354e67a85d10caa0ddc1bd83e30e9932ae655869e99bb0a0466e468d86da04ec04142e7890e00ec34682e68f67038c04987b304570e3411580b48cd3133c2688484820b00ec334810487db01f400d80af04d6059a082c3cd071204141f6425f8066173434f81b904bd354629d8537081d0cce19986928a9309540c985490909322e08d8c8a993f038c08d82250165322e187816a98e703042c7448f891e089a636c2f303d9137624384dc989f0c5432383c90c4131364308bf2986f009c6774bd7891a21845d7465f870e0e1432f4aaf85ee1672049c38b01251ece3d98aae81df042c077425f80920d5c01986550ca6195c2a286470b9631320e6c1230a66073412f409381260e023e6c7cd08211a160da86428c6f121c253431d885a0c721bfc66f08750b9634286ae84bf121c0ef8cdd0c42129c0fd825f098e154c14f837f0c6e0b923dec22519fd19e634087bc8c87313c33d86810cf1094612682508953190c20984a895630824106819695330d6c1ab8c36952f195430485b982ea31da0ecc1d903b616e2549c195032e08940ea4a8f891a21a2546c2f903d90646013819094df29bc5f14a87961210d42098c7294a70db409e8a5301fd29ee4308c2e94df00cc0dc8435030529ae0ef84c694cf218459b4193837a064a22ec45d193d0466048811919dd29960098bd68feb04bc07d47c7822604245e145278072041c140852700d11c4601c86d599560dda09fc40308160f0a06ec04f027e0e6404780dd019d13de1b0812289730f1c2498c8a85630f341e38bcc80f735241f7407789ee01dc535807709ee1f1a03bc2b1007201942eb8633040612e403b86d5151e345454b407780720c54102820700ca173c2da80410bae16f4101812f00f6071c54381d7022a01da158c2b1039e1c4401c8315040a081c03285cf0b6a01042eb85bd040604bc08b807b038e2a1c0eb807780ee020a03dc039062a081410380650b9e16d402085d70b7a080c09787f500f50ac627b82b114d613dc15887c7807212e43e38a6714ca171c5378a7380ca17446a64a53803601f236ac4b902262a3a2efc3d90bbd0ac6158842d0b750ac652986d5015a0ac425c87c70ade2a4c5408d4f18951b5652984b90daa2a3c1588577152d) (ReplayFast.packedGroup 6 0x20bc0e781df0bae02b4383865b861207ea252ca5f176629b2106c24900ba196c5708a8314be06e4550820d156e10b42258829013a129453687830d11196e02e8607807a128c27144ff8c0e07da124c05d09fe0924123823d0b32138c251803d15c22b940f681df0cc226ac55081cf0622196c056466180ba092412381df0b7207b44d589b9191a12bc30789b70b4607da32dc309136918ae38185a70df50176270805c8c3b082c10783c5079a342454a405d9052017457287bd14bd017630e8a5b00ba298a30ec7550ba2195434f8ad30f7a296a200c02f080117fe45e829b118501761ab848d083e218402e83788817077445f86b4819b102c18180cd0b3613f41ce42ed85da02fc66145fd80860d740328c051629101620286148b1b13642cc4557943a03a44d443238072155c191454f86320e3a29fc56d0efd143e22584e289d3143c283897685bf24ac2cf892c81b30b7c06c82c105860ad4162829902be0ecc1d18149112214fc46888c3114223341fb80e905d2031c09485ff0bfa1984315839309d20a1a29fc3e7114913be29f84ef07ce0f8c491453f939227441f2892a89df271c49244df866e0d2425f43ad80a201f2177cbf717ea2f745c8865b17d90b7e06c82c502c6057c46482c50586058c44a428785d20a1a137c3f905de153a06cc0d904de32620c7c33f09bd036606c80e30b8903660aa88cb09de0bd4626893118fa09bc497818f02c6301c06c895b1226261c4b8898512f20fe4287861c81b3301c0b18155119613bc17a8c4d126231f416f80d912c60eb46548c6312fd036663e88cb02aa301c06c82df8a12144c4ba40d998fa24c462684ef05be0bd44658155125e058c543826f031e0364603853f02be224c446889b0c3a227a29fc96f12fe26044c185130a7e1a9c2e0858d12fa13144bd846912fe249465e8982875b264444b89810c3a263206cc939121224dc4a28943127e24f428983f90b42153c30e86bf1282198406c83ad127532f669e86a70b82077c2c6492f82aa232c0b18c7d125d18762d2861c980f09bc28e8c068a1f142c287898c85d717041754ca98b5616844c74897930224641fc8990911b225c44683f9113d187629f861d05d5232e0b18c7d02be038c2e288c98202232446549c7938e0fa44e84ca3854a3142644c33506721042641c113151913be13784ee950f09bc17984ef89de2a1a634c1eb18d207b263cc5a51321319e4bf898118c7167c4c14c518b561d8256dc10f15b5194e2b98652989f15dc3ae8652989b14dc17b8a8689df13bc603c0e3045d274e2cf89d292c725644af85a512c520de1f483e7106d23261f483e7119124c60a4815512620bc460387ad1939301e1a08569868e15a249ac2f1052124c613782f1045e13c414848959196225c1f188949197227446583e511a124be498893507c624ba006c1c5001930162e985cb0b9e176c6824bff899e07b25fec4a106a115a619c85688dbb1b746654b7d8312294a5afc5630b2d2cae18a84b89633017c1b78c82962f00c402a4ac997aa0a045da4569993a0a4404883d90ad10dde125823f03810486021835d06ee048466647dd805e1f7466c4ab185ea0c42419c6550ba220ca53dc1e91039294e1368d2e949b062462b4a4994a629245268a3294a716245294a2b8b4e28aa3acc1bd14f508ae01f822a88bb06f422e448b8a2e1d62219c433091515a603085688337080c0cd417b956205ea55ec56306a10c861b08320957706e4652465397fe194c58c4aa587ee2a3253fc04b06ba33ea329c0ad013a2d7c1ae8a7f00860d7468f8652953f01fc09c8b7c9533171c5de4059806206e402c4a7f94fe0dd2548c1b919e123ce24988f2951b2c5c5fe8033015a32ac60243c98dba07aa190c31700660c7c1908c7907920e141c3848f0ca129fe20f876094e30e246744a55821e32244174179899e05e2529ca4914a629362d38a4c94a7167c5184a4d8b5a2932515c59f0b4a28aa226c1dd0899294604e808491e700e418a83cd0c42173c14a413d953204f45298051151a020246fc13d082120ce084878e8f9b188c683475984b6028c10c461391be23ec15088f28bf300fc11281988bc3107c1bd44018ae61cfa1fecbc10bc20dea0ffc40107fa0d42061c36d0856140c2c887cc80db17e4306875880af0bc42b6403d807a015c01a8cab1565015e52881ff14fa184c01f8a5500ca175c2e785d30ba216f42ed8c650b96195452b8d11157604cc5488109079a29a408d8aa501e20a0412f8005165620cc02b8b1504ca0bb40cf806d018529a6104820f042d29560178a568fab000c63b4613953600dc03285d30b96295c0dc87d5156504ce1ea820b041e04ca2e6c44b002900f64148a710c26173401e8a548b9b173421686d58066301a309c44b0b9b1b5410681b10b9a00e46558a5a8b9b00cc2e68d1714d20f7c58a8613159201040eb868c8dab00f452a803319562a7a01ec03d0daa32ac032832f06b2175c2de886903ae29fc5648c4d14b61a340208b14841b0834104803f032d184e0fc86110c261c1c30485cb0cb201641bb800718cd29fe52d8c4d1a2e29a2538c039195629fa414cabd0072027453881dd00ca173c2ed8828980300bc6554133826603fa547c0391955231e1ae8c010d3d22fe6318a8e917322e445f82a3118d313652d81b9153d)) (q (ReplayFast.packedGroup 6 0x12455d452586ae0c5c42d86550d3d102e5dc8bcf1796102c5a644cd899a339c06b44cd818a05341878021899a0212008c021002202ba266c2f70a6e017425884cd1a3504a6074812889633174041446d8bd60352176c25b1a69035e17b8559018a0a6415b82c70592035c0a682ed02f2158c25842ed82ca0bdc0af83050052005c05782ed155e1664278854d0a9e11b43a0883710c511b61f9846d07ca1da438a840981d21022236c7050f0e1ccc3a7873b04b633540518cc91a690bb600f80fb0406130c26484cf103a0bb423683e50e8a1c143c387330e6214c40d182e9017e096c6378cd489cf0294050870e88db0bb4236877b07ce1c9a236c017005202bc23687450e0a1ccc398873b0a62068c12d854f0c461494343867b0e8511b600b8029015e03a423684e707ce1c8a273c09f07ce200a236cb3b07ce07743f442ed84061c6442c87710fee1d0443187df017e14c40d182e904b6027c6388d34835b1ca4399817f0e85035e0a680c505920b1c15b829905ee156406b82ed08fa282c40989a112be2894408820104b6027c69a861708da13ec2b28563096227f411c8a2119ae24340d6868d010912c62678aaf09c612c463581ee88db05e42cc89fd0992288411cc53104710bb606282b702be059447d82c711ba0b242ab40d782be035a11cc1a305d9035e06282b705ee156406b825d04d223c206bc165018a0a6415b82c705920bdc2ac830501ae11b45038959133a08e447d446d83620a64694855707ce268c5068239817e143423640d78a7a031416482c7056e0a6417b855911d208e4273894712c2237448f850d0b5602fc2a08ce10d6206e406b44e789ce155e1f388fe8473031416382b705ee156433840c585ee156418885010cba05640b2815f029a090412b86c111a2156c2c280c5047223a42ab8671940e256447d809f017e23d22abc5310aae251c4b088dd123e080428685ab0342150435382ed17fe24da2abc4e7119a23c2273c0bf11fa0f9c5064239943a257c1f38a24818b161446885630aca13c427e82f70ab219740ac872b02be0534360831104ae090c0b28501018a08e455784cd119619c211cc55b0a9a0fcc2c8853109c6128c25682391252245c4c2895311ca06840bf84250a2a188c33f843a847308e43a689a90aae240c204c0bf025108e615282a1142903162c282f70cba15643958311048223442b285630ab61534278815902be053412b824302ca140418286cf155e242c1f986c101f61c6c204836d09c607cc256823909ce1d7c3b080c511d616ac47640c5815a03a40948bc316921d3406283fc8ebf0a9415088f88e9b1d8420f80ac89cf236447088e711b605fc15186f88473080c298823909ce227c17480bf0e9a330c3538543193614244a6474d8342068c48e4623817e188a273c531127a24444a581a305da1a9c64d4239847211843a68997134a0a84273474d919220a211cc2390342068c47e89b28e370fcc29883510052005c057854f0e9a1c6c0d087a70e52244c3c4474d8e4620dc382471b8e361dec3c389130ebd1c6e05f84610c4613a468346cf8ac6159427884fd099a232c2c8867186a200a400b839d015e153c1e1458585ee19742ac872b0622090446884fb0aca158c486855b02b2057c0a686c104ae059428086710b0a1334465871b06a1161617b85590a0219740ac816502be053418882570e561b0412088d109f615942b1890d0ce2156c55783f309c612c438d835108120db40f986cf121216144c489051476139e04f84e68d9f26643a689ba8b0b24243b08585120216ac483458592121b3c2d5858513151b3e4d389cb13fe1b3c4bd471b8e8a21cc43a871b0ff2244e1528584921b132422f490b8962138a484c2a10546262a466c8cd11fd23f604f88f5993633ac06a48e9932a268448688e913460ab42c248d185ee30dc0ea48cd8b560ab43b048cb89620752464c2a10b09227e48c890b18a11616286809f0b0a326a414cca313351d364fc8a13129e23d4367c19f08c119c63388a0911fa28844ae89c1143202fc286809f105203542d585e91446331c2ad86cf043205fc50f46718d82267a2acc26b05820c420d5c53903560952272c4d50356136a226c573083e1d32220c49909c21352001c1dd089a123400180010ab110f621e84e508810bae17586708caf227c32b48c3827605aa3a6c74d0d7522fe246873e917b28f451f85ad144d18f631e8cc4916b1a4c35b48b383ba324a2a2c5450d3d22be5228a470b5a28b2450c0a50d89227e44f89ef0b3e27b244fc5a70b4627ca32bc9f713e216b44fa40eb81d61882320c601039e137a317c1cf0bf118062bd857d0efd0a161e38573050908be291822e8bdf068c262867a82530ba42f781290c0218ba1f5c6410c7e321432b8d4907d5225e2a98286912b09cc0d281c0912734043218c0a8fab1f5403244c1807204241e684c0911b15ec2814829813e03546758aa884e3098c2858cd5199208b205cc2710a3a02e462b47838916332411a46bf85a2333a318c51d0c6103d607a828e8463147413882308d130b1418846618596160a30ec49306c21942303c61d078e2b62252c15100f9100645788b30b4a22d2124c48708010176240805c841b12bc2cf883080bb0174303820d049201741048ae114be06e45508ab7094a02742258ae5002a) (ReplayFast.packedGroup 6 0xc4e2d387e508fe1f9a0fbc0cb01d6008c1a4833f03ee0c4c231853508fe180426d81df157d118e17d882b106a017427084690c02209c2628ac08627128c29b87290c010bee17d85a710f612bc3e542fb910612bc3e9428f860607c20fbc0eb0046007c19f84630332170404180f503a222142d885a710c627a444541d180461cac2d685a313d2221a07ac023106220b42cf85ab106a27a441140cb81d6008c06580f483330d2419b847f08f212da07ac347003e0cfc01481d10e8a11d43da87cb14a616c42d387bf0fa61b0462d87b101fe020c03d8ac911662d62065c0eb0196112c0df81bd00460d241a38337003e0cfc0148199096e11fc0c7808301ea04b414741998056005c00f833f0c72158417d8083199e06642578742819703ac01181f7037e06f422584a306920cdc18980cb097515960578adb0e91032e00f833f0e521d0c0418135028a2a9c18480ca862706fc0de805d09c212bc18984ff810a1b62189c01f067e020c09a8ab514b22b046188ab883ef112c1a4833703ed063e04285f081d70d241a383370632063c139856501d60c44127824705ee0bc42b6821f03ef120425b40eb831e159423a8305068e0c4c01481cf058e0adc07e84ff17b22ed444a846317be077c249836103ee1f6439880eb0c1d118e1a48337067e138426c8463096d13fe0c7856500460d2419b801f067e0c3427f84e1096e11e4231843f09b205940a881a518d113fe18683050f6e1c6c27f88b316c913fe2dc81df09fd11d61a48337097a11d426f4565831e09cc01580170aca0c4416282c90f92017427084ab0c0206645608cb915391d161a4833708fe11e425d4565803e0cfc17982f705ea020c2b28743810a1bda2b2c4e1095e11a43e287d30aca1eaa394c03d156d063e0c787a1047312bc3c0418f80460c6c3d387a109c2063c3d1859f0b561ea43cb82f70b3216744f4854d0ace0fcc1ff87570f161e4c10180c70e52090412b827504d6117c38487890f3a326c353823903da1e12394c2f70622057414c81290e51063e3d087a706920cdc232847104ee12fc3a1818f06211d0e163872907ce0fa43cb83b10f211cae2d685af10bd1c6e00f833f0d9f32540a680828d671fa43f5859f0fcd1a1e18087b6831f1e7400f833f05e60bdc17a87850f52063c0418565898a159233ac241193119c63d385a30f5116360d2858c8c9314dc2ad877e8bfb028c5c542dd82b20b722f8c6ff0df616b437245c183be15922a0c5410fb5163e2c787a68a8b151443a458f8f1a16b43d1454590e616b4413453b910621ec2d3882a8a5f1e840bf87fc8a5321fc43d85ad105510fe21f885c88b31bfc0ad8862887f21fc2d5887a8643038c05a427b9106169c43d42659106168c43f4237868e00a40808113180604245de422b8a520e3a069c3630005032e40387390cba0a845be87f081870fa440d407b8f6a0a6c3d7402381a604fc01c80170052008c03d8beb198a175c2e98b2f0c0a172c67a81b900b601641c180d1000e060410880a3016a2e9a03dc023027e01ec04e84a301862fcc11b8b0e818704fc6078a8f166d01ee09f803919562dda011c0230196021409f8039013a099403285bb0baa17446428655027e008c6808c3b094600f456b842d0c821d841a48347066e0c6401484e10d7a12dc5d3856f1a22044c03d8c35082e030c071822a84cb2a3c09f4237900216ec67a87ed0b9e174428981b50c8e195444940cb82fa04fc01c8349068e0cdc0158017067e30bc5748ae516ee02740328b37094633d436a87ed0b9e174c2ec8049085a144c0d881b50c8e172c31f81970c8208dc623864309c20ca425b835f0a46160c2ad80cb188108de5718ae7064104fe6128b2518023072069c02300d6021205dc0df04f5008e3388023017604fc0698ba715122a2c017801f0e1a17f420c8b4519622ec209fc4730ded034e338802301761bc437b847d08ce120437d86f30da634fc284842503721a9c35786810cde11642a2843e81772c9435e8afa804719c40158017003e00a404c80e30d8e048c36980bb04ca034c2f385f119421acc01186fb07760ea41da86ed0dd61ba420c8c728247120437b40bb8d8e02640158017003e00a436981bb037202ec5f58123018203542f385f119421acc01186fb07760ed437686e90832163a091c3570056005c00f80290dd6048c1d283a10c921bb437485d107ca1e3a05dc6c701320c64014822b0d3e1bec01186a70d521ac42e08cc719661e5469c80d50dbe1bac05d8237017e082429d83a1073a1b443bf83f3027e153429787028ce300ac00b801f005230bc59b86710d8e1a1c04c86cf0da61a7c33a81bb0df61bb401183a50d621bac6598d388d9f06c43f6467581321b1c18c86d303761a7c37d80230d6232cc33a8d3901aa108437580bb07e60e7234fc47d0ded1a1e3f18c248ce3309407187e28cbb1ce440382a51061188e1b6805f07a62ff2016c187031a00b22f5cc4305360aa44b04127821e049a2c2c3d3088d15960ee8b648ac70b4c4404557858a09ac60645418fd216b43f3452587aa0db446f45118a16150a266c26519b50d3612d809f0a220ab41a6440b818208d2062ccf900cd0086062830f099a15940a681790041010e205852515fe2edc5a581b900860d7465245258a4a2eec4638b468a4b0d5c2928b03169e)))) (q (q (q (ReplayFast.packedGroup 6 0x1d041df8029002e0ec40588631059e1cb212bc74103e61d2c0128349066e005c18c833f0052084412b8705015e0b743a785870a320e3c2bf873b0922028c5cf8b81079a0fbc1aac7b30cd50b7601282c180460ade2b98c2084af07cc1df874a83e7035c39c8025004616b42d885a70e9e1d043a98587194e316c14c85210a461c9c39d873304e21c143a081610d99035e0f980d7004a008c2c38c4f10fd09462d2887a8477146c2a7420d876202c20f9c0d70f92035c1a3802905820b1c15b82c901fa03d4093874881eb008c00b8029015e02dc0b183b9087d03661798aca81af11f406c802301ea1c6c06b82f30f961efc2d281f3099e1f4a0f9c5a50b561f4c0f887ce81eb036427f40eb817e1e0a06cc0d9004a075206cc0251842008c16484e301b205942b986fe81b300a41638347056e03f416482c1061a017400b801f03da036429b84cf024e074c057845d088903663a7874b0b561d0205cc4030df9015e00b8029015e0ecc05b4025804a03ac02b820d09c203d40f98022804b02e4075805701ea008c18d8319004a0adc26f8449195e08ea012c0d9017203ac02b820d09c203d401180250477035c0f6c1ed0476219c2cf8862847716942d5888a83db221444385a110bd035e00f833f02ca1292012c71b068e009400f8aaf1962035c16e40d981720a640758057041a138402e80f500460d241a38319003e0b0415a82c309be08ec0f9871b03da094412980d9043e15342b68aaf07e632c409d816504ae1f3c2d5830b87ce1d2a12bc7710e82202c204871883e707bc2e087e90fce1b6c2d581650fbd02e60758057041a138407a8023017209ac1888c0d05ee1c6c2e086b2817303d4075820d00ba02e40f9823b86920d1c18c824f05ee0bc42b6821e83e7095c10680b9095a03d433a84e103e608ea12bc20d01ea19d4270830a817302e40d880cb041a138407a867501d6015c0118257061731b438d425783de17043f087d70fd21f9c0bf85ab17b22f6c5ef8b5100960ff2075c20d09c203d407580b90362008c25784ab0616127c3738bdb17be33b43cc865880af0834270805d01ea14d413b8057095e1804606871b047717043d54057841a14d402e80570a8e1dfa02bc20d01ea11c41a48337097e13841a3801f00ae0adc2b68021155e32c40f785c10db508361a48337041a12dc23b823a80af09dc1a483470a02015c188423b86920cdc10684b70892112c07a8257004610fc1aa8cad02c608ea1aac349066e12f416382c1004610fc0b1815110fe1ff438f87490eee02fc1a6425781ea09d4135830f0477008c21f8347002e00a40ae815101f21592106c7c901ea0d2419f82c9041a09dc2808c0d0e36136c2e087e4841b03d41648675017206c425984a306360cfc242820d08be1cdc1798c0d0ab2095c13a87fd10d60c640bf8515087a19fc32685c30d52086404c823b107e0c4e290838e8477028c2a18720841b02e40d884b301ea0b2400b802905ee156c2ac8311019609d444080b510d61ff438f883f02fe17f207ac0eb105602e40758461105a099c296802306aa083425184af095a1384418882501ea16ac283876510460c4c18081791a5a209c2b383ff03421094403881f0872080c11d4313803e0cfc18987da88c311f4075882a86ab03ac3da430b8056005c3cf423b85d219bc063823a831f344c0c743018636132c406427b96fe02b211cc0e9177907de239827a81d703ac011823904ca07dc23e846885f70bec44585a910c50bee2d785a310cd08e6075830500460d2419b8239096e09ee23b8528847302e407584e108fa008c18481f5060a0c6c2a08c5302f234b42a2854d0ace0fcc0d0823704721cac2d681d107fe1bec409877910a2056c06381290e9508e644286ff102a218c0ad814f02c21d3c3bd84610e4508de2d785b11109066639588850b62218a075c0b9004608dc07582090a46066411c877f0ab60bea0fbc5a703ee1f4a11cc309154d0666104830503620cfc16786010a72093c1298537088207b41aa40eb817206c406580eb0332180452c81b9153903ae05c81b1019603ac1848022846f008c29a8301047208243008309162208dc35080ac847314d405c81b10946008c06587290c020c24075419994ae06e454d40eb962206e45ea40cb8056005c22581968173008c065819901d608e41da80b904f61e4423f883e817314d401582090c02315c225830b017212bc3d0430b949a1d1213dc48304f50c06559860108c509ee29a801700521e241808797077e1c2405a80a3061209ea180c5a90f420c2c3d4427b972a29f4300423981d60664065802304720c2c1808ccb07e621ec13185b110ba316c1ff8777109e031c0d783af107d08e611c80eb0332032c2518023063609ec27084af101a1f2c13185a710e221dc28484251a0610e213dc349066e12ec0fb887a847303ac0cc8023095609ec0cc84a3063214dc2ad8729043d03ae07587b501d60664257882a833303ac0118239033212042944469910e168c442446386122fe211cc0eb0046163c23e87a0819703ac011801f067e032c3c6878504721e9c33885af0f421e5c27089e9062508e606587a1019608e2189c0830b8108364168835041a20aa0fbc5ad0b4e222c2578882819703ac01180cb03ee1f6c18981990a810c4e01183130fd614dc300805d0fc9) (ReplayFast.packedGroup 6 0x56437d414990be02ac4168155061504ae17b87a4819b02ac41680b9110e0bdc1a380290c2e062c0668721029205543bc80f90e96225c3d28812819b02e4443812b017e03043bc80cd10a104ae055882d0ffe1bec0ac834d0e9502e605580230b1202e40f6812b0b3e20b40abc1650df5052e1a48347049e0bc429f412b817202ac41880230b1207b40b286fe8173008c23e83bb10fe168442e40ab80460c14055858904ca0eec15e40ab8156222c01180b9060a2214131814b10de1424095867902ad04ae055888b004602e40cc8305110a098c0a5886f074a214c284852d13d20bf43bd881505c6080c063861f004614a409584810b1d055e29484c3099e13242a08545034619ea095c5290342067c2a283010a8102e6011847d07760ff2055c023015602e409584448297008c18281f6825702ac1dd80b9804616b405c874a824f049c26484cf0a8a068c2a04127833a008c18d845f0a8a068c0d085410d0e163a05cc0230b5a06640ad86fa8157008c2d68305002e00a408082ab024e0264115852903320af405c80ab015e1c84058822904c2204c10182e102561de418181d1073e100c66b84cf10a21514404820c825702fc44b846d0c5902ae011822b03320af4182852901320aac2d6814b0ef2055c17180ab07461ffc0c788510402096469a88130a66031c30b85670dfa330c2fd817907e604ac0f0854084570f04080801700520ed4058420d8a8203040d18cbe831f02641558101002e00a43ff80af04b234d430b818b112e052c3bc4127824e063c01181990b5a035c1cf87ff0766214439080c10699063e01185ad02af0fa44204127821e049c11d82ab00460ee4232847f08e215cc2b883e90fe620ec3c8883904b234d4212817f06fe186a093c101047614d40118349066e0cfc104851d046218c43bf84910a6a15cc1f48109107e2e1c238864081af0c6411540c389ce1fcc04f8714804b008c01280c304ba308406b85731115035e012802304ba0adc61081570202095c10683470052168c40180d70e46027c5cd812701f204bc0698b3e81af063c01180c304ba035c1df8264856f097406b802500460adc418426585f620d441885a1104508de11b882a84bb063c28c825702ae04040128349066e0cfc2c3857f0922049a12bc20d031e055c0808017005202da106c18f02ae040406b802500460d1c0148257081203f42c382cf024e097410687b50b521efa106c01700520efc10642578046030c12b818f08fa099212bc18f0a6a082428e877f0186055c08080d7004a008c1a48337067e20d441885a11046095c61084910aea1d72061c18f02ae040406b834706360c6401482dd058220c4061851d195e03f412b83e7104502de69d80b68187035c16e82c11062063c0ab8101004a008c18d8319189e0b64657851b01850b760c7802507dd0b0601282c105b90ee61f4883e85bb055c0808017089200a40c782dd077202dc42283e510c602e409342dd85ba055c0808449002e00a405780d70e46200c04f82a7172a0b6437e8b1b024d11260c781570202008c1a3831b063200a428e8caf01fa095c222c47d07f910f61f2886287fb21fc2d7885c84af063c0ab8101002e00a41df83b10162049a10ac5230c9107ce12b8694831f035c0c7802303e6085441842db87661c4a0c7c1570202008c0f98199057a02e462c82db03e6055c08080d705b2063a16dc1570202008c0f98199057a02e406b8025024e08a40c782db044a074a11cc3e90dd1063e0ab8101004607cc0cc82bd0172035c294801f067e08e44f484cf031d08e61fe85ad102608e43bc43fd902a08e43bd422986360c643978229195d02e61a3802901fa02e407c42bd88d216b42d3888a83e70ff40f9802501ae008c2c382cf04ba169c3da425d8412148c32482cf0fa507ce0f9825c851314dc2ad805d0efd07ce0ab8101002e00a405b852101ae0094011857f00ae156c12b81f3104509760ab80d7004a0c6414487f104ba14342c3829919361aa466388a10626206a144c0230b4e055c09380250b0e055c0808347005203f414482bd1636332c3e94239853a08e2074c77701d2203a204c5230ac20aec2c043fd8046055c06b882d07fa040401283190b0e1024290838f088a015a204c0250b0e055c21e85610812111616787ca8813040400b8029016e102221ec0250b0e055c0808017005215fc29180b708120af43e5440982020d1c01480fd024d0ff612b885f0a6e156c1fe805d0efe14841f2884087ff21741fec5b110f5095e12b88670b4e217a12bc5b10b52221a11bc8830b5221720f9c5a51069055e0f9815701ae0b7441880250b0e0b4c3da41578046009415b8156842b009415b415783e6085411b80250b0e0b4c168829900461f2c3d785b10b4e1efc3e98c5b194e1d6c29087b904e2055c3854237842a07cc011823708b1085610a847d10fd08560f980250b0e14642bf856105a20b4c12b83fd07fe1f0c16882d30f5e0b44169851907fa0a6412c851518421f243d8847f0f021b9c10a848d0c2e129c0c5868f192e321467243ff83e600942c382d30a3215fc2ad87d287fb0c6c22884791a55095e28c80250afe161c169855b004616a43e941f381ae0094011873903e61d2c12b85af0b521d3c3a983ef8a32329a12bc0250046095c15b874e84af095c39981f30e96)) (q (ReplayFast.packedGroup 6 0x201c389850b05420a1c69b819c80af04b440c80570b4e2014138872480af1ffc40985170d8a34dc14340438ef21d942d3877c803f055405080170052007c021805d077a02bc1d78057018629d40a780e880af01743a44043803e05540528417014615bc01580170292008c10b853b077a0ebc02b83a50902119c23980c3017220240cb807b095e02741f08043020a10d457c8283168504160828af1167a2e4c53c812080f70b5403d40b9909221042d3881a80f700ac00b819700f6027c5c4401f8046028c1058149014a085c0aa80a1052e007c17c8293017218042be816103ee015c061810914ed007e050801f067e020c0424155868e00a4050814f01f1052629a85190efd01ee03d87b0820b2e3c0828bb8825b032c399829d0fdd032e153829b0e69028e05180b9813a021405040a386920cdc051846f08f6120424184bb1a96032c09683bd017104b629b80230ab618041018209025a08fc1398201199504b629b81c1037a00a400b80b501420d1c0428155025a05220e0c349067e07041bb858c82ab0d1c014817d037a04b409a8adb0e4e1c140758732819706c4251803d158a1fb452f40a38146128c0aa803d158a14dc2ad8203019608a4088cc0f14bd028e1a3833f01460f041d583bd01721384282828f081902e6050802302be0832051c4a30a6e156c1018017005202d408880b9096600f454187b90f5e028c3854111822214dc2ad8203013e12bc297886a841312bc05082d302b605640e88208822300a429b855b0406005c05a80cb094616242b780a104521804011822b015a2e3c1c4811106121cec0ac881a845708ac5c48b8d19820c241ab83750cb2192c2d9422d8052005c05a822b15e22e34660870c84570e2401d841f07d508a601e8aa0842f1d4c3a585a70e71085601c86a283e307c444141a1842a219c0d0877c842b08543b883f50ed908561fc83fb10990826106802284070c6c18c82088403108c1064157814a02aa091c43f004502e628f8648814b0594050c1230776028437486f700ba02e42908649040218ac01140a18402048c1dd83a5077a028413082630e41028605c80a1014a147c37840a584021bdc01180a50b4e11cc43640a58dee017405c864908e621c2050c6f70172080c05080a501461c140ab870a8143080c04c842d0dee02e40158017042a1ffc390852301421d2c0ab82d1045e08cc1368194842b080401185a7042a008c10085a7042d085637b805d01721c3c10a8724842f02e405087030d9a1b7c2ad86be84071bdc02e80b9042e1bec11482030c9108a601182010b4e1c0a10bc6fb0a26080437b80b90a861aa43588cc71966350414c82a7042e1cf40ab87ba842f1bdc05c840b19be1c2a104c20903db148c28141d18ab62e8a091c023024607b437281d10ddd08361ff882a83db02e428c81ed0ddd080e29186de8403048c37241ed82461b9405c85a90dee0a2438141d18b621bea0a4c01700521cec0588ada824707b4100826b062202e4100826b033e1c0c0f681230dd20524366834706320cfc12682f517ae1b441ce81d10dd5080605c81230dd214840a481f683db07b405c41f7802e0c640148217071d07c6128885c8293052437b41558a4219220a4c0b90596337c36c4123824602e40aa81490dee130c05c855b0a6e0c6c18c805d0992140c379851f0a32148c37886fb0dbe19f41728c9a83db0b2436c41558e061bdc23981f10dde1bc40f686db02aa17bc23386f282ab0eec37d86810d4e05540b186c683db0eec37d81230a1606c405c855702c61b7c0f686c70916334c2fb41f18046169434f86fa8247048c36941ed8da61b7c0bf86f083a30fec64141a384d2098441640ab8156008441841a187ee21520cfc2f70d11067612d822c83330c5c30e418f8a7a13a20c5c2691a7105e62d0826e82af0b4c66f415584d214420a5c1e70eb1052617b81f0804315bc010409b8c06026a095c0e107d903be63280ee820f121c21940f5820e149a05cc0210dfd02de278838e813f1b9c3c040218156027c010847d1055008604f802102ba0ec40b282390d99008604f80b9068e0c6419f8021049a091c17b82f505e2052c1868867102e1df4208851d073a201442a82a31549008604f82770622005c01480f502560b1c2ac80b7058e027c11d802107ce0f8c39d4021805202e40158017003e219c01086ec8257027c095811b0f7e08ec1f187b882571efc1f3872c81eb1f2404f827706220b1c2ac80f5047620dc3a441278aee194a04fc023013e16ac05c80ab025620d4411812708461bf2093c023013e16ac055812b1046049c0a786e4824f02ac0958023013e16ac411812702b61b92093c0ab0eca201c2a980230b56208c39c865d050e18b41f4881b05b60ba410180b9015620d40118529024e178a095c023013e16ac05c802b002e007c014812b03da10fc37680210f7d04ae01185ab029204041a3802902a205940b180f90da21c0c363815502561b820aac0bf05ee1bdc1018553054a0ba414381290c5a0fcc2f18aaf19ae133c37981a30db505260a4815d02ca1b320a4c02b002e007c014874102b21bb2066c2f104d60ad4188409f817202ac416888705ee027c13583110df60b0c3a5816507ce217a04fc7ff015620b404f82ad02a9027e055882d0ffe055c06681490e420bb404f81558e96) (ReplayFast.packedGroup 6 0x2c2422580650b9e02240568113044e2c041048291008502260e78219004e17e2026c04d198a173c2ed80db01121ad45b1408981b6303c039c44315dd013606d8cc50ba6172c2e785d70b7a181401b809909460c5c0268b1f009206e458b8175030616d40c08515017a096c06a85e70bda17a43378cc70872350427584271a3a0232026c04d0082036c60780e309c212641b78cf3011233142e7864700e6136439b845308b601e4598835f065101e6028800f00360dbc04985950b22027c281838d044602d2039c04f001e006c1b7805f03d201cc03c81250256046c08a80ad01de2c02026cc0f09c212641b78cf301b6022466285cf18ca022c59885c9009a075c0e180830d22047c41e8b00809b33142e785c9092e12541e3817501b6303c53080770bae16f438385d30132071c13e804316020424140809b086e01340fc4043825e010a045c0e30b8e04ec21180dd0d1a2c040eb8c7b0212072c1408c8b015902260888ab6809b05d401b8317036606dc02685b5011602240cd404d8c7e01340cd838510ad026e66285d5190a175c30280370646317c0c28387070a06dc2768d2080ab01540ab809b021e21f204dc0db1739015604d80db02ae01545b1882f0b9e00d406d8133021e0c5c58f8bc7009217ca099c1c909c212641b78cf318ca0c5c58f8ab717b62f1c024842b010e1f042db85b504f6047c0e281cf01ae15f42bd85c91976140c60f8395108d01560ab809b01b62d8c099882f0ba6172c01a80db062e2c7c0248054826720bc2e786470266036c270882f0baa32140878c1f17b6076c3b98c2483b715bc06b80ad0aee3092099c0db0392138424c836f19e62c7c5ed804907aa04cc11541c988962f6a0abc6bd0137036c57b8b9d005e012406d8a851502128c2618c0f00ca1fb467a86d50bae173c2e981bb036a0e1c1c285bd0c8e172c3218c131a160cac060832f06be0e4c33186650cde189c21d81db08520722016c157005901560dc809b00a908ae097814b06de10ac211820b0e3a1a6c6a18391072a0cac22985488197032c05642178502345205bc4fd016d06be08f804283471654082c55b080a101c08281d111020f0a082c2d30c51007e082801e832b0f2426c40e1839e277a06dca7f151e036c070835702262c4410b8131805e068a06dc1af151e03840878101021204c401f8a691802036a098cc0115e503865478c0106ae065403340db807e2bac52c8afd00be04bc625809102320d0409880db01c208a609284b08433089408d8cee842f044c0878109151a2a645ca420d9182056c50d40578572015a105c4230b22276a104c3d91895081e112811b19de02cc0138383063a18ba102c117051603ea101c22f0403004c4f5410b893a042a0ffc49314d507de1818a7a811f04d4047804f019d07ce32d81d71a4e162439b41c1861a07020d7c3570e2206ba0f8cce31a9906be1ab81af173233140cac5d10329070663d84b0835f0d5c5828625083e2f820d6c11315b9069e01b8a668347106435d41a18b2a136a0cac65506f2107c592418b878e10643338d1082ff333c05941618b06055e1b5815682170f4c074406d821601b20abc3d3094203a20aac3870d0905262988533064900b61b58cf318fe03a200bc017005904b600b86228193005c0644125802e069a091c0171631048600b8864820b005c0ff40f3802e1572074c01706a1035e0e78cd08197044c43e40c38caa02e62e886090fa902ae0ee80aa815f1d441bc40ab85020f3c0928c390bba17d430480f30012071a052c6dd088101b624983cd050201b40cc40a38a721fea050c2f71995027e63a84b080f711f41e14057889618ba021c1151a8900ae24981df06661ada014c205040e16d2012cd4510960f6449a40239182226415088ba80430bcc120826b04e63154634401f802e185455e859a802f009400b80ab0042007c00b8023076a2212011c017003e008c24083b70f4e1c8c239886f099a1a9c35786a90d621a043378cc71966119c43a84250cfa00a406b83a10132062c4294029802e1e9c437850904ce200c0bf82190df20b9c21d40238a7a008c1d7801e8047005c091401f802e008442280a102ae056421e874e802f028c00f801700ae008a00bc01702b2028200bc01f01460284011801702be0f040f940178046007c0518349068e00ac00b833f005201ec20880f902d6010c0f8848308d611dc1da83a909aa02c40d085c5032e0bbc0d6809f05922b6a021c01f0146010c03d816b004615bc050802b002e00a4240847314a20214257871b032a155c05781f7013e08b4549407b804602840a68057846e11f40f94043803e028c01180a1068e0cfc28c81f3029a1044050801f0146008c28c81f30a420c641e1839d04860934188857d14a1007e00f8043059e0ebc1de80a1002e00a402b822f02b602c202bc023003e0eec02180a306920cfc120823f04d614ec2578467013a1d1c27140438146010c1dd80230fa6169c3e54043803e00a402183bd002e0ebc05885c5014620d4389881b0776068c1d2881f0182171441680a1035e0fec0a787648087056c050401f8142056c1de80a3014a007c0218561075e1cec39987390e0a145c065819d198e1aa41dd874b042e2aa2021c3af0186007c2b0854d014a028c05083bb004602e402b814f0085015e02b882d0fe2))) (q (q (ReplayFast.packedGroup 6 0x1214021800700e6023c2b7803703da02140b9801700a6128c0e58499030a0d045c284d300b608fc17a8077008e009410180fe80ef105c20f87750801016e27a867502e6156406f83110402090c02d839d07860e0c290807709520e3a070c36f153d009608a802481ab0db40e240cb88960382064c3d304150316135819e814714cc32f40998a62041a048c007000a13842258073011e09dc2808c0d08d6135a047c499039e15ec5c28821030901ce003800508961384021849901ae334425b83350672061406c807280ef33d404c40738d8214042ac83110ede2084100824304ea13f41ce805b003e352c1e1405b882e057407e805a802f094c00b405b80a6011c04c4053811e30a41b38b66808f200436185cf18522d9c5e580590b7d00de60a8bf9182e044c0c5401f982a2d845fc811306ba0312003c007000a0dac00f84e1093206f42378194803f001c1b581fd000a021402184e10932011c2ca859100a600dc04980190b060acc25a801f02ad014e2c884e109320dac67980050856128c02181cb03a21b0402985471599014e318805b0365011e042804309c2011c0928037985e2dbc60e8b2f15aa2b4401b4047800e0dac2708737093213940fe8005010a112c0398147008e12dc28c86f502c1011e1b5833919120e9c0c04017849e07ac0514007802e010c0fe80d5000e021427081ed024a1bf42ad8ccf13c9005e0218007010a138404981ec800f120c0028043010a07f4104842b0896138425181cb0a8e152c003858303da158400c80d50a6a0214023803f01c6279403b80850776061c065816f0152032409580170496014a023c63113c9001e0028043010a07f410484a30396035424c84e10a96112c25b8335000e016c318833d0a8e14d421580e3008e050c03bc1150121011e24c84b7066a0934125804700a6059c05480768287152c003805b0c62038c0c3818d02560eec0b7412b8192050a06ac0ad03222d6a003c12b01aa0934003420989c2229a0fec4e1000a073c0f9c085114d07b66178b6f165e01bc61a40a589c2126405241c982260722054c201015218c20f3c1131111076e27984fb0b0506de34684d1036d076660e86bd174d072e01e8ac4839304245df41c58276211a0e1c097019d070658a8b12836f108c4ed41b397f21af45cb40d195b603420cdc397019d065e0cd8201032d06765188967054a285a0cdc20119dd065e07b8ada83232a340378b12830b03640394183893233cc19d857d111906060238595082905c61e8858482d309cc0464157919e234c2d888c482ab15e42d085ab13b904ce3c78b20826304bc07c412b8d8201ca009c01303210496462811f91a6169c46b409391aa234c2d688c480c301840494007800e159c14684e509f104461068a2705362842078c12f0fea03dc1eb855f041e07b410040ef92da25ac2cf8968815f02b454681fd06b202ba06ac6c106623272068c5eb128e255414f8948819705a45588170818315e44e989ce817b319c6548c791319009e01f8197004e0c82055c8af1456290c2d18a28812302442ef80fc8137283c4df81f513f501de25b833b067a005a039c4e503d6136a02dc8b90bfe0a7c15488b680b3044c056404786060bfc26d4045948228f42d38a26800f1b041988290800b001c021800517c500c61818cca800b001c0028043182a010c5938ac3158e0a640dc86e3086200c43aa85d70c0a05d40c085150ba618fc2e585bd00b2016c42b8045033a096c1c28617198e1a740ec849710d100160038043015a2c9c60a80310eaa175c30281b902ea06041098ba10422174c31f85cb0b9e319402c805b10ae0014068838301e202cc08a8bca800f010c0038047160d01be1ae8130808f001c0218bd9008600bc0238a7317c9011e0218beb0d7a2e342e38bb7083e20cc1bd40378d7a01ba003c0370136010c03980bd00ee1af4055841f037233142dd805b162a175c67a84370862001c02286050c660e141f283e30302096c11a85e70bd2331c3628ad5008e1a74183827f055d02f602180ab083e3072055ccc50ba219541bd409f86e63072039c04300e6107c59740738086027c5948cc50ba2195458e84e10bae192c3838a5d06de128c01e8b2f06e607cc1968b1314e22bd42278aff0212321c1c18072813f010c66285d10caa0d641b98b2e813733142e886550ba6172c021809b152217845b7409b95da069c597409996c22fe45e280ab182d024e08e8adb0d91023e1ac835d16d10086010816e811b073c67e408b896a03cc667407981c60222039c0dd06d6038c08d813b084602cc0b5821d038101561b784d903ce023c63d404d869e1d9c03181550fb9010e0218055009a036c071807900e6015402680430986128c04c80e3011601e606d81c917b62d8c04480ca8087015402684e101b61264251836f01c6010c58f872903922f6c0178089085602b408980650baa321403c81d703d2097c5e3812f022a1eb42b48d4480f30dbc67984db00f2307c56e8c248087026406d84a30986010c0458a5e808700e407184e101b612640468b090896022404981d703d2010a049c0ad08560dbc67984db00f22cc43368b36811b026425184c3011501e607180790d19022e024803900ca33d43f686d50b9e174c1c28387036a06ec32186470b960ca41958c1306be03045f380d48087) (ReplayFast.packedGroup 6 0x174432a85d5190a30240898b0b1875013e01988f6808f036c58e404581b62cb2021c65519da2cba020c109111100de5b6800516d500c601a810d191d00b6187830d04a900060f18369092602e426e85dd00022f0200ecc4101b630d200ac1df01721d8a009c01d002a00140168031183e30fc01c8013151a044c184879b00d1004e09781171662001461f81df0172351c3088bed089607e40e780d7036232ec0094031800a00740188c27018600da016c01d005a307c5e682b1062a00e40028c3f0212124c03485cf0c6a188201bcd0f06e500b600e8005005a00c601c80650ba219542f0402d984e2f2467681090caa1744099402b878e0c541b2802a803b0074010c49303be02e445a401d803a008405680050081008600e800500422fc46118b35000a303c6164021803a0014010801d000a005461183c7039e001422580d7197615bc01c8a7111122eb40848c4b17a10076002841d06b21b0c06d8c1a802b007400a8005187e2dc43528c1e802b007401b858b06ca00c400a81df092600b42dc40158d4a00545a94031806e0d942c5801d16c600540188bda806f00740028b75002a2fc40028c23198a173c2ed85d70b7a00841e38a71175a0d9c0ba81dd038e30e4038827d035e2f4200ec015000a00dc00e8043008a2a5c67640458d4a2d52021cbf5034e2de200ec015006e010c18a801c80870d6420e80050c7a2d5c0378b0c806f0054002841f1a1e0de432a85d1006e33145ee4037883e001400a80371a1e0de432c8697000a170424986b6806f2d940d38bde8063124c0f28843005b1a6426340238aee079a00ec49303e10066471891512e603ac4a84017808a005c2d885a91495005e0228a330b4a28ba00ac01d03e6073c011800503de021400a8085000a141400c8017024a05740a881731132351464188d70b161f1a00cc4b5000a14642c180190059008e00e81f3039e12d4225800503de021400a80850a0a00c400b811f024a105c0ae815102c617140b98899032e06c401180ae8063021403085190b0600b61b880f2804b045c07d401381f203ec15d80128043106c61f401d800a035c0188021005a00dc0f78165004a00740ef85771405009620f8577147d005600a802503be22c2020cc230cda30fa01bc57711a900c606b8005006200860108b6f18761a9460e4031806200b200ecc2d003a308a018c3090aee28c2016c0ad01b62fe460486a516b500966248b7b00de2ce2010c0db16ee110c612401d88862dd200acc4716ee1a94612400782a6056c1e14005806e1264251804303960074003805f09c200142158015096a00b428c836f19e6009409688810242048c04580310c7204ec0a5844b02fa108c06f81050786110439b839908de075c12a8cff017600840ac8adb036601040ec80670b9e107c1138bca8083184c4b7891101d6252a01bc007003a12642708031000a0dbc2518043039633cc22584b7067204ec0a5836f0856108c064801f1a86140c2a482550326088462a81b6802b001c00e80050946010c0e5802509321384018836f19e6112c6688cbb02760dbc21180c91a86333c0c9801480630dbc0f481a0804b00140658339089610ac2518043039613840e7800706de060c00e801f872a035200ec4e10932001c1b7801f01b20014215805f19e6112c00e8311048609cc135827504ee315400a86cf0cd200940b984f5096a0e7409180f307b62204078815d0785009600e84e10932001c1b7801f01b20014021831104d6112c1398c55040212dc19c8031193a09dc13a8c55004a00dc03e8151002d00de0ac8165029a065c05e4031825e04c40ac807c803b128c02181cb000a112c00f800709c212641b780d9085633cc0a581cf01ae05a40c182c504aa04d400e809701be066a00fc01f000e001402184e1089600dc02784f5004a011c02a855b19961b040188ccf027207dc62a801b008200740d881c1096a048c1ed80f702b6044202ac043000e128c0e584e109320dbc6798047003e001402f842b08961cdc092804503d201d40ad863900aa12d409180f307b603c407b8095032501560028007003e13841b7873703d218e40928043008e01140ad8075089632ec49980fb0391013e00f800706de0294002844b039e013c66581f708de19da027c005089610ac2518043039613840e7800706de060c00f80a5093233cc0a5873703d2112c06f8055037e064c09a804f072e070a02ac0df039e02345328677035604d40cd4037803e001c1b7846b0149007e002800709c2035c00f86c10932112c25b833919a2128c02181cb004a00dc0498047117a053c0ad83af077a03ec02a8189016603440d9405586de19a4041801b001e02c40d983090339011e20f841b185100de241836f19e6052c2a581350a8e1b0421583bb08d60ea41e0816b00aa02a422b811c803f1384021801f149200966178c1d07be30d200fc00706de11ac2204017919e234c2d288d6800f138424c801706d633cc00380d9000a010c25181cb0856112c0c28591004a1404188827304d609d400a801f110212d467f836b010a018421181a301d1007e100801f19ea0e0c2958380804b138424c836b19e60364215844b0196073c06b81830672031400a801d03260e6c04b8137081a058c0674017800e01cc05084e1002e186423784d6802f001427080910896)) (q (ReplayFast.packedGroup 6 0x5c425b84bb039e1fb435e80ad1102333c0d880270191005e01c8003013e01ac03b8011981e035a001c0390846276c1e2852500d6000c01681b9012202c40178109052a173c2e985cb0c7e00a2001c0450846276c1e9813b191203141a585251aa2000c0b88011096e12ec35f82d30ac602b42c1811d0042146401f80e3016a006c6588159002e03d405440118022011401c842313b60f4c09d801f191203140be834b1aa20db40b880a5096e12ec01081cf0b06333c28c801900a60eb405c8d3080a7057c00b86bd01b10046022842313b60f4c09d801f191203141a58d5106da038c0018171012600440bf84b68007027409f8c210ae6000a022c4230276007c64480c50a4a35441b680370132038c008809d00b100b609d8423081e014c022824b0756040409d8423081e0e646a880c5118600b401b404580a6021409d8423081e0e64080805b0a4a276c6a880c506da0fcc2588089006e026414c80e311de264c4ec89c3017e0112042c1010846039c461830f006d016e09d84231aa203141b6837700b6039c13988c280a704ec211840f0732276c1e98d51018a0db41f9805306ee016c13c8273002e2ab404240539326273449389d901b6275c35f89bd01d60454029867313861aac15f8aa90b06151c4ea40eb8b4a16a44ea89c50a32198206dc5a102f233dc08a40c58252031202dc05b04a9034601984f718220caa062c03900d6048469181228073001401c408d891a1c5a01cc09d0071020e4f182d7015901d60478b990109018e062808a80530c5c017804900523194058808d00c6304c18f80ed010501a6034800100c201cc0248b5d0d7a01bc03a80e30b8e015c05180f50159031660780f0817331b40b640a780fa351c06e40a590f20c4c25b4093871a0e2c223849b0a0612dc0e781da804303dc01080f1012600e406b8493005e000403280b90846176434980f306c2066426383c50b12276a01cc13f007203da049c0f70126029201cc7bd0071008607b802101ae00e4049c48d0eaa175c20980928043008409f40a58072077c06b4001800203aa051c001018901d6000807480e700040394071800201c2037c00100dd01a6000806880c30004030405580020152027c001009d024e430813e811315ac3e840838c8e0e1c1c28315023e01dc24783611a3213dc31085c908aa0f2c051406b800201ac030809d01ed01ae07b800501a2022407c809301b6171c07180a5021201ac55680ad00ae020a049c001011203e40308005084603440498361014e02942928589105e175c34b81fe814f001406880f701260d844794089878e0014068836501ee0c5424986510c1a2cac2e787d480cf000403a838901d5004608d82250022022408584468007019c63086368003000400180d70886027a021c68b0ba6179401a8389068a010c05340d382660352064c0dd00da025204cc10f02120322035c0f50149017e5568090809b351c046404b80be08a201dc0b101220f340cc400b805e0d941e38bfb00ca002c5554039800a3082001c00500d6000c01c8005020e023c011c573117d000e002803b0986000c2e3804b0222030c60781090099000e00280390986012c08880fd020a303c20d83c7021a008c00180ac8097012c1b18039062a019467a85bb042a173c289842f03c2191c0148149064e33641be867b01321a0c39f86210aa2193a029c2eb0229000e01d80e30232327c1c18003020a030c20d84c08007014c001406b81a63082029c06b06c6014a01dc0050076308401d80d381a603ca01dc143026e03ec08383630075050e35e80d3012900ee01d86ad0c7504de0a181371645050e22180928273073c0d4413781a62c7209ac11b091104ce2dc808a8177091405d401f87a2007a05dc23d017504b61ec820480b304240654037806e0162095c037056104a601b8606824b00dc56f40ad806e02b2091c0371589048601b8ae0823f00dc5514115806e1082088c0371665043601b8bee820f00dc6154105806e30f207ec037188903ee01b8baa81f300dc59840f7806e2c7a079c037182903c601b8c1e81d700dc5b140e9806e2ea206ec0371759036e01b8af681b300dc5d740d7806e308a06ac037187d034601b8b34819f00dc62340cb806e2f1a064c0371705031601b8b4c818700dc5e740b3806e2f42058c037177102be01b8bcc815300dc5e940a5806e2c02050c0371795027e01b8c2c812f00dc6144095806e2e82049c037164d024601b8be2811f00dc617408d806e2f6a045c03717d9021601b8bf2810700dc584407d806e2e3a03bc03717e101d601b8b4080e700dc5ba4071806e2dc2037c03716a501a601b8b6680c300dc5774055806e2dca027c03716ed011e0e7817a808b15540944043885a073201bc037008e010c01b802f01b6113460e4043806e036c60c803701b6001460d835b0172195404f403d8612349201bc6b9007a00dc04e80db15d900de35c8045007a010c04e80db006d01160198d530ea9010e01e804f01b602743528aec807b001401e804501b600f405c804280630c24018403d81b6001401e804f0d722db201ec04f01b6001435e8ba5094600f436a875519ea10b42e883830caa3444619805501ba0db4567813b01c601e4211811b17d205ac05981b9061a0c3c01682c509de016e0d284b080ab013c00280db0eaa) (q (ReplayFast.packedGroup 6 0x741e3801d0016106c00340018006004c2408000800f035c538802c8003000400880030042003c002801b002a005c0068aaf0b3a165c12684fd016e0e740038929125616b44904017800a01ac01b81cf021e010a006c001004200340ad82df12510056000800500d6008400a8043002e043c0ad891a802b000400280030042112c1a18d4f0cee299400f891b02b2056c0138d2d0029007e080803b007d006e035800f0372008c0808037007e006c00f844b039e17346a780cd0051006e00d80368047008c0108001005600c40ac80248063008400080ef02ca02f2015c023005614b4000806b036a06ec001800f000a004401082fd155e279c2ce8597049a13f405b839d000e255c4b2890f031e031c3e6402b8002000c009800f000a0044010802b155e16742cb8969049a13f405b815302b60e7403d402b80420004015816502b202f2015c021000225a4012c15b0029008e000806b03720084182830903ea02b400d80230b12168c2d3801502b62632011c30500020c24056801b0006003c0028021004616b437c80251a5a00540ad8990804b27844a182cd0135008e18280030042008c0128d2d0b5e281200dc003001e0014010803f0036165c32b81cf003f043c00f40258006008400080231a5a25040ad8a0080470084000801502b6263a010c00308fa004a005c00b003b00cc35e80f08027004c007400d82aa0302000c01100020034001806b005e01942eb8707003a22b401085a50b52106c2d088a71152228c692808b1156112c23f8cb4804300040068005000600744568021021e2244452815d11460c242d180ad14aa045c0954021805a162c019401d800a004455786fd003a16745af8505066a08fc1a18083097a143c65b400d805600f408780350002000c082841b078e2954093882f0b9e174c03588910dae045c0618107010e040c024800d0b91002620d83c714a9000603580090042226400084e300ba07540e9802f011a00940928039061e086c0df804080130004035802f021e008c01e400180d60014004803f0002043c019800b0059002601881cf00d61e3c2eb87070b9e00843658005113212bc44e804500060022022c8990372349444785ad08fe226a018c021015a15dc44e84af11310086007800500060404035878f0bae16f4010803301aa034c0ef81cf006202b2010c06b02021e3c2ea8c85001e001420d81ad078e02b40e7804314e20082021c011014d010611f80ba807f004404c401b803604b201ec01101f500ce00880e8805b004406e401f802201f200ec9e71a5a007a008c01101e600440168005013e01ac001800b012d0066035801d000a002c067400180320002008c011004100ae246857300d600bc39f4011805601ac001802d000a038c02b80ad006600440674033805600b402b80ad00d600cc015803f00060c5c089817700da0d3c3b580ae805700ac035800300c500ae035800f000a00f46078075005601da01ec06b001e001402680d6801f00b40104001801e000201dc131000100e60708000805b027400040298fea0002013c1450001009603f8000803f0204000401b825e000200cc36d0001005e4d689b10b5626ba00ac0ab002a16ac2d285b11471005600a85a90b5e293a00aca350b4228da008c0d50aee29ba004c08b097201da000c04f0002028c00180710836004400280550ae60022000c00100c2191400180710022001402a8573002a01bc00b806706aa0a1200bc0610066038c01f870107060c7a00ac011000a182c02a4011802201cc005806a8023000c038400f800a04f2004c3cd00c200bc02040038006018401780650bae002402a8413091a21840274009800600140344003807201ac008802f0006033c04f80d7181e1af403b80dd0b8e038c03280b30bae174c08486330c7e081c10b80ac800701ac3aa85d70d2e1c1c01c801100060bf42c48009002e124c0078019011e15dc00a81ff015a0c142d7832d027229c404a4019862a174c31f85cf005e0d841a9831e801f077c26381f906c206e40484009892601ac3aa85d70d2e000c2c4800f0012023a007c0030b1201ac3aa8017062a174c31f85d70c961a5c2e7802f001e0d843f6831f0c42131c0fa83dd0b65003e09d80030b1200e417e806b00221d5400b85d5190a175c34b8707003e108c29b80c506da00646a180270b26003c34681d7098e196c0fc81fb065a02b40dc8305004a024405081390212320404a400f8baa32142eb87070036003c028804b01fe037c0508109079a0fc41c18389012a039409a8091007a02b2013c7550bb20bf429b85990282006c00780ff014204240ef8d4701ea00ec64880ad088e06c4023401980d600e400880030a6e03141e283d5014204241f8838900be025407a817100f202b200bc0f30bae1a5c0044011813a308409f824901ad00261b081fe800704ec01c84230006138c251840f072214940358009013e02cc06b8049005e004414a85cf0ba6191c2e5863f01a10026211852500d6002406580a1181e005c05880450d150026035802f027600e4211800309c6276c1e980c51aa2007c10f8109052a175c2de801701e6017c0ef8cdd18ee02b46488009039e01e40d880430129005e2ec842313b60f140cc4003807204ec21189db07a60d2c2928c891aa201ac0628003013e02cc00b80d7013a) (ReplayFast.packedGroup 1 0x1e00040018018800301ac000856f005e22fc0028003000215bc01e800902090016001806b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19258 : (runProg 6 (evenMask 217) (s19258,get4 s19258 0) p19258).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3959 := (m.poolC true [55] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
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
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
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
  have Z5915 := (m.poolC false [33] [24, 58] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h24 h38 h46 h52 h56 h70 h80 h85 h100 h108 h116 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u22 := (R u24 (R u21 (R u6 Z1098 6) 21) 24)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u108 (R u100 Z1852 100) 108) 116)
  have u98 := (R u116 (R u108 (R u100 Z1858 100) 108) 116)
  have u104 := (R u116 (R u108 (R u100 Z1861 100) 108) 116)
  have u68 := (R u116 (R u108 (R u100 Z1864 100) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s19258 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4462,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5569,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2416,(R (R Z7696 u98 98) u128 128),Z2416,Z2416⟩,Z3465⟩,⟨⟨Z350,(R Z4718 u56 56),Z350,Z350⟩,⟨(R u21 Z1455 21),(R Z6201 u104 104),(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u116 (R u100 Z2692 100) 116),Z3784⟩,⟨⟨Z671,Z5037,Z671,Z671⟩,⟨(R u91 Z1597 91),(R (R Z6771 u68 68) u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2944 121),(R Z4046 u8 8)⟩,⟨⟨(R Z904 u22 22),Z5176,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z2112,(R Z7178 u98 98),Z2112,Z2112⟩,(R Z3206 u128 128),(R Z4256 u22 22)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4526,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1348,Z5699,Z1348,Z1348⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R Z7745 u98 98) u104 104),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3574⟩,⟨⟨Z472,(R Z4782 u8 8),Z472,Z472⟩,⟨Z1506,(R Z6370 u104 104),Z1506,Z1506⟩,(R u101 Z2740 101),Z3839⟩,⟨⟨Z735,Z5077,Z735,Z735⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6843 u68 68) u98 98),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u121 Z2978 121),Z4112⟩,⟨⟨(R u27 Z945 27),Z5255,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u108 (R u100 Z2251 100) 108),(R (R Z7257 u99 99) u104 104),(R u108 (R u100 Z2251 100) 108),(R u108 (R u100 Z2251 100) 108)⟩,Z3267,(R Z4300 u56 56)⟩⟩,⟨⟨⟨Z88,Z4612,Z88,Z88⟩,⟨(R u91 Z1380 91),(R Z5849 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2567 u52 52),(R (R Z7811 u104 104) u128 128),(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3637⟩,⟨⟨(R u27 Z522 27),(R (R Z4845 u8 8) u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1537,(R Z6564 u98 98),Z1537,Z1537⟩,Z2805,Z3891⟩,⟨⟨Z770,Z5112,Z770,Z770⟩,⟨(R u101 Z1895 101),(R Z7045 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R Z3074 u52 52),Z4164⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z5358,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R u108 (R u100 Z2269 100) 108),(R Z7345 u104 104),(R u108 (R u100 Z2269 100) 108),(R u108 (R u100 Z2269 100) 108)⟩,Z3337,(R Z4346 u22 22)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4666,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1400 27),(R (R Z5999 u68 68) u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u116 Z2674 116),Z3719⟩,⟨⟨(R u80 Z603 80),Z4915,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u27 Z1554 27),(R Z6622 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u116 Z2886 116),(R Z4004 u8 8)⟩,⟨⟨(R u80 Z821 80),Z5136,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨(R u37 Z1970 37),(R (R Z7128 u98 98) u99 99),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z3138 121),Z4206⟩,⟨⟨(R u24 Z1154 24),(R Z5429 u22 22),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u46 Z2336 46),(R (R Z7530 u98 98) u128 128),(R u46 Z2336 46),(R u46 Z2336 46)⟩,Z3390,Z4400⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4486,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5593,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2425,(R Z7703 u99 99),Z2425,Z2425⟩,Z3519⟩,⟨⟨(R u1 Z417 1),Z4730,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1476,(R Z6229 u128 128),Z1476,Z1476⟩,(R u37 Z2706 37),Z3810⟩,⟨⟨(R u46 (R u6 Z680 6) 46),Z5059,(R u46 (R u6 Z680 6) 46),(R u46 (R u6 Z680 6) 46)⟩,⟨(R u24 Z1621 24),(R (R Z6798 u68 68) u104 104),(R u24 Z1621 24),(R u24 Z1621 24)⟩,(R u57 Z2948 57),Z4060⟩,⟨⟨Z920,Z5184,Z920,Z920⟩,⟨(R u46 Z2135 46),Z7204,(R u46 Z2135 46),(R u46 Z2135 46)⟩,Z3211,Z4264⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4538 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1352,Z5735,Z1352,Z1352⟩,⟨(R u57 Z2497 57),(R (R Z7771 u99 99) u104 104),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3589⟩,⟨⟨Z491,(R (R Z4810 u8 8) u22 22),Z491,Z491⟩,⟨Z1513,(R Z6501 u104 104),Z1513,Z1513⟩,(R (R (R Z2779 u22 22) u38 38) u56 56),Z3859⟩,⟨⟨(R Z747 u16 16),Z5085,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1788 u36 36),(R (R Z6851 u68 68) u99 99),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 Z2982 121),Z4128⟩,⟨⟨(R u91 Z979 91),Z5295,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u108 (R u100 Z2257 100) 108),(R Z7267 u104 104),(R u108 (R u100 Z2257 100) 108),(R u108 (R u100 Z2257 100) 108)⟩,Z3274,Z4312⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4620,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1384 91),(R Z5869 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u116 Z2578 116),(R Z7848 u128 128),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3644⟩,⟨⟨(R u91 Z550 91),(R Z4869 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1541,(R Z6582 u99 99),Z1541,Z1541⟩,Z2837,(R Z3978 u8 8)⟩,⟨⟨(R u80 Z809 80),Z5116,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u101 Z1899 101),Z7057,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u116 Z3093 116),(R Z4176 u56 56)⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z5388,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u46 (R u37 Z2281 37) 46),(R Z7357 u98 98),(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,Z3352,(R (R Z4356 u22 22) u56 56)⟩⟩,⟨⟨⟨(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38),(R Z4678 u56 56),(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38),(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38)⟩,⟨(R u27 Z1404 27),(R Z6134 u99 99),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u116 Z2680 116),Z3746⟩,⟨⟨Z621,Z4925,Z621,Z621⟩,⟨(R u27 Z1565 27),(R (R Z6628 u104 104) u128 128),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u57 Z2924 57),(R Z4016 u8 8)⟩,⟨⟨(R u80 Z825 80),Z5145,(R u80 Z825 80),(R u80 Z825 80)⟩,⟨(R u37 Z1974 37),(R Z7140 u99 99),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z3149 121),Z4220⟩,⟨⟨Z1194,(R Z5443 u22 22),Z1194,Z1194⟩,⟨(R u46 Z2348 46),(R Z7537 u99 99),(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3433,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4502,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1307,(R Z5634 u56 56),Z1307,Z1307⟩,⟨Z2432,(R Z7710 u104 104),Z2432,Z2432⟩,Z3546⟩,⟨⟨(R u65 Z437 65),(R (R Z4753 u8 8) u22 22),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1495 u85 85),(R Z6254 u98 98),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u37 Z2714 37),Z3816⟩,⟨⟨(R u46 Z690 46),Z5066,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z6829 u68 68) u98 98),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,(R u57 Z2953 57),Z4078⟩,⟨⟨Z930,Z5192,Z930,Z930⟩,⟨Z2170,Z7210,Z2170,Z2170⟩,Z3251,Z4280⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4548,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1357,(R Z5748 u56 56),Z1357,Z1357⟩,⟨Z2551,(R Z7788 u99 99),Z2551,Z2551⟩,Z3602⟩,⟨⟨Z507,(R (R Z4822 u8 8) u56 56),Z507,Z507⟩,⟨(R Z1525 u22 22),Z6513,(R Z1525 u22 22),(R Z1525 u22 22)⟩,Z2795,Z3863⟩,⟨⟨(R u80 Z753 80),(R Z5095 u22 22),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u37 Z1885 37),(R (R Z6858 u68 68) u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 (R u27 Z3014 27) 57),Z4136⟩,⟨⟨Z989,(R Z5325 u22 22),Z989,Z989⟩,⟨(R u108 Z2261 108),(R Z7286 u128 128),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3283,(R Z4324 u22 22)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4640,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1390 91),(R Z5915 u98 98),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R Z2592 u98 98),Z3670⟩,⟨⟨Z565,(R Z4887 u8 8),Z565,Z565⟩,⟨Z1545,(R (R Z6597 u99 99) u128 128),Z1545,Z1545⟩,Z2850,(R Z3984 u8 8)⟩,⟨⟨(R u80 Z813 80),(R Z5123 u56 56),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u101 Z1904 101),(R Z7085 u98 98),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u57 Z3111 57),Z4186⟩,⟨⟨(R (R (R Z1142 u70 70) u85 85) u88 88),Z5401,(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨(R u101 Z2313 101),(R Z7375 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3373,(R Z4366 u22 22)⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z4692,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1424 91),Z6158,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u116 Z2684 116),Z3758⟩,⟨⟨(R Z643 u5 5),Z4979,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1580 91),(R Z6750 u68 68),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u121 Z2931 121),(R Z4028 u8 8)⟩,⟨⟨(R u80 Z829 80),Z5159,(R u80 Z829 80),(R u80 Z829 80)⟩,⟨(R (R Z2009 u99 99) u104 104),(R Z7147 u104 104),(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,(R u46 Z3170 46),Z4228⟩,⟨⟨(R (R Z1198 u85 85) u88 88),(R Z5463 u22 22),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u46 (R Z2354 u38 38) 46),(R Z7544 u104 104),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,Z3439,Z4428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4518,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1331,Z5688,Z1331,Z1331⟩,⟨(R u46 Z2437 46),(R (R Z7738 u98 98) u99 99),(R u46 Z2437 46),(R u46 Z2437 46)⟩,Z3564⟩,⟨⟨Z459,(R (R Z4764 u8 8) u56 56),Z459,Z459⟩,⟨Z1500,Z6357,Z1500,Z1500⟩,(R u101 Z2729 101),Z3825⟩,⟨⟨Z703,Z5071,Z703,Z703⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6836 u68 68),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u121 Z2973 121),Z4096⟩,⟨⟨Z934,Z5242,Z934,Z934⟩,⟨(R u108 Z2203 108),(R Z7240 u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R Z3259 u128 128),Z4290⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4600,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u27 Z1374 27),Z5752,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2562 u52 52),(R (R Z7795 u99 99) u128 128),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3620⟩,⟨⟨Z511,(R Z4827 u8 8),Z511,Z511⟩,⟨Z1530,(R (R Z6540 u98 98) u104 104),Z1530,Z1530⟩,Z2801,Z3875⟩,⟨⟨(R u80 Z758 80),Z5106,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u101 Z1891 101),(R (R Z6883 u68 68) u128 128),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 (R u91 Z3040 91) 121),Z4148⟩,⟨⟨(R u24 Z1001 24),Z5339,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u108 Z2265 108),(R Z7312 u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3321,(R Z4336 u22 22)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4656,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u27 Z1395 27),(R (R Z5992 u68 68) u98 98),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R Z2618 u52 52),Z3694⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4905,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1549,(R Z6610 u104 104),Z1549,Z1549⟩,Z2855,(R (R Z3992 u8 8) u22 22)⟩,⟨⟨(R u80 Z817 80),Z5131,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u37 Z1960 37),(R Z7118 u98 98),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z3124 57),(R Z4194 u22 22)⟩,⟨⟨(R u24 (R u21 Z1149 21) 24),(R Z5414 u56 56),(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R u101 Z2322 101),(R (R Z7522 u98 98) u99 99),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3380,Z4376⟩⟩,⟨⟨⟨Z343,(R Z4710 u56 56),Z343,Z343⟩,⟨(R u91 Z1429 91),Z6177,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u116 Z2688 116),Z3775⟩,⟨⟨Z666,Z4989,Z666,Z666⟩,⟨(R u91 Z1590 91),(R Z6761 u68 68),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 Z2935 121),(R Z4038 u8 8)⟩,⟨⟨(R u65 Z859 65),Z5172,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7165,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u46 Z3178 46),Z4244⟩,⟨⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),Z5516,(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨Z2392,(R (R Z7688 u98 98) u99 99),Z2392,Z2392⟩,Z3449,Z4452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4464,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5582 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2418,(R (R Z7697 u99 99) u104 104),Z2418,Z2418⟩,Z3491⟩,⟨⟨Z352,(R Z4720 u56 56),Z352,Z352⟩,⟨(R u21 Z1461 21),(R Z6202 u104 104),(R u21 Z1461 21),(R u21 Z1461 21)⟩,(R u116 (R u100 Z2693 100) 116),Z3786⟩,⟨⟨(R u6 Z676 6),Z5039,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R u91 Z1598 91),(R Z6776 u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z2945 121),(R Z4048 u8 8)⟩,⟨⟨(R Z906 u22 22),Z5177,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z2117,(R Z7180 u104 104),Z2117,Z2117⟩,(R (R Z3207 u110 110) u128 128),Z4258⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4528,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1349,Z5700,Z1349,Z1349⟩,⟨(R u108 (R u80 Z2468 80) 108),(R (R Z7746 u98 98) u104 104),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3575⟩,⟨⟨Z475,(R (R Z4802 u8 8) u22 22),Z475,Z475⟩,⟨Z1507,(R Z6371 u104 104),Z1507,Z1507⟩,Z2753,Z3841⟩,⟨⟨Z738,Z5079,Z738,Z738⟩,⟨(R Z1737 u38 38),(R (R Z6845 u68 68) u98 98),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u121 Z2979 121),Z4116⟩,⟨⟨(R u27 Z954 27),Z5256,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u108 Z2253 108),(R Z7262 u99 99),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3268,Z4304⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4614,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1381 91),Z5850,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u116 Z2568 116),(R Z7815 u104 104),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3639⟩,⟨⟨(R u27 Z524 27),(R Z4847 u8 8),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1538,(R (R Z6569 u99 99) u104 104),Z1538,Z1538⟩,Z2806,(R Z3959 u56 56)⟩,⟨⟨Z776,Z5113,Z776,Z776⟩,⟨(R u101 Z1896 101),Z7050,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R (R Z3076 u44 44) u52 52),Z4168⟩,⟨⟨(R u21 Z1057 21),(R Z5359 u56 56),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u108 Z2272 108),Z7351,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3339,(R Z4348 u22 22)⟩⟩,⟨⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z4668,(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨(R u27 Z1401 27),(R (R Z6026 u68 68) u128 128),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u116 Z2677 116),Z3721⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R Z4917 u56 56),(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u27 Z1559 27),(R (R Z6625 u104 104) u128 128),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R (R (R Z2909 u88 88) u104 104) u128 128),(R Z4006 u8 8)⟩,⟨⟨(R u80 Z822 80),Z5137,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u37 Z1971 37),(R (R Z7129 u98 98) u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z3142 121),Z4210⟩,⟨⟨(R u24 Z1158 24),(R Z5431 u22 22),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u46 Z2341 46),(R (R Z7531 u99 99) u104 104),(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3401,(R Z4406 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4488,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5595,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2427,(R (R Z7704 u99 99) u128 128),Z2427,Z2427⟩,Z3524⟩,⟨⟨(R u1 Z424 1),Z4732,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1483,(R Z6231 u128 128),Z1483,Z1483⟩,(R u37 Z2708 37),Z3811⟩,⟨⟨(R u46 Z681 46),Z5060,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R Z1629 u16 16),(R Z6803 u68 68),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u57 Z2949 57),(R Z4064 u22 22)⟩,⟨⟨Z924,Z5185,Z924,Z924⟩,⟨(R u108 Z2147 108),(R Z7205 u98 98),(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3219,Z4268⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4540 u56 56),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1353,Z5736,Z1353,Z1353⟩,⟨Z2537,(R (R Z7773 u99 99) u104 104),Z2537,Z2537⟩,Z3591⟩,⟨⟨Z501,(R (R Z4811 u8 8) u22 22),Z501,Z501⟩,⟨Z1516,(R Z6502 u104 104),Z1516,Z1516⟩,Z2790,Z3860⟩,⟨⟨(R Z749 u16 16),Z5086,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1789 u36 36),(R (R Z6853 u68 68) u99 99),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2998,(R Z4130 u22 22)⟩,⟨⟨(R u91 Z980 91),(R Z5313 u22 22),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u108 (R u100 Z2258 100) 108),(R Z7269 u104 104),(R u108 (R u100 Z2258 100) 108),(R u108 (R u100 Z2258 100) 108)⟩,Z3276,(R Z4316 u22 22)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4622,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1387 91),(R Z5870 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u116 Z2580 116),Z3645⟩,⟨⟨(R u91 Z555 91),(R Z4874 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1542,(R Z6590 u99 99),Z1542,Z1542⟩,Z2839,(R Z3979 u8 8)⟩,⟨⟨(R u80 Z810 80),Z5120,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u101 Z1901 101),(R Z7059 u99 99),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u116 (R u108 Z3098 108) 116),Z4180⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z5398,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u46 (R u37 Z2284 37) 46),(R (R Z7362 u99 99) u104 104),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,Z3353,(R Z4360 u22 22)⟩⟩,⟨⟨⟨Z300,(R Z4680 u56 56),Z300,Z300⟩,⟨(R u91 Z1421 91),(R Z6137 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u116 (R u100 Z2681 100) 116),Z3747⟩,⟨⟨Z628,Z4930,Z628,Z628⟩,⟨(R u27 Z1566 27),(R (R Z6738 u68 68) u98 98),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u57 Z2926 57),(R Z4020 u8 8)⟩,⟨⟨(R u80 Z826 80),Z5146,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u101 Z1998 101),(R Z7142 u99 99),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z3150 121),Z4222⟩,⟨⟨(R (R Z1195 u85 85) u88 88),(R Z5452 u22 22),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u46 (R Z2350 u38 38) 46),(R (R Z7538 u99 99) u128 128),(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,Z3434,Z4420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4504,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1324,Z5644,Z1324,Z1324⟩,⟨Z2433,(R (R Z7711 u104 104) u128 128),Z2433,Z2433⟩,Z3547⟩,⟨⟨(R u65 Z441 65),(R Z4756 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1496,(R Z6261 u104 104),Z1496,Z1496⟩,(R u37 (R u21 Z2716 21) 37),Z3820⟩,⟨⟨(R u46 (R u6 Z691 6) 46),Z5067,(R u46 (R u6 Z691 6) 46),(R u46 (R u6 Z691 6) 46)⟩,⟨Z1659,(R (R Z6830 u68 68) u99 99),Z1659,Z1659⟩,(R u57 Z2954 57),Z4080⟩,⟨⟨Z931,(R Z5204 u56 56),Z931,Z931⟩,⟨(R Z2193 u44 44),Z7212,(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3253,Z4284⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4550,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1358,(R Z5749 u56 56),Z1358,Z1358⟩,⟨Z2558,(R Z7789 u99 99),Z2558,Z2558⟩,Z3603⟩,⟨⟨Z508,(R Z4823 u8 8),Z508,Z508⟩,⟨(R Z1526 u22 22),(R (R Z6534 u98 98) u99 99),(R Z1526 u22 22),(R Z1526 u22 22)⟩,Z2797,Z3864⟩,⟨⟨(R u80 Z754 80),(R (R Z5098 u22 22) u56 56),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6860 u68 68) u104 104),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u57 (R u27 Z3015 27) 57),Z4140⟩,⟨⟨(R u24 Z990 24),Z5327,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u108 Z2262 108),Z7309,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R Z3288 u56 56),(R Z4326 u22 22)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z4644,(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨(R u91 Z1391 91),(R Z5965 u68 68),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2594,Z3689⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z4898 u8 8) u56 56),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1546,(R (R Z6598 u99 99) u128 128),Z1546,Z1546⟩,Z2851,(R Z3988 u8 8)⟩,⟨⟨(R u80 Z814 80),Z5124,(R u80 Z814 80),(R u80 Z814 80)⟩,⟨(R (R (R (R Z1957 u70 70) u98 98) u104 104) u110 110),(R Z7087 u104 104),(R (R (R (R Z1957 u70 70) u98 98) u104 104) u110 110),(R (R (R (R Z1957 u70 70) u98 98) u104 104) u110 110)⟩,(R u57 Z3112 57),Z4188⟩,⟨⟨(R (R (R Z1144 u70 70) u85 85) u88 88),Z5402,(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨(R u101 Z2316 101),(R (R Z7376 u104 104) u128 128),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3375,(R Z4368 u22 22)⟩⟩,⟨⟨⟨Z332,Z4700,Z332,Z332⟩,⟨(R u91 Z1425 91),Z6169,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u116 (R u100 Z2685 100) 116),Z3760⟩,⟨⟨(R Z644 u5 5),Z4984,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1584 91),(R (R Z6754 u68 68) u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u121 Z2932 121),(R Z4032 u8 8)⟩,⟨⟨Z830,(R Z5161 u56 56),Z830,Z830⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z7149 u104 104),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R u46 Z3172 46),Z4230⟩,⟨⟨(R Z1199 u88 88),(R Z5506 u22 22),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2382,(R (R Z7545 u104 104) u128 128),Z2382,Z2382⟩,Z3441,Z4436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4520,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1344,(R Z5689 u56 56),Z1344,Z1344⟩,⟨(R u46 Z2438 46),(R (R Z7739 u98 98) u99 99),(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3568⟩,⟨⟨Z462,(R Z4765 u8 8),Z462,Z462⟩,⟨Z1501,(R Z6362 u98 98),Z1501,Z1501⟩,(R u101 Z2732 101),Z3830⟩,⟨⟨(R u80 Z709 80),(R Z5073 u22 22),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6838 u68 68) u128 128),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u121 Z2975 121),Z4104⟩,⟨⟨Z935,Z5245,Z935,Z935⟩,⟨Z2209,(R (R Z7248 u98 98) u99 99),Z2209,Z2209⟩,(R Z3260 u128 128),Z4294⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4604,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u27 Z1377 27),Z5829,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2563 u52 52),(R (R Z7796 u99 99) u128 128),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3632⟩,⟨⟨Z512,(R (R Z4834 u8 8) u56 56),Z512,Z512⟩,⟨Z1533,(R Z6550 u98 98),Z1533,Z1533⟩,Z2802,Z3880⟩,⟨⟨(R u80 Z759 80),Z5107,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u101 Z1892 101),Z7037,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 (R u91 Z3041 91) 121),Z4156⟩,⟨⟨(R u24 Z1006 24),Z5347,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u108 (R u100 Z2266 100) 108),Z7317,(R u108 (R u100 Z2266 100) 108),(R u108 (R u100 Z2266 100) 108)⟩,Z3322,(R Z4340 u22 22)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z4658 u56 56),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u27 Z1397 27),(R (R Z5994 u68 68) u99 99),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u116 Z2621 116),Z3696⟩,⟨⟨(R u80 Z592 80),Z4908,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1550,(R Z6617 u104 104),Z1550,Z1550⟩,Z2856,(R Z3996 u8 8)⟩,⟨⟨(R u80 Z818 80),Z5132,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u37 Z1961 37),(R Z7119 u99 99),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z3132 121),(R Z4196 u22 22)⟩,⟨⟨(R u24 (R u21 Z1150 21) 24),Z5415,(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R Z2325 u110 110),(R (R Z7523 u98 98) u104 104),(R Z2325 u110 110),(R Z2325 u110 110)⟩,Z3382,Z4380⟩⟩,⟨⟨⟨Z347,(R Z4712 u56 56),Z347,Z347⟩,⟨Z1446,Z6189,Z1446,Z1446⟩,(R u116 (R u100 Z2689 100) 116),Z3776⟩,⟨⟨Z668,Z4995,Z668,Z668⟩,⟨(R u91 Z1591 91),(R (R Z6763 u68 68) u128 128),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 Z2939 121),(R Z4040 u8 8)⟩,⟨⟨(R u65 Z866 65),Z5173,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z7172 u128 128),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,Z3193,Z4248⟩,⟨⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),Z5519,(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨Z2401,(R (R Z7689 u98 98) u104 104),Z2401,Z2401⟩,Z3460,(R Z4454 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4468,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5584,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2420,(R Z7700 u99 99),Z2420,Z2420⟩,Z3495⟩,⟨⟨(R (R (R (R Z402 u68 68) u70 70) u88 88) u104 104),Z4724,(R (R (R (R Z402 u68 68) u70 70) u88 88) u104 104),(R (R (R (R Z402 u68 68) u70 70) u88 88) u104 104)⟩,⟨(R u21 Z1467 21),(R Z6203 u104 104),(R u21 Z1467 21),(R u21 Z1467 21)⟩,(R u116 Z2695 116),Z3789⟩,⟨⟨(R u46 Z678 46),Z5048,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨Z1606,(R (R Z6796 u68 68) u98 98),Z1606,Z1606⟩,Z2946,Z4052⟩,⟨⟨(R Z908 u22 22),Z5180,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u46 Z2122 46),Z7183,(R u46 Z2122 46),(R u46 Z2122 46)⟩,(R (R Z3208 u110 110) u128 128),Z4260⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4532,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1350,Z5705,Z1350,Z1350⟩,⟨(R u57 Z2490 57),(R (R (R Z7747 u98 98) u104 104) u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3577⟩,⟨⟨Z478,(R (R Z4806 u8 8) u22 22),Z478,Z478⟩,⟨Z1510,(R Z6494 u98 98),Z1510,Z1510⟩,(R (R (R Z2776 u22 22) u38 38) u56 56),Z3854⟩,⟨⟨Z739,Z5081,Z739,Z739⟩,⟨(R Z1786 u36 36),(R (R (R Z6847 u68 68) u98 98) u128 128),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u121 Z2980 121),Z4120⟩,⟨⟨(R u91 Z967 91),Z5285,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u108 (R u100 Z2254 100) 108),(R Z7263 u99 99),(R u108 (R u100 Z2254 100) 108),(R u108 (R u100 Z2254 100) 108)⟩,Z3270,Z4306⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4616,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z1382 91),Z5851,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u116 Z2571 116),(R (R Z7816 u104 104) u128 128),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3641⟩,⟨⟨(R u27 Z529 27),(R (R Z4855 u8 8) u56 56),(R u27 Z529 27),(R u27 Z529 27)⟩,⟨Z1539,(R (R Z6570 u99 99) u104 104),Z1539,Z1539⟩,Z2824,(R Z3974 u8 8)⟩,⟨⟨(R u80 Z805 80),Z5114,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u101 Z1897 101),(R Z7052 u128 128),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R (R Z3077 u44 44) u52 52),Z4172⟩,⟨⟨(R u21 Z1060 21),(R Z5369 u56 56),(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨Z2276,(R (R Z7353 u98 98) u99 99),Z2276,Z2276⟩,Z3341,(R Z4352 u22 22)⟩⟩,⟨⟨⟨(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38),Z4670,(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38),(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38)⟩,⟨(R u27 Z1402 27),Z6101,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u116 Z2678 116),Z3724⟩,⟨⟨(R u108 Z607 108),Z4918,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1560 27),(R (R Z6626 u104 104) u128 128),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u57 Z2916 57),(R Z4008 u8 8)⟩,⟨⟨(R u80 Z823 80),Z5140,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u37 Z1972 37),(R Z7135 u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z3143 121),Z4212⟩,⟨⟨(R u21 Z1164 21),(R Z5432 u22 22),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u46 Z2342 46),(R Z7534 u99 99),(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3415,(R Z4408 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4498 u56 56),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5596,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2430,(R Z7707 u104 104),Z2430,Z2430⟩,Z3525⟩,⟨⟨Z429,(R Z4751 u8 8),Z429,Z429⟩,⟨Z1489,Z6237,Z1489,Z1489⟩,(R u37 (R u21 Z2710 21) 37),Z3813⟩,⟨⟨(R u6 Z688 6),Z5061,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨(R u80 Z1635 80),(R Z6804 u68 68),(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R u57 Z2950 57),Z4066⟩,⟨⟨Z926,Z5190,Z926,Z926⟩,⟨(R u108 Z2159 108),(R Z7206 u99 99),(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3233,Z4272⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4544,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1355,Z5737,Z1355,Z1355⟩,⟨Z2541,(R (R Z7774 u99 99) u104 104),Z2541,Z2541⟩,Z3593⟩,⟨⟨Z502,(R (R Z4812 u8 8) u22 22),Z502,Z502⟩,⟨Z1519,(R Z6503 u104 104),Z1519,Z1519⟩,Z2792,Z3861⟩,⟨⟨(R u80 Z751 80),Z5087,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u37 Z1879 37),(R (R Z6854 u68 68) u99 99),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 (R u27 Z3003 27) 57),(R Z4132 u22 22)⟩,⟨⟨(R u91 Z982 91),(R Z5320 u22 22),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u108 Z2259 108),(R Z7270 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3277,(R Z4318 u22 22)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4624,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u91 Z1388 91),(R Z5871 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u116 Z2582 116),Z3661⟩,⟨⟨(R u91 Z557 91),(R Z4881 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1543,(R Z6592 u99 99),Z1543,Z1543⟩,Z2840,(R Z3980 u8 8)⟩,⟨⟨(R u80 Z811 80),Z5121,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u101 Z1902 101),(R Z7060 u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z3105,Z4182⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R Z5399 u56 56),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u46 (R u37 Z2285 37) 46),(R Z7372 u104 104),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,Z3359,(R Z4362 u22 22)⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z4684,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1422 91),(R Z6138 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u116 Z2682 116),Z3749⟩,⟨⟨(R Z640 u5 5),Z4935,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1570 27),(R (R Z6739 u68 68) u99 99),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u57 Z2929 57),(R Z4022 u8 8)⟩,⟨⟨(R u80 Z827 80),Z5147,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u101 Z1999 101),(R Z7143 u99 99),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z3155,Z4224⟩,⟨⟨(R (R Z1196 u85 85) u88 88),(R Z5461 u22 22),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u46 (R Z2351 u38 38) 46),(R Z7541 u104 104),(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,Z3436,Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4508,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1329,Z5650,Z1329,Z1329⟩,⟨Z2434,(R (R (R Z7733 u98 98) u99 99) u104 104),Z2434,Z2434⟩,Z3550⟩,⟨⟨(R u65 Z443 65),(R Z4759 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1498 u85 85),(R Z6262 u104 104),(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u37 (R u21 Z2719 21) 37),Z3823⟩,⟨⟨(R u80 Z698 80),(R Z5069 u56 56),(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6831 u68 68) u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u57 Z2955 57),Z4088⟩,⟨⟨Z932,Z5235,Z932,Z932⟩,⟨(R u108 Z2197 108),(R Z7238 u98 98),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3257,Z4286⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4552,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u27 Z1365 27),Z5750,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2560,(R (R Z7790 u99 99) u128 128),Z2560,Z2560⟩,Z3613⟩,⟨⟨Z509,(R Z4825 u8 8),Z509,Z509⟩,⟨Z1527,(R (R Z6536 u98 98) u99 99),Z1527,Z1527⟩,Z2799,Z3866⟩,⟨⟨(R u80 Z755 80),(R Z5100 u22 22),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u101 Z1889 101),(R (R Z6861 u68 68) u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 (R u91 Z3029 91) 121),Z4144⟩,⟨⟨(R u24 Z995 24),Z5329,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u108 (R u100 Z2263 100) 108),(R Z7310 u98 98),(R u108 (R u100 Z2263 100) 108),(R u108 (R u100 Z2263 100) 108)⟩,Z3317,(R Z4328 u22 22)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4648,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z1393 91),(R Z5974 u68 68),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2606,Z3690⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4899 u8 8) u56 56),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1547,(R (R Z6599 u99 99) u128 128),Z1547,Z1547⟩,Z2853,(R (R Z3990 u8 8) u22 22)⟩,⟨⟨(R u80 Z815 80),Z5125,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1958,Z7090,Z1958,Z1958⟩,(R u57 Z3118 57),Z4190⟩,⟨⟨(R (R (R Z1145 u70 70) u85 85) u88 88),(R Z5412 u56 56),(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨(R u101 Z2317 101),(R Z7512 u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3376,Z4370⟩⟩,⟨⟨⟨Z334,Z4704,Z334,Z334⟩,⟨(R u91 Z1426 91),Z6170,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u116 Z2686 116),Z3762⟩,⟨⟨Z647,Z4986,Z647,Z647⟩,⟨(R u91 Z1585 91),(R (R Z6755 u68 68) u99 99),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u121 Z2933 121),(R (R Z4034 u8 8) u56 56)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5162,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z7150 u104 104),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z3173,(R Z4238 u56 56)⟩,⟨⟨(R u24 Z1206 24),(R Z5507 u22 22),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2388,Z7559,Z2388,Z2388⟩,Z3443,Z4442⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4522,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1345,Z5690,Z1345,Z1345⟩,⟨Z2443,(R (R (R Z7740 u98 98) u99 99) u128 128),Z2443,Z2443⟩,Z3570⟩,⟨⟨Z463,(R Z4766 u8 8),Z463,Z463⟩,⟨Z1503,(R Z6364 u98 98),Z1503,Z1503⟩,(R u101 Z2734 101),Z3833⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z5074,(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R (R Z6839 u68 68) u98 98) u99 99),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u121 Z2976 121),(R Z4106 u56 56)⟩,⟨⟨Z936,Z5251,Z936,Z936⟩,⟨(R Z2222 u99 99),(R (R Z7249 u98 98) u104 104),(R Z2222 u99 99),(R Z2222 u99 99)⟩,(R Z3262 u128 128),Z4296⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4606 u56 56),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z1378 91),(R Z5847 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2564 u52 52),(R Z7809 u104 104),(R Z2564 u52 52),(R Z2564 u52 52)⟩,Z3633⟩,⟨⟨(R u27 Z515 27),(R Z4836 u8 8),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1535,(R Z6558 u98 98),Z1535,Z1535⟩,Z2803,Z3881⟩,⟨⟨Z765,Z5108,Z765,Z765⟩,⟨(R u101 Z1893 101),Z7039,(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z3052,Z4160⟩,⟨⟨(R u116 Z1019 116),(R Z5348 u56 56),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u108 (R u100 Z2267 100) 108),(R Z7343 u98 98),(R u108 (R u100 Z2267 100) 108),(R u108 (R u100 Z2267 100) 108)⟩,Z3326,(R Z4342 u22 22)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z4660 u56 56),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u27 Z1398 27),(R (R Z5996 u68 68) u99 99),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u116 Z2627 116),Z3716⟩,⟨⟨(R u108 Z595 108),Z4909,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1551,(R Z6619 u104 104),Z1551,Z1551⟩,Z2857,(R Z3998 u8 8)⟩,⟨⟨(R u80 Z819 80),Z5133,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u37 Z1962 37),(R Z7120 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z3136 121),Z4202⟩,⟨⟨(R u24 (R u21 Z1151 21) 24),Z5416,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u46 Z2330 46),(R Z7526 u98 98),(R u46 Z2330 46),(R u46 Z2330 46)⟩,Z3384,Z4394⟩⟩,⟨⟨⟨Z348,(R Z4714 u56 56),Z348,Z348⟩,⟨Z1447,(R Z6194 u98 98),Z1447,Z1447⟩,(R u116 (R u100 Z2690 100) 116),Z3780⟩,⟨⟨Z669,Z4997,Z669,Z669⟩,⟨(R u91 Z1592 91),(R (R Z6769 u68 68) u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z2940 121),(R Z4042 u8 8)⟩,⟨⟨Z883,(R Z5174 u56 56),Z883,Z883⟩,⟨(R u57 Z2067 57),Z7174,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3202,Z4252⟩,⟨⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),Z5529,(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨Z2411,(R Z7692 u98 98),Z2411,Z2411⟩,Z3462,(R Z4456 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4472,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5591,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2424,(R Z7702 u99 99),Z2424,Z2424⟩,Z3517⟩,⟨⟨(R u1 Z411 1),Z4728,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1470,Z6225,Z1470,Z1470⟩,(R u37 Z2703 37),Z3792⟩,⟨⟨(R u6 Z679 6),Z5049,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u24 Z1608 24),(R (R Z6797 u68 68) u99 99),(R u24 Z1608 24),(R u24 Z1608 24)⟩,(R u57 Z2947 57),Z4058⟩,⟨⟨Z914,Z5182,Z914,Z914⟩,⟨(R u46 Z2134 46),Z7185,(R u46 Z2134 46),(R u46 Z2134 46)⟩,(R (R Z3210 u110 110) u128 128),Z4262⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4536,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1351,(R Z5734 u56 56),Z1351,Z1351⟩,⟨(R u57 Z2493 57),(R Z7761 u98 98),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3579⟩,⟨⟨Z484,(R (R (R Z4809 u8 8) u22 22) u56 56),Z484,Z484⟩,⟨Z1512,(R Z6496 u98 98),Z1512,Z1512⟩,(R (R (R Z2777 u22 22) u38 38) u56 56),Z3858⟩,⟨⟨Z742,(R Z5084 u56 56),Z742,Z742⟩,⟨(R Z1787 u36 36),(R (R (R Z6848 u68 68) u99 99) u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u121 Z2981 121),Z4124⟩,⟨⟨(R u91 Z973 91),Z5293,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u108 Z2255 108),(R (R Z7264 u99 99) u128 128),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3271,Z4308⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4618,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z1383 91),Z5852,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2574,(R (R Z7817 u104 104) u128 128),Z2574,Z2574⟩,Z3642⟩,⟨⟨(R u27 Z531 27),(R Z4857 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1540,(R (R Z6571 u99 99) u104 104),Z1540,Z1540⟩,(R Z2830 u56 56),(R Z3976 u8 8)⟩,⟨⟨(R u80 Z807 80),Z5115,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u101 Z1898 101),Z7054,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u116 (R u108 Z3092 108) 116),(R Z4174 u56 56)⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z5383,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u46 (R u37 Z2278 37) 46),(R (R Z7354 u98 98) u104 104),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,Z3351,(R (R Z4354 u22 22) u56 56)⟩⟩,⟨⟨⟨(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38),Z4672,(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38),(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38)⟩,⟨(R u27 Z1403 27),Z6105,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u116 (R u100 Z2679 100) 116),Z3743⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4919,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u27 Z1564 27),(R (R Z6627 u104 104) u128 128),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u57 Z2917 57),(R Z4014 u8 8)⟩,⟨⟨(R u80 Z824 80),(R Z5144 u56 56),(R u80 Z824 80),(R u80 Z824 80)⟩,⟨(R u37 Z1973 37),(R (R Z7137 u99 99) u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z3144 121),Z4218⟩,⟨⟨Z1193,(R Z5441 u22 22),Z1193,Z1193⟩,⟨(R u46 Z2345 46),(R Z7536 u99 99),(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3432,Z4412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4500 u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5606,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2431,(R Z7709 u104 104),Z2431,Z2431⟩,Z3545⟩,⟨⟨(R u65 Z434 65),(R Z4752 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1494 u85 85),Z6249,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u37 Z2712 37),Z3814⟩,⟨⟨(R u46 (R u6 Z689 6) 46),Z5062,(R u46 (R u6 Z689 6) 46),(R u46 (R u6 Z689 6) 46)⟩,⟨(R u80 Z1644 80),(R (R Z6805 u68 68) u128 128),(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u57 Z2952 57),Z4072⟩,⟨⟨Z927,Z5191,Z927,Z927⟩,⟨(R (R Z2168 u98 98) u110 110),(R Z7207 u104 104),(R (R Z2168 u98 98) u110 110),(R (R Z2168 u98 98) u110 110)⟩,Z3234,Z4278⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4546,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1356,(R Z5747 u56 56),Z1356,Z1356⟩,⟨Z2547,(R (R (R Z7775 u99 99) u104 104) u128 128),Z2547,Z2547⟩,Z3595⟩,⟨⟨Z506,(R Z4819 u8 8),Z506,Z506⟩,⟨(R Z1524 u22 22),(R Z6504 u104 104),(R Z1524 u22 22),(R Z1524 u22 22)⟩,Z2794,Z3862⟩,⟨⟨(R u80 Z752 80),(R Z5093 u22 22),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u37 Z1880 37),(R (R (R Z6855 u68 68) u99 99) u128 128),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u57 (R u27 Z3012 27) 57),Z4134⟩,⟨⟨Z985,(R Z5324 u22 22),Z985,Z985⟩,⟨(R u108 (R u100 Z2260 100) 108),(R (R Z7271 u104 104) u128 128),(R u108 (R u100 Z2260 100) 108),(R u108 (R u100 Z2260 100) 108)⟩,Z3280,(R Z4320 u22 22)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4636 u56 56),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1389 91),Z5872,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2585,Z3663⟩,⟨⟨Z560,(R (R Z4885 u8 8) u56 56),Z560,Z560⟩,⟨Z1544,(R Z6596 u99 99),Z1544,Z1544⟩,Z2841,(R Z3982 u8 8)⟩,⟨⟨(R u80 Z812 80),Z5122,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u101 Z1903 101),Z7065,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u57 Z3106 57),Z4184⟩,⟨⟨Z1139,Z5400,Z1139,Z1139⟩,⟨(R u37 Z2291 37),(R Z7374 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3372,(R Z4364 u22 22)⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z4688,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1423 91),Z6149,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u116 (R u100 Z2683 100) 116),Z3756⟩,⟨⟨(R Z642 u5 5),(R Z4948 u56 56),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1572 27),(R (R Z6740 u68 68) u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u121 Z2930 121),(R Z4024 u8 8)⟩,⟨⟨(R u80 Z828 80),Z5158,(R u80 Z828 80),(R u80 Z828 80)⟩,⟨(R u101 Z2000 101),(R (R Z7144 u99 99) u128 128),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z3158,Z4226⟩,⟨⟨(R (R Z1197 u85 85) u88 88),(R Z5462 u22 22),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u46 (R Z2353 u38 38) 46),(R Z7543 u104 104),(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,Z3437,Z4424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4512,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1330,(R Z5659 u56 56),Z1330,Z1330⟩,⟨Z2435,(R (R Z7736 u98 98) u99 99),Z2435,Z2435⟩,Z3563⟩,⟨⟨(R u65 Z447 65),(R Z4761 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1499 u85 85),(R Z6289 u128 128),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u37 (R u21 Z2720 21) 37),Z3824⟩,⟨⟨(R u80 Z700 80),Z5070,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6834 u68 68),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u57 Z2956 57),Z4094⟩,⟨⟨Z933,Z5240,Z933,Z933⟩,⟨(R u108 Z2200 108),(R Z7239 u99 99),(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R Z3258 u128 128),Z4288⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4596,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u27 Z1372 27),Z5751,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2561,(R Z7794 u99 99),Z2561,Z2561⟩,Z3619⟩,⟨⟨Z510,(R Z4826 u8 8),Z510,Z510⟩,⟨Z1528,(R (R Z6538 u98 98) u104 104),Z1528,Z1528⟩,Z2800,Z3868⟩,⟨⟨(R u80 Z757 80),Z5103,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u101 Z1890 101),(R (R (R Z6862 u68 68) u104 104) u128 128),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 (R u91 Z3038 91) 121),Z4146⟩,⟨⟨(R u24 Z1000 24),Z5338,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u108 (R u100 Z2264 100) 108),(R Z7311 u99 99),(R u108 (R u100 Z2264 100) 108),(R u108 (R u100 Z2264 100) 108)⟩,Z3318,(R Z4334 u22 22)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4650,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1394,(R (R Z5990 u68 68) u98 98),Z1394,Z1394⟩,(R Z2616 u52 52),Z3691⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z4900 u8 8) u56 56),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1548,(R (R Z6600 u99 99) u128 128),Z1548,Z1548⟩,Z2854,(R (R Z3991 u8 8) u22 22)⟩,⟨⟨(R u80 Z816 80),Z5127,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u37 Z1959 37),Z7093,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z3123 57),Z4192⟩,⟨⟨Z1148,(R Z5413 u56 56),Z1148,Z1148⟩,⟨(R u101 Z2320 101),(R Z7514 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3378,Z4372⟩⟩,⟨⟨⟨Z335,Z4708,Z335,Z335⟩,⟨(R u91 Z1427 91),Z6172,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u116 (R u100 Z2687 100) 116),Z3763⟩,⟨⟨Z665,Z4988,Z665,Z665⟩,⟨(R u91 Z1586 91),(R (R Z6756 u68 68) u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u121 Z2934 121),(R (R Z4036 u8 8) u56 56)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5163,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z7151 u104 104) u128 128),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u46 Z3174 46),(R Z4240 u56 56)⟩,⟨⟨(R (R u24 (R Z1223 u22 22) 24) u56 56),(R Z5508 u22 22),(R (R u24 (R Z1223 u22 22) 24) u56 56),(R (R u24 (R Z1223 u22 22) 24) u56 56)⟩,⟨Z2389,(R Z7560 u128 128),Z2389,Z2389⟩,Z3446,Z4444⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4524,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1347,Z5693,Z1347,Z1347⟩,⟨(R u46 Z2449 46),(R (R Z7743 u98 98) u104 104),(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3572⟩,⟨⟨Z471,(R Z4767 u8 8),Z471,Z471⟩,⟨Z1504,(R Z6366 u99 99),Z1504,Z1504⟩,(R u101 Z2738 101),Z3835⟩,⟨⟨Z724,Z5076,Z724,Z724⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z6840 u68 68) u98 98) u104 104),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u121 Z2977 121),(R Z4108 u56 56)⟩,⟨⟨(R u27 Z941 27),Z5253,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 Z2250 108),(R Z7254 u98 98),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3265,(R Z4298 u56 56)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4608 u56 56),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z1379 91),(R Z5848 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2565 u52 52),(R Z7810 u104 104),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3635⟩,⟨⟨(R u27 Z518 27),(R Z4838 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1536,(R Z6562 u98 98),Z1536,Z1536⟩,Z2804,Z3883⟩,⟨⟨Z768,Z5109,Z768,Z768⟩,⟨(R u101 Z1894 101),(R Z7043 u98 98),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R (R Z3073 u44 44) u52 52),Z4162⟩,⟨⟨(R u116 Z1030 116),Z5350,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u108 Z2268 108),(R Z7344 u99 99),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3331,(R Z4344 u22 22)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4664,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1399 27),(R (R Z5998 u68 68) u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R Z2646 u99 99),Z3718⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4914,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1553,(R Z6620 u104 104),Z1553,Z1553⟩,Z2858,(R Z4000 u8 8)⟩,⟨⟨(R u80 Z820 80),Z5135,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R u37 Z1969 37),Z7125,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z3137 121),Z4204⟩,⟨⟨(R u24 (R u21 Z1152 21) 24),Z5417,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u46 Z2335 46),(R Z7529 u98 98),(R u46 Z2335 46),(R u46 Z2335 46)⟩,Z3385,Z4396⟩⟩,⟨⟨⟨Z349,(R Z4716 u56 56),Z349,Z349⟩,⟨Z1451,(R Z6198 u99 99),Z1451,Z1451⟩,(R u116 Z2691 116),Z3783⟩,⟨⟨Z670,Z5000,Z670,Z670⟩,⟨(R u91 Z1596 91),(R (R Z6770 u68 68) u99 99),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 Z2941 121),(R Z4044 u8 8)⟩,⟨⟨Z898,Z5175,Z898,Z898⟩,⟨(R u57 Z2070 57),Z7177,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R (R Z3205 u110 110) u128 128),(R Z4254 u22 22)⟩,⟨⟨Z1254,Z5567,Z1254,Z1254⟩,⟨Z2414,(R Z7694 u98 98),Z2414,Z2414⟩,Z3463,Z4460⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19258 ok19258)
