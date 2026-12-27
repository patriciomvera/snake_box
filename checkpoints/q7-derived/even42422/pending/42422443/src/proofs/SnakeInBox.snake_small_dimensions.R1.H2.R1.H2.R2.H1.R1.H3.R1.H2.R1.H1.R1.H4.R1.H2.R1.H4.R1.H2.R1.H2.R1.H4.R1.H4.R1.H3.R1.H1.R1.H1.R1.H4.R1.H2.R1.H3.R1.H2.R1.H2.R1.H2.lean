import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s26717 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080971123422527516) (lf 57349) (lf 57349)) (node (lf 88255274414891845003001860) (lf 9371810772940340330536) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 6936714436824497684488) (lf 1646665) (lf 1646665)) (lf 1040503)) (node (node (lf 92918464454789) (lf 1144021520219095098) (lf 92918464454789) (lf 92918464454789)) (node (lf 12684992653) (lf 9372063008604333998182) (lf 12684992653) (lf 12684992653)) (node (lf 14967038151) (lf 7305793435686459179020) (lf 14967038151) (lf 14967038151)) (lf 70927023743073)) (node (node (lf 117110136316053) (lf 756691608480841758) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361316282518) (lf 891790796242968590) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1144036915530088606) (lf 6936714443421567451156) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3244315)) (node (node (lf 10478164998020038606868) (lf 7822257240352062128152) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115557073053) (lf 1153057306910392380) (lf 106115557073053) (lf 106115557073053)) (node (lf 69826438324327) (lf 9445723847825856102436) (lf 69826438324327) (lf 69826438324327)) (lf 3440993))) (node (node (node (lf 1597603) (lf 878300894658461736) (lf 1597603) (lf 1597603)) (node (lf 8412526037914533249156) (lf 9371981909726180720680) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 745551) (lf 8781532959386884407304) (lf 745551) (lf 745551)) (lf 17114833147)) (node (node (lf 95118293082253) (lf 1080973874818842696) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583834153) (lf 693629112828510216) (lf 7583834153) (lf 7583834153)) (node (lf 136353804779672) (lf 6051198666989325418510) (lf 136353804779672) (lf 136353804779672)) (lf 141304359002305)) (node (node (lf 10671546503) (lf 1144006673993547816) (lf 10671546503) (lf 10671546503)) (node (lf 16711688377) (lf 1112492471986126868) (lf 16711688377) (lf 16711688377)) (node (lf 16443547813) (lf 8117459186528457113620) (lf 16443547813) (lf 16443547813)) (lf 3391797)) (node (node (lf 121506572181645) (lf 8855193845887406506012) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523358271) (lf 1153057307581481030) (lf 8523358271) (lf 8523358271)) (node (lf 8657969263) (lf 8781650081564498575420) (lf 8657969263) (lf 8657969263)) (lf 3506553))) (node (node (node (lf 13221568645) (lf 900827139401121836) (lf 13221568645) (lf 13221568645)) (node (lf 2751766537) (lf 7379535397975390371892) (lf 2751766537) (lf 2751766537)) (node (lf 1966224) (lf 7305550241306580729868) (lf 1966224) (lf 1966224)) (lf 16980599005)) (node (node (lf 95668115988614) (lf 131954482479200) (lf 95668115988614) (lf 95668115988614)) (node (lf 33538661720085) (lf 1112511162878771208) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956933029675162) (lf 8191093037137563779086) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3318163)) (node (node (lf 1253525) (lf 963872584503050298) (lf 1253525) (lf 1253525)) (node (lf 9224227824150620029082) (lf 846775146571595802) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8121016421) (lf 9445471640749164757018) (lf 8121016421) (lf 8121016421)) (lf 3350935)) (node (node (lf 122606218043535) (lf 1144000075715575836) (lf 122606218043535) (lf 122606218043535)) (node (lf 8657575997) (lf 7305541231908302716936) (lf 8657575997) (lf 8657575997)) (node (lf 2007219) (lf 8781650087062056714310) (lf 2007219) (lf 2007219)) (lf 107212853870620))) (node (node (node (lf 10134560903) (lf 900827139937992756) (lf 10134560903) (lf 10134560903)) (node (lf 12483657890) (lf 1144019866924875840) (lf 12483657890) (lf 12483657890)) (node (lf 14295916741) (lf 7305604284502109274124) (lf 14295916741) (lf 14295916741)) (lf 141304358985967)) (node (node (lf 10403111059) (lf 1135043458626453624) (lf 10403111059) (lf 10403111059)) (node (lf 466967) (lf 999897532962947084) (lf 466967) (lf 466967)) (node (lf 138553297944732) (lf 8781541969884674048014) (lf 138553297944732) (lf 138553297944732)) (lf 3162383)) (node (node (lf 837756402579759250) (lf 1135023663994601556) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 95509714830349899919687724) (lf 990882084149420068) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 13282196226605658472488) (lf 9445723842328297963546) (lf 13282196226605658472488) (lf 13282196226605658472488)) (lf 3342663)) (node (node (lf 105563720712336) (lf 9150422816960100646942) (lf 105563720712336) (lf 105563720712336)) (node (lf 11953868501719538221060) (lf 6051198663690790535176) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 8389566565) (lf 878300893584719896)))) (node (node (node (node (lf 286739) (lf 878294296917508126) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 954855486422417448) (lf 99517413499043) (lf 99517413499043)) (node (lf 4899512329) (lf 8191093033839028895752) (lf 4899512329) (lf 4899512329)) (lf 2089207)) (node (node (lf 7379454313395251101828) (lf 107215269396544) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11745419407) (lf 135800021213210) (lf 11745419407) (lf 11745419407)) (node (lf 14430150857) (lf 9445615748240659480588) (lf 14430150857) (lf 14430150857)) (lf 70926889590881)) (node (node (lf 7822230220957885309074) (lf 1116979578671136798) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362543145) (lf 990890333842407438) (lf 4362543145) (lf 4362543145)) (node (lf 193522637217884) (lf 8781388850795878055956) (lf 193522637217884) (lf 193522637217884)) (lf 3408159)) (node (node (lf 14832345243) (lf 9150422813661565763608) (lf 14832345243) (lf 14832345243)) (node (lf 139100905971885) (lf 990899682174271556) (lf 139100905971885) (lf 139100905971885)) (node (lf 69826438094895) (lf 7305793462074738245692) (lf 69826438094895) (lf 69826438094895)) (lf 3211625))) (node (node (node (lf 1409359877) (lf 954870334661230632) (lf 1409359877) (lf 1409359877)) (node (lf 3154452519) (lf 9298275998224501112872) (lf 3154452519) (lf 3154452519)) (node (lf 1794243) (lf 8781541966586139164680) (lf 1794243) (lf 1794243)) (lf 17114816699)) (node (node (lf 94568470151309) (lf 116561319559252) (lf 94568470151309) (lf 94568470151309)) (node (lf 1369155863667130412) (lf 806234502379896840) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 6241869851) (lf 8117234003248553295886) (lf 6241869851) (lf 6241869851)) (lf 141304224751857)) (node (node (lf 1253401) (lf 94567664451628) (lf 1253401) (lf 1253401)) (node (lf 9150449853405299277976) (lf 990873288056397844) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1892455) (lf 8191345242015231868948) (lf 1892455) (lf 1892455)) (lf 3359031)) (node (node (lf 52228882915343) (lf 6862972507520915324956) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341855) (lf 1153042459476590643) (lf 8523341855) (lf 8523341855)) (node (lf 17248952559) (lf 8191246189211708604484) (lf 17248952559) (lf 17248952559)) (lf 3375485))) (node (node (node (lf 11074183301) (lf 1116999921515298860) (lf 11074183301) (lf 11074183301)) (node (lf 92919941079177) (lf 8412553066105004310580) (lf 92919941079177) (lf 92919941079177)) (node (lf 14698586323) (lf 9445372553860781031436) (lf 14698586323) (lf 14698586323)) (lf 17249050845)) (node (node (lf 9731956873) (lf 1035953271707844708) (lf 9731956873) (lf 9731956873)) (node (lf 103916265447589) (lf 1153019920025387016) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332555767837) (lf 7305757407988951777294) (lf 53332555767837) (lf 53332555767837)) (lf 3383707)) (node (node (lf 12416393353) (lf 105562780729408) (lf 12416393353) (lf 12416393353)) (node (lf 35738222026781) (lf 1112497969947000858) (lf 35738222026781) (lf 35738222026781)) (node (lf 7584145449) (lf 8191201130125690634266) (lf 7584145449) (lf 7584145449)) (lf 3522881)) (node (node (lf 12953313437) (lf 9150620974244193681436) (lf 12953313437) (lf 12953313437)) (node (lf 12953559225) (lf 9445363544462503018504) (lf 12953559225) (lf 12953559225)) (node (lf 2023603) (lf 9445732885811436437596) (lf 2023603) (lf 2023603)) (lf 107214867136570))) (node (node (node (lf 11208351879) (lf 1035935128759353396) (lf 11208351879) (lf 11208351879)) (node (lf 3020201997) (lf 9372062987713613070400) (lf 3020201997) (lf 3020201997)) (node (lf 14832804037) (lf 7231862344203410636812) (lf 14832804037) (lf 14832804037)) (lf 9445881521099734106302)) (node (node (lf 1220629) (lf 783712106733486108) (lf 1220629) (lf 1220629)) (node (lf 1515699) (lf 1112519959240359948) (lf 1515699) (lf 1515699)) (node (lf 53332690001951) (lf 9445723835731228196878) (lf 53332690001951) (lf 53332690001951)) (lf 3293455)) (node (node (lf 981886983952621714) (lf 136349106503776) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 95509714830349899516968988) (lf 1153057305299779620) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16980517093) (lf 7305757420083579682852) (lf 16980517093) (lf 16980517093)) (lf 3391829)) (node (node (lf 1351843) (lf 8855211866882985787432) (lf 1351843) (lf 1351843)) (node (lf 954873085387358340) (lf 8117233999950018412552) (lf 954873085387358340) (lf 954873085387358340)) (lf 7852433461) (lf 954870333587488792)))) (node (node (node (node (lf 1204357) (lf 963877533244899358) (lf 1204357) (lf 1204357)) (node (lf 125906229469349) (lf 1116985074618466344) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646791) (lf 7305757404690416893960) (lf 1646791) (lf 1646791)) (lf 13872528070710259515448)) (node (node (lf 106507) (lf 1116999922857476160) (lf 106507) (lf 106507)) (node (lf 16040452239) (lf 135805658841139) (lf 16040452239) (lf 16040452239)) (node (lf 14430052505) (lf 9445624755439914237964) (lf 14430052505) (lf 14430052505)) (lf 70926889394241)) (node (node (lf 2080579607) (lf 864783497096069160) (lf 2080579607) (lf 2080579607)) (node (lf 8120639529) (lf 1112519959374577678) (lf 8120639529) (lf 8120639529)) (node (lf 1876069) (lf 8191201126827155750932) (lf 1876069) (lf 1876069)) (lf 3195173)) (node (node (lf 121508719730843) (lf 7895918118056491204636) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298023808194401697964) (lf 1071964470836232243) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 140203907735727) (lf 9445615774628938547260) (lf 140203907735727) (lf 140203907735727)) (lf 3359091))) (node (node (node (lf 2483134469) (lf 1035935127954047016) (lf 2483134469) (lf 2483134469)) (node (lf 11342766215) (lf 9371810775139363586092) (lf 11342766215) (lf 11342766215)) (node (lf 5302181903) (lf 9445723832432693313544) (lf 5302181903) (lf 5302181903)) (lf 70926889361469)) (node (node (lf 9961593105863866925062) (lf 1135023667417153620) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 434227) (lf 1112496869227397128) (lf 434227) (lf 434227)) (node (lf 14832853203) (lf 6936669404126758780942) (lf 14832853203) (lf 14832853203)) (lf 1157564759124410608)) (node (node (lf 1261038683667218440) (lf 837768496401563700) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 11585104750433446281242) (lf 1071938082557026324) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 127008828350631) (lf 9445732846229017837588) (lf 127008828350631) (lf 127008828350631)) (lf 3359035)) (node (node (lf 10671579279) (lf 8486340029205837201436) (lf 10671579279) (lf 10671579279)) (node (lf 17114341567) (lf 1153052358504087662) (lf 17114341567) (lf 17114341567)) (node (lf 958515) (lf 8781641078763290329156) (lf 958515) (lf 958515)) (lf 3539325))) (node (node (node (lf 1105927) (lf 107214061436974) (lf 1105927) (lf 1105927)) (node (lf 92919873962120) (lf 8412616119798322495546) (lf 92919873962120) (lf 92919873962120)) (node (lf 8043744303020015894674) (lf 7231790286609372577804) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 139104664395965)) (node (node (lf 9731940489) (lf 1144039662764933220) (lf 9731940489) (lf 9731940489)) (node (lf 134702859460773) (lf 1112470481216372748) (lf 134702859460773) (lf 134702859460773)) (node (lf 12839366271999406669852) (lf 9445579720543152078862) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3293449)) (node (node (lf 32437673631771) (lf 1116998270368809024) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738221977645) (lf 999883785980239898) (lf 35738221977645) (lf 35738221977645)) (node (lf 8121098341) (lf 8117450182627737239578) (lf 8121098341) (lf 8121098341)) (lf 3227973)) (node (node (lf 10537345169) (lf 9372080982320913285148) (lf 10537345169) (lf 10537345169)) (node (lf 565315) (lf 6936615357632695353352) (lf 565315) (lf 565315)) (lf 1859795) (lf 126456924602470))) (node (node (node (lf 1122313) (lf 878307492936286266) (lf 1122313) (lf 1122313)) (node (lf 11611185293) (lf 8486529211176512684116) (lf 11611185293) (lf 11611185293)) (node (lf 14295802005) (lf 8781388846397831544844) (lf 14295802005) (lf 14295802005)) (lf 2105473)) (node (node (lf 46732801187861) (lf 900805697045331996) (lf 46732801187861) (lf 46732801187861)) (node (lf 2023609) (lf 693632411363393550) (lf 2023609) (lf 2023609)) (node (lf 105785658228184424664121374) (lf 6051225691885624573972) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3277077)) (node (node (lf 51129237069845) (lf 1144050654458658936) (lf 51129237069845) (lf 51129237069845)) (node (lf 139101174472891) (lf 990895278289027123) (lf 139101174472891) (lf 139101174472891)) (node (lf 16913400036) (lf 9445579732637779984420) (lf 16913400036) (lf 16913400036)) (lf 3539287)) (node (node (lf 1351717) (lf 8855220874082240544808) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 6051225685288554807304) (lf 56630687899719) (lf 56630687899719)) (lf 16712114357) (lf 878288799225069596)))) (node (node (node (node (lf 1335431) (lf 1135014319085289502) (lf 1335431) (lf 1335431)) (node (lf 125906229436549) (lf 8855464068462118993960) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490495625) (lf 9445579717244617195528) (lf 13490495625) (lf 13490495625)) (lf 1153058410315284664)) (node (node (lf 1206980094170578948) (lf 963880284506996808) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 4362461229) (lf 1112467182413004808) (lf 4362461229) (lf 4362461229)) (node (lf 16711753881) (lf 8781650055176219508748) (lf 16711753881) (lf 16711753881)) (lf 70926084087873)) (node (node (lf 10268893319) (lf 1035920282936459304) (lf 10268893319) (lf 10268893319)) (node (lf 12416622745) (lf 738671706172063764) (lf 12416622745) (lf 12416622745)) (node (lf 15369789637) (lf 8117450179329202356244) (lf 15369789637) (lf 15369789637)) (lf 3211569)) (node (node (lf 12684861581) (lf 7822176177757792567324) (lf 12684861581) (lf 12684861581)) (node (lf 9298023808193998979228) (lf 1153057307447263300) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 139654017630382) (lf 9445624781828193304636) (lf 139654017630382) (lf 139654017630382)) (lf 3375481))) (node (node (node (lf 4630814725) (lf 1144021519011135528) (lf 4630814725) (lf 4630814725)) (node (lf 11745419399) (lf 837765194645454894) (lf 11745419399) (lf 11745419399)) (node (lf 16174882961) (lf 5460875833932270125068) (lf 16174882961) (lf 16174882961)) (lf 14020102025499227422780)) (node (node (lf 96217938911367) (lf 1135024766928781398) (lf 96217938911367) (lf 96217938911367)) (node (lf 1482931) (lf 990890333439754248) (lf 1482931) (lf 1482931)) (node (lf 16846151899) (lf 9445426598155821203470) (lf 16846151899) (lf 16846151899)) (lf 1157563659344281792)) (node (node (lf 10268893321) (lf 1135006071808557108) (lf 10268893321) (lf 10268893321)) (node (lf 16845873339) (lf 1153002877057654804) (lf 16845873339) (lf 16845873339)) (node (lf 1108012517094375590) (lf 7305649328194964455450) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3195197)) (node (node (lf 12819095695) (lf 963856088607408156) (lf 12819095695) (lf 12819095695)) (node (lf 12819226783) (lf 5682227753418909384712) (lf 12819226783) (lf 12819226783)) (node (lf 2023669) (lf 9445804930211334963268) (lf 2023669) (lf 2023669)) (lf 3441023))) (node (node (node (lf 1543626759) (lf 1135014320159031342) (lf 1543626759) (lf 1543626759)) (node (lf 12550791341) (lf 9150620990736868098106) (lf 12550791341) (lf 12550791341)) (node (lf 64327135043605) (lf 8781316788803793485836) (lf 64327135043605) (lf 64327135043605)) (lf 70927023726687)) (node (node (lf 1812111379) (lf 1144040762276560998) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759972) (lf 1112496869495832588) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 139103053766813) (lf 8781532962685419290638) (lf 139103053766813) (lf 139103053766813)) (lf 3244301)) (node (node (lf 85232590957989897410068490) (lf 109960827240520) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 68723839311917) (lf 846766893926080548) (lf 68723839311917) (lf 68723839311917)) (node (lf 6778593321) (lf 8117459189826991996954) (lf 6778593321) (lf 6778593321)) (lf 3162439)) (node (node (lf 864778000343957648) (lf 7379535385880762466334) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 1728707) (lf 8190993954647226564616) (lf 1728707) (lf 1728707)) (lf 2007157) (lf 139651064135806))) (node (node (node (lf 79791760605869319544422404) (lf 1026927929907249210) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1417357) (lf 1144046255204073568) (lf 1417357) (lf 1417357)) (node (lf 1761367) (lf 8117414146134136815628) (lf 1761367) (lf 1761367)) (lf 70927023841345)) (node (node (lf 99516071190675) (lf 1080949682140479516) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564823) (lf 806234502782550030) (lf 1564823) (lf 1564823)) (node (lf 139652943790294) (lf 8117261028144852451348) (lf 139652943790294) (lf 139652943790294)) (lf 3490073)) (node (node (lf 33537050976269) (lf 6862945483724127797272) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021021) (lf 999902479355985980) (lf 139100906021021) (lf 139100906021021)) (node (lf 1957999) (lf 9445615761434799013924) (lf 1957999) (lf 1957999)) (lf 3162463)) (node (node (lf 55528894341157) (lf 9297996775047603634216) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035945575462789314) (lf 8117261021547782684680) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16443547861) (lf 878307490923020316))))) (node (node (node (node (node (lf 286725) (lf 1116999920441557020) (lf 286725) (lf 286725)) (node (lf 88255274414894044026257412) (lf 8412616109902717845544) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4899528773) (lf 7231862342004387381256) (lf 4899528773) (lf 4899528773)) (lf 974951)) (node (node (lf 110512261177481) (lf 900827140743299136) (lf 110512261177481) (lf 110512261177481)) (node (lf 1433647) (lf 9372063014101892137072) (lf 1433647) (lf 1433647)) (node (lf 14967038103) (lf 8117450174931155845132) (lf 14967038103) (lf 14967038103)) (lf 70927023743041)) (node (node (lf 117110136348821) (lf 837756401773658142) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362543157) (lf 891811142040076302) (lf 4362543157) (lf 4362543157)) (node (lf 70925010329693) (lf 7231862348601457147924) (lf 70925010329693) (lf 70925010329693)) (lf 3277083)) (node (node (lf 10537361557) (lf 7896044216647034552344) (lf 10537361557) (lf 10537361557)) (node (lf 139101174472877) (lf 891820490371940420) (lf 139101174472877) (lf 139101174472877)) (node (lf 69826438324271) (lf 8781650068370359042084) (lf 69826438324271) (lf 69826438324271)) (lf 3490145))) (node (node (node (lf 873787397950718084) (lf 878304193193394216) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526040113556504708) (lf 9150666016837537234984) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 647179) (lf 9445615746041636225032) (lf 647179) (lf 647179)) (lf 16980599003)) (node (node (lf 774704907479523460) (lf 1117002671837872200) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1369129474180087848) (lf 806229004821676040) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 136353670561944) (lf 6936642382528994508814) (lf 136353670561944) (lf 136353670561944)) (lf 141304358969585)) (node (node (lf 14429708439) (lf 810742500590780460) (lf 14429708439) (lf 14429708439)) (node (lf 12416524441) (lf 1112496870032703508) (lf 12416524441) (lf 12416524441)) (node (lf 15369543845) (lf 8191246162823429537812) (lf 15369543845) (lf 15369543845)) (lf 3424565)) (node (node (lf 121508719730837) (lf 9150341751067296202780) (lf 121508719730837) (lf 121508719730837)) (node (lf 4228341791) (lf 1071977664975962163) (lf 4228341791) (lf 4228341791)) (node (lf 1056881) (lf 9445732868219250393148) (lf 1056881) (lf 1056881)) (lf 3539321))) (node (node (node (lf 10000375941) (lf 107213927219244) (lf 10000375941) (lf 10000375941)) (node (lf 335909) (lf 7822257255745224917044) (lf 335909) (lf 335909)) (node (lf 16107765904) (lf 8117206980551277395980) (lf 16107765904) (lf 16107765904)) (lf 16980598973)) (node (node (lf 79724190736521) (lf 136352529055840) (lf 79724190736521) (lf 79724190736521)) (node (lf 93091568025198314593337380) (lf 1071931485487259656) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1810525) (lf 8781388847497343172622) (lf 1810525) (lf 1810525)) (lf 3326211)) (node (node (lf 101715094446217) (lf 102264245846074) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548349) (lf 1112492472388780058) (lf 1548349) (lf 1548349)) (node (lf 6913040457) (lf 7231970438291049119770) (lf 6913040457) (lf 6913040457)) (lf 3375425)) (node (node (lf 122608365592719) (lf 8486529180390187106332) (lf 122608365592719) (lf 122608365592719)) (node (lf 11806492703664705601592) (lf 8117197971152999383048) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 2056439) (lf 9445732873716808532038) (lf 2056439) (lf 2056439)) (lf 107213659177000))) (node (node (node (lf 11208302727) (lf 954870335466537012) (lf 11208302727) (lf 11208302727)) (node (lf 12483674274) (lf 9371981922920320254016) (lf 12483674274) (lf 12483674274)) (node (lf 14295916693) (lf 8117261023746805940236) (lf 14295916693) (lf 14295916693)) (lf 141304358985951)) (node (node (lf 14161207443) (lf 1144050657881211000) (lf 14161207443) (lf 14161207443)) (node (lf 516147) (lf 1112511163147206668) (lf 516147) (lf 516147)) (node (lf 138553297895580) (lf 9445624756539425865742) (lf 138553297895580) (lf 138553297895580)) (lf 3211535)) (node (node (lf 981871590655615122) (lf 117657408634966) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 95509714830349899919687708) (lf 1112510065246175268) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 13282196226605524254760) (lf 8781650062872800903194) (lf 13282196226605524254760) (lf 13282196226605524254760)) (lf 3162443)) (node (node (lf 105563586494608) (lf 9297996769550045495326) (lf 105563586494608) (lf 105563586494608)) (node (lf 11953940559313576148996) (lf 6936642379230459625480) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 8389566549) (lf 878304192119652376)))) (node (node (node (node (lf 548883) (lf 878300893987373086) (lf 548883) (lf 548883)) (node (lf 99517413531813) (lf 9298113868637915480104) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512069) (lf 8781388844198808289288) (lf 13490512069) (lf 13490512069)) (lf 2023655)) (node (node (lf 7379454317793297612932) (lf 1026927930309902400) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040452263) (lf 135802302988339) (lf 16040452263) (lf 16040452263)) (node (lf 16711868629) (lf 8117459182130410602508) (lf 16711868629) (lf 16711868629)) (lf 70926889590849)) (node (node (lf 7822230218758660702340) (lf 1134993977180651550) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362543129) (lf 990869991333789710) (lf 4362543129) (lf 4362543129)) (node (lf 15504023779) (lf 7231970434992514236436) (lf 15504023779) (lf 15504023779)) (lf 3440927)) (node (node (lf 86322065875085) (lf 9297996766251510611992) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100905971869) (lf 1112510067393658948) (lf 139100905971869) (lf 139100905971869)) (node (lf 110621361578709332299202606) (lf 8117450201319434911804) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3309929))) (node (node (node (lf 2483101701) (lf 963877533915988008) (lf 2483101701) (lf 2483101701)) (node (lf 6912598055) (lf 9372062974519473537064) (lf 6912598055) (lf 6912598055)) (node (lf 1786050) (lf 9445624753240890982408) (lf 1786050) (lf 1786050)) (lf 16846119099)) (node (node (lf 94568470126724) (lf 1026937276360065108) (lf 94568470126724) (lf 94568470126724)) (node (lf 1369155863667130408) (lf 1112479277041090568) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 8255168603) (lf 8781316789903305113614) (lf 8255168603) (lf 8255168603)) (lf 141304224751809)) (node (node (lf 13745439023113) (lf 1116987275252531244) (lf 13745439023113) (lf 13745439023113)) (node (lf 1531963) (lf 990890334245060628) (lf 1531963) (lf 1531963)) (node (lf 6913024071) (lf 8781641052375011262484) (lf 6913024071) (lf 6913024071)) (lf 3408183)) (node (node (lf 10551960982613777399830) (lf 6862999529118679597084) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575611) (lf 1071978764487606323) (lf 12953575611) (lf 12953575611)) (node (lf 2105585) (lf 8781541999571487998020) (lf 2105585) (lf 2105585)) (lf 3391869))) (node (node (node (lf 13221666949) (lf 1135014320024813612) (lf 13221666949) (lf 13221666949)) (node (lf 101716168319113) (lf 8486340042399976734772) (lf 101716168319113) (lf 101716168319113)) (node (lf 14698602707) (lf 5682263784414951669772) (lf 14698602707) (lf 14698602707)) (lf 17249050813)) (node (node (lf 9731956873) (lf 1080989267981631588) (lf 9731956873) (lf 9731956873)) (node (lf 103916265447573) (lf 1153057303420731400) (lf 103916265447573) (lf 103916265447573)) (node (lf 68725987057693) (lf 8117414147233648443406) (lf 68725987057693) (lf 68725987057693)) (lf 3178761)) (node (node (lf 1253513) (lf 1026926277821235264) (lf 1253513) (lf 1253513)) (node (lf 68723839311931) (lf 990876586591281178) (lf 68723839311931) (lf 68723839311931)) (node (lf 8121016393) (lf 8781496940485470027802) (lf 8121016393) (lf 8121016393)) (lf 3547567)) (node (node (lf 10671562897) (lf 9150666010240467468316) (lf 10671562897) (lf 10671562897)) (node (lf 17248559293) (lf 5460875831733246869512) (lf 17248559293) (lf 17248559293)) (node (lf 2056419) (lf 9445804943405474496604) (lf 2056419) (lf 2056419)) (lf 107215269789760))) (node (node (node (lf 13355835527) (lf 1116999922052169780) (lf 13355835527) (lf 13355835527)) (node (lf 4094009357) (lf 8486529204579442917448) (lf 4094009357) (lf 4094009357)) (node (lf 16443482325) (lf 7305649320498383061004) (lf 16443482325) (lf 16443482325)) (lf 9445881521099733975230)) (node (node (lf 29139004497941) (lf 810733704497758236) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564857) (lf 1153019920293822476) (lf 1564857) (lf 1564857)) (node (lf 69825498701855) (lf 8781650056275731136526) (lf 69825498701855) (lf 69825498701855)) (lf 3326223)) (node (node (lf 1286173) (lf 138548129792096) (lf 1286173) (lf 1286173)) (node (lf 106115557187765) (lf 882808893070671932) (lf 106115557187765) (lf 106115557187765)) (node (lf 16175112365) (lf 8117414159328276348964) (lf 16175112365) (lf 16175112365)) (lf 3359063)) (node (node (lf 15235063971) (lf 9297933724652820332584) (lf 15235063971) (lf 15235063971)) (node (lf 1026930679425286276) (lf 8191020976244990836744) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16980582645) (lf 107212585041944)))) (node (node (node (node (lf 1335429) (lf 107212987695134) (lf 1335429) (lf 1335429)) (node (lf 125905424130181) (lf 1134999473396383784) (lf 125905424130181) (lf 125905424130181)) (node (lf 13490512009) (lf 8117414143935113560072) (lf 13490512009) (lf 13490512009)) (lf 17249018101)) (node (node (lf 122891) (lf 1135014321366990912) (lf 122891) (lf 122891)) (node (lf 131403384938639) (lf 1112466082901360648) (lf 131403384938639) (lf 131403384938639)) (node (lf 16711852233) (lf 8191345237617185357836) (lf 16711852233) (lf 16711852233)) (lf 70926621089889)) (node (node (lf 5838675991) (lf 963862688898400296) (lf 5838675991) (lf 5838675991)) (node (lf 8120639513) (lf 1152999578522771470) (lf 8120639513) (lf 8120639513)) (node (lf 6778806341) (lf 8781496937186935144468) (lf 6778806341) (lf 6778806341)) (lf 3227941)) (node (node (lf 10537312397) (lf 711654509474201628) (lf 10537312397) (lf 10537312397)) (node (lf 9298023808194401697948) (lf 1071964475467087940) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 139654084813030) (lf 8117459208518689669180) (lf 139654084813030) (lf 139654084813030)) (lf 3391859))) (node (node (node (lf 4630618117) (lf 1080971124227833896) (lf 4630618117) (lf 4630618117)) (node (lf 15503532199) (lf 9371972904725949218860) (lf 15503532199) (lf 15503532199)) (node (lf 7449862223) (lf 8781650052977196253192) (lf 7449862223) (lf 7449862223)) (lf 14020102025499227619420)) (node (node (lf 9961593105864873598986) (lf 117660831187030) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 483379) (lf 891787497708085256) (lf 483379) (lf 483379)) (node (lf 16846135515) (lf 7231817309306648477710) (lf 16846135515) (lf 16846135515)) (lf 1157564759124410560)) (node (node (lf 10268893333) (lf 864790094165835828) (lf 10268893333) (lf 10268893333)) (node (lf 12819341499) (lf 1071955127537877012) (lf 12819341499) (lf 12819341499)) (node (lf 131407143297191) (lf 9445804903823055896596) (lf 131407143297191) (lf 131407143297191)) (lf 3391803)) (node (node (lf 12819095707) (lf 9150422815860589019164) (lf 12819095707) (lf 12819095707)) (node (lf 12819325103) (lf 1153057310265835630) (lf 12819325103) (lf 12819325103)) (node (lf 1007699) (lf 9445723865418042146884) (lf 1007699) (lf 1007699)) (lf 3359103))) (node (node (node (lf 1006706695) (lf 1035935128356700206) (lf 1006706695) (lf 1006706695)) (node (lf 101166412513416) (lf 8412670162993851039802) (lf 101166412513416) (lf 101166412513416)) (node (lf 1744981) (lf 7305577262904345001996) (lf 1744981) (lf 1744981)) (lf 16980353213)) (node (node (lf 1187981) (lf 1080990367493259366) (lf 1187981) (lf 1187981)) (node (lf 134702859460757) (lf 1112473779751305228) (lf 134702859460757) (lf 134702859460757)) (node (lf 12839492374438441861148) (lf 7305793436785970806798) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3326217)) (node (node (lf 85231410240267290920763402) (lf 1135012668878323776) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738221977629) (lf 1071941381091909658) (lf 35738221977629) (lf 35738221977629)) (node (lf 7584129065) (lf 8191237158922709663770) (lf 7584129065) (lf 7584129065)) (lf 3260741)) (node (node (lf 12953297049) (lf 6862945487022662680606) (lf 12953297049) (lf 12953297049)) (node (lf 581699) (lf 7231763262812585050120) (lf 581699) (lf 581699)) (lf 1859763) (lf 131954482741360))) (node (node (node (lf 9740061028098481635332) (lf 900827140340645946) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1417381) (lf 1080990361923141728) (lf 1417381) (lf 1417381)) (node (lf 16443416725) (lf 9445471633052583362572) (lf 16443416725) (lf 16443416725)) (lf 70927023841401)) (node (node (lf 83417800140907063963435012) (lf 954848892573876252) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1564851) (lf 806229005224329230) (lf 1564851) (lf 1564851)) (node (lf 140202699612375) (lf 6936669407425293664276) (lf 140202699612375) (lf 140202699612375)) (lf 3375385)) (node (node (lf 33537051025421) (lf 1144052853481914492) (lf 33537051025421) (lf 33537051025421)) (node (lf 103916399665309) (lf 1112510066856788028) (lf 103916399665309) (lf 103916399665309)) (node (lf 16107995308) (lf 7305793448880598712356) (lf 16107995308) (lf 16107995308)) (lf 3195229)) (node (node (lf 29140078370853) (lf 8412526037910170271784) (lf 29140078370853) (lf 29140078370853)) (node (lf 98530627489893313900199942) (lf 6936669400828223897608) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16980549861) (lf 878294296783290396)))) (node (node (node (node (lf 1597575) (lf 1144021518340046878) (lf 1597575) (lf 1597575)) (node (lf 6641602578041397330052) (lf 9150611973642008690728) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490495625) (lf 7305793433487435923464) (lf 13490495625) (lf 13490495625)) (lf 2056315)) (node (node (lf 1206988890263601156) (lf 109964249792584) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 4362461225) (lf 666607515064238088) (lf 4362461225) (lf 4362461225)) (node (lf 136353804878024) (lf 9445732841830971326476) (lf 136353804878024) (lf 136353804878024)) (lf 116061638510497148122693696)) (node (node (lf 14429659287) (lf 1080956279210246184) (lf 14429659287) (lf 14429659287)) (node (lf 16711622837) (lf 806234503185203220) (lf 16711622837) (lf 16711622837)) (node (lf 15369789605) (lf 8191237155624174780436) (lf 15369789605) (lf 15369789605)) (lf 3244337)) (node (node (lf 14832345229) (lf 756690505747988508) (lf 14832345229) (lf 14832345229)) (node (lf 4362592315) (lf 990900775847247923) (lf 4362592315) (lf 4362592315)) (node (lf 1974385) (lf 8191345264005464424508) (lf 1974385) (lf 1974385)) (lf 3408249))) (node (node (node (lf 9463472261) (lf 878300894926897196) (lf 9463472261) (lf 9463472261)) (node (lf 15503581351) (lf 8412553062806469427246) (lf 15503581351) (lf 15503581351)) (node (lf 1966280) (lf 5682236762817187397644) (lf 1966280) (lf 1966280)) (lf 14020088513050675216444)) (node (node (lf 86871083442310) (lf 1144031966183538774) (lf 86871083442310) (lf 86871083442310)) (node (lf 1532083) (lf 1112510063367127048) (lf 1532083) (lf 1532083)) (node (lf 14967070875) (lf 6936714440123032567822) (lf 14967070875) (lf 14967070875)) (lf 3162371)) (node (node (lf 1253527) (lf 1144013271063314484) (lf 1253527) (lf 1253527)) (node (lf 138001394393243) (lf 1153057304226037780) (lf 138001394393243) (lf 138001394393243)) (node (lf 1108016365720617126) (lf 8117306067439661121562) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3277117)) (node (node (lf 14966579343) (lf 9371909845535072895004) (lf 14966579343) (lf 14966579343)) (node (lf 17114325167) (lf 6051162634893771505672) (lf 17114325167) (lf 17114325167)) (node (lf 2056437) (lf 8191345269503022563398) (lf 2056437) (lf 2056437)) (lf 3539327))) (node (node (node (lf 2617368583) (lf 1144021519413788718) (lf 2617368583) (lf 2617368583)) (node (lf 102266259734690) (lf 9298276008120105762874) (lf 102266259734690) (lf 102266259734690)) (node (lf 12544308438262509879364) (lf 9445399575458545303564) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 115457138711704186634747998)) (node (node (lf 10134659219) (lf 1117024662070427760) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 1112497969007476748) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 139103053717661) (lf 9445615749340171108366) (lf 139103053717661) (lf 139103053717661)) (lf 3260685)) (node (node (lf 102815008792731) (lf 1135017066924834888) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723570810909) (lf 891802890870874148) (lf 68723570810909) (lf 68723570810909)) (node (lf 8121098281) (lf 8781541976481743814682) (lf 8121098281) (lf 8121098281)) (lf 3211591)) (node (node (lf 86871888822416) (lf 7822257243650597011486) (lf 86871888822416) (lf 86871888822416)) (node (lf 1859779) (lf 8781289765007005958152) (lf 1859779) (lf 1859779)) (lf 8389599349) (lf 878287699444989976))) (node (node (node (lf 9740205152083657170950) (lf 1035935129162006586) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 103915460010125) (lf 1144050653250650208) (lf 103915460010125) (lf 103915460010125)) (node (lf 12618104422856248672278) (lf 8191201122429109239820) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 70927023808625)) (node (node (lf 99516339658901) (lf 1116978479159509020) (lf 99516339658901) (lf 99516339658901)) (node (lf 2023615) (lf 846754799298174990) (lf 2023615) (lf 2023615)) (node (lf 122610177982622) (lf 8191048004439824875540) (lf 122610177982622) (lf 122610177982622)) (lf 3522841)) (node (node (lf 51129237020685) (lf 9371702677753190219800) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115557138605) (lf 1112511166368432188) (lf 106115557138605) (lf 106115557138605)) (node (lf 69826572574823) (lf 8117459195324550135844) (lf 69826572574823) (lf 69826572574823)) (lf 3318163)) (node (node (lf 88253503491431971867082756) (lf 864783493874843688) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 963880284776317062) (lf 8191047997842755108872) (lf 963880284776317062) (lf 963880284776317062)) (lf 16443547829) (lf 900827138327379996))))) (node (node (node (node (node (lf 155655) (lf 1135014318951071772) (lf 155655) (lf 155655)) (node (lf 88255274414894044227608580) (lf 8486403086197690269736) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 40136939708425) (lf 7305649318299359805448) (lf 40136939708425) (lf 40136939708425)) (lf 974935)) (node (node (lf 6198790635083801870468) (lf 954870336271843392) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7449468967) (lf 135798813253640) (lf 7449468967) (lf 7449468967)) (node (lf 14430036119) (lf 8191237151226128269324) (lf 14430036119) (lf 14430036119)) (lf 70927023611969)) (node (node (lf 6641530511650192507012) (lf 900806796556959774) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3825639449) (lf 1112497969141694478) (lf 3825639449) (lf 3825639449)) (node (lf 193520556818524) (lf 7305649324896429572116) (lf 193520556818524) (lf 193520556818524)) (lf 3326235)) (node (node (lf 10537361549) (lf 837753100017549336) (lf 10537361549) (lf 10537361549)) (node (lf 139101174472861) (lf 1112497972765573188) (lf 139101174472861) (lf 139101174472861)) (node (lf 69826438291535) (lf 9445732855025110859812) (lf 69826438291535) (lf 69826438291535)) (lf 3514795))) (node (node (node (lf 1089541) (lf 878307491728326696) (lf 1089541) (lf 1089541)) (node (lf 8412526040113757855876) (lf 9298239969427482083368) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 876611) (lf 8117459179931387346952) (lf 876611) (lf 876611)) (lf 16980598971)) (node (node (lf 85771571798148) (lf 1135017070347386952) (lf 85771571798148) (lf 85771571798148)) (node (lf 11216124835161132335144) (lf 1112473779482869768) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 1794139) (lf 7231790287708884205582) (lf 1794139) (lf 1794139)) (lf 141304358969537)) (node (node (lf 14429642887) (lf 837764098355052588) (lf 14429642887) (lf 14429642887)) (node (lf 16711622825) (lf 891794094777851924) (lf 16711622825) (lf 16711622825)) (node (lf 134705543946405) (lf 8781541973183208931348) (lf 134705543946405) (lf 134705543946405)) (lf 3506485)) (node (node (lf 8117414155484147122316) (lf 9297915703657241051164) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228243487) (lf 1071977669606621276) (lf 4228243487) (lf 4228243487)) (node (lf 17248952559) (lf 9445804925813288452156) (lf 17248952559) (lf 17248952559)) (lf 3187075))) (node (node (node (lf 11074117765) (lf 1026927928967725100) (lf 11074117765) (lf 11074117765)) (node (lf 2751766537) (lf 7896044232040197341236) (lf 2751766537) (lf 2751766537)) (node (lf 5839167571) (lf 8190993956846249820172) (lf 5839167571) (lf 5839167571)) (lf 139105067049149)) (node (node (lf 9731956877) (lf 138551552344160) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593337364) (lf 1071955126732570632) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 68725718605853) (lf 9445471634152094990350) (lf 68725718605853) (lf 68725718605853)) (lf 3514795)) (node (node (lf 10268876937) (lf 1116994971833925690) (lf 10268876937) (lf 10268876937)) (node (lf 35738222026805) (lf 1112496870435356698) (lf 35738222026805) (lf 35738222026805)) (node (lf 6913040425) (lf 7305757414586021543962) (lf 6913040425) (lf 6913040425)) (lf 3408193)) (node (node (lf 8191210140077751713934) (lf 9150611967044938924060) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575613) (lf 8190984947447971807240) (lf 12953575613) (lf 12953575613)) (node (lf 2023651) (lf 9445804931310846591046) (lf 2023651) (lf 2023651)) (lf 107213927612460))) (node (node (node (lf 13355786375) (lf 107214464090164) (lf 13355786375) (lf 13355786375)) (node (lf 1417261) (lf 9150666030031676768320) (lf 1417261) (lf 1417261)) (node (lf 121510330785941) (lf 8781343810401557757964) (lf 121510330785941) (lf 121510330785941)) (lf 141304358887647)) (node (node (lf 14161240211) (lf 1144052856904466556) (lf 14161240211) (lf 14161240211)) (node (lf 417815) (lf 1071933684510515212) (lf 417815) (lf 417815)) (node (lf 1826911) (lf 8191345238716696985614) (lf 1826911) (lf 1826911)) (lf 3244303)) (node (node (lf 981886983952629915) (lf 1117010364996714582) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 95509714830349899919622172) (lf 1071946878650048548) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 7449960547) (lf 9445804907121590779930) (lf 7449960547) (lf 7449960547)) (lf 3244363)) (node (node (lf 1335331) (lf 6641602578033813061672) (lf 1335331) (lf 1335331)) (node (lf 11953940565910645915652) (lf 7231790284410349322248) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 8389566517) (lf 878307490654584856)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900827138461597726) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119098552453) (lf 9371900844932887904296) (lf 95119098552453) (lf 95119098552453)) (node (lf 13490512069) (lf 9445471630853560107016) (lf 13490512069) (lf 13490512069)) (lf 2023639)) (node (node (lf 7379454317793767399558) (lf 1035935129564659776) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12819226767) (lf 135802974158899) (lf 12819226767) (lf 12819226767)) (node (lf 14430150809) (lf 8191246158425383026700) (lf 14430150809) (lf 14430150809)) (lf 70926889525345)) (node (node (lf 7822230220957683957892) (lf 774711504548495400) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120705081) (lf 1112510063769780238) (lf 8120705081) (lf 8120705081)) (node (lf 15504007331) (lf 7305757411287486660628) (lf 15504007331) (lf 15504007331)) (lf 3490079)) (node (node (lf 103914386186389) (lf 6198817663272125448220) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100905906333) (lf 999906881429028932) (lf 139100905906333) (lf 139100905906333)) (node (lf 140203907735783) (lf 8191237177614407335996) (lf 140203907735783) (lf 140203907735783)) (lf 3285391))) (node (node (node (lf 4630585349) (lf 107213658783784) (lf 4630585349) (lf 4630585349)) (node (lf 11342766243) (lf 9372080988917983051816) (lf 11342766243) (lf 11342766243)) (node (lf 6375989319) (lf 8191345235418162102280) (lf 6375989319) (lf 6375989319)) (lf 1144052860663316666)) (node (node (lf 1171471) (lf 1035944475614822484) (lf 1171471) (lf 1171471)) (node (lf 1369155863667114024) (lf 846751500763291656) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 6376087579) (lf 9445399576558056931342) (lf 6376087579) (lf 6376087579)) (lf 141304224686273)) (node (node (lf 31337759285257) (lf 1135001673762045996) (lf 31337759285257) (lf 31337759285257)) (node (lf 11585104751533025091634) (lf 1112510064172433428) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 7449927751) (lf 9445723839029763080212) (lf 7449927751) (lf 7449927751)) (lf 3424567)) (node (node (lf 10551960982613777367054) (lf 7379535384781250838556) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575599) (lf 1153043562411065438) (lf 12953575599) (lf 12953575599)) (node (lf 1007733) (lf 9445624786226239815748) (lf 1007733) (lf 1007733)) (lf 3416479))) (node (node (node (lf 13221798021) (lf 878300895061114926) (lf 13221798021) (lf 13221798021)) (node (lf 828755251310133384) (lf 9150422829054728552500) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14430134419) (lf 6051198665889813790732) (lf 14430134419) (lf 14430134419)) (lf 16980549853)) (node (node (lf 1187983) (lf 1117018065000661092) (lf 1187983) (lf 1187983)) (node (lf 101716973625493) (lf 806222408020246540) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725718556701) (lf 8191201123528620867598) (lf 68725718556701) (lf 68725718556701)) (lf 3211529)) (node (node (lf 1515673) (lf 1035933477075992640) (lf 1515673) (lf 1515673)) (node (lf 33539064504365) (lf 990890334647713818) (lf 33539064504365) (lf 33539064504365)) (node (lf 8121016361) (lf 9445579727140221845530) (lf 8121016361) (lf 8121016361)) (lf 3178821)) (node (node (lf 12953313433) (lf 9298275991627431346204) (lf 12953313433) (lf 12953313433)) (node (lf 17248559289) (lf 5682236760618164142088) (lf 17248559289) (lf 17248559289)) (node (lf 2056403) (lf 9445804944504986124382) (lf 2056403) (lf 2056403)) (lf 117660831580246))) (node (node (node (lf 13355901063) (lf 1135014320561684532) (lf 13355901063) (lf 13355901063)) (node (lf 33538124849165) (lf 9150611991234194735176) (lf 33538124849165) (lf 33538124849165)) (node (lf 14832803989) (lf 8117306059743079727116) (lf 14832803989) (lf 14832803989)) (lf 9445881518900173848766)) (node (node (lf 46731190542357) (lf 837755302262030364) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515687) (lf 1153057303689166860) (lf 1515687) (lf 1515687)) (node (lf 69825364418591) (lf 9445732842930482954254) (lf 69825364418591) (lf 69825364418591)) (lf 3195157)) (node (node (lf 15944730714125) (lf 139647641436256) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557187757) (lf 1112496872717058108) (lf 106115557187757) (lf 106115557187757)) (node (lf 16980517037) (lf 8191201135623248773156) (lf 16980517037) (lf 16980517037)) (lf 3408215)) (node (node (lf 1368227) (lf 9371720700947792756776) (lf 1368227) (lf 1368227)) (node (lf 1026937276495052932) (lf 8781316786604770230280) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16712114405) (lf 1116999920173121560)))) (node (node (node (node (lf 1597573) (lf 1026927928028200990) (lf 1597573) (lf 1597573)) (node (lf 99517413499013) (lf 1144006672785342504) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490512009) (lf 8191201120230085984264) (lf 13490512009) (lf 13490512009)) (lf 16712114361)) (node (node (lf 221195) (lf 1144021520621748288) (lf 221195) (lf 221195)) (node (lf 1071961176664227982) (lf 639585917299965960) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295834777) (lf 8781641047976964751372) (lf 14295834777) (lf 14295834777)) (lf 70926621089857)) (node (node (lf 5838725143) (lf 92368641196072) (lf 5838725143) (lf 5838725143)) (node (lf 12953526453) (lf 1153057303823384590) (lf 12953526453) (lf 12953526453)) (node (lf 7852564549) (lf 9445579723841686962196) (lf 7852564549) (lf 7852564549)) (lf 3309861)) (node (node (lf 12684861589) (lf 9371657643955939688476) (lf 12684861589) (lf 12684861589)) (node (lf 9298023808194401632412) (lf 1112519962998456388) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 131957436235950) (lf 8191246184813662093372) (lf 131957436235950) (lf 131957436235950)) (lf 3539315))) (node (node (node (lf 2483200005) (lf 1116999921246863400) (lf 2483200005) (lf 2483200005)) (node (lf 11745419427) (lf 9372062976718496792620) (lf 11745419427) (lf 11745419427)) (node (lf 6375989263) (lf 9445732839631948070920) (lf 6375989263) (lf 6375989263)) (lf 14020102025499227619388)) (node (node (lf 96216999387271) (lf 1035945575126450262) (lf 96216999387271) (lf 96216999387271)) (node (lf 417827) (lf 891811141637423112) (lf 417827) (lf 417827)) (node (lf 14832853147) (lf 8117261024846317568014) (lf 14832853147) (lf 14832853147)) (lf 1157564759124345024)) (node (node (lf 84122774184073) (lf 1080962876280012852) (lf 84122774184073) (lf 84122774184073)) (node (lf 105016045559963) (lf 1071938083161489428) (lf 105016045559963) (lf 105016045559963)) (node (lf 1108016365720846534) (lf 6936714446720102334490) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3440955)) (node (node (lf 14966579355) (lf 9297996768450533867548) (lf 14966579355) (lf 14966579355)) (node (lf 12819325087) (lf 5239505895649074839560) (lf 12819325087) (lf 12819325087)) (node (lf 1007667) (lf 8781650085962545086532) (lf 1007667) (lf 1007667)) (lf 3383707))) (node (node (node (lf 1543577607) (lf 1080971124630487086) (lf 1543577607) (lf 1543577607)) (node (lf 101166412497032) (lf 8486457139288823463994) (lf 101166412497032) (lf 101166412497032)) (node (lf 46734814781461) (lf 8117234002149041668108) (lf 46734814781461) (lf 46734814781461)) (lf 9445872513900345000124)) (node (node (lf 1187977) (lf 1117019164512288870) (lf 1187977) (lf 1187977)) (node (lf 134702322458773) (lf 806234502648332300) (lf 134702322458773) (lf 134702322458773)) (node (lf 12839492372788973043740) (lf 8117450176030667472910) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3178765)) (node (node (lf 85232590831888008332066826) (lf 1144019868133081152) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723839311925) (lf 1112519960179884058) (lf 68723839311925) (lf 68723839311925)) (node (lf 8121000009) (lf 8781532969282489057306) (lf 8121000009) (lf 8121000009)) (lf 3293509)) (node (node (lf 12953297041) (lf 9371702681051725103134) (lf 12953297041) (lf 12953297041)) (node (lf 1614019) (lf 7305550239107557474312) (lf 1614019) (lf 1614019)) (lf 1728691) (lf 136352529252472))) (node (node (node (lf 9740205143286557491204) (lf 954870335869190202) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12684992653) (lf 1144040757645852768) (lf 12684992653) (lf 12684992653)) (node (lf 121510330671253) (lf 7231970430594467725324) (lf 121510330671253) (lf 121510330671253)) (lf 70927023841393)) (node (node (lf 83418980732527781374738436) (lf 85771571429404) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466535) (lf 1112473779885522958) (lf 1466535) (lf 1466535)) (node (lf 140202699612319) (lf 7231817312605183361044) (lf 140202699612319) (lf 140202699612319)) (lf 3408153)) (node (node (lf 51129237069837) (lf 6862891440528599253016) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100906021045) (lf 999902477677985843) (lf 139100906021045) (lf 139100906021045)) (node (lf 16913399980) (lf 8117450188125295378468) (lf 16913399980) (lf 16913399980)) (lf 3277149)) (node (node (lf 55528357437477) (lf 9371756729744811786280) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217785703672605851654) (lf 7231817306008113594376) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16980549845) (lf 878300893853155356)))) (node (node (node (node (lf 1335443) (lf 774711499381112872) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855906) (lf 8855473075661373751336) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1646729) (lf 8117450172732132589576) (lf 1646729) (lf 1646729)) (lf 8523849851)) (node (node (lf 1206988891270258698) (lf 1026930679290298440) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 4362444841) (lf 806225706286743560) (lf 4362444841) (lf 4362444841)) (node (lf 117661972889752) (lf 9445804899425009385484) (lf 117661972889752) (lf 117661972889752)) (lf 141304359002361)) (node (node (lf 10671546515) (lf 1116985076229275688) (lf 10671546515) (lf 10671546515)) (node (lf 12953526441) (lf 1112479277846396948) (lf 12953526441) (lf 12953526441)) (node (lf 125909316706469) (lf 8781532965983954173972) (lf 125909316706469) (lf 125909316706469)) (lf 3309873)) (node (node (lf 14832607389) (lf 8412471988117571960860) (lf 14832607389) (lf 14832607389)) (node (lf 4362592303) (lf 1112510067527876678) (lf 4362592303) (lf 4362592303)) (node (lf 8657969263) (lf 8781641074365243818044) (lf 8657969263) (lf 8657969263)) (lf 3424633))) (node (node (node (lf 10000343173) (lf 878304193461829676) (lf 10000343173) (lf 10000343173)) (node (lf 15503515783) (lf 9150422825756193669166) (lf 15503515783) (lf 15503515783)) (node (lf 1638544) (lf 6051171644292049518604) (lf 1638544) (lf 1638544)) (lf 14020102025498824769596)) (node (node (lf 95667176464518) (lf 125357412614240) (lf 95667176464518) (lf 95667176464518)) (node (lf 1466531) (lf 999873890375589896) (lf 1466531) (lf 1466531)) (node (lf 14698569883) (lf 7305649321597894688782) (lf 14698569883) (lf 14698569883)) (lf 3195139)) (node (node (lf 10268876937) (lf 864793392700719162) (lf 10268876937) (lf 10268876937)) (node (lf 12819325083) (lf 738675004706947098) (lf 12819325083) (lf 12819325083)) (node (lf 9076870067985174806694) (lf 8191093043734633545754) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309885)) (node (node (lf 14966841503) (lf 1116978477548699676) (lf 14966841503) (lf 14966841503)) (node (lf 17114325151) (lf 6936606350433440595976) (lf 17114325151) (lf 17114325151)) (node (lf 2007267) (lf 8781641079862801956934) (lf 2007267) (lf 2007267)) (lf 3178881))) (node (node (node (lf 4764852231) (lf 878304193998700596) (lf 4764852231) (lf 4764852231)) (node (lf 11678351522) (lf 1080969471202164800) (lf 11678351522) (lf 11678351522)) (node (lf 12544308438262509879316) (lf 6936669403027247153164) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 115457138711704186634747966)) (node (node (lf 10403094675) (lf 1135039060579942512) (lf 10403094675) (lf 10403094675)) (node (lf 9002839869819446395028) (lf 990890333708189708) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 138553297944788) (lf 8117459183229922230286) (lf 138553297944788) (lf 138553297944788)) (lf 3293453)) (node (node (lf 120409073885339) (lf 116557897007188) (lf 120409073885339) (lf 120409073885339)) (node (lf 68723570745373) (lf 891811143516471332) (lf 68723570745373) (lf 68723570745373)) (node (lf 8120770601) (lf 9445624763136495632410) (lf 8120770601) (lf 8120770601)) (lf 3227975)) (node (node (lf 105563720745112) (lf 837756398552432670) (lf 105563720745112) (lf 105563720745112)) (node (lf 1613893) (lf 9445372551661757775880) (lf 1613893) (lf 1613893)) (lf 8121131093) (lf 878288798956634136))) (node (node (node (lf 9740205152083657170948) (lf 1116999922454822970) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12684992677) (lf 9150621013826612281444) (lf 12684992677) (lf 12684992677)) (node (lf 14967038163) (lf 8781496932788888633356) (lf 14967038163) (lf 14967038163)) (lf 70927023808609)) (node (node (lf 117108525703317) (lf 1134992877669023772) (lf 117108525703317) (lf 117108525703317)) (node (lf 1368215) (lf 1112492471583473678) (lf 1368215) (lf 1368215)) (node (lf 139652943790238) (lf 8781343814799604269076) (lf 139652943790238) (lf 139652943790238)) (lf 3162395)) (node (node (lf 51131384569877) (lf 6862999526919656341528) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557138589) (lf 1071960072789655603) (lf 106115557138589) (lf 106115557138589)) (node (lf 62129856897071) (lf 8781541981979301953572) (lf 62129856897071) (lf 62129856897071)) (lf 3342687)) (node (node (lf 88255274414894044227608610) (lf 8855301938875533361192) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1035937878814244998) (lf 8781343808202534502408) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16443416757) (lf 954870333855924252))))) (node (node (node (node (node (lf 286727) (lf 1144021518205829148) (lf 286727) (lf 286727)) (node (lf 95119098552483) (lf 9150485872852442087464) (lf 95119098552483) (lf 95119098552483)) (node (lf 4899528713) (lf 8117306057544056471560) (lf 4899528713) (lf 4899528713)) (lf 2040055)) (node (node (lf 7379382255801213173892) (lf 963877535526600768) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7449468943) (lf 135799215906830) (lf 7449468943) (lf 7449468943)) (node (lf 9076798001593970114710) (lf 8781532961585907662860) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70926889590897)) (node (node (lf 7822122132367603810436) (lf 86871083057182) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120639541) (lf 990869989521514510) (lf 8120639541) (lf 8120639541)) (node (lf 1585337444088922204) (lf 8117306064141126238228) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3490077)) (node (node (lf 12684861595) (lf 8486340027006813945880) (lf 12684861595) (lf 12684861595)) (node (lf 103915996946589) (lf 990899676335603763) (lf 103915996946589) (lf 103915996946589)) (node (lf 69826438291503) (lf 9445804912619148918820) (lf 69826438291503) (lf 69826438291503)) (lf 3178857))) (node (node (node (lf 872488965) (lf 900827139132686376) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 9372026945722454507560) (lf 1368103) (lf 1368103)) (node (lf 12175328519692063621130) (lf 8191246156226359771144) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 17114816731)) (node (node (lf 94567664820356) (lf 1144024269602144328) (lf 94567664820356) (lf 94567664820356)) (node (lf 1369155862459154472) (lf 738665109102297096) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 6376104027) (lf 7305577264003856629774) (lf 6376104027) (lf 6376104027)) (lf 141304358904001)) (node (node (lf 7895918115861830975622) (lf 864785696119324716) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622809) (lf 1112497969544347668) (lf 16711622809) (lf 16711622809)) (node (lf 1099004218327990436) (lf 9445624759837960749076) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3522869)) (node (node (lf 1302559) (lf 9371702679952213475356) (lf 1302559) (lf 1302559)) (node (lf 8523341871) (lf 1112519964609069148) (lf 8523341871) (lf 8523341871)) (node (lf 1974511) (lf 8117459212916736180292) (lf 1974511) (lf 1974511)) (lf 3219847))) (node (node (node (lf 13221601413) (lf 1035935128222482476) (lf 13221601413) (lf 13221601413)) (node (lf 335881) (lf 837768493180338228) (lf 335881) (lf 335881)) (node (lf 14430150867) (lf 8781289767206029213708) (lf 14430150867) (lf 14430150867)) (lf 17249050869)) (node (node (lf 9731956877) (lf 139651063988320) (lf 9731956877) (lf 9731956877)) (node (lf 93091568007182266614972436) (lf 1112519958971924488) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 68725987057749) (lf 7231970431693979353102) (lf 68725987057749) (lf 68725987057749)) (lf 3547567)) (node (node (lf 12416393365) (lf 1135009370343440442) (lf 12416393365) (lf 12416393365)) (node (lf 35738222026797) (lf 891797393312735258) (lf 35738222026797) (lf 35738222026797)) (node (lf 8121098343) (lf 8117414153830718210074) (lf 8121098343) (lf 8121098343)) (lf 3440961)) (node (node (lf 10671595665) (lf 8855473069064303984668) (lf 10671595665) (lf 10671595665)) (node (lf 17248559295) (lf 8781280757807751200776) (lf 17248559295) (lf 17248559295)) (node (lf 2023635) (lf 8781650099156684619868) (lf 2023635) (lf 2023635)) (lf 107214464483380))) (node (node (node (lf 10134610055) (lf 1026927929504596020) (lf 10134610055) (lf 10134610055)) (node (lf 4094009381) (lf 9372026958916594040896) (lf 4094009381) (lf 4094009381)) (node (lf 117112149942421) (lf 9445426597056309575692) (lf 117112149942421) (lf 117112149942421)) (lf 9445881521099734106334)) (node (node (lf 7748434236364146507923) (lf 756690508969213980) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123072213014) (lf 1071955127001006092) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825498701911) (lf 8781641049076476379150) (lf 69825498701911) (lf 69825498701911)) (lf 3260687)) (node (node (lf 981886983818403986) (lf 1135024763506229334) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 95509714816837451367415836) (lf 1071946879254511652) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8255299691) (lf 7231970443788607258660) (lf 8255299691) (lf 8255299691)) (lf 3375445)) (node (node (lf 11208532131) (lf 774711501327269928) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276696404162) (lf 7305577260705321746440) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 7852564533) (lf 900827138058944536)))) (node (node (node (node (lf 1106053) (lf 954870333990141982) (lf 1106053) (lf 1106053)) (node (lf 125905692598437) (lf 1080956277062631464) (lf 125905692598437) (lf 125905692598437)) (node (lf 110514274869385) (lf 7231970428395444469768) (lf 110514274869385) (lf 110514274869385)) (lf 2039929)) (node (node (lf 7379454317793767399556) (lf 1080971125838446656) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16040583343) (lf 135804450734131) (lf 16040583343) (lf 16040583343)) (node (lf 16711868617) (lf 8781541968785162420236) (lf 16711868617) (lf 16711868617)) (lf 70926889525313)) (node (node (lf 7822230220957885309060) (lf 837761899331797032) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3825541145) (lf 1071955127135223822) (lf 3825541145) (lf 3825541145)) (node (lf 1035953273856082082) (lf 8117414150532183326740) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3178789)) (node (node (lf 121506572230805) (lf 6862900449926877265948) (lf 121506572230805) (lf 121506572230805)) (node (lf 7084401006900703232156) (lf 1112511166905303108) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 132507192058031) (lf 8781532987974186729532) (lf 132507192058031) (lf 132507192058031)) (lf 3309935))) (node (node (node (lf 1409392645) (lf 1026927928699289640) (lf 1409392645) (lf 1409392645)) (node (lf 11745435815) (lf 8486367059599694495788) (lf 11745435815) (lf 11745435815)) (node (lf 7449731143) (lf 8781641045777941495816) (lf 7449731143) (lf 7449731143)) (lf 2072701)) (node (node (lf 9961593097067773902854) (lf 1117009268907638868) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1466419) (lf 882803942382665736) (lf 1466419) (lf 1466419)) (node (lf 14967087323) (lf 6051225688587089690638) (lf 14967087323) (lf 14967087323)) (lf 141303956250817)) (node (node (lf 1261038683667218452) (lf 1144008873016803372) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 94905178124558541550665754) (lf 999880487445356564) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 131407143526599) (lf 8781650059574266019860) (lf 131407143526599) (lf 131407143526599)) (lf 3522871)) (node (node (lf 10671579287) (lf 837755299040804892) (lf 10671579287) (lf 10671579287)) (node (lf 12953575583) (lf 1153057309192093790) (lf 12953575583) (lf 12953575583)) (node (lf 958547) (lf 8191345268403510935620) (lf 958547) (lf 958547)) (lf 3441021))) (node (node (node (lf 7231862348606289805445) (lf 900827139535339566) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101166412513444) (lf 9297996781644673400884) (lf 101166412513444) (lf 101166412513444)) (node (lf 14698569875) (lf 6936642381429482881036) (lf 14698569875) (lf 14698569875)) (lf 16980549821)) (node (node (lf 9731940489) (lf 1135032463510175844) (lf 9731940489) (lf 9731940489)) (node (lf 103915996881045) (lf 1112467182681440268) (lf 103915996881045) (lf 103915996881045)) (node (lf 12839492374438441861204) (lf 8781496933888400261134) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3227913)) (node (node (lf 1269787) (lf 1080969473349779520) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 1112510064575086618) (lf 68723570860085) (lf 68723570860085)) (node (lf 6912811049) (lf 7305793443383040573466) (lf 6912811049) (lf 6912811049)) (lf 3195205)) (node (node (lf 12953313425) (lf 9372062967922403770396) (lf 12953313425) (lf 12953313425)) (node (lf 1153027620231151800) (lf 6051171642093026263048) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 2056371) (lf 13087408224))) (node (node (node (lf 13356032135) (lf 1144021519816441908) (lf 13356032135) (lf 13356032135)) (node (lf 12684992677) (lf 9150620998433449492552) (lf 12684992677) (lf 12684992677)) (node (lf 16443416773) (lf 8191093036038052151308) (lf 16443416773) (lf 16443416773)) (lf 9408965512754617893054)) (node (node (lf 46732801155093) (lf 864776900026302492) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515671) (lf 666610813599121422) (lf 1515671) (lf 1515671)) (node (lf 105785658228184424664186958) (lf 9445804900524521013262) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3227925)) (node (node (lf 33537051025429) (lf 1135043455203901560) (lf 33537051025429) (lf 33537051025429)) (node (lf 106115557187741) (lf 891816085010481203) (lf 106115557187741) (lf 106115557187741)) (node (lf 16980418733) (lf 8781496945983028166692) (lf 16980418733) (lf 16980418733)) (lf 3424599)) (node (node (lf 1859747) (lf 8412499016312405999656) (lf 1859747) (lf 1859747)) (node (lf 1630279) (lf 9445399573259522048008) (lf 1630279) (lf 1630279)) (lf 16712114389) (lf 1135014318682636312)))) (node (node (node (node (lf 1204359) (lf 1116999920575774750) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 8486529186987256873000) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646789) (lf 8781496930589865377800) (lf 1646789) (lf 1646789)) (lf 17249018041)) (node (node (lf 1155085) (lf 954873085252239432) (lf 1155085) (lf 1155085)) (node (lf 3154485289) (lf 806222407751811080) (lf 3154485289) (lf 3154485289)) (node (lf 16711852185) (lf 9445723834631716569100) (lf 16711852185) (lf 16711852185)) (lf 70926620958785)) (node (node (lf 10671562903) (lf 1026913083681701928) (lf 10671562903) (lf 10671562903)) (node (lf 12416622761) (lf 693635709898276884) (lf 12416622761) (lf 12416622761)) (node (lf 6778560549) (lf 7305793440084505690132) (lf 6778560549) (lf 6778560549)) (lf 3178801)) (node (node (lf 14832345237) (lf 6862945485923151052828) (lf 14832345237) (lf 14832345237)) (node (lf 9298010295745849426076) (lf 1153029268759904324) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 139654084812974) (lf 8781541995173441486908) (lf 139654084812974) (lf 139654084812974)) (lf 3252619))) (node (node (node (lf 4630683653) (lf 1135014319756378152) (lf 4630683653) (lf 4630683653)) (node (lf 15503515811) (lf 9372080991117006307372) (lf 15503515811) (lf 15503515811)) (node (lf 7449731087) (lf 9445804897225986129928) (lf 7449731087) (lf 7449731087)) (lf 114852675792889672658288700)) (node (node (lf 96217938927759) (lf 1117010368419266646) (lf 96217938927759) (lf 96217938927759)) (node (lf 417811) (lf 990866690986631176) (lf 417811) (lf 417811)) (node (lf 14967070931) (lf 8781343811501069385742) (lf 14967070931) (lf 14967070931)) (lf 1157564758855909568)) (node (node (lf 10268893333) (lf 1116991673299042356) (lf 10268893333) (lf 10268893333)) (node (lf 12685107355) (lf 1112519959777230868) (lf 12685107355) (lf 12685107355)) (node (lf 1108016365720846502) (lf 7231862351899992031258) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3506491)) (node (node (lf 10671546511) (lf 9150539909450900865052) (lf 10671546511) (lf 10671546511)) (node (lf 17114325179) (lf 5460866824533992112136) (lf 17114325179) (lf 17114325179)) (node (lf 111830139851395718072385586) (lf 9445732872617296904260) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3408255))) (node (node (node (lf 4764803079) (lf 1116999921649516590) (lf 4764803079) (lf 4764803079)) (node (lf 11745468579) (lf 1035930175722487866) (lf 11745468579) (lf 11745468579)) (node (lf 51132995510293) (lf 8191020978444014092300) (lf 51132995510293) (lf 51132995510293)) (lf 2089087)) (node (node (lf 1204243) (lf 1135033563021803622) (lf 1204243) (lf 1204243)) (node (lf 6936804533563976614036) (lf 1112492471449255948) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510733455517) (lf 8191237152325639897102) (lf 121510733455517) (lf 121510733455517)) (lf 3195149)) (node (node (lf 85232590957988797898440714) (lf 963880281084444744) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 35738221912093) (lf 1153006175592538138) (lf 35738221912093) (lf 35738221912093)) (node (lf 8120999977) (lf 9445615755937240875034) (lf 8120999977) (lf 8120999977)) (lf 3342661)) (node (node (lf 12953264273) (lf 6862999530218191224862) (lf 12953264273) (lf 12953264273)) (node (lf 1630403) (lf 8117206978352254140424) (lf 1630403) (lf 1630403)) (lf 9224480056518695862450) (lf 138551552508028))) (node (node (node (lf 9740205152082650513412) (lf 107214866743354) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1548461) (lf 1117024657037197408) (lf 1548461) (lf 1548461)) (node (lf 9003002017000365523092) (lf 7305757406889440149516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 70927023841377)) (node (node (lf 83418980840616371454885892) (lf 1026906486611935260) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564839) (lf 738668407637180430) (lf 1564839) (lf 1564839)) (node (lf 140202699579551) (lf 7305604288900155785236) (lf 140202699579551) (lf 140202699579551)) (lf 3424537)) (node (node (lf 51131384569883) (lf 6862900447727854010392) (lf 51131384569883) (lf 51131384569883)) (node (lf 103916399599773) (lf 999902483382517820) (lf 103916399599773) (lf 103916399599773)) (node (lf 16913301676) (lf 8781532974780047196196) (lf 16913301676) (lf 16913301676)) (lf 3342685)) (node (node (lf 55528894308389) (lf 837761896110571560) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821735768159698950) (lf 7305604282303086018568) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16980549813) (lf 878304192388087836)))) (node (node (node (node (lf 1597587) (lf 878296496611885096) (lf 1597587) (lf 1597587)) (node (lf 8412490009117514285188) (lf 9150620980841263448104) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 647235) (lf 8191237149027105013768) (lf 647235) (lf 647235)) (lf 8389615675)) (node (node (lf 9887652997285959254020) (lf 1035937878545055816) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7583670313) (lf 1112470480947937288) (lf 7583670313) (lf 7583670313)) (node (lf 136353804877976) (lf 5682263785514463297550) (lf 136353804877976) (lf 136353804877976)) (lf 141304359002353)) (node (node (lf 14429642899) (lf 1134999474738790440) (lf 14429642899) (lf 14429642899)) (node (lf 12953526425) (lf 846758097833058324) (lf 12953526425) (lf 12953526425)) (node (lf 16443547845) (lf 9445615752638705991700) (lf 16443547845) (lf 16443547845)) (lf 3375413)) (node (node (lf 103914386137229) (lf 8486258964412544385052) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592287) (lf 1071965570347876403) (lf 4362592287) (lf 4362592287)) (node (lf 925807) (lf 9445723861019995635772) (lf 925807) (lf 925807)) (lf 3449251))) (node (node (node (lf 11074084997) (lf 878307491996762156) (lf 11074084997) (lf 11074084997)) (node (lf 1384489) (lf 1080959575597514798) (lf 1384489) (lf 1384489)) (node (lf 16107765904) (lf 7231763265011608305676) (lf 16107765904) (lf 16107765904)) (lf 17249050875)) (node (node (lf 95668115996815) (lf 126456924258400) (lf 95668115996815) (lf 95668115996815)) (node (lf 1466515) (lf 999897532694511624) (lf 1466515) (lf 1466515)) (node (lf 16846119067) (lf 8117306060842591354894) (lf 16846119067) (lf 16846119067)) (lf 3227907)) (node (node (lf 12416393365) (lf 900822189719748666) (lf 12416393365) (lf 12416393365)) (node (lf 16845856923) (lf 846761396367941658) (lf 16845856923) (lf 16845856923)) (node (lf 7584145509) (lf 8781388854094412939290) (lf 7584145509) (lf 7584145509)) (lf 3326269)) (node (node (lf 122606218076303) (lf 1134992876326617116) (lf 122606218076303) (lf 122606218076303)) (node (lf 1581121) (lf 7231754255613330292744) (lf 1581121) (lf 1581121)) (node (lf 2007251) (lf 9445723866517553774662) (lf 2007251) (lf 2007251)) (lf 3211649))) (node (node (node (lf 9597689991) (lf 878307492533633076) (lf 9597689991) (lf 9597689991)) (node (lf 12483674284) (lf 1116998268757999680) (lf 12483674284) (lf 12483674284)) (node (lf 14832804051) (lf 7231817308207136849932) (lf 14832804051) (lf 14832804051)) (lf 115457138711704186634616894)) (node (node (lf 14161191059) (lf 1144046259834699888) (lf 14161191059) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 1112510063635562508) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510666338460) (lf 8191246159524894654478) (lf 121510666338460) (lf 121510666338460)) (lf 3326221)) (node (node (lf 120409073901723) (lf 1117009265485086804) (lf 120409073901723) (lf 120409073901723)) (node (lf 95507501207548606221221916) (lf 1112497970618089508) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 13282160192310947151912) (lf 8781641055673546145818) (lf 13282160192310947151912) (lf 13282160192310947151912)) (lf 3293511)) (node (node (lf 105563720745104) (lf 8486340030305348829214) (lf 105563720745104) (lf 105563720745104)) (node (lf 55531042054213) (lf 5682263782215928414216) (lf 55531042054213) (lf 55531042054213)) (lf 8121131061) (lf 878294296514854936))) (node (node (node (lf 92918464454791) (lf 1135014320964337722) (lf 92918464454791) (lf 92918464454791)) (node (lf 11611185293) (lf 9372026979807314968678) (lf 11611185293) (lf 11611185293)) (node (lf 14430134471) (lf 9445579719443640451084) (lf 14430134471) (lf 14430134471)) (lf 70927023808577)) (node (node (lf 99516071190661) (lf 1144000076923781148) (lf 99516071190661) (lf 99516071190661)) (node (lf 2023591) (lf 882803942785318926) (lf 2023591) (lf 2023591)) (node (lf 139652943757470) (lf 9445426601454356086804) (lf 139652943757470) (lf 139652943757470)) (lf 3195163)) (node (node (lf 51131384569869) (lf 7379535382582227583000) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472885) (lf 1153024870713393212) (lf 139101174472885) (lf 139101174472885)) (node (lf 69826572574767) (lf 8781641061171104284708) (lf 69826572574767) (lf 69826572574767)) (lf 3375457)) (node (node (lf 88255274378863047984037892) (lf 9298023796645367906344) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035945575395639430) (lf 9445426594857286320136) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 991351) (lf 107212853477404))))))
set_option maxRecDepth 524288 in
private def p26717 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x144410f4f5787ae10347534ec3807e3b0a3c7c77b0f1d3d561ea846907d90fa602083d508d2106c1f44f538092087a7a8c62504c13d3e0308f50819f033c7a74f5180c60c027a7c19b00760292369c7410da5023e0c48e30811b0234007808e9e9b0f54234804d07d1089602b8eb8843b0894009821c852701a414980bc9e970c5418f81049e9311242604f478962175a397c2e70e961cba37fc7a70dfd3d161388ece9e870f541f44f41848e000279fc6cd0daf1e9c36b4f3d8dae1e9c3668dd49e77083c1284f3987b210aa79bc3d5009a0faa6eac0271e2d1e3615d8dd48eeb1dd43c687529dab164476a4f3587823cb2799c31d03c53cc600b80ba9e5f189c3354f2d804e091c04d8f279c1e0ab275ec0271d7928a65148a130cfa28b2790ce0f05511bb614683008a0303340dd80bf095e1bb422084fd0a023c9c1dd8f209e57017c01e808488cb138426f86250bea11921a0c2bb076a0d02794c955129219f44a84f27817e164427e4f2585760d02791c29104b93c8634f8e389e3f12bc76b4f1d8296078278dc14103b53c660f482609e2f091c6fb47938f2616da78ac019043d1c363c2870c88cb1194783cf050bad1bb62578f0709b901f6366807b8f4e1bb2000c07d000201ea789c12903c13c461418e129e1f014c7694f0d882e10ea785c0f70ddf1e5c37747818f3a1e0237ec6fd0f4a1d323b7c79f0edd3c2624484fa9e0f12bc0dd80cd09f6122421e4f0587b610aa781c4af09c13c0602880749dff0f54020841b07d53bf60da8eca9df7007c2154ef98252041a77bc4bb02c93bd60f782629de71fc40e787f89db3011476c4ef187b6175a777c41d0879096e0f4825a9ddb07a410d4eeb830a0292774c7190e731e9c39c4ee78a06134a772c31d079d3a46166810a8847108c2108e909dc704f40434ee1880210f276fc0c71c393b7602f80cb01791cee3c6873a8dbf1d0436f4edb88d2137a76cc27101551dce3d387729daf11b426f4ed584c600842154ed3848e01da768c4af09f93b3e1488e329d9b037471840c980be032405d4ecb8976058a764c19b01493b1e013809a8a03183430485009d8b183430484f89d8707a40114ec185ea174c29b4ebf805a145c122878b8f160f8a75ec0990daa1b5c3d287a70dfa1b340aa800500ed3aee2358615093d3ae601380769d6f0cdc0b247038f1a1c0a75ac1e904c53ace1218e149d6307a410f43c7878e0f341804eaf857e0af40114ead848207ea709c027048e384a755c6b90b221aca754c29101791c763bd871c9d0b00cc7424ea7809611d41f44ea5836e06e41804e478c120edc723466b8c1219aa751c32504a53a8615c80fb06320b6a74fc5a908813a7603a86e18dc21e943654e9b8282078a0e2c2ef05d6071274cc6d900ee1b3e3cb86ce9d2f1a8c2504e958bde1862197c2b302a20cba3dac2b3065d1ece3da87b28c33181c19286189d2712b40d481549d2303640aa4e8f9d06026a746c6e30e9f1e9c3a74e8b8ca61382744c1551d0f378436a4e8581320f84741c6df0e821d5a740c75d0f2e1b923a4c7490e961ec2391c79f0e4539fe07782c48e631ed43984e7d82ea33d273dc2330a7139e60758e778f220b1273ac6070c3138fe3038e3e9ce7120427d4e71883a094a737c45f0bad39b60a081049cd7181c1928e3e9cd3173432a4e6787761652732c31d1cc70ec41e7472782fa318a363c6c70e4d0b1615882c49cc3182431086668ed31eb43b44e5f85720dfc18a85f705b539263058e489cbb03c472dc4c902a233e272cc7470f3b1e7c3ce4e578d8a1e8216fc2b905bd33ce67981751a1d39562fb86549ca71b1c3a446f78f3e1bda728c6070bda392417686189c9f181c2f8831b0c311e46726812e8d931b243c885b69c9b1c8437a4e4b85da0bac33485cb0a6d392628585388e431eb43904e478c5219aa394c6c90e520b9a722c12f1bdf0b9c6f786f29c8703bc5f24e418476163c29d4e3f8bd6186237cc5fb05b91b1636286f89c7b0aec30486290bad0b6615c82d885bb0ae416e4e3b8c3e0cb6159832c8ed71ed43b54e398c4219a271bc1411c6b065c0f14e3383d20972378c78d0de138c625a816285af0ae416b4e2f8c1608dc286853694f3298453c869514f538b66228ce502fe3332715c1b51c5303740b14e278646094a712c1931c47010c0524e2189020fea3c5c7550abe1b06360878a9c3f09fc70ec045014d1d463cb87509c370c741298e1985ee0f3a0d0c0430342029270bc04707d50ff61eb83fc84ab011c053425184a20bb412a4e15806209a4709c09b1c230a9c707c6d70f4e1c626fbc4071bed38362698e0b8db638263c687749c0f00ac12280769c0b080c3aa87158ef61c52701c4b70bad0cd619a81b302c138062d385729bff0a1c0584dfd897610aa6fdc22d049d026e048809a9bf300e412084051bef015c03b4df5802637ce13c80a68163024c05841ff8072090c28b81fe8eb31e943ac4df185ce1c7c6f7c7b50e5137b6010801307d537ae02e80b09bd3169c21f4de78daa37963d286e09bc704e41804de18f4a1bf26efc6ff0f4e1b8a6eec6d90e271e5c3894ddb898e178c31b47838f0a1e0a6ecc44508f5375e3058233060137561db86290681374e11d853c9ba308cc29b4dcf890e046c251420d86060ac40fc83510585081e103820d0045) (q (ReplayFast.packedGroup 6 0x281e077812e8683056c1a04a0594d6281c5028541140529ae53685570a9a29aa536ca6f0a8a29b2830c39f1cb31a2c18686111cb20f0a82fc6210cd53b9e2538ee6a0bb3d1c32084dc9b9f05046e7505b8a5a415a82cc5110abd415e2af86c10ebd41561de866ea0a7062425a84de8277053409d8300a0a33e04365504f82ea12a42684e2b830638aa826c6bf0db1412e0dd80baa093192426e5047837613f2822c02f0135410e6f28716a0831d3477c503f9d1a0f8a818c5fb2061051e0a38106a07b001c03b503b8c4a3c9281cc6d300ed07060e080baa06f12e42155035897212dc814503380ba10c40574ef9805a0f8403a84531df140c610b82d8a05f11c481240b3850e02ca20ac06507ae10547104dff886e37fa816c2871bd61b943ae8e928d871b0c3ab83e2876f18a41db86689f6b00dc7da502b80de14dc1fc50298a32147c2eb50278d961d647495025881a3d0a811c75d0e0140862008ff4a03f09a404c86dd0e2a07fa80ec30102863caa80dc4af0855406618c82daa02f3fc404f4fd783d23f5a80ac4af09bd1bb614486ec9d231b3436b8e888edb026436c86cf20151da60a38e9088bb111423d845d0ed21db2809c04905b1404603783008847108c057500f88da0514083447d88fa1142806c0af1bce0262805c2451bed40260298074a00f3fc404c500584ba0984117900387660a52800ce831ecd3ffe134809a9ffb07bc287477b83521dea7f7cfef1bd53fee18e824e9ff310d40d480b29fef11b40844ff5806609a428b8ff381363fc674183e29fdf1b8c36b809a9fdb15d4215862f094a13527f5c0d902da1de27f4c1ef0a4d3f9e10d821f0a420b6a7f2c3f5050614a42ca45638d82158a7f1c4bf1c513f8614882629f2b0f54215442f885e3e527efc4351c953f762048fd09f7f10d47df4fdb8a463cda7a9cf5305b53f667c88dea821f0fd47408dea8213043c00881089faf09cc10f4fd5896612d47924fd384d209047638f3f1d713f4601382451f323d7475c4fc78a42146c7e34fcf8a32147c7e6cf4708553f2e25e85d69f930a447b14f398c9a19047a38f390bad3f1e7a384e109be19047374fc39f8637527bec16d1ef93f1679f80989bf309a46fc8fc39e7e3b1a7e0c17b08ae1e527cbc6e30dca1b5c3a786cf1f2e3b1a7dfc1a9015d3d5602685231ea93ef61ea8fb387d63d0c7d9842a9f77100c7db4fb98dae027a7dbc51707c53ed622b83e09f6712e428c8f9e9f630c5c2fe82da9f5f009c7d6cf3d013d0fb6026852307d93eae1db86290cdd3ea602b84051d2710bc7494fa78b3e384a7d2c50b0a6d2436128890c9f4702ec03383008e271c4c36c809e9ee310dc7b84fa1848e102403b8f5d07c13e7e230846f0bad378e2548156829305246f14f9d8eae3e6e36f80989f2b145c2018f94824f12140934f998a2e10241f14f978066101411281f507c53e561f1852d0e9a1d641fa4f938db21b3c6fb4f9185063d8a7c7c3b31e493e363ad8f8b8dae02627c4c5771f0f17d432a4f7b9ef63e12332c66509f13e1606c817102a93e0e315834082430c0408e812100453e066f280ae9eff1c0c37380ae9efb03640aa4f7b8dfa3d9a7bcc4711e85106e20d8f429eef00d410280f70a22114c1f64f7589020fe27b9cf4f01093dc60298dfe9edf079c0114f6d83063d7a7b5c17b005e027a7b4c1831b9d149628e85250bad3d9e22b83e49ebf01247af400b82ea3784254815700161caa760c4a91d7f03640ab4e938a5a0fd2744c027013111d6025847507d93a16256877a827f014c0574133826604fc1804e4b80a602c26ecc06b0181373e06e81068f5b0a1c6f547ab83521de400280ae8f4f01ac05d47a580a61b546f280b08f3f01941eb8ec28f2f12bc7394465857611923c5c3d10f151e560488e848f27102475f47858c1a373a3bdc02f1d111de604a8e928e97182472543e187a20f821f2c3d107c90f8e1e883e288f7181423d47418c0a3762308c5ff0c21197e300865e8cb7180432d465d8c0219721fbc3d307ed0cc6159833082b302540ac4153812a054a0abc09502ad0fd61e983f482ab02540aa40b3812602ca161c2b105850b1e15882c6815f024c05743f387a60fca04cc09101310276048809c813f024404f46fb8e961bea173c79f05cd1b0e3a086c28e7f1d0439f47058e821c12375c7410dd500363d3800c8e231e9c38847078f0a1c1a3b2c7ad0f251d8e3d687aa8e671eb4399473d8ef61cf235fc7970d7d1d763cb875c8e571e9439546bb8f4a1aea396c7a50ef116de3ca85b6884f1d94213472b8ec6109a173c72d05cd1af639582e6801b1af400646c38d86003235fc6bf00191aee35d800c9bd710c40498dea9cf7182c73d4e398c1238e2720c60b1c8139963538e6487ff0f5c1ff43f987ae0fe2333c6090ccd19be304866e8cd31824334445187b21142336c6090cd9039e15f80e685b70ae416d45398c1614e26e9c60b1ba514f6305853c8a6b182c29a420d8bce08326e8c60b1ba114de30585368a77182c29d43fb87ae0fea287c3db0a1d0f9e1ea83e687db0f541f643eb87aa0faa243c60d090d17262e48ec09d4f0f547534f658d5239aa7b1c2731c65385e1ea8e169ec3114c26f4e89812205b406c8e89013d3d7e180813f059a04127aec74f0d993d6e25a8eda9e8f12cc7a34f59847e) (ReplayFast.packedGroup 6 0x3e528d0c15f1f05109e2528426808f011c2348f42a33f120424e4ea7882e3a9a8cec4110875466e0568da32146466621a80ae9f33034c05440cf833645140228d71019e30640298e251a2a00dc20482451f3240e681c8756a32f101c7494f939f26026a8cac4192327035421e513984d2027a84bc05f0192425c89c519181ba05827b7c3d700de3dba8c7c0d3088146360bd817918250e563368e4707620e528c5c61f0c6d179e2f382c4a31317f40809018a30f11b426e51859ce636628c1c7150dba026a8c0c5e505891d2618685db0696187c1e187490c6945fe2ef82c2a2fb0c5416cc5f705b1440e2ef9102a2f7187c3da5179877619b28bbc67922eb187432f50a399a206a46d14e89a1463a228b9c6110c6e45c63b1879a85cf089c1734e598bb639628b7c3bb20bd3a4601380531d2201da8b6c3170bf6084416e516b8a22401a8b4c31b05b5459e18d85f105b13f962188fe48e77027c1b3873b0db5108621080aea2cb192c2ba51638ca615d28b0c19d1d15457e3e78022a2bb0c843528e62a2b7104422150978772425a89bc2a91c1e027a068c0d1226d456611d8294a2af03547774f1d89ca0354338865912da19b41d883bd1e3945562f686188efb1bac3be469b878218c434d5153807e0b24125821a86130a9c18482a8a2a309ac0bf809ca29f00c47ff514d8ca2175a75bc4b503223ada83dc18d20f5452e0ca90aea20f441c0ab4f01819a443c0ed80bb080204a47804e238316388a8a4cf71050e410a875c43521d5410e82182a6a28f010c13a80aaa28b034c0524e2581a638928a1c0c71c3d09ee022827b014d11962328166a2670f0489951418d5a078a16bc31905ad44fe1328e32a1ff120487f408980ca022287ece4b0452014c057802700ea04441d290fc9e2b003c78a513d803238bc1fe4f058056402a77ac5350a76172c77a8f0505ee12ec792513b882603ce03283fc80fb25a42ae891480f301e403e80f2a273017c05e51378076029a813c057080e409c6fb51359c220272899c63106c944c637186d7210544be1af869106cd038607081af02c544b6167821aa25709bc7195129832a0f2c1cc51278492079c10d511784fa445a892c5210a36175a891c33704bd43c625f833b21e10fce21883f2a243194c0ce857709c2148428d8f469e3b035478e511f84e63c6288ec29505d60ecc127827304c13f9602e8de50eb23f94058511b850202a2850c03307c10fce3ac8de500ba0fcc05784792141446620480531fa1445e0f4833704c1445602b83f4a227146428f8f619e8e13723c9c16b1ec11b463c98d25086232ac06686d0a2230f843ba84ce878f02ec0f0806700d20f1a368c7931a4a10b46978431195610f42208401083a105c2cd8d1d037602ec05f800f003201a41418bed005a091c6fb86cd0da21d3c38e8f9907c60a9c1558d090a2209941df821f1c4e0782887c0cd08791e4e3c98d2f086a32ac886c0cd21e9442e6f89068a1eb104421e4f9b81a6387a3bbc4d31f361dda7dec5ab08751e4e1eb8b33166e1e4c2058fbd001e38823c9cd1d083e1054240841117da0fe421d83fb005a14a4717859b0b56003c028806f1f421e4c2298d0921ea09cc7519078a2130f5c2068e20a20f3a1c04c5049895e4122503c305140d441608a87408cb7187432d5103860e1842808c06d2021404e08480dd0be20c6c8098106a2031eac36a50ff895e13e287ec30f1c8943d620890f4a1f71e1424d50f980ae101403a4f4188123d0287bc1e9044543d6240849aa1e70f5c21550f19df6059a877c40d07cd43b601c8f98a1d706a409f50e982f20262873c26b01354396136809ea1c7066c05441a383460422870c5dd0c21437e1de866ca1bb17fc189811105cd4146029905100ed432606c802f2192055a863c101218d436e019809a9d3b014c74e80b085170a2c14783009d8710a476147ab9bc2379421a87aaa1b316942ba50d7868241ac0f05065862603bc83250d58582090c10250d38c1a181c24f50d180a601745e050078066401a867c11f0045433615e81ef1e8d432e29783fea1931c0c36d809ea18f17f416e50c589261ae2861c46b1e8d430632484e28d8f1b1c2db50bf89ce1d023bfc7b30efd42f613590b8938f15344e350bb8e621ea285cc0331d1e0f8285bc60b0c12164a85ac05300ed42ce0098260a163020c12950af80920412856c02d1f4142ae0198fa0a1530364853cff90ef3377c3bc50a58daa026a851c0531f033e0436a50a1834e13ea84fc17b2106382c268509d8e9e3ed284dc05d07e942660af8262a12f021c044822f0291425632c84f0a127004405243f380ba0fca848cec101ee0d3c26a4f8589523e12847c27904c142363ba84d48e7f1cfc3bb47058e0a1dda845c3e10eea1342844c1b10175050e0a1908785960412842c01d04c1420e017817b0131420602b83f2a0ff05d483ec033013141ee06e833702cd41e6727821aa0ef163c29bc23b0a6d41d6117824e8deb044c182812f0de61bd43b5872108f616bc162507380463abc11a8300a0e30444098506f8c4610aa32ec3a70cb941b60078019044541ae1d58f24a0d3178c18583551cfd419e34f83bb0b2238e2832c5dd025e395c30850638bee189479282eb07663d8c16c4ea18cf229be1d083c294db16343364a6b873e0f0a1c5c38b1d41))) (q (q (ReplayFast.packedGroup 6 0xf4415b82b500a21aec36a809b04ca144428b8061155a2a9c167906c80c3005c23382af00ca018c0308a8d168e2dbc5ad83351ebd00360bf816b0f2a00cc1e88093056e0ad40068ac30e1e005c00780510d761d3454883e095870f4404982b7056a2c9458f83f507c61d3435d80531536104c389c0d51bd10fd628885171632169c13e8572801b00cc1e88093056e0ad402e84310d7e0034372875b1bd60fd414185290b4e1652387c17f02d6119c01983d101260adc15a870f0e262cc45618aa100a63f4457286bb167a007436a86cb0e9a026c03b83e304ca3d62598c03307a2024c15b82b500922cc40298b658d761b2c7694ac381ba05ac0198ac315ca2cc67fa8aa695cb0f4404982b7056a014c35d86cb20812b0e06e817f02d600cc1e88093056e0abc15a8f6f152242843a686bb00a62a1455682cf066a04cc0824a9188a60504083471380660f4404982b7056a2acc5a380531fa2037435d8b5b0d961d340248ef88e1f00f43878b4716de037409e8105059e3fd45ad470f88261b0e06a8cd08a4b0f5c710446782ea41fc74382b70566378a210c2b7056a00cc826907c883f399c2c940ab88061b0a005c0ab15ca024c15b82b500162e441e88033083e41f436a84670d75107e0558ae500162e4401983d101260adc15a84670d7e1b942108b53083e069c0578435036a2eaa20fc41f166210845a980dd01562b940b58e3123222e8c0bf833716f910860558ae500162e4401983d101260adc15a84670d7e1c0437286bb0daa05ac83f817317462df421081a91756194c7814421856e0acc210815888cf01740298b9f158610962099192883f05ac0558ae502f605e40b68ba316fa2d4c25a8e8a87a700bc04c42018a163742005c00b158610640558dcf15c9002e0558ae501260adc15a82b100a6009c3898ba300162cc4841817b0dba1b5436c87150d761bbc1e980f7173e114c87790250a220134100400b809602ac57287131746009c0298093056e0ad4005841f086210d435d8b9f17561b5438790250816026423383eb02ea14945a984b91c55002e0258713174602ac572802700a6024c15b82b3056a368c36e86d50e2a1aec6cc842507a6069c5cf90250816119c1f5852500162d4c0c18fe28a4b144454882af056a0ac4292820196ca09141004da3809602ac57287131746009c04c817502fe2d4c5be8da307a640bc5cf4da381562b9401380531b46024c15b82b5001a1b8c725828322451c4e3898ea716611c4e02980ab15ca0adc1598713094a12d42578b53175605b40ab843503523dfa389c0ab15ca009c76d816b033a2df423484171e9a0f9c5b2851104da1c4c70a479580660adc158908308ae1e52780c04922593b8e019900121053ab61678f6f026642ba70ac2b5056200c41014dcf87d201045d18f43056e0ac422984711662420c017879582f61e4e78586d8833742843c9907c83270f443ca40ab9b46066c59880430156066c0c98b309b3f16ac2ba419b9b463e646d180d1158600a4029809303360f445c880d304a9066e15b82b50d7e1c04159816b033606146cf4da384f2368a6d2c2b505623ab26d1cae504ca368c1398b649b4700c415a82b101361b7438a824303f5367e5a98ec11745366604982b7056a379435d841f015d364625784dc866b061c19a4d71836a12ec0c381629a9b0ccc12f42818502029a68ac0cb212d30662019006819f033c60c841d019e464c60c4cd1807a3b8a63fc05d20592e061438e1496ff3a0c7b544238a5a1e2a067cb7f019e3342193c0c504f2438a067c42318fe389468a83271b2200b402980cf1b3e115c7d04423864e364420484231b3e2dfc6688053064e36441e88fc11a2a00b488c82471f4235c47488453009205ac0ba8dcf1a992dfe1938d91005a033488784410b4e369412390271b31108e1938d9108462dfc8d74423864e36440b58197031241f468a8d4d0daa1b646f28de10d9e2e0466880530846466c0d384af07e646125c0c0cd21ea46b25bfc3271b2200b41e88b7f1a2a2e046a6816d20fa1e5436a86d908a6378436784df094a12bc7be81a71e02428a5c0c3271b2200b425a84df08a642843ab8f0f0da633440d88f0096ff0c9c6c8802d00e22e045bf846d09c6137c320864d095e12c425a8f47224a368c6a681eb0a1e46cc2208573019a0994668809b1bce43aa8d9c0490ada088c10f82cd0466094a787c7570da60c9c6c8802d1e1d03e607c8022a363114c85c4d99882236628d7cff51ae13bc61ec8ef0a35b37546cc51ab8a8a44528d4c015085510fe205843ea34f3f9436551a3819a426620b843ca01714441f34f89897638aa70bc4b503123b6a193c32718fe034c1938c7f04f20952193d00b1b3e385c6cc90991b460c9c3b086d31ba90c9e70b8d99085a3e248408479082e11a424d83e7093a17b41938e74a133402c6cf83d52035402e8058d151ef3012c20b8f78a017420c70b8d990db21b3c20b8fdb1ae2009c8054f899c2e101c6cc4f83894e135270bd1a31c2e3e0c1ea85730aea147c83786549f07385c20591a307aa2e045bf85a7227a0984215825d076618ac79284bd20523e241f34e1788160f5413291a50b36169c2b58da5227a0fac70b800f18fe10ac7098283050e098c66880c121323e0a8d2c40b0875468e23490ef17022dfc28f85191e8e) (ReplayFast.packedGroup 6 0xb8c2d882b3056200cc5b8826b01361b7436a873d1bc203045a5817302a6055c1b3835f095a0f040d686330ec61c22060c03307a2024415a82b716e209ac04d86d50d7601442cd81b1019203047888ab6962f119c3ca8b169663061c0d883288e770acc158803304d605fc39d4b2f80920b3c87b4b25837602fa58fc0150042086a58cc5bb0b96149a572cea51f452b0e306812306012af6325905e956715cc29385f30ae92ab6130911f1fd12a9e329819d1e0529fe296859d0cb229fa09ac1351e552a8632c892e952300d486a4a8f806e3dea1cace6107291d2634587488ef712b43bd4a8d82da4322544c5db20c110be01c842e950b00ac6d248eb806e43a20a1c03d02851e7e01c8fba8e270f447e04703806e3d9a380c2771a991b0e183917e88fb00fc89343f5818a3baa1d0c3a122ed0e2e218909a85a30dd483142cb896e11f2145c1711d8103ce1bf917c81570c6486340618bee0e2a006c0f3001a00cc1e882af04ee02ac14586530aee15d4288841500c21c0c1eb85a7001610ac16584b109662a148928aa680c30f4402e80610b4e002a145c3d101260adc15a8701156d02ae21280aa81c70abc59e8a89224902ae07180f304ee194c2bb8511015610541578a8d22422d6a055c0e301e609dc32985770a2200cc1e88093056e0ad402e80aa81c703cc13b800d015a0abc54783f5173601942428b61007e3d8c0f4911f0f3e454c19980e322b244ea071d11f067207a47b182770516047c07190cb224a175c1688222890b145c20ac03309090fd6006803307a2024c15b82b500ba10c435d87130daa0a0c7ff86c286c725c44aa868b12e503ce1fa80f3152210541b1803307a2024c15b82b50e060f5c135809b0daa1aec0298aa1096a10aa381c3d101260adc15a8ab30e03014c2048b6487eb03cc548841506c61c0413983f48e03109438081e91ec600fc0798a91082a0d8c01983d1012602b415b82af056a2d1c54684b504d6026c36a86bb00a223ac0c48223043e038418b824905164472380c0f30e062a421fac3f50e012a6e7a9821c81e703cc548c415001a00cc1e88093056e0ad4135809b0daa1aec02e80531736109455b48f788063a4a475d11f03d20abc5a38a8d067e44941ec80e500451c4e04982b7056a1afc37280b08e070d8c38083f5082903ce20a836300660f4404982b7056a017421886bb0d7e108436a86e502d605e404d8deb015e03cc1368283034e3b347b18b3c87eb145c1fa4701967a2d6c373c4b521e50fd6019826d07ea026a361cf6316c110560068b7106c62cfc25a841500660f4404982b7056a017420186bf1fea1b947ec8b58882b43cc5b74363801a00cc1e88093056e0acc15a836302d605b40b980f316e210545ba81a9095a056438087030d7e1b6c3738053155a00f404d8ff904ca0a0c12e801d201d1056006836302e62dc40b680f302d63c7a1b1c3d10126108483e80530daa1eac1b18415084a2af220ac00d0e26105455b4363856e0acc83e86d51bc2055c2528153034e1b7439e809307a21084029805d001a0ac45b78b9b15661b0c079813d032e077427083bf0c5e0d8a361c2b7056641f436a8de102ae129436e873d05621b0c22984dd0c5e09ac1b347939d0e054a389c3d720351c3e25a818909c11b0e01982b705621e4c83e45338e061b6c83e4203875a0a52079c203153603cc2128b248917194c2bb40f380660f4404982b7056a017435f86e501e63f6458c40f38066122c58f826d230603ca245c00d165200cc32982770aee1444242cfff04d20fd636e87151c29080e1e8803301260adc15a80530d761b547638265001a2ca4165826b00162c7c0d9c6530b4e15d2030c093056e0ad40d9400d84060fd40a2841d001a002c21b803307a2024c15b82b5090a1afc37280af034e0182242c0510d85018610183d1012610840b5806087eb1e54101800d001600cc1e88093056e0ad41fa8b2f082a2c9402e81b287eb080c3ca800d0016107406a84430b562ce42818f1c86530cdc84281608597024c15b82b50595080e006800b00660f4404982b7056a080c165c0530d7e1b947b8420384062acc02e803307a2024c15b82b50d7e1b940068dff0015080e20883d7001a44f421d87951536119c55080dd001a002c01983d101260adc15a859b050e3acc5538049004601440d9c6bf0dca37fa0d7c0491d59018606a81da801b119c3ca83d101260034210805100ba014c03090070a2e06cc5598411035d06ce20e871280c3003483e86dd0e2a024c1e8842100a6017402884670f2a100403080f30e2606be1578ab3150a2a8454d8aa707f6037424280491ede060c0a080631ebd03ce01982b50562145c136820280c7060c0d9919107560772030c401001a024c1e8842100a60174233879500c62a845568a9b031a0182031c00d01260f44210805108ce1e5420082b101aa1b0c58b8b1f030e0fd40a588eb11ee45b4046400d88ce1e5404982af02d605fc0068401080610240308b17164a2c7c54d80f301aa052c0f181db011a0f141e481af1bad018623382af00c21b0c5598a8515422ab41fd83fd01ba0cd40a084850a660c047af83c905960424245825106510186233803307a20adc15a8017001e014435d874d00c20f94229810d020e0c6409e8017055e2acc5428aa1155a0cd480840618066)) (q (ReplayFast.packedGroup 6 0xe1c085419b87e61b543a6819a9dd710442924ed3895237840ab41a38282068a766c1951d3506be7da87530de2115c0d780d9034e3c4c07a441380ca104c1fd4ec187c614442bb4eb1a0e608e41804ead81da0f82722c1750f550c3e7a885b084530c3c0298e4b015e08a47224ea7895e065c26f4361806605fc1b08e8a8df71bec0974e8b8c623b9a722c111074a3912743c0dd03060412741c431086a365271ac10905a2098400e8e349cdf10dc25681a92129399e5078a150d0627ea71ac013020d38c61d8859696af0afc5ab408988260222715c0511d252d2e15c8b4a9c4f1ecc32f4e218cae3ca433f868512d138562018c2a9c0b0aec15e82629bf706547af41b5836a39ca228c451002e0fea6f4c37504c1378e0cb8b7e95df0b3c5774dd782f205fc6964af18282065c2368af116fd2bbe5778f0087e712bc1f94dd182f2027a6e7c5111fe51ade30386090d6d36960da8187066e3bda6d1d0110a4936660248f689a9b16d40b44cd1827a38d25d5c1751d2107960f28262975311ac7374191896a06425d1cbed08ae30ba5cfc03d1a2912161678484973b0cd45ce4b9b8b46384a5c8c22f1d45119e0c4846696ff11b42714b7d832e138a5b8c141032e138c0ee80f302112cbe0a0846d165d2dbe2568a8c96cb10141124b61870607723b4c0490ed12d6e123902696b30f6c0f5802296af0ae408544ab8ace12ac3954b53847614ea3bfc65f0efe141a5a8c19d09c52d2e18a8300968f1d444924a8f89522a3a1facb4707e91cbe3a890ec825704ac39742d588e60b540854b47801e031484441d98176005c082831503b12cfe254845702e2134259ec60d0c1213fa59cc45309c52cc61488b24965f065c0834b29828206541678108962f1a8471c4399836e1bb21c9c39904b20e4a589c19516030f240f14afb875a0f3a57bc60709412bc616c810895df00748574ab7876219b2165c4630595068e23681a295433ff42eb42cb81be0b2a49bc9370d992a5681e81fa95170e240844a8783d6143a138c04504e23ac2542ce27020924de3a790ec926b0ae415e8220924b00e47db49238496092418047c7831a059a3cac11706011e4e0f4879281b7008c06d86ec8f2709bc780473b84de3b3a35fc4f70d651aee1378b2e83470b3c0d14651837e3cc40b44633a342098a242c0dd031a42ba233c4b502c9108620a84df0ca23d1a20ac4e12186138a1b0ce0b013d070603381c0866b182c306806b07fd0b96172817302fe357a172cd4b02ea367215bc17302f22f7a15ac09f1d060f82157c4a9094e2fea0d7cfb50dfa3e120a1cb7f1f69038e36c86cf0daa1d6421691ab0449030615f82bb02cd0036060800d01c609cc2428af681c700cc1e88091056a0adc060826501361b5435d80511bc21b7439e80e305660ac413b80cd05c610f422080bb080215b42d590b908a6138c26e816b094a46840ab8943167e44bc5ab40e38182099415b82b500660f44048809b0daa1aec02880cd017606c41398277124a1afc07140c1818200340d78b0702862bec1358a87055e00cc04d86dd0db21cf43a882e50aee144420a83e515ee114c290851b1ec10b9615982b10c5e19241b083c1162506be00680c102862bec13582b3056200cc0bf809f0dba1cf48998367162618bc6cf4143801a030454382af056a0ac40198143160e194c0ce84e308a644842bb8af70a2209a470283e48287003406082b7056a0ac401983d10122119c3ca8af115de060c17280dd01360cd436e86d50e2a1aec02881af152a035409e803d02861f14491808500460b3c6fd41af950e0abc02b8a85160206bc57b42e584d2445c57b42e3831206c47988e3082a707a42d840e3856a00cc80f40c1856e0ad401983d10122033431980c1088210f420081530a2210842b48415200e0f8c0b5874d0eae13846f086bb0dbe12c425980510136038c05d826b05c9054e06680c10882169c2d58633056e0acc0198153209602ec0d381b1037219b439d82e304d605cc3c9809a85c72dd41718b7d1542033a39dcb3f16ae2d4c5a8826b1541030631980cd0182144421089350d7f1afc233817f167d1afe5b88173169510862888415056e0abc15a803307a202440d880bb002e014435f84210db205ac04d816302c209ac25e862b151644945ac40c1819a18cc0a980bb036215cc2bb80c10c5e119c39d8b3e82a718cc15b82b500660f44048800f0032014403386bf0db2026c13581528c67033415b82b3056a00cc1e880910c66194c0ce843d09c6138420084530892129425a84b307c242e42bb874d1bc21aec02880bb034e056413480e28c6718cc28887c7126b401c3e4c401221d1f1e31980cd0a22105459889250a420ac40b587c9059e3f243e385690c9624d42d18ab68f8f0ac489487c7156d1f2658b8b288f8f0e5c1cc89390f8e0eac1e4842b1cea18ac49b86690ce624ea319c0cd056e0acc0198633166224942bb87c9085612945978b171696441c594cb4b02da2ca255bcba908ce2d5a3e4c2b305621f1c1ba87c8924b2d842338b3c8c670acc15882690aee248c1ba89248323064427045b5897e3f2a2d8c2611f1e0972172c2b70566069c0dd8159095a2dd2171c26916b215dc7b1911f0c823e3a0d6c22305a215da0a9ca8b055e453c5ac8f630446087c18b86ec8183003417282b70b6a) (ReplayFast.packedGroup 6 0x3a9a741c40903250e2e0138f8d071538ee2cb8593047614e271bc0cd2111377e0cb8dde9c6b393c2514ddf82823fdc6f18e3703b60dfc18a8b47875e0f3a20dcfeb1bbe43aa0dac4bb03690106020841a967f11e427d4ac3968e3452382cebf0e0a2cfa49bd01d02ea440231ec937216913ee27d84ff0972428a31cc22f158516b631c85ad0c79387615c8317060137661d18e3a8417082c8b34d9b8d46428a207c33f04c5022e7a6875e80cb0104207806501152dc6123824318012ace1ea8ab285ab012416a4a7b88da2dc2194c27706511d261cd87488bd30c8453d42c78bd20b1a20ccf310831025604a8ebc80f300a403c4d9584fa44826c6c24711cd35b620487129a2306148a24ccd80a642b2238c0d30879012e025814108e23da263dc4e900e9043e2cb8593050614a40874c158daa1b643ac8751071614fc1f14b7b87c61dd4269472f8e5e1b625bbc30f0aed18ce13f857280eb01d463d80d300ea31ec13c807518f609540688e1d0152363460a82511ada145c12089171632061482b45618b26107c79740e1880a469a03ad157182a03846cd8b7b16ee091c3198d8d08121c4c7fa8d111ada15841328f63223e0ecc03a8ccd1b2901d660a80271bee01d47e24ccd83d201241eb842b0c5616c406e8f6f004601b47b645618c6636348ab8c150812091c0138ec721721b7436c84530d821b3c7a08dd500ee04a46ca805108220ff47de8529019e168c2b0860f094518ce3198ccc9b43102c7de46338c6636842d39157182a091c0138fdb0a46102c2b98d9504ca3e4a666c6331b42169c8ab8c151ada453c36c86cf1baa46946ca4633a2ae305401385790b3e2d6c6ca840b227a3f6c6b68eb305060a1c6668dd90c663e52716c41d1f7935262cf82871d652de62028fe48a3b3cdc7a1851d1f3d11d622983e6827b100438940e181c2305420e80e123263052070c475019a33340708d49027a344401480d318f63e2c3718f711b4204f468880e11a9211d40698c7b019a33341238b7919a310045bfc5a708752de60b68e9088eb11d45bc46d39ee21b847a04475827a34440148b5b0da504fe75482910032006c2158633017d04f65bd8b77027e3334066813d182a11d45bcd0411b4104f6066813c88eb04fc66680cd221e10047128c7b004e11d46c68b5b1fea36545bc8d6c827b04f40648edd1e5633440db81b9063a248c83a4b7987ae1e9c88f91a1085511d65bd8b77084b0f547e78474827f389463d80e1027e3a0c2128c1516f23d5c6c64b79848e014c2048b790d9a3ae25bcc0270dae1d3c76382651d823b1c8a782651ada2dd60f4830e827f389463d80e1027e455c60a413f832e2dfc0a0846d00a62dd436a8de5027e02c40d382831ec62dc25bacec704ca38d2059c43701651b4e87a8d94808f105c02340e183123d6c0c480e1182a08a466680531b1a12d426f82e388a642b2114c0cd05c5038625a84df09c2038421280d5083a052c22f8443011a121c7b284a080eb363460a84c302ea05ec6a48d1116ea1d5c3698d49012e05ac6c6840500ae00b4114843100ea38b40948f1896eb101401683e108a605047b480490f3e35b2114cd491b1a101402b802d0e9a1d5c6f286d300ea3ae4094809702d62dd45bc82291c5a3c660d880cd03b506be01b81ae84df09bc78c4e0d82f638347b550c382fe3452851c591077619a2538c54b0aaa29c284dc3b304c1425e1dc829495870ee45614afb863a2bea7cec0331f3a0f92821d0430161402603b822920114256236818e83b302ec05f800f047204cc0ec8ae4831f12d40c784de9ddf032c777433b897e0cea847c64909c14216243849e81e738dc0cb8ff701e62dfa831c28705513ece1ea800f1f650fae007806f1f4a0faa830c6d7203906fe0df84fca0af029c00985b0a09b05048cf50458c964362820c5a708813176013809e8a1b08dc286853881b707a406d4a7b8d5e39d2163c30501de0b1a534c26b04d2359a530c4390ae9297e5308a6914be1a0c53d4a698d021a645344a618d2a1a4c33d8a60823301241678222822f045c08c80ba989f31e4627817118b940f63398952a05f38844b6502d880631fa812c0bd077202ea80fc523009a087a80ec1750131403e0b9826b013d047e226811f01cd400602991989fef065c0a08ff682ab1bfc0aa4fff85760afc0d8818302c13fce17a82e904a63f8a736c2b9057e39b27c5c16d1f153fa63298b509fc70af415c804504fe086a7e4c27d1f913f660cc911a9fa315ac49e4fc985760ae4329819d072d3f0615e82bb1fc13eee132893c9f6f09dc49ec2bd05760982499c933127a0d3c4a94fa9857a0aec8474fa39bce41f2328c4bb0ca13cc602f8f309f4312d406047c7a342376219dc0dd06761f1a7ccc5fb0bad3e3e01380751e7e41127bfc6490ae13dee02b91969ecf101428b852d048a415c7d44f6181ba1f1a7afc02b048a409a7acc057085d3d4e04d86d90d9e3c127a8c5f705bd3d3636085609e630f540208eae9d2705cc68ac03121c92e7e20e8b9e8833010420c8d14800f001c7494f1f907607dc4224ab387b62aca211c5170845351e0b68d469cd316fc7344cf399e605cc0bf8cf89e3b19644b64135826a4072789c6f907212d1e5a386d88323194c0c846458c8a453215bc2b717e605b45f14f11832a3c3e3298b7e9e17)))) (q (q (q (ReplayFast.packedGroup 6 0x1bc470490909f27445c0d64f618066194c8b18dcf8ae21ed61328dce8e1b046c7c941ab87461ed40d5870d0e6d3d4e1ce8e589d870ddc2bb4e8188a6402a72fc30f0ae9395e3528668865f187c1974d47845e259412944ada1d606a425680d902ab05543714c5584ba097c0f783391f3d1bf614586fd0e05313e19c826e9897017c7614b65896e10aa5a5c44b2249287e20b8fda940b0cdc13081ef1ec108d611a8294835b447c0f48523009a06b24d2c40b1fb5257e019895e92d3167c123914892cf10d414386590b152596175829492c709e412e495f9fca4292070c0e12169256e02990b50dc237fa4acc0311ea5158e2b1875492af3a047bd48f980ae469c03b48ef91ce23e415088ee81b7012406d477f898e19dc3bf412f81d604bc72b9102928f1a7482f49458626250e2ed917292830c34535493f864239d249cc62b02ba41aa48cc3b11e5d04861dc81208f2b0ee43ca42c38bca0d54161490b858e393450349098be245a2483c5f106360b72092c125219d24160888a0684630de481d42078462081a481c62f0eed23f6202911491f710441fe48f59fca1b52479cde7200123c622981928f4b1e94763463b8cee28a2248c2e905ea18ec24880cb04a610e42d585c11cea169c2e48fd11409124617485ab0b8239d42d385c905ea0aec88f893d049e15ac502841d092123b60138b5a8e13066405444f7804e13dc04d463b85ea0bcc2d382951c09178e15d911e8b670a1c21b904289ef3cfc5b2449185ce0e9648e89190a82245a198c54b11990b9e123824315510b5e49c8345128d09ee27b83bd024619ac2e6848681ff0e94088872880fb075c03e40ab8b2a19a2051c96912d619cc4b6407d9f8a0b5c1bd837d063201f413d80a301fe1be203ec2d7039a02ac4d28fc50632050437c807d091a12448b683cb06fa0dac1bf83430b660b9c7f5837f06d60df41e5916d068616cc1738d4706860cc44b7895b0aba247a198c3310d1224542ae8958866325144af861f0662178c85d863a85cf351c384407d9f8a05048b683190df20b5c1e581cd015626941be836b06fe0d0c03e8d470b660b9c384cd2d222e3582173c2e712d625bc4b38947121623d447942e78e1225a448a8943120e258c2ff83110ce623d415983a30c3e04544b687b5143e0b9c39a47098d1225144b28c5511e624222d9c8ed189e23f203ecfc5028245b416b83cb039a02ac4d2837d06d60dfc1a184950e1201f447d855d11cd01f603e8943128a251c4a089031cbe132c2748d2d1ac23bdc6e4407d80fa24042ae890880fb05441d188f10b6601f2478c9130aba2592384c93f12ae2564482870911e123ce1d185b291db351c47988e711fa312c47d88ed231645c45a54e8f80663a3c1f2507387b20f5427084769f9718b47784e038ce62482505c3b10cd5274602e88f68e67189c701470b98be320c0b88c508b67045427485b28e1313a40a883a3022a16ce0d5870b0e121dbc399847b0b660cba0f3c03f03cd269616b83cb1c9d26664d289d10996131c4cc49a59416284c26489a4946b1a2433b8a349ec33d8419d8fca93a327444cd4ff1896a12c407340ab85ae0df41bf84e301560dac13741e78492079a7f5c8f518a93f1616b837f06f615da4e2c0691389351e4ae8fc49a5b34b40ba817118b534b664b816d1a5923d66a38e5f02a223d434488fc9cbf251c34489429a8f241c344890a98ab23ec4a281511211313e47a868911f5271617b82ff20e602f23bfc61d09d60ea43bf432f87460cba4e1c4eb075245d23c0c7810a0d267e3fd8022933b267472f89c4933b270c4ce8541133d270e2a685571385312e47985dd11f526364d384eb131923fe47e88ff0ce623ea5a5c31121c1273e3448677139d2826818857492c3058400e826292bb05ac4ae896093a328242668a1293830eb411c8b4a937f19f44e849bd937a26fc33989c083cf079c10f47278e4e312c679817b1a8d312e3938c4e9397362c63a89c982f6342a4e3c4ed2209268e4d189c7133e151c4d049c78ab6271a4d1c9a3139615244e44a7d935a152c4d84a1f8c120ec45a549bb87ae14e24c9c5111376264a393ca1f0e4e312c0bb8c548e4f05bc3934a1f82f233ca50bc6731429281650b8a04943705e468c4a17942e150c2ac8555143d285e50b854b0a9e286a50bca170aba29f272fc9c90a8a268a4ddc5570aa220ca4c9c83511b6154c46642d79326050416b49b9899a132c454499580d202f24aec4cd099625724c9c1411cbd26464c88993137213b44e0499389d613a44dd49919326264427389949f9f01a405d4fc592c223d426388f292c323f44b084c912d5397e1398e5e9f67124421e4e5f86320b6c2fd8e5f0aed3e4e24883fd090d03e607f80f8845b08c411640b7845e02dc84b4f8d805a10d4748871301321b6436786d51bca43f27c5c0cd08813dbe2048e06833712bc0cd4f6d81a642627adc273223e07a42b985750a42146c18786251de2175c25e842a9eaf00b47f88ec6821f0174218810e818700ec06180a6845b08b40114f4d8b56467279bd109081a3eca54ac457213d1c6e019817f202d08161178294835f05c40d741fd80561c6438d87110d9e2a52001c205000607f2798c62b0b613cae1218247180d3c662e885cb0981067e0cf91469d8306a48284ebf87aa40d42154ebd88da) (ReplayFast.packedGroup 6 0xec435381d7133a0db44c48081130e163472b85bb127d0206353899d06da0ec40eb812f1312261451b897d12ee0e044ba838313161794265822712fe02042728a0b0b7618642a78978810326741b683b10d4e075c51b897d12ee04bc4c4838112ea0e0c4c585e50642261426582270c120c1c4bf898b12ea261426587e312fa12442718109130203c4694849d1dee120c08f83010a9e25e4116820701020942183c5ef0bd1089e24784931306260408a84e901e21172097c3b10d4e075c4ce838307020db451b812f0cd619a4272858d044e261c2a5843912fd089e1a1843914fa089c08889df0a962762113c3131352293c52385db0d12132c3c0861081ff08ac07f412f933a0db41d886a7146e04bc183831312f904be4ce834306da0e041c183b10d4e28dc0978227148e26bc4ee89b11309089e1a18227135626d44ba898f0d12440c3cd87a10e421b14361907103e208ee0388250844f186c4a2897d1316177c34484cb0c6e1ebc3ce9102825f189c2e585ff133a0e0c1c0836d06860ec43538a37025e265c52b8a47135e27744c28aa30562177c075822704760b1451c89d381fe1c7a4cbc6270c36172c1a18997128a261c551823b046e098a4a2c94513c6293c4d8c1111353177c73c49978c4e172c2ff89ab136a25d44d8898f05621a245519103044e08ec4d48798825f186c307899d07060e041b6834307621a9c51b89d313ee04bc2a68996825f04bc2a68978825f04440978a4f128b1a24265894493ef26741b6854d13ed274e54289d2825f04bc344854d13f106ae08881aa933b0ec43538a37133a189c31085bb03aa075c8ae842b003e005408290730872128a551c58d21e614f24d4c0ff13512a162a689e0933b0ec43538a371cca07540eb81cf22ba19ac54290a30cd215b47818ef704c6004c2b5858d003a041413c872713392a16723878d1d9612ec77d4a37862a0dec1e749998c1608ec18045978b2608ec2cb47558a4615ca286c03104da026a278d0371e0d1336286853907b6008a262c5ab0ae5110e24e8e95094110963068af6855f110c15785ab17fd0abe221859b02d602345ef842517f205fc5f985a717fa0abc5e682871d662fc402482cf04fa3bb41cacd471ec50abe5fe859b15ea2fd4019816b011a2f7c2128bf9019a0abc26584c5099a1f241f0899917f6196421987550e9a1e3c39684f1034e02fc3d3828317ee14b42c542af819a2ff43388af517ea00cc0b5808d17be10945fc817f17e610f4200899917f60abc281865904ca0e544b64999819a06ec78d42af97fa19c41578bfb0a061964888845302823a6c0848ab706fe0dec51b444393322ffc0b5808d17be10945fc817f17e62d0c5428bf104d209dc5f882510b46110a542c643154a2a8c02482cf04fa3d8c35d8eed224a08bc06f8a84968705ac0468bdf084a2fe40bf8bf316862d1613e8574968726645ff816b011a2f7c2128bf117f209442d18243144a132c507499995ea2fd40b5808d17be10945fc817f17e6192c5a08bf104a2145c13482431d1e114c4cc4b418c960b3c13e912895eb02347bc8bde946708bc3ca4443848627a2212caf5084a110c5f8826908da2df47538bfb0b56169c2b6856917fe2ff473085170cb228ca2b1c56307c910962218bf1154a2a8c2128bf5204210ea57acf7917e92716200843a8887068c5f9826b088616ac2d3846d17e62ffc1e08bfd00922a945518b7d1d4e137c326856d0ad22fec7308f470cb207ac5188e1b043d110e0d18aa3154a3d6a0d9c27d0915052e2298e8e811b06cc0b6817b01d2025c0b589c50e4e2fe406a8b4f169a052c20e808d03b6078c221823f077e0f241d7859b1e9e021c01f8d3b04d23c9c8a749c582da06cc074915715460adc55286531b2a2d445f8845308d22fd428b82691d1d108e12184228c8b14ec720823d017906ce0b6802f02f203a40b590910366191465880cd21ea35148208b5b1a951b4e572813b160119163298b5108a611a43228af515e632cc6ca8caf04d21082322c65316a211a4270842900e2025c066843d21ea410424a81db03c606dc1e48ff10c8a2d244768b548c8b06dc7c58491019a3654752804f1389108620490b8836705b40b58179212206cc7aa8b451a862d045a18053081210840768fc70da63e3c6a582651c01108602990aa882b1054210845f0c892d160b6909103663d540298fc91db6431c5a24edba12236540d9d09102da05e40b581b321762d0c5a08edb08d2105c25884b320520f9a864c41716fd06ce0bc816d212243248658d4304d2090486a8d5504ee06ca86ad1490b36433e13b9162a19705e40b690912232432669a90bb1a6e014c863c65305c62d4285dc4691fd14296306860b07f1427e25884b3205215c2848c17b02da424465a80cd208243d46af88ed1ab142460b6817b005e4244123919d1ab223b420388f91abd42460b6817b2122354450f85a71a76357c84bc26912d142460bd816d00a642b407685a70da6357a844cde71bfd3c2e7858106a0eb192c13b90d8a0d712f4892503b862a0c74110500b85b615d23dac0330f693b6631f86471de10b6e321864f1de109c60f6828904b9062e13c8577008a3b647b1911f03d209c414683790462088c0c583170bee0b6a7f5c2410056256a7e8c0c51fb13f1606c84a908ae3ed43a687531bc2)) (q (ReplayFast.packedGroup 6 0x137c6d98dbf00ba10c4019826b1f02026a26fc01f085205e40b9817f0baa059c060801509c2189426f85f51de22cbc59d45d5802a007c6b08b2f19fd16be0bf817308520f5400d80cd1c6e355c6b0843d0802137c22990bc88cb10a400f8ce9195a2c542328cb8842b0914204863c8413082410a8022857f05e468a421988d243ba103c18703620ca2072c5ab1f15009615f80e52249000610c85af03aa081c2d786ab0002192c3628049042601142b480250c162b7c5688ad702fa268a012c2070b5e1aac2b4856f0d8a1f7449e80150856192c2f380490426011428d89750e4e00922d7c5690ade24f4103864b0d6e3d6a1ffc45719990e3e5e18c8b16b6325210cc56908810006103863f0c961b140248213008a005400785230ad20ffc000842b043202f405d9025209606c40db84c1128a06942ea88ef0d560f344cc89a28433033400040259282268a000c38f07fe16bc103864b0fba100436282190092084c0228015004a148c2b785690bfe05fc04c86d90db61b3c7048fed048e09ac748800113ca03bc65245ff9396331c2f4c2471d210e3e1ff803f0a462ac4557838e87ff16bc3ee84010e2614443ee8401200e15bc362893d0b5e081c3258049008a00540bf872716420ffa2d7c2070c961b1402485690b5e2cb45958f5a8b5f1b1429185af17122e2c1c745af8fba100428890070ade1b1449e82070c960054046817916e60ffe4ba842a871f081c32585691eb5081e288856f0fba1004103893d0bd2012401f8015200e10ac2d7838f02f605d454f897517bd0e3e3628049007e2aec5f489750119081e10386c5007e005429185f320de0ffc32a838f15610ffe00a856f08560ffc49e897487ff005421584a5040e17a41ff86c5009200fc01285230c5e25142d78c1d0f02307a2d7c6c50be600548378655071e081a1ffc6c50092084c00a85230ade15a4215844109760ffc4a285af127a1cca2d7c60b0c0e2cf40e389a287ff005421584bb0fba1004024803f004a003c2b78511127a0f8c803873710161ccc2d7874d011a0ffc3ac8a9f164e3dec59b45e98d8a012402280150a4615bc288893d0bd21ccc2158b3d15be2b4456c84bb034e2a3c56945e98bd217cc362801520de17fc32a45e98be61b148d486230caa17a410387dd080201240228015004a15bc2b4862f0a220f8c3a687530eb2382448c8ee71fda115c62b49198bce012401f80450ad225dc5db919d120a24646294977840e1f74200803f008a0094317845702fa1f8c5e2838f00e91f8e25385032221081e3ee84010d8a012402280250a4618bc288897715d632245768c5b192e115c3998c9b094e1f8c8888d2d02fa081c88b80ce92ef1f7436285e7009200fc02280250a4615a428889770802401c6968dd7019e25e488b812e92f33b8c88b8cfe92ef347c6d98c2302f6026436a919d0eb224146d68f7b1b7125d6311906a928b02344a24941882225024a2ce7d1a312506482853492333dec62c49058b2e39242c9480b8bce15a439b85928fc7423438147dd8ad210ea3c8c00f08fe0fea3c0c5030eed1cde3058733802a10ac83784b722491c9625c91248937181c24d470784d6033a362c56f002a194c009842b096a0c3a2f3c56f127a188430480150a4615bc2f98569224a2d942f38e47155917fe01f80450a4632241c78bbe8bd300fc0228c9717860e3e2d1838e8bcf18243258f5a8bbf1a7471f82eb1c710e3e2b785690426091c4f482190a3617cc49e838f070a27f414c85df13e20eec2f3438f802a0e3c4fe893f144617a451383b10bcf179c82f45e98cfa283a2f3c0150c121ccc215438f93d20efc14c838f13e20ecc2ef842b20be12dc71e45df877e289c3428e668b5f18343118b4a8a0b38bc7d2822089e7042c7859166893b0c8c51941bf897606fa241c3af075a02fa23dc5db0d1218421dac30501d617941ad8e76860f1aac49f42318226242a0adc15b076a08c208ac11509d21a5c4a0830d0e8e1e743b7830688bb17b42f4430788f616bc3084181a2f606043838736845b1a9c040891909e6075c21c84a1093a089e2f7893e840f140c67f808d18cd04be67c808d18c5020635383b1146e26741c0834306da0e0c04081cf025e10aa0b2c305230104be0b283b10d4e075c1df801f002a04142708ed5156e19a42dd861b20e604bc3f588130ffe231445480ed02a226e467c412f89ca138400a801f020a059409782070992089c40c87dd101603b418283072301089e2648e5d02a21f840768cf8840f203c3f481ab82a206aa097c7db1de61fd440287fd060a24140778e4d230103c607880ed0fc102060e7899d07060e041b6834307621a9c51b812f0102081c526887d13c226cc52d82b1060a03ac8c0871f044e189c2154227a14619a451e858d14b203fe30180fe840f02041d886a7133a0e0c1c0836d068628dc103822d0bb216ec2f785ed0cd6428c27284830222089c4d58a4f148e292452184cb01da1174522848f0a862902113c111133a0db41a18505133a0e041b682268a0b0c14158860314a628ec73f822b13a5089e1a185430872089a241c5ef0bb2275c4ee898f13c6276c18284cb1cfe0c1e39287830a0908b6353893e844f0c144d68a5101d61e442f342078d4e0ec449f85d90b7617bc334858d1496277c52a83051cfe39344824081825e) (ReplayFast.packedGroup 6 0xf0429e84f322ae386a29ec401083a386c29e45439092150442243318a860cc444e45438a861f722a6c22122ae0942279c88b0a86220a110c281004200544bb856d09e615142a6854f119a227472784930442151445588cf08520f5445e84dd0486131c6ba44f38042005441785430a82209c41a84931c9e08844108829106e10a41ea8015003e126426e882d09e61f7c26380ef1a3125de140849107aa008400a8577043e25dc4bc882f0a8220d43038e4f1c7e0b6c410832103f220944bec3511acd25e62a2854d119a38fc190829d111525de4228545103d0a062b582811016188c2b58281101615a404d843912ea20dc41a8689105925d62a6854f1145258e26387fe8503169c140484b94d231d41338c68850345542b4856b0922026c1ea802107b20f5c4258919107e0a04477826904c20ce44a091251ae614b46bb494187aa0f5c5c2852d17290a0600a828101a2031c1cac39504a12466010801504d623bc06880a712c6031c6a3484b9096212434488428c47188c3e148ef87aa0f5c640852d190d20fe1ea83d71b1214b46c7480b87b60f54010801520f21fee2f685268fbb150445147cd87ae0f6c29a83d5170a2e54296859d11a51f062a688328f030f6c1ea8b1f0a4e15ca39bce3f1cea17b42b845c185d2170473a47339146156c41346878e66230c462868711811cce39988dd0d262382399c68d0d12236a35bc695118518f60ba8d428c4715343ea45ff804e3a722eac5470a9220d22d7c53f111914f63e584391105137e73d8824846708cc29e434d919620bc2ad88cc868f0d1c41f834d10bd0d1e1a3834510750e2e748838b0a8a401a112c00903f5026e1ed83d722ae089404d8c2b208214d435b8c3681370894820809b0c7a00cc112843d0802455c1eb84df0f0237e44768d87048e1ccc3e144df844a0f5c1ed85350fa2005400f801b0042457c1ec80bd0176412c0db917909be121c3ec84e70f99026e1eb822507b616bc29a84410b3618f404d91570baa2bb46488bc9193a091c7b3852d18e620c41ca844109220f6400d83d7017a02ec82581b70512127475190848bab0894220843d07ae0f6c29a84010c7a026c8ab80151c4a344476480a70baa387c2b680cf04a2188c1238829105a20c441b84c71b7e14b46e545afa082089631e915707ae034c11285ff0e6e16bc64e473797922d6c6484225819a18f48ab83d70066089439b840108721f043c088ed17662ec412384f704ca402c38347c198562f7463f8c368e6f455c31e80cd044a0f5c39b8c2b17ba40b461b4737a2ae18f4066822500660f5c20487370f03338c6e2876d848e256a39bc3d722ae18f4066822507b614d4204889f0a5a37e42048d87048e209c399c4f71a8e44ac38346c59bce3dc2112c3d70b4e2dfc20086c50d9a1b8c1128c2b17ba37ac4af8ff505061c1c8958c0c844b00cc1eb824704491b1601986d70e9e436c1f186c384ca1444700463da2ae0f541eb8dad18461b0c069863d191210ec47685a71b711b0e1eb83d51b5a0f6c82085351b721ade29687d08c7b0f5c1ea8dad22ae308c20380cd01a610e466d8c89048e31fc01388f91b71179e6f38ec6844b42d41128ce2818310e43ea409ba2ae026c06085ff07ae179c31e8c9117922d6c64e463d8182455c1ea801507b2034c71291451a223b2405385d5087a110423b856d019e100424a85bb0bfa387c86b82510c46091c4108837069e208a311cbef17fe119461845ff805a00dc5e48e2517dd179e060809b0b5e41022eac199228916be8ab83d7019a034c6248c9117921014070c02d048e169c070446582de1752060c09b07aa3224057c0d3002a37ca04dc453015e0304067846522ae0f5461183d71b5a026c1358fae88cb0304067863d013705ac04d40c188524582057d15707aa0f5c23280af1b5a308c6d980c1032a347c79e90828183119405783d51b6603041a183d90bce11dc2fe85ef0fea200c881879b0e4216bc36145e787aa005400f8141020a0b3c6bc85afa2ae0f54611802707ae1db46d640c187aa2e645cb816b02f605d468f85ff1aad02be232809708a6455c214801b003e0f5c2f3816b0c4602bc6df840521421d346f280c11a5a35840b18e37034e40cc67440c187ae36fc00a801f028204141678df91b0102be0b58015003e0f5c0bd8175015e16bc6ae8141020a0b3c6fc8d40815f114c214801b003e0f5c06081631c6e43c40d380af1a4e32b420290331d1a4282057c01f1ae20f5c0a08473090a3bc45d08baf16d22c5402b842d1f2e02ba311c16b18622b2c564817b02ea2fbc5ff85ff88e643c477845e788a63a0c2ff819288cb114c8ab83d7019e1adc04d86230bce11946df8c31080a064a2f3c033019e026c229910f080242843ab86df0bcd188e067809b0c451ade0b584530c4618f60198707013e1b643a88e830bfe4282311d15707aa0f5c6d68c23004e1c1c7d645ffa2ae0f5c70a45e78e0e027a2eac0371f8916be0468cfe89bf370c2968dcc88cb026c1a183d507ae1c1c232809d0db21b3c26f8dad1baa308a26fc09d0db21b3c1eb803309be338c78b8bdc89bf027436c87510d9e005400f83d709be30ac02984090e263be469344df880600cc04e87c10ff610e460a880088cb026c06a87c0813710a41ea801f07ae05e40b9817f0b5e11942ea8163034e))) (q (q (ReplayFast.packedGroup 6 0x20920a8c0a5058e10a41ec83d702a20be417983b1075e0eac2a883c5118e220440d84fd0be2121c43788bb069e31ea0a8c0a506420f3c0a8827702c9060607786f482cb0294140857682a302941908736825f10a400a801f021613740d240a58136029434485451112026c05286890852008400a801b003e04bc0b586730d0e457c1d8822d039e075c421881302c61fac1ae811310ee0acc30f83a3065e06ac39a84e521ba2adc5368591117e08ac428412f8042005400d801f0ffe07548af411384f61e32075c3ab062a19d2052c2c70a8a008444888e30762029418a8a370b1e0f3a052c86b0a8a2244052835b025d02962a2889110d6044c05287ed02ca03ac097c80303aa1f52052c09b0d0e230c2a28891058e238c1d88429002a007c18f81d7039a074c1e7881702c6200c27080a5099609ec43e83a302a204bc074818084f7008413d41138136151444882c711c61a1c1d880210e3e1cc408987ed063e07340e983cf102e200c197887d04f718a41b690a304b9044e16388e307ae0ed40888113102e09ec45b43b58a8a224443587d503aa0ed440142c78136195c16386728ceb0dac1e7455188520bec1d58fca858f026c16385510cea19dc460455191ba1a0446242c7858e154424c84930fde123c4628e4f116222e443684e7022603bc18287410df61dc22a8c281058e1f3445242c78502026c33b88bd0c3a026c33b8601015617842a8849909261fac2478e4f115222cc16388648aa3026c33b85510d1e089c454468f813619dc05583df11350b1e22282b10a2e144c36382c68aa3195c455809a8a8b026c1df85450cae22aa2a2c83f0aa20f5c2a291551ca20a0441b88d70a9223722a2c09b0d1e1544472878111ae180c727886d05620c0c3e688a5092622c42a28619091e12642dd88b90fde366c0898859140e0e741158dee8a8b233c2a288368f9b233c055840107be22c42f786190f99154604d8691107e20542a8868f214616ec30c88d0902b20fc40a809b0d2202ac1ed83d70aa2214413d839d1166181448c91551c9e186473d88bd10ca17bc45f82b1060622a411583df113612643f581132215246604d868f11a2154240ac83f01361a442a8868f10a2204c40a88d191a222f4140c56b0501234641687810a8a22fa40ac39d01361a4405583db07ae455472786191cf622f443285ef117e0ac418188a90c0608ac1ef889b09321fac83481111be1203e40a83df101d18561ed83d70c29218e1ef88bc8fd30f541ec85fd08ed03c6078886301d61fa2455c551112a224c33b888890cf1a0c44a8681111d17062e08598908f1324462468f8d1e237434c88c4908b182431084911de120fe060809a8d0720fc34c8683118d1ade42286b71181211634c869711b520fe46f868511811a3e348868f118120ce45e86971199202e33e88da875b0eb471847dd900a200c34487fe8f030f6c1eb87808f9b20dc4528559119d0d364c9834c8e17251438547c1804209dc13046738f821f34463867311891f3633e868911c91f0647088e30cee230a2c7c36b04c106ae40987ff10ee06ac3f541f587b60f5c2c78dd283e73c7c0f981f510cd15462a888e50d0a23122a8c6910cf2231a060c0c111c21a5c46244f387b60f542ba857104fa1fea1c4c3891bd1137e1e7829786e20e0c1304281a2aa202a060c68b0d22230a055c3db07ae02ac060828109e615b414b855109be155c2aa8615913e39ec413429787b60f5c46a88490a6a39ec2c78835052e215a26fc0c109e615a42b6849101560f6c010801507ae15442ab84df0c12188479c82db1caa088c30a87818b1a14d230ac3d5002a20c442382511096020c05344df8922026c30a867f0cfa137c45f83db07ae182c29c82db0d2b0bb470c461587b60f5c46c8e7b1071137e1ed83d709be22322a8c5690922026c1ed83d71192182c29a85390b1a0b6c17682f711a20f3c33f888a89e70a0406080ab07b60f5c27985508bab15642ae88cc8aa3026c46a88d70d1222fa2a1c3db07ae232473d882e850303041ed83d7050213ce2d385348503393c30380c1092202ac1ea8021002a21a4140856d0ad239ac2f582db043e211c418830703e625f444642818156026c46b828111b219dc45f42818156235c0608281111a11742bb822d0fa10a0604d8691117d030604d85a30181088646a85511191030604d861501560f6c1eb88d30a720bd417682f70e6e088444783cf05b61a1a055c0c10a8613cc140809b0b46026c06086150a8613cc2a785291196236c447854b063a228405585d505ea39c2055c09b07aa15d446e820f0ce62c6412788df05ee08bc0554615a16e1f322eac56f15660b6c7ad454f8baa1f0446d44f38e6e13cc190888f0a9220922a1c0c10136150c727873709e618543c0854d0a9e1524347882f0ade20da2a7c54d119615bc46e86911181153629f85451065150e06082208503150429f88da8443026c110828089e70c9439b42818b46236a110c09b0d2a1a5c46040c18136008400a8491050208842a684f30aee088c73585f70a86153c06085410cfe23442ccc6090c423bc2060c281044213cc2bb8e6b01820cc22a7c8910a82222a2a1c28109e608842bb8e6b0a8615340108015044614a41bf853d123220fa161c303058514f657d8e650b3113ce2a6827d04420a0404d85a7107e) (ReplayFast.packedGroup 6 0xa7442443a190fa0e6c1c1c7ed0cea0f0c3a183578e6215ea1a9c6090a82186c030849101820c342ed83498c221e6c3b18634816f0184248831f0182026c34f80b711c10c7e03088910f02152c44643138bae0c462fc811a8617018408dc55d023503060608599070617cc41983df11521a5c45743078a9622fa170c5f30b31056e30483db07b218a471e85410bfa1ada08dc7810b1d045604d869f08f602de2a5878111ad018621d84910236018405b86a309b6151205bc11b08760184441889b11461a5c186809b0d3e229405b811508f61e8c729815b101a29ac1a18355231221820adc11b087601840ad80b68417132c284415b839608ca08ac8a3114a220c186889b0d2e225c26390e10f421e0c44d83d907ae141c27290fa816f128c441889b11461a5c04d869f114a0f6c1ec80b706aa0d2c43088730bfa38f205bc89b1146220c34b809b0d3e22942ed87e706261e8c729830d04660f6c1ec8a891ea60f0c406884f07363aac43980b71c7a17e42ab40618922220c44d88a70d0a026c10588a30d66018408a84251db1045644d88a70466056c44b848d113204540e5880c82b70c3434290e10f46394c53740619136229c10588a3061a1a14248842907b20f5c1708307112e43843cc876b06160184430834510e6056c27e880d0f0a271c44c430b8042005400d801f133e0d5c2b68840860f0d0c01080150036007c1d69189133e0d4c43042e187b6008400a83d90036007c25185f5084a175c3128873068a0d24430831f133d082e342809b0d522294170834306b20d541a5884110c221cc10588270536096442742e18d0a026c35488a505c21eec72987b70ec618746ed88971d420c2c24b87e685c30e8418384e509ce20343468898823708cc08d82e103ae10ec24885990bea17ac25142e18236226c45382e10d5a026c33e82b311450b8608d88a711362284340809b0d561ccc450868101361aac39b411b914a054408d86a70875046e45281510236209c188889f12ea0b8444f4311875222940a8853f114e226c44c84e7114a18740a8867111461ac418881f508f6213c3cc83a71c4d0ea645288a70c3a0544338889b0752227c29f88a30d620c440fa847b109e1e641d387b30cbe0c1c272868d101914fe357827a875322940a8897505c31abc2a488a082372294453861d02a219c444d823f063a14fc45084910d5e185445185db05c2046c3cc87b30afa0c1c42786391019046e881831310c21f9c08d807c85c3228c2ed81510ce2226427383a90f721e743b7847b22060c4c170833110c21f9c85f916d0202225a1d4c61d02a219c4119857d0752196c427880d0af202da29fc8a502a2166c35881f3095614fc44f473791460f6c1eb85471cf6227a29fc53f11390ea61d484ed22e9155e45188270aae227235bc8af0d33228c1ef88cc8d1f0ae42fb85d686a30d4441e467b8ada1102119c441046616ac04d431f82060c7a119c2330d1e1f2c33d87ce8d271adc44488910d26223a347c7370bd61a3c3e7468390ce1a0c444468f84661f2c39b86990d0a1f4c42287d88cf71a5c3ea4623910e139c44a458d8e8220e22bfc015003e1ff408387268a7b005400f8f4a89bf137c340867b1185137e40588c089b717ac2cc43ad81fa17d418f43838bea166218fc3d507b2136c23b429f863e1e5214bc67b0d26231a13dc3db07ae165c29a423384661cdc1ed8021002a0f6400d801f052e026c1d686090c420ec413d915f07061f4c14f86930bae17ac3ea43838e6e1884304823f07b60f64248858d0bae1f442f58622853f1cdc174829f079e0e0c3e243ad8fb20a5c3e7809b0e6e19f415987d4852f08cc39b86ad0d561f4c2ad87d484671cdc3e1829704f608cc3ec87d1075a1f4c26f86ab0d1d137e39b809b0cf639ac3ea43ad8e6e09ec3ec86ad1eca026c3ea867d0f9d0a5e3e1873707b600841eb83ad1cf61ab414b853c875b1f0c2cb83ad063a1cdc01086a109bd10ce2bf843311bd15fe2bf858711a51d063a084eb10111dc617f82f51db11d0627284e70d1a20aa39bc4410fae16ac0a8471f9cc60b1a37dca090ae11bd6019901687570eac41b46c78a9e20c4469855b11a9165e00a801b003e0f5c2cb84cd0b2515061ed83d905723e62110c22111b60884469854111950886110853f0a8e233235fc3db13751a3e2a387d484670f6c1eb82328d1b0f641eb8123090d0c4e18986108ceb0c4c18588908bcb17942ed886a8ce708bc05e465d8766447a2c7c3310a86227c2aa88d48afb161c32e457b912221f4196c61f07360d2c19645518a8a0f641eb81230d7e121a2a2c54502a2224a163c151058e2392255c36f041e15d2219c57d11b10ed62bd8852875f0d541a5885c875720841aa88248747232c2a488c886df0f6c1ea87fa82271a9c089435d805a43e21adc3d916c90d3e0468cf2865f00cc1f143078cee270a17cc27d1f2506b613981ac856717ac183428186de24e213dc3b1162d0546317815081c7101c0714231886612aa115c141162507e61338a9083e70f6c1eb8e7a835707cc417882103f2207a0b2c863115105460528e4f0a8a02940a8809b11121a3444781650502222c0558497110a0f7c24c888282cb217c04d868d111e0a0444580ab0fca059444283df1106123c443851704610596140888b0bde124c30c88830ab2)) (q (ReplayFast.packedGroup 6 0x184040809b0ae102de081854d11a6154c418408180c202042d5854481370184040854501360dbc35c809b06de0594052c4390465026e11980a50872026c03080810d72151204dc0a50932018404085450c26026c21484dd04660f6c1ec801f0872298435a84ab09e609fc10b8e3d016e030609781c702d102de00f80150216020421481670e4e056a052c06101023ef42a2409b80c202042a28fbd0b564312040c2330102054404d86af0872059204dc23303aa026c21d849500c202040a880a50d620f6c010801507b2007c05b85f9018238f4082853d01f640c413040fb86f615d205bc43b016e0296249809a8103026c03080a511c20204249843a8103018404d85ef0642181c119842909221abc77882c70e3e18a404081d501f60e5a052c2330c1e059421c806111ba040403088dd03e60292077c7fd01e21f6c07787f48203156c41b40af815e22c44238804815f26e44b187fc814b151c46b409b820201841198429014a020404d84f322b9026e0308101085208cc05280810ae2075400f81cf02c600540eb810709ba0efc343809b07960f3481880af0e4e3bcc3ed81110355029611981d50852007c0e78163002a075c08384dd0aea15dc353811308ba026c05287dd11621fbc43f88c5103203b472d41ab90061f6c3fe90650fe9060630382330852005400f82b90be23bc4316836b121207540834103874620ba080c0610852137416382330852005400f80d303ae0f2c0ea81cf020e058c393857f0fe21ffc403877f100902de1ed83d7044239ec1a6406180c207dc080809b00c2182411980b708721a4c1d8810305c20b6c772834c82070aec17487c1079d040603086090d3e1a743b88ed90876107400a801f00360f5c26682e904a61b1a030c01500c216ac31f843b0ee2040430386ab052e083407e82e9083a124c24784991d462d5c116893505ce20b4411882b104a208441487df0b1a0d140c0410180c216ac3b8843b046609ec0818ed905d20402081c27b087608cc1788101a1621b1a030c2330136018408084390205018604d8021002a0f5c30382970536018421d84910ada15a47b282b31c9e0b6c83c81ab0416100c6b4429b846610e41598682852f0aec312820c845b17cc1ed83d500420054293864b0ade3f9a106c6070bd63bc2105c34710e20d4442e41f78bd61a742e041f5a2ce065448341659f7a04020adc7f30ff20a844004101816e026c0818101016e15a4163411b850e04560198fee8207137c471829711bd040603083db07ae1754198858f0a8639ec2aa883481ff03fc40984e7102103fe27584ed116503f61ed83d90d1d02de05b843a818310a40fa40b780c2124405b86a702a203043c082e111ae152c47040c1816e1a9c0a88061018223842aa88ce81f708cc11686a7004203ac13040c1846602dc116802120ce097205bc31f016e03ec1aa834b018221ac0ad887c8183018405b831f01f60d541a583590922030404d869f07b60f5c07e83af10760964426829b075639ec0b240fd80c2046c30483d50a8218a458c8217107903ee05b806109220c7c06080fb0bca03f4080830d02061ffc43280ff022a0d220fac5f920e504564dc84910c120f6c1ec861b062503fe07f910282070c7c03080b701f603f4080830d0922030408a87a10f06040c10587f482070184248831f018202dc07d80fd02020c3408a879b0e4210a404d869f0bca0b1407481030996131c3fe831120e5040e08a80ff81fe1e6a080c4290922030404d869f09c20f5c461880310d6132c181810114d60f0c40b839d0aa2215c45b81f511aa0fc41c98d9282031d1407fc7630b5903f605b80fb0bca0184248831f018208cc1ed83d907ae040407e886b05620c0c081887d0c5238f42fc88cd060e0f0c3a387430e460b0c10681f7109220d41bb82591cf60d0442b88d503a2205c07f87ec860f0c7c119839f038e205a081c39b0c3e18d418187b11ca60f0a07ec0b701f617940308491063e03041868611020202dc07d85e500c2124418f80c10c120f6c1ea83d90f361e8c39087631ca60c2c2fc8e3d0bae186c58c863703e2130c161847710ba03f41cd83830fc1040618f80b701f604040308491018208cc08187af0e461e741839069220607443f6430790ca21ac186811482070184248831f018202dc0808781020616b20b2c54b10d1040e26383071185040603088af0f02152c45640fb816e0184248831f018203ec080810302ca0e1c457830d0bb618443cc87a30e62394c19683530c520d5a1c3c0610d32177418686110f321e6c3d187310ec6394c1968ddb06a6186c1abc373068229ac407435390ea0f7c43c41038c120f6c1ec85fd020638f42eb87e90c36130c1a9830d12850d4e08187e9098623342f0863706ae1ea2080c0fb016e0184248831f0182026c34f842909c20d4c461880302b621f434c88cd09960e6c45785e1231604043d887ed1ca60e0e33a83c286a7018408d80fb816e0184248831f0182026c34f860908521e042a0861b0cc618a407d84e107060d4a080c1010fd10e0e1c3838310ed0e1e2ed830d022a1e6c3b1863709961fdc1c1c39b1cb10d4e461880310fa132c1cd838311aa08cc1ec801b07ae1c3445b83f11b76072c274881681f70184248831f018218242a086290bf602dc1a983a101f640648b68387106a) (ReplayFast.packedGroup 6 0x9ac6b44169858205e40b4439b82fe05d4658439796320bdc3358904844b145c37a41d784ee075a0b4c22501ed01fe0be83c10c623b9c39f81f2808b011470f8fe31fe601fc0b44387805e37421c1cde31fee050423686491c690dee1358fc286ef375479f900e86df09f4167801d02310dae22a84590ec903b607690a086d3100c389433b8a460fb417c911f04e615cc2bb86250b4a3e1a0c6d07b140a0cec25d847303190d9e79f8c5c83fb07f405b435d8b9a16ec23b435796320d5a1acc38d16c10d5e78c84c10b7e149a1a9c24704862eea0c6c5bf05a6130406e818d0219084606e802283173f94108403580f61c4401a4137848605f405b83c11dd207ca041c1370316020c18040b78b4602da1a8c02301cf113c073434d802e05821a4c517068d020e0418594868f00b481c83e285ef0bdc724841e868b115c856434184fa1d52198cbe302fe2fa2196c175055d0c7e28881188627077c24e81e286230504242430d84ca46c2167c2cf22950c2e1398572860f07dc2bb83b30c9a0a5410282ed1535079e1398f63223e079c8014303a13a1d6a173c27722450b8613b8074845b01d46518f891961012e684804b1a7d063e236818f04590b6e288832e858f069c19442c580263d0a0aac15520650b0e0ce84148573036408342b189621372150c6d521050a6e0bf8e8a80c3091c030413f8d960d72062c0c5027d0a5e60f8aa7181d09ee8b18e5e847b04ec1e34035806a05f413382c1044a099c1608f76846f0de4761423583d2397a083c05d020d08ce3178366845b3af40e2ca7b038a2bc2110c2791bea2dda10bc2791bea397a10ac1851df908463a68fb4841b0cdc328420b89763e52104c4b502b507de13b848a83e7099c160863106d1075e19c8260839f059c2604015802a08220d5c01509e1048600a8120831700547584125802a049207cc01501f1036e00a80da830300547e64169802a3aba0b3c01520dd059600a903682c700546fe415b802a10aa011c01500450546199828d04bd04be7f2874c8223005480d41078ef23efa080c45709a103fe798826081fb09841dc823481e300e421140b5802a01147b1911f03d2062c05a842b004618ac227912481df05bc25640c18056085205bc3c1055902be3cf8f5d1e0902ae0c1919080cb06a421a817520190106209913b1dfe0104100848d00c9029601683e4813719e433f896e8107005411b823d0045020600a8f2f085501861218c0a80430cdc0c38960803f13d4797401b88160fec1f583f8802b08cc0808439003601840558015003e1a742cb40158036181c03080ab07aa00545c98ed9003d005600f801b00c202ac34e83db07ae14d404d8015020210745c880b6803f15c400ac01b003e00842ec810109e6020c03080ab0926185c37d8014803f006c03080ab0d56030200ac01502ca007a010c01b00c202ac01080810d3a1aac35480c1111e222c13d85ae8103006c0808061015608cc04180810d4a124c0c081d5002902060108893014a006c303810100c202ac21483db07aa0f641eb84930c26123c26e888511121ad44438445098e38f4302845b1b4e2e245c388710ece3bc430f86c9010214ac29a888c814b006c0808061015610a41ea86af0d4622244498493091e1374442862309f2131c6d74083803612640804021815e006c14b8101046600840778083014903be00d806101561a74354827b077e02dc060c01b052e181c03080ab0c7e041c2b780fd041502be08082330872030415c801b0c0e17c477883bf00c202ac1ed83d90d6a020471e81010036124c21484dd0802018411983d501de36c4057816b083a034c0668c21190e17a466c40ef8202006c24983db07ae14d421484dd00c20f54077852d1b4e02bc0b581010802018411983d507ae107406980cd183623bc2f48cd281df10a426e801b00c20f5446b88bf115a21ec263834b09e6362a060c3bf0036040403080ab046610e424984990c26007c00d8101046610e427940a59722098a00fc3db07b2018405586b51c7a15d400a801f085208cc05080c0802b007c00a810b0852137403083d50221006e052801b02020184055823308721ae2052c01b014a041c077888d01e20ae415d8869068a21ea078c0a501de22fc03080ab0c8e10a41ea8ed90b32183476288d9116a139c5c740ef80c202ac3b886be8037018405583d700361ab43b880ef03e639241a640ef80c202ac00d86ad0d42164c05288d911a60f540778ed90b3e2e4a077c061046610a41ea860d1d8a2e3c0e780fe8037040403080ab0466056c35385750ae2006c0a886c68037056c03080ab0d4e058c304823308520f6c1ea80150036007c1eb8535099a198417a8ef101e213740b280af025e34640eb80ee82cb07541194163862a15d41bd86fa82b7040403080ab046610e4358411181de02bc68c4103804e3a6462e40a58202029408881010466040c2a7815181063cea097c101002a007c0868495020903c62fa85f90ae103be07880ee8227009c47c41118a5204040528220820f0184055864b07aa2dac5b68ed88207018405583db07aa0f642a78575156617cc3258211020642dc2cb8ed90d4238f41058b6a820701840558771020208cc4a08ed905d242c2080c0611f7a02aa07dc60d0935026e219885508660ed442d408180c202ac330859680c3))))) (q (q (q (ReplayFast.packedGroup 6 0x309c3d58bf6820f169c083816f8b4e455c8c7919d16fe2f0c5e084010315041e220820901aa034c5dc8bc501b246745e0810702de433c5de46638d96198c21d466da34e3c5a335c409048e3334748845320a6023209fcb79027d198e2008fe48cc3034c87a465f81a603545e3465b9f360882326c111193118f6175808c84df09bc14546218b96188471d447b88f638ea31cc183021118de28b8c6c8c6b16d415d81608c5b241417b80808c53091c7604627832a421a311c6c3065d187e13e8aee871b169c700838d0ae10e5e2d3861d168a0e5a0e7c1cf02b5187648282f720bd0b661238112828f04340a382d88c3700ac0148c4c8673447c7b181e90672141a30cc277227638bc30bc25d0c2b426c8ac40fd84ee0cdc17380fd065112360b2848d06b63afc5504613809214f2308c5b521e5150625e84bf224a15ca12ac097015a15e42a082eb0e1508860698fd904f237d412a80a904ba09840c2909b04423c92302c033015a3d8c29e82830a2240fc7ef460384e607a480287930b4918061358c5c879b2f9460d8c0f005e1eb413583cc8a0f09cc88f8f6303d240141d9850684df0cac13745fd84f2415a1c4d125043a0e242bb43c582ca058c0a9439182e20f1201cc03907210bae88b82ea82d309b40b440f9809203e2055cfff015517ee254870483e70f040f9415384e6054a1a0c5a7068105a60178168826f099c09b41f382fa07ca22dc4c308b517e62cf80f08bef1aec7ad422380ba014c5f3421f843e3ec411145f5811a0262045c52d011517ce294848a8be316ac5398b53147d17be13b81a48bd7090c70882be879b0f3437145e5805a158e204876c890b16ac22043918486145c2b14335866a2b6a1b9c4850f2503e60f480f91dd90ce61b982050435080e0eb8339091e07b410183908bc32f441438c1684432c6411045938b262f122eec1e904e607dc2bb864d1535176e5dd82671779170612385c08a0f141c7f345c18052256a19ecc7904ce31b20ecc3830b8102ae0d880ab03060cf40ec45d984ee16b22c9cbb7177a2ee42c990a88bab0f042a645c1809e047a0c6c277222e063417545bf84ee16be29285ad803201bc130900304b9169688f8f6302b60ecc7ea459984e6447c7b18fd707e209c41d98e1c8b2f1804301858a855f05cc1574593856e2ee40b78bb68b1f0174612458d832e05048a0418d831a0cdc85940db80923d8c1f882cd01b502d605a8e1e8aff0674369457d8a32147c23480fb20ba40a203cc0d902de0b0403c457b8a3e1464009879103ae175a2aec1ef04b9156e20690a51e6d0ee614182e685f718ac0ad42eb9f6e09dc173833704c200740f681ef052a080c17d82eb077235343278f130aed127624e8ff88aaf14447ce45558a2214f223bc5b90b8e11dc86945538a2e3b8a078c40301e1136e1e084da8aa311640ad454f83123f1a2a6c26b005e05e489b449b84ee4012079c49b01e5152e7b185498cba45621e2c4a901b23e1414584d501ea03dc6ec83050e6a1bdc838430187920f14180411f87f644f408f434b830e077a169c2d30695151e01891388a8b01742a1c59f04d2090c2d945418a82286c6c5454182fe272229fc53f1b1605cc6a8453f82fe18f229ec4851fad14ae20390808a1b1024828412f825e1e7a223c4a30942111c0924509870a05821a8c35102b5141e176829489fb349406e8d5a89f337740fc4127803a049a279c2590f8e056a1bac5f706e91266279849918b113ce0468c9502e23192278c66709db189c0ad440f9a9a007420744df8ee61efa26dc26b0995133614385a11d65132e79090da898f23cc76344bb85820afc6ee800288fb18c423e44ad9f5645e412f44ab8a1a382c14d449d8efa39ba1efca5f07be127434b8685150512761ef8a5f14ce19f4532449b832e3fdc0a082cd03c510a62f5842886eb18941ba8654893334ac0ba8cfc892f09cc2ba44859ec6081632e8204889b19b433382eb0b7639d2124c249090a023469043a984d20ea2198d18d066108d61398234816b3ea405a414985761132093c011029101b60368126892b146c543448f9c0a3152246cb531de90e2e203838a846f08dc792448b8b42259a242c24902ea023467b445b88b605fc0bb8c6088fb05fc3bb447b8b7a172c32a445b98ee35140ba8d92889f31dc6c98d890e26343217ec17302f233da124cc8b18a605c4630407d807e0bf4176824908fa01f47b9444d8c56113c2eb4149889a04960928486827304e403e847d0291116625b8724888b00b401b8033176d10ce51486770d1228aa1b1c363123910ae7948e21205e1a5c4b844299c9e186410e44238896112424f441f8c56054a20ac4091ead0d8e1b1891e87b70f6c067411f823e008a1b1c90f0e92244204dc363013640f44a841e383b62d1c0f14413923e380c48e43f99452285c50843bd877a020215ac03305690d564de89cf137e27321a5c47302110b5e49982d706960d5449843f183d209cc11143eb88c644921efca5f14f229dc33f8a5c87b7375c62d817d192d0f660298435216a1b8405843d7838e13fa1e1c3c313f50f561de905e879b05e47dc43cba202403a1e1ca13076b19e450a43b184d601d204ac175095202521d7c17d1d150eb6381877502010eae1358360875309ac68043a784d209ac65d43a384d209ac6b543a184d2) (q (ReplayFast.packedGroup 6 0x541e8802f01d2024c05690db0dba1b5436c871d0f1e379439586ef05520c242cb80b1016615942b3839f00a2016c02c811f0d7a1ca417584b506d61bcc1988004857302340c4cfa30f5904c628b826d097503d61ee801501ea455c6178131182e06447f481f7011a114c2ab413187ba005407a9157185e0444619826b11d61dec36a8bfd1bca1b9c6148115185240cc0d3805d015a13947df8bfd0312023c75b8467024e17847d58179132103d61ee80150e26100484186db1c123b8c28880ad22ae03d461985170806302c61481018b7e0f1207ac17b08ae0f7400a84a71f06040431785030ae216ac61b4005800a016407a80f7060a04c2151c4a5120615d213fc51101b501e61208078843f0fb4291804d05f209cc0f480db043d079615181fb0506079206dc04901b6019c2cc4147a1920052087c3671e09041e21281cb167903865148a2d1426089c34289fe81bf06a42864015827e005204ec175010710242f44045892210ea00ac5a7008a455c00a808317062abc20382d8810700548ab90b7008a03840418c1b004e2dfc2008247216a1b3436b809d02c63af46a7901d1b4d02760138247216a1b2c36686d7015a0ae46d48da707b239141418d4f1d8e0b9c7b183a0810700548ab90b7008a03845bf84011fca1b5436580831d7a37540b18c1d065a02742a3826502b6300c22c8e00810701148ab801516fe10047f286d5021e03840a090b7012e02b415c808301be41d40a38f5b1095037e01380df05ee14fc04c40df872e38042b883d506b1020e60e914f1806020c8a88c0e802b455c022801505760bd42e985390b2a0a0c49e911f04ca045455a911916b9005613f9157216e01140708b7f080200540b18ebd01be041c7ad40df81be3fd46028d39048e2eaa06fcff51af500565bf840101c2050413f804522ae42dc05682b901be0b6c1868349002a0bf21a4c09708b605fc6088ccd1fea114c6cc8d68802b41f40c990070daa114c2888e451c0217a46088bf71586060c06e8f69180a04240078014861b42dc61291191eb635ea16dc64b208a1ed42b840df96fe100404b80e1051e0b6c17b845b01be0bf62f48c2685ef018c316808108f615c206fd07d0326401c36a86db08a6144470485710c5e188406f8e550c710b6e6128d931b7e09ac2d18f34851f0e5c147830d1c010ae60a081971fee11b46f18f1121823b5c7278f39031e12c424f81eb00920492147c3971c0215c41c68a8a84ff011420182da828f23d4763412f8812309206fce451dce3572050cd7b080a301a022c0e1028202841658045082242948cf8f750a5e11cc06f84b9087612442eb40df8822149400780170282120425090f51ce619940e38e4f0209011609780e122ae38942d38b7f08020d4c06f8b7f0802169c0708e2522ae43440978bbf18d20114640412f8b4e04ba09fc41116fd04be05090b701c2044e1e281078092065435d8e6d0aa102868ab80e11c4a02841a98107177e31a42d38b7f0056467420090b5234e3202083c0a122ae038471283530b4e2dfc8ce840101bf434406f802d216a1b2c5bc834918d5037e5dd812f1781028607085a7216e467404185e31eb5020e35d8b41072d01163318e068087056c0cf80430b4e42dc78c80a10c6609fc0228575039e037c2318e6908961da47a68e3b05ee251c041849e8143056c0cf80430b4e0d5c7008571039e037c2318e69028e028474f40ed9ede31b2070c0ed01c2169c21d919d0802041c1478113020e169c21d840102c603b404685e8820f169c21d8401233a463c083411381da03842d3918f16fe46742008107027e044c147c2d91a2d044e07680e10836044c104828f1b4e0a860bd85e8851f03b42d382d8827f169c8c7919d16fe100408380ed01c20b646d4411381da03842d382d91a9d041e07680e10b4e314464080290cd903b6076816309ca03842d3843b233a100420e8c1b17ca2fd47f286d5231e2efc0179083201e0a5c60e40ed81c203b48ab8be481db03842d380ed22ae2dfc8ce84011836041c7f282a11839041e104919d02de2fd40468c1b0572307a076c0e10b4e455c8c78bbe81c3041c07680e102c6169c21d919d080204fc04b82fd02262de412485e882271b543a686231d8d0386076810701c2058c04685a70c5210ea070c0ed020e014c2d3843b233a10048c7811101c103b614780ed020e169c5bf919d0802044c16c8d228227100401680530b4e3f4c123811307b23e4468242fd8b4e08247b082471d22044c17e8d0c851f03b4083813f805a169c8c78b7f233a314c200866c81db041c1478097005a169c33f8b7f233a100438980ed048e3a440bc844f1b76106c6ac83b907b103b62d38fe5027e1d34076838a8cff169c104843b011a18a620085e8851f041c01680530b4e463c5bf919d08020a3c070c0e1068a322a147c209051e323463084350c510a3e2d3866c827f169c09f4107820e0a3c2d3915716fe46742008be705b7257c7f282650e9a0b6c700428f8b4e455c8c78bb682df107421d41078b4e041c0b1844108760354200816f011a1c4c83e86d51fca04442088c2482df04440b74107851e041a33accd10e250a3e33a85a7216e455c8ce8b7f08021c4c6128ab91fea043c60384971ec60a3c55e8f5a8ceb169c21d84410412100406a808d20fa1b547f284110317) (ReplayFast.packedGroup 6 0xf04759840904ca01d46c18db50936407a03fc00500c2003408780150166420c36c86cf0dba1c740a38053005e0a0c7c8824700e604a4212807f1b0609a488c89591b6a37040478f4d00ea02dc6e6407f80c20014006810f002a02cc84186d90d9e014c01781471f22091c0398129084a05ec74882830daa379404b9001034e03a47de8f17081237146d58d7d00fe023c6cb40e99e9a01c4128824701d2266c278898c81d303a489e90f3031209740ae85ee8167051c01780ad174e2e946e3841b048e357c0e882831ec606346ce83a301661b7436c871d0d9e02dc78b8dcb1e9a36f20e8c247086a051c72583d90dd21024203871d1b6236f47ed919d1afe166c13482a6835716ec2e5833f081d05a61608168831344f4131410f821e018421d84910ab6426408381471f2a12e481a83e71bda3e7c2878e410355043e0c48061021e10ea0e5ceb3050606ae21d8491011e046a026c04d0a3906260308015031210ea00ac005002a44c47b8418987ba00340a3800500a60624141834522323d8c6bf4189821e166c006814700c2001407480ad1f7a06246e585d50812091c6ce863d1d2106261ff8004821f166c0068061000a06ac0e58147015a3ef40c48db9080e175408741cb800a10dc72586e30dae420c00a41ab801a01840028fbd1f220a1c0a380ad1b6206246dc8d77080e04dc087cdab0b7e363a006c061001a12bc762843b0922051c087846b08be06aa087c43d202a36440e381d11da2177c251400d8396075c0a3800503f2385c7aa808d001a37046c18269021d07e60fc81d70986051c00a8db4839701840a3919d21ea42940e5849103f2075c26180151b6a080e23480fb87ce03ec2be41f98cd600120e5c4910f2e3dd487f81cb037a1d2c6d1419b880a066a0e5c79721fe12040e58e9683af0824002841b03f2130c00a81d683f3001420d84c3028e018400a820316a2352c05986dd0daa1c546f28fdf050609bc6aa8f5507ce34fc28881f884df00142618015028e3d8c88c8d3e84070184002841b0986051c00a843b0b363fa43248d4b1aca09ac79a41d7828e00142298469199a355207dc47f0962114200ac1d7001b003400280531bfe1b8c36b802f032217d2006c00500a637fc37186d70166051c03080ad01f60054006907d16d62db4088911f1ec601d41d98205052a106c1768d430a9e1772006c147000a02b40b5808d1f421c3c829864108a633345b68ba9001a3d8a0f6c0530bce37fa00ac00500c2014c6ff86e30dae03ec14384371d8e02cc1348a69002a41f4202808d0dce35a207dce1708d202341f380fb1e86317428f8519002609947dd8f47061e13720ebc00503ae014c6ff86e30dae02341e941d783ae051c07480ad05d5075e00280531bfe1b8c36b80b3050e10dc0eb8d8b143e0e8c4b441d788120052030c0610802170400240b382f21802030c411082e051c2008005005e01840c487131b7a4464123838b086235fc828816b011a0b1c0594189854236c2030c411082e051c2008005005e01846d58f170d960fcc6da841b04123552030c1470802001402981891fa602cc030837b1add062620081911fd2023447840b380c210c47c8801480c3365c12381791d2100560178e4b0bfe1b8c36b874f1d5a41f2002d157000a02cc017801501ea05e40c48147143e302c13583c105820afc36e871d0e2a1cf41af832b00c207920c4c015000a051c20b8fbd186d05a60b48e81000503d60a38c16802b0014059801501ea0624067818b882e3ef20c4c005005e05e4135809f0daa37943d684171f7a30aa07ac28701e9046e20b811a81eb005421b8005016603d46088a1f00ba1684600826916e2410a08dc48d1d7e11bc1f340f58b42175200ac00508163ef47ed80b3233a166c00a8c0d0e0e033c14385ea802b0a1c8ce859b000a102c7ed80b30baa2dc45c08c00800b02cc00280e9002a303c6108287079a3d348ce8c230b361752059c0f505060014059801518420d0c07480ad05d602345fa80d9214e0a5c60e90831a921b546018de104dd03d613b8005016600546108343005e097c7b182e70656300c0468bf504d2027c06c82870daa429c6f0829705163072059d0bb01ea051c50f80b3082e046c55c8c2f1e56301c21b828704d2167c049858f2085046e20b83e7028e03a4056817b21061b546f28fb705d6023c0498ebf050637ac0c540f5828e287c20b80b301d202b405840b3958e352455540b19f6e09dc230808f01623e7c8148ffd03de1852058c27708de190c0eb820303da259416e40939e8615ec1f3408f84ee097424782c480b723dc2018302801b152424a4005801a00141ee8015015a00467b182730a9216b447d400d800a03d48ab83dd002a03a4056805b0236436c36e86d5223e09cc006873d1bca0cac2838c11016600440bc81a7011e309477191330a221314615408f8222023c0c5405b84d60994002915701ea0f7400a80e9015a07a47b1893d200a197414a82ff05da0034608818902d60cc47e385dc801b447c195915701ea445c046818920fa2fdc36a8de103160a2c5538c24800b455c07a8005001a046c02ccd49180900361ee801501d202b413582691802301417582b8800b0f740748097009e0054056919d082243cc2cd800504ca09ac13485ad18020bac08f4005894a0034143843707ba))) (q (q (ReplayFast.packedGroup 6 0x2b4031806119e23d8c2a4865d052a08e447d88ed19ed018e7b886e30dae3b1c1358579000a02b41d48f630a0e152400788fb11da3432030cf710dc61b5c83e816b0af202b407e404b808a00847b886e30dae00742bc8005015a018403a804b00c6453c03283731a79019683e816b01f9012e0028045003a00847b886e30dae018403a8579015a01947bc804b1aa62e3c5c684c3031901960028045003a00847b886e30dae018403a8579015a018e1758cfa80c309ac62e90db02fe012c67d8d291c2e346a025cf791aa642546d7401d808a009c010801d009601d47b88de7201d012e0108045003a012c87586e30dae009c49b814f000a018480780631eaa342c0f68265223e2dd420f918680c7011487586e30dae009c002801d0042012c49b8061201e053c0568063038a342a031c0051ef20ea44b44061804e403c6c58f791a1d012e87586e30dae1d3c0138937029e15e4763907d04ca09a40b5817300960d3c6b58049223e181420f840521e604ba025c26904ca0014056804b00c215dc3208153031e3402030c5110ad22ce41f2404b8ae614444e2832e803b008402286c5008a009c80e814f004215e40028097015a012c7b886e50d9e00740308d1920fa453c6838f630a92197414a823911f63c5c1244061800a287c84b8d06803b00840228027203a012c7b886e50d9e1b8c3a785791ef2007403090971ae901860a081951ef20b3c35d861f002e080478b88fb1b4d00760a080451d8e01841328b29059e114c00e831f0149018602280210af202b40368027229e02843b6404b808a014c002819d00963d540d186531fd209f47e484e108a6117c2598577224a42ac591404b833a01140108f0f004e00143b69097217610246814045804215e40568045009601940308c271e9a30d414385a109b601b403a4061808a018c032804b006600842bc8061180a35240104061815a01247b1911f03d20ecc10282950f2608e4608821100c22fda031c04b004215e4056806300a216b4132908921b5018e05680210af2019403690f3082210ec2cd913d0706050402588fb07f611fc031818904ba18ac8d082650982436c0c186dd03ba1c741df906280c7456429b80631e3101b68798411227a0e0c0ca85d901fa09dc47d8f190a6e0972032c04b008a00842bc8005015a2f9c2088f4d17de10ec2cd8287099a136c5f08be31ec6447c2ec833322b223ea025c045004200140258be517ce00144d28d4917c1012e02280210af202b47bc8c1f183610447a68c23070644f41438c1d0a06352424e8c0317ea012413985ad0421011602e802100961b943ae88f7008a307c02586e50eba1ba43c78021050e01741f784370af214b42cf83f70916162c61184e70be1012e3d68020808b00840028f79143e15145f04021804201fc0a38053008a01940368db1174a371c0418d9d013a09ac763804b1fba35fa04ec4351abe0b940d48e88810702b40418d5f0352131c13483731afd020e5d38ba5015a0632036c07f028e00840228065015a42540368603038901b603f8147004201147888065800a34bc6958d1d000a2cdc59986d100ca09a41358d091a2606440d98cfd1f8e06a40b58e8880cb00140138ec7098e1b640d4875119fa414c22983e1080a1b9c6924045804201fc0a38005008a34bc68e8005004e24dc67e8b35001602b41758d1302fe09ac7c68361080a34cc7a68d24809703740c18141215e0b3416a831100c6012402986d50db23794367875120023be40d384011c5207742128635079e10ec5ac81eb0d5e4044223404580fe012c21a80650042051c05680831e9a01146aa809d1b72060c6bb84ab01fa363a022c0831e9a01fc0258027094e01940a380451aca140c23e8d4b2232333469f845316510116041807f0096051c20884c3227a01140d384c704ca43cc0af8260808b10440c18045028203748528f4d1c5201b48c881dd097e03ac7438109001e114c23988fb0c2214c428583011f0e15dc1328420810701fc02980650042051c00280831b56356c27e80b31fba35f2059c141015a01241678f691b2e114c0bf85551f39020e03f804b086a019401081470106027420280490c0902766aa83111f22363c13587a48107014c0418d77011f101c7e9408380a6020c7ee8d3e8107101400580ad22322d9c0c18f8d02fe03f46b7404b804201fc0a380531b6a012c03281471ac60374041817f00ea0504167408380fe051c01080831b69019603f8147004e014c0328021013a36d2025cfdd1b05008603f8147004e014c0028021009601947bc8d2e809701fc0a38f79004200146978b331a56105c8758f5508d21b946848f4307ce1b3c2be87911e0a3492010c005009600847bc8e171a55012e7bc8cfc804300147bc8d2f082e10ec01086e30dae453c7ed8d088043001420b8b37166640047ef81a7050606ac010804d1a26012c25585ab1a6501fe0a38c3300fe00145f69095158e2b14056808f031a03d2047c00517da42546178f79184200cc0bf826b01320d8436c8c370ea23d34614811505063d8c3cf8c0a80ff00145f68f79184200cc6198bfd126e30bc78880f500c30abc1e54015a0560fea006c5ab1efd001600280ad00c2051c006810f002a02cc0bd90830dba1b5438e8de500fe37ac7ef8dc11f7a10ec89e82471b9a166c74891350556) (ReplayFast.packedGroup 6 0x2600291571e9a434450f8dff0dca1d741a9859f0106176c2d9400383f6000c004851108ea03da041c00512d23dec63b826718d501be00985030cb219c42729157010601bc0028bbd18ea25a41238a1f04ca09442568a148107001403785e5177901be2d085030cb2129c21b80050c621a6c3df87bd0ee6379439684d3075e133c7b88e6f09de05ac5db8453177211e40a09013093d01962d5803584ee4592012c5ab1ec6447c13984970cba1314325863f1e4a00040128064802700145748ae7015a455c5e3806f190e3de420b8a1f18b231c40098035193a04dc2038c7d191e01fe0588092806b455c5e38f4d080e323a009c00522ae2f1c0378c87143e31c41208f790c3631640108c99086a014c703905107b21b340d482830e221ce463282e718fa00d40be82c104ce07cc0098003193a098c28885ab065608cc2b8406f800a455c5e3806f18e23334123845718b201242048053015a15541a3406f800a455c0608bc680bb016c5db40598a061272026c625066e195201bc55d0bad00a620283e2804300840a39157005211c433080d30802017401b802d009a1db471280c11f363422026c4710802034c02e83ff006f013422b80371f6a1d343a98de10de23824037805917f901be7da874d0eb2018c4e88bf680c73ed43a98e090de21d346f0803708ae01662328390809b38941118bed17ce10bc7cd8be08053013401085e500510136010802900a6051c00280ad0812091c66680c1068e115c63885110c263162014d157000a051c0108029177601340028bc7015a43445e0805b008a2eda026c147015a10440804029800a051c8ab8bc70b3e0a1c01080ad03e217e428b824304a22f0420884811eea005428589ef143245647de81bd09f500860a38005004246547bc84171e1a4264238859b0922156c868816300522edc5e0865f1772036421884a902e237fc0aa86e30dca069c37f875d05160cac50f8fbd06a616cc296826507ee2cfc12f40298042105c78684910ab64264083802903e23c3424884171ef2051c0568f95206a046c05883e68053008420b84711e1a12442ad9099020e3e547868491082e3de40a380050972013463882470c36409c6354021800a016432d8c51000a455c5df8029028e321c056896916b600842e0405d830a424c10a4059800a051c02c8e25190d01668ab8147000a02b47128bbf1ee21b943ae804518d225a47bd8feb0043099464084010b5d00762088f7480170dbc0b29124800b01740569157003a002c2bc8005008a044402c8f790042009c7b890970dc641846ba405d815a455c00e800b0af20014022816300b23de401090971a6d001600280598042009c2b1800a800b455c00e8021004e002c002909711da091c4ad84010876124402c855b143e341202cd157003a002c0108f710dc61b5c01381110105008600291570042002c02c822317ce150c8168be1143e2f9202cc0050042455c00e8a9d001610442ad81b5022214945f28bdf17d20144844907e8043455c00e800b0af202740109157003a002c2bc80ad008a455c005805900ba002c4e887610dd637fa010cf7922ae00740058579015a35240228c028017051c0059157003a00145f68ebd185e3de461080331f122ff480e86db1c1212a4196814100423ef461b8063185212042928f75209a12842218017001e01bc22984731c9e39d47ce84d50a0a189c28b86311801018e8ab800b003a00145f68ebd185e3de461080331f122ff480e86d90ea202b43cf8045181500868ab800b003a00145f68ebd185e3de461080331f122ff480e86d90ea20cb40568401200e249428886131815002e005805322ae00740028021166634742ad8a1f1a4a023c6844021a2ae007401380ad1ef23af47c48db11aaa091c0ba84a9203a3a4436d8401080e38247de8dab1b721494826845309aa17643188d8e8017018c8ab801d036a0014029807f004e002c05086d1166a33f4010901c8143455c00e809d8822149400780171eea12040a0904d094211cc7a690f51c9e39d4082874b07ad01fe20881111a560b8c8264063a2ae007400280631a4a066c695809d02c633f2031c06300fe455c00e80ad1bf2029404e8f89014102968ab801d015a01146bf40a1808a34fa04ec175071501fe8ab801d1b7a3e2420482471756356a031d1571d7a0072030c03f00ca14f47b1911f0a42146c32e829505fe05240ad404ba24a3c52022c3730789008636b8409004e014c00286cd0dc6402200ec01d008a009c0108579015a3dc437186d7009601840318f7901ba3b1c04c914f04d605ac07e807f1acd018e0108045003a012c0308f710dc61b5c013800500c6020c0c890e71a15020e12a809880c70084022801d0096018450f8e170af20014056909712d22c7458d818d07510186002806119ea287c84b8cf080c33dc437186d7015a3de40308f111a8609ac4b44061804e15e404c914f0a7e0dcc69b404b8042011400e804b00c2018c7b886e30dae3b1c132907d02d61ba43c78579015a23b404180fd074216b47a688fb0be61c1a041c0dd00ff0124032cf6303d2197401182390529018e02280211ee21b8c36b8ec704d609948a7801d00c634d4476911f1a8a107c87940638042011400e80611ee21b8c36b914f0af202b4476837300da34e2030cf710dc61b5c8a78579000a)) (q (ReplayFast.packedGroup 6 0x32aa09ac003188904be0018cea8243000c677411f8006339a08ec0031991046e0018cc6822f000c66d411580063362087c00317a504160018cde8203000c5ec40fd8006335a07cc00319c903de0018cec81eb000c66940f18006338a077c003179503b60018c3c81d3000c66140e780063312070c0031979037e0018cbe81bb000c5ee40d780063352068c003198103260018a968187000c58640c180062c4205ac003160d02b60018b088157000c56640a980062c3a047c649222502260b285fc810b05340f081db07920692041c017001e041203ecc4f16520fac06d4053a2ae014a02ec003078202dc154824305063d8c65f40538b3e002200fc0cd01550026004805d000601f46038bd700a62f0c018815b019a007c13b8c1301060a0c05f80bd23420064131408380062f5c0668abb0552153438c8be90dae02ac8078bf880fb000c55c8abb17ae02d47b1821f17860a0c2658c1c80bb000c5eb80090af20174609807d04fa03340728c31223e0edc4978685125101f60048003180e01746098bd704ee033400f405d80062f5c1e080e51861014e0638279003f090c4864009800615e4004915717ae007c603826904ce2f0c7e88c12803f000c5eb8ab915760efc1328edf178609ac0418c1304e2447c0328151076e30c40668ae5064a10aa004c00304ca15e4004801f01a2310c1358269199632fc88b861905f20dcc0f38cb519ba3354654851102da306200fc05304d2017c13280cb0192007c02e803f010a045c0f4911f01f2056c011815f01cd017606481a700be032c81282651f762d8c1d1841904e235d409a815b1a0e12941038d3b011a14cc7be401f9dba0a0c02f80cb204a0324029826904ca08fc11782ab127a1c640ad86ff00ba0e8c1278ffb00ca0c9400f842b1b0101760ad84a51dba08bc06481a7007e092c0f4911f18960484195815f01ae05645a7405384ca030c02f8add15be106406580c91dba4094029822f02b60174491811d189501766418637067a093c7fd8065064a253c4a58c970ad2007c04d405380be099406180cb204a2b7c20c8c831dba032456e80531222246c2d58c9700ba18dc48b815b0ad2117400f841280bb00fc03e829f0109014e02f857901a2032c76e8add15be40941218c6d007e02140448c8b16a614b409c894c80130994004805d055608fc029808380062f5c55c8abb04d609a46098c07222e1e4c10f911f17f22fa40ad8c1d0656036404684a50a66055a02ec26500ba014e0298bc280bb000c38c86d717ae2ae455d826504d609a46098c0704e2087c0a88c1d20fa05ac06686d280a7000c5eb8edf018e3cac12880a91bea24440ad828104c100260018bd704ca0a0c7b1825d180e006413480bd018e2f0a002cf5508d2105c48383e709460c6437c400380ba07c411080830006064485d8aa722ae051c02e81f1000a0d4c0048bc718ca3264643802b086a037a004c083000601740f891571e2242ec0278191028e00140568009177e167c0788bc10822176408f4009850e455c02e81f104a200141a980830006194c7f48aa7028e3fac7b884010dd210ec7de871d0b36002427882ab01c20efc34883c28007020c8ab814700ba07c40018005015a2b7464a8adf1786014c0158feb1ee2100437286cf01da0e3c6418f7900fd020e8ab814700ba07c400180050106325419e89691785020e047805d03e202b40c79157028e00140418c7d178e316463280ef0c99020e047814700ba07c414380c11fd63dc420086e50eba25a40418265227a03fc87940c1a2ae01740f88005011e02b40c781110b25023e02e81f1015a063c8ab8147000a385c38786491ea20d4c128808f01822ef45df8bb704ce145c16089e50ade27ca060c05d03e23dc4372875d0dce020a047c00518fa2f1c62c8c87193a099c160840903f90176047805c81672ea415891250aed02962e585b0811f3e6c04740a188224292047c003000a287c0478c83028e000c0028c950bca455c5e1409d8a3606ca049c2731c66447c0f48306811f051c05682731c66447c49e83b30a96081414a849505fe0bb42ee8521030101be139893d1c66447c1d9829505fe081417685dd1f8e07a413d8497212a000419c405d8442000c0028c6d015a0174788818e80bb00148ab8bbb0c3600140a38c71000631b456a82470eda409c2f2840118d631a410c801b08fe15f202cc52d184d000e32d8002804319642818a148027137c34d4003828e004c8ab80030802105c02c4003800a000c0109157178a0014001802100263dc4372875d0dc61ce45718ae1015a17947bd8c85191a3de450f8f4d18ae31bc64d81f300fe01d202cc411000a31fc5e085e51901000e037808f143e455c0018013015a3d8c2a58373222e197414a823911f600148688059177e01745e04059850e00142f28c8900b2317a047c00300ca455c00184e5002600140478009800a02b45768aeb179231cc0048feb19123d7c2008f7900fe3242047c6590a0601ee1288353142a11347308ab71422284c34589fa80df0194001c06f0026000c8ab8009000a455c7a690d11bfe1b943ae85e513a22f02004c0050bca2f22001d15700de004c26180050012033c5e48c891ee23de420b8a1f0dc6316c1ed861b18e601ec38882c10482099c0014009a2ae004c0028f4d001232045df89571ee1) (ReplayFast.packedGroup 6 0x29fa044c0892192087a044c4c302a600a40c182af0cb606b40af84ab01ba16ac128859f048626847bc81a480c3196c030817d082e3de450f80ef02be09a4546832b04ee098405882c48053022427291a3043e3c342d580dd09e2287c85d825102be00a40c240898b4e3e540448f8b02a502262d390b701123e2c06481850ca6427a044c4e509860cb478c8089021a41d406e410d8682057c01885a70a0609dc15140898b4e03340728293087e0432009c0131f16043a009c0130b4e3082009c10f03a20d0c0098bbf018e070c0b180888387043c0098bbf018e07441a18205042e043c0098bbf2286300c60f81c300a615e42d58251184608362788028840b043c00983f5177d004e2cf809703a20d0c0e180530af2043c5588aaf019a039421e8c23040a307c14d85030cb2004a102c0e5019a07040b281bb164a412c22086ed1f9e0a3400b800f003206fc27d813b010a3c94130848903c228dc08541d1821e033460781c300a615e432d81d1183e11042d58c2309e207ee2818f1c83a3043c10681c103862ac455781bb164a1bb411580848387070c5df8327021d070e0e1810f02b6044425a81d1181e169415780e5183e15e461184f10cb2303c61183c11806043c12882431402269c0e981d509060f3c18a84d7032e25ec4fa8e43141907460888c1f02b612c4259857915622abc13b806503ee12b461191250cb2300c128824313d9070e5588aaf04d209ac6018d95181d06fe32883b7037d055e2968a7482a7196c0ab406f88d215f41f3404d8cd2070c0a9402984860082005c403040900262018ff5006605bc00585a7005214b45ad815f0b563d8c2a5827301ba197414a800903061a5413583c1145d00262018ff50066169c0148b5b02be166c2a5849504e605f4627837301de0da40048653016500a62018ff5012e087c07482471baa3f0c01486cd04d6144436b81ed20fa445c0fb83730931002e201816f001601bc2618713009a07442018ff503f6057c102c2471f861b0c01441fb87de42dc24b82731eb6192c30e857283a3100c7fa821f018203a409b8247005214442fb404d88063fd4019857916b605f40af80ef009214f40f48373223e125c01282731cbe1484026406f88063fd401981d10af22d6c0af806f0309074600584031fea0fbc1ee816f03a241f486d816b04ca07ec102820301d10816101806f023d080e82283971c0107ee135826502e206ac11181ed1f8e38020e8c4031fea1b6436787511baa0cbc0af85110615002e2018ff503a2057c00581110309002e0be816f0e2603bc0a082cb00160f120e8c4e508063fd412380571baa23b47e18029215a1b34132826b0a22114c36b907d02d640540e8907f03f61c4c6d2822c83f7023400181fb165206f20e8ce01023d05be24881731e1a05bc8ce8203019208140cd8247005a37dc366865b02c61b5c00081d1203a0444056420389223e2a0b7c49102dd05ce2488f0d22ae080c15d820f019208142048ff5223e05ca101c203057a0aec7f08491231e0002107cfc1040712447c582f305ea0a5405485cf0cde1244174915701921724129859f048e289c50e858713e1079e476800083b3455c0c7407f881a3f6c03f4081877602020d4ca01145a1a4450a4159a0aa19bc0a9c3bb017d051e0298c2e826b408c7bd410d8a721582021ce23008503b67a6811c815f280433b89fe815744f430b83fc8053015c1a340018052056405780ab02a603b42d381e904e6447c0ad84971c0215041688001043503b60308147005205642d380ed042a02bc0558153026a09cc88f815b1eb6059c700854106560b441bc864f0a22084c28d912503ce052422486fd021a088209ac5a70aea083c2b8406180520564076833b015d00a60578579035202bc50f814700c2055c01680ed042a015c7bd805b0eb608843a78049005214442bc853d015d0186057857900c103b68ab8157015e03b409a81a9802206a20aac54b04e616b41fe413581da05642cf8247015e3d540a384091ef614b43af86c120b2024a076c0af027e06a48ab81571eaa051c0168f170d961d64076852911fa10b4088813481db02bc2d38153041202ac24a82c3046902be076915702ae02bc0a3841702aa06a47af8b7f02b102be0aa81a901da455c057815682ab04fc0ac915702ae03b4101814703b2085428b8245081200ac7a681550b3a1e2c29484111eea04d412884f10041076609f80ed0406051c28b915702ae0914204841108760944501856b0dce16b40ec42038472102c0558202847308548ab80ab0ab63d3409a81550a0608e40ac865900f508e62058b7e84673c5c07a40638806018a001c003073508be00183a6845b000c116422380062bf2110c0031871087e0018bda8433000c65a42158006310a108c003161508160018afe8403000c65641fd800632a20fdc003193d07e60018ca283e7000c67041ed8006333a0f5c0031965079e0018c3a83bb000c65b41d780062f320e8c00315e506f60018cae8357000c66541a9800631020d1c003194d066e0018b02831f000c5ea418d800633720c4c003160906160018bd68307000c5e8417d80062a620b9c00315f105c60018cba82bf000c5e7415d800632820acc003188d055e0018bb482ab000c624415380062b3a0a7c00319d1051e0018c3e8273000c65241378006)))) (q (q (q (ReplayFast.packedGroup 6 0x1c01b810f000e04341368343000a004c28b813d028e1924089870f056e04c4112413d8a2e09b438d813188063d340c741138c92052c5be410f800e00dc00380dd021a07c412882430006001408080b1002612ac098814701de065c10484f1055e269a086c65b0002001e00380050025001e0f8865b021a01cc1a98267178e001c8868bc0800f167c28b852d0806157c3c487870e221d6400381fe821b07c403982510f92021449280330eae051c36f90c282170334002801300e605ac196817f03621e9c1948c170bf23042019c0e50192000c2788269000a004c887822908020354157808d0066305c7888bec806709a4019809107a2090c28b892513da1e2c3a885810b0a109c0ad40d5a21e1004086408584d2001400980730216043c0a380d50109043e1968224810b0394042856d000a004c134810b019a138c22982b51bbe09dc15b410d800a0894009410b819a06c471b80bf002e09640b080d582d6089203bc085087201cc0858005002615b413282af044a01dc132800500260abc11280d504e6057a06ac265000a004c01982af013e1b543ac82b508a60894001807301aa0d840868b7d028d0436139826517e22f8474281a7221a02ec7158c0482170014009800304ca196c10f8bc7186630dc887840104ee305c1b0814704120abc00280130cb62f1c132822504e6302a06ac273181103262d1859f186d0216002919d00263e2c0c7800902a501de1398c0c80e700dc022c0cd208100de0a985a7000a46740098009031d007632c8156802b194c2428003221e06742788fe90023124c1aa4003810a00dc064865b0002000c0838027048e011407a81b508223d342928481003a07ac5bf811700a200542548175203a16f436c86db0d9e38240398129233e12842218453044e39d482784d50e960042022c0850cb600040648003020e009c01b8dd50d9a058c36b901d03d5000e042865b0002000c5bf84011fea169c85b915701aa00248ce81a302260382001c0850cb600048ab8003006e03540778f89065a41f436d8e090db21d440eb84a90066050400481d908223d34240801d209a0374250844308a611cc1138e7507c2134426a8f9d0e961564008c62f0cee06a2001d15701aa021432d8001006600dc00181371f12077483f86d90d9e091c204800900ee042c0f9400381aa021432d800111da10247fa8003034600440ae4003810a196c00084091fea091c01980371f12000c83e86d90d9e1d4403b80450217014477540038cb600040ba800306e606f2022c0850cb6000487688ed008a038206ac037010a196c000810b01aa0da43898553080210240ec8b7f02aa057a085c037010a196c000813d0879041e8ab810e819302140648f6d000103268ca8085000a432406488ed01ef3f0c135826903da0be407440c9a19202140b79099143e3c3420b855b020e03842cd81ca815b1cbc68a405d84d63e9a01bc05d006e12bc84790491f7a12140e38f0880bb00dc042865b0002032402e826b006a06aa02ec085006e196c00080ad01ae017412384f71e9a0632064c5ab006d02b60429195030a009c01b8fbd00ca102c0d58163031a0ddc10c403782220594064808506b6058c10c803700bb061402980d52082047a01bcf6301be090c0a785a30cb600041348031018602b4038825100ba06ac13b8701006e27a44f3864f0b4e15dc4f586690bda28d202ec5a30cb600048078e0f00b90326042828302ca044405680c3029e056c25b80c9023e014c2d080711a8e03dc06f83c504e607a41c440f78cb63acc00040c9810a196c000904101aa06145cd865b0002030c056826504d2380489280de810b0434066904b0032003c00b81bb167a2c940e080c901ee06fc280816f0dda0534042810b0c4e03fc82383b704c1042e0dd80cd03822c940b78b3d0dda0a34086904b001e005c06480f7037e14040a6808503c228dc08580cd164a03dc0dd8f8b221e122427d410d819a412c0078df281ef05bc0dd8b3d019a2c941e380f707763ecc27f40f7819a06ec59e8fcf047903260668b30816303740808659043d010e07b80431936031c0478d85016230d433090991b8636dc7ac8dcd018b3f640624043811e36140588c3501ee09a40668043213236dc20482248087010c69880f702f602341148dc8811f03dc04791431935023e5d78bad011e372404bcd950b49023e04b80c91b9a02c461a808f016230d40218d31134a35b46db40c9816230d407b82911e8a1cec7678eb5227e326c7e184f31b8502c677780f6808703246e180f7175e2eb47bc8db7173e30d402b80b1018e06848a180431b0a10bc6e640b19ef236dc5d68baf01ee2e7c61a80c91936370c00580b08193443407b40b1811e3732057c15501cd023e6e188ed1935022605786910d0a28b2030cdbb11da324a002d1a3000a04041058089030a001408081d70952432403081d702a605f4064818304d606b40af8e9304861b7438e808f016e0372047cebf0b563ef42b8840b0c8e1232044c00502220402002d0c9234600147ca84b5030a139410f8417143e3ef40af8251041a0372002d1a3000900a67fe8180800b02240c281530052060c135817d0192139420b8f79143e11a4002806f16fe03bc0af825107ce3d0c2e685d10962087c12182c1011e1e44333853509ba279406e818f0ada) (ReplayFast.packedGroup 6 0x458c08d4027801a001409c865b0002016408a88ed01ea012c13580270235012e08a88ed01ea012c62e4059811a05e40c8811a809704542cf82470dba1c7415680271e9a046c1e08116807301c40834037a2ae001201ac59f01220f44763841508123cb470986d50db2145428990b9073a0a1411886cf08aa3d042db812d025500368ab800d0067196c0048000801b196c000800d04ca09a413580330312066c0708d95023900ce8ce84110b4e00c62d680aa801b455c0068005233a10447a6859b0b4e00c4013865b00023b1c36c8751082a43b4288809302e100c632d80011d8e1b643a8803121da02ba018c65b1e6a0002006c0050cb6000476386dd0e3a1024123841521721444229800d1fd203c405b811c804b00940bd817f03f100960fe817903550086029811e803700940328005002a196c000801b004a0e542728277095a0084013c277004d008601088ed01e1009e20885d901550096002865b0002009c00a8031004a00cc0b88245006a046c6d09027023900d67ac80ec8067001400a865b000200c4012802702fe00cc117809f0daa1d647bd8f4d01ea02b40704033831600c2012c031000a196c0008015006a088c01240318cb6000400a80050062033c01980e7006b09cc719828300b900ce12290c304da1b7436a86d90e2a1d6437787511ef643b4078811708163de40b48200806300c400d801509ca00142788251004100c600d8015000a139413981e9095a4014010c2470041006e32d8001002a0014019803100063d3420880430b3a055487984f100360944252914f04d21b54796808507820b82019c0050cb6000447680148063000c082401b8006034200ac0130cb60002009c015022a004c09080c10152001400d811f006204dc01981ed03223fa4161808d08a602747ce851701d100ce09b8003025e009c13583c102f20e1c36e871d0e2a1cf4019832b06ca18bc3878b6f03b900ce88f80e904820b040f2403180063c4484a85a50389006e00a811500260484001812f094e140c1d58a9503da04dc004806d03e500560098121000604bc05480051ef2105c09b80150b36287c07b80e903e6006c123825104d211fc278806f023e129c2818f2d076a383200ad19d01ee07ca009c5ab00263c3408a40139e9a00240f9401183620d2a003c0cd1d3602f405d83c9073100160398005000e057c0be8011004a0372008c005043e00440c180030202001c0af81530ce219641398f63223e12b41d9829504d60f0434a8a30800b0044001800700e6033407284f102de3e2c8868645002a00146048ac100ea30cc61a805904d60f040f48273223e056c07f8a2f067e12f471b8e1b00950016008807301ca000c278910d019a3e2c88784010c8a0054002801302de00c40a3803300e6039400184f1221a03347c5910f0802191400a80050026004411480f3056e09ac37a851102de001c2d28ffd15563ce403b85768067001c2d28c00806300c428183ab1822007460b4031800e303456580cf0e0e05fc0a186f504fe2fba00ac0110006001c32d8bc717922f145dd8bc10cb214b453a85030b4a051a008c003002a00cc5f58195000e302455f8ac102023654616803100e613c4047865b178a3e2c88786bb06222ca42b4832d002100ce00a8003000e302455f8ac1000a04046ca8c2d00e630cc009910d184e016c03180511c6e2fea00ac3430cb600c4019803722c212c42598073006a3f240d99125152605f45658aa5019a00540b68f11153d00d60198073068600dc0ce8031000e196c0af8bbb15562aa46068bf1019a00540b68be104ee09c40a88ae502662c02019c0310006001c0198c0d180e01cc28184f118161964605815f019a3e2c8868c050c8a055a019c073006a18bc01880050026000c32d81471cc200e42818033019a3e2c2b4910f221a1aec2008645088a1f8c5d184570cb2055c5f34039806203740a38035007215a47c54039806203740668acb1592196c5e480350c8609f40028013000610a488b80db1ec6447c2b9815b1e323d245ff832d17de41dc1bc837108ae06bc53889b6806b09f42bb827d00620014009865b0a22146c29084970922169c0a38033019a056c01a8a930b6a2ee488f827102a20cac0a48ae50dfa0bbc6fd8bb6806b00c424b85a7000600140098147006613c40ad80cd0922144413e91171ec6447c627827102a20cac26085c715ca0f241648393032a00d45ff86fd17dd00d619680cd094e00140098503075a3c745f6403382a603742819117223e0dcc0eb832d065617ec0774031800e16ac32580e5168a057a003c03101ca00c42d58007006a060a018c0030cb600c45e4803317862f142818073178e19640f8807a8063001c0f880310af200e40c1800301620944134824304ee12b44f6408584d202441218eb3103a27b42c185890e5500e6018803300a6042c13480d4806300c4019826900e6087c0a3810b013e1b643a8821f000a033400985171dc20cba019c1f10006021403982510066054c134824300ca09dc25680b113d900ce0f8808522c209440398fe908a612cc32980050026000c32d80cd01ca443c0ac80c9092610040198bc7178a0d4c5e480390cb228b434483f88067443c20081f104a201cc0194085800e07c432d8183177a01cc887840104a200ce0428032806f08a40c88182800f)) (q (ReplayFast.packedGroup 6 0xc5c01c401f806e196c013809d0b3601bc00180af003602fc2048713003e00ec0c9907d0066114c36c804300ea1b3c0638dd51a4500ee0378037081202742cd865b004e007c7fa8247007601441a390ad0a22114c264895d122a15b411d8021062e41b201dc175017e01bc820803702de027c01d88ed09322d540648d4a8077116c1248d3901a201f2019c06f006e102404e859b0cb6009c00f87131fea02fc123900720fa144436c80e30d9e3ae4028806b013e069c04a8d3919ee1aec6a2401f848e05fc1358103003e384a014c08b1c4a01bc02f8061007601ac025805d04ae0d42013c009006d00961538eb9003f0a0c0288064801b05ac8b582368013000c004859f081201bc2bc80c1015e02fc0198045004e00a402b801f0082183c288804f003a014c006805b004a315a027cf5900ae15e464b8c7300b6009401a401d8a5a091c32c801d1442298c18e8020805301bc2bc80c1015e323464881fb1915009e123806f0af203040ad80af004601a4019816f018a12c401380b9191a3244629808f027602ec32c82ef0b4a31dc2438c6b047600a2013c247081201047ac852d0a2207dc2d2823b18e6009c63740299d760b0416f89f4804701dc02c806c8013002403f8c95017e0114062806f00662ba40b7815b096201a4014805900ba020405d813b1fe2121c2d28fd51d76013c866826300f6008a014c06f00d202740b7815b096212cc104806b00da003c00c806700ee00e409280bb027616c475d856b005101fe03f813f081202b203fc07f080a01bc82080ad805a32640578c9d0a06129c574816f015a115c62c800118ca032463e863102ee2dec2888517017a31c2064c06f00d205bc069822b011d02b60378069015e327428184a715d205bc3f1908b0c6205ac63e80d3015901fe0379041191d01a6034807f00c901c604080c9011d008601080dc803b1964296801d0d2e2a02030c05f00c20192027c071009d03760388252810f01c41264005810e001206dc41d000901ce0a28004807700ec002403d807a0012030c073000900fe01f800480bf017c002400782de001a029c06100a5035e2cf801e809b013427840a583de029206ac0671381021e02f808681a701dc38040d181422d22053c0a116bd012e02580a6818b027403780c4819b01140508b84819701145ca40c980ee01b2060c4ed018101360b2804c818f05040ca8ecd05a6042449f837f06a903166ef858d1bc5030e86f917900d9009602483f1223e09cc1ba8576803f091c0124001803e0002008c011000103060ac8000809b013400040bfa21a0002003c007000101f603e8000817b036c00040bb8afe000205cc335000102de1038000816b3b7c00040b1818a0002057c0e5000102b636980008157120c00040a99f9e000204fce37000102767c5800081272e7400040919d520002047cae50001022e1fa80008113443c00040858f4e0002040cea5000101a6034800080cf019c000407f8512000203dc0b9000101de146800080e7032c000405f80be0002037c0cd000101b605f800080d702ec0004065817a0002031c1b1000101760db800080b306e4000404b818e0002023c06b000101168d180008083091c82d8f7a80731bb400040359a66349c4768c5a806700045a989950a7500c612383a4804f1964510402581163dea010c00100d219ca00dc001077a020405f40159e460002009c3710a1100366468c85193210bc637400b800212442bf4009808a000600680270b4e467400180150cb600042d3801300163de45bf8401083a00240a0828e802b04fc0058f7922ae006a009c00b1ef2004c7a680151c5a006e00280f50cb600047e1800304ca09ac101811a802b0034716801a8027003401380130b523d347168009a16e2dfc200865b000205bc0048ff51eb60382009c0370016004c0cf800080270034038801b005a10242d4864b1b9e367a006c013001a002c7fb819708da43047274013801a002c0cb8ed709620504001846d093e128c2088127090e2cbc091804914f5003601b865b00163de406b80710002003403880010026002c7bc80d7081210447fa815501bd004e0058f7901ae2dfc208800d80120632005c003002600540068021001603f409c80f5094e009401885a70cb6000401780990db21b6c3678e090066045c281847d1dce046c31783970ae100ce32d80011c5a3754002403182f6034c0004025a0820052005c037001a196c0008021002a19d400581a2801b0034010c13f00290036009800d01ae06348ab8032802b004c0068015004e07f4010811f0cb6000401288ed0319009606b8021023e196c00080b50422104401a826500610056006802701f1004e006801301f243240134013802a004c864801b00e201040ec4013802a05cc00680c3031a102c8ce866122ae4264000813f002626947a6814f04a23cac32c84f100fe00c450a80250ada02240ea89a6802b432400a4027a2ae006a00ac00d22ae001400d8015143e3d7c06f400d801a4324013800d082e11a47aa816f007203ec0704039801a105c23483e70a22011c0008e170072068c04690bb0a8e13e408e4039801a105c234816f01f5009e006802707d2011c0f38004804f455c00a400d801a00e400681390cb6000402c802f000a009c2d38b7f0096317436c86cf082208ca025c26504d6) (ReplayFast.packedGroup 5 0x2642008c0630026004200cc009003e000c13280451cd202740b385691caa073c32d809f20da212a002c6710032009433d8027003219c40558a37003605040028035032a020c0108607000d0086010802c806b009c33880ab003600141e78ee5064200b6123843307f1009e00c8671004d001606d800480370064338801b004f19ec01280168037002400f80370032011400d802706da09d4016802b8e1600aa013c0190ce202ac1e78ee50cf60c8401280a3006e091c219401b801202ac1df801f006e000c00c80450ce20e040e483cf1dca19ec042806d06420a0c01a8daf1b4e10b412385a3054a1c5c3ac852b0036009c31d83f8806b000c0e48671015600641c083cf064201b433d8ee5006e00d428180750c62091c2d18a29144a164406140358012000c0e481d30ce202ac00c8381079e0c8404282ef0cf63b9401b8045006a127c1ae8a0b014500d633884870b9a282c12383f8806745bc1ea806c802f005c4aa89530cee252200bc01712e61a444b640178cf21a144b5400580e600f4002401380d6005c0094031801239a40e7402580360134220815b0b2213d403640198ce2000c00c801b125d006632b8024802b005400c8090805b018c1a6806300d50096494892f0cfa1a1433b892b124e0acc4964009813a00dc2d58009004a3d54088809d003b1824303860b0b4e002c03780cd01962e6400e8b8e804b002430385c50b720bfc178860b006e021c022806f0a4e00c2004c00b02b600b426c816b006e027402284b50966196c248819d011201bc200800904ca212c05280b28013196c004809d0b36009462e402d805a00dc00580450222031468d8021006500b601b865b0012056c25a808d005700840378d8c8013002401b4027942a13a44ea400980de43d4004809d092200ac016804515b2025c6344009813a169c004804519022d6c643400d848e104a005c0370cb6007c044840100123fd4123806f000602bc00d9041041205bc011815b0966002c139911f03d216940068fe90ca6365401088e709260284780808d082600d2005c06f004601a400180af00360274820823b004e23b4053800b0066010a005c2470476248448a859b00061a1432c800b07623cb2013c0030066360a012c6dd0db21c7436782470049007e01b806f0006410405f865b003e009c0b580210066014c6e34033806e091c0378915000602bc00d8921017e139c275891312020174243844b02b50086037802106463cca013c01f006e102432d80271fea01bc00180af003602fc820824702de064c83e86d90d9e37547a08eb9012636f46df8dbb00a2015432c806500d6242c490893b00ba))) (q (q (ReplayFast.packedGroup 4 0x36e409a8f84800f0014004801f008a02bc644400580de0014003800d001209940228003003e196c425815b016e0d5c2bb400d801a0014132816f00d2008c0088607001e023c192821c802319c401280070136003400282650ce2004483680eb04b600240028265001a00448368f150ce207a4012801f016a001c02280d515f62b6408c837d222e251447f40118ce2001413281e9004a003405a806b002607340e480490d7640ec0f1400d8ce200940068007002d003e303831b011d0036004806902de19c4055800d001e0c74001808f079e170c2e391170982056a007c0ab0ce2001413281e9016a3bb418a83cf1e020df488b801a801b19c4012803f042601a4007804900220c84003800c802700240358007008a007c04f81c90e160d52008c00900d602ac0b78045039a11dc0474007800a099433880190e1219c40028007029a002400c8011006e007c0018265008a4104044809d017e10042b4815b039e108c3078429002609a464080d7190d004e6b980d71aed001e338800300660014003801302de01a40384013806e000c02286710c0e00741ef40078012006400880030066007c0b7804501560e141bf83c90026073400d81090106001c2e18f4902b5006e0048045003e00ac01b40138012000c05481db011e05043068b8f0e16) (ReplayFast.packedGroup 3 0x33c011816f00d2023c17780030062056c0098d79002e00dc12082d703ea38741b1401785f63c92009d11f04e6107a008c009000a05ac003801f008a02bc6d9802f001e1c1c13481871af202646ab911f0daa03641958ed2801f0024002801f008a36cc7b586d50db200dc6f086cf001e37546d6400f8012001400f80451b66000c02184a700de011c042809f034e3df46ab400d80de3a6a003c009003e01bc02283bf000e3894045866101121004014800d03c2077c03581290332014470f80af000a347c6ab80cf00f235e2006c009000a01bc712808b016200a400f8045034e02bc6ab8009000a36cc0028d1f1b5a)) (q (ReplayFast.packedGroup 2 0x2fc00240018cb612140018fc3000200142cd915a800b00140228dac800f01140028db8800701140028c8880033cb40048005077e01140b7806f003e001c0578db3173200040068d1f02f6003c14e829911ce0c4c474400180120014022801f015e2e641df80111a3e06540008009000a011400f8b9900de) (ReplayFast.packedGroup 0 0x1b806f0016121432d80030002099400a800711da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26717 : (runProg 6 (evenMask 217) (s26717,get4 s26717 0) p26717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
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
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h24 h38 h52 h80 h85 h88 h102 h103 h104 h108 h116 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u112 := (R u108 (R u104 (R u80 Z2479 80) 104) 108)
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u54 := (R u118 Z2753 118)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s26717 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4176,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z907,Z5372,Z907,Z907⟩,⟨Z1818,Z6795,Z1818,Z1818⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z179,Z4512,Z179,Z179⟩,⟨(R u118 Z1141 118),Z5867,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u108 Z2201 108),Z6992,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3272⟩,⟨⟨Z501,(R Z4768 u8 8),Z501,Z501⟩,⟨(R u91 Z1393 91),Z6133,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2434 u103 103),Z7204,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3445⟩,⟨⟨(R Z694 u16 16),Z4993,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1540,Z6532,Z1540,Z1540⟩,⟨Z2817,Z7556,Z2817,Z2817⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4264,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z933,Z5411,Z933,Z933⟩,⟨(R u37 Z1879 37),Z6846,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z3132 121)⟩,⟨⟨Z287,Z4576,Z287,Z287⟩,⟨(R u24 Z1219 24),Z5965,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R (R u108 Z2274 108) u112 112),Z7039,(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,Z3294⟩,⟨⟨(R u91 Z555 91),(R Z4798 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1427 91),Z6192,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u118 Z2585 118),Z7259,(R u118 Z2585 118),(R u118 Z2585 118)⟩,Z3564⟩,⟨⟨Z715,Z5084,Z715,Z715⟩,⟨(R u27 Z1560 27),Z6600,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u24 Z2868 24),Z7725,(R u24 Z2868 24),(R u24 Z2868 24)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4332,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1001 24),Z5588,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R u104 (R (R Z2061 u102 102) u103 103) 104) u112 112),Z6892,(R (R u104 (R (R Z2061 u102 102) u103 103) 104) u112 112),(R (R u104 (R (R Z2061 u102 102) u103 103) 104) u112 112)⟩,(R u118 Z3192 118)⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R Z4660 u112 112),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1324,Z6012,Z1324,Z1324⟩,⟨Z2325,Z7090,Z2325,Z2325⟩,Z3326⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R Z4841 u8 8),(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1496,Z6250,Z1496,Z1496⟩,⟨(R u52 Z2649 52),Z7319,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3613⟩,⟨⟨Z768,(R Z5177 u112 112),Z768,Z768⟩,⟨(R u24 Z1621 24),Z6722,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u121 Z2934 121),Z7789,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z3980 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4432,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R Z5737 u112 112),(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R u108 Z2145 108),Z6923,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3239⟩,⟨⟨(R u65 Z443 65),Z4724,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1365 27),Z6082,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R Z2379 u102 102) u112 112),Z7143,(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,Z3382⟩,⟨⟨(R Z665 u69 69),(R Z4874 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1522,Z6377,Z1522,Z1522⟩,⟨(R u52 Z2672 52),Z7387,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3651⟩,⟨⟨(R (R u80 Z828 80) u112 112),Z5255,(R (R u80 Z828 80) u112 112),(R (R u80 Z828 80) u112 112)⟩,⟨(R Z1734 u38 38),Z6750,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u57 Z2951 57),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4192,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z914,(R Z5383 u112 112),Z914,Z914⟩,⟨(R u52 Z1834 52),Z6801,(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z190,(R Z4528 u112 112),Z190,Z190⟩,⟨(R u85 Z1186 85),Z5890,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2251 108),Z7000,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3276⟩,⟨⟨Z508,(R Z4781 u8 8),Z508,Z508⟩,⟨(R u27 Z1399 27),Z6146,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u44 44),Z7213,(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R (R Z2461 u16 16) u40 40) u44 44)⟩,Z3462⟩,⟨⟨(R u80 Z701 80),Z4999,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1544,Z6546,Z1544,Z1544⟩,⟨Z2826,Z7688,Z2826,Z2826⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4280,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u27 Z941 27),Z5415,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1898 101),Z6854,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R (R Z297 u69 69) u102 102),(R Z4596 u112 112),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R u24 (R Z1225 u8 8) 24),Z5974,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨(R u37 Z2285 37),Z7047,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3301⟩,⟨⟨Z565,(R (R Z4806 u8 8) u112 112),Z565,Z565⟩,⟨Z1446,Z6209,Z1446,Z1446⟩,⟨Z2594,Z7278,Z2594,Z2594⟩,Z3572⟩,⟨⟨Z739,Z5103,Z739,Z739⟩,⟨(R u27 Z1572 27),Z6669,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u104 Z2893 104),Z7736,(R u104 Z2893 104),(R u104 Z2893 104)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4360,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1018,Z5592,Z1018,Z1018⟩,⟨(R u121 Z2096 121),Z6900,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u118 Z3198 118)⟩,⟨⟨(R u80 Z384 80),Z4676,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1344,Z6026,Z1344,Z1344⟩,⟨Z2342,Z7119,Z2342,Z2342⟩,Z3341⟩,⟨⟨(R u80 Z608 80),(R (R Z4852 u8 8) u112 112),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1503,Z6260,Z1503,Z1503⟩,⟨(R u52 Z2654 52),Z7348,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3619⟩,⟨⟨(R u80 Z806 80),Z5184,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u80 Z1644 80),Z6730,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u121 Z2938 121),Z7836,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4004 u8 8)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4452,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1107 24),Z5751,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u108 Z2154 108),Z6949,(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z3259⟩,⟨⟨Z459,(R Z4754 u8 8),Z459,Z459⟩,⟨(R u91 Z1378 91),Z6096,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2389,Z7162,Z2389,Z2389⟩,Z3388⟩,⟨⟨(R Z670 u69 69),(R (R Z4886 u8 8) u112 112),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1526,Z6400,Z1526,Z1526⟩,⟨(R u118 Z2790 118),Z7513,(R u118 Z2790 118),(R u118 Z2790 118)⟩,Z3708⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5323,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R Z1760 u102 102),Z6758,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u57 Z2956 57),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4224,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,(R Z5400 u112 112),Z924,Z924⟩,⟨(R u108 (R u104 Z1849 104) 108),Z6830,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,(R Z3075 u44 44)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4544,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1190 85),Z5946,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2258 108),Z7008,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3280⟩,⟨⟨(R u27 Z518 27),(R Z4788 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1403 27),Z6164,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2541,Z7243,Z2541,Z2541⟩,Z3489⟩,⟨⟨Z707,Z5065,Z707,Z707⟩,⟨Z1548,Z6561,Z1548,Z1548⟩,⟨Z2841,Z7696,Z2841,Z2841⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4296,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z970 91),Z5463,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1971 37),Z6873,(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z3174⟩,⟨⟨(R Z323 u8 8),Z4616,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5992,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2307 101),Z7057,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3311 u112 112)⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4826 u8 8),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R Z1472 u21 21),Z6225,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨Z2636,Z7286,Z2636,Z2636⟩,Z3589⟩,⟨⟨(R u80 Z752 80),Z5133,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u91 Z1586 91),Z6710,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u57 Z2918 57),Z7757,(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3879⟩⟩,⟨⟨⟨Z88,(R Z4396 u112 112),Z88,Z88⟩,⟨(R (R Z1038 u88 88) u116 116),Z5666,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z2112,Z6907,Z2112,Z2112⟩,Z3203⟩,⟨⟨(R u104 Z392 104),Z4692,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1351,Z6036,Z1351,Z1351⟩,⟨(R Z2351 u38 38),Z7127,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3357⟩,⟨⟨Z621,(R Z4856 u8 8),Z621,Z621⟩,⟨Z1511,Z6273,Z1511,Z1511⟩,⟨(R u52 Z2658 52),Z7356,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3635⟩,⟨⟨(R u80 Z814 80),Z5192,(R u80 Z814 80),(R u80 Z814 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6737,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u121 Z2942 121),(R Z4032 u8 8)⟩⟩,⟨⟨⟨Z141,Z4472,Z141,Z141⟩,⟨(R u85 Z1127 85),Z5802,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u108 Z2158 108),Z6957,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3264⟩,⟨⟨Z478,(R Z4758 u8 8),Z478,Z478⟩,⟨(R u91 Z1382 91),Z6105,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2406,Z7174,Z2406,Z2406⟩,Z3417⟩,⟨⟨Z678,(R Z4902 u8 8),Z678,Z678⟩,⟨Z1530,Z6509,Z1530,Z1530⟩,⟨(R u118 (R (R Z2800 u102 102) u117 117) 118),Z7521,(R u118 (R (R Z2800 u102 102) u117 117) 118),(R u118 (R (R Z2800 u102 102) u117 117) 118)⟩,Z3724⟩,⟨⟨Z883,Z5336,Z883,Z883⟩,⟨Z1773,Z6765,Z1773,Z1773⟩,(R u121 Z2976 121),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4248,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z929,Z5404,Z929,Z929⟩,⟨(R u104 Z1857 104),Z6838,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R Z3100 u116 116)⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4560,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u24 Z1203 24),Z5960,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u108 Z2269 108),Z7029,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3284⟩,⟨⟨(R u91 Z546 91),(R Z4794 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1423 91),Z6177,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u118 Z2573 118),Z7251,(R u118 Z2573 118),(R u118 Z2573 118)⟩,Z3546⟩,⟨⟨(R u80 Z711 80),Z5079,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1552,Z6568,Z1552,Z1552⟩,⟨(R (R Z2858 u103 103) u117 117),Z7704,(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4312,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z979 91),(R Z5525 u112 112),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u104 Z2056 104),Z6884,(R u104 Z2056 104),(R u104 Z2056 104)⟩,(R Z3182 u54 54)⟩,⟨⟨Z343,Z4644,Z343,Z343⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6006,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2316 101),Z7067,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R Z3316 u112 112)⟩,⟨⟨(R u80 Z596 80),(R Z4836 u8 8),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u85 Z1482 85),Z6229,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R Z2644 u116 116),Z7311,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3599⟩,⟨⟨(R u80 Z758 80),(R Z5165 u112 112),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u91 Z1596 91),Z6715,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2930 121),Z7768,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4416,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1070 85),Z5699,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2137,Z6915,Z2137,Z2137⟩,Z3219⟩,⟨⟨(R u1 Z411 1),Z4708,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1355,Z6064,Z1355,Z1355⟩,⟨Z2365,Z7135,Z2365,Z2365⟩,Z3375⟩,⟨⟨Z644,(R (R Z4861 u8 8) u112 112),Z644,Z644⟩,⟨Z1515,Z6357,Z1515,Z1515⟩,⟨(R u52 Z2663 52),Z7364,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3642⟩,⟨⟨(R u80 Z824 80),Z5248,(R u80 Z824 80),(R u80 Z824 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6743,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2946,(R Z4048 u8 8)⟩⟩,⟨⟨⟨Z165,Z4492,Z165,Z165⟩,⟨(R u118 (R u85 Z1131 85) 118),(R Z5849 u112 112),(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z2170,Z6986,Z2170,Z2170⟩,Z3268⟩,⟨⟨Z488,(R Z4764 u8 8),Z488,Z488⟩,⟨(R u91 Z1388 91),Z6114,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2429 u103 103) u112 112),Z7182,(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,Z3437⟩,⟨⟨Z688,Z4940,Z688,Z688⟩,⟨Z1536,Z6515,Z1536,Z1536⟩,⟨Z2806,Z7530,Z2806,Z2806⟩,Z3750⟩,⟨⟨Z901,Z5361,Z901,Z901⟩,⟨(R Z1812 u103 103),Z6773,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u121 Z2980 121),Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4180,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z908,Z5376,Z908,Z908⟩,⟨(R u52 Z1821 52),Z6796,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z186,Z4516,Z186,Z186⟩,⟨Z1148,Z5870,Z1148,Z1148⟩,⟨(R u108 Z2203 108),Z6995,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3273⟩,⟨⟨Z504,(R Z4772 u8 8),Z504,Z504⟩,⟨(R u27 Z1395 27),Z6134,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2438,Z7205,Z2438,Z2438⟩,Z3446⟩,⟨⟨(R u80 Z698 80),Z4994,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1541,Z6534,Z1541,Z1541⟩,⟨Z2821,Z7559,Z2821,Z2821⟩,Z3762⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4268,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z934,Z5412,Z934,Z934⟩,⟨(R u37 Z1881 37),Z6847,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z294 u69 69),Z4580,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5966,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R (R u108 Z2275 108) u112 112),Z7042,(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,Z3295⟩,⟨⟨(R u91 Z557 91),(R Z4800 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1428 91),Z6196,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u118 Z2586 118),Z7260,(R u118 Z2586 118),(R u118 Z2586 118)⟩,Z3566⟩,⟨⟨Z716,Z5085,Z716,Z716⟩,⟨(R u27 Z1565 27),Z6665,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 (R u24 Z2877 24) 52),Z7726,(R u52 (R u24 Z2877 24) 52),(R u52 (R u24 Z2877 24) 52)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4344 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u52 (R u24 Z1002 24) 52),Z5589,(R u52 (R u24 Z1002 24) 52),(R u52 (R u24 Z1002 24) 52)⟩,⟨(R (R u104 (R Z2063 u102 102) 104) u112 112),Z6895,(R (R u104 (R Z2063 u102 102) 104) u112 112),(R (R u104 (R Z2063 u102 102) 104) u112 112)⟩,(R u118 Z3193 118)⟩,⟨⟨Z380,(R Z4664 u112 112),Z380,Z380⟩,⟨Z1329,Z6021,Z1329,Z1329⟩,⟨Z2329,Z7093,Z2329,Z2329⟩,Z3327⟩,⟨⟨Z605,(R (R Z4842 u8 8) u112 112),Z605,Z605⟩,⟨Z1500,Z6252,Z1500,Z1500⟩,⟨(R u52 Z2650 52),Z7343,(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3614⟩,⟨⟨Z770,Z5178,Z770,Z770⟩,⟨(R Z1629 u16 16),Z6725,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u121 Z2935 121),Z7790,(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z3988 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4436,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z5746,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R u108 Z2147 108),Z6926,(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3240⟩,⟨⟨(R u65 Z447 65),Z4728,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1367 27),Z6084,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R (R Z2381 u102 102) u112 112),Z7144,(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,Z3384⟩,⟨⟨(R Z666 u69 69),(R (R Z4876 u8 8) u112 112),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1523,Z6380,Z1523,Z1523⟩,⟨(R u52 Z2673 52),Z7390,(R u52 Z2673 52),(R u52 Z2673 52)⟩,Z3661⟩,⟨⟨(R (R u80 Z829 80) u112 112),Z5256,(R (R u80 Z829 80) u112 112),(R (R u80 Z829 80) u112 112)⟩,⟨(R Z1735 u38 38),Z6753,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u57 Z2952 57),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4204,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z920,Z5388,Z920,Z920⟩,⟨(R u104 Z1845 104),Z6804,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z191,Z4532,Z191,Z191⟩,⟨(R u85 Z1187 85),Z5910,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2252 108),Z7003,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3277⟩,⟨⟨Z509,(R Z4782 u8 8),Z509,Z509⟩,⟨(R u27 Z1400 27),Z6147,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u121 Z2516 121),Z7238,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3463⟩,⟨⟨Z702,Z5000,Z702,Z702⟩,⟨Z1545,Z6548,Z1545,Z1545⟩,⟨Z2831,Z7691,Z2831,Z2831⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4284,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u27 Z954 27),Z5416,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103) u117 117),Z6855,(R (R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103) u117 117),(R (R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103) u117 117)⟩,(R u121 Z3150 121)⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z4600,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z5976,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u37 Z2290 37),Z7051,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3303⟩,⟨⟨Z567,(R Z4810 u8 8),Z567,Z567⟩,⟨Z1447,Z6210,Z1447,Z1447⟩,⟨(R u52 Z2597 52),Z7281,(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3574⟩,⟨⟨(R Z747 u16 16),Z5115,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1580 91),Z6681,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u118 (R u104 Z2899 104) 118),Z7739,(R u118 (R u104 Z2899 104) 118),(R u118 (R u104 Z2899 104) 118)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4364,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1029,Z5593,Z1029,Z1029⟩,⟨(R u121 Z2102 121),Z6901,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u118 Z3199 118)⟩,⟨⟨(R u104 Z386 104),Z4680,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1345,Z6028,Z1345,Z1345⟩,⟨Z2345,Z7122,Z2345,Z2345⟩,Z3351⟩,⟨⟨(R u108 (R u80 Z609 80) 108),(R Z4853 u8 8),(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1504,Z6269,Z1504,Z1504⟩,⟨(R u52 Z2655 52),Z7351,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3620⟩,⟨⟨(R u80 Z808 80),Z5187,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u80 Z1648 80),Z6731,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u121 Z2939 121),Z7842,(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4008 u8 8)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4460,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1109 24),Z5774,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u108 Z2155 108),Z6950,(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3260⟩,⟨⟨Z471,(R Z4755 u8 8),Z471,Z471⟩,⟨(R u91 Z1379 91),Z6098,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2392,Z7165,Z2392,Z2392⟩,Z3390⟩,⟨⟨Z671,(R (R Z4887 u8 8) u112 112),Z671,Z671⟩,⟨Z1527,Z6494,Z1527,Z1527⟩,⟨(R u118 Z2792 118),Z7516,(R u118 Z2792 118),(R u118 Z2792 118)⟩,Z3716⟩,⟨⟨(R u65 Z866 65),Z5325,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1761 u102 102),Z6759,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u121 Z2973 121),(R Z4096 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4228 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z925,(R Z5401 u112 112),Z925,Z925⟩,⟨(R u104 Z1851 104),Z6833,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u108 Z3090 108)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4548,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1193,Z5956,Z1193,Z1193⟩,⟨(R u108 Z2263 108),Z7022,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3281⟩,⟨⟨(R u27 Z522 27),(R Z4791 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1404 27),Z6165,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u52 Z2544 52),Z7246,(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3491⟩,⟨⟨(R u80 Z708 80),(R Z5066 u112 112),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1549,Z6562,Z1549,Z1549⟩,⟨(R (R Z2853 u103 103) u117 117),Z7699,(R (R Z2853 u103 103) u117 117),(R (R Z2853 u103 103) u117 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4300,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z971 91),Z5498,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1972 37),Z6876,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R Z3179 u54 54)⟩,⟨⟨(R Z324 u8 8),(R Z4624 u112 112),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5993,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2310 101),Z7058,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3313 u112 112)⟩,⟨⟨(R u80 Z592 80),(R Z4827 u8 8),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u85 Z1475 85),Z6226,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2639,Z7292,Z2639,Z2639⟩,Z3591⟩,⟨⟨(R u80 Z753 80),Z5135,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u91 Z1590 91),Z6712,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2924 57),Z7758,(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4404,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1040 u88 88) u116 116),Z5674,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨Z2117,Z6908,Z2117,Z2117⟩,(R u118 Z3204 118)⟩,⟨⟨(R u104 (R u80 Z394 80) 104),Z4696,(R u104 (R u80 Z394 80) 104),(R u104 (R u80 Z394 80) 104)⟩,⟨Z1352,Z6040,Z1352,Z1352⟩,⟨(R Z2353 u38 38),Z7128,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3359⟩,⟨⟨Z639,(R Z4857 u8 8),Z639,Z639⟩,⟨Z1512,Z6285,Z1512,Z1512⟩,⟨(R u52 Z2660 52),Z7357,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3637⟩,⟨⟨(R u80 Z815 80),Z5196,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6738,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u121 Z2943 121),(R Z4036 u8 8)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4476,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u118 (R u85 Z1128 85) 118),(R Z5843 u112 112),(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R u108 Z2159 108),Z6958,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3265⟩,⟨⟨Z480,(R Z4759 u8 8),Z480,Z480⟩,⟨(R u91 Z1383 91),Z6106,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2420,Z7177,Z2420,Z2420⟩,Z3432⟩,⟨⟨Z679,(R Z4903 u8 8),Z679,Z679⟩,⟨Z1532,Z6512,Z1532,Z1532⟩,⟨(R u118 (R (R Z2802 u102 102) u117 117) 118),Z7522,(R u118 (R (R Z2802 u102 102) u117 117) 118),(R u118 (R (R Z2802 u102 102) u117 117) 118)⟩,Z3743⟩,⟨⟨Z894,Z5346,Z894,Z894⟩,⟨Z1787,Z6768,Z1787,Z1787⟩,(R u121 Z2977 121),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4252,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z930,Z5405,Z930,Z930⟩,⟨(R u108 Z1859 108),Z6839,(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z3105⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4564 u112 112),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u24 Z1206 24),Z5961,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R (R u108 Z2270 108) u112 112),Z7030,(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,Z3288⟩,⟨⟨(R u91 Z548 91),(R Z4795 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1424 91),Z6178,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u118 Z2574 118),Z7252,(R u118 Z2574 118),(R u118 Z2574 118)⟩,Z3547⟩,⟨⟨(R u80 Z712 80),(R Z5081 u112 112),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u27 Z1554 27),Z6577,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2859,Z7718,Z2859,Z2859⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4320,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z980 91),Z5526,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u112 112),Z6885,(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u112 112),(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u112 112)⟩,(R Z3183 u54 54)⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z4648,(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6008,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2317 101),Z7084,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3317⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R Z4837 u8 8),(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1483,Z6232,Z1483,Z1483⟩,⟨(R Z2645 u116 116),Z7314,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3602⟩,⟨⟨(R u80 Z759 80),Z5171,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u91 Z1597 91),Z6717,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2931 121),Z7782,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4420,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5705,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R Z2138 u44 44),Z6916,(R Z2138 u44 44),(R Z2138 u44 44)⟩,Z3232⟩,⟨⟨(R u65 Z434 65),Z4712,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1356,Z6068,Z1356,Z1356⟩,⟨Z2374,Z7136,Z2374,Z2374⟩,Z3376⟩,⟨⟨Z647,(R Z4866 u8 8),Z647,Z647⟩,⟨Z1519,Z6365,Z1519,Z1519⟩,⟨(R u52 Z2665 52),Z7368,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3644⟩,⟨⟨(R (R u80 Z825 80) u112 112),Z5249,(R (R u80 Z825 80) u112 112),(R (R u80 Z825 80) u112 112)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6746,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u57 Z2947 57),Z4052⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4496,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1138,(R Z5851 u112 112),Z1138,Z1138⟩,⟨(R Z2193 u44 44),Z6987,(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3269⟩,⟨⟨Z497,(R Z4765 u8 8),Z497,Z497⟩,⟨(R u91 Z1389 91),Z6125,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2430 u103 103) u112 112),Z7183,(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,Z3439⟩,⟨⟨Z689,Z4951,Z689,Z689⟩,⟨Z1537,Z6516,Z1537,Z1537⟩,⟨Z2811,Z7533,Z2811,Z2811⟩,Z3756⟩,⟨⟨Z904,(R Z5366 u112 112),Z904,Z904⟩,⟨(R Z1813 u103 103),Z6774,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u121 Z2981 121),Z4152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4184,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z909,Z5377,Z909,Z909⟩,⟨Z1822,Z6797,Z1822,Z1822⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z188,Z4520,Z188,Z188⟩,⟨(R u24 Z1155 24),Z5874,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u108 Z2205 108),Z6996,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3274⟩,⟨⟨Z506,(R Z4774 u8 8),Z506,Z506⟩,⟨(R u27 Z1397 27),Z6136,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),Z7206,(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,Z3449⟩,⟨⟨(R u80 Z699 80),(R Z4995 u112 112),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1542,Z6536,Z1542,Z1542⟩,⟨Z2823,Z7560,Z2823,Z2823⟩,Z3763⟩⟩,⟨⟨⟨Z35,Z4272,Z35,Z35⟩,⟨Z935,Z5413,Z935,Z935⟩,⟨(R u37 Z1883 37),Z6850,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u121 Z3138 121)⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z4584,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R u24 Z1223 24),Z5968,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2276,Z7043,Z2276,Z2276⟩,Z3297⟩,⟨⟨(R u91 Z558 91),(R Z4801 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1429 91),Z6197,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2587,Z7263,Z2587,Z2587⟩,Z3569⟩,⟨⟨Z722,Z5086,Z722,Z722⟩,⟨(R u27 Z1570 27),Z6666,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u118 Z2887 118),Z7732,(R u118 Z2887 118),(R u118 Z2887 118)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4348,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u52 Z1005 52),Z5590,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u57 Z2067 57),Z6896,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3194⟩,⟨⟨(R u80 Z381 80),(R Z4668 u112 112),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1330,Z6022,Z1330,Z1330⟩,⟨Z2339,Z7094,Z2339,Z2339⟩,Z3337⟩,⟨⟨(R u108 Z606 108),(R Z4846 u8 8),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1501,Z6256,Z1501,Z1501⟩,⟨(R u52 Z2651 52),Z7344,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3615⟩,⟨⟨Z776,Z5180,Z776,Z776⟩,⟨(R u80 Z1635 80),Z6726,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u121 Z2936 121),Z7796,(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z3992 u8 8)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4444 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1095,Z5747,Z1095,Z1095⟩,⟨Z2150,Z6930,Z2150,Z2150⟩,Z3245⟩,⟨⟨(R u65 Z450 65),Z4732,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1369 27),Z6093,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2382,Z7158,Z2382,Z2382⟩,Z3385⟩,⟨⟨(R Z668 u69 69),(R Z4880 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1524,Z6393,Z1524,Z1524⟩,⟨(R u37 Z2712 37),Z7397,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3665⟩,⟨⟨Z830,Z5314,Z830,Z830⟩,⟨(R Z1737 u38 38),Z6754,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u57 Z2953 57),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4216,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z921,Z5389,Z921,Z921⟩,⟨(R u108 Z1846 108),Z6805,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z192,Z4536,Z192,Z192⟩,⟨(R u85 Z1188 85),Z5918,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2253 108),Z7004,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3278⟩,⟨⟨Z510,(R Z4784 u8 8),Z510,Z510⟩,⟨(R u27 Z1401 27),Z6148,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u121 Z2529 121),Z7239,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3465⟩,⟨⟨Z703,Z5057,Z703,Z703⟩,⟨Z1546,Z6550,Z1546,Z1546⟩,⟨Z2837,Z7692,Z2837,Z2837⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4288 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z964 91),Z5417,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1969 37),Z6869,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R Z3155 u117 117)⟩,⟨⟨Z300,Z4604,Z300,Z300⟩,⟨(R u24 (R Z1227 u8 8) 24),Z5985,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R u37 Z2291 37),Z7052,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3305⟩,⟨⟨Z579,(R Z4811 u8 8),Z579,Z579⟩,⟨(R Z1469 u21 21),Z6212,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u52 Z2600 52),Z7282,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3575⟩,⟨⟨(R Z749 u16 16),Z5128,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u91 Z1584 91),Z6686,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2915 57),Z7740,(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4372,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1036 u88 88),Z5595,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u121 Z2106 121),Z6903,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u118 Z3201 118)⟩,⟨⟨(R u104 (R u80 Z388 80) 104),Z4684,(R u104 (R u80 Z388 80) 104),(R u104 (R u80 Z388 80) 104)⟩,⟨Z1347,Z6030,Z1347,Z1347⟩,⟨Z2348,Z7123,Z2348,Z2348⟩,Z3352⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R Z4854 u8 8),(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1505,Z6270,Z1505,Z1505⟩,⟨(R u52 Z2656 52),Z7352,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3632⟩,⟨⟨(R u80 Z809 80),Z5190,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u80 Z1651 80),Z6732,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u121 Z2940 121),Z7848,(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4020 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4464,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1112,Z5776,Z1112,Z1112⟩,⟨(R u108 Z2156 108),Z6953,(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3262⟩,⟨⟨Z472,(R Z4756 u8 8),Z472,Z472⟩,⟨(R u91 Z1380 91),Z6100,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2401,Z7166,Z2401,Z2401⟩,Z3413⟩,⟨⟨Z676,(R (R Z4888 u8 8) u112 112),Z676,Z676⟩,⟨Z1528,Z6496,Z1528,Z1528⟩,⟨(R u118 Z2794 118),Z7517,(R u118 Z2794 118),(R u118 Z2794 118)⟩,Z3718⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5326,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1763 u102 102),Z6762,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u121 Z2974 121),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4232,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,(R Z5402 u112 112),Z926,Z926⟩,⟨(R u108 Z1853 108),Z6834,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u108 Z3094 108)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4552,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1199 u88 88),Z5957,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u108 Z2264 108),Z7025,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3282⟩,⟨⟨(R u27 Z531 27),(R (R Z4792 u8 8) u112 112),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1421 91),Z6168,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u52 Z2555 52),Z7247,(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3495⟩,⟨⟨(R u80 Z709 80),Z5072,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1550,Z6564,Z1550,Z1550⟩,⟨(R (R Z2855 u103 103) u117 117),Z7700,(R (R Z2855 u103 103) u117 117),(R (R Z2855 u103 103) u117 117)⟩,Z3841⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4304,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z973 91),Z5507,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1973 37),Z6877,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R Z3180 u54 54)⟩,⟨⟨Z332,Z4632,Z332,Z332⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5994,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2311 101),Z7062,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z3314 u112 112)⟩,⟨⟨Z593,(R Z4834 u8 8),Z593,Z593⟩,⟨Z1476,Z6227,Z1476,Z1476⟩,⟨(R Z2641 u116 116),Z7309,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3593⟩,⟨⟨(R u80 Z754 80),Z5136,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u91 Z1591 91),Z6713,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2925 57),Z7761,(R u57 Z2925 57),(R u57 Z2925 57)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4408,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1041 u88 88) u116 116),Z5675,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨Z2126,Z6911,Z2126,Z2126⟩,Z3207⟩,⟨⟨(R u104 (R u80 Z397 80) 104),Z4700,(R u104 (R u80 Z397 80) 104),(R u104 (R u80 Z397 80) 104)⟩,⟨Z1353,Z6046,Z1353,Z1353⟩,⟨(R Z2354 u38 38),Z7131,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3372⟩,⟨⟨Z640,(R Z4858 u8 8),Z640,Z640⟩,⟨Z1513,Z6288,Z1513,Z1513⟩,⟨(R u52 Z2661 52),Z7360,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3639⟩,⟨⟨(R u80 Z817 80),Z5207,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6739,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u121 Z2944 121),(R Z4040 u8 8)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4480,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u85 Z1129 85),(R Z5846 u112 112),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2161,Z6982,Z2161,Z2161⟩,Z3266⟩,⟨⟨Z481,(R (R Z4761 u8 8) u112 112),Z481,Z481⟩,⟨(R u91 Z1384 91),Z6108,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2424,Z7178,Z2424,Z2424⟩,Z3433⟩,⟨⟨Z680,Z4909,Z680,Z680⟩,⟨Z1533,Z6513,Z1533,Z1533⟩,⟨(R u118 (R (R Z2803 u102 102) u117 117) 118),Z7525,(R u118 (R (R Z2803 u102 102) u117 117) 118),(R u118 (R (R Z2803 u102 102) u117 117) 118)⟩,Z3746⟩,⟨⟨Z896,Z5351,Z896,Z896⟩,⟨Z1788,Z6769,Z1788,Z1788⟩,(R u121 Z2978 121),Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4255,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z931,Z5408,Z931,Z931⟩,⟨(R u108 (R u104 Z1862 104) 108),Z6842,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,(R u57 Z3106 57)⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4568,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u24 Z1212 24),Z5962,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R (R u108 Z2271 108) u112 112),Z7036,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,Z3291⟩,⟨⟨(R u91 Z550 91),(R Z4796 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1425 91),Z6180,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2577,Z7255,Z2577,Z2577⟩,Z3550⟩,⟨⟨(R u80 Z713 80),Z5082,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u27 Z1558 27),Z6580,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 Z2864 52),Z7721,(R u52 Z2864 52),(R u52 Z2864 52)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4324,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z982 91),Z5529,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R u104 (R (R Z2059 u102 102) u103 103) 104) u112 112),Z6887,(R (R u104 (R (R Z2059 u102 102) u103 103) 104) u112 112),(R (R u104 (R (R Z2059 u102 102) u103 103) 104) u112 112)⟩,(R Z3184 u54 54)⟩,⟨⟨(R (R Z349 u69 69) u103 103),(R Z4652 u112 112),(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6009,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2320 101),Z7086,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3319⟩,⟨⟨(R u80 Z602 80),(R Z4838 u8 8),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u85 Z1487 85),Z6237,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2646,Z7315,Z2646,Z2646⟩,Z3603⟩,⟨⟨(R u80 Z760 80),(R Z5175 u112 112),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u91 Z1598 91),Z6720,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2932 121),Z7785,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3887⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4424,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R Z5734 u112 112),(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R Z2140 u44 44),Z6921,(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z3233⟩,⟨⟨(R u65 Z437 65),Z4716,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1357,Z6078,Z1357,Z1357⟩,⟨(R (R Z2376 u102 102) u112 112),Z7139,(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,Z3378⟩,⟨⟨Z654,(R (R Z4869 u8 8) u112 112),Z654,Z654⟩,⟨Z1520,Z6366,Z1520,Z1520⟩,⟨(R u52 Z2667 52),Z7369,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3645⟩,⟨⟨(R (R u80 Z826 80) u112 112),(R Z5251 u112 112),(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨Z1712,Z6747,Z1712,Z1712⟩,(R u57 Z2949 57),Z4056⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4504,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u118 Z1139 118),Z5854,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u108 Z2197 108),Z6990,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3270⟩,⟨⟨Z498,(R Z4766 u8 8),Z498,Z498⟩,⟨(R u91 Z1390 91),Z6128,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2432 u103 103) u112 112),Z7186,(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,Z3441⟩,⟨⟨Z690,Z4979,Z690,Z690⟩,⟨Z1538,Z6525,Z1538,Z1538⟩,⟨Z2813,Z7537,Z2813,Z2813⟩,Z3757⟩,⟨⟨Z905,Z5369,Z905,Z905⟩,⟨(R Z1814 u103 103),Z6777,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u121 Z2982 121),Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4188,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z910,Z5379,Z910,Z910⟩,⟨(R u52 Z1828 52),Z6800,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z189,Z4524,Z189,Z189⟩,⟨(R u24 Z1158 24),Z5882,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2222,Z6999,Z2222,Z2222⟩,Z3275⟩,⟨⟨Z507,(R (R Z4777 u8 8) u112 112),Z507,Z507⟩,⟨(R u27 Z1398 27),Z6145,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2458 u16 16) u44 44),Z7209,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3456⟩,⟨⟨(R u80 Z700 80),Z4997,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1543,Z6545,Z1543,Z1543⟩,⟨Z2824,Z7566,Z2824,Z2824⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4276,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z936,Z5414,Z936,Z936⟩,⟨(R (R u37 Z1888 37) u38 38),Z6851,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 Z3143 121)⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z4588,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z5973,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R u37 Z2278 37),Z7044,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3299⟩,⟨⟨Z560,(R Z4802 u8 8),Z560,Z560⟩,⟨(R u91 Z1430 91),Z6200,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2591 u116 116),Z7264,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3570⟩,⟨⟨Z724,Z5087,Z724,Z724⟩,⟨(R u27 Z1571 27),Z6668,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u118 (R u104 Z2888 104) 118),Z7735,(R u118 (R u104 Z2888 104) 118),(R u118 (R u104 Z2888 104) 118)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4352,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u52 (R u24 Z1008 24) 52),(R Z5591 u112 112),(R u52 (R u24 Z1008 24) 52),(R u52 (R u24 Z1008 24) 52)⟩,⟨(R u121 Z2093 121),Z6899,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u118 Z3195 118)⟩,⟨⟨(R u104 Z383 104),(R Z4672 u112 112),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1331,Z6024,Z1331,Z1331⟩,⟨Z2341,Z7118,Z2341,Z2341⟩,Z3339⟩,⟨⟨(R u108 Z607 108),(R Z4847 u8 8),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1502,Z6257,Z1502,Z1502⟩,⟨(R u52 Z2652 52),Z7347,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3616⟩,⟨⟨(R u80 Z805 80),Z5183,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u80 Z1642 80),Z6729,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u121 Z2937 121),Z7835,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4000 u8 8)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4448,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1106 24),Z5749,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2152,Z6931,Z2152,Z2152⟩,Z3258⟩,⟨⟨Z455,(R Z4752 u8 8),Z455,Z455⟩,⟨(R u27 Z1377 27),Z6094,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2388,Z7161,Z2388,Z2388⟩,Z3386⟩,⟨⟨(R Z669 u69 69),(R Z4881 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1525,Z6395,Z1525,Z1525⟩,⟨(R u37 Z2714 37),Z7512,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3707⟩,⟨⟨(R u65 Z859 65),(R Z5320 u112 112),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1759 u102 102),Z6755,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u57 Z2955 57),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4220,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z922,(R Z5399 u112 112),Z922,Z922⟩,⟨Z1848,Z6829,Z1848,Z1848⟩,Z3052⟩,⟨⟨Z193,Z4540,Z193,Z193⟩,⟨(R u85 Z1189 85),Z5930,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2257 108),Z7007,(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3279⟩,⟨⟨Z511,(R Z4787 u8 8),Z511,Z511⟩,⟨(R u27 Z1402 27),Z6162,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2537 u117 117),Z7242,(R Z2537 u117 117),(R Z2537 u117 117)⟩,Z3488⟩,⟨⟨Z704,Z5061,Z704,Z704⟩,⟨Z1547,Z6552,Z1547,Z1547⟩,⟨Z2839,Z7695,Z2839,Z2839⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4292,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z967 91),Z5459,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1970 37),Z6872,(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z3158⟩,⟨⟨(R Z322 u8 8),Z4612,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1254,Z5990,Z1254,Z1254⟩,⟨(R u101 Z2304 101),Z7054,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3308⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4812 u8 8),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1470,Z6213,Z1470,Z1470⟩,⟨Z2632,Z7285,Z2632,Z2632⟩,Z3579⟩,⟨⟨(R u80 Z751 80),(R Z5131 u112 112),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u91 Z1585 91),Z6688,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2917 57),Z7754,(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3876⟩⟩,⟨⟨⟨Z87,Z4384,Z87,Z87⟩,⟨(R (R Z1037 u88 88) u116 116),Z5596,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u121 Z2109 121),Z6906,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u118 Z3202 118)⟩,⟨⟨(R u80 Z390 80),Z4688,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1350,Z6032,Z1350,Z1350⟩,⟨(R Z2350 u38 38),Z7126,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3353⟩,⟨⟨Z618,(R Z4855 u8 8),Z618,Z618⟩,⟨Z1507,Z6272,Z1507,Z1507⟩,⟨(R u52 Z2657 52),Z7353,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3633⟩,⟨⟨(R u80 Z811 80),Z5191,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R Z1654 u88 88),Z6734,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u121 Z2941 121),(R (R Z4024 u8 8) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4468,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1126 85),Z5780,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u108 Z2157 108),Z6954,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3263⟩,⟨⟨Z475,(R Z4757 u8 8),Z475,Z475⟩,⟨(R u91 Z1381 91),Z6101,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2403,Z7172,Z2403,Z2403⟩,Z3415⟩,⟨⟨Z677,(R Z4901 u8 8),Z677,Z677⟩,⟨Z1529,Z6497,Z1529,Z1529⟩,⟨(R u118 Z2797 118),Z7520,(R u118 Z2797 118),(R u118 Z2797 118)⟩,Z3719⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5334,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1765,Z6763,Z1765,Z1765⟩,(R u121 Z2975 121),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4244,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z927,Z5403,Z927,Z927⟩,⟨(R u108 (R u104 Z1855 104) 108),Z6837,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,(R u108 Z3097 108)⟩,⟨⟨Z247,Z4556,Z247,Z247⟩,⟨(R u24 Z1202 24),Z5958,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u108 Z2265 108),Z7026,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3283⟩,⟨⟨(R u91 Z544 91),(R Z4793 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1422 91),Z6169,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u52 Z2557 52),Z7248,(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3545⟩,⟨⟨(R u80 Z710 80),Z5076,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1551,Z6566,Z1551,Z1551⟩,⟨(R (R Z2856 u103 103) u117 117),Z7703,(R (R Z2856 u103 103) u117 117),(R (R Z2856 u103 103) u117 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4308,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z977 91),Z5508,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1974 37),Z6883,(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z3181⟩,⟨⟨Z334,Z4640,Z334,Z334⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6005,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2313 101),Z7066,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3315 u112 112)⟩,⟨⟨(R u108 Z595 108),(R Z4835 u8 8),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u85 Z1481 85),Z6228,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z2642 u116 116),Z7310,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3595⟩,⟨⟨(R u80 Z755 80),Z5162,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u91 Z1592 91),Z6714,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 Z2929 57),Z7762,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4412,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1069 85),(R Z5688 u112 112),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z2135,Z6912,Z2135,Z2135⟩,Z3211⟩,⟨⟨Z406,Z4704,Z406,Z406⟩,⟨Z1354,Z6060,Z1354,Z1354⟩,⟨Z2362,Z7132,Z2362,Z2362⟩,Z3373⟩,⟨⟨Z643,(R Z4860 u8 8),Z643,Z643⟩,⟨Z1514,Z6289,Z1514,Z1514⟩,⟨(R u52 Z2662 52),Z7361,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3641⟩,⟨⟨(R u80 Z820 80),Z5235,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6742,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u121 Z2945 121),(R Z4044 u8 8)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4488 u112 112),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u118 (R u85 Z1130 85) 118),(R Z5847 u112 112),(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z2168,Z6983,Z2168,Z2168⟩,Z3267⟩,⟨⟨Z484,(R Z4762 u8 8),Z484,Z484⟩,⟨(R u91 Z1387 91),Z6113,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2427,Z7179,Z2427,Z2427⟩,Z3434⟩,⟨⟨Z681,Z4925,Z681,Z681⟩,⟨Z1534,Z6514,Z1534,Z1534⟩,⟨(R u118 (R (R Z2804 u102 102) u117 117) 118),Z7529,(R u118 (R (R Z2804 u102 102) u117 117) 118),(R u118 (R (R Z2804 u102 102) u117 117) 118)⟩,Z3749⟩,⟨⟨Z898,(R Z5356 u112 112),Z898,Z898⟩,⟨Z1791,Z6770,Z1791,Z1791⟩,(R u121 Z2979 121),Z4144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4256,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z932,Z5409,Z932,Z932⟩,⟨(R u37 Z1878 37),Z6843,(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z272 u38 38),Z4572,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u24 Z1214 24),Z5964,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R (R u108 Z2272 108) u112 112),Z7037,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,Z3292⟩,⟨⟨(R u91 Z554 91),(R Z4797 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1426 91),Z6189,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u118 Z2584 118),Z7256,(R u118 Z2584 118),(R u118 Z2584 118)⟩,Z3563⟩,⟨⟨Z714,Z5083,Z714,Z714⟩,⟨(R u27 Z1559 27),Z6593,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 (R u24 Z2866 24) 52),Z7722,(R u52 (R u24 Z2866 24) 52),(R u52 (R u24 Z2866 24) 52)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4328,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z989,(R Z5568 u112 112),Z989,Z989⟩,⟨(R u104 (R (R Z2060 u102 102) u103 103) 104),Z6891,(R u104 (R (R Z2060 u102 102) u103 103) 104),(R u104 (R (R Z2060 u102 102) u103 103) 104)⟩,(R u118 Z3186 118)⟩,⟨⟨(R (R Z350 u69 69) u103 103),(R Z4656 u112 112),(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6010,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2322 101),Z7089,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3321⟩,⟨⟨(R u80 Z603 80),(R Z4839 u8 8),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u85 Z1493 85),Z6249,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u52 Z2648 52),Z7318,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3604⟩,⟨⟨Z765,(R Z5176 u112 112),Z765,Z765⟩,⟨Z1606,Z6721,Z1606,Z1606⟩,⟨(R u121 Z2933 121),Z7786,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3888⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4428,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R Z5735 u112 112),(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R u108 Z2144 108),Z6922,(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3234⟩,⟨⟨(R u65 Z441 65),Z4720,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1358,Z6080,Z1358,Z1358⟩,⟨(R (R Z2377 u102 102) u112 112),Z7140,(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,Z3380⟩,⟨⟨Z660,(R Z4873 u8 8),Z660,Z660⟩,⟨Z1521,Z6368,Z1521,Z1521⟩,⟨(R u52 Z2670 52),Z7386,(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3649⟩,⟨⟨(R (R u80 Z827 80) u112 112),Z5253,(R (R u80 Z827 80) u112 112),(R (R u80 Z827 80) u112 112)⟩,⟨Z1726,Z6748,Z1726,Z1726⟩,(R u57 Z2950 57),Z4060⟩⟩,⟨⟨⟨Z173,Z4508,Z173,Z173⟩,⟨(R u118 Z1140 118),Z5865,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u108 Z2198 108),Z6991,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3271⟩,⟨⟨Z499,(R Z4767 u8 8),Z499,Z499⟩,⟨(R u91 Z1391 91),Z6130,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2433 u103 103) u112 112),Z7187,(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,Z3443⟩,⟨⟨Z691,Z4992,Z691,Z691⟩,⟨Z1539,Z6530,Z1539,Z1539⟩,⟨Z2815,Z7555,Z2815,Z2815⟩,Z3758⟩,⟨⟨Z906,Z5371,Z906,Z906⟩,⟨(R Z1817 u103 103),Z6778,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u57 (R u27 Z3003 27) 57),(R Z4164 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26717 ok26717)
