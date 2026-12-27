import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s33128 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522871) (lf 57349) (lf 57349)) (node (lf 7010483411371519295630) (lf 125353654616164) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8412670172896167502018) (lf 1112510066856788028) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 909419) (lf 8707754996888236507156) (lf 909419) (lf 909419))) (node (node (lf 10268778631) (lf 3359079) (lf 10268778631) (lf 10268778631)) (node (lf 129754989961356) (lf 1008892086491807772) (lf 129754989961356) (lf 129754989961356)) (node (lf 14027432077) (lf 5903588682303826657288) (lf 14027432077) (lf 14027432077)) (node (lf 811091) (lf 8117459208518689669180) (lf 811091) (lf 811091))) (node (node (lf 46731190542357) (lf 107213927710748) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564839) (lf 12013600776) (lf 1564839) (lf 1564839)) (node (lf 14295802005) (lf 120955406614536) (lf 14295802005) (lf 14295802005)) (lf 68727732019293)) (node (node (lf 10404369013426501156891) (lf 1026916381881040942) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 139101174472877) (lf 846758101792555028) (lf 139101174472877) (lf 139101174472877)) (node (lf 9298167940976408625308) (lf 8117234003248553295886) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3326221))) (node (node (node (lf 1204363) (lf 3260741) (lf 1204363) (lf 1204363)) (node (lf 10625756967207516225564) (lf 7379400274593406222360) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8486466157489704943750) (lf 1112518863486812228) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639378441399517284) (lf 87971265249306) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 147336437276676) (lf 3482023) (lf 147336437276676) (lf 147336437276676)) (node (lf 1071961176664227982) (lf 864793394579767354) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027448463) (lf 8117206978352254140424) (lf 14027448463) (lf 14027448463)) (node (lf 2007157) (lf 114362363281476) (lf 2007157) (lf 2007157))) (node (node (lf 7822122132367603810436) (lf 1135014318951071772) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120639529) (lf 846753703746043916) (lf 8120639529) (lf 8120639529)) (node (lf 15101255881) (lf 7231790286609372577804) (lf 15101255881) (lf 15101255881)) (lf 16980549853)) (node (node (lf 51129237069845) (lf 1135014320561684532) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523358271) (lf 1062930883168067604) (lf 8523358271) (lf 8523358271)) (node (lf 15504023779) (lf 7231970431693979353102) (lf 15504023779) (lf 15504023779)) (lf 3326229))) (node (node (node (lf 10000343173) (lf 3293515) (lf 10000343173) (lf 10000343173)) (node (lf 160532187643908) (lf 7822131141761518780444) (lf 160532187643908) (lf 160532187643908)) (node (lf 14027399365) (lf 1062958375723958342) (lf 14027399365) (lf 14027399365)) (node (lf 69826572574767) (lf 120956614574106) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1171593) (lf 3506553) (lf 1171593) (lf 1171593)) (node (lf 1482805) (lf 1135009369001164858) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 8117261021547782684680) (lf 5839167571) (lf 5839167571)) (node (lf 16443547829) (lf 129755660517446) (lf 16443547829) (lf 16443547829))) (node (node (lf 14429642887) (lf 878300894658461736) (lf 14429642887) (lf 14429642887)) (node (lf 855787295844221082) (lf 1062947927746248716) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6241869851) (lf 8117288045344570212364) (lf 6241869851) (lf 6241869851)) (lf 1148555360443678910)) (node (node (lf 121506840682651) (lf 1026926277485690944) (lf 121506840682651) (lf 121506840682651)) (node (lf 17114325151) (lf 10335182874) (lf 17114325151) (lf 17114325151)) (node (lf 130307497681093) (lf 8707800029585975410702) (lf 130307497681093) (lf 130307497681093)) (lf 3277089))) (node (node (node (lf 13355786375) (lf 3490135) (lf 13355786375) (lf 13355786375)) (node (lf 2751782921) (lf 6862999529118679597084) (lf 2751782921) (lf 2751782921)) (node (lf 1794253) (lf 1112519963803762768) (lf 1794253) (lf 1794253)) (node (lf 1144045712696787118) (lf 7674737335355692335136) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1812127763) (lf 107213927677976) (lf 1812127763) (lf 1812127763)) (node (lf 466967) (lf 806232303356608520) (lf 466967) (lf 466967)) (node (lf 51132995510293) (lf 8781496930589865377800) (lf 51132995510293) (lf 51132995510293)) (lf 8389615675)) (node (node (lf 88520954912905) (lf 116561320181844) (lf 88520954912905) (lf 88520954912905)) (node (lf 11658630518499585720348) (lf 891790796242968590) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 68725987057693) (lf 8707754992490189996044) (lf 68725987057693) (lf 68725987057693)) (lf 3318163)) (node (node (lf 8117288054694580748428) (lf 1144024269602144328) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1581217) (lf 990879885126164512) (lf 1581217) (lf 1581217)) (node (lf 9076870067985174806694) (lf 7674566191972782178324) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326251)))) (node (node (node (node (lf 548871) (lf 3506491) (lf 548871) (lf 548871)) (node (lf 855771900802154638) (lf 1135032459752079460) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8412670172895966150788) (lf 16577429564) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906726115) (lf 8707800032884510294036) (lf 15906726115) (lf 15906726115))) (node (node (lf 13490004101) (lf 3506535) (lf 13490004101) (lf 13490004101)) (node (lf 4228243471) (lf 837764099294576670) (lf 4228243471) (lf 4228243471)) (node (lf 15906611405) (lf 7674476113383164837896) (lf 15906611405) (lf 15906611405)) (node (lf 2056437) (lf 120958896275516) (lf 2056437) (lf 2056437))) (node (node (lf 83418980732527781374738436) (lf 878307490923020316) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 2023591) (lf 1112518859460280328) (lf 2023591) (lf 2023591)) (node (lf 134705007206549) (lf 130851011411976) (lf 134705007206549) (lf 134705007206549)) (lf 68726792364093)) (node (node (lf 6862900449933387776138) (lf 107214061633582) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139100905971869) (lf 891811142442729492) (lf 139100905971869) (lf 139100905971869)) (node (lf 15101305041) (lf 6936669404126758780942) (lf 15101305041) (lf 15101305041)) (lf 3260687))) (node (node (node (lf 1089541) (lf 3211591) (lf 1089541) (lf 1089541)) (node (lf 10805829785) (lf 6641584554839210524696) (lf 10805829785) (lf 10805829785)) (node (lf 44535120453641) (lf 1112519962998456388) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307497500845) (lf 103364428267546) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1171471) (lf 3391859) (lf 1171471) (lf 1171471)) (node (lf 1417385) (lf 1135012670757371968) (lf 1417385) (lf 1417385)) (node (lf 1071971074416623758) (lf 5903624711100845686792) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8121131061) (lf 8707854102468317904964) (lf 8121131061) (lf 8121131061))) (node (node (lf 7822230220957885309060) (lf 878307491057238046) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416622745) (lf 891811141905858572) (lf 12416622745) (lf 12416622745)) (node (lf 15101239449) (lf 8707529812508821061644) (lf 15101239449) (lf 15101239449)) (lf 16980353213)) (node (node (lf 18143888187405) (lf 1008913531397734458) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228243487) (lf 1071955127537877012) (lf 4228243487) (lf 4228243487)) (node (lf 8634112179769926238370) (lf 8707709957593427836942) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3473689))) (node (node (node (lf 13221666949) (lf 3244369) (lf 13221666949) (lf 13221666949)) (node (lf 160535408967684) (lf 774711505353768988) (lf 160535408967684) (lf 160535408967684)) (node (lf 13490495625) (lf 1112519963132674118) (lf 13490495625) (lf 13490495625)) (node (lf 69826438094895) (lf 130852219371546) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14026907785) (lf 3309947) (lf 14026907785) (lf 14026907785)) (node (lf 93091568025198314593337364) (lf 1035945570093285462) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839151123) (lf 6936696422425988169736) (lf 5839151123) (lf 5839151123)) (node (lf 1040503) (lf 8707854109065387671632) (lf 1040503) (lf 1040503))) (node (node (lf 18143619768329) (lf 954870334661230632) (lf 18143619768329) (lf 18143619768329)) (node (lf 1126004372998078618) (lf 1071933685114978316) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832853203) (lf 7231970430594467725324) (lf 14832853203) (lf 14832853203)) (lf 16980385985)) (node (node (lf 103914386186381) (lf 107215269527616) (lf 103914386186381) (lf 103914386186381)) (node (lf 11806208975238779568160) (lf 1071955127940530202) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 134706081079493) (lf 129751902421006) (lf 134706081079493) (lf 134706081079493)) (lf 3227941))) (node (node (node (lf 13355901063) (lf 3195229) (lf 13355901063) (lf 13355901063)) (node (lf 11342766217) (lf 9297969746852769595420) (lf 11342766217) (lf 11342766217)) (node (lf 1794255) (lf 1062970470351863900) (lf 1794255) (lf 1794255)) (node (lf 1657386792662171728) (lf 8117504229121800667168) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10403094675) (lf 900827138058944536) (lf 10403094675) (lf 10403094675)) (node (lf 516135) (lf 1112492471180820488) (lf 516135) (lf 516135)) (node (lf 12544308438262509879316) (lf 107761266884616) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 114248139091603012690067514)) (node (node (lf 10805780617) (lf 125357413204068) (lf 10805780617) (lf 10805780617)) (node (lf 106115557187741) (lf 936847138313863182) (lf 106115557187741) (lf 106115557187741)) (node (lf 12839492374438441861148) (lf 8707800028486463782924) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3547567)) (node (node (lf 8117414157133615890572) (lf 116561319690324) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 811075) (lf 12013797408) (lf 811075) (lf 811075)) (node (lf 15369576617) (lf 8781370836397368541204) (lf 15369576617) (lf 15369576617)) (lf 3522863)))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 1138821) (lf 1138821)) (node (lf 35736342749209) (lf 126456924405862) (lf 35736342749209) (lf 35736342749209)) (node (lf 98531217785703672605851654) (lf 1112497972765573188) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941613) (lf 8781641052375011262484) (lf 1941613) (lf 1941613))) (node (node (lf 7379454317793297612932) (lf 3244397) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61027123585039) (lf 864777997390446622) (lf 61027123585039) (lf 61027123585039)) (node (lf 5436465223) (lf 8781280757807751200776) (lf 5436465223) (lf 5436465223)) (node (lf 2056439) (lf 130854501072956) (lf 2056439) (lf 2056439))) (node (node (lf 86321931657363) (lf 963877533110681628) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362543157) (lf 806225706555179020) (lf 4362543157) (lf 4362543157)) (node (lf 12618104419007622332438) (lf 7231763265011608305676) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 14020088513050138345532)) (node (node (lf 8043618172539877081226) (lf 878307492533633076) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9298023808194401697948) (lf 936830094340128788) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15101304993) (lf 84671925010446) (lf 15101304993) (lf 15101304993)) (lf 3391763))) (node (node (node (lf 4630585349) (lf 3408201) (lf 4630585349) (lf 4630585349)) (node (lf 10805813401) (lf 6862999526919656341528) (lf 10805813401) (lf 10805813401)) (node (lf 13490512069) (lf 1112503470458011718) (lf 13490512069) (lf 13490512069)) (node (lf 1135037413930401964) (lf 107762474844186) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1216014783430647814) (lf 3539315) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1466419) (lf 139649520484464) (lf 1466419) (lf 1466419)) (node (lf 1513262256791076936) (lf 7674512142180183867400) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 7852564565) (lf 8781713136357328388164) (lf 7852564565) (lf 7852564565))) (node (node (lf 5838675991) (lf 1026907585788018718) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 1112503466565697548) (lf 1531963) (lf 1531963)) (node (lf 1008923978503880856) (lf 7674539165976971395084) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 139104127525053)) (node (node (lf 51129505521677) (lf 107214866874426) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953575599) (lf 846775146571595802) (lf 12953575599) (lf 12953575599)) (node (lf 6778806341) (lf 107761669537806) (lf 6778806341) (lf 6778806341)) (lf 3195163))) (node (node (node (lf 1543577607) (lf 3342675) (lf 1543577607) (lf 1543577607)) (node (lf 6912548903) (lf 837764099160358940) (lf 6912548903) (lf 6912548903)) (node (lf 745551) (lf 13959299123) (lf 745551) (lf 745551)) (node (lf 140203773485287) (lf 103364830920736) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14027071625) (lf 3441021) (lf 14027071625) (lf 14027071625)) (node (lf 846777897163571348) (lf 1112466082901360648) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14698586323) (lf 8117288043145546956808) (lf 14698586323) (lf 14698586323)) (node (lf 2023655) (lf 8781713142954398154832) (lf 2023655) (lf 2023655))) (node (node (lf 31338296188937) (lf 107213658980392) (lf 31338296188937) (lf 31338296188937)) (node (lf 68723839311931) (lf 720654009127665678) (lf 68723839311931) (lf 68723839311931)) (node (lf 16846119067) (lf 7305793435686459179020) (lf 16846119067) (lf 16846119067)) (lf 17047486656)) (node (node (lf 121506840682645) (lf 954873085252239432) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953575613) (lf 846764698862321696) (lf 12953575613) (lf 12953575613)) (node (lf 61029808136231) (lf 7231817312605183361044) (lf 61029808136231) (lf 61029808136231)) (lf 3375401))) (node (node (node (lf 22541666164743) (lf 3342685) (lf 22541666164743) (lf 22541666164743)) (node (lf 19999309870) (lf 864776898415689756) (lf 19999309870) (lf 19999309870)) (node (lf 1925315) (lf 15839158380) (lf 1925315) (lf 1925315)) (node (lf 1007733) (lf 8707854082677108604960) (lf 1007733) (lf 1007733))) (node (node (lf 7748434236364146507923) (lf 1035935126880305176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515699) (lf 891811141637423112) (lf 1515699) (lf 1515699)) (node (lf 14295916741) (lf 8117459179931387346952) (lf 14295916741) (lf 14295916741)) (lf 16980598971)) (node (node (lf 1269787) (lf 138551552737404) (lf 1269787) (lf 1269787)) (node (lf 139100906021045) (lf 12013649934) (lf 139100906021045) (lf 139100906021045)) (node (lf 139103322218653) (lf 8781641047976964751372) (lf 139103322218653) (lf 139103322218653)) (lf 3211529)) (node (node (lf 34636831121423) (lf 1026938375871692886) (lf 34636831121423) (lf 34636831121423)) (node (lf 1859779) (lf 1071944679626792992) (lf 1859779) (lf 1859779)) (node (lf 15436677288) (lf 7305793440084505690132) (lf 15436677288) (lf 15436677288)) (lf 3473717)))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 1138823) (lf 1138823)) (node (lf 53328528777241) (lf 138551552344176) (lf 53328528777241) (lf 53328528777241)) (node (lf 8486466157489772093634) (lf 13154803780) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68727060930661) (lf 6936696432321592819738) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1155085) (lf 3309935) (lf 1155085) (lf 1155085)) (node (lf 12819226767) (lf 837768498280611892) (lf 12819226767) (lf 12819226767)) (node (lf 5302181903) (lf 6936615357632695353352) (lf 5302181903) (lf 5302181903)) (node (lf 1859795) (lf 108864805060676) (lf 1859795) (lf 1859795))) (node (node (lf 117108525703317) (lf 1035935127148740636) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362543145) (lf 720652914179440652) (lf 4362543145) (lf 4362543145)) (node (lf 14430036119) (lf 8707502790911056789516) (lf 14430036119) (lf 14430036119)) (lf 16980598973)) (node (node (lf 33537319477275) (lf 1026927929504596020) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564735) (lf 1112510064172433428) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 8117288046444081840142) (lf 6913040483) (lf 6913040483)) (lf 3195157))) (node (node (node (lf 172037) (lf 3162443) (lf 172037) (lf 172037)) (node (lf 15101075617) (lf 774706007795548188) (lf 15101075617) (lf 15101075617)) (node (lf 14027399367) (lf 13288128563) (lf 14027399367) (lf 14027399367)) (node (lf 62129856929839) (lf 8781541976481743814682) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 13892837519) (lf 3408249) (lf 13892837519) (lf 13892837519)) (node (lf 1482931) (lf 837768494254080052) (lf 1482931) (lf 1482931)) (node (lf 14027432137) (lf 5903651732698609958920) (lf 14027432137) (lf 14027432137)) (node (lf 16980549861) (lf 8781587036667273412678) (lf 16980549861) (lf 16980549861))) (node (node (lf 10671562903) (lf 107212987891742) (lf 10671562903) (lf 10671562903)) (node (lf 4228341787) (lf 12013633548) (lf 4228341787) (lf 4228341787)) (node (lf 123159531028632) (lf 6936696424625011425292) (lf 123159531028632) (lf 123159531028632)) (lf 1720444884832141374)) (node (node (lf 51131384569877) (lf 900827140743299136) (lf 51131384569877) (lf 51131384569877)) (node (lf 12819325087) (lf 936833390257528858) (lf 12819325087) (lf 12819325087)) (node (lf 7852564549) (lf 108861181181966) (lf 7852564549) (lf 7852564549)) (lf 3440927))) (node (node (node (lf 4764852231) (lf 3359063) (lf 4764852231) (lf 4764852231)) (node (lf 15503581351) (lf 1026915283510263836) (lf 15503581351) (lf 15503581351)) (node (lf 876635) (lf 1062963868517138483) (lf 876635) (lf 876635)) (node (lf 140203773255855) (lf 8117450185926272122912) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1204243) (lf 3408255) (lf 1204243) (lf 1204243)) (node (lf 1098981675319574676) (lf 693629112828510216) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1744981) (lf 7231970428395444469768) (lf 1744981) (lf 1744981)) (node (lf 206716307161144) (lf 130857722298476) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 84122774184073) (lf 107214867365946) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738221977629) (lf 846775145766289422) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725987057755) (lf 8781532961585907662860) (lf 68725987057755) (lf 68725987057755)) (lf 3227907)) (node (node (lf 121506572181645) (lf 1035937878545055816) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559201) (lf 936836688792412192) (lf 12953559201) (lf 12953559201)) (node (lf 15504007367) (lf 8781343814799604269076) (lf 15504007367) (lf 15504007367)) (lf 3162411))) (node (node (node (lf 9740205152082650513412) (lf 3514795) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12684992653) (lf 900805695434719260) (lf 12684992653) (lf 12684992653)) (node (lf 8634058124478226382986) (lf 15972884590) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 974931) (lf 8781713116566119088160) (lf 974931) (lf 974931))) (node (node (lf 46730922074131) (lf 1134990677303123992) (lf 46730922074131) (lf 46730922074131)) (node (lf 2023609) (lf 990866690986631176) (lf 2023609) (lf 2023609)) (node (lf 14832804037) (lf 8117504215927661133832) (lf 14832804037) (lf 14832804037)) (lf 16846250171)) (node (node (lf 50031738740763) (lf 878307492130979886) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115557138605) (lf 806229005626982420) (lf 106115557138605) (lf 106115557138605)) (node (lf 8265136760400524181660) (lf 5903624714399380570126) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3195149)) (node (node (lf 88521357615255) (lf 1135024766928781398) (lf 88521357615255) (lf 88521357615255)) (node (lf 11953940559313576148996) (lf 891816092325429308) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315742819) (lf 8707745989688981749780) (lf 7315742819) (lf 7315742819)) (lf 3408183))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 155653) (lf 155653)) (node (lf 720663361889681550) (lf 125357412712548) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 7822338331541218279556) (lf 12616958003) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 876643) (lf 8781541973183208931348) (lf 876643) (lf 876643))) (node (node (lf 13490004103) (lf 3408231) (lf 13490004103) (lf 13490004103)) (node (lf 1433647) (lf 1134992876326748188) (lf 1433647) (lf 1433647)) (node (lf 14832738501) (lf 6936606350433440595976) (lf 14832738501) (lf 14832738501)) (node (lf 679987) (lf 108864268189756) (lf 679987) (lf 679987))) (node (node (lf 46732801155093) (lf 878297595318222876) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564823) (lf 9127780360) (lf 1564823) (lf 1564823)) (node (lf 16443416725) (lf 8707854069482969071624) (lf 16443416725) (lf 16443416725)) (lf 68727732019261)) (node (node (lf 10404369013426366930962) (lf 1026927929101942830) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 139101174472861) (lf 882803943187972116) (lf 139101174472861) (lf 139101174472861)) (node (lf 1843297) (lf 81373390077966) (lf 1843297) (lf 1843297)) (lf 3162383))) (node (node (node (lf 1597587) (lf 3293509) (lf 1597587) (lf 1597587)) (node (lf 10625756967207516225560) (lf 8264843990133075312664) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1646665) (lf 1071964470836232243) (lf 1646665) (lf 1646665)) (node (lf 1639378441600868452) (lf 8707583863400931000346) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 11611119757) (lf 3506545) (lf 11611119757) (lf 11611119757)) (node (lf 1433773) (lf 900822191598796858) (lf 1433773) (lf 1433773)) (node (lf 16040714439) (lf 78074452492296) (lf 16040714439) (lf 16040714439)) (node (lf 8389599349) (lf 8707800059272789360708) (lf 8389599349) (lf 8389599349))) (node (node (lf 7822230220957885309074) (lf 1144021518205829148) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8120639513) (lf 1112492471449255948) (lf 8120639513) (lf 8120639513)) (node (lf 15101255833) (lf 7674512144379207122956) (lf 15101255833) (lf 15101255833)) (lf 16980549821)) (node (node (lf 33537051025421) (lf 878307492936286266) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228341807) (lf 1062947928283119636) (lf 4228341807) (lf 4228341807)) (node (lf 15772459235) (lf 7305757407988951777294) (lf 15772459235) (lf 15772459235)) (lf 3375385))) (node (node (node (lf 13221568645) (lf 3342667) (lf 13221568645) (lf 13221568645)) (node (lf 160535408967720) (lf 8264852999531353325596) (lf 160535408967720) (lf 160535408967720)) (node (lf 14027399365) (lf 1062958371697426502) (lf 14027399365) (lf 14027399365)) (node (lf 62129856700463) (lf 8707854079378573721626) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1319055) (lf 3539321) (lf 1319055) (lf 1319055)) (node (lf 3825639445) (lf 900825486107148352) (lf 3825639445) (lf 3825639445)) (node (lf 6107603027) (lf 84671522357256) (lf 6107603027) (lf 6107603027)) (node (lf 16443416757) (lf 130855172161606) (lf 16443416757) (lf 16443416757))) (node (node (lf 7895918115861830975622) (lf 878304193193394216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1126004373065261234) (lf 1062926485860220940) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6107586587) (lf 87970325725196) (lf 6107586587) (lf 6107586587)) (lf 17114833121)) (node (node (lf 86322065875085) (lf 1026927930309902400) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 12013748250) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 120955809267726) (lf 16443613413) (lf 16443613413)) (lf 3326241))) (node (node (node (lf 10134610055) (lf 3539287) (lf 10134610055) (lf 10134610055)) (node (lf 3825541129) (lf 7084360458003596869660) (lf 3825541129) (lf 3825541129)) (node (lf 1925325) (lf 14764703795) (lf 1925325) (lf 1925325)) (node (lf 1144045712428351662) (lf 8117459193125526880288) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 5570256915) (lf 878300893584719896) (lf 5570256915) (lf 5570256915)) (node (lf 516147) (lf 1112477078017802248) (lf 516147) (lf 516147)) (node (lf 64327135043605) (lf 7305793433487435923464) (lf 64327135043605) (lf 64327135043605)) (lf 8523833435)) (node (node (lf 10805780629) (lf 117660831809622) (lf 10805780629) (lf 10805780629)) (node (lf 11658900734477227950108) (lf 891811142040076302) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 68725718556701) (lf 8781541968785162420236) (lf 68725718556701) (lf 68725718556701)) (lf 3326211)) (node (node (lf 8117414157133615939732) (lf 1008922877850550356) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 565315) (lf 990890335050367008) (lf 565315) (lf 565315)) (node (lf 15504023753) (lf 8117288049742616723476) (lf 15504023753) (lf 15504023753)) (lf 3359023)))) (node (node (node (node (lf 548883) (lf 3522875) (lf 548883) (lf 548883)) (node (lf 1318945) (lf 1135032463510175844) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 1062952874139287612) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 8781587009179482718228) (lf 16846266603) (lf 16846266603))) (node (node (lf 11342651529) (lf 3539303) (lf 11342651529) (lf 11342651529)) (node (lf 7449600047) (lf 900814494077878302) (lf 7449600047) (lf 7449600047)) (node (lf 14832738445) (lf 8117197971152999383048) (lf 14832738445) (lf 14832738445)) (node (lf 2007267) (lf 8707854098070271393852) (lf 2007267) (lf 2007267))) (node (node (lf 83418980840616371656237074) (lf 900805696709787676) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 2023575) (lf 1071955126732570632) (lf 2023575) (lf 2023575)) (node (lf 9003002017000365523092) (lf 8781713103371979554824) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14020088513050675347548)) (node (node (lf 8043492070650799079562) (lf 1135014320159031342) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139100905906333) (lf 1112497969544347668) (lf 139100905906333) (lf 139100905906333)) (node (lf 1843421) (lf 7231817309306648477710) (lf 1843421) (lf 1843421)) (lf 3293455))) (node (node (node (lf 872488965) (lf 3227975) (lf 872488965) (lf 872488965)) (node (lf 106113677910169) (lf 756688307798474776) (lf 106113677910169) (lf 106113677910169)) (node (lf 44535120437257) (lf 936857579513495603) (lf 44535120437257) (lf 44535120437257)) (node (lf 1135037413930598604) (lf 8707709964190497603610) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 25840603750407) (lf 3424627) (lf 25840603750407) (lf 25840603750407)) (node (lf 1581229) (lf 117659287879766) (lf 1581229) (lf 1581229)) (node (lf 1712209) (lf 6936642379230459625480) (lf 1712209) (lf 1712209)) (node (lf 8389566565) (lf 8781641078763290329156) (lf 8389566565) (lf 8389566565))) (node (node (lf 1237015) (lf 900806796221415454) (lf 1237015) (lf 1237015)) (node (lf 12953526425) (lf 936825693676134412) (lf 12953526425) (lf 12953526425)) (node (lf 14295834777) (lf 5903651734897633214476) (lf 14295834777) (lf 14295834777)) (lf 139104664527069)) (node (node (lf 33537319477269) (lf 1026922978950807610) (lf 33537319477269) (lf 33537319477269)) (node (lf 8523341871) (lf 720660606197432346) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 8781496933888400261134) (lf 1876069) (lf 1876069)) (lf 3490073))) (node (node (node (lf 882786900221427845) (lf 3260753) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1315106070263562244) (lf 6641584557038233780252) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 1712329) (lf 990906279244038224) (lf 1712329) (lf 1712329)) (node (lf 110621361578709332567834702) (lf 8781713113267584204826) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1319053) (lf 3375485) (lf 1319053) (lf 1319053)) (node (lf 103916265447573) (lf 98416223772692) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107586579) (lf 7231844327605877866504) (lf 6107586579) (lf 6107586579)) (node (lf 974951) (lf 8781641085360360095824) (lf 974951) (lf 974951))) (node (node (lf 18143619751945) (lf 1026913083346157608) (lf 18143619751945) (lf 18143619751945)) (node (lf 1548349) (lf 666610813599121422) (lf 1548349) (lf 1548349)) (node (lf 16846135515) (lf 7305757406889440149516) (lf 16846135515) (lf 16846135515)) (lf 17047716064)) (node (node (lf 121506572230797) (lf 107215269593152) (lf 121506572230797) (lf 121506572230797)) (node (lf 1441187619047702560) (lf 1112519960179884058) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1099008066820260036) (lf 130851414065166) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3260709))) (node (node (node (lf 13356032135) (lf 3244381) (lf 13356032135) (lf 13356032135)) (node (lf 1515689) (lf 7084387479601361141788) (lf 1515689) (lf 1515689)) (node (lf 1925327) (lf 1112518865097424988) (lf 1925327) (lf 1925327)) (node (lf 202317723713644) (lf 114359947362336) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 14161191059) (lf 954870333587488792) (lf 14161191059) (lf 14161191059)) (node (lf 319511) (lf 882803942382665736) (lf 319511) (lf 319511)) (node (lf 12544308434414017740820) (lf 8707745983091911983112) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 17114833147)) (node (node (lf 12416458905) (lf 126456924831846) (lf 12416458905) (lf 12416458905)) (node (lf 139101174472891) (lf 990869989521514510) (lf 139101174472891) (lf 139101174472891)) (node (lf 12839492372788973043740) (lf 8781587004781436207116) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3383707)) (node (node (lf 1302559) (lf 116561319755860) (lf 1302559) (lf 1302559)) (node (lf 1614019) (lf 16577200160) (lf 1614019) (lf 1614019)) (node (lf 15436906696) (lf 7305757411287486660628) (lf 15436906696) (lf 15436906696)) (lf 3375413)))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 1204357) (lf 1204357)) (node (lf 53328528793625) (lf 1135033563021803622) (lf 53328528793625) (lf 53328528793625)) (node (lf 98531217821732469624815622) (lf 936856486645727300) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129722712165) (lf 129752305074196) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 1155211) (lf 3309933) (lf 1155211) (lf 1155211)) (node (lf 11142328850567594819598) (lf 900806794409476126) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7449747535) (lf 5460875831733246869512) (lf 7449747535) (lf 7449747535)) (node (lf 2056419) (lf 8781713131959281877052) (lf 2056419) (lf 2056419))) (node (node (lf 99516339626131) (lf 1008913529384468508) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825639465) (lf 1112470481216372748) (lf 3825639465) (lf 3825639465)) (node (lf 1540295949585793046) (lf 7305550241306580729868) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 14020088509751603462204)) (node (node (lf 1286173) (lf 900827139937992756) (lf 1286173) (lf 1286173)) (node (lf 9298023808194401632412) (lf 1112503467102568468) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1843409) (lf 8707556835206096961550) (lf 1843409) (lf 1843409)) (lf 3490067))) (node (node (node (lf 1409392645) (lf 3424585) (lf 1409392645) (lf 1409392645)) (node (lf 12953329821) (lf 810731503863889944) (lf 12953329821) (lf 12953329821)) (node (lf 13490512069) (lf 990900775847247923) (lf 13490512069) (lf 13490512069)) (node (lf 1135037413527748780) (lf 8707745992987516633114) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1216014783430770703) (lf 3228021) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 434227) (lf 8486403089496225153070) (lf 434227) (lf 434227)) (node (lf 1513271052884099144) (lf 8117233999950018412552) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 7852564533) (lf 8117504250012521594950) (lf 7852564533) (lf 7852564533))) (node (node (lf 2080563219) (lf 1026927928028200990) (lf 2080563219) (lf 2080563219)) (node (lf 4228358203) (lf 990890333708189708) (lf 4228358203) (lf 4228358203)) (node (lf 123159665344664) (lf 8117261023746805940236) (lf 123159665344664) (lf 123159665344664)) (lf 9335178535360133824700)) (node (node (lf 51131384602653) (lf 107214866939962) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953575583) (lf 882803943590625306) (lf 12953575583) (lf 12953575583)) (node (lf 64328745918533) (lf 8707745986390446866446) (lf 64328745918533) (lf 64328745918533)) (lf 3277083))) (node (node (node (lf 2617319431) (lf 3391829) (lf 2617319431) (lf 2617319431)) (node (lf 6912598055) (lf 864785696924631068) (lf 6912598055) (lf 6912598055)) (node (lf 876623) (lf 13960110160) (lf 876623) (lf 876623)) (node (lf 140203773485231) (lf 8707709967489032486944) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1712265) (lf 3539325) (lf 1712265) (lf 1712265)) (node (lf 1098981675520925874) (lf 806222407751811080) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14698602707) (lf 87970057289736) (lf 14698602707) (lf 14698602707)) (node (lf 2023639) (lf 129757136912476) (lf 2023639) (lf 2023639))) (node (node (lf 10330428900450345598996) (lf 1135014319756378152) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33539064504349) (lf 806232303759261710) (lf 33539064504349) (lf 33539064504349)) (node (lf 1126020867820241050) (lf 8117450174931155845132) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 16913268928)) (node (node (lf 121506840682637) (lf 963880284506996808) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953575613) (lf 1112492472791433248) (lf 12953575613) (lf 12953575613)) (node (lf 13208400242012121219110) (lf 7674539170375017906196) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424553))) (node (node (node (lf 40134926082057) (lf 3318163) (lf 40134926082057) (lf 40134926082057)) (node (lf 163834346553390) (lf 9298023790048298139676) (lf 163834346553390) (lf 163834346553390)) (node (lf 1925339) (lf 16577822828) (lf 1925339) (lf 1925339)) (node (lf 958563) (lf 8781641058972081029152) (lf 958563) (lf 958563))) (node (node (lf 1220629) (lf 83570400452632) (lf 1220629) (lf 1220629)) (node (lf 1564857) (lf 1112497968739041288) (lf 1564857) (lf 1564857)) (node (lf 14295916693) (lf 108860778528776) (lf 14295916693) (lf 14295916693)) (lf 17114816747)) (node (node (lf 17044376608787) (lf 139651064365182) (lf 17044376608787) (lf 17044376608787)) (node (lf 103916399599773) (lf 9530433550) (lf 103916399599773) (lf 103916399599773)) (node (lf 139103053717661) (lf 129751768203276) (lf 139103053717661) (lf 139103053717661)) (lf 3227913)) (node (node (lf 17044242358287) (lf 1035945575126450262) (lf 17044242358287) (lf 17044242358287)) (node (lf 1613893) (lf 1071955128343183392) (lf 1613893) (lf 1613893)) (node (lf 15302459560) (lf 7674728321559367811092) (lf 15302459560) (lf 15302459560)) (lf 3506485)))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 1204359) (lf 1204359)) (node (lf 53330676293657) (lf 139651063988336) (lf 53330676293657) (lf 53330676293657)) (node (lf 7896134315035445444742) (lf 13154312260) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13429788193594314408036) (lf 7231844337501482516506) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 147336437276676) (lf 3375473) (lf 147336437276676) (lf 147336437276676)) (node (lf 16040583343) (lf 864790096044884020) (lf 16040583343) (lf 16040583343)) (node (lf 7449731087) (lf 7231763262812585050120) (lf 7449731087) (lf 7449731087)) (node (lf 1859763) (lf 8707755023276515573828) (lf 1859763) (lf 1859763))) (node (node (lf 99516339626117) (lf 85769423708188) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362543129) (lf 1112477078286237708) (lf 4362543129) (lf 4362543129)) (node (lf 1108003719927611542) (lf 5682263784414951669772) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 139105067180253)) (node (node (lf 51129505521691) (lf 1035935128759353396) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362592315) (lf 9932529684) (lf 4362592315) (lf 4362592315)) (node (lf 7181475939) (lf 87970459942926) (lf 7181475939) (lf 7181475939)) (lf 3227925))) (node (node (node (lf 4630683653) (lf 3195211) (lf 4630683653) (lf 4630683653)) (node (lf 8265006124671624773784) (lf 6641539521041959993372) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1646791) (lf 13289021510) (lf 1646791) (lf 1646791)) (node (lf 69826572574823) (lf 8117504225823265783834) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7600842271574514024582) (lf 3424633) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1532083) (lf 8412580087702768582708) (lf 1532083) (lf 1532083)) (node (lf 15101206729) (lf 6936669400828223897608) (lf 15101206729) (lf 15101206729)) (node (lf 16980549845) (lf 120959567364166) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429659287) (lf 1135014319085289502) (lf 14429659287) (lf 14429659287)) (node (lf 94905178124558541550665754) (lf 9396215820) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794139) (lf 7231844329804901122060) (lf 1794139) (lf 1794139)) (lf 17114816751)) (node (node (lf 51131384569869) (lf 954870336271843392) (lf 51131384569869) (lf 51131384569869)) (node (lf 17114325179) (lf 936847139119169562) (lf 17114325179) (lf 17114325179)) (node (lf 13134604257418382426180) (lf 8707754993589701623822) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3490079))) (node (node (node (lf 79187223900077411688054791) (lf 3408215) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 15503515783) (lf 94568469889052) (lf 15503515783) (lf 15503515783)) (node (lf 1486246157188972610) (lf 1062963873282097232) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1144045712696983758) (lf 107762877497376) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1543675923) (lf 3441023) (lf 1543675923) (lf 1543675923)) (node (lf 466995) (lf 806229004821676040) (lf 466995) (lf 466995)) (node (lf 51132995625029) (lf 7305757404690416893960) (lf 51132995625029) (lf 51132995625029)) (lf 2056315)) (node (node (lf 10268893333) (lf 105564659540032) (lf 10268893333) (lf 10268893333)) (node (lf 68723839311925) (lf 882783596854009870) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725718605909) (lf 7674737324360576057356) (lf 68725718605909) (lf 68725718605909)) (lf 3252619)) (node (node (lf 121508719730837) (lf 109964249923656) (lf 121508719730837) (lf 121508719730837)) (node (lf 1581245) (lf 936847139521822752) (lf 1581245) (lf 1581245)) (node (lf 16040911047) (lf 6936696429023057936404) (lf 16040911047) (lf 16040911047)) (lf 3195179))) (node (node (node (lf 79791760605869319544422404) (lf 3309923) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15906349229) (lf 954848890426392604) (lf 15906349229) (lf 15906349229)) (node (lf 14027432133) (lf 16577839214) (lf 14027432133) (lf 14027432133)) (node (lf 1007715) (lf 7305793462074738245692) (lf 1007715) (lf 1007715))) (node (node (lf 29139004465171) (lf 1135014318682636312) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564851) (lf 990890333439754248) (lf 1564851) (lf 1564851)) (node (lf 16443482325) (lf 114358336749576) (lf 16443482325) (lf 16443482325)) (lf 16846119099)) (node (node (lf 50031738707987) (lf 900827139535339566) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115557138589) (lf 720657307662549012) (lf 106115557138589) (lf 106115557138589)) (node (lf 9298167940976811344028) (lf 7231790287708884205582) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3244301)) (node (node (lf 105014166282395) (lf 1026943869671735392) (lf 105014166282395) (lf 105014166282395)) (node (lf 11953940565910645915652) (lf 1112497972228702268) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8255283307) (lf 7674737328758622568468) (lf 8255283307) (lf 8255283307)) (lf 3424567))))) (node (node (node (node (node (lf 548869) (lf 3391803) (lf 548869) (lf 548869)) (node (lf 855771900802187414) (lf 125353654681700) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 8412634141899923931268) (lf 12617932860) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1007723) (lf 8117504222524730900500) (lf 1007723) (lf 1007723))) (node (node (lf 10268778629) (lf 3424615) (lf 10268778629) (lf 10268778629)) (node (lf 3154436111) (lf 774711505487986718) (lf 3154436111) (lf 3154436111)) (node (lf 15906480325) (lf 7231754255613330292744) (lf 15906480325) (lf 15906480325)) (node (lf 111830139851395718072385586) (lf 8781541995173441486908) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 46732801187861) (lf 878300893853155356) (lf 46732801187861) (lf 46732801187861)) (node (lf 2023615) (lf 16577003528) (lf 2023615) (lf 2023615)) (node (lf 134705007206597) (lf 8781641045777941495816) (lf 134705007206597) (lf 134705007206597)) (lf 68727731888189)) (node (node (lf 102815008792731) (lf 1035935128356700206) (lf 102815008792731) (lf 102815008792731)) (node (lf 103915996946589) (lf 1112496870032703508) (lf 103915996946589) (lf 103915996946589)) (node (lf 53332555735073) (lf 8707529813608332689422) (lf 53332555735073) (lf 53332555735073)) (lf 3211535))) (node (node (node (lf 1597603) (lf 3342661) (lf 1597603) (lf 1597603)) (node (lf 10625756967207516209176) (lf 774706007527112728) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 44535120453701) (lf 1071964475467087940) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307900350637) (lf 7231970438291049119770) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 95118293049477) (lf 3539313) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433769) (lf 1135009372222488634) (lf 1433769) (lf 1433769)) (node (lf 13893165199) (lf 8707502788712033533960) (lf 13893165199) (lf 13893165199)) (node (lf 8121131109) (lf 8781587035567761784900) (lf 8121131109) (lf 8121131109))) (node (node (lf 7822230218758660702340) (lf 94568604327966) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526453) (lf 882803942651101196) (lf 12953526453) (lf 12953526453)) (node (lf 14430052505) (lf 8117234002149041668108) (lf 14430052505) (lf 14430052505)) (lf 16980484317)) (node (node (lf 51129237069837) (lf 900827140340645946) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228341791) (lf 1062930883906732052) (lf 4228341791) (lf 4228341791)) (node (lf 15369789603) (lf 8117414147233648443406) (lf 15369789603) (lf 15369789603)) (lf 3408153))) (node (node (node (lf 10000375941) (lf 3178833) (lf 10000375941) (lf 10000375941)) (node (lf 160535408869380) (lf 711654510547943452) (lf 160535408869380) (lf 160535408869380)) (node (lf 1646789) (lf 1071965574978715718) (lf 1646789) (lf 1646789)) (node (lf 61030076833839) (lf 8781641055673546145818) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1712271) (lf 3187075) (lf 1712271) (lf 1712271)) (node (lf 4094074901) (lf 1135012667536048192) (lf 4094074901) (lf 4094074901)) (node (lf 5704933395) (lf 8707556831907562078216) (lf 5704933395) (lf 5704933395)) (node (lf 1135041811574325428) (lf 8781713137456840015942) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1253401) (lf 878307491728326696) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029082) (lf 1071933684510515212) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8255135771) (lf 8707583855704349605900) (lf 8255135771) (lf 8255135771)) (lf 17114833089)) (node (node (lf 103914386186389) (lf 1035935129564659776) (lf 103914386186389) (lf 103914386186389)) (node (lf 11806208975238779568160) (lf 16577151002) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906676933) (lf 8707854072781503954958) (lf 15906676933) (lf 15906676933)) (lf 3178789))) (node (node (node (lf 11208351879) (lf 3539291) (lf 11208351879) (lf 11208351879)) (node (lf 1333096278779019272) (lf 7379508363183486566428) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1679499) (lf 14765416540) (lf 1679499) (lf 1679499)) (node (lf 9372022478413690945710) (lf 108862389141536) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 82814444134824463330082835) (lf 878304192119652376) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 417831) (lf 846751500763291656) (lf 417831) (lf 417831)) (node (lf 12544308438262509879364) (lf 7674728314962298044424) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 8523833403)) (node (node (lf 10268876937) (lf 123158389948512) (lf 10268876937) (lf 10268876937)) (node (lf 11658900736126696718364) (lf 1112497969141694478) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 12839492374438441861204) (lf 8117504218126684389388) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3416479)) (node (node (lf 8117414157133615939724) (lf 1026937276360065108) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 581699) (lf 1112510064977739808) (lf 581699) (lf 581699)) (node (lf 15504023721) (lf 87970862596116) (lf 15504023721) (lf 15504023721)) (lf 3408175)))) (node (node (node (node (lf 1161964988953313284) (lf 3309885) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 18144022470681) (lf 1144039659006836836) (lf 18144022470681) (lf 18144022470681)) (node (lf 56630687899719) (lf 1071960072789655603) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040943843) (lf 120956211920916) (lf 16040943843) (lf 16040943843))) (node (node (lf 13490135177) (lf 3178861) (lf 13490135177) (lf 13490135177)) (node (lf 7449468943) (lf 1026915283644481566) (lf 7449468943) (lf 7449468943)) (node (lf 15906480269) (lf 76974940848136) (lf 15906480269) (lf 15906480269)) (node (lf 2007251) (lf 8781641074365243818044) (lf 2007251) (lf 2007251))) (node (node (lf 83418980840616371454885892) (lf 900827138327379996) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9076653869361316282518) (lf 1112519958971924488) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1761367) (lf 5460875833932270125068) (lf 1761367) (lf 1761367)) (lf 14020088513050675347516)) (node (node (lf 8043618172539944263818) (lf 1144021519413788718) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 7084401006900703232156) (lf 936830091722645524) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15101304993) (lf 7305604285601620901902) (lf 15101304993) (lf 15101304993)) (lf 3326223))) (node (node (node (lf 1409359877) (lf 3342663) (lf 1409359877) (lf 1409359877)) (node (lf 123705863954585) (lf 900814493675225112) (lf 123705863954585) (lf 123705863954585)) (node (lf 1477224663142154308) (lf 936857586157355078) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1135037413930598572) (lf 7674728324857902694426) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1215997190170861574) (lf 3473779) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1581225) (lf 123156846018656) (lf 1581225) (lf 1581225)) (node (lf 62128917192777) (lf 7231790284410349322248) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389566549) (lf 129755526299716) (lf 8389566549) (lf 8389566549))) (node (node (lf 1677910035) (lf 900827138461597726) (lf 1677910035) (lf 1677910035)) (node (lf 12416524441) (lf 936847138179645452) (lf 12416524441) (lf 12416524441)) (node (lf 15101141145) (lf 6936669403027247153164) (lf 15101141145) (lf 15101141145)) (lf 139104664527037)) (node (node (lf 51129505521685) (lf 1026927929907249210) (lf 51129505521685) (lf 51129505521685)) (node (lf 8523341855) (lf 806232304564568090) (lf 8523341855) (lf 8523341855)) (node (lf 59930162520133) (lf 7674728318260832927758) (lf 59930162520133) (lf 59930162520133)) (lf 3522841))) (node (node (node (lf 1105927) (lf 3293521) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 6862945485923151052828) (lf 1368103) (lf 1368103)) (node (lf 14027399305) (lf 990906275217506384) (lf 14027399305) (lf 14027399305)) (node (lf 110620845065368920025317422) (lf 7231970441589584003104) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1712269) (lf 3391869) (lf 1712269) (lf 1712269)) (node (lf 134702591025301) (lf 135804450734131) (lf 134702591025301) (lf 134702591025301)) (node (lf 102157552558725185994768402) (lf 7305631303900850290696) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 974935) (lf 129756331606096) (lf 974935) (lf 974935))) (node (node (lf 31338296188949) (lf 1026927928699289640) (lf 31338296188949) (lf 31338296188949)) (node (lf 35738222026805) (lf 806225706689396750) (lf 35738222026805) (lf 35738222026805)) (node (lf 14832853147) (lf 8117414146134136815628) (lf 14832853147) (lf 14832853147)) (lf 17047716032)) (node (node (lf 121508719730843) (lf 1135014321366990912) (lf 121508719730843) (lf 121508719730843)) (node (lf 1441187619047669792) (lf 846764694902824992) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1892455) (lf 8781713106670514438158) (lf 1892455) (lf 1892455)) (lf 3309861))) (node (node (node (lf 7305658333200028598407) (lf 3277149) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1384585) (lf 837755300114546716) (lf 1384585) (lf 1384585)) (node (lf 1695883) (lf 1071977664975962163) (lf 1695883) (lf 1695883)) (node (lf 1657386792662171728) (lf 8707800039481580060704) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10403111059) (lf 1026904287253135384) (lf 10403111059) (lf 10403111059)) (node (lf 974871) (lf 1112496869227397128) (lf 974871) (lf 974871)) (node (lf 12544308438262509764628) (lf 8781532959386884407304) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 16980599019)) (node (node (lf 12416393353) (lf 13087637616) (lf 12416393353) (lf 12416393353)) (node (lf 103916399665325) (lf 990890333842407438) (lf 103916399665325) (lf 103916399665325)) (node (lf 12839492374438441811996) (lf 120955675049996) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3490055)) (node (node (lf 18144022454287) (lf 1135023667417153620) (lf 18144022454287) (lf 18144022454287)) (node (lf 1630403) (lf 1062937480237834272) (lf 1630403) (lf 1630403)) (node (lf 15436906664) (lf 8117414150532183326740) (lf 15436906664) (lf 15436906664)) (lf 3391797)))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 1335429) (lf 1335429)) (node (lf 53330676293663) (lf 1144040762276560998) (lf 53330676293663) (lf 53330676293663)) (node (lf 98531217821735768159698950) (lf 1112503470323793988) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68727060930667) (lf 130851816718356) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1171595) (lf 3342701) (lf 1171595) (lf 1171595)) (node (lf 11745419407) (lf 94569275260968) (lf 11745419407) (lf 11745419407)) (node (lf 5436465167) (lf 5682236760618164142088) (lf 5436465167) (lf 5436465167)) (node (lf 2056403) (lf 7674737355146901635140) (lf 2056403) (lf 2056403))) (node (node (lf 86321931657349) (lf 1026906486276390940) (lf 86321931657349) (lf 86321931657349)) (node (lf 3825639449) (lf 720652909616037900) (lf 3825639449) (lf 3825639449)) (node (lf 14430134471) (lf 7674485122781442850828) (lf 14430134471) (lf 14430134471)) (lf 16980599021)) (node (node (lf 18143888236565) (lf 954870335466537012) (lf 18143888236565) (lf 18143888236565)) (node (lf 9298010295745849426076) (lf 990873288056397844) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15101206689) (lf 6936696425724523053070) (lf 15101206689) (lf 15101206689)) (lf 3522835))) (node (node (node (lf 106501) (lf 3457353) (lf 106501) (lf 106501)) (node (lf 15100813469) (lf 954846691403137048) (lf 15100813469) (lf 15100813469)) (node (lf 110514274869385) (lf 990900781685899334) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 8117459189826991996954) (lf 1957999) (lf 1957999))) (node (node (lf 10671480967) (lf 3252619) (lf 10671480967) (lf 10671480967)) (node (lf 483379) (lf 900815590502498350) (lf 483379) (lf 483379)) (node (lf 1513271053890756686) (lf 81372987424776) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7852433461) (lf 114362497499206) (lf 7852433461) (lf 7852433461))) (node (node (lf 5838659603) (lf 86870747643934) (lf 5838659603) (lf 5838659603)) (node (lf 4094124059) (lf 1112510063635562508) (lf 4094124059) (lf 4094124059)) (node (lf 117661972889752) (lf 84671790792716) (lf 117661972889752) (lf 117661972889752)) (lf 2089087)) (node (node (lf 33537050976269) (lf 1135014320964337722) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114341567) (lf 891797393312735258) (lf 17114341567) (lf 17114341567)) (node (lf 7852630117) (lf 8781532962685419290638) (lf 7852630117) (lf 7852630117)) (lf 3293467))) (node (node (node (lf 4764803079) (lf 3473749) (lf 4764803079) (lf 4764803079)) (node (lf 15503532199) (lf 900814493943660572) (lf 15503532199) (lf 15503532199)) (node (lf 745539) (lf 13959618640) (lf 745539) (lf 745539)) (node (lf 140203773452495) (lf 8781496943784004911136) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1712289) (lf 3359103) (lf 1712289) (lf 1712289)) (node (lf 9002857885867424759956) (lf 1112467182413004808) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 8707583853505326350344) (lf 14430134419) (lf 14430134419)) (node (lf 206716307161204) (lf 130856648556636) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10330428896601853558792) (lf 107214062059566) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570860085) (lf 1112477078420455438) (lf 68723570860085) (lf 68723570860085)) (node (lf 1810525) (lf 107761535320076) (lf 1810525) (lf 1810525)) (lf 3162371)) (node (node (lf 121508719763613) (lf 1008916280780783688) (lf 121508719763613) (lf 121508719763613)) (node (lf 1581247) (lf 1112496870838009888) (lf 1581247) (lf 1581247)) (node (lf 13208400238163494748198) (lf 8117261028144852451348) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3457321))) (node (node (node (lf 9740061028098481635332) (lf 3375457) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 19999309882) (lf 7822320292945868685340) (lf 19999309882) (lf 19999309882)) (node (lf 1794187) (lf 15972810803) (lf 1794187) (lf 1794187)) (node (lf 958547) (lf 129753110380576) (lf 958547) (lf 958547))) (node (node (lf 15944596496403) (lf 107212585173016) (lf 15944596496403) (lf 15944596496403)) (node (lf 1515687) (lf 936847137911209992) (lf 1515687) (lf 1515687)) (node (lf 121510330785989) (lf 8707754990291166740488) (lf 121510330785989) (lf 121510330785989)) (lf 17114816731)) (node (node (lf 32437673615379) (lf 878300895061114926) (lf 32437673615379) (lf 32437673615379)) (node (lf 139100906021037) (lf 16577052686) (lf 139100906021037) (lf 139100906021037)) (node (lf 139103053652125) (lf 130851279847436) (lf 139103053652125) (lf 139103053652125)) (lf 3326217)) (node (node (lf 10551816850933027127318) (lf 117660831318102) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 55531042054213) (lf 1071944680231256096) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925227) (lf 8117450179329202356244) (lf 1925227) (lf 1925227)) (lf 3522869)))) (node (node (node (node (lf 1335431) (lf 3195205) (lf 1335431) (lf 1335431)) (node (lf 10625612834976808796184) (lf 138551552344184) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8486430125394151096454) (lf 16577495108) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1639371844329750628) (lf 7674566195271317061658) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 17985282052) (lf 3441009) (lf 17985282052) (lf 17985282052)) (node (lf 16040452239) (lf 1026919682630516788) (lf 16040452239) (lf 16040452239)) (node (lf 14027448519) (lf 7305550239107557474312) (lf 14027448519) (lf 14027448519)) (node (lf 1728691) (lf 8781541999571487998020) (lf 1728691) (lf 1728691))) (node (node (lf 117110136348821) (lf 107212853608476) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120705081) (lf 846753699786547212) (lf 8120705081) (lf 8120705081)) (node (lf 15101255893) (lf 5903624713299868942348) (lf 15101255893) (lf 15101255893)) (lf 139105067049149)) (node (node (lf 15944730714125) (lf 107214464221236) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592303) (lf 12013699092) (lf 4362592303) (lf 4362592303)) (node (lf 7181492323) (lf 8707583856803861233678) (lf 7181492323) (lf 7181492323)) (lf 3277077))) (node (node (node (lf 565253) (lf 3244363) (lf 565253) (lf 565253)) (node (lf 124256760676515) (lf 6862900449926877265948) (lf 124256760676515) (lf 124256760676515)) (node (lf 13490512009) (lf 13288529990) (lf 13490512009) (lf 13490512009)) (node (lf 62129856897103) (lf 114359544709146) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 9597722761) (lf 3449251) (lf 9597722761) (lf 9597722761)) (node (lf 1466531) (lf 900818889037381684) (lf 1466531) (lf 1466531)) (node (lf 1008921229322191048) (lf 7231817306008113594376) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16980549813) (lf 8707854103567829532742) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429642899) (lf 107213927809064) (lf 14429642899) (lf 14429642899)) (node (lf 105016045559963) (lf 16577036300) (lf 105016045559963) (lf 105016045559963)) (node (lf 6241869907) (lf 7305631306099873546252) (lf 6241869907) (lf 6241869907)) (lf 17114816703)) (node (node (lf 88521223397525) (lf 963877535526600768) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819226783) (lf 990876586591281178) (lf 12819226783) (lf 12819226783)) (node (lf 15906676963) (lf 8781541969884674048014) (lf 15906676963) (lf 15906676963)) (lf 3178785))) (node (node (node (lf 10134560903) (lf 3424599) (lf 10134560903) (lf 10134560903)) (node (lf 8486285992611741450374) (lf 1135001674567352348) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695949) (lf 1062963869255565392) (lf 1695949) (lf 1695949)) (node (lf 1144045712696983726) (lf 8707745996286051516448) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1812111379) (lf 3506559) (lf 1812111379) (lf 1812111379)) (node (lf 516153) (lf 1112473779482869768) (lf 516153) (lf 516153)) (node (lf 46734814781461) (lf 8117414143935113560072) (lf 46734814781461) (lf 46734814781461)) (lf 8523849851)) (node (node (lf 10805780631) (lf 107215270019136) (lf 10805780631) (lf 10805780631)) (node (lf 68723839311901) (lf 882803942785318926) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725987057749) (lf 8117459182130410602508) (lf 68725987057749) (lf 68725987057749)) (lf 3260675)) (node (node (lf 121508719730829) (lf 109964249989192) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953559201) (lf 936836691409895456) (lf 12953559201) (lf 12953559201)) (node (lf 16040911015) (lf 7231844334202947633172) (lf 16040911015) (lf 16040911015)) (lf 3244331))) (node (node (node (lf 9740205152083657170950) (lf 3342691) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 15906218125) (lf 8412724189696705167388) (lf 15906218125) (lf 15906218125)) (node (lf 14832771277) (lf 5239505895649074839560) (lf 14832771277) (lf 14832771277)) (node (lf 1007699) (lf 8117450201319434911804) (lf 1007699) (lf 1007699))) (node (node (lf 46732801122323) (lf 878288799225069596) (lf 46732801122323) (lf 46732801122323)) (node (lf 1466535) (lf 1112510063367127048) (lf 1466535) (lf 1466535)) (node (lf 14832803989) (lf 8707800026287440527368) (lf 14832803989) (lf 14832803989)) (lf 9372081034554964132026)) (node (node (lf 10404224882845128286226) (lf 954870335063883822) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 139101174472885) (lf 846758097833058324) (lf 139101174472885) (lf 139101174472885)) (node (lf 9298167940976811278492) (lf 7305577264003856629774) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3260685)) (node (node (lf 87421577519247) (lf 1026943873429831776) (lf 87421577519247) (lf 87421577519247)) (node (lf 125907840311429) (lf 990895278289027123) (lf 125907840311429) (lf 125907840311429)) (node (lf 893035) (lf 8117459186528457113620) (lf 893035) (lf 893035)) (lf 3473719))))) (node (node (node (node (node (lf 155655) (lf 3440955) (lf 155655) (lf 155655)) (node (lf 855771900802187406) (lf 125357412778084) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 8412670170696942895236) (lf 12617441340) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040960235) (lf 114359142055956) (lf 16040960235) (lf 16040960235))) (node (node (lf 11342520453) (lf 3457383) (lf 11342520453) (lf 11342520453)) (node (lf 7449468967) (lf 810742501530304542) (lf 7449468967) (lf 7449468967)) (node (lf 13758931085) (lf 7305541231908302716936) (lf 13758931085) (lf 13758931085)) (node (lf 2023669) (lf 114361826410556) (lf 2023669) (lf 2023669))) (node (node (lf 83417800140907063963435012) (lf 878304192388087836) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1368215) (lf 1062947927477813256) (lf 1368215) (lf 1368215)) (node (lf 121510330671253) (lf 129751499767816) (lf 121510330671253) (lf 121510330671253)) (lf 68727329366109)) (node (node (lf 102815008776339) (lf 107214061568046) (lf 102815008776339) (lf 102815008776339)) (node (lf 139100905971885) (lf 891794094777851924) (lf 139100905971885) (lf 139100905971885)) (node (lf 193520556802080) (lf 8781316789903305113614) (lf 193520556802080) (lf 193520556802080)) (lf 3244303))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10805829789) (lf 711652311524687896) (lf 10805829789) (lf 10805829789)) (node (lf 40136939708425) (lf 1071964471440556100) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127590573) (lf 8117414153830718210074) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7527046286980775231620) (lf 3359091) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1581231) (lf 900825490133680192) (lf 1581231) (lf 1581231)) (node (lf 16040714383) (lf 8781289765007005958152) (lf 16040714383) (lf 16040714383)) (node (lf 8121131093) (lf 120959433146436) (lf 8121131093) (lf 8121131093))) (node (node (lf 7822230220957683957892) (lf 107213927727134) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416622761) (lf 1112496869495832588) (lf 12416622761) (lf 12416622761)) (node (lf 15101239497) (lf 81373255860236) (lf 15101239497) (lf 15101239497)) (lf 16980484285)) (node (node (lf 51131384569883) (lf 954870335869190202) (lf 51131384569883) (lf 51131384569883)) (node (lf 8523341883) (lf 1112518860265586708) (lf 8523341883) (lf 8523341883)) (node (lf 15504007331) (lf 103363622961166) (lf 15504007331) (lf 15504007331)) (lf 3424537))) (node (node (node (lf 13221601413) (lf 3211601) (lf 13221601413) (lf 13221601413)) (node (lf 1315106070263562244) (lf 9297870667660967264284) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 13490495625) (lf 1071965570952183878) (lf 13490495625) (lf 13490495625)) (node (lf 69826438291503) (lf 129752707727386) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1155209) (lf 3219847) (lf 1155209) (lf 1155209)) (node (lf 7852171285) (lf 109959216758856) (lf 7852171285) (lf 7852171285)) (node (lf 6107619411) (lf 8781343808202534502408) (lf 6107619411) (lf 6107619411)) (node (lf 991351) (lf 120960238452816) (lf 991351) (lf 991351))) (node (node (lf 13745439023113) (lf 900827139132686376) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126003273486450842) (lf 1071955127001006092) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12765696388745191374874) (lf 8781370831999322030092) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 17114603713)) (node (node (lf 121506572230805) (lf 105560633008192) (lf 121506572230805) (lf 121506572230805)) (node (lf 1441187619047702584) (lf 1062947928685772826) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547845) (lf 8781641049076476379150) (lf 16443547845) (lf 16443547845)) (lf 3195173))) (node (node (node (lf 13355835527) (lf 3178845) (lf 13355835527) (lf 13355835527)) (node (lf 1384615) (lf 810733702887145500) (lf 1384615) (lf 1384615)) (node (lf 1695939) (lf 16577691740) (lf 1695939) (lf 1695939)) (node (lf 62129856946257) (lf 8707755003485306273824) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10134659219) (lf 878307490654584856) (lf 10134659219) (lf 10134659219)) (node (lf 417815) (lf 846775145363636232) (lf 417815) (lf 417815)) (node (lf 12544200348022960848916) (lf 8117450172732132589576) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 8255135803)) (node (node (lf 12416393365) (lf 125355869429860) (lf 12416393365) (lf 12416393365)) (node (lf 106115557187757) (lf 936826793187762190) (lf 106115557187757) (lf 106115557187757)) (node (lf 12839366271999406669852) (lf 114358605185036) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3514795)) (node (node (lf 8117414155484147122316) (lf 1035944475614822484) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 680003) (lf 10737836064) (lf 680003) (lf 680003)) (node (lf 15503794345) (lf 8707583860102396117012) (lf 15503794345) (lf 15503794345)) (lf 3440943)))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 53328528793629) (lf 126456924340326) (lf 53328528793629) (lf 53328528793629)) (node (lf 98530627489893313900199942) (lf 891820490371940420) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846282987) (lf 8707854076080038838292) (lf 16846282987) (lf 16846282987))) (node (node (lf 13490266249) (lf 3195245) (lf 13490266249) (lf 13490266249)) (node (lf 61026049777679) (lf 94568604106782) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695823) (lf 8707493781512778776584) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 129754989428796) (lf 2007219) (lf 2007219))) (node (node (lf 83418980840616371656237060) (lf 954870333855924252) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1515577) (lf 806222408020246540) (lf 1515577) (lf 1515577)) (node (lf 1540295949585891350) (lf 5903597691702104670220) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 14020088513050675216444)) (node (node (lf 8043618171440365453450) (lf 878304193998700596) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9298023808194401697964) (lf 936847138716516372) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15101305041) (lf 8117261024846317568014) (lf 15101305041) (lf 15101305041)) (lf 3358995))) (node (node (node (lf 73733) (lf 3375433) (lf 73733) (lf 73733)) (node (lf 15100813471) (lf 94568201519128) (lf 15100813471) (lf 15100813471)) (node (lf 1477220814650114056) (lf 936857582130823238) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1067481769849749676) (lf 8117450182627737239578) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1216014782356905990) (lf 3506547) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 105564794618024) (lf 1135032461966671972) (lf 105564794618024) (lf 105564794618024)) (node (lf 12396716473473078771784) (lf 7305577260705321746440) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 8389566517) (lf 130855037943876) (lf 8389566517) (lf 8389566517))) (node (node (lf 2080579607) (lf 954870333990141982) (lf 2080579607) (lf 2080579607)) (node (lf 864792845361676440) (lf 936825696293617676) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 123159665344712) (lf 7231817308207136849932) (lf 123159665344712) (lf 123159665344712)) (lf 139104664395965)) (node (node (lf 33537319477261) (lf 1035935129162006586) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953575611) (lf 846761396367941658) (lf 12953575611) (lf 12953575611)) (node (lf 7315693667) (lf 8117450176030667472910) (lf 7315693667) (lf 7315693667)) (lf 3162395))) (node (node (node (lf 1006706695) (lf 3342673) (lf 1006706695) (lf 1006706695)) (node (lf 3154452519) (lf 810742501396086812) (lf 3154452519) (lf 3154452519)) (node (lf 1646729) (lf 1112510068198965328) (lf 1646729) (lf 1646729)) (node (lf 110621361574202983892762670) (lf 8117414157129253093408) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1319049) (lf 3416479) (lf 1319049) (lf 1319049)) (node (lf 134702859460757) (lf 806221308240166920) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430150867) (lf 7674566185375712411656) (lf 14430150867) (lf 14430150867)) (node (lf 2089207) (lf 130855843250256) (lf 2089207) (lf 2089207))) (node (node (lf 31337759285257) (lf 107213658914856) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738222026781) (lf 806229005224329230) (lf 35738222026781) (lf 35738222026781)) (node (lf 14698569883) (lf 103363488743436) (lf 14698569883) (lf 14698569883)) (lf 139654889996480)) (node (node (lf 103914654638229) (lf 1144021520621748288) (lf 103914654638229) (lf 103914654638229)) (node (lf 1441187618913452064) (lf 846775146974248992) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 61029808365639) (lf 6936669407425293664276) (lf 61029808365639) (lf 61029808365639)) (lf 3326245))) (node (node (node (lf 1122313) (lf 3293533) (lf 1122313) (lf 1122313)) (node (lf 19998916654) (lf 9297996768450533867548) (lf 19998916654) (lf 19998916654)) (node (lf 1794243) (lf 1112519964609069148) (lf 1794243) (lf 1794243)) (node (lf 202317723713616) (lf 8781587015776552484896) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14161240211) (lf 1026927927625547800) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123072213014) (lf 891787497708085256) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832804051) (lf 7674737322161552801800) (lf 14832804051) (lf 14832804051)) (lf 16980599003)) (node (node (lf 6789122479188201341064) (lf 13087637624) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103916399665309) (lf 9529876494) (lf 103916399665309) (lf 103916399665309)) (node (lf 123709890928797) (lf 8707854071681992327180) (lf 123709890928797) (lf 123709890928797)) (lf 3178761)) (node (node (lf 18144022421519) (lf 1144030866671910996) (lf 18144022421519) (lf 18144022421519)) (node (lf 1728707) (lf 1062937480976498720) (lf 1728707) (lf 1728707)) (node (lf 126459139653800) (lf 103364025614356) (lf 126459139653800) (lf 126459139653800)) (lf 3424565)))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 1597573) (lf 1597573)) (node (lf 35736342732825) (lf 13087211632) (lf 35736342732825) (lf 35736342732825)) (node (lf 127008023060679) (lf 990899682174271556) (lf 127008023060679) (lf 127008023060679)) (node (lf 68726792478821) (lf 8781713109969049321492) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1269899) (lf 3285391) (lf 1269899) (lf 1269899)) (node (lf 16040452263) (lf 7084360464600666636328) (lf 16040452263) (lf 16040452263)) (node (lf 7449731143) (lf 5903597689503081414664) (lf 7449731143) (lf 7449731143)) (node (lf 2056371) (lf 8117459212916736180292) (lf 2056371) (lf 2056371))) (node (node (lf 99516339658901) (lf 1026927927893983260) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120639541) (lf 806232303625043980) (lf 8120639541) (lf 8120639541)) (node (lf 14430134423) (lf 78074720927756) (lf 14430134423) (lf 14430134423)) (lf 16980599005)) (node (node (lf 18143888236557) (lf 1026919680415924276) (lf 18143888236557) (lf 18143888236557)) (node (lf 9298023808193998979228) (lf 990890334245060628) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1843361) (lf 7231844330904412749838) (lf 1843361) (lf 1843361)) (lf 3178773))) (node (node (node (lf 4630618117) (lf 3490121) (lf 4630618117) (lf 4630618117)) (node (lf 12953329817) (lf 83570937692184) (lf 12953329817) (lf 12953329817)) (node (lf 14027399367) (lf 1112510067527876678) (lf 14027399367) (lf 14027399367)) (node (lf 62129856929895) (lf 108861986488346) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11745353871) (lf 3375481) (lf 11745353871) (lf 11745353871)) (node (lf 417811) (lf 9371846805035894243374) (lf 417811) (lf 417811)) (node (lf 1513271053890756680) (lf 8781316786604770230280) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 112434676557187076642734132) (lf 8707800060372300988486) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 5838725143) (lf 107212987826206) (lf 5838725143) (lf 5838725143)) (node (lf 8254890043) (lf 9395658764) (lf 8254890043) (lf 8254890043)) (node (lf 123159665246360) (lf 8707556834106585333772) (lf 123159665246360) (lf 123159665246360)) (lf 14093884496544902529086)) (node (node (lf 51129237020685) (lf 1144021520219095098) (lf 51129237020685) (lf 51129237020685)) (node (lf 12819325103) (lf 891811142845382682) (lf 12819325103) (lf 12819325103)) (node (lf 7315693637) (lf 8117459183229922230286) (lf 7315693637) (lf 7315693637)) (lf 3359007))) (node (node (node (lf 1543626759) (lf 3490133) (lf 1543626759) (lf 1543626759)) (node (lf 15503515811) (lf 1008900885000749084) (lf 15503515811) (lf 15503515811)) (node (lf 876611) (lf 16577593424) (lf 876611) (lf 876611)) (node (lf 140203773452463) (lf 7674728328156437577760) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 936836692953890952) (lf 3383707) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 1098979476296319124) (lf 806225706286743560) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8043744303020015894674) (lf 8781370829800298774536) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1693419988264583224) (lf 8781713149551467921500) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10330428900450345598984) (lf 107214464712756) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723570860061) (lf 846754799298174990) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555817045) (lf 8707745985290935238668) (lf 53332555817045) (lf 53332555817045)) (lf 3195139)) (node (node (lf 103914386137229) (lf 1026930679290298440) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559225) (lf 891800691847618592) (lf 12953559225) (lf 12953559225)) (node (lf 16040911075) (lf 84672327663636) (lf 16040911075) (lf 16040911075)) (lf 3506473))) (node (node (node (lf 9740205143286557491204) (lf 3440993) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 163834346553390) (lf 8265042150715703230492) (lf 163834346553390) (lf 163834346553390)) (node (lf 1925259) (lf 15973376110) (lf 1925259) (lf 1925259)) (node (lf 958515) (lf 130852622024736) (lf 958515) (lf 958515))) (node (node (lf 29138736029715) (lf 107212585238552) (lf 29138736029715) (lf 29138736029715)) (node (lf 1515671) (lf 1112503466297262088) (lf 1515671) (lf 1515671)) (node (lf 121510330785941) (lf 8781541966586139164680) (lf 121510330785941) (lf 121510330785941)) (lf 17114816699)) (node (node (lf 50029859659795) (lf 878304193596047406) (lf 50029859659795) (lf 50029859659795)) (node (lf 139100906021021) (lf 1071955127135223822) (lf 139100906021021) (lf 139100906021021)) (node (lf 9298167940976811344076) (lf 8781713105571002810380) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3178765)) (node (node (lf 10551816850382935736334) (lf 117660831383638) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11953868501719538221060) (lf 1112496872717058108) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7449976939) (lf 107762072190996) (lf 7449976939) (lf 7449976939)) (lf 3359031)))) (node (node (node (node (lf 1597575) (lf 3227973) (lf 1597575) (lf 1597575)) (node (lf 10625756950164884652056) (lf 774704908015468568) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8486466154191170060422) (lf 1062957276212330564) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1639378441600868458) (lf 8117288053041151606810) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 17985404941) (lf 3457393) (lf 17985404941) (lf 17985404941)) (node (lf 131404458745999) (lf 1135006073687605300) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040730831) (lf 7674485120582419595272) (lf 16040730831) (lf 16040730831)) (node (lf 9224480056518695862450) (lf 8117504248913009967172) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6641530511650192507012) (lf 107212853674012) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3825541145) (lf 846775145632071692) (lf 3825541145) (lf 3825541145)) (node (lf 14430150809) (lf 6936642381429482881036) (lf 14430150809) (lf 14430150809)) (lf 16980549869)) (node (node (lf 33537051025429) (lf 107214464286772) (lf 33537051025429) (lf 33537051025429)) (node (lf 4362592287) (lf 16577101844) (lf 4362592287) (lf 4362592287)) (node (lf 13060772241828668530754) (lf 8781370833098833657870) (lf 13060772241828668530754) (lf 13060772241828668530754)) (lf 3293461))) (node (node (node (lf 9463472261) (lf 3260747) (lf 9463472261) (lf 9463472261)) (node (lf 6778429481) (lf 7379409283991684235292) (lf 6778429481) (lf 6778429481)) (node (lf 13490512009) (lf 16577511494) (lf 13490512009) (lf 13490512009)) (node (lf 62129856897071) (lf 8707800036183045177370) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1171597) (lf 3473785) (lf 1171597) (lf 1171597)) (node (lf 1466515) (lf 1135006070466281524) (lf 1466515) (lf 1466515)) (node (lf 1728595) (lf 7674539163777948139528) (lf 1728595) (lf 1728595)) (node (lf 16443547861) (lf 8781641079862801956934) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429708439) (lf 878297596123529256) (lf 14429708439) (lf 14429708439)) (node (lf 138001394393243) (lf 1062926485121556492) (lf 138001394393243) (lf 138001394393243)) (node (lf 8255152219) (lf 7674566187574735667212) (lf 8255152219) (lf 8255152219)) (lf 17114718399)) (node (node (lf 103914654638235) (lf 1008913531800387648) (lf 103914654638235) (lf 103914654638235)) (node (lf 17114325167) (lf 990890334647713818) (lf 17114325167) (lf 17114325167)) (node (lf 15369789637) (lf 114358739402766) (lf 15369789637) (lf 15369789637)) (lf 3211553))) (node (node (node (lf 11208302727) (lf 3473751) (lf 11208302727) (lf 11208302727)) (node (lf 1384489) (lf 6641611578635998052380) (lf 1384489) (lf 1384489)) (node (lf 1679555) (lf 1071971068510322768) (lf 1679555) (lf 1679555)) (node (lf 1076488969238724782) (lf 8781532972581023940640) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5570207763) (lf 878287699444989976) (lf 5570207763) (lf 5570207763)) (node (lf 466983) (lf 720650710592782344) (lf 466983) (lf 466983)) (node (lf 64327672045637) (lf 103363220307976) (lf 64327672045637) (lf 64327672045637)) (lf 8389615707)) (node (node (lf 10268893321) (lf 109964250415176) (lf 10268893321) (lf 10268893321)) (node (lf 68723570810909) (lf 1112496869630050318) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555767837) (lf 108861046964236) (lf 53332555767837) (lf 53332555767837)) (lf 3293443)) (node (node (lf 6936696433977169445004) (lf 1135017070347386952) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1581241) (lf 1112503467907874848) (lf 1581241) (lf 1581241)) (node (lf 15503777959) (lf 7305631310497920057364) (lf 15503777959) (lf 15503777959)) (lf 3309867))) (node (node (node (lf 9740205152083657170948) (lf 3457381) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 130304812884109) (lf 1008892085954936860) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906513101) (lf 5682227753418909384712) (lf 15906513101) (lf 15906513101)) (node (lf 1007667) (lf 107764756545596) (lf 1007667) (lf 1007667))) (node (node (lf 29139004497941) (lf 878294296783290396) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466519) (lf 9127223304) (lf 1466519) (lf 1466519)) (node (lf 16443416773) (lf 8781587002582412951560) (lf 16443416773) (lf 16443416773)) (lf 2072701)) (node (node (lf 10404368998033204142098) (lf 1008913530592428078) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 106115557073053) (lf 846775146168942612) (lf 106115557073053) (lf 106115557073053)) (node (lf 9298154428528259072156) (lf 7674512145478718750734) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3293453)) (node (node (lf 105014032031887) (lf 1135030264486920288) (lf 105014032031887) (lf 105014032031887)) (node (lf 125908377182341) (lf 990895284127760444) (lf 125908377182341) (lf 125908377182341)) (node (lf 8255299691) (lf 108861583835156) (lf 8255299691) (lf 8255299691)) (lf 3506487))))))
set_option maxRecDepth 524288 in
private def p33128 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40ce253829d0cbd1de64638778a06300dc2db875a8ef31de404e502b80ba40aa817c5ab04be40b62e685eea057017c1865029912218723bac80f0ee9409e28681450a61409642390070135408e21484b2a043114480fc7090ad1407602a8fc8a037112c29b4f0b85de1a1478587f8a0331ae43994a258296289280bc1fd061940562a4869e9fd73fac24b8ece90df21bc31050138ec21ed2400c2ef103220023d8c8c70f61404680881a703663872808ce69033238ea807c8bb0da940362f985f10b4217827c2c3eb090611240218f84a0170fac23d84029c33386469c8d2d0336353270cce19032e06c47134e199c9e069470c50098ee2401e46387789fef163c25e4eed87de11e244bc2bb1dd921b6436889710413ede384861e8fb33fdc3ec4e1f8e7e3eda1a2c2bb07720d12695cd2b035e06640d98d329a57387c0dd81a71a55387e6a081a31c3d401615d8344a0071a7c30683f108f1221645e8884a003133c34f48a991521a127ffc045038603a409347bb90f21eea7fec869108d223e44788c7108d1e6626c857e8a0b120c282407f918e1e6203ec07f000201f2282c3eb0a0a15da7fdc77d0f820892282c50509ea3fb2419c8bd10653fe6086879b916a1e6a7fbc8c510353fd643b885d917a21721a1c2bb06853fce2a68ff18b1615f23e1c80f0f853fbe16281069fdb11e4306c60f0c1a1a7a7f5ceb5114f124c7614853914e214a7f4c0dd020d3f9e01184789fcb05140904fe38d761a7a7f0c6f106853f7e1f8869e9f1711447c54fdd89b215aa3c0c80f0f013f6e24a8db89fb313e42bc4fd78e7619823e0c8970f8121a6463886884e70cd41394fd5836615a27e9c09701d23cca7e8c1af013d3f3e015809c9f9b118c22e8fcb8bb6197a7e4c02b00f13e0e0cb8fad01ba3e0a3d9c8970f653f1e27e81db0af53f1602180908e471c64391869e9f873ee404e4fc18a0204827dec7091f793efe0b1850101d201240904fbd8376187c77b809e90df224c4374fbb857e0af40134fb99dee187a7dbc29f0cc13ed62ed843308393ece37f861e9f63213c43884b108a2159a7bfc0371efd00860108013091a029a7d7c0490906141c2014fad806606a404d4fab84a23b6a7d4c585096d3e9e01980a11dee1872449c87311250db624380a685a70aec1b682d29f4b010c22384069f471b7436486410e6d3e8615c811706520b527cfc5970ea51e0e03b8783118a1dba7cec5ab0c55210e421845a9f3720744234f99806e3e5e04e84b11f2b1e04407884e9f2716342be4f6d813a1dec03c8773916a1dca46acf6d11a93e46463888e9f1f3d44164433b856a0cea7c6c8d711a93e2e06e817e9f133df404e4f878f0a2076463881c9f0b13e42014f8382fe3e063d787769eff026c1fb8f7d8f02203c4124f7b905622d43c34f799dfa02ba3f7c8bd0fdd3dde08182c89007235c40146d98d8e1b6242cc13710b137460d28dd09973069465c47ed9bba34840cb8dd08ecb1d943f682c89eeb16f434f4f5d9eba0b227b9c44b09793dc6277869e9edf0efc32f48598d8e1a9c77886d71eda21627b2c1b91a651fd61dd8f648ed31da43fa42c985660b227a1c8cf10a51eae7a181548ecf1b1c3d5876711821b5a7b6c8d7116d3dae1908f618d8e3d827b4c7d504c93d9e04b809504053d9604b82bb0dee0d227b1c815117722f445d4f439e86230216cc2b905b13d8613286d70fab1f5445088be9ebf0ae419282d49ebb3d3c45c420789fa049a101c2030606081a7adc21f1eb31de446387be9b9f373c0d28dec902f1da440b4f578b1215e23d3c8bd0f4d3d5609781569ea7217c443c8a1110d229e46787a48ed71dac45386849ea3204c7a7c8cf0fd91fde3b587f705dd1f4e45e87d29103235c4404f0782a60bbc78387a2913f228444f4f4d8d2e0c320abc31f04ca055c3ea88a10f513cee375869e803300640088f3a9e971b0416b4f4990220f127a3c44f02d202427a2c42515e13d0e3b387aa9e830aec36786f70d3d3cfe15c82d285af0ae416b4f3d82ca024279dc44f01213ce644088d70f453cde2fe861e9e6b235c42c479d912e1e72799c54d03150b4615c82d09e630aec3788346952f0c7418b8a9686830aec1a04f2f8d761cca796c39d079a3cae1778f0710213ca61ef83d506193c9e2498dbe9123224440fc8b5103d144e36685129dd3011c7744f2585260bbc3f388bd0ff510761f6841c9e433c84791c8c50fb13c861f1877710360fdc26c80a1032615fa3adc09d0ef61d6c40f83f89e3f1df478ec89710d93c6e1f185b707f11f7e1f185b7007a0fe23b0c7610fbd3c6630384789e2f00f41f183f904923c5641187cd90e61f32789c49f09420a823edc8c70fb53c460588ef99df21f6a77ac0351dea0272787c7090c413c36287868510b63c2e46788a8904f23144134f098bfa1872783c8d70fed3c160a5821e9e071f6446287769e0301640584eff88a609c277ec7771df723143c147af918a1eba77cc8c70f093bde44988730efd3bd61228ef38ef61f2645a87c89de313042874eef8da209541864eed87761bdc1a24eeb894e02ea774c48708093b9e36786571dcb09642f04abb862e0c7455d4ee38a3604ec29c4ee1814608c40f44edf84d6099c1864ac98d961b345644edd86220d341e34edb8b32174a36ac6c70da928ce188831b1465) (ReplayFast.packedGroup 6 0x150c2a284e9225b215c41f5107831e07fc883512b8982143c2748f4310b544a6242906aa24f09b404851258092448e24291218a02100a88fc80110c6143c43d853d0acd44762a081ed0f1205fa88dc7f70fa31f44132511982ce056c18651178bfa09d4781809ea22b05444008862a07b0fb481e48c982ca232279ec0411e7901ae035830c9f1707b47c580aea2270374084511180b212640f68197221f02bc886cefd0135442e2fb863f0c39442606c8190a20f21cc2bf51058afe063c881c3b910e544060278076a1e343c404d50ff829601da83ac57f0b5641d245ac4a3116943f62e28ee88ebf1d843af50fb8bb617ba81ec607207943e67be8fe0a1ef1e743be50b9890a42e287ac11f0d860482879c09d21e33df41fc50ef8c1643b6304869ea1d7047c09090e98d863cfa873c6c105b143963928630a1c7104414185cd0cbd159637f8564a0a3180482850e1a02a1a7c3058478a1bf0fac2428478a1bb18043fe50db9dbe17c27e0c0491f81436614190d78c0e3b8a86ac69f0bb217aa869c0eb09ad04a62088f7b1e01048e0948013024543467e790091f913bb62a7869e8e371224315872b0e364054776869ea19f173420850cd8912170c2de90150afa15e438d8f70876f0edc43950cb8c021fe2862d0c501354326804809aa18f06dc2708f7ea18b1dec3b98076a1873f3c3bb8efb1c3d430677e8f00a17f1c7c34f50bd891242ee392862aa173171482350b789c20fda85ac755215942ce2e290b1888a3ba27f1c3ed090a10cc2e28479083a106c200862b0bb2133c3778fe2a15f1bfc31550ad8eee0282855c433080942a62cb90a78ea61d443758740a14b0eec37b87409eeb170c7ba50a38e4a1d4a77fceff119d387e24d8e1ea1431174235862ea13b01242e2909ca13f3c0c138509d8a02102284dc7c90ef6028284cc4450809425e3d9845aa12b16ac317509387c601542138763104a0fda848c6070c5d423e82183f6a11b41fc845c60b0c12422627884ff0d3d421e2a08182a10b2094841c781013541ae021850120d5420626c8108a0ff12142e2862ea0fb058c83dc5970a7141e606e81a102fd41de77d80ae8f131ecc3c480aea0eb1bfc31050738d7e172a30bc6170ad541c635f850b20df1a642e5506d8bb61062835c447080541a60308026a0cf03c401350658a3e106a831c5fd0ec6210a830c5fd0ff9417e82183f8a0bb0ca479f505ba0ae09c282cc7a11129415e3f08842a0ab1d043a650538b2e14da441c851110541461468270a09f17342868414a09b129403382830175412e2a08180a09306dc01980a0a063177432f502388b215a27f5c1bd11913f8627083fa9faf173420a4fcb8f5e15040c1800b0ff13ed62e687350c953eae074818a9ee700ac04d4f278906012428384089de317f43fc4ee389463f2a76ec04f015d3b6e44f87949c3f013c46bc28d0161233e02780b0919b129403380ba919303a409048c78dee0eec1a148c5800e02ba45ec43b083922d62ed841c9167019c40c48b189363c9a3adc0370eb522be3698ee2915b124481148ab87c640c2454c4a71c3d229e2c98f729143183c7eb487f8d963eaa43ec6cb1db5175636585d48ba71b2c2e943f787c60fda1fdc3e307f50fe61f183f88a1f1b34287487b8d9a3bc236bc6c70dad144636685108e731b2439c47378d921cda20ac3e50829104e1f2841288230f94208440f87ca103a43cc39b1db921ce15d8fe0907b3fac24888a69033128c7da476d90321db2405c81910151fa640c87e88f5b20643d6480f917a20f23c9c8bd0f251d8e40787628fc3203c3f047cf901e1f3a3d0c80f0f411e36407878c8ffb231c3fe4757918e1d5a3e3c8c70f8d1e4643c879080b721e402d486190f2218242bc87910ad20de43c883690cb228443f4835914220d2428c8cf11511d76467875c9083233c4664805919e2012072c8d701c91f8e46b87e28f6f235c3db46e990e61ba241cc87310712036439880c8d6f22d435b4759916a1d62415c8b510551fe646287f88eab23143aa46e991921ba235bc8b30d6d1a164588684907f22bc342483d91561a1241dc8ad0d09167e43e859e907321ec2cf454790ca151a266c8510999116e41f845a8fff20f422d47fd9076116a3fdc84108b51fe641c845a85df1ffc17747958ffa0bba3c9c7fb05dd1e3e3fc82ee81cb1e3c07247918f2603923b6c79501c91d763c880e480b71db402d400d8eba00323abc75700191d8e3b1800c8ebf1d7c00647598eb200323aac75500193c0624c8f00a08f010c2024fa587d63e921b6c09306d93e8e1d58fa29e67025c7994a9786422a5a0c6c0970319062604b8188831f025c0c74191812e0642210c3ed084110661f684189dd7025477540bb812a02ea519c31d14650d2615d8348868f0aec1a347418d9e1d020c5c0970315135e1f784d6814f024c053440387d6100a078c2bf01e10b5615c82d49dcb1b4477245e18da2178220fc3ed083d106e1f6841a8b530fc42d4440187d61002204c3eb0811101e1f58406880b0fac202423d857a08f228dc6d30a353ebe1f58fae95931b1c5644ee987d63ba2822c4d90af1410e40e8770a083176434f503f8b1a3f6281ec4a308f140562a59014a0770fb42188fae9fb3120c7ec50398f7207d281bc45d08d215e244cc873113140d62df85c70d3d)) (q (ReplayFast.packedGroup 6 0x208c40d8825103e1d84413877510921044207807700f222b4098825117a3433442fc6010f2b18fc138468380aa00c41f183f907ee1ac43ca90b709b61a0c42f876f0ee6209c4248411081e12c445686cb0b32155c3fc90dd0c0a19ac44e885d101e0b9c43d485f8d62015403b8079063e2f44413885e97a30c7c207813102a63a4c3d1485f908a12c445685570ffa437430186050cd6227444f87a702a60bb4173883a8f2b032c727477988461e543bc80550062206c412881f104e1dd44248411081e43fc03b8079115a05240a8885e8f2b074c02a803107c6108c06580bf179a2f447278d950ef2206c412881d1df6209c3ba86831e0202bc2088077029e051c142828d05121e526d4c5790b0214ec37f87f9111a187a0e9c42303a636a402a803107c6208c40d8825103e1d8441387751092104420790ff00ee01e4456814902a2094442f90cd0c0218fc3ff84c70a1e216c3aa8277056e05ec3ae50cd8cd622747fac88510ba174c340850e90bf09441f186670bfa1ffc263850f10be216c4438f4f10fe174c33982c91e2d36a601883f90b561de46d44bcf979e01da6d4ce8f04fa1c943194bcf829244aa0e9c03107c6108c0e98da9008a032c0ec80a704fa3c6c72941d38aaa0154211881b104a207c413877510921044207807700f212c42e6850d0262051412f8583219e074c3008ff483a717b429981d322ea032c5e98bcf219945d60658e5283a7074c2b98e551ca6181c13e8630a19f17f47fac7f9098e161c7fa850e9b53015401883e307ee36a442388490ee6462c8d24e939e6a21ea6d4c03107ee13641fc85ab00aa0f8c25885830ef245d474991a523161dbc77d8827219e36a28d2c0cb1bb53a4e1f190dd0a7615dc2bc81d3238936a66d4827d2122032c72a4da99ca63a4c0e980c30af236a4234847323c9462e03b80f90ead45d62d580550ee220a403c91eb08211de60188f1a86730ce48d387791a9d424e3b98fe49107220c43f4b8180aa462a3bcce8308464754018877896fb45d47d547798ef2086602a90c900620f8c3b88829108e01dc20784b10292086404d8f7f0ef644ac40f86b107f10ce68d38e8308462df419c8d4e8d0701540188771105201dc03c840f02620c7c0a987a31e6a21ec28784c921250ce607980310ef2015401883e30ee220a403b80790822103c098831f02a61b2c3d183391e6a1a0c2874b7d9a9e00c41f191a517022df28d2d1e3200e46928f1c05500621dc48f18076a14716348514b7d96fa1de419c51ef88e618ba19cc0550ee220a4423807700f2103c4568131063e054c3d1809d0eee0ce43aa84c901c947b62d591eb8b9a097c2f651e98a9a15e28f1d1e3020203d484951e78ff2131c28750a387c2428a8f2c65f05063c028f1c3e31efe03e485a51e188e615e28efc6d723bb3d8c1e351db808a076405350ff805a43fa8ecc4ef09f643ba8ebc1c31f5547568e98f951129474e01591d18362026a8e7d1b7096147362a6818e8f2b0bbc3ca87bb110e07d42e985410c061fe20b5c16b02ba0c3283bd0770edd0ce601580550efe1ddc3bd8761104e1dcc2078411203a0ce403b50ed8c6618bc37690ec867304c4128831f02a61e8c44087f7067209bc13a863f0c06174a8e5c7590ef547262228e7ea38f1c942c8857d08e618aa8e2c7251ca5470e83b8844a38316140f68495237a12c28dfc78d109d46f64228efb1db946ee06e854120c546e60f680ae912b161425847cf8f9e22528dbc775109d46d63ae878ea3670154864c02b219146c63928576a35f20ac4244ffd9ffa15b28d6cef7013946ae7ca809ca35315043fe51a789223a0a8d2c0330139468e79191869fdb0fb47f647d9807a1f6478d51a185ee0bcc104519f8c0e19827c3c0310932109c76e8f8707f1467623480b91f55466e3608f3e9e2b3c541fc5097a12e060a8a2c283228940163789004a33316ac7744f159e2a0912792c3a31e49437624b90dca32f1f6c1385195808a121c89051939002230a8c8c03d0b6e0fea8c7c059093202ba8c6c51908353f9601883f71fca01da8c5c53f0a7a00c4213840f00ee04c48c54fe589b23f928c5c3f707f2103c20884df0b323c3285cc449217144862229120a31311147d751638a02458a7f6c4a31fd9461e2fe8270a207063c881818aa2bb01848ae5185862e1b5a8c1c28d1e0146063e98264a2ff1f641fc517d904220943ce877522f345e40845043807601542139042a2f710ec45a5179800e01da8bbc4d907ed410e87f9043216d45d61dc818e9e233c4482850b7807642da8b9c8410e1945c679583c6a2df15442a785c18b82172434f516da0a23be4780516b84ae08f27c5c04f1f1545a6016804f21fe1dc43b787b11df63e2a8b3c1ed1db9459627c91638862100a07ec0fd04914586023848709f2457e22284028b4f095c2d3823ca2bb10fc45a515b82da057c1865159a00e3eb28abc5fd0c41455619482d4a2a71e84438515187ea270a8a7c1c7229b03a40c7514b88f2063c37c8342a2931dc48a3d0071ee545160f580baa287100c20291418b7e422289fc2c1049144f62c58f290ea544ee19d880b90161a1289cc2f3040944de31086ff226b162c2bb50c98352432487f51338a1e104a898c60104e144be03180650619405e0ff9016a20f03a48838faa8a8b063c0ff88728a87) (ReplayFast.packedGroup 6 0x4c3e98683c7102a22ec97e8a04a61b0c74502530b92ce0d2c1ad8477132d4c2698486a314094c264a5930513820c645028a0d260a27041d086ff012e024c36b874f1186165c2c58817078e0d2c1ae81e512294c1e8c28996a60b0aac4b353038efe0272980c89f0cd54bfe18c91df8d52477a97ec6a30dad4bee35782c8a5eb0e2c2b892fa93034bd41518980a5f7025c04981e5122a0d3c70c52f9864a4bde35e8f3ea5eb190437283aaa5e71fbc16452f18dc20cea39cc6dd0e713de624a8f791ee54bbe04b83751e6146ee01c91baa5db3c8c1374f7d806e02747be9190a5d70274779cef3049147c635191f0a5d3472c04e52e78e5215f2232c47508ca025c04981df03ca04742bb51498056013c8a48078a5cb0a0c15752e39f2a027a970c6e50e714b7e21c88b4a54f1e4c9534eff8eee3bec3bf87611dfd438e24c90e2a5bb0e1c2bf447788ee1194049832705023cfc36086bd0c554b6e361811d1ebd4b663938630a5af1cc431852d589fa14e2969c1b1013d4b460dd809e8e5f1cbc34f526b80a249aa967c42325714b360338026a597161425a52c983fe03a48a54f05835a3c123dac05508521ed445652c786520b423b2c78f0d661d92962c23d004d3f2e19a86011f9549ee467824f009e02bc0158077025e0ea493d405780ae07bc0575077a0ee01da961d0511e064122960c495009e12cc3dad1b700f1115e22a800b08ae4af419a87b5257f1d8413a52bd866a069c0c152bb864e0b4295cc06711694ade78f809ea56b48248244783851a1e0a10cc491043147be23091eea567010c20352b18e1217dc7dc52af856a0e9440052ad83e23b72955c4930cce12d27f3c0970aa20cfc7f3440f8ef61dcc3bb882700aa125c03b9027081d4aa62868530a54f236c39c50e380b23bec41390e301614a962fe83350ff64a8e3b092049e3700f478d88230ec2224c2db85fd1e2e481431082c106621bfc1ca417f8a82066c0bf52a1835e028294fc88f0c394a76018842b07ed4a6e01b83f6a4af111427c92569fef11f47fb529980aa104294bc4530c3941160c99044a52b11f445352938b2614e2841c569210621c2948c0ef09ad4a3e90d80a087af3b7c18683d7055d4a36393862ca19f486c04f46758912433a276cf2504e9139e276867509cd4a2e09b887aa513157435684ec80d701a40355287890e100a8f4c1cb23d14a16045832d02dd4a0e24e851aa50314340a28532a4ff230c36b527d8856013c24a87770ef63bec3b980b1015e01e4925812f0752093c93dc31f1e0d49e60238408a4ef058c0915275809e12548e7d1cf00ed49ce226927182ca14e2937c8af0a5d49b602a842700ed49ae02987f6a4d31304274526780ce129420d506d894641b2932c2ad0be53f9e7f3818ea4c710c42005261885612c292fc43b0be549762418408a3270e6c8c9525b8932483292cc4950961495e2418400a4ab1a9c36b4aa1891607740534a9b95422a6c527834d14a52a6e550834f06a62a6a103c2b9057e081a929c06711792a865288a9906b22a82921c2bb0572490a928c7210ea52aa69288aa9153e0d345525251a4a22a841aa8a9aa4a30d441ad8a98a49f00c482f924aa49b07442838049024d492e215803100ed492601b809ca48f12540584783892a013c3c180b0a48b1ca42bd524383aa0f743948390a48316f480a523f806e43c291ec13d004d48ee2eb865e8ccb11cc23486d10d9e1992056c04f015948e61278f2ca46f1254059523580760fda8c2c6a9230948ce45d889ca463200c465522f806e3e241fb522d892212ca915c47308d248a636886cf0cb5489e0278078a44b01a420e475b87c61d6a911c46f08ea0bfc0368fbaa05740ac04844178a36105c29c5221893e12f290fc5f709261fe290ec6150ff13de60278f78896f12dc30e84230b56101a90dcf1f0acd48669038425242f211c40e90b6a42b1dec803881f108e0fdc25884d90b0615ea909c059082115ee2bd84610b0145a60ca9168a42300dc8e8520f9e3a15b27dccfb90141483602c840ea0f3150483c486d90da15aa905c3f710da159a904cf950969481e21288948f171dfc3c5809d000202ba902c5fd04e9480e02a840ea4033e6c1fb51ff834a3e2e01b809a8c2f0f8c01b84e1036e026c3bb877b0efa1fe440f8f1d0c2e0fea377c14b032a037408487971df61ebc7c546338d4a1b52316c62d08c618ca376c6ed0dde11e2891c0490862448a114c229016e08221d5c3ab0e6d47f621284b0a3f70fac2418478a3f31b9419d51f7844e08128fac6ad06360d6c7bb47678d4e1d9c0a943c987420f228f9c39f07913e8635e8fa0868b06141a251f1863a1b5c7b183c8a3cb165c29951e3892a12cc8df80b0a393181c31851c588fe12f28d8c0350139469e1308131219946968d788ac83a73a1c8e481d319bd46068c088d0a04b06c48128894a3170f043a04efd9dfa460a8bad0cf08e642ea867c58b23613a4e30390ba8673016405741d38672469c0e98e828d0717d437f863083a7074c2118e930d051de63bc887e9d2701540188e931036209440f8efb0eea212403b84b1112a084c76e80bf1b493a4e02a803107c60fe41fb8e89112a211c4228849104e1dcc208840f00ee01e436581490ef221fc86e8b81056e1d5a3bcc88910c221ea341c77903a6015401884230d06))) (q (q (ReplayFast.packedGroup 6 0x11ac3184799806e1f743b0881f0efe0fec7c581930f313e6e30082749f03160c2be4c638e6218b4619c5ab173530ae01b83e3056e1d548e5881b03261e641fd40ab806e0acc05585ab25d502ae0558be784f64a321b0c36109652be624492d695df18045bd4ad9813a3c0c13a43619f360fe20abc77f0c024afa055c0ab01a200dc1f182b706c2055c04e8aef0efe1ddc3b08755009e2be456c8489012e1534828903d18e92bbe01b83e3056e2bba0abc157006e02745cd85ab0efe1d8424482b504ea17d485d415784da0d840ab4bc1889e17ca5d5c77f0c021d845bd4b9b806e05820abc0ab01a230cc030843f1e7a055a5bdc2b504e92326981905086c300dc1f182b72625060e09c8208815702ac0d18c0281570f8c15b82b523963e2c3bf87770ec21ebc0be818301560d822c0c19703462f321b0c45904ed055e5cd80cf0b02055c0d481b51799055e5cd8b7b019e1604037803705ce0adc17282b31f1623243bf877b0f9a1e6c083836102ae09021b0cf8b200e211c3bf880d092a0ad41598b8d07ea12c410d836118052e367c5877f0f9a4c8a2c0c0d118c616040e68bc08b031cc42448b8d0352232426c858b0b012e3639884891fe62eaa5c3c54d038215f25bdc0d318a1232601b82b705664c7c7c5443d893a3fda19cc7312619058604e877f0f9a4c92068c161067210f40688be6887b10f40b08339089a0f8c90881b10efe472c3e6804d1e7a097c98a4339867210f69908b9a86730ce40b083e3048e30ac02c91cb0362033c5ec433982c24cac61c824780c210f4843416182c231d401b83e3056e2bfc02787590f0e387a0b0c24702c2457461c4161848e23249908161006e0f8c15b805909321d648e58787032606c419c81eb16f603445d54b7b893e03445bd8fab08c2229a123c03707c60adc989803707c60adc1238aef95de013c974424782c2112c45a803707c60adc02687550f8a0acc2ed85eb0be216ac12f824682c331449958b8d264205848ae8b8682c331449958b8d1f0205841f1804d00c2472c0d88bd6a657125401b83e3056e016421287552396206c42283f70abe12c20b0cb8d02c2421e1368f3c9f03033c5c6c161006e0f8c15b92e9009a016402788b515dd23260d291ff1f02421a0b0d32b266206940db8193084600dc1f182b702c22e3494d84d90abe4964423875700b24cbc996804111912e3615b881b0eaa016421e8c3882c34cac99881b1034a06dc2118bd9171a2ee40b084d9245d4cc601b83e3056e4ba402c804f08762bba995c3e32656472c0278afea6574cac21193312422401c42389c1087a30aa998c42307c63dfc7c5932109b21ddc3d79087265a4cbc0b0843d17ad4cbe21e8b8682c301040b08feaa65b10f45da5087856e0ad4843532b87c601648e5c2b7006e472c7c54f6f9ede196a994c81b07f1043615b82b3006606dc086509ba1364c92993c43d1e794c8601b82b7056641242709320a1f300dc87c9048a64b0acc01a8248a6470acc01b8248a64306dc98fcff90ef5411694d90451f154c761f18f7e801b1e74006531b89c246421b6c04706d94c6615b82b3262f052c0834fd3838e3f4a823c435208d4c0e3b09302a62b0acc01a8240a6270164974531180aa492a90bd21711294c3e248842925314c362a681cd0afd4c2e0df833d03f60622984d2cb260f3e5496953058b564242403c8bb100d4bd621287de8f931f243ee52ef8506233a8bbd177206d475e033917a91971dac465870e9fbf0fbc7ef510589160764074854d220a475a7f2c1c301d23f92970c585085600c4270814b0f4306b47d887750f4245e2889c19522254a7e94f88aca41b124c33384b2a3f3147420d51e98a3a10628dec5ab080145962a681c1207d425e2e29256a01f121422185c508093e8624284311ecf17142004f31808610d42014e1989064592695c495237a2252506c48b23d1282685b8152940b109c9064a01808e13e494349fb88823eba4e0c495112926ae02280a6932f072c0108f328cc70dd41db465d8cc611ac32e4981891a029a4b3c3350c02425a4a5c0e9031119660db81b519b9194e329865908f124c6370870e922b1aac37086190e191ace35982c891db34ac70c48d984a618fc43e447786421b5a1b5c36b12cd1196191925486d70dac1a588d91382281423288db117623b44a58477260d23b619086d888cb025c2328a0906d60d2c798900f135523662328a0906d60d2c04b8f3113560d344cb834f122a3e84476893113f6086c18d88d9141a0e9c50083cd10223e344c04931812e1194504836b06963cc44d5834f122a165c97a48d9812e1194504836b06963cc44d587450e8627044fd8a05069e0e6c1a688d9063a24544cb88c31f42205c476821b07990dae1b589c125de26ac970881511762366502831d0db10dae2328a09012a1d14506836b13560e9c1ed83e1201e3d9c46c8931100a47e46d381ed1ca10dae04b836b1e614bbe2328a0925de259a970c39b2611403e2328a090e8a28343fac3a725c1119650286a308ca4c3480788d088cb1bfc982930b13821d1c3fa89ab06960d541ab8997122a0f84232530da60a4c2c4e08a050d461d1c4fd87f513561b8404b80930e1e15542b0891512ce0dfc1f081e4a6174c143fa89ab07360d449875309a61a0f1a982ca0d260a27041d093092616) (ReplayFast.packedGroup 6 0x2184945532789be136c786517d8062052c85b84e1035a45f296dc66725b53ea64238fa8a6470a0c32e520fa16e13840d6920f10414c7e07482049f673ecc98f5281a4064a04988512da25a49a2990c4931a114c7e24581d90afd4c6607c8754a29b070c8a65315910e22fa929c4a524a54c4e79a850ea5d31ccc3a647d98fb2461a96ec541243d4b6e2db902881db03b401352c98a5a14ac2bb52a5800605fa0acc04102b2039c09052098a1a14d28bac6df1e15453e1419186a20b0cc413b50e5889e3cf2870c1c5031d42be40e87dea137160c3a94fc78e523f1a814c5f7205141362a092a48e9f07ac82643b1876223341d983c10e9d0ec61df83b10e9d3ffe7ff8af7084e30c27ffc42b084a2bca5cac4a517293bb62a08eec9fe717f412287cf8f9e18827cecfff0386122c2a691db25ba4412776c19b0acd395675a842719f509a613485dd0be1393e0e6858b2489377e2a092cb1bb7487c4224c6d909a4b2a631c0ed032130ce0e5854d0afd30ae4498620981b0cec402878e97c3162c5f04a578a46295a5fecbe10e4240525f0c57d0af613ec80a40b58c0e02d20b0c54d02c12f5e2a6914e979b06bc0da8de0977b06bc0dd8e68959b07a456681e4977315040d28568976b44c47654baf803606425cdc46108e618c25cac6d10da6019c2104b8d971a06ec0db8dda971b393c0da8de296cf39540dd8e7282af00dc0d1833502ae02825b0c54119852d5e13d8b518e6218b257fcca9218e334257cd1ab09652b966ef90b71cc52b66244873116c21fa2452c6d108411fa613d8af88fcb122487047d7891218ac23985768cef12248ba454588ba3fca173c49724050b9607485451f550b8e0a2825f00f90b6e0a590ff000e041a159c5411c7909be2b4856d08a20fd425840ab85720aec1ca4063857e0aec0c7405b8cee018c055827b16ae016c5b3826f035e03545a8426f8cee02ac02d8b6708fe018c13d8b57056a0acc01b80a1171a1dfc2d58761101a09d41b185f5215d016e055861105ce0b6c15b82e505c60ad4159803707c602745cd877f0eee401c3b08755108e09d41378aef00b6114c14983f509661fa4452866a8cff109491646778cee1c9433f867680b700dc04e877b103e1dfc3e6922f253a109402d87d704ca090233fc48915b217d47ce8b9a8cef03140618baf015600dc04e877f0cee2e5480388470ef6207c4068761056a0acc33f836318a2030457f842b253a1574258845316f519fe01b809d200e211c3bf8761056a3a1c5e6858504ea0304229926115c919de40687610cfe0b941718677056a0acc3088bfd17c206bc1b18aef04de0a4c38588410fc92ebe13d80629757164c25e4b9583764c645e64b6b8aa23bb25b0c4730af92b6615a803715b1058604a8fd3038e4b22031cc330156018c3168b6b0156018c0b08b6096d71c945b54161806e4a342d581609697482404d4adf86de0cba566c0e903211e66369813f061916061c78185072d02e636885ec80c72d2c15b803707c6030c0318adf013a1dfc3bb87610eaa2dec57780b887af1d14157406380c60f5c2c081af2625160615a8037181a180456c43d780c6030c1f1829d07ae3bac00d804d2396064c2c09319035e3ccc5d743d78c0e40cc2ee85db094e0a743309229018a0f5c24490e487af0f040f582b1175607f476f92da80c7030c5a582b7056a00dc1f1806315be02743bf87770ec21d545778275017301545f885f517ae02d62ed903280c71e6403180b509121cc457c862d08d611cc2d580bb009a30aa05ac3e3016a472c02680bb08ba11ac96c40b585622e5498a81b10aa247bc2a78acd1ee9018e03180b50e6218b42d580b907b60e4c852874c817300dc0c9909a816b02d405c87990e4e0f6c31682af0bd2099c2f2874d083a1b3c5da40638f320ac41f184a70c0e40cc91486610bb6177457c8bb51dd6006c026806323960f5c0c99315077606225dac0c5056207ac1e08bab03fa0f5a5d5c2b7056a00dc98a809b0eee401c3d7884702fa2ef45dc920717691e660618283053a02dc15a8c6d1756318c2fa84730e4e18b42d592e90f322e52974c2b5006e026c3bf876104ed1e663cc827698db0ad401b92e917e1318e96c8bab806e11842448c63172a2eac04d4b95a62a064c0d881a91f562e52631c2b518da318c9085319835e06c45fe53158362065c5de52db9e520aba781c5e5055d2d2e05580c116962d5c98981af019e2d42631cf0304dd2d2e6318b4a96c34c545ab4b4ba5b60304055932116960f8c13680cf16a206c490891cb200e013442380d316ce481c9938b60a5b702ac96d531583764c4e01b809b0efe203415a82b317360d8c981c5ab25f31bfc31652eb9f2a4b2a974c601260609da96dc0c116d53c5601e8f149f97069c7e55239863248e285ac0352169450e2229142a23b066c88e52078922481a927c42b249d471e24491c68ecf0c8c3b352d7805a4c62502c49914094af62a092bca5431a9436b522380564a82377c02d0ddd0ef617e922284530ef411450c787c6431a072c2b701c920e61f488388b3f0fa42cf4791856e1e423b6c2b70ed91d7615b875c899b0f9c2664fe180763f8295fc3a10e71484e24c9212a243012489051638092458a814d02907f1476e24591daa50f0dec96d437d86fa4be293cc047250d42ee24392789fe7)) (q (ReplayFast.packedGroup 6 0xdc04e877b103e0fe42d5805b06e2369c6e181bb16e6166c6c881bd14aa0f1615485f286e3082c01b809d0ef6207c1fc85ab245e13643bb80f307c60d2c13d81cf07b218b45168123154e0dc418d8aa307360f1440a87a702a6014409687548ef348b4248930f0ef218dc998459b834a48bc26d8037013a1dec40f83f90d621dcc3bb87af0efe1d8497692bd066a001c070904b04ea01dc7b683a90c0a166c18f824f1e15471e2448bd71fa60ee49f041d18132035c01b809d0ef6207c1fc85ab03a2471a9f0cb57068621cc305862a96cb2d8c5b2869ea7bf11cc2bf52158926372a068c0d1242a034c9ef502d8b5640b29efc26d115600dc04e922f0eee1dec80384d9104e207c42383f90b564f7c22790e500c24f8475b53db806e02743bd881f07f21ddc4138efb245e4fcc9d15395806e02743bd881f07f216ac1368bc0a6df18049ed521581a2034c4558dc1242a09b401b809d0eee1dec413881f07f216ac22790e50bde013403085cd082236ea90ac49309223734783d15d1b75310e7e78037277e49f2068c0d105c6214e4558d0681cb04bc1d48f0681a34fe445580d11a0e03cc45580371f9e1dec40f83f901ca4efc76640e597da4dbc5f7927c81a322ac683820b01e622ac01b83e3274e3f3c02787770ef648bc77d87af0ee6207c91383f904be0c7c2d580d12396214c90a824f1886317476484db0eaa04b40a987a30fee03941d183a92095310e3bd8773244e097c3bb882704160fcc93e86cb2426310c21d83e12729214e3bd881f07f21ac418f8777041603cc1f185550eaa131409684e90477214c0a940d1806e3f3c3bd881f07f216ac9d38773244e0c7c12f922f200e211c3bb8efb028a013c10580f311560f8c0c9823b242a093c06883d91816317462c8ec9034a136c1448755025a46d2605c49524b24f9c05740d1806e1dec40f83f90b561dcc913825f0eee209c2f685f30b9a484c9fd81bb01a2302c93e8e86a7f710ec75e5215919e3c0424a849b1d6e4dfc768423b89b205140c98123006e401c42387771df6013c4558ecd092a496490a80af0b060df411d53f9915637229fbd23f0b562d429efd3df24b14fd621f841aa7e74f3444453f18f0a3bec40e884507ee157c92c52f9a5f209ba946c5ab25194fbe2a78f74a7db10ec6dd53eb8e2a1a7a9f4d101092a4964057814527cf160c11d53e587b61c9c3a952efa5de0aba9f1cf63079d32e665c8cd0a7c340b490953238b9a4c8a444d21324b6463c780825310fa4cac44453d580c243925e6cbcd1d0d0a5e14b93d4a6a70afc9a953df8b06113c93853dd838a3eaa07dc0fb01414f6e01b9392a7b33c0414193b0a7af1b442f8533987b64ce29eac29b06194f4e4e093d19f2a48429e7c1a9035e32aa9e6cf010c7e484a9e5c1b1035232ca9e4c1af0362337221ec43908794f1e22585f2a78b3b7c2f953c3826244aa171c037013a1dec3b9844b245e13643ad85ab05c54f0621c84bca77f027480388470eee3bec24a93a7277b3b749ddc21324b14da69b48cbea773209c3bb4f59843e3d6404d53b79e521d42796cf2d06c94ed60d482daa7670cd490253b187b60aba9d7c25f24bd4ba634386910d9e4ba29d6c53b03214eae56d92ed15cd46b6616842715e922462db88908c4746b43114bcb97922f2c186482190421e7408751558d82455283bc04f20ed4d86367865c9bb7376c906533582c6074427e933526c143ee21c90faa75332c48638cf8a74f3f3c8049100a1e716ac87953a58d9e1d429d1c49515f14e8637f8fb8a73f227c41d51ad806e46b29cec5ab21f13fce1f08611006e0fcc45584230b6e165c3a993950dfe3fca9cdc4a30bb64e1c91293851dbd4e662fb86670c3d4e5e2fb86670c394e562cb93890ea53fce12f8ff2a7270a349c8d09f01394e3e37583bf0e814e365b58190a403480425952b183764ac29c5c0cf19454e269c186b90be54e1e2ed85f0a70b0a6c39f865ca70717cc2f885a10b954e0614082ae847707ac11d537f8bb617b2976c33503464bb48565045a00e20748224f7189f63dc22c7c58f24414df6033841aa6f71b24365864aa6f315340e6857ca6ef32dc2708d0485c7164c1715107838e15348835375972a30da9b9c19d013540a63339028a6e3199c2498af8a6df16dc736536d832e087a9b5c4d70c194da61988bd6a6cf0cd49765365838e15ea9b1c1a3032e394a922c1db2489150e2a08542a63f165c3a840e781ce4c7a9b0c58d26bf13f42bd47918f2220fa9aec1630b1a07442bd823b06fa048a9adc6210b5617aa9acc42720394d5e1998f0a87030e0411d5319a63201da9aac51b0a694d4e15c8124a6a315340c8521da43a15a29a7c6b90b954d3646a8736a6971bfc79b464d892619329a4c425085633ca96ac16525a90b8e29c82e30be54a0601b809d245e1ddc3bd84d925014d1e286852ea68b16ac2f95343a35648b29a0c4d9232119362fb864ca67f136494e4767825e1d9a99ec2cb065d4cee43187ad14113ce643f8f3914111de602a80310ef201e2940c773104e4a0245ec4a511791de69018411262204c43bc51e58a1a479299cc7290ea54cde34a8740a66b4bdc0915333858a3c5a7f4c19902960b147f4489187f2224431044218836178c210533187c6209c5c087f8a65f17dc24b87f8a65b17dc24b87fca657) (q (ReplayFast.packedGroup 6 0x1d840ab93691f35003675093e7001a4fb421380552806036c03d842701be348c8be8d6481bf109c87d8639247d01ee213807b01b7378469f90c71cd101ee7438427007a1e446918d65029606ac16284e1104242da006cea1007a4f9c1f293ed084e0154a01800d04f601ec6f08d3f16a216ac1fc88250f021d8c07d8f1680f71cc413d809500f6348c5968b510fd215142de85c308e21f9402a8427007a0f9406d8d3101ba1d543b790fe81b71cc424484ef261901ee21391b31c0d003602a8427007a125c1f28e87001a37845ed8bd917ba34fc0da93af0efe1ddc3bd8761104e207c94c83f907ee173c2dc8601216a055c3fc80f91c3a14ec06d400d8f22348c1f2803d00aa3a1c0a5800d01ba34c42a682c5165a2cbc5958427092e3c5c2d585b90b62036c3ee8773105601ec8f5929881b70b147cd913106620ccc19b828701b50036006937881b7030406c80df01b6064442881fd03fe1e3c76f830f04c60b440b78a288f233a1c02a842707ca2f3402d90b52446055c91f8f7f236613143bf87770b7216c45c88761104e3e6c1738337026a1e42a01ce6d1ad24324704540181d243829ffc5f711261f343b0862104920d547cd53fd866a3e6a9fdc0550a5e14e42868145082a01d49fcc5cd04be17c29f3d3e7018a125c9f684270fbe206c41392990fbe208c44985b722161f629f6c0c119f54fa62db8c8921f233e29f3c0c51d414f86384856ca66716dc99953d187d6010c7dd53c19f9621129d7c03501414ea61c7838d0e6207829d1c957047e25a29bcc03903563fba9bbc09d1f2a4aaa9b1c2c504914cae01a80391a413bce0da82c51de60282447c88f272d404e809817ca6332e9c5d1830ca5b700f496d5293889e17c28bfc03d22fe44c23e5c1e903151e763ce87caa1d716146a14e27833a389a82ac13921d5375619782d90d121af482a4dcf9b9e068c0dd8dd495b3076c56c5281832e06c471d5269a7a2481a8fec4fd0ce945de09c8204a0cf08f4833472f8e624de238ec71d0e5d43ee0d490f3836238127a6c6911e993d5e9eb900c9d274f3c8bb8ca89d1713dc0758120997332e40d88197198106060c0845904e938ae9b18e2b035e388a729c04f21fd33fe1c2812499e313bc26b48c583da23140bf4cc7998e06bc0dd8e70998f394c0d88e8a98bf3a1c0d78e6c8f4b33540d88d028ef311f42a684fd1ead19de13d81e885db0fe42d5862c847712448fe40d1a72a034207acdcb22ba36e2068c2ed01ea034401b823b0cee1de462f90f308fe48bc9b787a526ed317e01b83e318be48ba3bcc23b01ea0bb423f80d1006e02743bd881f07f216ac3bc936f196e1e9661790908ef300dc04e877b103e0fe42d587730eee209c77d922f00b64e9c91387a504be4dbc70a90fb1bfd08ee11d82ec8cef00dc07a82ed013a1dec40f83f90b5648bc26c85890e590bb607a80d1006e02743bd881f07f216ac17686770ef24ea4244936f1d2633fa3bcc67705da00dc91780d107c6317c70342ed806e02743bf876101ea016c06888ab0cee4f6c1768cc724d2431c57d8afd19e210ec9cd8778a4d30bb465a4cc7806e0274803884724b2160c3bd881f07f216ac91784d90e590bb601b922f07c6317c1764677998e431c6e1922f006e02743bd881f07f216ac26c867701e947962d58dc098bf317c04e5177a79e06d46644dc18e4a18b2663c0d11b05310e4238ba1a00e3f3a07ad3951156341c0688ba127f22e9402788ab006e0f8c62190c9218e39c422585891fee331c01b819301ea45da621c8ab1c252e9604c80d6974303540688dc1115600dc1f1809d245e1ddc3bd8773174233f46218e089743082c4558d07006e0274917877b0ee61ddc1f1804f26322e845d2927c9b8303444558d85194a370401b809d0ef61dcc40f83f90b564794988807d275e36ea8f2d0c71b8a163491784d9028a41ec2ff93ec998f3dfc04d8c5f8ef61dcc3bb8c43809e4c6207ac04f006e0f8c4128775220203d43b14aa7809e206c412881f1df61dd442493e883a312749e040d1a72a034401b81d121e62a9c617c2a9278d2a9e23f90a1114d2a8e23f849d114d29568288cc6945b13643d4c44b25251e9601b9227063e12645029299231e3c04366813104a20ea499582ee83a302640e880d68ef3414468242ed806e4efc17641d181a207443bc922f0f4a058c26c8037013a1ddc41387a919de479492d47a982c610ec83d47a58416016c0798037274e3f3c3bb877b1df6209c3b9881f244e0fe42d587a90f4a039424c8eb48f53097c105937f0f52039424d8ece81cb0c7c02788cf015e093c07247a99c3e317a3d2c6cb242630ba3bcc20b01a2074402d80f311564f6c176922f09b2058c83d843b19e519e61fc86398b562f9a176d22f006e02743bd881f07f21ac43b987771df612547cc93a307c64e9c9138c43119e0c7c176867902a61ea43d2889f1e8613a42ab866b0c721fe2396c7250fad07469ca81d086e309ec316872d21d90b8e382880f113a19aa0e8c1d104770b8c65141d18132035c0688dbf06e2082c9178037013a1dec40f83f90d621dcc3bb882703a203cc11d8ca3006e027480388470ef6207c1fc87730eee209c917805b1b722dcc3bc45ff89224a022cdc5ff264d08ee6508db7092240749889203063e49a4098823a86e3074465181630876) (ReplayFast.packedGroup 6 0x33a2533c4d924f1297e26c844524f1292e0608af701f5208641083f690ef03bc678472f8eee1dec41387f90ee6207c5c0468b888a17ca163c5852569019603283f301820b1c07d8af717be2e4c31c8b30858f1a2c16380650e5e109496d8d728e5f03046468d2700aa109424b814b242e43fc92787710ede1dcc2d5881d104e212494e930f05ce12c426c85cd0a1a160c397485f80aa1094423884510922074413877307f24c3c8f680788e5f03042f6853304d605bc17f830b0f5a35b2345c2c700ca109496d8d451636347458b868b0e5e34e41628f170faf16ac3d6c58b0e4a12243eb91d90c551cbe58d8b1716591a2e0608c81084a34746a090b71046206c40f8761104e2124987885f11590b1e032868b058d1ade2c593388d1717fc01e9269084a03044558497081602747cc877b0b06207c1fc85ab0b72341c91784d9018232d406081a90e5a18d45f381e90d1633741628a4f14ce0aa41518a4b14be0a1c7b545ffa4d212be2128ba104310b1e03282c7095d173e244872e895f030421288ab19aa00f424b8aff081f48bc04e8f9909b21dec2c1881f0e4a0fe42d587d6858f109424b8f990b0617fa086d08d16a1019659584af00ca103c214810d081618d422282c71a8a199c68e85cf1a721a2c1628abc8b9f0d2c1ed8ac715860c749f186d8858f2c6c58b8bd8821b10a40178055092e0f9404e8f6d15f21ddc3bd90070f02097c13188270ee61e6c423930f05ce01dc25885cd0d96173c31b81311086131c287886310c221743d688c110ee054c36c85870ab214fc2ab810d107e0b1c35b85ab0bdd103e01780c1081e36a42148055088a383c87f80791a52097c70ec5c50be5383e2228429092e18d43b78773104e212498788950b9a1d746b785c50bd51d76222875c9b5310a42fb8667241a4a7c3da88450b56097c413930f0b9a17be22285ee881f10a402a849723aa02748d98f6d26e21ddc803825f104e211c98784b10b9a160c22285ef081e171427c8e0e80cb01947354c6d81ba42d2032c0651acd299615280ba8ebb13e42c585390a5e04ec0b782f30656429a032ce07165612bc3ae814b21f600bc02a849707ca18d405087770ef6209c3b990ff00ea108c12f875501b20fac20580c1012a4f5c2f985f1201a173418382f500ca095c20a816f004e14341ff85348ebb381c0d4802f00aa02843bd877321fe108c27c80a10ef61dcc3bb8827092e162c9fd468b85b21b0434544af96564fb43ae8a65018212bc5708ae317b1299625780c114ca2b3c5688bd9890a11142e28b5109e213fc1e290ec94cb29945dac5c517cd299601a80c12796026c8038847092e102c31a81e9176a22546598cdd058a11142e2868b14c92ed62118485081618d42e28b5109e213fc2f985eb04ce1b442f0869b055243b2345c2d905a20c9c2f6868b05ea17823aecb2b27da425c257c0c1176a2f646408c8f191636a42c28667092e31b4257884d088a1d72636c667092e108c636875d8cce17dc449889927324e5c37f85ab07b61d743a64da98cce322c640849719061c249cc8c4d912631b25ecc0c117b2313462fc0c11a0d313601a8cd30cce17dc9e5809f1f72401c5eec6ff108e4aac2c183db0ea52f6624b80c103d23a4c68380350cce02843bf8893272e16ac57c8423078a296a5dac0c1191a030468384f9006a120c24b83e50bee199c5da81931b522f3e2c19376976b00d4050877f11264e5c5d7c5ab24ad2e4624285c516a213c41b84b51890a11147b34b2fa30e48141418331175e02ea595c85b145235545958e5a965b09ec3988b510fd22e6c2e190ef09de19d2595c429236637da514cc1501f5216e0608ce88f2310a475047638e961d767da85ea8c73109c8d940fb817e003675093e7001a4fb407d8d668b3713243ae885b0a1d0cce213803d07ee136c1fc85b10b72180402a849707ca01dc03c81510292098419987dd0ffe3e6c29f93568667109c1fb84db0c02015424b83e510561d645c0875d20b60a2c3c740fb81f639ac03dc05b00aa109c01e849707ca0ccc8e981b10eee1dec91f8f7f104e1dcc40f85b125320b9c03b86cb00f50cce02d8135989a0154213803d092e0f9431a8601245e02743bf87770ef61d8441387f90eaa1dcc40f8bb51f364a6417384c3026a01dc1fc828b050e1b9c2e781510b723c2a07dc055084e00f424b83e51cda316462e8ec923a606c491f8f7f0eee1dec2d888270ee6207c173807700f74cc40a4859a801b003475093e7012a01ec06f81db01f609ec39880ab01b503ee02a803d1ad203e624b83e5013a18043bf87770ec21d543fc8f9b02f60cc45eb8e3e81bf109c2aa80f3007a3a1c07c848901be34fc0ab8e1d0a9a2f5c0e3833105ca3c847cd40df81e6155474380df165e2cac02a8427007a125c1f2860101f60fe48bf8f151046206c145828704c61d8441387550ff23e6c173817b099604d48da40fb8c0203cc2aa80df165e2cac213803d092e0f942d585b90b62471c69883351f361f743b0881f0ff6150c1fb40df80aa109c01e83e5035e037a07cc055084e00f41f28e6d1ad2317c06fd3af0eee1dec7bf923f104e1dcc2dc8bcf05cd01ee0068ea127ce030404a8af5199e33f4644807b1d0e036e39881db04f612245a887e9173615142de85c308e215fc27b87e480f703040d793af0efe))))) (q (q (q (ReplayFast.packedGroup 6 0x3eb4211877f200e4df420e8899108e17342ef84b50c9a192c2c182830e6a233409f8b01276d1d8e5148667092617dc0328ad9149637c46a88fad03521dfc80388931132211c25984b50846160c7d3861f0b561bfc3b14ad9949637dc5298d54957b06b46a94a57847e4e5a529c14b00ce129433384930bee3eb40d4877f0efa401c44c87c1108e12cc25a84230b0610742e6864d0c960a0c39a88cd03d608741e18750949710ac96d4a2980ca03045148cef1bf6356c74a85b721f23acc2c58a4b26723a1a514c0c1009617dc04a83ed172a12940338fbb145232c46448ce51f5a22ac9f485b70efe108c449937d083a18842ef8a529453359c060804b14523a8470385b721f23b1a514ca571d42381c03384a51156108c20e85d907da02549be85150a323eb43be87c10ef61e6c2ef9067172a019c2528423083a17641f680951f764df428a871d0a3206a40a585df005607343ca826b1452087c11e8583004e15ec06c908094af00ac1f6809500ce3eec2528e87179a026c3bd87730f36295c6f9814b058a4de49da80d90846009c2d3841c94af00ac5e6809b0efe224c03384a5172a17dc455842326fa10742ef85b70c42294e37f85192279292e01585b71de528a6252842326fa019c0f580bb05460a9c5248a5300e6085452b8a1e90ef145443b4795a02e0c3414c80ba85cf3ca48534065817e01920a9cf1f0ad90196060800d19a6003403280f305ce054c0068e6a8c6f4e64449884d11590b9e0068d4282a700ac2148055092e0f947b6809d15f21ddc3bd88270ee64c3c17380770c6e04c418f87f902a6131c98987a281bf00ac9b8400d817e003206dd2dd10890036006806501b6037c21193ed092e1e5451481db0b8a317a514d1b10efe224c3d2d3970b56076a3cacfaf0182322c8928c8f0cce17dc0ed85ab189a187206fc0db001a019406f849701824624070872f01f2340c3d292e311291cbe906872d908e1ac680391b08a8f20042a340db801a036c06f80c11579037e060800d19f5036e06d800d092e03049f680df190a339c2cdc0352049037e00680db27da037c9348b9281bf003407040db81be003403280c10b36036c2128aed15d619e206dc0950182019400680df0b36125c358872d0e5e2bb457580db19b11cbe7cc858315b2337a396c497018206bc04f9007108e12c42c18ce9245e48fc26c85ab0e591ac600680c100ca2b3c06f859b15a219e63d691fd0ba3170c920459b98be125c0608abd0182199c2cd803515f1166e96d8c84895f10944554333a68a4e5a070c0c11919037e525800d817e019400680f901be0ccc0708429092e00ac9b891d51da50cce006806501f2019406f800d01c2125c2148333108a209c17388490ee6211c02a80f307ca076c2d590dd05da35bc017854100ee1d640a4859a866722549068d6e85db1804333929e83b701242808445080d0386070800d81be00346aa802b085218049a1809d0efe1ddc3b088270f2a4c3a09acfd70be103ee211912481bf019400680df145203e6242909c81bf1804006805500ca125c1f280df1452359c07c91891d92474c0d8877f0eee42d43b087f901b23e6c29d85410662438471f40f98056180402a849707ca02743bf877711261d843fc853b01f203ec0d8854100aa0f947cd90b5066203648708e3c81f714ec7cd8755066203640bd90e11c7503e60ed85071e4e120c83a40df801a01947438a291ace3b3407992230efe1d8457780f9084600ac02493ff0b56037a07cd2230ef61dcc3bb88270efe1d840158055092e0f941738411203a01dc8988f9b0d9a174413181490eaa0a2c19a84c9236903868c4806481bf1404203400d817e037c3008031084e019424b83e5001a038413d80f901f635b410c881d0cf103ee018842700aa0f9444a8847108a212440e8757104e1dcc15b930f0d964cc207cc03103b6122439882ed1036207c3fc88490a763e0493040e181f217fc3008427092e0f9407d8895108e21144248f910ffa1dcc40e8601092e4a742ad939901c103ee96d8d6e81f3180424b83e501f2206c40f87f9109214ec93085831f8d03e694e84d900f7162c922400d8c02109c1f98497001a03e445580fb00f604d207cc3f301be0034018842701f209ec3988f8905d90036598800c81f300c421383f300aa019419988ab01f10cce9f38d68826b0f946b48c5918ba1cbc8e940df817e037a07dcc4f01f5037e03280df026a17fc3008427092e0ccc6a68b1d16422cac44a433381e6109c24b8d6d112a211c42288490fb620744138fcb0ee62bbc98786cb066504d6300842700aa125c1f28e871ace2ef491191cb0eee1dec41387f90ee6207c94c86cb170204d2070cb3f16864cc206fc55501be12bc03280df0816030467884890d62019406f8cf11a5203cc2aa8d350062109c02a83e5066a0382678c55501e633c46b940df87e601949f380de8d63074c27e91fd0b16152493740e19f361f7440f882b0eb24a741fc82e701c21ac48954d29891213f48834cf18c0200c4213849707ca199c814920d0b6616b4423884d108a3e443ed881d265a2264413939915de4a749bd82e70dbe130c8964065817e01925d0c60b06912e4e0608d009657211c4228b2b10912cb62d590b0965720743b9933095ff015445691b721fd2b1e8b08cea95870f7c3a94abd884a) (ReplayFast.packedGroup 6 0x25415e82bf0432019c0138049173a2ce4824877f0efa1d843e08f0503d62334141829d226231da56cc2190956319492b91d70b8a31dc0708c708433086456c842918752cc626c8b5096573bdc310421981822c041f58095043201247dd804d1672012415c82bf005614040928127163b05140c990c4843330ec58e8ad8809702fc0608219009629ac61d8b01163b2ce48d98b9c94d7294c5758429181d294e2158f44809703041f68095057a0afc033804b004d086605f8c190576294c5eb8a6b167215540608b0118762f0c2128197228e0862535c2bb14a62f5c17d82ff167229ac58e829d040a233258ecc7715b210ac15d8bd705f60bfc1028c71178623340cb82a327ee055c6024ad981822c02535c0c1095603843a788ab259e2c2a529cb391832294c0608b010856319493491d5092630ec63b80b518e1294e60c80c116021d3c59c4a37a5c2319251ac42b1f3128ae14e84a70c0e197a514c2bd057e0fb483448f383961cb245ec3ed057a0afc0209068811313f4044484f86220d347c788788f8729cc1aa8a6a811301040b293528107020c0448fba8f4b1abc49847638d5e1b8440a88110fde200c164833b01e605c40f0475d84fe2602396c54d00c502ae0ee873104fe02aa364c48921da1cac31645ad80ce129420e85df0bb20fb4060809500964b122a1c5c30fc9130e8d882239dee4e5a070c543044603840328d5f018233cc3338493098616b475d802b1f5e108c9b845ad8e9e3a622a1c0e10446150c2d684331f5e23cc95588471f221e922d6c067094a10cc20e85df26fa0fb404a80491f7618d428c85ad0b671cb495545ad972a160c56c454384461b240608c8d01c2088c364875d1aaa199c426889900ce22f42e6864d0506233459c8847103a03cc1f1842b00624a741fc85ab0b5a16cc2a18d3503fe129421d937d0a322e549e245438926199c2fb884d11324dec422921f166e150a3aed20d08563552364c6c90eba211c80380c1013a00dc674475d80ce12945ca863501824aac90685831602108c45e937d0bbe1d8c28c8f288d9300ac8d586c88e9f10ac45546c9894a10ec9be851900ce22f42ef8b950cce124c31a84b3255610ac2c18c1915b1088e0328eb504464fb220bc0e9067e4382111c2231acd0f460d993e085b70a8c466422380560384111903b059a4a0404d877f11261294218937d0a2a019c20e85010092101c2f285a10b560fb404a8fbb20762e542ef85c70d3e12949be85150a322e5431a82db1d0e0f442918f290e461d3439e933d06190f46252937d0a322e5429c8167061a0f443b142db8bee18843848ec6859b12942188067083a140402484070b420fb404a80e922d6009a111c02b00ce12945ca80e10bee18d411182db059a4a0404d877f0efa1e044498c531e3a3a8471e8ec707c622ac45e843b0bbe15049be88430a323ca43b185830ace0fd494b42db8446019c2528b950c6a10ec9be841d0a320b6c0d881af2502312c74385df163a3ca43ca852304d64cf216dc223005617dc04d877f0f021d841668ea11c7a3b1c1f185410d92210a166c4a508764df428c8b9500ce314c20e85df0f2a059c3088067094a10742ef937d0a322e543ca8f2904d60b3419742238b16088a166c2cd2705088e252843b26fa146403388bd172a18d42ef8c5315b10386111806501c20b6c20b8d5e89874bac8e944178cce03046ff84930c6a0b1c3ae8eba8447088c16d80e1018232d40608c8d0cce124c31a80c1058e1d74680422384460b6c0708d2700ce1294218841d26fa2e5406080950056105c9bb85851c19105e0158519179e105a111c0e105b6294c0a58067094a2e5433384930bee030404a843326fa10742e68a2b25561d3c426884f035a065444c87c30c9a192c14188cd03d6088c1e184a508664df409f873500ce10745ca8635018202542618b331a6607fc76f8a289457130c479474f8cce4aac426884f0f86226410f874f0c9923ce2c28d6c8987146433383f30aaa105c92b84f90b06148c2f28a35255628dc4798a2b108a1a9c90f83210dae130c45c8f4309c9105e2ec8515082d0b6e0608cfb1c0e0b6c6b34b218d821a7a514c067094a10cc20e85d90bbe4df428c85151642148c58e42db85b6019475a46e39dbe403216dcfad0efa1f043bf8761035200b40a580e105b6019c25286c90dc6087c0f5914f01751b8e252843326fa145428c8067083a17645ca8635018202542c184171d8e4ac474383db0ec51b26321918685b703840d48fad0ef61e6c96b877d0f821dcc3bb877f113200b40a585f71452432403e917905b60024029805106261fe403384a5086610742e685f71656089410f81eb073e02ec141864f0d921b8c9534b2b894a10cc9be85150a32019c20e85d9172a030404a85830aae3b1c20bc3eb0906495c27c85c7082d28a6070814b14512c8618685f30e9a0cbc2e3872305b12c765ca8ad99e521d8a514c067094a10cc20e85df0b9a4df45ca8fad0efa1f043bf8899112606a41f985f700ca18d428c842d105e3e346298f290ec6160c112821f03d602ec53282830d16193c2d592bf0c411d8e853875105320f044664417882e05bc17890150d3e1bb42bb40e194520194060876319d2030465a86670bee03040708c87035216dc7d340e181c2019c2528b950cce124c2fb80c11156)) (q (ReplayFast.packedGroup 6 0x2efc56d858513824aac930842308522f245d98bb70bb60db415485f081f7064c07d8bbf15f6070c0e4804f172e2ffc87f814b005a108c2158c1724f21364162810e81f72f0c4e084230b0a064c17d82ff05760afc0e181c9040e49e426c85670a7603ea103c585092a081c1238b8324c22b5a123cc190b0a4b8427083d115cd081e17e82fb05e20bfc98c8c1f25c22c1a0bfc0c7167105f601c936281572ce404488f31785022624a81ed011202ac5a08b33033615040598acf048e161434e82ff0f7a2114433821f13824aac2b3814508462d1c26c915d26a902ae0f68495015605f40ca80dd147616142a0911d02fe00243d987af1096116c4338207259528ee04981ed092a28ec77d9167231e2bec61a8a29807e28a251dc76f1476031c57d4a3b809e052c8b486ef2496108c26c9279182d05f605580c702f928e643484950b0a066c2a092cb0ffa081e30a856882fb05f45cb80b315ad05f60f68495008a05f457d85850336150412387bd10ce087c2b3814509b24d4a0becc65016712540f68edd1df621143c28869009e16140cd8541223a4b2c2b4800b0c2a1ff2055cc6901562e8c0638b07238210ac8ca8c1e8157024c24a80dd016644745838059007e28a4620408985f60bfc0b8820105fa0bc459c808901564c6405980c7160d02ce8b486ef084610ac26c9279183d02ae0228206811307b404481dd04f2031c8ed836d1472065456b8b8308563c6a044ca8f03da0aec6028199147a028c5444083908a4aaa040cbe900960bec17f82bb057202ac0598171040205f458781ed07060204041827b0e622cfa041c17105762c7c19a8199147a02240ef408183da05c415e82bb057e2ccc0cd8a3b066a2c7c13d8925124e28e404181e11516010445e80271652020421293530a022c9251dca89147a09ec0f2417d82fa2dc2495c06127a210d4495417d832e0bec17f8171040212540f68383147609ec04f87771df61ebc057800702fa2a3e19a8c04947707b424a819702e20aec15c93af0eee1df477d87c1015e0134492892714723eec04180411516077c9d483c3044212b454743838956035a123cefb0f5e2312059c0ab17d2012c059824707062ce45e18fad0efa3c740f580f305760afc33b819103d209ec29d81a918ca161451d856887070e0c59c4a3b8dfe2e6a1c1c0b305f60bfc15d82b903523eb43be87c1070619dc1008bbf147628f42c2822114720d3413d8c048cef0bec17f82bb057e08240c443839f5a1df43e087771df606a407984ab05fa0bec15e82bb057e07840f4809704f628c40c8846f08c22c441508677092a02bc026802704f62e6c1c182af010e035a588c27b149f1c9c8e44a3185f60bfc104467785760ae45b6858504420f0c2cdc727071d091e02582fb05fe0aec15f8bc30a9a03ee1048190816703ec05984ab0112035a059c48905760afc5888b4d16f2125404b872d0a9a064c0c881eb013e1ddc77d918f01662e24146903d175103ee17d82ff05760afc2cd8a3101f62c445cb8b790362091c5c1803501361dfc3b090511752181c104907f0cee0622123c42b084a484456b8b890efe45743b09051175103ee12380fb183128de215800f00822b3c529917b26de2c2a123c42b1602109451b8247176d28de2128097117a30ea518cb4d01f62d742158a308b371e0c51b8a4f15a62d345a78b6d161e025c45e8b630922166a527cb39149e2bec60b9129172d293e98389c0946f034459c4a318d361a5c347869d15a62d345a78b6d161e010404b926914522d923c1c4ab00de035a055c04b17d209f40638b4317c6293c17882ff05760ae45bb80f302964b840b7878322d22db40558b59066a0b14518478384fa031c527814b0062123451b88f3169e013c3c1924f260a2f225bbcb7718b226045bf8bcf172e23cc5bc4bcfa3b6070c5df4b7f96ee31644c082fb05fe0aec0b8820116fe476c0eb8b6d189a2ffa5bfcb7705762d345cb81ed01562f3c5bf4c5985f60bfc15d8045169a2e5c0558b7f11e608045bc8c4d83da2f3a5bbc2bb057e2ddc4c08045169a34ac8e081eb03122a625bbc585006212340498193189a2a642a0920b09b247045a6804503ae4d4c5ac814518b22ddc42388490f621dcc95e800724952dde2c2869b0d2e1a3c34e920724c22d94249903d16ed31662378fbb009a493c2d591ee989b070c5ce4a998b0a00c45a78b79138249d40228847028a207499f9352949f2b4c24a8a4f15f6485c4e08ad7108e211402287b11df6260446281c315b5293e15d82b90156476c5738ad703560b145278a9903960cd456d4be3818e2d0c2158b00979f0cd45444b439686108c87e8c189687306413e8b43092a124c5bb8bcd8c0e41fa5a1c0c716020bf417f80c7008e024c1f58fbb00da01342468b43179a38645b64bcd912a21243b990ff22c62d325a1c2fd05fe031c023809307d63eec036827d06da12345a19167179a1dcc42489c118ca072c5e14bcd808e024c1f58fbb009a123487f8bada2c62e725a1c2fd05fe011c04983eb1f7601b402687871df61dcc42290ff13822d0c8b18b969687011c70c4a9d8c221a6c34782b9058a16dc2e58a9c840f07641034b3f87b60e3a025c04b17d12b663bb877b104e1dcc222841127f23f2210cc193036e06745f1872d1759012e06080bf00962c0456c858507d6) (ReplayFast.packedGroup 6 0x48822c7c4392441032606480d51ca1032606680c913f62ddc5958e291a9e00dc5b28da722223a0c21c81971f161ddc77d81ed08fa3b7424d858f1d2127ee4fd8e7e81932d946d38def0192353c0198b2b1c52444421e8e8281932cac7148b7f1cfe4a5424e8e831746032466f4ba3884e45a25bfc44114012d9625092949657153423e858916ca39fc22084f9140210042bb8d4f0b561bfc94a849f1d222d4474785f7165646c25b2c47d0b122d9459f8def087a3a0c06a8e51141a2dfa5b2c43d1d06035472884d909fa37bc94a84a11b4e2d945bfcd4f0c722dde0698cde96cb00ec21e8e8301aa39440648cdf084e052c847910096b33dec92d4b4d8b6e43e2460c83711812d1e01b908507f52d0e220850120152d068ac8784967f15340e38578882f154420b4b3383523d6c7d64b298e4a3e4a592c7251fe12c7e2d590ba8acb13642b24b118186019213bcef904ed2a8613f8aa096171ec477d88c4960f00dc1f185410ff21ddc5434aff801e100a527c27f149d2b9e01883f8959f06947b94acb83da463a54ec09f0efe1df44498f1d1533408c3104a91825e4abc93f4883842247ca2ccc6cb0b32220a547cd4d1a3e068469645a98c1216a2545c4890e4a4722544c42b1e292a1e0d2809a827b10a424891d481e3135409e80f0946f162c97347e18fc209d2513c04b18251d6e8d2930e8b5b2dc402583e1039e00d404e877f0ec2401c42387771df6461c141804b0c2202640678b01274e013c3bd8773244e097c0a28c0b055e0a041c5909b24b1107603384a508390ac677c9130839f0ac40e78c188b37125446741d58aae432a0e7c2b118e2073c0ea8a73125603420eac1d50096166c2158a73006e02743bf8761019e108c04c804b05e20afc5358afb03824cd49d585ad0506435c51341d58096166c2158a8914e600dc0dd809b0efe1d8406780c314d6289c9bf82a521ad073e1588a73009616ac3ad8193247e10ac51b81d5039e033c57d90f915ad28de53985ab0096064c91f842b151200dc04d877b103e0fec26c809905f60bfc0678a6b1de62b5c0de816326a64eac51b828323ee2334569475b8b5631c4539803700962a1c04e875b0ef610ac40f8a8907f61364067804b05723bcc93b8ad69513033c573475b8eb629ca543c2bb05720f6413d838c950b032c0254a738096032c59c4a3d88764e1a51dc2370a650af604a82bd057e0fb4966416982d241ea396c16920a507060e0872c946349ac40842b198e212141588a30926f121449b4a318b8a426249bc5c52155166e02582bb057209ec2cd42b185622ed463842b18562011c59c42b192562dc449b8495005202743bb8efb0ef61dcc3bf87610092003c025820b056228c45659051175220645c48429244e03949d34a31980a00a404e877f0f9a0b1412080291de616ac514c25f0d15289e5699051161524de0218b008b370f642cd493585fe146a495c0c3009517be2e285ee924b140409348f98bea47ea479c7410e95234646888bb2309217e018885e917b12142e2862a8f7b161401d921709c2114490547b3892248623c5c6270b951d7e77c91868c2f10a457f421b885243fa042c355240902063af92048097012c5f48081010902960498a288113024c1f580471f7502160428b70810f140493c408585f60bfc0528171040202240cb81ed092a027c3bb8efb0f5e463c4628617010a034460c892b1f0a30d2042c089014a065c04f8617092a07b43bb8efb015e0004026918f200e211c3be87c10ef6207c3c587cd05f60bfc0b882010f66010c3d980870d361a3c2e582b9010a2a34543823f150902163d9808500820aac3de821b18e24aac45e8c2522ba303a45ec8bd175245745c448bd8b6e46440818248843712b410d8a908f7b087c2568a268f67108c15e82bf0f660aa40488145043e12b449a8937004d1ece49389251f75185e05281ed0112065c7bc8b00814b0224052805907ca31c45e1849505760afc33b8193013e1ddc3be90071df63c7442380af03d603ec0c887b318c9116e04c8782814b2f0c05280890cee064c22d8777200e3bec4238c710c2e2c023d9c53b0b0a48749654617892a0aec15f8f79119e07ac14180fb03223194239858518764aac7718c76814b022405287772361116e0c993ae814b02940448a3101f63e145d983f301a202ac123c423040f09b42f940fb85760afc9a840a59df6125405280af187631c46328089092a2f0c03081eb05760afc04b819127a222f429d8c190c2e2e72052c089014a31c4004804d01f64f4404b8bc281f7022424a80fb1766305c04b88bd17060b1c333915d184903ee24a80ab0b6e0bec17f82bb057e0dac45e80fb041206440bfc53b1de103ee5df90f916f102ae34d868f0b9502960268c65176e310404b93d1181e22ac211826d1e7a17cc9ce8b8881132ce406380ab18ca022459c80ab02fe03ec04984950d2e1a3c17882bd05fe0afc10381c3039205bc3998247009a01640278af115ae2c1c57383ed004e011c0528a9d15d5091e77d82bb057e02bc0f581910a762c046028c71173a17f4384814b11f21fe2103c089178505fe33b8bbf15b605fc5d992e108562a620bfcbbf178e1a5c34782bb05720db413c82ab0e662ec438481b314de29a41a68a7281f702ac59c8089092a1dbc3cb884510ce05fc07d8677178e))) (q (q (ReplayFast.packedGroup 6 0x37b23d2c3550f49220e18d8882801b082c0064c0b89fa4d725bec3e521b9293e0748b7c843306a410c4877891a293a41cc54f10ed180e301883898130c8497e4229827208a25edc04b17b5301e0e78c5a980b00e43aa4c03812e452a5f1c59324412dde243916296531cec32d4b0b89f2409a553c04902c614047f54a57809e222614692468f433bec41388888c9b07b424a804f23864982094c6610cb60a0c2e68128896f199c32642c787ca4cba064d0cf0efe401c26c8893108e12da05ac2c71bde032474387a11a9e2ca46d38a571d2202d48ae8e8300b22a9c73f8449092a41ac280816508ba118c8d887771df6209c78082830a6a413c32f42c781923a1c5858e8916ee39442c287a11a9e06c45948da714ae3a4405a915d1d0601641f28aa71cfe42e47478449092a300c60382c720921ddc3c08efb104e09b42f980570be216ac2e68a9d082a1854380870717671fe42cf853d1e192dde06780b49653030405a4b0b816a2a9c7c28e7e954f1e846a78a571d2202d40648e8722ba3a0c212939494af2a9c05a80c91d0e1e846a7849314ae1e846a780b501824dbc6d34aa781923a1c3d08d4f016a03046d386671d1e42e49b78e7e94af39fc52b809d200e211c7c280cf096a3a242c28e5094af1e8401a8d4e9487411c959845d20c9265e4238b0b10891e8606380b4821b07b452140b5821a369c05a8c408a8716f42a14173808e24da05ac10d1b4e02543d08e8f19be03247438c09180a02d4214842b1d0639fc03384a51f42422c7f140b5816a3f3c66f40b58ef61dcc3d08e8f19be05cc02a8e83016a39fc4cb8e5114ae097c2198e1c94af1e84747848519be01f40a591631bdd265e08680c31b4d02d666f817300aa3a0c3bd881f005604346d383f90b56030c0648e87021a369c3d08e8f19be30246028e51016a3a4424991d50f5a3a220b9c77b103e1dcc0648e8719be00ac0868da70f423a3c7e4825f018639448648def01f239fc1fc85ab0bfe497c741410d8f423a3c66f80c91d0e265c6a7802b021a0aa4151809d0efe1ddc3b0882720a23a443038ee31d0610a498793db0b9a17bc73f410d815203244cb80d704163a1c6a78cdf00561e84747804f092a300c603810d16ee295c6f78aa7108e211442490071df61dcc7b988cf015e3f2403b83a9049e04bc18f87930f7207d40b98a871d121d5c1f183e51cfe40ec7414aa781923a1c66f89971a9e02a406b87a11d1e04345bb8a571bde2f8c02783e116523a24553877702c63bec6054b298e4a2e6c5944aa799be032474389971a9e3dcc05480d70f423a3c0868b7700560f84553925914ae37bc567855f1c523efc94e8e7e96ef12540c982331ee645243bb825f1df64bba52bccdf0f423a3c08680c91d0e265c6a7802b0152035c24a8a571c524dcc0ce8b7694af337c3d08e8f021a02a4064899701ae3a1c6a7849514ae3a240db904916ef45243bb825f1df60f849774a57815203244cb80d719be1e847478be30a9a2ca24cbccdf009e032474384950f423a3c13e80cb021a394452b8b771bde052c87f916920ee1dcc71481eb109222544cb8e8896ef032c7288cdf0f423a3c13e810d01923a1c02291db13023a240e191c11c51295e0658e5119be1e84747827d021a03247438029005a26046f781c323b638a48e08e888f4303247438b771a9e02fc6d3849519be1e8473f803101923a1c2158b771a9e1f7c40d8825103e032c05f8efb0eea21247288bb31b4d1e865bb8d4f18ba032452b8b771a9e121c3d081d316ee353c62f80c914ae1e847418cdf1b4e013c7439279140214047448def0b0a00b40a58b648f43011c2438cdf01923a1c8b184311c3237bc93c8e89005a052c26c85850f41295e52b8e9116ee353c66f80c91d0e3024602842308523ba493c8e830b8e13c43068ba894af295c6d38c5f96ee310605f8d4e94af2ddc6a78c411cfe295c62ec0cb1ca1310666f804f01923a1c333842b1881295e66f804f01923a1c333849316ee353c243802f088a458489092791d1237bc26c92cb035a052c42388491f2201fc3b9810f14ae01d2620c28d23c52dfe25991b722012dde66f802b01923a1c6048c05013a1ddc3bd88270ee62ddc3338e910e9e2dfc73f8c411d064c3c80e8c598b9a097c626c4450be13106219939a96ef03247438cdf0056027480388470eee3bec3bf8893013222b4741874f1cfe10cc6208e5101ae03845bb4c4181923a1c66f8c09180a030c6d38495009e02c41418c411d22305c9cc4c4190323f340078ee3184b183c8a14c1f9f86305e37f8c0f87c23e7a5ffc81b0fbd2f8e02780c91d0e12542308c03180e122424684851d12353c73f802b0856431c8ea8def24fa3dcc8ff81931c523eac0f593f1015d2f3e423855925552f2621d939a821b03247438c09180a10ac0868e7e978f00ac9df4b7f81923a1c6048c0516fd2ece02780af277644025bfc42308522dfa5bbd2b91d212d962488429239d1ac63588784889b11342c991c48973109c87140c981923a2406a8e51019a03140698d4f1b4e337c8e987771df62ddc23184b908f639fc06884271d062d945d4c5db16863b8a5bbcb771d222e8e24f88a696ff4e6c7414b77819a353c0648e8901aa39440698cdf23a61ddc77d80c51c3e369a5b2ce1f1d212d0e15285f0965701245a149fb8886) (ReplayFast.packedGroup 6 0x162494a84f9250614c207dcf5916e231940f680fb178507068e9877d1e3a28b40d882bb057e159c29d854103222f0a0dec1bd1256314a0dec0a50496314c0e0806d0b5a00d41de8c65039e026c3bf889303820aec15c82bf037a063c29d88b507b20e4437f9083095a3cda45ac1cf0c221a5c3478733182e2a0c2569082837b073c30881c101321a5c34782b9037a06fc3998c17016a2e741628281153d0ef604b83eb05760afc0c9818f031207ac1de8ad315f612548d881b70eee2b5c77d80491eba02ba1dec46108520ef463281b717590ef661a83bd036e01245c4424b814a01b415c82bf18a616b41258925249a289445a8429176e06745c4492583260ae415f8a47034a06744928b96948f064c15c82bf177e06dc5bc892580922492512c1cf05fa0bec17882ff05720afc9268a252362386492b877f001e16ac4498819272e2f2a512c19d173922d656d819d15ad092e03688b5144a092c63281cf1c32495c00785ab103229ca125c06d0b5a22d4512824b15f610a461a424b80da16b401a809b0eee22d43bd879b0efe1f3415c82bf249a092c5698adb15e22b5c1f2805901ba1d52125c42917f22edc5c4925701ba0b142d5824a916b01b42d68a4714f610a445a8c3a94f7490c57d48b5948e01b401a809b0eee01b42d68423116a490c5b648b59df612544678283039e01b463284f924ae22d42d58a739c5231da523ca470dfe299e1ec8f9e94bb0aa434548b5916a3f3457f4a4780da00d404d877d1e3a1dfc44985ad178601b45dc84ad1e6e073a512c06d006a16b45238a2515b5291e0368099039e1a5c2aa868f0c221ccc04d87771df61dfc44985ad05fa0bec17882ff085228945db8b4f1762125438488cf27320a0c5e58fcd050244840f38a5c944b150434b85550d1e073c308873301361df478e82bb0572305c841856b0b0612b405a84d914f62afc560834d04662b12377c6ff1fb90af6222907a814b012c62940898a4e1d4a036ca73167202fc052808905fa0bfc063806c840345a453386ee814b029402380cd1c32312a052c0cb008e0af40528a4706da03345528bdb16d22bd417d82f105fe07240eb8bbb04022e3c0b781ed14492a961b68047154a24dc6034aa59d0e155434b868f05760ae430887090e662a9454f8335058a2eec0e18b8e948f15540658047057a1a5c34782fb05fe09e413e8733019a028c7438b6917b6301c33b81b30e122eec1008a469ecf03740bdd06302f61d643c287dd015e05e49024be388fe2f8a7b2c02b013a40249ac4f5d809a3eea77ccef9248d34a61f284991a513bae1d4812f0fed2f1e0278495013a2f1c77590d082f71f6c830875702f648127adc04f249d3d4601b8f8907f53d161f783eb08be15f42854f3d97ca31bc0068c369e370fac22f86310b9539f660483211ed129fe35386d494f729ec53f855d15052af66ee8d3b157a34826a9cd2f1aa60684690410d83360432523c1ed148d37766ee8df5035239626eec1b1036e377248bc033122d393621388aa9c8716bc3b54d4787b6351a5bfc49516fd38be2f98eef0bd537868798de0881312142044917836e412487b810e86d7245c1b580269217242c48680269c5719041d54e2786424952712ce8719b210a473d48c1918210ba711c6d511aa1fd268dcd1b0169386e70d80b50366069c7114e1b816a39c40cc8e429ba7386c6e98e59033238ba70dce7d1c4a066c7264dd38366069c70d4dcf9d0e06e40d38dd2845708ac1d982049b13240c12788fe9a8f0df478d852d0e960ca479f868705723ca41ea868923363b7c2f685dd0e81045e08b92c69a3738ac68d4a8f833636220cfc19f151e373c0db8e26951f067c5474d3d9a8e019469e4f278bee4e4a790c46327bd3c6e82e86c10d0e0ae42f983d51dbd3c66367874a9e2b045c0b741df83d24d440ef4d1b9a6e06646a2419f9e2a067c68d81a71a49067e0cf8f649e2b06d46e74f0d8ac615844f14f0ba792332a600c02b274d2f4e3848a9c96472f4c58d8b3503662c8a5e9cbd3180206bc5f24bd3836206ec5e94ef780664ac2533c42314cd3bae3bd87730eee3bec93d4e958902229a5b2c4910062109c02a823b16ca211c4228849103a209c3b983f7240601e426d8131063e4cec287412980b212640944e91a3a606c47fd4e8f8c0e122c0e5854d04fa00848818630947312540f6911d015e002c3c28efb108a28e2744c50124e13a0e2db8b469cff00dc0dd90f09ca302542538f189c7f16147fe88949c53088c04f4e1d88c64782707d173117118b670790ef0e3e170c3164e0f8c5e18c42e185bd27d5322601780748b4b1f6c9d9423d8b4a08f254cc8691f222a62448c03d11211a4e34486930b9526ae64486d68d670c4443c834d1ea21aca339c63f0cde227444288bb0ba619cc36b487183ae26aa3f0c7e110e1265e24a8997138137be8c791bf047537b640e90928107487c0414da9911e4aaa6d3c05516c9353e03b90450ee134ce2db84c29a5b0d6c8ef4d2980b246ea612c463184933c61f487548497092c0398106853f0a7c7754cef8aa2153c81a49ab891a09fc4d54c8b9126455a644d2330cdd31a6370870d24620cea62fc6930d2a146c18385e08e230c9c97b43cb8e2219c438942dd879e0b741e543c986223e3c1e44c5d8d523d748c24c5b965605ba620c1b10352)) (q (ReplayFast.packedGroup 6 0x3d747b489b304ca1f546044f5d86323d727b4c31905d209441e389af86a226ba7b1c9cb138a3d7e1908c0904a23da23e9c8bb0fa63024132825114213d761cd8351078d3bce4a0835b1289116e105845a807300e47794b6d806249b2562c60b16d90cb61968ac495af1ad456b470f844e1c3a7acc27b25b13d2618a8f769d13111c7444f47806e0fe26eac49f23892e062288b808ec70bcc6ea435586aa1d8a6efc6671bbd2ff62308bfc88b702a422d48218076208278bc3e323951ef60d687bc9e2b00b498b40e184160382789c02f1fd13be61f2932c93fb4e8c49e49e393fa278a080c3eb07de04742b7810086af24041ab89589ddf15542854bc397863d22497c93307ea24ba74bc373118d08b61e0822d22ed27f61fa89fc9bdb280c1fa89e882031b0c28540ff8202265407f88ea832b0fac0ca440d881a283a6e8c6c10b95354e4638c169a9b18644b44afb88be005c15580a6832b2bec2c681949a5f005c011811f0a52049a57dcafb1aa5349600b801f1e8d347e19192a09a3b073c6094cff8d9e1bac7ef49138aba244a4a7c94f047e2672673c3eb19ce0fac1f68e9f08523a5a63bc4911f2d31c616781248b4b16943c24c5d866a060262dc03d07f1312e00b801f224d2cd62378b34923324642068910988b3bec41393cc84ab09542f04c4193220d544d14c3ba2a226ea61ac95d06a225c25c7c95d069a255a08bc955127a255c493824f022e25bc5c788e0985f255c60bc95906aa25c25c7c6c7064230245c788c2980f27344d0834d13692fe603093f494df0a3491b47c38f860d341ad8a6e97e706d49d74be9890613e49314b8d903e212411d4b358046062c1b981908dfb1cec37e4b1b89de15da51dc59714752bee57d8dd11be9135e59a8b1b241e2c4a076cb8d01da06bc0d981ab1a49106e00780130a2a135c234841a97b70f8c42144e9917221047a186190ea61c4c3858325069613a407982d08fdb040c3f64bcb9ec62ec25c6cb8d01da34740dc8d4096f31bc43994ab9869e0d6455c40ed81da31045bc8d4c81db2e3469c405d812e017407647ab86461eac92a4b11818a2c4216ecf8f05b92f0e097839f0fed2efe0b8833a86f70dec7af48d191a21e9242bc56310ad2eee31390188d3b06141dc869c976f0e1c3884bb1873a0f1a5d6c6cd05de21842894b97a25e02ea3f6c31525f50406082810111c506563f68adb1a7606546974b8f825e4aba5c4c03d24010966368825906192de60d681b31a3d1de61ce824f0632446a115c139045514260e3877889ef13dc284900296db1c543154b69807a0912548c32315212d8e369853696a711d4728407b89fa01ea15ec1630a020af25a7c0351f2d2c5e09f851a857f136415f4b0f81520342580c6d30da2106257fc49d087247121eec3dd0e4e3e7a56dcadb15f706740db8e4095b706d456d80b495e340d492b4adb835206747108a678e52299a56bc10505912b4e1948f14958b04e41e08eee8a9333fc09044758a9211d423485429583117c23388a6957f0c5c62e4ab78e2a1c7c7ef461b88b2186a16ac6bd05a92ad602281c3154921f62488429112920260e4827906d91eee129864710f91a3e7a188410d1e13921d2c3a5067607d43dd880887670ecc1044ab388f61002557c495015e46fc4e0486789c20f8c2b3886710d61fe440f85f5212a3f82341c8690ffa1a0c2b44aa584fa2602546c0391ecd2a161f0875095070a348b64a7b8bee0a349c880011df2461a539c4d9237929668038fa885630a341589246948f03a40e180451bd92896018905f244d24ae33086f52111249691085db23d1237623d8ba291a744fc09248b58bfa3eda444c04f108a3bec444485786be041434d47f3842e47c2338c4c1020613aa274c6710cfa13a23b4c2350e73028c0f443ad875a4a2c39c886111b91c3e0c286ad816e080a0a0c14124791a761bb90048d371ab416487f30ed2215c46984e90d1f19f438745ad89b22c7a1dec6ff21050bee055806d18310afe2d58f508497109c06841bd884e4a62055c1bd0156073c62941bd81aa03140de824b05f6127c24e844b05fa3c4c15f83bd019a2c3a1dec69705f61d0417e869b0bc230ec2138c77051a2adc55a863b15650afe068842716c6430c622424b837a02ac15f80cd1672092c06842bf98e24a5406682bf167231945b891d321863bfc86c8c76857f2c5c5a990c31f9e3bfc86c8bf2837b029458040ab837a033405588ab167102ae05280ab1602092e2138c3a81572ce40de843d015620943c082bf014a319458091d317d102ae0de843d057e092c30886970d1e0bec17f8be918ca06c405585b71fc229645ce80c504122dc454681ed1786071439980b50e122aba055c06d01550bc61558752849701b434d868f0c22172c12542bf81aa06f2125cc2f0379086612f85f2837b314c54281bc838316dc2fe87df11223c5c4118355254506f60258ff3167103ee01a939080db01b4052c0d3019e0292036cb01037a03540de80fb00da2fa207dc2f105fe316a036c06d037a0314221821905fe0bec10481c101f508660c981b10432065c33b8bbf1f5e2de20e0c2ff037a031417d806d0412110c23d82bb057e160c25e848f08d206440e091d30eee2dc45e18efb22cd07060de824b18c903ee01a81c101f6052c1258b2b172d092e221869d05fe) (q (ReplayFast.packedGroup 6 0x1a6c11486691f6e198c6f682fd0d9e0fc41f785f30bd6095431a832d125e1d1c39d8c3b063a0e7c05583cd0d3e084435086ad1356022c255856e8d5b3ed4475432d8d36164c58b82290bd617cc334866307da14d4045832d14a646b2334c6690d370bf43a9822924c919a62c98529189615be114847108be0bf4315866307da17cc1548d4d064f0c9c213842519f90c9e67a842b1d6d0bf63a182fd04521b3c331845f07e20fbc23384bd064e15bc50a87231bda278c2568e87069a231c55d456f88ce117c25e82290cc60fac1f783ed05fe17cc28d856f00961cb4535456f8cc60fb4616842715ea022c29b43278d9e1bac1e582290cc626641fa89950156285217ec6cf0dd60f2c19382fd0e8a26421e5c3f107de3e9a193c74513950bf6114866305fa28543a28c3a85fb198c11483f107da0bf43a18745230a26fc4e489c3117e12b444f85eb0bc218d42db8668845308a405587ba85bb1c9c2e5422988de0fc41f583ef064e0b046a987471ef20d2c11482dd139628744f583110d7e3d044d9838f07220e6c05182350a5215bc47b83550a16220c5d8940112721ab44c442dd84523de41a583271aa60fac1f78abf05ba03cc4f686bf0b16142a16ec3271aa61d1c7bc834b04520b7418b91851186205c5d891851172210455f80f307e20fac1f683cb0b961afc4be83cf9dce2d0a1e5c3f107de18442e18eef1c1e3d0437089a685bb0fc41f589cd13761afc8c28abf117203cc4208eef0b9508a67bc834b064e354c3a386b50b0208a44e59185157e22e42708105108224c448489a306e62572114c3271aa61d1c7bc85810d6a0d2c1888229142e461445c8f4f10820b2456b84e1123a24c44d8837312d908a619383111aa61d1c7bc85810696160c11491df1796461455f839f1172230c2708103020a210440b83cb079e185410f91970f7d08a618886b506960b7447b8229102a204c3f7884105922b5c270891f126226cc1b9896e84532ec41e38989073e08a449c42dd86221ad416091f502063d3c34d82dd0fa6204c2b182111762247c49c870f131116061a58a1d14fe2afc4618103020a205c47d8921062e27341a582c123be21e41cf89b512760dcc2c0822c9ef30c9c6a987471ef2273405a834d118e26d27bcc74705823de405a4d538ea6354c15589649aa7354c3a982ab12d9354e33184ad0ea60f6c6a94bb788de2eda6a9c75308ce117c25e83271d0e0aac6a94327864e3eec15589569f770c9c1ed832523350c9e3678fc71f760c9c4c84fbb9f8e3eec7e4432787da2c8439d919b05ea0c9c7ab4fc99f923f1c4ab8f79055225d27e3cfc91f8e26441a589750552255a4bac99f07e20fb42f88ee7179625d2707c6a3063a383c36b4bcb8d460c745e586d69f9326847dd8fc788e2117c7ac8dd09f773eec8cd83270be13efe360847107e23c6a7ddc6cf16421cec1f883ed0bc20bd48cd4bb78d7e3d1255dc9a707ea26b2496c3ef07da49ba3ddc6b919fd198e3dd892d0ea2198c3dd892d0ea5198e05587bb137224b49d283f107de33fc39186bd13262aec331490b87e20fb431a863b1dca27623ddc2ab12bd198e46389a487430e8415689b8874327744f083f107de0f0c3a686d9116e230c440881707420d2c5db89a505761bc433189930d7a1a7c18288728cc72edc4d286f1069627842388025002e007c233802306b2242c4af85710cc62eec330897b13ae09543dd89d8976f0d344c98bb712bd0e861d083c6925b24b47d1c2a912bd2de642f9206925b27742f989db128e24b44dc87490e8e277c4f08c09116e3e347d182a712f524b64a3832107e20fbc055892d13be1ae43a189e107421b644618817078e4f5c55b869f0e2e2de46e8899296f30d2c35c834d134a257c3138b78925b0f0c19083f1004a005c1f7801f00461bfc6048f770e9a22e44618f4f102e3d744d286f71e822c8435f899313a20d6c97f8ad7073e257c485892d06e60d127dbcfb713d53ee648f8359133d3ede4ee83f5140d3ed647483f511dd3ebe17c92f69f570c741a691de9f4f0ae435e869e8dcb1b941d383f107da38ac39b8fa712f13ea635e8cff0ea12aee1a680b4936f0e841cd89b693e325bc4b0892712c615ce18e88588a672c5c299411d823a15ca4f2ca07157624cc4f2885913e13e9e31a863b1dca27127c9c46f00461bc438b818f11d93e3e35d8572942b1aec67f457387d60fbc2b9850a8c8f191c50a8a1a8c8f19043238a0e9ec30c841288f609f1315643fc436b86d624827c0c47108be466c3154eef88e2117c1f583ef0c2218ac2e18eef07950d9e238846f08be0fc41f784670046063c7f383671eee1a7a7bfc82725313bce50c899d06b6272274bcef312a5301e3a68e970fab1f54603436b804a005c00f802306d6186448e4dd187e20fac6e84f7b88e20fc46a686c11e352c861f883ef05722c82634c39b18d13de646387d4988325741ad89568fab1f546204f778d9e1d327b6c203028509561f883ed04a91abe19186d68d4b1abc351899e8757191c1d543cd863a0f3440a88bb0dae1a8c3528a0a962f0fbc1f68b169a9b25c46a6896c9a5b0e7418e8d2c9ed31a4c3a04c6387e20fac35086ab0d46172c50341e382de078c09c8c62876704e41d94a158c7e28524c2c63b13091f561ad8351131d1f4e4d9884f133d099618c87d3102a) (ReplayFast.packedGroup 6 0xe221bbc47107e20de478d4357869a018c1bb874b07b602d41c6889705560d5a1c6c46f0046231c0c74389855a0a9c9d880b5118e30ba1bbc2ab00c625c21a6c1170a4e08a21a4c90f01fe237c081890486570dfc39c423991ea186447741178472018c22f8467055a0a9c155834706561d1c1ed88a70452117c1f68117089e074a08bc8c700c630bc6e8806312e2231c1ab8c630a6630bc60b8117136226a44d389ad1366250c2ae84e91c4d0cae15582290472018c22f83ed065602341ed88c71582074c6178d4702b60b4216bc2d713da24842af89fe85af3c34489890e84730d341a482d700c608a4296823908de117c15382ab12020e1c89a8376870f35344b785e312e225541c4897312c2238436e83871c550e2650d89e911ea283c36e83ab070f2354232437780c608a41f684bb08e2119c330835906ee031c29080bf0846160c41e83050386080c1d64377889e12ec1f680d706eb0194760435987da3b4473c8ec51dae481c934885f1aee031c685434d85ae018c114852d047211bc22f80170046064c090857f07b62bec076434980c60d1e238845f055618c216bc74b00c7018c08ec44b0451018e03183590ea20ab423882ab06b202ac08e823300c608a422f82d70c5e1c9455b85e318ae2fac2338471054e19846338c7b0b0a191c4bf42d785560b5a184ccc51a0633544cb8ca485af1d141be89fc823b018c1ac8229084611bc011811d05ae1d440558afb05560f6c88189011f2623b468d872111562cf47ef42d7823a018c1ac847108ce1d44392872701562adc9148afb054e2c8c4818923123a190463d411d80c60d64542406380460b5c0318229023a0e1c35e85270a5a005c09082d885af018c08e82b901460b5c17c878a85af018c08e838725ed085e69e8d6b001a356a08ec06300460474114852d002e149c09086bd05720fc41f782d905ae0be4391411d80c61af4114852d06b204743a48217139e26ec4e588e71392119445b8f8d1e6a1b944d1869d0de224a41e5928b0da626f210bc06307121af411a82170e92047411485210e2237441f883ed0bda0abc772829d25ee46844f84217857211c422f8ab70c5e0be48cd4063845214b400b802300c6149c092821705bb15c41c58768842f08a41f687ef0e92008c29680170a4e049429080630ae208d42c18359084611c422f83f107de119c10b85e70bd2196c317883d01560b7439181d311d61a744f285b7060b0fb443c8d070962217c76042dd88e20d64233865b0046005c09283ed25d20d2c1bb896f05ba0e7c51989b723ba1b6216ecafd18d62e645f28c4f186e31bc3338616842f085c05a82af076e23aa10bc38b0e4e230a031c2290a5a1d2416e80630de2149c48789051212237c35a834d1e923d3c45c9185123d018e16e86f100c61d242c183590452108c238845f002e119c01183ed023e149c07f87190e2a1c5c1828217033e029c05f8597018e0a8c70d885703a6198433381991bb10c1638c87171b9e381210bc0ff143626744e4885911ea27a435a821707910b7605580630e920d64114847108ce0b7491486610cb6179c00f80230b2e14b4290832f052e0a747b642dd860a018c3a4822908be0fc41f783ed05ba0c1c18483011fbe1c8c35d87ef0b2e148410282670f760d3c0e942dd87e20fb42f083050e9208a42c5852705ba0aa4475838d01690b762f682dd177623ac356430580c60aec1f883ef06920d1c182872280c711bc011818f00c60dd4881406388de018c01183f107de135c391910289af11bc011818b045e063c1dc830b0412119c238922908de008c0c5822f08be005c053818f0772160c11484230dfe0fb42c58d2f10e63cf426b8f59218e22ac5d349278a5a049243ccec91cda33f48be8e0890af0fb47108d9b24b2211c40e8ae510be33446548d2919a90d6643c83590d9e1bac1e5822910ae023c22f83ed055a231c0e988eb971e256242bc3590d9e1bac1e58857118727f43a2c3f107d64d3a1acc85710f20d64051828086b321e43a286cf0dd60f2c114844f06a7117c1f688c703a60d3c4c889a306a624221a7c34d120a0d3c4c7434d86b20d3448348839f72272a43cc6cf07e20fbc055872290b32ae44e448578d9e02ac55b481792c2255c08188e09027253c50147ef889e08a23e9d3491ca91e2e1f883ef156e1c8c140472d988225c234dd1fd03c90d7e4e6899106be2422334c1c90eb9198e4a889531282252447f8a9710ad0eb64b9897112c6249c1d68960873f26ec270839e845302ac22f872d08e21e2c3188ab7060a1a6c38a93d7068608a4156875105f20c2c39286690cc611bc1f6826d0b2e466c7ff80c5019a2c8c1048acd1212241448f8907136e3eaa3c5c6690fa637443c547d3845219a43e9872d12791f4e1f883eb055a4d3c3a6478b87da0fc412f866907d61cb42f8822908ce11c49c4874d054e19842f0824d07aa1a6c34983430e96172c35086630b2625bc7b5842b185e3a1a396c66907e20fac39686b90f151eee4e589bb137a24a454b88588e5b08a4155874c8d3708a434d83db0e991ab64b0896f12ae24040828abe8d3719a416ec3f107d61ae416e42ff87e20fbc17f830b0e4519a6114847108ce17cc12a82a50cc115be36885ea873f272c4d18991171e2afa196c6d30a5d0bf6153866084ab17cc12a85ea8453)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2744347855d0ac62754486859701221b044eb80b5122a0dbc4d2409193be023c4e88563121a22fc44f88b71006276c4c9810311d2024437086dd0e0226944f090a50c6a19aa048c95f1dc20cac0518373137207844d2839b177d023e031847108be0fac04789db01221a8435d86bf0d86140c4ef89dd0c56275c4c983170dae186445f88b91bf2219442085bb058a19ec3864091811e084417d811700c60fac00b83ef003e04647ef81290aaa142c07982370b0614a44ee88e9064604041d080911d4233a424884b10be221142e68f7e82030c8c1f883ef0dd61d1c7a089df13722694351839b06a21b5c3f988b9121a3d3c08092fb132508de108806307d63a84047811705f63f7c11b8a1513aa04a42c2806307d62a1472d4237811e275408b82fb1fbe04a403183eb13be158448682370b0a396c1198f9e846f0844115c3eb00c63a82108c45f08ce2eaa094c06307d604a42c58ea682531a5c08c808f13b6045c031847108be0fac23384bd04223a7c1148ab7142a3aa43338eab0252228414e8dae8453018c1f583051d56199c0ef8ea8842313f438b808f13be11bc7a283f107de27743a9874b06f63d044c988d11349077e1a3875282330fac03183ed1d31023e03183ed07d63a6422f8467011e14a425e806307d6084408c8a271a4a0d5a08cc5f30d7e17c422f84670a5212f41f6811708e211bc1f883ef1fbe0d647ab8ee5060e0bd418090a70232059411c8f450e963d0411482b5046e008c06381de845308dc06083b2823308dc7ef846f07e20fbc00f8467004605bc08c8229017608ac20b818f05ca3d043a5422995f6035a108c45f08ce023c29484bd022e0fbc045835704220aa4316421188be119c0478529097a022c1ab811700c60fc41f5834d045210a41ae825506b23f7c7b886bb0a06339c3a98cad046e0844665435988ce0d621aec3f107d641ca114c45f08ce023c29484bd022e0fc41f582290b96117c233808f0a5212f40458357022e08a47ef825506b31cec45082a70ea108a629486bf0a0608a21a6c06307d60d62047c08f069a1aec35f92650ea50d6667584291d450d3622f8467011e12f4625811706ae14dc1a68a150ea22adc15683eb27050d3608b845f08ce12f41ab8fdf07da1d4c1a68c5f055a17c21abc06307d60fb45358c12869b0fbc1f68305126a3f7a182c73b0e950ad61bf8f1a84530fac0318c13047211c422f862b04523a8a11cc3eb07de1aec28587171fbd08a61788d4c842335342aa81ad0ea60cac1b5408f87d60fbc2cb858b0b26084428586bb0d7e023c22f847107d60fbc28586bb0d7e18ac0318ead002e007c04883eb07de142c35f86bb05523532047c06307d6023c2148ce8811f117c238862b00c60fac6f98e571d4633940a5808e8423018c1f585931d42018c1f5842919d2007c843411780c60fac1f7801f07da1a1c6088089022e142c1088b630b263054214908715d9085e20689f484230fac1f78687022e142c04483ed00c6304422f84670a52059425e811d95da10a460a411781120fac1f6806318221b3c36886d30b1613f49d2874b16c63e3c5c28729046e24645fb81ab17a9023e11c88fa8113276c031847107d6119c36886cf245227644f0863b1851018e08e8063011e08a2031c22900c6045c04487528287284c31f898a811304742f3842308be11c40a180630c56045c00b846700460fb42c1852d09761d347cf80890b160aa41528d4d0cbe20f48528359060a0d3409080b503ae035c5888eb71cce3af467a91d51ac104760a18063022e0fc41f682290ea61d342f6852d1dce0d5c4e18a0b140e23bc4a68983073a1a8c5e5824f079a3dac1a5835d06a2084408e82b5135a085c49943578b6e050c114806308be11c4315811d089e341a1a2c491047646bc208411d87da018c0a1845f08e218ac7608063022e1d4c114811d0b06108c22f8471028618ac76683198922217c25842b58286018c1b542178dee0d120a1c1430113018c08b80890451050e22f8467114e018c08b8f7707e20fbc11485e90bc61d4c3a6852d0a422b240a186c116423d0436d873b06ae0e4410b89cb12a223dc4fb89b314220c6409882b51eba0e6c1288f2a842f374430882290bd2045c10b894512860d4470742178d46374430883ed107a1b04114852d0b06108c2d5846f002e008c23b88b910821c2c38685551cfe0d2c8cd82d90242028c11a8acd23420e3410b43919592018c08b89cd13da23ec4a98a1d13f2284c4da831d0d4e1abc0988251056a464a1abc0631f7e050a1a6c11700c630d44ac414380c608a408b87530e9a14b42f185e9065e0d340a188c6857711c4233865f2149050e1dd86f700c608a429081171eee11c423387410cbe050c38782a3072d050e15d82290a5a007c0118143052d0d360318229022e1d4c2f184230b5611c423383ed06ae0d341cf8e87071e0e440c980a3046a48fc6ad82a30cbe35ac10b8a831a290e7e1ab8063022e08a43a985830bc6108c2d5847108ce0fb405a838f0722064c051923f0546197c1cf8d771ac22c448bf828d1a310e7e1f68da91ac62e343ef434d86ae018c11481170ea6160c3a684231eee16ac1f783ed0c220d3474381cf1eea1cec41e838d89620e26423881d18b50d5e08b80630fa90d36238845f1eb1045e1a6811700c61d2c1ab92870556) (ReplayFast.packedGroup 6 0x23607f80891f1e023429682dd102d023607f8f8f01161c9c38f87250e2a009422f8467023a028c4ab896102060234470411d88de0fc41f7802303d2079c11982270ea23d040c8408b804a022a07fc0ff022f022400b8023024e14ac08f40ff804a018c238845f07d60fbc07f8b83170a37e455b862b1582170c6f9811d022e142a08ec06307d6022408e844f19590476044842307da018c1f58df1092211bc5c18b85156e117c2bf8df505ae160c00b802f1f2e2a9469040ff87d6009403180ff1d59045e11c845f07e22f8207fc47107d60fbc08b80ff023a142c85e87250b162eda08ec47108be1aec35f862a81ff03fc1a4411788be0fac1f78467022e1c54392871f0a1602364538089011a14b403183eb1a3a33fc7ef85250ea20c2c17c8a3b02dd045e044808f8a5a077a012c08f0c220224237845f07e20fac0128a1712da37444ce8317230a22e47a787450b96286435f89e9022e1fb455f8ad711ea03cc48e852d259208c41958752822f0aac7794025811e02242f4808f0c221d140448025095612ec3a982a7055625bc49e89550642094433940258d961734031847107d6009400f846705f6045c3a587530d9e0f6c15382ab0cbe09744b78971127a25547948c090642094431f88c7025622dc611895907461fda08bc08f0c221734044852d022e01bc293811d054e0a8c4ae896f12e224f44708961181222e47a791f51ba2255a08ec0890a4e14b4308847108ce197c08e83870e8e0aba08ec08907da149c2c585970a5a117c00b80231ba20aac092874d214a04740e98769025104761f5801f08ce09e434980d7231602ea08bc08f0c22173408b8dd105460aac3a682bb023a25444a98e97128a2f2c49f411d8b9a047450e89a10d523d8208ec2651ec5045e4b789711ebe24f2082c709016902462278088811f02442e6808f12d902462e685ed05520a944b7896912aa18cc98a88d8811f0aa42f6408b80c60fac75640898112084403180910116148c115808f07d6312c674408f80c60fac1f684291d31022e0488063020a1d1c3a1808f0a6a08442cb808907d6007c23383ed0116045c08e82a90be605a405180d7017604e41168ad302e206146038e25038a05bc187821703c626444e589a3230a25e41d1880725e1085e3a3874313da16044d041e38122162c2cb897503c6262449f897707364bfa0f1c39d17622f2c1aa89b282d3018c3a387430b16165c23783f107d60fbc00f8467004605a406b80bb045a063c7a086c11a5e2af448289211212247c696890282d3018c1f583ed04fa09e46e88e25118e04a61a7835e823b0a8c08bc08904220244045810507e20fb41e787470e8611c422f863100c60fac23382af022e0d346a685e5023a197c10b8ce50cce33b208ec06307d61e4208bc47108be18c403183eb07da3a6c7bd896f12ba25544b8872d1795022e082808f0a6a0fc41f6808b0be23b9c08b93b1022e0fb41f88105011e14d404585f11dce0594037809100c61d0c2c5859707d604a459a80c7157a078408e88fe82530414047853502be02442cb83c10182082208bc3ed07e204140478535011617c47738063178205940af806f01221d1c3a1858b0b2e11bc1f5802322aa045c3b48663023a2af46e980bd031e062c1dd8208823b248448f8d891cf9045e39680b4820b023c29a811d01164f5c0478535023a022c08b8211020a08a208ec117011e14d41088105011204a40b3815b03c605a403183eb07da047460841e384220414238846704aa38bc14d866082530fb41f582110112024403181170e92023c29a81050b16165c23781291c4a08dc17b830302720b5415a887303c50ad6031846f07d6008c441818b1ba6242447e89110ae6243a11bc2110122165c082808f0a6a045c0b7928505f208a62f98169956e1d12094c3f107de1c8c17f82f902dd045e3a682ad07da0fac1088089022e023c29a80630e9a17cc0948f57060e0c046a383db1c4a0aac61783470d260d0a094c47108ce0bf208bc08f0a6a0594048858b0b2e018c3a683eb018e0aac1ed81e9157a2402082c089011e018c1f5835702d2289a080c647130e191c4c2898c8123023c4964089811e2744044809113ba1a9c08282fb1fbe040467f86f113c2388c4d24105811e27444ee86a713b6024404486d505f622dc7ef8f8d0db6041467f86f113c2269471583a712f6242c39b410593b6018c238845f07d6277c082862b13ae1864756410593be02441f883eb0b96024404482fb1fbe1b6c04789d113ba1a9c03186d5117221047a1858b08be005c1f7802307da1844316870b0e1a158c1a5890d0ed203cc27584c113a6148c28d812505ee466a080c9d5012202244ed821105f63f7c04789d100c611bc22f83eb13be44d42ae82291d3d02464ee86a10daa22e47a188bf10ca276c3508089011e274403180170046024407984eb0d0213044e9810113be4a244ea8523024a1b044eb86190b75040634486b90796275c4c9823f1f46251a048c0910d723e8c2f94091842222e47a189dd0d42023c4e8806307d60fbc1f689df012237c46f984eb2512124426089d50962274c42285230a36209c474812b24061eaa048c08f13a211bc22f913501220d2c0808993020a040c48688e91dc2257a080c6c1257617ca048c063011e11bc22f913513be22e442086a113b6)) (q (ReplayFast.packedGroup 6 0x8446268142842f09f45e641438c6a10a42488827240604c477d825f0b9a085c0a18e5d04fa123451591c91b2e3c040ef828307ad085e72c8e7106c209f42469304842322b44228efb042e0842113c7930a8240e210bc4ab216639e403291831b3908462148491115a2114413920300aa21243b9807702623bec423881d0eb61b2c3da83e50956040c108821700ca460c5be8b811b2d085e0a18e5e842339cc03291831b31078e7c89061116a15046ca88091c41077e02a8efb104e491c991930e83a7012c093419588ea2c6a0c2c5fd09da461a0b4c7db1f2244c47cd8b7d116a0a2c3738c0c82873ce41b0413987f2311440d412f8376407a095c0170c0e129c04a848916a61c6a093c017008e30942438093053a129c0938478810b17f47c887c70fb6188404282488253013c24a802f25822dfc25991e304c2098c42388451f221f6c77d80af025e0ea43c785fd240a187c30e86e10d5616bc42883e70eae132c8304127890e011c8a186f50cc1047e44784b2823b1c5485f40b98a7202e429b4119908e3e4445a411789560194732410f802e03a402480268217195c9c74103856e1d52080cf851b6103fe04b85511fd902e635f9000816f15047c1408f83b2476c2a6808e814700c41fd409189b24aca047c0e9008a45340c58a4f0412468409c90f505a6047a001c10f0006042a044c05909324474001911080c7005c0e3854d01d2440c5278fd309160114601857d233a08bc8d09055041100961fa88aa8047172c0368483206a405427a8578803f005c12b825b004d005e044847108be007c01280170bc618aa00bc02500461d4c00b8a110046271418e802514261a8c00f861108e2117c3158f770e9a1b5c45c884100c62c8436d86f7135e1c32031c0171422008c4e2831d00c6009450986a3011214b4478852113e61b5c45c8f43133619c429389e68047008c012c01f0c22009408e8ab6804b018c1f58c1c80470d1c00fc0170112008c00f85e712d5007e0118017003e02242f1896a803f008c2f6801f1a9a27f4047802500c611c41f58467054e1984758896d12e619044aa4025864a0fac031897108de117c1f883ed1dce1d1c9d890e90aee25840128964811f008c00f85ed07e20fb43a68ee7055d007e01180b90bda023c04483f107de0fb404882b907961af41be87230db61bc479f801f05ea0ca429385e111c225844b7897312ba18d423289b72699024601189fc811f1bac1e589fc804b157475440239582005c044842300c60fac1f68023045602440128e9b19d64c3c02a8829105a401c3ba8fcf1aae028c08b8df921fe032c72e4025812208ac01280170232023403183eb19d10236987808ba7723f3a012c3eb07da0224048822b0046005c031847108ce00946a880a30116199c74e82a3055609e41a986608117022c044402587d60224048822b002e108c0318025108a209c9879213190a02fc64d408b941e179c2f18812804b08ac24880890122008c21184b10b0600940518089055609e41a98750804b018c1f58d54804708ac00b808900c60fac1f680230556007c2c1844f1d320224211806307d612442588845104e4c3c2088c8500023e5a011c119002e0224211806307d6124404882ab017e007c2c184b1108a209c98792131935007e15c8fa90ea5005e045808f08e2117c318808f011a11c422f83f107de18ac360810116421b6c07f8f81064a1d347a08017143227244d883510049005e044808f00c6023407f8f81064a1d4c25d845f08e218ac0808b210e9a1cec1f6883d0b061b6c21183eb002e007c743810301462d3c6a4401f802e023422f8471011e18ac0808b2100c603fc7c083250e9a1cec1f886c107de3d04044875309760b641f585e908de007c01183ed0252028c11a812b17ae06448d090e5016e049c0a18e9d1d563a9472f813d1ab1050e2e6863f028625dc1a88978824f018c1f5812719d904ae047808d01fe3e04192875307e2117c238862b0d820fbc3a68f41002e04a411a80a305b211bc34d41299212241c1a88920802f023422f8471011e18ac07f8f81064a1b04044875306520b6400b80230326149c09040ff811a117c238808f0c56040459086db01121b0415c8063002e008c1a58379070a1d741b387530a5a040c07f8121032900960478025142e286470789c8824f18fc04785cd127e050c13289788207023c012891f1212383c490410188be11c431586c105f23ddc1bb8f80811f023415c808b0e4e3ebc55b408d811602340478103004a1734031847107d6119c38f811d156e33fc9148c29274a0a9c080411d80c6117c1f58467114e3472081c089002e008c2938926811f022c0468089002e008c081808f0249040e0ef80ff8a4e0222046c08b01fe0224211806308be0fac1f783ed011a2e0c5c28df1156e18b40518d212656077c2c184bb18ee37ca046c08b01fe0094238845f011a18c40ef80890a4e08d4044852d00c6040c4d0899f11c62654352846511723d0c420811d0aaa1c2c33e84e4823b028c39c832b03c20d2c1b9899102e231a44c74103846a028c08189eb13da1aa48c288b91082047439c832b03c20d2c1b989bb02e231a44d3411d8aaa1c4c385835b0dba26ec3a389ee82070224296846f0d6a040c47d8675046a022429680a30e720cac0f0834b06e6239c0b88c6911c9) (ReplayFast.packedGroup 6 0x362a191c48d09220f9421287b3240e211c422881d1df6209c5bc803d07f20fdc2d585b10c5e17d48d4832300b2015c909925b02061ff4365853f264d0c8e6498ab519290c1618280c71ad90c864238845103a209c1fc902d08210c166b6805d04fa123418290910b5602fc19084250c2212446e183890cfe340418e803126510c868598ea6860b0c1476a828b1b850c7677d8827188a3c0402b921324b6094c8664317806201542128491108e2114424881d104e1dcc94e83f924064c4487f85b927850c1625582ff80ca3b5217ec2c500050be62eb85a885df189c3a642918296369a12dc25b0ad215046c8425b83662a3a0cdc1b3033632ea0a1d34521f10176732814304b60174060849107ca00d404e877f0eee1d8477d85fd240a1fe4198853b1b3601648c7875503d605e406c829085db010c0ed850102ca16ac46942e58892081a16ec13307490a460c88e20811b0aec2a9405d8522023466990b91ce9005e00b805c8283005c0a042d7802e394216ac0170a85058600b816085a7005c3f242bb802e1bb215cc01708f1009e00b8026856b17dc333803523623f0c3bb9007179e0b1a148ce5b04b610949ca814285170164158425b84b6350a094c5fd025109963ce800284bb070405a40db81b6483212dc0c7028509565f08bfd0e2e3dc42bc4237a30646fc906422b984a450c19f87190df908463c4904a83c7404c9024143811a334a094c7cf02f9045e435879b0005023608b8e6500aa10a409481431a86023462c90d0828700bc248842903c6050c11582111f2d08ae0a181e3092210a469d92f5103e212425882118b064ce20f1c42903c6124469d92f5103e212412a41438286078e3a78e5a828710a469d81c11a7104a60948e65022e458435b81e2825304a408b8e6500aa12441f280bf0286084413c880906da38840eb822b005e015424883e5046e46ec6f24229805e01541f28228846f3d9c6f1422b9b3246ec6bc42118286366c10880b48453211408188450452209c365930e8423011c243804b17d611148a191211dd21cec6f285ab03be1f140be414383c609e46cd81431cb5078e05a84290382396a0cac6d126c104a608b802f1cca0154248842907ca06542aa80bf02524b6c333920d0c6e1ed43ad8847108a212413082630d963bec4138773240601dc09881e323c6463c77c81030eaa0a4426381770dbe151a0f1d1611b2d04a62aa842917e22fd46cf812922c2367c5fa8bf1005e015424884291cbe4bd42db924f144a206c115826104c63bec2588f01231e161c7758874832b045c0178e6500aa124421483e5042239dc96d8667241a18dc17687b50eb6211c42288490d5616bc13082630d96209c3b9920300ee04c40ca91e31df2040c14884c722e90656333849107ca36640f18d96828710a497a85b7144a206c12f8efb27b1045e0ca8143005e39942488429022e351411b8d9d01a239747e78f9718021ddc2c18145104e480c22284f9255108de6a2802f00aa124421482371cba3f3c7cb87770ef6160c413877304af480c03b8445161508de11b8e79015235145f68bef005e0154248842907ca022c98785cd206617d423184731f9e43447cb877f0eee098413185830ec21d546a7827504e204b47924237846e351208bc1951cca10a402581170256095c06890971cb5095e0a18d428257181c2538a2b2452175c095411782861e0c0ca81431cca015424884290956045c69e8fcf21a21ddc12f8827261e173411c85ef1cbd08e6017840e832b065473a4237895601948618d9c832b050c7328055085206542e2825d0c6a181c12b823704b608e47e790d10eee097c0ef90e30caa17b211bc055085208dc687425d8b8a01bc25580d71cca015421484ab1a7a08de51490d0832b050c7328429032a18d412b823704b6097487580d11cb509766a080d11cb1096e017849108523e5c92c8b19162a08a46a04257892210a451585cd261e20a4415900710923f3c12ac4b1047343ac6a04195828601bc255819501ad08de68780d11b2d06560a18e6500aa10a425581171a7a397c621922d045e19ac2d58be7113a2d9c4428f730eee4344413887f261d050e0ca9161028506560a181951ce908d615185791c3a40dc91d9014832b09f4545801704fa122c0178e65092210a402580bf046a08dc25984b10b0639dc622881b1b8216ac1fc8bd5032908de0178055092210a41f28847108a212440e8efb104e040c3b98f01231e4c3c901807904a60ea409b86cb04c60bbc4008861111608dc32291e6846f397c43f83f8846b005c24884290096365c5aa885f0962160c6e081958e4a06543164227805e124421483e5108e211477d8827188a3c048c7930f24061ed41478645052204dc13182270ff908a60178055092210a41f28847108a212477d88270ee63c048c7930f240601e412983a9026e098c3c988010f72222c2e9859d0ffa15040fa4143828642cc73a41439cca08a473a8635028609f424690910b5608bc72d4233802e015421488451092438c0ef877308d2194c03c825f07ad08be0178055092210a41fc924f103620944138775261e480c8d380788457211c422881d1df6209c1fc8e5f279a365a114ce6500aa08a41588e768453366c108c1171ced050e017805508521d6c45687b50b9a211c422884904be098c40e877300ee))) (q (q (ReplayFast.packedGroup 6 0x160c11b803f089e2a8405a803d09b20caa01ec03d0c0e0fdc40d8efb21c62b2c8c78469041e084c1ae82c510410d762458dd703962c92195c32d062f1eb42e88674846f2c1439282358f5a1d2c2de85d10e7605667b88674827318d41948b9f03de1f5c19540db845618d402e84fd008a076406d8159046a04e4563415983b2011427e805d046a341c0b2815903de113c74585830a3614c211ac1d9008a2a9206dc0a909fa3e7410191db03b203cc31a855504fa09e405a80db062e07b40cc8a451482139c980885484674584756422b809608ac05f8dc88273113c0b281591d164d5206dc55501b6160c2bd8721091615e4915804b0469047e3b08f23109a223490693970846466205ec139002e08cc05e8a83046d02f611b8667092202f40238a0109f2497421185ab023d02f602e8237017a199c25588ad0c2e211c032835d22c235ea1aecf910bee13f47d9853b1df108de8b08eae846704e400b805d084a08cc11b842500b2155424883e518ea00f42db92f51046206c40f87cd0ec23bec41385fd06ce091456580572426496c3aa8249240a22443ff8289050a1b2c26483130dc2151a194c059084a43fc0a587710ede493c40e87a1246908ce21292db017e372a09cc01704660d8409c828b06b90c5e8b08e32827308cc02e8ed9018e155468381390b72109402c8317047619fc622876f103643fc988929d0292084c1944359884a12445c4867f06b21e844224361802e08cc0548093009612ac1a2c7250b163c64254875306b61d2c1da933705a904e601e842502720d620f7c42500b200f46f7823b068a07bc4238845103a3bec41383f707f23c0492d85b104a621ec7a985d286b71c9478c87ac846708cc1ad435da2c23ac21adcdc90956019476c43598922109401e836084d31714757425b80fe000a119c04b045502f66d880bd19d108ae2c58725091609f45cd86311e3205a68ec857681b70c5c11d401780ba0d741ad823301b60d641b7837704b605a4054804b088a0d9c1418c8d167a010c13682e5189a309467782690b4e005c79482af050208ac22e88a10cc240d439f80ef0412456c186818b15be064212dc25b1aa90dde02c8a391a690dbe11980db06ba2a0c6ba43678ebe3c021afc16501d207147e0435d8466036c68b80c100ba0d6c2c283590466036c248835f18fa10a443e825b005e21146888da7104e11140a2814b24060d74686435f80ba0d6c1ac823301b60d7c1b38c8c86d74484230940086cf18d42c283e50852015443e8847108a21243ed88270ee64c3c365802f1b4e01e40a8814904c2074a1afc585095601946488b45169210a402a887d005e211c42288491b4e1f6c413877302a20524987807904a206121aec50124110d6e11980db1ad90d6611980db1ae508362fe820c86af202405a411982324b2a12dc5b704b50c163328cee81b7031c06d41df8b4a2b2a0e9c1030309036e02e830503be036c0b48d0719d2074c404805d0b0a124405a8709036617f4106842324b238fc1aac84709b22c7c54c420d8e12011c2439279080a13642d5886f07a1074e02c8a39198505a643e88451df63c04413930f04a61b2c2148491240621243b9884710d234ac0f781f100b216141f2802f244e44040818263041a447a06dc05d03be0c1406d816919d2074c02e85852556211c7c88b2d272d0d4e14e8194869f1c2409441d383a634221a3c7091fa9074e6518b0503a505a602e830503be341c06dc42900aa21f442388451092209c3b9930f0b9a1b2c1a3802f00f201dc12f826304c2052462687db07ca12ac1a7806501b6199c5ad8168869f02fc5ad8184869b13641e8434989b23bb21a3c055085221f4424877321fe3ab424380bf067f44846c242ffa242385a0efc30500ba0bfc6808059009610a47698319241a3b547538487008e319c89091431c1a1cec87f81df0edd0c662148059005e12441f2884510923bec41381030ee63c0402b92ad261e480c91386cb04a6098c400888b10c6143c34084c7058e174a17fc3051b86012c25582ff1d4e319c09343058922017421283050b0a481c4238845103a3bec413833f00b22abc78080572426496c0f882530d960c6497a8d06867f01741829207108e207497a833f017e329219fcb7900b90c8e65280651a150c7630287fc860b0174191830504760c742db8d0106573e1c1098f5a863b109402c8305047619fc01e84911a060c743b7881b21fe4c441fb83f90292084c2dc8329a31e44ac3c3882b14090c8e05f8dc286330f940188da7253a040c88a928a860b211c18b881d25ea340a119c3050466017485c80c706323552190c373055d0c6613680c1018e124421287b3240e00f42278321009a01648728d0c84670c14119805d0632012c1918ad117b23212191c42900aa21f44228849104e1dcc98785cd005e01e412f85ef1aa90c6602e8305046616146468425063108ce02e82330651096e2128389240d08ce13e80bf21660c8c674848d04fa472437f80bf0c0e024c2c2842900aa21f4423884910d21dcc87f802f046635ec4388ab504b50ca613e805d216602fc1918ce9091a161424883e50852015443e8847108a212477d88270ee64c3c90190ff0d9600bc6d3807902a205241308329155e4ab4081820d10021a0c431853d0a1d0ca62488db51af621c455a8da11f96) (ReplayFast.packedGroup 6 0x16401a849107ca102c8d8877f0eee1d8477d918f03d6040402e81b1222217f490290b50ff20cc406c853b032238c209ecbd3016904068d887771df6463c0f5877f0ec2016401a849107ca033c2fe92050eaa1fe419880d902ea14ec0c88cbc8047008c0808fcf00aa10a42488ad88203008c222806d002200d42558101041604f4060806503a62d4407c84d92796026c3be8f1d04ae16142b6835b0dfe2c3484588bc84af11142e28485080a00545a880c100da2bf4682908b094e0a7416b82f91255074e080820b1726074c2538035092206c42c291d10efa1f043bf87610f9a1ddc06083e51a0e17f43fc853b16c22cbc0f5821f044205141e18b0503fa07fc222806d1dbe4f1462685ab0bba0924160901683a712ac03280c11a1104f60088023020201b401a813d217217145a8848501f2328456a84d9211618ac9e591d10b0a054e37f8152827b00440808dc31946008c1368035092206c42c291d10efe1d843bb83e51b922dbc5b985fd230e48143fc86e707464a4c34585410a7a17342d58a9d0c061c1c384913a8203102c080805c82630f84854410181864e2a011c0110046040409e8ea68203216c6d8402388160174011840b00ba095402a84290c2200d4248809d21a22be43bf87770ef609843b088270ee64a64901807702622f42011c0cf00460154214803509220f9404e877f0eee1dec3b088270ee6434494c920300ee098c13086cb02623ab401a872f03a5008e0618c9a802300d4011804b081601740088101222200fc05484ab212e0d1404b8e3082030044011804b095600fc84b80bd04d201946d840118046094425581011f0a004405480d68023111424184f90806004492b85bf0b8e16ac8c48f85006a02743bf8893009612441c38f970b060cb480a85770dfe095c1918ca31a0e129c47c862084af1dec3b98777104e015412b4387a4ae16ac8c48f85006a027420584290646495c2d58f850efa1f043bf8893009601741c38d07095a3c221c3c445090613e4201801124ae16fc2e391891f0a162c19693390a7214bc80a93cf028a22bc28b822502de0f0c1358751189a19541bfc65123f50c8e01a809d0efe224c2558323272e32dc2c5933900723382080c035013a1ddc413802308160174248810100b2116c674844f0b1609b45e092932706173435f93470829040601a809d0ef61dcc3bb88270efe1d84011840b00ba12441f2837f15f2040402a90d12532480c03b810304c609843658149070e18d40c290cc870f12ac1c380651d5d0dfe214810199d203040804245848a0c4c1244255819e33a2011d0a304aa008a1bbc2c5036a000a12ac44506ed008e01182550416033c674819d80b200d424883e5013a2be43bb8c451df6209c08192130d962f1c09b819d18d90956211825506ef0bec1bb42558852108c8d8877f0eee1f3477d918f019e07ac6058cad006a303c5338cd927120b1412f82408047428c06180cf04aa0dfc02a858d006a0f8460793a524a21c5c6d8858d24ae13e422285bf00462c7483d43879b6a1cbc6d9437f806a326c27c918922ca11148d88c93192a1dec56d80dd0f36299c83d8c99028a3fba12ac4290186108c17d80cf0b1a326c56a848324ae13e4118c5bf046209521bec7150e990b06160832e86f742e476c43798b0a06c45a5437789f2495c2df85c70b1a0cb480a8fd9046308c483d436f8bfa3e2479b43678bfa445c85a87f906c30cc406c93ac86bb102c829907b0a1a133c20a85cd0cba17ac39d8935206902160378084812316ac0484329888a0ca21adc607090a171445e8401080a1bfc26c80490ada06dc65a432b890a171445e856508010ca630384850b8a22f42008405002a0be4582871521110c668448b5085231ccc1f086eb263d096e77d8827026d094e065805c84a3026420580cb002d08ee0168585052107d62c2805c82f7016424883e502f504de8c78f012426496c1d48253026e07d47fa87b8846f12441f292f51de2206a11ac81b104e4c3c0188055104a1dd403c8251249612449018131188a4332119c7851052211c9f9867e8457207485b8d82842709e40eb836c83df17d48d440db807a16b41e840859ae642e4646403d8e12186c1a34017802e00f40f7821301b6021400b803d03de036c2558d551f0a035a10dc68d09f649ba042c05d009635542418f85088a448492b85ab0b7e171c646848309f2100c0148013094e025402a822b0b060cb469390150a0a086c3948771010a02d2115c429094e02542488da70962052c4228b13104e405490182b90a1a4daa06dc0db0427012c107c03f1ae507be0f7803d00b20ac46ba41ef807a345c01e84ab03bf01946ba40bd8b160d6a01ec017007a02f2047c7b10fb6060201ec03d01b607bc24581df0396153451b81ef0152017401e80db03be023c2a681cb22c2122c10780c719d1083e2488429063212c46fb80b50b06394c0a581ab058a15e43b884d904b5077e8b081df00b212441f28df7151a38c20efd1db04f2458402e8e3103be02d20f7c03d01b6458405f8db08273113c136938881b7109497a881f109208ec2c1933904b900f602e822b01b600f4119804b007f1c942c58f19046900f631a83f3084a00f40f785831c260ca4683844f007e13ec1369382807f28342978e470a1a2d64565403d884a18d4025813903de)) (q (ReplayFast.packedGroup 6 0x33ec213928d1e8d08d600882e483f3079c30381810fd207e401a82330eee3bec118c011046239aa0fcc0111cd208d471d41e78302004413d8bcd019e030c1548ea08303060411b40158c0e22f42e28445002a0b740fc81fb27890606160818105f6096c0f380158c0e22f42e2848522422d4422281e9080a004c00a910305f21544915908883cf0b04008825b03ce0b9412282ed094e28ac2e6829d233e1cd4148805519f50a460088e87177a4ebc3bd881f0ee61ddc413877f081618d46288c551cd63a8467d87d316da4d645c0923f245e10440a485b10522114c38283370dd10bb66d6824b193d0b960608dbe84b7079c00880c31b7d079e16081810022181c0f382e5117a17142428e87177a025c8908445275e07a4202877d00263c748818ec71c0e11a412d42e585820044743818103ce02a42058ea1042209b40088bbd275e1ddc77d8f01231e0ea43bf87cd00b212640b883e51d4200dc02d8ec718aa39ac85a828500ae2f042d5803916d209245a3831309b646d20f3c0111d0e079c17281bb036a03e470242e5813e181c45e82fb0eee3bec8c78f0103d60a0c0ca82dd8b8a12145a88445080a004c00a82f90d764224378938c85af02a4154c40b04231f4c06841818022060471e419f8932016410841818582067c0f280111ace004474390110c2218d41548dbf053a129c8cf889700220602154c0111d8e0224735419f833e0b0430380c30022359c0088e870516068c0088ec7056646c43be8f1d03ce171445e80490dde10220f3c0a90022102c75080d1019e1f4a0cfc2c1033e079c008863505ae0b7414e84a7233e225c6b380111d0e18440c0d3af0efe1ddc3b087af066a4d9c0c08a6d14a20ea433682a9113629343f1824f05250b760088dbf05af00446b3805900223a1c1f281a318da381a160c2fb007d0afe2448b24856b122431582bf0aed0a4626f84db264e1664209408b8116109c015805507ca49247b2922f0ef6098c26d8773103e2db47a38759025a28243d188811e6a21fc899428b802236fa12bc6ff04ad09a60088ea084b706dc45e90df0dfe14ec12bcb310ad509562138251802233ea122c0111d8d08de0088d66846b00d48884233950e4744710423180222b2c71e421183da0842117c38b070108a604b80e9004d089e04b916f0571083e65581bb1965074e3058f7083430f6406b417ba45e157c7cc4179889e162c96a40239fa2401c423877d1e3a161444a8423004505de8608fac82eb007c2f041378e2e44d2095c4890671005e2e08400802304ac214840b0022005c105825109220f940ba8179166e2cec145813702ee35b45b283590cd608bc11a889d0b6216e494e84db0aae08cc18e880e82ef102c0088017041604ac0ba817904a20a2c09b8d7505f6083a09bc02f08521f7c40d8efb104e463c09b823702ee05ea0bcc175025600bc02a84290816004400b820b04a212440bc8d551ada2cf40e98d75045212c42c1844507c2303c98f82bd0dfe1cec69382270ee21dbc434882704b6480c0d085410a1a15ac26c852e844f111417d8077046201e20e9c25116762cdc01780550852124411384b3241a31146b9876f0b8a074a118c14504be41ec8a0868a83a728a403c4179802209446aa82510022102c00b82fb0b22120c59e925709f2111411841758816004400b80c304a2345a095c40b0022005c12880cf1919004600881750bfe05d42558011084a034493484af272a340400680ab1a0e04ac684417588160174008842501860342048c6cd0829008e0d8870907a2024454e4011804605d40084101844a05148154011820211140118059002200d404e877d1e3a05e412a8585048a42e41ad81d2848b124401a809d0eee3bec8c781eb00b20f9412b8035013a1dfc3b08777048a341a0cec19d2169095e24881b1006a02743bb8efb00ae4444105918f03d63c04141805907ca1dfc3e6806d04a209b412b82691c8e42d4172830501b20bb40c5819103d20dcc9d8426989224c241368585036200d41f2809d0eee040c4138781178231342d585cd153a105430a87010e0e1b345d94257836200d404e877722221dfc3b08256833b067488b42579df6463c0f5805909220f948288ed906ce392212ac2552172340212acd0104da00d404e87771df644448c781eb0efe1d84036805907ca3b4c7208c67178233bc9028755033b0cc488441798046040403680590022102c02e80cf033a05e419481d3856234220bcc40b00ba033c683840b00ba00d404e87771df6463c3bf876100b212441f282b503a60d2c2fe8179240909162fe92050eaa1fe419880d90a7606445b041798eaa1fe4373817905b9074e04e87771df63c04141805903a6033c68441d38eee209c067844500da124458283e1181e4c7c1ae82910e7e057435c93c4833b102c02e80cf006a02743bb8efb231e3c043bd879b0efe1f340368afd033a2d4407c8b9109b232cc66e8285058a0ddc7aa8240833b033c01a809d0eee3bec8c781eb0efe1d8402c849107ca340c2fe92050eaa1fe4198817901b214ec0c88cc08203008c08081758852116c0ce410180460044753810119d200d404e87771df63c040ba82550816017424880572612463c1d4805907ca040c3bf87cd04da0a1431a8035183619ac44e8bc10f2616ac122417580b20ac475741019d4e) (q (ReplayFast.packedGroup 6 0x322417284ad028a08bc55640df8056004425583a90c6a037c8e980e10efe1f341e48e9b04f60f6c3938be70e9a16ac852913f071d0f262c283a909260ef68ea91d30efa1f043bf87610f9a06c4015860104e23e6c14188cd03d60884782821f00e63bd4359824081bf037c1c8827b0c023f3c3bf876104e20f6c5f3925305063c0a06fc02b00220ed406f8e9b077717dc3338c1e876b00ac72e91b10bee199c8038bdd1f85037e7568fcf200e211c300877f0ec22dec44c88930eee124c33380df272e4e64955937b08461aac380836f083a0fa41f385cd04ea203c32588db0fe90ece8eb8e9a87631c0497883e907ce202a1d7d14f11990eb62fb86671f790eae00a8eae8753004474c91d71d5d0e9e37d82b8874b1c242db9191074a208c22c8c2a874b21b48c843a18022357a1cfcef121590e5e0088d5c872b15040d2921b23fd041e16281b5020d0e460088e98871b230468f42cf802236da12dc2cf04b50e262a08e36870f004475f4381892a48521bec35d11e5058e21881630a0214e21b9c6d1083d0da617d833686cf2e54608435d8ea60ed43a5435b89a613540c7435980223af219bc433066d0cf627c84830b1604dc19e40e99c0603a471c433789060cda19ec32d15e1042e3a9810b0ea107ee22e8f30825f06ec95b812e837f07ec19e81be853f1294933841d0a3a147c2d0829f01710d46844907a868b1cf43a842f98876176c51e85eb04be16ac17c4341887e17c219cc01123ae3a6214fc2bb0a3a1d2c379829f05710cde2c5925709f238642df85c7026e0cb420d869e8657111440c906d0bb6128c00786d30a2a17ac6128b2920690ca628a841d0bb22e5439183b107a614743a684070e7a40d218cc6090c160c62192ce85058a380a0eed1231bd1067e2e28b51088a15bc84540f784fa476c39887e916ae077407b819f174105a6244873104f61fa45cd8168830306c49088f1f03010c8e5ca8c48863f0fd401c431d809e0ac218ad0f706ed094e21d825300d50c1628a8418837f06fc0c6407f80fe0d0404b82b8841f196410742178d9e085a09bc54b026d0be62158a2485df12447ed410f812e043a15bc2b723690bb621d8ba885cb1b1c54842e38926377a16ecfdb1d690b5e71f805c858313cc86942a980ba398214fc6cf0dea1a7c26984d10a6905060a0851a852307841b4938c80d701ac8c6830c8517145429b421184223a1a134c7c314c229a41a88a6284b7140c091425583fe0a7a129c6d3114909460748b6b031d09161be90bf0e9908d651f8a2114f21d9c53a42178d763cea108c2111aca06e46914211837606d4702408b991a3d446744015802a08d4045419f81ee0bcc1d78f4b072d03de1ca8393064a3d2a00ac19f002901fe37d8342807f136407b40158422005403f803f19e5005603f82111d76005403f8211048a094410b825504a5095e1628dfe84ab16146dc8e370c9a3a62128c01504fa01fc10881a1042e094c6ff92e11d31091605f8014846f06cc0dc8ca8838710c493341a1808a070c4c0412d8b0a334a07bc43124f100be1a5804f005e3f3c3bf87770ef63bfc3e687550ee60a0c144828501ee097c0d082ae81ef00bc77a8241191203dc18a812d0ec9005611a8015011508d62ed90d7054a10ec2f84015833e0052119c0d108464e6a00ac0150423128c30392290c22073c77185db087608420f3d17b00d2079a108c29b244a079e76f8a3c802b005403f8eba802b08cc00a803f03cd07e686f853b0655079e01a861100fe18d4108823500b610ac061805d0b0a47440d881f90efa401c3c08fb1247e3c7442384df09b616c413781e704f630f417180b4846b181c253809500fe030c02e858503623a6486f88bd0a760ef2108c07f19e5005603f8ebb007e01fc6af8211007e01fc6af801500fe181c6798e37159e06942a0877d1e3a3a6412b88bc802b084403f80151d3108c612f8074802b18440e78607187e41fc13d801483f32964908403f8182457401f4155808208a201fc08b018e01fc6dc8611039e00fc0678233006a01fc75d826d178216ac02e8495013a1ddc77d80570ef6207c3d78611039e01bc03f86350b0a409498488c50cd6227445d87a71066217421790f907f6136c53f851103f22ab454a8aab0a4628bc18f815483f3113c13693d717824a4c03f8629046207e471b423380fe357a118c2ab05dd07e604b86070caa1cec9f782b883cf16ac97c418189c2060487c419f8c22073c01f408b9d6a01fe03f808b017e0a2a03fc08b10ee022c10b801100fe079c750808b033e2ad400881f91d8e381c8218e6a83f3022c0638250833f0044743808b091a09f484885ab018e08c43c2881d04aa2b9c0089011197e33e46678335033d079e065808a80ff00447438059011609f410b80c70196476c74782310f0a1e1c03f87731cd633ec70390ff084e3c4c716408b811608da0c0d3030ad9022e0fc81e7030208cc00886070fd209ec5e691b10ef6207c3b98777104e0b9412282ed011609ec5e68268811728ac2e6817100220f942058635011606c467d87d300aa2db482190b52536104c0a484db10f61db4431408b8022022c6674233830209ec5e6801104660b5c750423384da1ac413d93d883f30f740c041e78302079c0fc86070fd209ec5e68011046a0914750827b002200dc119877b103e) (ReplayFast.packedGroup 6 0x41603582fb020a02fc6af412789b204860a582c504ca05f2082c1210956026407081048243030c02e81f523a61df478e81b101b62d4426c856d0dfe067c45e40db80223b02035c06b024e199c249812100ba4b2c4238f9110d200440fa81311a26036c6d188091b1a297c77641318cce124c090805d11124b2a093c06b0cce124c015837900d60416117805c80d701ac008812721660412093c011063a36ea090c0110196041618e8d1280d712ac04c839d00d502ce877822680d7017417d801100d606ec7b987771df6387c6dc406b857a004403590490eee3bec0828bb5002202ca082ca571b4502ce52b8dba80d72e2c7008b911bd5013601780b3009a048409380c3020a39dc8e9877d0f821dfc3b081b10b0a12945ca82fb0862107493385190bbe3ca40358e151e0a07ac1d7406b8bbe145421881db0b56179481a8a9d0dfe1c243a9874d016a148c39e933d00d504160828127817e35d2082ce7723a61df478e8585094a2e5404a82fb020a3b62090c04d029d0416222831903f1013601780b3116600bc059804d00220bec14e8195024e357a073c2af1f8215240f2404d805e02cc061813100ba07d400882fb009a474c3be8f1d0efe06c4015844505f60e2409790830ace02d437f87070e0213641ed87530e9a1cfc073822d040a04fc29a40e7894e0a744508c3d187206542228761015202ec5cb800f04d6101c62685ab206a173425f85fd230e3bd413a8603101e0e8c12787e7052501368e9877d0f8206c414e8445032a01340f581ff03fa3c1410f82211dbe37fc0a283c30be6012428080e7024a048415785ab070a04f2026c29d032a474c3bd8773036200ac04c84a70aaa02ec082804d01e6052c03a825f094e0a740ca80bb001e309432f85d70036111445085f3211233bc3e5829d032a129c05d801b001e100c2038c2508c2171c2df903303224f740c582910bca0c82098c8b3002212ac1ab40f9a06a076a059c02f01660bbc11d815d18ea35d407c82fb029e10c40b5849520921ddc77d88cf0efa3c743bd8773005606dc027910f0c22082c2aa83e10b2e303c98f8131274a1bfc3758c79046206fc7248541177207cc06e856b09b241ec0a28c0100ea30142569239138d08c660783e1263e1bac797873320f6171c0a282310d1506fe0df930b08c20d1a0b5c2bd1c29053e0088ec281f335d410580f905f63b6421881479f42171427f84f107c2165c6078715274a435207cc0111d8a00446238c4905f62d4407c83191722136470188bd064a3a140db90490dfe245c3bf8eff029e051c40682851e59057617782fb0173165c1f093a5088a4c7c39f873b069216fc05c815d02d63b7c2ee8c4c86930f8498f873b0e7e11142cb93a5278a17ac0ae85d706a10d1e0099142847700bc11d8dca85df02cc1c141059bfe076c2d58cef153a4f7408242d787520d1a11dc20d04270bec195420d802236e20eec011076636e2059c0cb041a02cc109823b00ba0b5c0ee8e7885af0f5c02e423b8b0a08ec24a899722ce108c3c2927910d20d2211dc01109560d541e98dcd2246361a109c0470956084c02e82ef002a39d2109c4ab04020f6400a8dc88167083417d8213016639dc05982d700b9084e11d8d9f0b0a00446de83d91b0e084c1e78daa87b300446de8585005a052c218927909b20bfe7769153222508ee11d848700220bfc8908d7c84770bfc02e823b1b710bfe17d82d78946011c21985db1602079c6128f6e841b0bec10682d70022011c25582ff06ae38e217fc2ff126e392a17fc0151c8d0b5e16b84ab00220bfc1ab8ec5156a380a1ebc487095600548b18de685ff011c24383b3126e0bfa1e9c487095600548b18d8485af12ac16b805d04760d5c8598ec486af005476043559b7a00546dd42ef926e39e216bc047076624dc76c4117835a045c1e8420d85f608340088e371c922f145e4420d841a12541ab8d9b07a60bba106c2fb06ae1c241eb805d03ea06cc106842305ae0d5444a43d787ae121c1e99163076637a21ebc3d700ba07d4222820c87af1c242188ee90b5604a21e9c585079f10c4106402f805e33a21e6c54105cb18049fe876108ae1fea005c00b016900be01780bf05c9046624986670231002e2a084930c02295c3c287b10ffa002c95e42e585ca0f2e18e8db087932f2402e43b59d320ece251843b07572c049cd43a9866a1f82172c2fb07223abc60e8bc8815f118c176402f9aaa33a401780af218636c2057c02f01860e442498e5b0b0a0ef2017c2fb005e3abc00891b10eee3bec74c82e5015e166a172cb5f179100be01784ab0186396c1d580111d5e0ecc0088e9923a61df478e81b10b0a4ae421191d5204202d2017c02f19d1037e01a88c8805f12ac06f802f05ca0e7610580d685cb0b941ee90c31b2d0b961da822f218636ca117c02b077500be25582fb005e3abc00a80111d323ab48e9877f0ec2461c057c28305c900be0088e9901be12ac17d822f002a09ec6138c231b6a397c1ec804f092a0d2c255802f12b63f3c77f839d0eee1dec14182851df61dcc15780af04be322418d8bc2845f08bc7588c21179108be7e7877f0ec2461c141822f05cb06545e4422f9f9e1dfc3b09205230e17f43bd87730eee3bec449802b1b6a397c24a804f050a02bc0f5843b0b2e303c37f93891f86188412f85b5244e))))) (q (q (q (ReplayFast.packedGroup 6 0x3bec2cd8edd22ce0a0c0f58195202a37fc71b81a9226a393c9c686ff016a0cc412b8362828f0cac090c0111d75043e01c810f05f600446a88b271791043e10983a08073001417d810f02423554753801106ce12ac06181471d3a01740708e9b017a19e42c585ab1be24f9401c8e7a828f3abc2528ea700220d9c04a816b0876499c28a82d5078a051a0b5c0c31d5a12ac0708e5a82430e0c002810f1d5e04848518d55005605ac1dd8db282d7355453d8eac824336bc6aa90c31d55043e00282fb021e04840b580c32312111427c833d0b1614bc29c8517030f05bc17a826b1ead05ae0b583970022030c02e8445176a2d448928e8109b237f47e7814b062905ae1ac84ab02d600ac0088ebf01c20eec731416b9aba2c446b84121821e0014090416389263b62090c36905f6058c0908ed282c73b540b186670bee124c015872f2362108c7e1877f200e107437f8899108e1734955864b0b061cd43a54163895635c407080c31a8105761318184821f0014087815d074205ac0088ec3175e058a0b5c01102ba05ac84b8dba82d70e8400890c31d8505761cb80111b6e430c75f410f800a0bec0ae810e82c7088c7e7415d85f60cdc0ae8d6d0956035c7e7877f11264d2c607415d8cce3b520a7c6d306e5043e19b810e828f428458086c8821f043c090c5c51f4210c42428ac50bd61b442ec9088821f3b5c6b790c31b89042e2838b3e81e3150416b40ed847a009a01ec1b3034e388200bc4850c16422c00b4005807a001401740b39f96330a026c707076100fe0088cf6805f00446794005807a00bc01f80bf005e00f4026800480d7401c3d892a523a10136459803e800b00bc01e804d007e342403580c309562ed4059855519722d8409680051a0d02ce64780e1190101ae06180b31a122d840968067012a124c076806b0862107493385a701e2009c014810b18fe0f3464140b39a1212ac891812109262d84035404d85f600bc01e803f009a00fc17d8d09018604b416684ab092602cc683866701c2320495a8ca8816712945ca843124ce1454087404d9a12030c02680b301db12ac33380e11992320477b8ca88167341c061812d0aaa01340f480ed094a2e5420584850862499c28a80b30802147c28e8a81144629dc1c68a7c809b030c255804d02430384669406b816a0b94662403f85f600fc1958d08807f01ac09080cb04f220241b6819302e6048c5b0812d092612d44238869007e159a090c06b02e6048209ec237199206b465541218196124c5bb843324f2136409081238cce341a090c12d096a211c4348cb519be06e42b687091a0d01ae646806b024604b45da8120824701ac0918bb5196a341c60781b7006617dc33393a0824710c489281630b06048606f85b31949042e2aa820f1f421364947406b80d6323465a92c3194504162e28a5c80d7013464683ad016900163338493010600145a5404da246341a01ec02f009a00f405f802f009a00f403582fb0216048409184ab01c2030c20581051a85048e0618555024607845da8d73176a10c493380f1028e10c493385150a3210742528067172a025417d88cd05320a9c15193c5206a169c01383fd05760e4c37c83a682470bec061843124ce14542528b95024616140878e7482470bec09180c30279051e0f58e75028e384a09ec2fb09262e54252843124ce145408783bd1ce9048e21892670a2a12945ca810f1ae5048628080c30862012420392670a3210745ca82cd0242233419482048243179414a8299054e096488c933c821f1214059837082171554255810f0cce0384218841d0216030c09180ed02424aac87580b500564ac2090c847200e0482091c0c30862499c28c84ab01c2199c5ca8555059a07941028e2106020f042a093b70b0623b448d8082821717344668283054e12dc44c884d2556160c08541219ee6350a087c4a500ce2e542aa80c3086210749338519021e03b409081eb024602d42ef813d1ae63dcc3bb87af1c2641e4723413d8aaa07a404a81ff202e053c2e382d90b4e0a0409e818700fe0ff4013414f9dbe1a2a091c431083a12945ca8095090a17647d0831921120aec45e40b3890a1724059412183d210c49338519083a2e544668299054e0a8c12c80b5278a171c16c813d118e0edc3a6410f8862499c28c8b950aaa01242808407021e0b340f2820506020bcc1e093b70b8e148c79f8122821f10c420e80490a02101c2f29123016a03cc0338b950aaa233414a8299054644642d3810f03ca23b40908a1f00e629220a3c58502962cca03fc3430df201fa09ec3df1535048611a849323aa22549e08d36807b01ac249813d063a00f406588090242199c6cd85852596211c434843124f213647768d90824304842c2843124f213642438173067e364c016814b05fd04860b98d9c807b01ac09e831d0242199c0658487092610c48b18ee90b56051c2c292cb108e21a47c8803d0169051e6ca834f1af104860658047090e458c0908193154a36740d68d84824310c493c84d91dd216ac2438173067e367409080b4827b0e0c035813d026201ac17d90c30866051c6e4413d88160414098c31d1a2d041633385f7092600ac04e8fc30efe1ddc80387070e02224c44c8761108e4dec57784b506de0fa41f382711f36203c41d828711b6221c3fa85d50c9501ae0828b1100d5) (ReplayFast.packedGroup 6 0x341400a8d03021e001c0f141218c020a3413b8a6e81e302cc005815d000a0bec09683e30956004405f8121002a06ec0ab817b01e2330a0bdc42315d24e6c66d40f1895600540788d06824302fc01e8cc307c6048405a838116c20f8c684860112ce210c0038ca30f1a46e20abcc971992388466a84952099048664b8cd71992388424a8541051a180482b81208167002c0ae80050956035c68080b3095600545b0817b0356069a059c157191a48443bb8d09092602cc05a41579902335c66481571c4106ee01e83091a0204b45b080b50e1215a478e884b24b2328a0d5c423002204b495c8cdb025e321a0d3c42325720c9a0cfc4ab03370384683417b90a632320b9c12d264212c201ec03d19ba33440cc8cc0807b00f40cd8cc882d7058c01b80a10efe1d840b58a55192905ae0ab8d0882c7068c661415d8196036e06d800b000a32347f98d0681b7032c0058c8d095600540058d09000a002c0618093a6de328a01cc4890e4a18b405e858b0c4a0ad2018c7251b82162c3188b9b1e3215dc2d181d2801700c405f80310016001417d8039005e12ac00a883d0022357c2158238805f2e542448095087600bc3d64039800a004401c8ec100221d3c6af403985f6001400580310072024c6b9842b01b6384c7d6814b03521dec91f87730b5610ec10c807c81b7475c0b18a3523ae2e542c184fd24a610ec2ef92670a72146488c8f2905320d143a8918b1199024e8eb84ab01c205aa01cc19f0e9e030c6a1403180160bec0ae8031007209f42458b75062e13bc316403980620574002842b01b60014005815d0062476c0498d8302962dbc5b98dc9149600e206dc27904ba3722049c0cb1b3500c60ae800b000a00c413e91db0126036c13e814b23ca3d6a06dc4ab002a0c7470a4093819612ac00a831d1ced00c6008804f02ba002c00282fb02e600c406d8ec10562024c76c4031885600c40bd814b1ca645a493a87710b0620741fb84d9141a036c723417b81b6384a0b9c00502ba032c02e8e7514960be473b415d800a10ac0688d17000a12ac0ae8d73002a0c746ba415d949600446af82f91ae900e621585b70fbe1f6492788231512093c028876102b9002e01c80bf001503c62fe80f0801705cc00582fb03b905ce005800502e60044255801505f23b020b9c005001605cc065803882e7049c02e80db892a10ac2db87df1eb6206c40f8efb10924ef2005c0db007200140058dcb070210ac0b9817b0196069c115884682f709f4018842b01962ad40bd81a7912a366a0bdc48d07c6211c40e83f90b5618bc0f78d9082e7292c6e4400b81b600e400280cb001639dc027842b0f7a265c4e08e49108e21245238e148017001421582fb02e605ec13e848d0016379402e8031092a10ac85b8825103e1dd44248beb2202498421d862d028a160c145400b90e22ad40058e2082e705cc027842b034e265c4e08e47108e212440e877303561ef470941ab808a3f920d3c1731ce905ee44489c082e71254018842b07c6199c9068ddb2402211c2ad8f912731036e6e1831d1da900e6002842b095600e400a81730e9e03448eb80da82e700e400882fb02630ecc6af41218c0209ca01cc1310072001417d81730242069c21584ab018605ec02e883d23a905ee0bd80c30356484473b41ab894a019c0088323006210ac3bd881f07f216ac929843b0bbe176493385190a2a06420bdc42b092605ec215849307c63e2c98e8777200e211c0ea9260834f048476c842b092647540cfc0c31ce904867698ed50242124c00893750876499c28a851924a617642ef84a500ce06447948a351eea09142c1873d05cd065684f924882e704c401c800505f635b46b981731aea00446af8493006210ac5ca8067094a494c21d85df0bb2499c87585190a2a4984423881d07f216ac0c8c5f31e524f1453283c1048905ce0618131800a10ac0688d75000a10ac068813082d71d3c6ba4039800a1d3c5258d74800b00e40028ce8805f0c5c2e1829e800b00e4002802e828f321c53d8c9c8173004467a40878ec21ebc62e400585f600e400283371a0100e60028039010e02e41c8412785f60eca043c2fb0766021a049c5db0916128c04981d923b60a8c77181950cba11cc30784f71e421d0c70e40b18ebe02c2087c5a5237102e68b08120810f021c05f8038810f00e4002810f0722458416780111d7e021c8598ebc810f004433380cb00ba021c6fe802d0402052c71a8b7f1012108c7408ee924f206ac2d584d9028d021e04384230171043e01c8005021e0f2c757410f808e3864087812702e63712093c0471c320c740b98ed6821f10c477485ab090e011c20184d91c32458c0878dc71b02032c6cc814b024e363c4048da50356051e162939720b2000a093d1631c3236040a5802d1b8e16ac218840309b2444c3cf8893272d043e2188ee90b56121c02384031c32032c0878809063a39cc74691631c2206ac093410f8196011c70c848722c60c747398e110402391205cc889241900e601c80b9067200e405c8011095600544598ec105f6001401c810f017222cc09084f909060a74253809524ae06542d585bf0b8e40548fd85f51f9e1dfc44991368173004401c82fb076a043c01c800505f602e40a3832b00ba083424a84f90906004492b9189088a16fc2e384031f9e004c3bf8777101a)) (q (ReplayFast.packedGroup 6 0xe1c04180270016004475e8005018e29ec6ae4027800a42e40134083a1720012013c027001600bc02e407fa362352a013c0270022002c7614027800a031c0138667001600446b080df1b75012e1e183d507be0402013c0270077031c00240278016124c2c284b5108e1f6c00893091a260a3406f91871ac1002e00290b9004e00bc0058ed2804f00bc005802706f60012013c0052172009c03f802f0016001406080df1b39009e00290b9000a0304017800b1b920014030826d21ca001421a806104da3f142c280c1018e00bc0058083004e080c0f0810d1c8d009e0178005086a01841368fc50106012c1a085df029e057c0b6830d0076025c00280430b4e3ca4013834501de40d2041c0050a4614a40fd8bf880ff0014063802f00160212017c0cf0009002e0058ed50016001406380211ada29ec6e1400b804200bc03f800b1ced01368d8877f0ec2224c3bb85fd01f64814778862105120132005c005086a01841368fc5028a00ec2d5858503620e04002806f25a6002c54e87770efa185477d87c1044a31d46e58c7900ae3bd43bc80fa805f00bc0418005086a01841368fc5007616ac0028e2921ca06dc6f240838cce002a03fc005018e35d2017c02100fe00bc8758d9b023e414203fc585005d00ee0308435148500be002826d086a4d146d4400ba5a6401c4238585096a1144229800a80430304002400b800a010c96981b101910016002800b00220084679815d00960eca010c00b1a120084017863500fd00be0058d01010e00bc010808f039200ec33385f702ba002c24983e319a616149658083108e211429d87db1df60a3453781eb220a0632043c0870016328a047c00b1a02002c01d83e3011e0b8c661408f801605746694087817e00ba01dc00b0076341a017c0110016036c01d84ab005e33d402e80e1028d00ee01d8011001633ca01dc0870956005401d4087805e021c0108aa104fe003c047812b0b9e14743988b570a8a1082047c02f010e03dc0104087805e002c010815d1a02021c43882790926123400584ab002a04b404786690392004c65a81ad10ce14ec0c790a507b61c9c3a6408f801604b4249848d16c232d40d68866810f002c66940638e4a02f42e185bd1e32405415a403f802a372a01cc4ab002a35d2017c0210016001417d802f191a00e4068806300fd00e601c88530846499c20e851525722e542ec871d007d01fe394803f87b6162c1ae90a68073122413d8030805f002c64682fb000a002c010815d007200fc6698d0101a200bc01b837902463424031c42300b7128c1d5403f85f60014005802102ba00e4669800b033e475c01dc00b1a1100e664684ab01ae00e42118cd30076340201ec60127620a0c0ca403b825a499c28a8519083a2e5413d84ab002a06042ef85d904f60f6c3938be7048a42947ba838f0e7a3d341658cb4807312ac00a8cd31a0248447ca8172805f125465140218076002c0028011005e00e4245803f19b6018c0108caf19ea16dc01e403f85f60ecc01d8039005e002c00280b5017e018c0108d07091616dc01f8cb7007b00f409487cd0dfe208c9a08c32807f4e5c4468ca31e464142010c48b0396153413e80210316440c8e683b90a8a01fa01cc011001600e4679403d8b6e05f201cc127007600bc2a6801102ba002c00282fb007a00fc02e8c8715e64dbc64e80b30cea13bc01c403d85f60014005815d007600bc04b854d00b6023c01e8087191a4dbc684408f811e3234684854d10724dbc56a8038811f122425281610a9a025c15c860b0c122e5441c8f7105a61cac21d82d50be64aec362405b9902335c5718d3319aa122402d84a5057218243058158810f31f46538d33194900be0ae800b05f600bc04380b5002233cc0478add1791023e05f8cd30332328c24a8093066a17f4047409389560054683408f83da023c3c291b9000e404c13a40878016057401780b5198602fc6698d09010e328a017c0110016001417d802f012633cc64684a301a2108c1d54093805e002c00280b502d63232045c4890061021e19a81ed0241016e64b936f19ad00be008800b000a00bc67980b5191a0a7446681eb0956005496781631f1622ac3bf8777010e3312017c03b02ba002c17d801119e600bc669803d833e342201dc00b1a02002c17d803b00220ecc679403b82ba002c669803b1a12022c05a403b800a002c0ae803d00b602fc13e81a11a1204f466f8cb500761384651905105620b143ee80071ff1022e08c8d0680b7002c680815d0016001417d801100b6022c0498ae9190608cc66d40938126004405c83b3190d02e60d9858509560054908877d200e3c7442380f116122f2405c40f18e1209bc54e409395c60f22045cc8d09560054008885308464ae4679405b80b6002c646800b000a024c684405b80b602d400284ab00160574669819b01e1016e01e815d0016334c646800b000a4844803884702e6342400292110eee1dfc25587d30846499c28a8519083a173403384a5172a124c002889900b6002c1f983e305f62c0c30085df0bb2064479487f90f2a09142d5853d0a7e0c3c39a808b0c06193c26f876b1dea0a1c3e840f1836616146488d0b24221c243be9007153a3c74423826e816712ac01f80e119e900f60ae800b016603c46608cdd066a334401e84ab017e328424a81ed0242) (q (ReplayFast.packedGroup 6 0x4c40a38c650152034421383b31d7504c602d8147028606b406a80ab019a350c8218130835b127c74a8d6c80b7023c0d68ff300b506b6047805b0197032c06d405b828e050c037812f019203a48be842300b61f4a0a3c18b0286051c0558e4d0359051e0c58147015606b6017811f1791051e0c5808f0286036c2138147019603220a3ce53215e1dc20a1c14319d2050c6838147028602e405480d1084632d47f9849f1fee334c7d6877b1a02207c98d4147828e06b40dcc481174506b60a18c8c8317127c94a41478172050e0a180d3016504d628681348287034c047818b028e02a4068842304da050c07441478316051c0d641b58b6e0b141b28779048506b605480d1084609b42c5821b2705062e06980c701b5055635b813c828f45740c584a3028e10dc1d54147a2ba05540a38bc8831f063c06441ab88f627ea0d3c5fd1f85068e346906e812f025c2a682b8811b023415c41a183da39220cfc49f087224920cdc0b9011e080401f4199847e18820c8ce491d863424015911080d702c470a404383da01ac3df8042831f07b401f418d809e058a0c5c0ab15d502c60b580b48003126c1468f27000202c20acc1a902b105f687382d90d8642ea0bdc1a318b903fe34a80fe8217120c08541738a9e4a420b6cdd5002903fe34880fe82c7126c0b14005800a0bf409e416b97e61dfc3bd87cd0f360ddc539817c80972fcc87b804a820f00d40834163851a3c420b0c4430b8a2aca0afc1ed1a690016002821082bb00141594159800a37820abc005135505560028af4829f00147684147800a2bda09ec0051d0d04e60028d68825f0014629412d800a3152095c00518a104a60028e6e824f001469f4123800a34c2090c00518c1047e0028c56823300145ef410f800a19ba086c0050cd904060028ecc81f7001473640f7800a382207ac005085903c60028d6481d3001476340db800a359a064c0051cd502e60028cfa8167001475040a5800a36b2047c0051c0d021e0028e0a80ff00146584061800a348a02fc0051d9d01360028eca807f001471e4039800a3ae2017c0051d69009e0028dfa804700146ad4021800a3aca00fc005186100460028d7e801736fc002c0050182004400584ab007e008a008c0210072009c00f800b000a09b40088dc327aa2f049ce8d828023007c01380d1084600141368023007200bc0088493001612ac00a8db7242218043bd8b07103e36345e092931eae16ac2d3805f1fc205546be4039803e023c013402f801600140678d9a804f002c030401f800a031c00280c11a2e002e013802f0956008c00a80050072002c2aa804d27a6108c00f826d27aa00c62f985ab0105007e017800b0072013490887770f5e125477d88c50956008c00a8027002238e404b800527a609b421185550be616ac00f400b804e12ac01180151daa002c04780388017009c0118611039e12ac00a800b1d5612240184039800a008c0638027007100c6392858b05e200c2013c0df000a008c063826d178216ac9498011015212ac00a8d5f27aa177c6938027016a09ec1ed93b10e4e0a841df874c809b008c255801500163abc06f8005018e01fa017c04d010e00bc2558023002a024e9b78e76811f008c244800504da18440e78bc10062162c3128062810f00bc02684ab0046005400580df1cbd02160da804a809b0014063802f1a8500ee0f6910e8047021c0118005010a00ec13693d51c2500ee002803b01820344211826d009a050c0118ed2809b001401d80c101a24574211804c810f001406380231ae5021600880231d81012e162831f000500ee0058ead00470014011803b009603040088d3301e901860058db080970014060800b1b6200ee002803b00c2008c02588ab084609b48ae90e5010a0136002826d001617cc2c581390099021669985b70107385487c8ed4809b1d2c1ae8f688097001401d802322ba10fc002826d00163abc9a284c28077008c02692490ef6207c8c885b70efe1d843e688930f0200dc24a800500de17f45ed8621032a156c142804a803f108c0088495000a3afc87c88c5252603a47018f570082007a011c03b000a030468b80050022357c136915d1aea10fc011407f8016355202ec4e103720e92026c00b0721008e14691a3111a0cca005c4ab0016005400280c1004601340088f06809b00140268005001602140088023092a01fc017805d006a06c40fa8b4b204a18d41f9806f085e20dc451866a80ff020c002804da2ba002a011c0050016457400280c1041a0014005915d00fe02140088495004600141f9806f005e01740fa81b125a61dfc3bb90071df61ebc42388c51382108c217883704da1d842fe8b7b0696081c62685ab187a173454e804d0c061c04383853d107d01fe042800500de17f4223826d006a46c407d877f050a224c3e687610be616ac310804b9dea4814124831323021e92021c1ed26d9008e002800b22ba021400280c1010600440218da3019e01740fa802308a204ba021c0850022020c04c800509560294005801500860a040438bfb00fe033c224826d006a1df42fe805d03ea4e443e081b100964b92043c085092a001401180cf00b9020e00880831d75021600280c7000a0294005832b0741020e7c28004801700147c2800a804f009c828400b8042002a013c7c902f9002e013800b059e) (ReplayFast.packedGroup 6 0x126c03d803300b601ac8e887771df6235c02780d319e501ae02d8eba80c717dc787405b80b2015e0b180138032004c04e80031daa01ec019911100b212640d491d1221e1dfc3bb8e4903d61d8402b80d31a11015e22083e508f600cc079814b00d62ed402d8ed88027015c00c80031d86000c03d847b035200cc079849900b2444422084f92016004c8878e491a1207ac0a58f33039a01aa02bcf850033015c03180191d5d018e053801900ae01ec74e80d3013e338a02ecd070002342202bc07b01a601ec04185890156015c5878423238a11ac031405781520344211808300f63fdc24780571d823eb43bb83e3006633cc0278c050b6e021202bcfad0eee3bec02b877b103e1e6c413877f101a1f34449878107e600640d4803300b218e48888f01231e3c5c0488d0903e2341c147805d058d020e9b783f3003203cc7618ed5010618e486385ab048e3422048c6cb012101ee001805f26de01ea053c28d02ed01ee03d80b280bb17dc7be85b70fbe138426e84e30c42442c02e86df0b3e232a04fc28d09362d0446740858ef6207c3bf87cd01fa028a02ec1a91d06017404281b509ba0534381854680f701ec04f8f850171027e02292c301d100ee0d48033007501ee03d87850fb6000c023809f20a204a204fcb4100f7013c03d8003008e387c094814b090a4324211816b176a04f203dc10100020112023c07b2186011a04ec0031d8501ee06a80cf0171011e06a80458006017a01ac0031a11001609e92d121ee0012010c375029d00761c9838f0236044c076400d8192017c006802e80070064001801d0b2a06aa00ec0150202007400182bd00310076047812f006a011c010801900662b6c074815d003a011201ac019090613e422292570b7e171c2d58047006a000c2c6832d00da405481f857703261bfc0508c8b0efd01be0368445206a4f12010c01502020064036832b0042000c06780b9008e00640018aa7006a02743bb8efb00f63b740f5804f0efe1d844498c0f0dfe0fcc31a85fd034e027c310810f004e16ac44e81b70d1620cc12f80f52291008603d8003008e006401a916500420f9402c806e813f0f9402d406fa3621dfc3bb87611df6463c0f5805b9de21d541b09204808f032c001401d87ca0072001c01911ba000c0644045865600ba001c047002a04040018019008a14047c28fa501d216ac0d8805b007e022401793d504be3bd202dc5011f4a16ac1af813d17a6160c7444045808a011e0548ba50005011606480191f0a000c022818f011e00fc05b80e8808b4574022800300323e140ac808f20921ddc77d802f231e07ac1f2807b002a04040bf805907ca00540ce8100808b00647c280e880070064001919501b5000e022814301b6032400c806f03360064001843124f213fc2438015101204f407481b3011e0404097870901fe05f479782c5008d000e00180c8808f2a7c39c8a68800701bc00c819b0032202409e80e9011e00540808709029600bc0d98019008e121c02d84d9058a045c001879f0f2e203477d8365042a463a02dd15f0031011600c916101b5006602280b30032016c60c84a3086e2c0496f85db20da079c00d800f060a0a6c7b78fcd0c1a163c0cf85230bd61b040924045803210ec00c84a3160202ac5e4401982620062020c15b02ce446414b9030803300640c5804500b6035405380d31d32306402080ad0eee3f3c785809e80830064020805a814f0064022805b01a6029c05580d50316040c6638f8b0eee02b47604103815602a4068803707c6062c31a813f009e109c924877f0eee224c0818c3d1d7602d43848f7d0b6e0506311862109be136c08785f90bf64e7a09fd2490eee33cc056c8271df6127c45384632452164c24c80591e020a0c32f86610b9a177439f84152232143480d40a780b6006405580418896127c2c983db114e1d443a993a508c61cfc9c4826722321ea42798217054a48ea00ec499073d00660598045015203443e9804501520344211805b04da439400e8165003201042f99293034616842e581410a0614d203dc0a909320b72022c04501aa032c022c07b037201146aa407b81660116098807b028e011403780cd0202033409e80ab07661f4c0e0404580b6075c022806f019a09e408080a708ba118c176802f0fa605b203dc14700f602ac1d98d5f084e09746b9407b9a86036c02d814700f602a409f820302be35cc69a8d6d16722cf422581830f0a02b456582831abe3b8c7e6906d0b1e067c8bd85230a2a006c0078c710c19060e59c8b3d07c62f246af8499084e3e1c8d48613152504fe0a380db00b602a40e28677027e35cc24f8b3d1792357c213816d89722ffa09fc1c50cee11cc9ee8a4f0412060c185813f04b60b043064147828606e40a180d31919050e06d80c7818e02e2098c01508962f8c00a405b80b60054098844b02d904c602d85930029016e02d8df70262016c06a80b28263016c72d814300b602cc0c58131005a377404d87771df61dec3b988270896127c027814b00ea306460e825f17923a6424c8f010506164c25e84630cbe173420a850d278e41c4297413180b602cc24f8e951aa9016e0a1805b026206e40a380a901a2109c0558ec118e62f220a3c05b1ae504c6080805b8262016c0a180a9089606e46938b9f173a0344213939b1bfd04c60988b4d0286)))) (q (q (ReplayFast.packedGroup 6 0x1d403b80810142115429f85590c4216bc428875902661e3a050c5f701560b1c07a882f106220dc3fb813319e202e441f8f150e020662040c3e70a7a0b1c07a882f0fee04cc3aa4079805606c48e887770efe224c3e6877b0ee61df43e080530bee02ac78e814b02921e3c7a78805059201e402780b907ce0204050856a810319f41f391d10efe02043b080e325e23e6a05ccf4309d62144380856a80f320042a0853f0a7a0adc678868480a717dc05582df05d609840298075048201e40a582c90fd61fc43db883501ea02e416382210a82029a041c0910bee00ac01891d10efe224c055877b0ee61f3404182e905be098402983c700ea090440a814b25e5020e048802b006247443bf876101060e6c7cd40cb8b26429a04fc44b088a027a055c7070b6a1882050c4c50eb1020e01591d10efa1f043bd87730efe1f34449877703620284055807500ee098c1e38815102220cc3c980b9043e04cc8e887771066020c22a8754817317dc07a82c70a7e14f42ac86210b6a390a018c0310015020604090b5034a0cea055c0ab04c60c4412040ab94620f1a050c31b029245c2041c2c701e901a629e800700a201c45d68e910aba1332014c06b018e0244044807b0142002c24b80290063035404140298016112c0558069005647443bb877b104e1dcc40f802900e64d640de902f006102ae2c18045238902860428aa3001501ee03d80c5017100962fe80a10efe1df44498f1d004900a60d8806d201e058418c802909b222f40a991d0804b15b40128620806f00dc0158ce8813b2aa41c7813c80b3016406b406d80da02ac062809c808b011406a80ca808b032c2508583091e11ac24f849d0106033c0358089018e02440d8808508da034c03d80550056092c8e980730eee1dec2208b2b104e0b1c3b9879b0126155c0a5802d00ea036412f85f30be201142df83ff02e9033e0638091010a034c03d824b00e6041483f40cb8016032c25384a50019032e00580cb094a00ba065c0cb0816030c25440cd884e431a02fc05f162200ba065c4a7093e002a05fc0bf018f033400540b788f601ca00fcb95003d021e00a805e809706bc0d980f08023052c008933300962fcc864877b000e1e6c083404b804604e400a81de8023109c0258022800b023c00880b300fe18d400680c1017245f45ca80c10172108c93385150296138417d855501b643e42d58371000901fe0708100802302cc043807f0021021e05980870016030405c9043005d021e02f80b30016030405c92cf22f901fe0438015018203dc03f91d7004e109c45580bf00c100060008184816300045b740ad80022dc2054c00116e5029e00081f6814b00046dd40a3800236ca04fc001014902760008b5c812700046c1401180020042048c0011a2d02260008dca810b00046dc40838002366a03dc001194501ce0008db080d700046e4406980022dd202ec061038e048a02dd2ed228a05ea02cc0c10015013e2d7824880870324070805e805b00b4021400b8002002a023c0011b85011609a852e802710f4069858908fa112c06a88a70026061c3d4853709de4a0a009c303060e004a01ac2fb0115000601a80cd0001010e0a581088003010c000400385ee0c0c03482528003011400080031ae90116000818d1919010e0698035806a000406d4035818e013c0b180448063109c1fc40198aba1882000c0010006034c06f805e8027429c1568f568003037c00180011daa000c02f80030032142406a8e77087a0642000c00300023854001805f0062004c01a80030152392475780431db22a8c1258ec28087011c02c80b500863e2c3bd87730efe224c63c8c75028a2db47618aa31db216dc7418709028101660218f8b0ef61dcc3bf87610f9a224c027802b0002071406a8e7700b205145b680751d86097c1318eff0506016c76c85b71d063c24902824909be055c42783db14e1016e57f827b0b060abc1e18e9080b3035473b81c500863e2c63c8c75008e3b6477f827b05120a1450f8a5b02a2052476d810c808f010c5168e82808706c406a8e768063004c01a800318ea00ac5438c791d5e1dec40f80311d86010c26c83950146160c57f85b71db1010e01a8003005631d463c80131d5e00c4761849d034a112c543877d0f821ddc77d877f112605c4054907d1cee068476e845300663b648e2858301a20e5402183f500e63bd2019c5b71d0622ac77a862100e6157410f403180562a1c3bd87730eee3bec000849916da022407293588027000c009401980023852009c0011c2a2cac02f400180260004001801900b9004e03d8aa30025000600180011f5a1ddc77d8e1f0006004c03d8031087a3b52018c0030002052c02780331f5a1dec3b9807504be01ec009843701e615542c981d108f600c4757403b8a7a14fc41d4001808e39dc01d8047000239d201dc04700f6004c01d8437093a2bfc72d8057926e3e8400791f88077011c04940138006011c0098e772186011c00980190006335c01d800119a900ee0098019008e333403d804715c62b8401980f3007633442c481691d26443402380032306335a01dc0470006335c77e90488033034c03d40138026006402b805900b63e14679401380b6004c24d801900f6013c0a5803b0882162427c90971fee40dc03581cd0002391a035c07b088211ec058405b8026) (ReplayFast.packedGroup 6 0x2fa4046862a8033001c00a8099002601fa007c0070026005404c80e10202001c00a801305f6000400680b3003200fc3bb87af0efe1d8403384a5018201ec015860100b604f413d801b01d22c1c0ca82830c861924929843b119a2ac42ef92670782003c3cc401b84f600d200cd2490029003600380130c6a003200ac007018a02fc06d4011800e3094454400f85ee44e2005c021000d000e00384a71141000600380bf018600042c5854d0026000c059810b000e002427c858b05f6030419b8445003e14bc29c813b02de0bd417983df04d61b8c3a88c4d094e0dfa001c00100061c8438b800b00260bec0078127023203ec00280110551003e007801301b5003e00580130002000c390871705f6007c0088015001e108c4558100802b001c00c80e1000a00e2008c00710724104929400f800e000439087170e52162c2a682fb094e0a7401d800f01de00442ee8f290ea2194404b8575220500469c290da801f001c34f860d0bae40ca001c0130002162c17d801f001e001c25292531792177c001835d05cd003e00980010a9a0044059800b001e049c07d80050551004627c84832269003e000858b00260054005800f002203dc0028026802b13f49b24011800e030403d81a900220552007c007001600042c5801302e2030403d81390046109c007933302a9003e02e935f00c1002e00380010b16153400982fb02e2030403d85cf017e122404586750e4a02f415f813d170e136427c85ab0c4a064c0598b47012e017409384a500210006009802d0192001c009802d0002003c21d84a5003e494c2ef82fb00063ca42ec92670a2a04743a980570166005412280bf001609ec5f3801b0bca03c401e804c8017004c09e804b000e004c09e8015214a007c2ef82fb1e52176403387530b4e148c0058229003a046c04e82db03fe405c76f832e803b42944a582510d12462a005c1e900160b44134401b800e00240008013002a0bec016801f001e494c2ef84a500063ca42ec843b24ce145412290a500ce02fc13d8be70e4e4f945da801d0b0602cc06d8181011d003e00380130002005402f4001802600040744005800e0304726807a8003004c01680c9002602fc06d8007006e00c4009802d003e0bec060807b005606c400083d511521cfc12a874d0ea2003c37f8583184a00940594001800e030403d91d30efa1f043bf8761112606c400982fb005a007c01884a7053a00ec05f803711423b7c00281eb00020abc00d85fd006648140598331189a01bc1b585dd09e205cc1ad808f00520e2c78285831585000600381eb002604b409582fb094e0a7401d8635018201ec1e18f29043a09340a881490001006e003801f05f63b7c14e9380800b001c009802d003e0bec01884a7053a00ec76f80c100f6474c3bf8761017e00dc4508b9707be0abc1408007053a129c05d800f0036004c00f82fb165e48142308331228606240e280048077001c17b830303fa2e5a01bc013020100c60098101000e004c01680bf008500b606180068053001c80b8b96803f001c00f806506a60482010c01f00ca048200cc021000d004e062800680170f7c135876280130254003c0c70122002c0098b2b0012006403d803108fe028c0168019006200a405780068013004c004800b018e02442c9927309b23df40058013165601ca004c0290016112c0368007093e00c4231922900124e6c04240098016112c01480070b26002403d80c704960242018c029000e2e8c00540098016127c0044029808e00a4009800b09fa162423e8b2b0316112c0188019011200dc2fb8ff7026e1ea4236849d206e0df42978111022a064c37f88af01361a643bf817511264d6a018c013008e05e400580130b1213f4225832d00da0c5c005802900f6112c0098b2b01463fdc24e802d84960292014c013001613f42c4847d0122076481b88a6802700a40398045012200ec0098093010a00b4066807a805b002c0498045002600b424f8031089a01aa022c02d0372002a01dc00b086e00b424f8b01015a4e6a009c013008d00b6009802d008d00c65a68090805b00b400540298026002c0238029005b034c003402991ba002a009c00b0316004a00cc0d30015001e05480c70052001c0058089012216dc1f185f70b2646c47a8877f0eee1e0426f84db11261f3430e8621264a1bfc380855d0ab61fe431e859f10a222e453f875305562ab2003c02900f6031c048802b011200c410591d10efe224c058800700c616ac02c802b006247443be8f1d089600642c1802d07a100660048073008a0d34559400780f6031c048803100520224041800700320e6400580cb07b602d2004c0b70979001e03d80c7012200c401591d10ef61dcc04f8029011217dc3bf889301561df478e87cd0f021ddc0d882e102a2098c03a807d000e002402a80f504823bd44178831106a0b0c2d585af1e6a00ec05c85130ff21334458802d89b22acc0394019805606c48e887770efe224c3e6877b0ee61df43e080530bee02ac78e879b0ec21e0403b800700120154028926b0f1e1e4c3f5882f0f7203d40388e91043a01f405380190a821fe402780690c3e190c13840199e2a00b411f8018809f0b2402780b880e3052c03882c9048101de01581b123a21ddc3bf88930f9a1dec3b9877d0f82014c2fb80ab1e3a1e6c03c8e91043a)) (q (ReplayFast.packedGroup 2 0x3012001c013000a02cc003829d0006004c8c480490a02047c25382fb002a02640008011088a30940ed80f92066010433085e501d614e43a380e6800b001c00a8005001b475c017400b800e00540048013029e026402140098c6a00340078019000e0024218800103861454252801300160bec24280170b8a) (q (ReplayFast.packedGroup 1 0x30c00980c90026000c000803e800700240098087002604040058007018201ec00a81970056026c0098003011e037400680070eee030403d83e500aa) (ReplayFast.packedGroup 0 0xe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33128 : (runProg 6 (evenMask 217) (s33128,get4 s33128 0) p33128).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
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
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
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
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [24, 58] 1 0 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h18 h21 h22 h38 h47 h52 h72 h82 h85 h88 h108 h111 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u128 (R u116 (R u88 Z2903 88) 116) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s33128 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3579,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z771,(R Z4678 u120 120),Z771,Z771⟩,⟨Z1759,Z6512,Z1759,Z1759⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7262,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u72 Z172 72),Z3784,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R (R Z1146 u82 82) u85 85),(R Z5175 u124 124),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u101 Z1935 101),Z6716,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u57 Z2926 57),Z7699,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z472,(R Z4132 u22 22),Z472,Z472⟩,⟨(R u91 Z1387 91),(R (R Z6010 u47 47) u111 111),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2158 108),(R (R Z6869 u47 47) u111 111),(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3166⟩,⟨⟨(R Z642 u5 5),Z4398,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1541,Z6191,Z1541,Z1541⟩,⟨Z2381,Z7047,Z2381,Z2381⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3637,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z801 u8 8),Z4911,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1817,Z6560,Z1817,Z1817⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7302 u47 47) u111 111),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3830,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R Z1200 u85 85),(R Z5443 u22 22),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1988 101),Z6742,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2946,(R (R Z7743 u47 47) u111 111),Z2946,Z2946⟩⟩,⟨⟨Z507,Z4184,Z507,Z507⟩,⟨(R u27 Z1403 27),Z6059,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2254 108),Z6907,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u128 Z3196 128)⟩,⟨⟨Z678,Z4464,Z678,Z678⟩,⟨(R u27 Z1560 27),Z6221,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2516 121),Z7118,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3668,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u18 (R Z904 u17 17) 18) u22 22),Z5064,(R (R u18 (R Z904 u17 17) 18) u22 22),(R (R u18 (R Z904 u17 17) 18) u22 22)⟩,⟨(R u108 Z1855 108),Z6590,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2815,(R (R Z7383 u47 47) u111 111),Z2815,Z2815⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3863,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1307,(R Z5703 u120 120),Z1307,Z1307⟩,⟨(R u57 Z2067 57),Z6773,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2981 121),(R (R Z7788 u47 47) u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4264,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1494 u85 85),Z6090,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u37 Z2285 37),Z6940,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R Z3263 u111 111)⟩,⟨⟨Z701,Z4530,Z701,Z701⟩,⟨(R u91 Z1598 91),(R (R Z6273 u47 47) u111 111),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2573,Z7149,Z2573,Z2573⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3722,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u18 Z992 18),Z5115,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u101 Z1891 101),Z6624,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2856 u120 120),Z7453,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u1 Z417 1),(R Z4064 u22 22),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1365 27),Z5970,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2135,Z6837,Z2135,Z2135⟩,(R u57 Z3112 57)⟩,⟨⟨Z602,(R Z4336 u22 22),Z602,Z602⟩,⟨(R Z1521 u22 22),Z6133,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2345,Z7006,Z2345,Z2345⟩,Z3326⟩,⟨⟨Z719,Z4588,Z719,Z719⟩,⟨(R u128 (R u88 Z1652 88) 128),Z6325,(R u128 (R u88 Z1652 88) 128),(R u128 (R u88 Z1652 88) 128)⟩,⟨Z2646,Z7194,Z2646,Z2646⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3595,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z775 u111 111),Z4686,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1763,(R (R Z6516 u47 47) u111 111),Z1763,Z1763⟩,⟨(R u101 Z2732 101),Z7269,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u72 Z180 72),Z3791,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u21 Z1162 21),(R Z5210 u22 22),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1939 101),Z6723,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2931 121),(R (R Z7718 u47 47) u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z481,Z4148,Z481,Z481⟩,⟨(R u91 Z1391 91),Z6020,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2162,(R (R Z6876 u47 47) u111 111),Z2162,Z2162⟩,Z3178⟩,⟨⟨Z665,(R Z4412 u124 124),Z665,Z665⟩,⟨Z1545,Z6198,Z1545,Z1545⟩,⟨(R u108 Z2472 108),Z7057,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3386⟩⟩,⟨⟨⟨Z35,Z3644,Z35,Z35⟩,⟨(R u72 Z808 72),Z4939,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1825,Z6564,Z1825,Z1825⟩,⟨Z2798,(R (R Z7348 u47 47) u111 111),Z2798,Z2798⟩⟩,⟨⟨Z300,Z3835,Z300,Z300⟩,⟨(R u88 (R u72 Z1239 72) 88),(R Z5462 u22 22),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R Z2009 u111 111),Z6749,(R Z2009 u111 111),(R Z2009 u111 111)⟩,⟨(R u57 Z2950 57),Z7756,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z511,Z4212,Z511,Z511⟩,⟨(R u91 Z1423 91),Z6066,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2262 108),Z6914,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u128 Z3200 128)⟩,⟨⟨Z682,Z4488,Z682,Z682⟩,⟨(R u27 Z1570 27),Z6226,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2537,Z7125,Z2537,Z2537⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3691,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u18 (R Z908 u17 17) 18) u22 22),(R Z5073 u22 22),(R (R u18 (R Z908 u17 17) 18) u22 22),(R (R u18 (R Z908 u17 17) 18) u22 22)⟩,⟨(R u116 Z1860 116),Z6596,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2826,(R (R Z7390 u47 47) u111 111),Z2826,Z2826⟩⟩,⟨⟨(R u72 Z392 72),Z3871,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1330,(R Z5829 u124 124),Z1330,Z1330⟩,⟨(R u57 Z2080 57),Z6782,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7805,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z570,Z4280,Z570,Z570⟩,⟨(R Z1499 u85 85),Z6095,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u101 Z2307 101),Z6982,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u128 Z3306 128)⟩,⟨⟨Z705,(R Z4540 u120 120),Z705,Z705⟩,⟨(R Z1629 u64 64),Z6286,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2584,(R (R Z7164 u47 47) u111 111),Z2584,Z2584⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3743,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u116 Z1025 116),Z5125,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1895 101),Z6662,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2880 u52 52) u64 64),Z7462,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z437 65),Z4084,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1371 27),Z5988,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2140 u44 44),(R (R Z6843 u47 47) u111 111),(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z3129⟩,⟨⟨(R u108 Z609 108),(R Z4348 u22 22),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1529,Z6138,Z1529,Z1529⟩,⟨(R Z2353 u38 38),Z7013,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3339⟩,⟨⟨Z723,(R Z4608 u120 120),Z723,Z723⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6330 u47 47) u111 111),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u116 Z2689 116),Z7200,(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z783,(R Z4700 u124 124),Z783,Z783⟩,⟨Z1788,Z6536,Z1788,Z1788⟩,⟨Z2753,Z7281,Z2753,Z2753⟩⟩,⟨⟨Z191,Z3813,Z191,Z191⟩,⟨Z1168,(R Z5264 u120 120),Z1168,Z1168⟩,⟨(R u37 Z1959 37),Z6729,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2935 121),(R (R Z7725 u47 47) u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z486,Z4160,Z486,Z486⟩,⟨(R u27 Z1395 27),Z6034,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2194 u44 44),Z6891,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R Z3182 u64 64)⟩,⟨⟨Z670,Z4428,Z670,Z670⟩,⟨Z1549,Z6203,Z1549,Z1549⟩,⟨(R u128 Z2477 128),(R (R Z7063 u47 47) u111 111),(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3403⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3653,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u72 Z814 72),Z4979,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u108 Z1846 108),Z6572,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2803 u120 120),(R (R Z7357 u47 47) u111 111),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3841,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1254,(R (R Z5505 u22 22) u120 120),Z1254,Z1254⟩,⟨(R (R Z2033 u8 8) u38 38),Z6756,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2954 57),Z7766,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4230,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1447,Z6072,Z1447,Z1447⟩,⟨(R u108 Z2271 108),Z6924,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3204⟩,⟨⟨Z686,(R Z4500 u120 120),Z686,Z686⟩,⟨(R u91 Z1584 91),Z6250,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u18 Z2551 18),(R (R Z7132 u47 47) u111 111),(R u18 Z2551 18),(R u18 Z2551 18)⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3706,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u27 Z945 27),(R Z5090 u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1879 37),(R (R Z6609 u47 47) u111 111),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2843,(R (R Z7439 u47 47) u111 111),Z2843,Z2843⟩⟩,⟨⟨(R u72 Z397 72),Z3876,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R Z1354 u82 82),Z5956,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R u121 Z2096 121),Z6787,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7815,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z582,(R Z4304 u124 124),Z582,Z582⟩,⟨Z1504,Z6109,Z1504,Z1504⟩,⟨(R u101 Z2322 101),Z6992,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨Z710,Z4556,Z710,Z710⟩,⟨(R u88 Z1634 88),Z6307,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2613,Z7178,Z2613,Z2613⟩,Z3508⟩⟩,⟨⟨⟨Z149,Z3749,Z149,Z149⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R Z5145 u124 124),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22)⟩,⟨(R u101 Z1899 101),(R (R Z6678 u47 47) u111 111),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2915 57),Z7476,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z455,Z4104,Z455,Z455⟩,⟨(R u91 Z1378 91),Z5994,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2145 108),Z6850,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z618,(R Z4364 u22 22),Z618,Z618⟩,⟨Z1533,(R (R Z6150 u47 47) u111 111),Z1533,Z1533⟩,⟨Z2371,Z7025,Z2371,Z2371⟩,Z3352⟩,⟨⟨Z732,Z4628,Z732,Z732⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6341,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R (R u116 Z2698 116) u120 120) u124 124),Z7248,(R (R (R u116 Z2698 116) u120 120) u124 124),(R (R (R u116 Z2698 116) u120 120) u124 124)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z790,(R Z4716 u120 120),Z790,Z790⟩,⟨Z1812,(R (R Z6550 u47 47) u111 111),Z1812,Z1812⟩,⟨Z2764,Z7296,Z2764,Z2764⟩⟩,⟨⟨Z247,Z3824,Z247,Z247⟩,⟨(R u88 Z1182 88),(R Z5431 u22 22),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u37 Z1971 37),Z6737,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2942 121),(R (R Z7736 u47 47) u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z498,Z4172,Z498,Z498⟩,⟨(R u27 Z1399 27),Z6043,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2205 108),Z6898,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u128 Z3188 128)⟩,⟨⟨Z674,Z4448,Z674,Z674⟩,⟨Z1553,Z6212,Z1553,Z1553⟩,⟨(R u57 Z2490 57),Z7076,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3413⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3661,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u72 Z823 72),(R Z5058 u22 22),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u116 Z1850 116),(R (R Z6581 u47 47) u111 111),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2810,Z7368,Z2810,Z2810⟩⟩,⟨⟨(R u72 Z335 72),Z3859,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5594 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u72 Z2050 72),Z6764,(R u72 Z2050 72),(R u72 Z2050 72)⟩,⟨(R u121 Z2977 121),Z7774,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4244 u124 124),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u21 Z1461 21),(R (R Z6082 u47 47) u111 111),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R (R u108 Z2275 108) u124 124),Z6935,(R (R u108 Z2275 108) u124 124),(R (R u108 Z2275 108) u124 124)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z690,Z4516,Z690,Z690⟩,⟨(R u91 Z1591 91),Z6261,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u18 Z2561 18),(R (R Z7140 u47 47) u111 111),(R u18 Z2561 18),(R u18 Z2561 18)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z980 91),(R Z5096 u22 22),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1885 37),Z6617,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2852,Z7447,Z2852,Z2852⟩⟩,⟨⟨Z406,Z3882,Z406,Z406⟩,⟨(R Z1358 u82 82),Z5965,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨Z2117,Z6829,Z2117,Z2117⟩,⟨(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R Z7846 u47 47) u111 111),(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z593,(R Z4324 u22 22),Z593,Z593⟩,⟨Z1512,Z6126,Z1512,Z1512⟩,⟨Z2332,Z6999,Z2332,Z2332⟩,Z3321⟩,⟨⟨Z715,Z4572,Z715,Z715⟩,⟨(R u88 Z1646 88),Z6317,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u116 Z2623 116),Z7186,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3517⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3763,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u88 Z1135 88),(R Z5154 u124 124),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u101 Z1904 101),(R (R Z6683 u47 47) u111 111),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u57 Z2921 57),Z7486,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z463,Z4115,Z463,Z463⟩,⟨(R u91 Z1382 91),Z6005,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2154 108),Z6857,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z3149 121)⟩,⟨⟨Z634,Z4380,Z634,Z634⟩,⟨Z1537,Z6170,Z1537,Z1537⟩,⟨Z2377,Z7038,Z2377,Z2377⟩,Z3373⟩,⟨⟨Z751,Z4644,Z751,Z751⟩,⟨(R Z1735 u38 38),Z6498,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u37 Z2706 37),Z7254,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z772 u111 111),(R Z4680 u120 120),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1760,(R (R Z6513 u47 47) u111 111),Z1760,Z1760⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7263,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u72 Z174 72),Z3786,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1148,(R Z5188 u120 120),Z1148,Z1148⟩,⟨(R u101 Z1936 101),Z6720,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2928 57),(R (R Z7700 u47 47) u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z475,Z4136,Z475,Z475⟩,⟨(R u91 Z1388 91),(R (R Z6011 u47 47) u111 111),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2159 108),Z6871,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3167⟩,⟨⟨(R Z643 u5 5),Z4400,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1542,Z6194,Z1542,Z1542⟩,⟨Z2435,(R (R Z7048 u47 47) u111 111),Z2435,Z2435⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z802 u8 8),Z4914,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1818,Z6561,Z1818,Z1818⟩,⟨(R (R Z2779 u22 22) u38 38),Z7304,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u72 Z287 72),Z3831,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u88 (R u72 Z1230 72) 88),(R Z5444 u22 22),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u101 Z1996 101),(R (R Z6743 u47 47) u111 111),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2947 57),Z7745,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z508,Z4188,Z508,Z508⟩,⟨(R u27 Z1404 27),Z6060,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2256 108),Z6909,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u128 Z3197 128)⟩,⟨⟨Z679,Z4472,Z679,Z679⟩,⟨(R u27 Z1564 27),Z6222,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2519 121),Z7119,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3670,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u18 (R Z905 u17 17) 18) u22 22),Z5066,(R (R u18 (R Z905 u17 17) 18) u22 22),(R (R u18 (R Z905 u17 17) 18) u22 22)⟩,⟨(R u116 Z1856 116),Z6591,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2816,Z7385,Z2816,Z2816⟩⟩,⟨⟨(R u88 (R u72 Z387 72) 88),Z3864,(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨(R u18 Z1321 18),(R Z5713 u120 120),(R u18 Z1321 18),(R u18 Z1321 18)⟩,⟨(R u57 Z2070 57),(R (R Z6774 u47 47) u111 111),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2982 121),(R (R Z7789 u47 47) u111 111),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z560,Z4268,Z560,Z560⟩,⟨(R Z1495 u85 85),Z6091,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u37 Z2294 37),(R (R Z6941 u47 47) u111 111),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u128 Z3293 128)⟩,⟨⟨Z702,Z4532,Z702,Z702⟩,⟨Z1606,(R (R Z6274 u47 47) u111 111),Z1606,Z1606⟩,⟨(R u116 Z2578 116),(R (R Z7158 u47 47) u111 111),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3724,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u18 Z1003 18),Z5116,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u101 Z1892 101),(R (R Z6653 u47 47) u111 111),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2857 u120 120),Z7455,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u1 Z424 1),Z4072,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u27 Z1367 27),Z5972,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2137,Z6839,Z2137,Z2137⟩,(R u57 Z3117 57)⟩,⟨⟨(R u108 Z604 108),(R Z4340 u22 22),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1525 u22 22),Z6134,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2348,Z7007,Z2348,Z2348⟩,Z3327⟩,⟨⟨Z720,Z4596,Z720,Z720⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6326,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2676 116),Z7196,(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3596,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z777,Z4688,Z777,Z777⟩,⟨Z1765,Z6523,Z1765,Z1765⟩,⟨(R u101 Z2734 101),Z7270,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u72 Z184 72),Z3792,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u21 Z1163 21),(R Z5212 u22 22),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u101 Z1940 101),Z6725,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2932 121),Z7720,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z482,Z4150,Z482,Z482⟩,⟨(R u91 Z1392 91),Z6022,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2168,Z6881,Z2168,Z2168⟩,(R Z3179 u64 64)⟩,⟨⟨Z666,Z4416,Z666,Z666⟩,⟨Z1546,Z6200,Z1546,Z1546⟩,⟨(R u128 (R u108 Z2473 108) 128),Z7058,(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3645,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z809,(R Z4948 u120 120),Z809,Z809⟩,⟨Z1831,Z6569,Z1831,Z1831⟩,⟨(R Z2800 u120 120),Z7350,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z317,Z3837,Z317,Z317⟩,⟨(R u88 (R u72 Z1241 72) 88),(R (R Z5485 u22 22) u124 124),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z2011,Z6753,Z2011,Z2011⟩,⟨(R u57 Z2951 57),Z7757,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z512,Z4214,Z512,Z512⟩,⟨(R u91 Z1426 91),Z6069,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2264 108),Z6917,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3201⟩,⟨⟨Z683,Z4490,Z683,Z683⟩,⟨(R u27 Z1571 27),Z6233,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2541,Z7126,Z2541,Z2541⟩,Z3437⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3692,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R u18 Z909 18) u22 22),Z5075,(R (R u18 Z909 18) u22 22),(R (R u18 Z909 18) u22 22)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6606,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2827,Z7395,Z2827,Z2827⟩⟩,⟨⟨(R u88 (R u72 Z393 72) 88),Z3873,(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨Z1345,Z5887,Z1345,Z1345⟩,⟨(R u57 Z2083 57),Z6783,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7806,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z576,Z4290,Z576,Z576⟩,⟨Z1500,Z6101,Z1500,Z1500⟩,⟨(R u101 Z2310 101),Z6983,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩,⟨⟨Z706,(R Z4544 u124 124),Z706,Z706⟩,⟨(R (R Z1630 u24 24) u64 64),Z6288,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R Z2592 u82 82),(R (R Z7165 u47 47) u111 111),(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3745,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u116 (R u88 Z1033 88) 116),Z5127,(R u116 (R u88 Z1033 88) 116),(R u116 (R u88 Z1033 88) 116)⟩,⟨(R u101 Z1896 101),Z6664,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R (R Z2881 u24 24) u52 52) u64 64),(R (R Z7463 u47 47) u111 111),(R (R (R Z2881 u24 24) u52 52) u64 64),(R (R (R Z2881 u24 24) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4088,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1374 27),Z5990,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2141 u44 44),Z6845,(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u108 Z610 108),(R Z4352 u22 22),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1530,Z6145,Z1530,Z1530⟩,⟨(R Z2354 u38 38),Z7014,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3341⟩,⟨⟨Z724,(R Z4612 u124 124),Z724,Z724⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6332 u47 47) u111 111),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R (R u116 Z2694 116) u120 120) u124 124),Z7239,(R (R (R u116 Z2694 116) u120 120) u124 124),(R (R (R u116 Z2694 116) u120 120) u124 124)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z784,Z4704,Z784,Z784⟩,⟨Z1789,Z6538,Z1789,Z1789⟩,⟨Z2754,(R (R Z7284 u47 47) u111 111),Z2754,Z2754⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3816,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1173 u24 24),(R Z5273 u120 120),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u37 Z1961 37),Z6731,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2939 121),Z7730,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z491,Z4164,Z491,Z491⟩,⟨(R u27 Z1396 27),Z6036,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2195 u44 44) u47 47),Z6892,(R (R Z2195 u44 44) u47 47),(R (R Z2195 u44 44) u47 47)⟩,(R Z3184 u64 64)⟩,⟨⟨Z671,Z4432,Z671,Z671⟩,⟨Z1550,Z6204,Z1550,Z1550⟩,⟨(R u128 (R u108 Z2478 108) 128),Z7065,(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩,Z3408⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3654,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u72 Z817 72),(R Z4988 u124 124),(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u116 Z1847 116),Z6577,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2805 u120 120),Z7359,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3845,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5546,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6758,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u57 Z2955 57),Z7770,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u27 Z524 27),Z4232,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u21 Z1449 21),Z6078,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R (R u108 Z2272 108) u124 124),Z6926,(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,Z3209⟩,⟨⟨Z687,(R Z4504 u124 124),Z687,Z687⟩,⟨(R u91 Z1585 91),Z6254,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2558,Z7134,Z2558,Z2558⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u27 Z954 27),(R Z5091 u22 22),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1880 37),(R (R Z6610 u47 47) u111 111),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2847,Z7441,Z2847,Z2847⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3879,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R Z1355 u82 82),Z5958,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u121 Z2102 121),(R (R Z6788 u47 47) u111 111),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7834 u47 47) u111 111),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z588 u44 44),Z4308,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1506,Z6110,Z1506,Z1506⟩,⟨(R Z2325 u111 111),Z6995,(R Z2325 u111 111),(R Z2325 u111 111)⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨⟨Z712,Z4560,Z712,Z712⟩,⟨(R u128 Z1636 128),Z6308,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R Z2616 u52 52),Z7180,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3510⟩⟩,⟨⟨⟨Z161,Z3756,Z161,Z161⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z5146,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u101 Z1901 101),(R (R Z6680 u47 47) u111 111),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2916 57),Z7477,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z459,(R Z4107 u120 120),Z459,Z459⟩,⟨(R u91 Z1379 91),Z5996,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2147 108),(R (R Z6851 u47 47) u111 111),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u121 Z3142 121)⟩,⟨⟨Z619,(R Z4368 u22 22),Z619,Z619⟩,⟨Z1534,(R (R Z6151 u47 47) u111 111),Z1534,Z1534⟩,⟨Z2374,(R (R Z7028 u47 47) u111 111),Z2374,Z2374⟩,Z3353⟩,⟨⟨Z735,Z4632,Z735,Z735⟩,⟨Z1712,Z6342,Z1712,Z1712⟩,⟨(R (R (R u116 Z2699 116) u120 120) u124 124),Z7249,(R (R (R u116 Z2699 116) u120 120) u124 124),(R (R (R u116 Z2699 116) u120 120) u124 124)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z796,(R Z4720 u120 120),Z796,Z796⟩,⟨Z1813,(R (R Z6551 u47 47) u111 111),Z1813,Z1813⟩,⟨(R Z2774 u38 38),Z7297,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3826,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u88 Z1183 88),(R Z5432 u22 22),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u37 Z1974 37),Z6738,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2943 121),Z7738,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z502,(R Z4175 u120 120),Z502,Z502⟩,⟨(R u27 Z1400 27),Z6044,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2222 u111 111),Z6901,(R Z2222 u111 111),(R Z2222 u111 111)⟩,Z3192⟩,⟨⟨Z675,Z4452,Z675,Z675⟩,⟨(R u27 Z1554 27),(R (R Z6213 u47 47) u111 111),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2493 57),(R (R Z7077 u47 47) u111 111),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3663,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z826,Z5060,Z826,Z826⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z6582 u47 47) u111 111),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2811,Z7371,Z2811,Z2811⟩⟩,⟨⟨Z352,Z3860,Z352,Z352⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5602,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u72 Z2055 72),Z6768,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u121 Z2978 121),(R (R Z7782 u47 47) u111 111),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4248,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1470,(R (R Z6083 u47 47) u111 111),Z1470,Z1470⟩,⟨Z2276,Z6936,Z2276,Z2276⟩,(R u128 Z3239 128)⟩,⟨⟨Z691,Z4520,Z691,Z691⟩,⟨(R u91 Z1592 91),Z6262,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2562 u52 52),Z7142,(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3465⟩⟩,⟨⟨⟨Z113,Z3718,Z113,Z113⟩,⟨(R u91 Z982 91),(R (R Z5098 u22 22) u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6618,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2853 u120 120),(R (R Z7448 u47 47) u111 111),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u1 Z408 1),Z3883,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u27 Z1362 27),Z5966,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2122,Z6830,Z2122,Z2122⟩,Z3105⟩,⟨⟨(R u108 Z595 108),(R Z4327 u22 22),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1513,Z6129,Z1513,Z1513⟩,⟨Z2335,Z7001,Z2335,Z2335⟩,Z3322⟩,⟨⟨Z716,(R Z4576 u120 120),Z716,Z716⟩,⟨(R u128 (R u88 Z1647 88) 128),Z6318,(R u128 (R u88 Z1647 88) 128),(R u128 (R u88 Z1647 88) 128)⟩,⟨(R u116 Z2626 116),Z7191,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3519⟩⟩,⟨⟨⟨Z165,Z3773,Z165,Z165⟩,⟨(R u88 Z1136 88),(R Z5161 u120 120),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u101 Z1932 101),(R (R Z6684 u47 47) u111 111),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u57 Z2923 57),Z7688,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z465,Z4116,Z465,Z465⟩,⟨(R u91 Z1383 91),Z6006,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2155 108),(R (R Z6858 u47 47) u111 111),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z3150 121)⟩,⟨⟨Z637,Z4384,Z637,Z637⟩,⟨Z1538,Z6173,Z1538,Z1538⟩,⟨Z2378,Z7043,Z2378,Z2378⟩,Z3375⟩,⟨⟨Z753,Z4650,Z753,Z753⟩,⟨(R Z1737 u38 38),Z6500,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u37 Z2708 37),Z7257,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3591,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z773 u111 111),(R Z4682 u124 124),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1761,(R (R Z6514 u47 47) u111 111),Z1761,Z1761⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7266,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u72 Z178 72),Z3787,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u21 Z1160 21),(R Z5193 u22 22),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1937 101),Z6721,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2929 57),Z7703,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z478,Z4140,Z478,Z478⟩,⟨(R u91 Z1389 91),(R (R Z6012 u47 47) u111 111),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2160,Z6872,Z2160,Z2160⟩,Z3168⟩,⟨⟨Z647,Z4404,Z647,Z647⟩,⟨Z1543,Z6196,Z1543,Z1543⟩,⟨Z2450,Z7050,Z2450,Z2450⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3641,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z803 u8 8),(R Z4922 u22 22),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1819,Z6562,Z1819,Z1819⟩,⟨Z2786,Z7343,Z2786,Z2786⟩⟩,⟨⟨Z290,Z3832,Z290,Z290⟩,⟨(R u88 (R u72 Z1233 72) 88),(R Z5452 u22 22),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u101 Z1997 101),Z6745,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2948 57),Z7746,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z509,(R Z4194 u22 22),Z509,Z509⟩,⟨(R u91 Z1421 91),Z6062,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2258 108),Z6911,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u128 Z3198 128)⟩,⟨⟨Z680,Z4476,Z680,Z680⟩,⟨(R u27 Z1565 27),Z6223,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2523 121),Z7122,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3689,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u18 (R Z906 u17 17) 18) u22 22),(R Z5069 u120 120),(R (R u18 (R Z906 u17 17) 18) u22 22),(R (R u18 (R Z906 u17 17) 18) u22 22)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6594,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2819,Z7386,Z2819,Z2819⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3866,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u18 Z1324 18),(R Z5748 u120 120),(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨(R u57 Z2074 57),Z6776,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R Z2998 u124 124),Z7794,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z565,Z4272,Z565,Z565⟩,⟨Z1496,Z6093,Z1496,Z1496⟩,⟨(R u37 Z2296 37),Z6943,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u128 Z3294 128)⟩,⟨⟨Z703,Z4536,Z703,Z703⟩,⟨(R Z1627 u24 24),(R (R Z6276 u47 47) u111 111),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u116 Z2579 116),Z7160,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3741,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1014 u24 24) u52 52),Z5117,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨(R u101 Z1893 101),(R (R Z6654 u47 47) u111 111),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2858,(R (R Z7456 u47 47) u111 111),Z2858,Z2858⟩⟩,⟨⟨Z429,Z4076,Z429,Z429⟩,⟨(R u27 Z1368 27),Z5985,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2138 u44 44),Z6840,(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u108 Z606 108),(R Z4344 u22 22),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1526 u22 22),Z6136,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R Z2350 u38 38),Z7010,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3331⟩,⟨⟨Z721,Z4600,Z721,Z721⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6328,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2677 116),(R (R Z7197 u47 47) u111 111),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3603,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z778,Z4690,Z778,Z778⟩,⟨Z1773,Z6525,Z1773,Z1773⟩,⟨(R u101 Z2738 101),(R (R Z7278 u47 47) u111 111),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u72 Z185 72),Z3810,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u21 Z1164 21),(R Z5216 u22 22),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1941 101),(R (R Z6726 u47 47) u111 111),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2933 121),Z7721,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z484,Z4152,Z484,Z484⟩,⟨(R u91 Z1393 91),Z6024,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2170,Z6884,Z2170,Z2170⟩,(R Z3180 u64 64)⟩,⟨⟨Z668,Z4420,Z668,Z668⟩,⟨Z1547,Z6201,Z1547,Z1547⟩,⟨(R u108 Z2474 108),Z7059,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z810,(R Z4956 u22 22),Z810,Z810⟩,⟨(R (R Z1839 u44 44) u52 52),Z6570,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R Z2801 u120 120),Z7354,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3839,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u88 (R u72 Z1244 72) 88),(R (R Z5491 u22 22) u124 124),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z2028,Z6754,Z2028,Z2028⟩,⟨(R u57 Z2952 57),(R (R Z7760 u47 47) u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u27 Z515 27),Z4216,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1428 91),Z6070,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2267 108),Z6921,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3202⟩,⟨⟨Z684,Z4492,Z684,Z684⟩,⟨(R u27 Z1572 27),Z6234,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2547,Z7129,Z2547,Z2547⟩,Z3439⟩⟩,⟨⟨⟨Z88,Z3694,Z88,Z88⟩,⟨Z936,Z5076,Z936,Z936⟩,⟨(R u108 Z1862 108),Z6607,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2829,Z7434,Z2829,Z2829⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3874,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1349,Z5930,Z1349,Z1349⟩,⟨Z2086,Z6784,Z2086,Z2086⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7809 u47 47) u111 111),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z577,Z4292,Z577,Z577⟩,⟨Z1501,Z6102,Z1501,Z1501⟩,⟨(R u101 Z2311 101),Z6986,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩,⟨⟨Z707,Z4548,Z707,Z707⟩,⟨(R (R Z1631 u24 24) u64 64),Z6305,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨Z2594,Z7170,Z2594,Z2594⟩,Z3495⟩⟩,⟨⟨⟨Z139,Z3746,Z139,Z139⟩,⟨(R u116 (R u88 Z1034 88) 116),(R Z5134 u120 120),(R u116 (R u88 Z1034 88) 116),(R u116 (R u88 Z1034 88) 116)⟩,⟨(R u101 Z1897 101),Z6665,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R (R Z2882 u24 24) u52 52),Z7465,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z443 65),Z4098,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1376 27),Z5992,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R Z2143 u44 44),Z6846,(R Z2143 u44 44),(R Z2143 u44 44)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u108 Z611 108),(R (R Z4356 u22 22) u120 120),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1531,Z6146,Z1531,Z1531⟩,⟨(R Z2355 u38 38),(R (R Z7022 u47 47) u111 111),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3347⟩,⟨⟨Z726,Z4616,Z726,Z726⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6337,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R (R u116 Z2695 116) u120 120) u124 124),Z7242,(R (R (R u116 Z2695 116) u120 120) u124 124),(R (R (R u116 Z2695 116) u120 120) u124 124)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z787,Z4708,Z787,Z787⟩,⟨Z1791,Z6540,Z1791,Z1791⟩,⟨Z2755,(R (R Z7285 u47 47) u111 111),Z2755,Z2755⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3817,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u88 Z1180 88),(R (R Z5324 u22 22) u124 124),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u37 Z1962 37),Z6732,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2940 121),Z7733,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z496,Z4166,Z496,Z496⟩,⟨(R u27 Z1397 27),Z6041,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2198 108),Z6893,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u128 Z3186 128)⟩,⟨⟨Z672,Z4436,Z672,Z672⟩,⟨Z1551,Z6209,Z1551,Z1551⟩,⟨(R u108 Z2479 108),Z7071,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3410⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3656,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u72 Z818 72),(R Z5025 u120 120),(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1848,Z6578,Z1848,Z1848⟩,⟨Z2806,Z7364,Z2806,Z2806⟩⟩,⟨⟨(R u72 Z331 72),Z3854,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5547 u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6759 u47 47) u111 111),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u57 Z2956 57),(R (R Z7771 u47 47) u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u27 Z528 27),(R Z4238 u120 120),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u21 Z1455 21),Z6080,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R (R u108 Z2273 108) u124 124),(R (R Z6927 u47 47) u111 111),(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,Z3211⟩,⟨⟨Z688,Z4508,Z688,Z688⟩,⟨(R u91 Z1586 91),Z6257,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u18 Z2559 18),Z7135,(R u18 Z2559 18),(R u18 Z2559 18)⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3712,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z971 91),(R Z5092 u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1882 37),(R (R Z6611 u47 47) u111 111),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2849,Z7442,Z2849,Z2849⟩⟩,⟨⟨(R u88 (R u72 Z399 72) 88),Z3880,(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨Z1356,Z5960,Z1356,Z1356⟩,⟨(R u121 Z2106 121),Z6790,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R Z7835 u47 47) u111 111),(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4316 u22 22),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1507,Z6112,Z1507,Z1507⟩,⟨Z2329,(R (R Z6996 u47 47) u111 111),Z2329,Z2329⟩,Z3317⟩,⟨⟨Z713,Z4564,Z713,Z713⟩,⟨(R u128 (R u88 Z1641 88) 128),Z6312,(R u128 (R u88 Z1641 88) 128),(R u128 (R u88 Z1641 88) 128)⟩,⟨(R Z2618 u52 52),Z7182,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3512⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3758,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),Z5148,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22)⟩,⟨(R u101 Z1902 101),(R (R Z6681 u47 47) u111 111),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2917 57),(R (R Z7480 u47 47) u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z460,(R Z4108 u120 120),Z460,Z460⟩,⟨(R u91 Z1380 91),Z5998,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2148,Z6853,Z2148,Z2148⟩,(R u121 Z3143 121)⟩,⟨⟨Z630,Z4372,Z630,Z630⟩,⟨Z1535,(R (R Z6152 u47 47) u111 111),Z1535,Z1535⟩,⟨Z2375,(R (R Z7029 u47 47) u111 111),Z2375,Z2375⟩,Z3359⟩,⟨⟨(R Z747 u47 47),(R Z4636 u120 120),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1726,Z6343,Z1726,Z1726⟩,⟨Z2700,Z7251,Z2700,Z2700⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3633,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z798 u8 8),(R Z4724 u124 124),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1814,(R (R Z6552 u47 47) u111 111),Z1814,Z1814⟩,⟨(R (R Z2776 u22 22) u38 38),Z7299,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3828,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u88 Z1184 88),(R Z5437 u22 22),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u101 Z1985 101),Z6739,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 Z2944 121),Z7739,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z504,(R Z4176 u120 120),Z504,Z504⟩,⟨(R u27 Z1401 27),Z6057,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2250 108),Z6902,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3194⟩,⟨⟨Z676,(R Z4456 u120 120),Z676,Z676⟩,⟨(R u27 Z1558 27),(R (R Z6214 u47 47) u111 111),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u57 Z2499 57),Z7079,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3417⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3665,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R (R Z878 u82 82) u85 85),Z5061,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R u108 Z1853 108),(R (R Z6583 u47 47) u111 111),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2812,(R (R Z7372 u47 47) u111 111),Z2812,Z2812⟩⟩,⟨⟨(R u72 Z380 72),Z3861,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5613 u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2058 u120 120),Z6769,(R Z2058 u120 120),(R Z2058 u120 120)⟩,⟨(R u121 Z2979 121),Z7784,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4256 u22 22),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1476,(R (R Z6084 u47 47) u111 111),Z1476,Z1476⟩,⟨(R u37 Z2281 37),Z6937,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u128 Z3241 128)⟩,⟨⟨Z698,Z4524,Z698,Z698⟩,⟨(R u91 Z1596 91),Z6269,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2568 116),Z7143,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3719,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z985,(R Z5100 u22 22),Z985,Z985⟩,⟨(R u101 Z1889 101),Z6619,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2854 u120 120),Z7450,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u1 Z411 1),Z3885,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1363 27),Z5968,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2126,Z6833,Z2126,Z2126⟩,(R u57 Z3106 57)⟩,⟨⟨(R u108 Z598 108),(R Z4328 u22 22),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1516,Z6130,Z1516,Z1516⟩,⟨Z2341,Z7003,Z2341,Z2341⟩,Z3323⟩,⟨⟨Z717,(R Z4580 u124 124),Z717,Z717⟩,⟨(R u128 Z1648 128),Z6319,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R u116 Z2627 116),Z7192,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3521⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3774,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u88 Z1137 88),Z5172,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u101 Z1933 101),Z6713,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u57 Z2924 57),Z7691,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z469,Z4124,Z469,Z469⟩,⟨(R u91 Z1384 91),Z6008,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2156 108),Z6860,(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3155⟩,⟨⟨(R Z639 u5 5),Z4388,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1539,Z6189,Z1539,Z1539⟩,⟨Z2379,Z7044,Z2379,Z2379⟩,Z3376⟩,⟨⟨Z761,Z4652,Z761,Z761⟩,⟨Z1757,Z6509,Z1757,Z1757⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7259,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3593,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z774 u111 111),(R Z4684 u124 124),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1762,(R (R Z6515 u47 47) u111 111),Z1762,Z1762⟩,⟨(R u101 Z2729 101),(R (R Z7267 u47 47) u111 111),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u72 Z179 72),Z3789,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u21 Z1161 21),(R Z5209 u22 22),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1938 101),Z6722,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2930 121),(R (R Z7707 u47 47) u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z480,Z4144,Z480,Z480⟩,⟨(R u91 Z1390 91),Z6018,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2161,(R (R Z6875 u47 47) u111 111),Z2161,Z2161⟩,Z3175⟩,⟨⟨Z656,(R Z4408 u120 120),Z656,Z656⟩,⟨Z1544,Z6197,Z1544,Z1544⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),Z7051,(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u72 Z805 72),(R Z4933 u120 120),(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1822,Z6563,Z1822,Z1822⟩,⟨Z2797,Z7347,Z2797,Z2797⟩⟩,⟨⟨Z298,Z3833,Z298,Z298⟩,⟨(R u88 (R u72 Z1235 72) 88),(R Z5454 u22 22),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R u101 Z2000 101),Z6746,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2949 57),(R (R Z7754 u47 47) u111 111),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z510,(R Z4196 u22 22),Z510,Z510⟩,⟨(R u91 Z1422 91),Z6064,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2260 108),(R (R Z6912 u47 47) u111 111),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u128 Z3199 128)⟩,⟨⟨Z681,Z4480,Z681,Z681⟩,⟨(R u27 Z1566 27),Z6224,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2529 121),(R (R Z7123 u47 47) u111 111),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3690,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u18 (R Z907 u17 17) 18),Z5071,(R u18 (R Z907 u17 17) 18),(R u18 (R Z907 u17 17) 18)⟩,⟨(R u108 Z1859 108),Z6595,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2824,(R (R Z7389 u47 47) u111 111),Z2824,Z2824⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3868,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u18 Z1327 18),(R (R Z5783 u120 120) u124 124),(R u18 Z1327 18),(R u18 Z1327 18)⟩,⟨(R u57 Z2076 57),Z6777,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7803 u47 47) u111 111),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z567,Z4276,Z567,Z567⟩,⟨(R Z1498 u85 85),Z6094,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2299 u47 47),Z6944,(R Z2299 u47 47),(R Z2299 u47 47)⟩,(R u128 Z3300 128)⟩,⟨⟨Z704,(R Z4539 u120 120),Z704,Z704⟩,⟨(R (R Z1628 u24 24) u64 64),Z6282,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u116 Z2581 116),Z7161,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3742,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u116 (R u88 Z1022 88) 116),(R Z5124 u124 124),(R u116 (R u88 Z1022 88) 116),(R u116 (R u88 Z1022 88) 116)⟩,⟨(R u101 Z1894 101),(R (R Z6656 u47 47) u111 111),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2862,Z7458,Z2862,Z2862⟩⟩,⟨⟨(R u65 Z434 65),Z4080,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1369 27),Z5986,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R Z2139 u44 44),Z6842,(R Z2139 u44 44),(R Z2139 u44 44)⟩,(R u57 Z3124 57)⟩,⟨⟨(R u108 Z607 108),(R Z4346 u22 22),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1528,Z6137,Z1528,Z1528⟩,⟨(R Z2351 u38 38),(R (R Z7011 u47 47) u111 111),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3337⟩,⟨⟨Z722,Z4604,Z722,Z722⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6329 u47 47) u111 111),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2683 116),Z7199,(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z781,(R Z4696 u120 120),Z781,Z781⟩,⟨Z1787,Z6534,Z1787,Z1787⟩,⟨(R u101 Z2740 101),Z7280,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u72 Z186 72),Z3811,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1167,(R (R Z5218 u22 22) u120 120),Z1167,Z1167⟩,⟨Z1958,Z6728,Z1958,Z1958⟩,⟨(R u121 Z2934 121),(R (R Z7724 u47 47) u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z485,Z4156,Z485,Z485⟩,⟨Z1394,Z6030,Z1394,Z1394⟩,⟨(R (R Z2193 u44 44) u47 47),Z6886,(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,(R Z3181 u64 64)⟩,⟨⟨Z669,Z4424,Z669,Z669⟩,⟨Z1548,Z6202,Z1548,Z1548⟩,⟨(R u128 Z2475 128),Z7062,(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3401⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3652,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u72 Z812 72),(R (R Z4963 u22 22) u124 124),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6571,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R Z2802 u120 120),Z7356,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3840,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R (R u88 Z1249 88) u120 120),(R Z5497 u22 22),(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨(R Z2032 u38 38),Z6755,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u57 Z2953 57),(R (R Z7761 u47 47) u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4220,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1446 u124 124),Z6071,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R (R u108 Z2270 108) u124 124),Z6922,(R (R u108 Z2270 108) u124 124),(R (R u108 Z2270 108) u124 124)⟩,Z3203⟩,⟨⟨Z685,Z4496,Z685,Z685⟩,⟨(R u91 Z1580 91),Z6249,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u18 Z2548 18),Z7131,(R u18 Z2548 18),(R u18 Z2548 18)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3696,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z941 27),(R Z5089 u22 22),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6608,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2832,Z7438,Z2832,Z2832⟩⟩,⟨⟨(R u88 (R u72 Z396 72) 88),Z3875,(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨Z1352,Z5954,Z1352,Z1352⟩,⟨(R u121 Z2093 121),Z6785,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7810 u47 47) u111 111),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z579,(R Z4300 u120 120),Z579,Z579⟩,⟨Z1503,Z6106,Z1503,Z1503⟩,⟨(R u101 Z2320 101),(R (R Z6987 u47 47) u111 111),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z709,Z4552,Z709,Z709⟩,⟨(R (R Z1632 u24 24) u64 64),Z6306,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨Z2606,Z7177,Z2606,Z2606⟩,Z3496⟩⟩,⟨⟨⟨Z141,Z3747,Z141,Z141⟩,⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),Z5136,(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22)⟩,⟨(R u101 Z1898 101),Z6668,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R (R Z2884 u24 24) u52 52) u64 64),Z7466,(R (R (R Z2884 u24 24) u52 52) u64 64),(R (R (R Z2884 u24 24) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z450 65),Z4100,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1377 27),Z5993,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2144 108),Z6848,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z612,(R (R Z4360 u22 22) u124 124),Z612,Z612⟩,⟨Z1532,(R (R Z6149 u47 47) u111 111),Z1532,Z1532⟩,⟨Z2368,Z7024,Z2368,Z2368⟩,Z3351⟩,⟨⟨Z729,Z4620,Z729,Z729⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6339,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R u116 Z2696 116) u120 120),(R (R Z7243 u47 47) u111 111),(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z789,(R (R Z4712 u120 120) u124 124),Z789,Z789⟩,⟨Z1799,Z6546,Z1799,Z1799⟩,⟨Z2758,Z7290,Z2758,Z2758⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3823,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u88 Z1181 88),Z5341,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u37 Z1970 37),Z6733,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2941 121),Z7735,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z497,Z4168,Z497,Z497⟩,⟨(R u27 Z1398 27),Z6042,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2200 108),(R (R Z6896 u47 47) u111 111),(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R u128 Z3187 128)⟩,⟨⟨Z673,Z4446,Z673,Z673⟩,⟨Z1552,Z6210,Z1552,Z1552⟩,⟨(R u128 (R u108 Z2480 108) 128),Z7072,(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3658,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u72 Z820 72),(R (R Z5051 u120 120) u124 124),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u108 Z1849 108),Z6580,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2807,(R (R Z7365 u47 47) u111 111),Z2807,Z2807⟩⟩,⟨⟨(R u72 Z334 72),Z3858,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5550,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6762,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨Z2972,Z7773,Z2972,Z2972⟩⟩,⟨⟨(R u27 Z531 27),(R Z4240 u120 120),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u21 Z1456 21),(R (R Z6081 u47 47) u111 111),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R (R u108 Z2274 108) u124 124),Z6929,(R (R u108 Z2274 108) u124 124),(R (R u108 Z2274 108) u124 124)⟩,(R Z3233 u64 64)⟩,⟨⟨Z689,Z4512,Z689,Z689⟩,⟨(R u91 Z1590 91),Z6258,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u18 Z2560 18),Z7139,(R u18 Z2560 18),(R u18 Z2560 18)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3713,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z977 91),(R Z5095 u22 22),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1883 37),(R (R Z6612 u47 47) u111 111),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2850,Z7445,Z2850,Z2850⟩⟩,⟨⟨(R u72 Z401 72),Z3881,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R Z1357 u82 82),Z5962,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2112,Z6791,Z2112,Z2112⟩,⟨(R (R Z3076 u44 44) u52 52),Z7840,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4320 u22 22),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1510,Z6125,Z1510,Z1510⟩,⟨Z2330,Z6998,Z2330,Z2330⟩,Z3319⟩,⟨⟨Z714,Z4568,Z714,Z714⟩,⟨(R u88 Z1643 88),Z6313,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u116 Z2621 116),(R (R Z7183 u47 47) u111 111),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3514⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3760,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),Z5150,(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨(R u101 Z1903 101),(R (R Z6682 u47 47) u111 111),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2918 57),(R (R Z7481 u47 47) u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z462,(R Z4112 u124 124),Z462,Z462⟩,⟨(R u91 Z1381 91),Z6000,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2150,Z6854,Z2150,Z2150⟩,(R u121 Z3144 121)⟩,⟨⟨Z631,Z4376,Z631,Z631⟩,⟨Z1536,Z6162,Z1536,Z1536⟩,⟨Z2376,Z7034,Z2376,Z2376⟩,Z3372⟩,⟨⟨(R Z750 u47 47),(R Z4640 u124 124),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R Z1734 u38 38),Z6496,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u37 Z2703 37),(R (R Z7252 u47 47) u111 111),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3635,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z799 u8 8),(R Z4906 u22 22),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1815,Z6558,Z1815,Z1815⟩,⟨(R (R Z2777 u22 22) u38 38),Z7301,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3829,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1194,(R Z5441 u22 22),Z1194,Z1194⟩,⟨(R u101 Z1987 101),Z6740,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u121 Z2945 121),Z7742,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z506,(R Z4180 u124 124),Z506,Z506⟩,⟨(R u27 Z1402 27),Z6058,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2253 108),Z6906,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u128 Z3195 128)⟩,⟨⟨Z677,(R Z4460 u124 124),Z677,Z677⟩,⟨(R u27 Z1559 27),(R (R Z6216 u47 47) u111 111),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2511 u17 17),Z7080,(R Z2511 u17 17),(R Z2511 u17 17)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3666,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u18 Z898 18),Z5063,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u116 Z1854 116),(R (R Z6584 u47 47) u111 111),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2813,Z7374,Z2813,Z2813⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3862,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5648 u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2064,Z6771,Z2064,Z2064⟩,⟨(R u121 Z2980 121),Z7785,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4260,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1483,Z6089,Z1483,Z1483⟩,⟨(R u37 Z2284 37),Z6938,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u128 Z3246 128)⟩,⟨⟨Z700,Z4528,Z700,Z700⟩,⟨(R u91 Z1597 91),Z6270,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2570 116),(R (R Z7147 u47 47) u111 111),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3721,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z989,Z5102,Z989,Z989⟩,⟨(R u101 Z1890 101),Z6623,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2855 u120 120),Z7451,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u1 Z415 1),Z4052,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u27 Z1364 27),Z5969,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2134,(R (R Z6834 u47 47) u111 111),Z2134,Z2134⟩,(R u57 Z3111 57)⟩,⟨⟨(R u108 Z600 108),(R Z4332 u22 22),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1519,Z6132,Z1519,Z1519⟩,⟨Z2342,(R (R Z7004 u47 47) u111 111),Z2342,Z2342⟩,Z3325⟩,⟨⟨Z718,Z4584,Z718,Z718⟩,⟨(R u128 (R u88 Z1650 88) 128),Z6320,(R u128 (R u88 Z1650 88) 128),(R u128 (R u88 Z1650 88) 128)⟩,⟨(R u116 Z2630 116),Z7193,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3524⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3780,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1141,(R Z5174 u120 120),Z1141,Z1141⟩,⟨(R u101 Z1934 101),Z6715,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u57 Z2925 57),(R (R Z7692 u47 47) u111 111),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z471,Z4128,Z471,Z471⟩,⟨(R u91 Z1385 91),(R (R Z6009 u47 47) u111 111),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2157 108),Z6861,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3158⟩,⟨⟨(R Z640 u5 5),Z4396,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1540,Z6190,Z1540,Z1540⟩,⟨Z2380,Z7045,Z2380,Z2380⟩,Z3378⟩,⟨⟨Z764,Z4668,Z764,Z764⟩,⟨Z1758,Z6510,Z1758,Z1758⟩,⟨(R u37 Z2714 37),(R (R Z7260 u47 47) u111 111),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3578⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33128 ok33128)
