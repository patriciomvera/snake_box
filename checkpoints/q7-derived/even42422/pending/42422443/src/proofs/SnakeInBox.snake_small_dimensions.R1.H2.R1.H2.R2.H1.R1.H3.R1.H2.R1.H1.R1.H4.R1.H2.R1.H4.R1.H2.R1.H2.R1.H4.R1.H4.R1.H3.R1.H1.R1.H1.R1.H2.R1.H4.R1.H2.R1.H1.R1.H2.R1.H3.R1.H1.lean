import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s37742 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440927) (lf 999907975236288582) (lf 57349)) (node (lf 11745419427) (lf 1026930679290298440) (lf 11745419427) (lf 11745419427)) (node (lf 44535120453641) (lf 1080958479172468766) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943843) (lf 1112510063635562508) (lf 16040943843) (lf 16040943843))) (node (node (lf 110511187435657) (lf 3490133) (lf 110511187435657) (lf 110511187435657)) (node (lf 7449485359) (lf 1134992877669023772) (lf 7449485359) (lf 7449485359)) (node (lf 52232641470535) (lf 9372062974519473537064) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056437) (lf 1153042462899437660) (lf 2056437) (lf 2056437))) (node (node (lf 10671546503) (lf 107213927612460) (lf 10671546503) (lf 10671546503)) (node (lf 16711688377) (lf 1135030261064368224) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057693) (lf 1135039059170656302) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250171) (lf 7305757406889440149516) (lf 16846250171) (lf 16846250171))) (node (node (lf 10671579287) (lf 1026927928699289640) (lf 10671579287) (lf 10671579287)) (node (lf 9298010295745849426076) (lf 8412490002516081475612) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15101321437) (lf 9371909869724328706120) (lf 15101321437) (lf 15101321437)) (node (lf 70927023808609) (lf 7305757420083579682852) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1335431) (lf 3309867) (lf 1062971565098647632) (lf 1335431)) (node (lf 101716168319113) (lf 1035945575126450262) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925325) (lf 7379472340983537303592) (lf 1925325) (lf 1925325)) (node (lf 139104127639725) (lf 417840) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95118293082253) (lf 3539301) (lf 95118293082253) (lf 95118293082253)) (node (lf 1532083) (lf 1144006673993547816) (lf 1532083) (lf 1532083)) (node (lf 14430150809) (lf 9297996777246626889772) (lf 14430150809) (lf 14430150809)) (node (lf 8389599349) (lf 8117306057544056471560) (lf 8389599349) (lf 8389599349))) (node (node (lf 10404369013426501156891) (lf 878287699444989976) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1126003273486450842) (lf 1080949682676662296) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103322218653) (lf 8486511179185817124916) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672121417788) (lf 999876089399083020) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6510092313) (lf 1116999921515298860) (lf 6510092313) (lf 6510092313)) (node (lf 17114341567) (lf 7379535384781250838556) (lf 17114341567) (lf 17114341567)) (node (lf 7852564517) (lf 1144046260170244168) (lf 7852564517) (lf 7852564517)) (node (lf 141304358969537) (lf 655408) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1105927) (lf 3522871) (lf 1105927) (lf 1105927)) (node (lf 3288703013) (lf 1144039662764933220) (lf 3288703013) (lf 3288703013)) (node (lf 6375989319) (lf 9150422822457658785832) (lf 6375989319) (lf 6375989319)) (node (lf 9298240007367613317292) (lf 2023504) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 113261375783046) (lf 3359091) (lf 113261375783046) (lf 113261375783046)) (node (lf 93696104730989123072213014) (lf 837768496401563700) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711753881) (lf 9371846803936382615596) (lf 16711753881) (lf 16711753881)) (node (lf 16980549813) (lf 891787498379329544) (lf 16980549813) (lf 16980549813))) (node (node (lf 1946378253) (lf 878304192388087836) (lf 1946378253) (lf 1946378253)) (node (lf 35738221912093) (lf 9371846792941266337816) (lf 35738221912093) (lf 35738221912093)) (node (lf 105785658228184424664186958) (lf 9371846811632964010042) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 139104664395965) (lf 8781388854094412939290) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 55528894308389) (lf 954870335466537012) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197744829) (lf 9371846795140289593372) (lf 141300197744829) (lf 141300197744829)) (node (lf 131407143526599) (lf 9298276029010826690656) (lf 131407143526599) (lf 131407143526599)) (node (lf 9482770506746634698944) (lf 120958896275516) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 40134926082057) (lf 3227975) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538124849165) (lf 1008889889079164952) (lf 33538124849165) (lf 33538124849165)) (node (lf 5839167571) (lf 8412724196293774934056) (lf 5839167571) (lf 5839167571)) (node (lf 140203773452495) (lf 17181892736) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5704687645) (lf 3416479) (lf 5704687645) (lf 5704687645)) (node (lf 1515577) (lf 1144019868133081152) (lf 1515577) (lf 1515577)) (node (lf 8255135771) (lf 9371972904725949218860) (lf 8255135771) (lf 8255135771)) (node (lf 16712114361) (lf 693631313797922828) (lf 16712114361) (lf 16712114361))) (node (node (lf 103914386186381) (lf 900827138461597726) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100906021037) (lf 7379454319987958022172) (lf 139100906021037) (lf 139100906021037)) (node (lf 8265145767599913156766) (lf 1080987068756918336) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358985919) (lf 8707755000186771390490) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 125905424130181) (lf 1116999922454822970) (lf 125905424130181) (lf 125905424130181)) (node (lf 98531217821735768226848834) (lf 1117024659453181980) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8120999977) (lf 846775145363636232) (lf 8120999977) (lf 8120999977)) (node (lf 3244301) (lf 140750776959046) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155655) (lf 3277089) (lf 8191345269503022563398) (lf 155655)) (node (lf 8486285992611741450374) (lf 1135017070347386952) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512009) (lf 7084387480700872769566) (lf 13490512009) (lf 13490512009)) (node (lf 68726792478821) (lf 1153019920293822476) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 7379382255801213173892) (lf 3490135) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941189365801) (lf 1116979578671136798) (lf 26941189365801) (lf 26941189365801)) (node (lf 14967038163) (lf 6862999537914772619308) (lf 14967038163) (lf 14967038163)) (node (lf 2056439) (lf 630578717843881992) (lf 2056439) (lf 2056439))) (node (node (lf 1253401) (lf 107215269789760) (lf 1253401) (lf 1253401)) (node (lf 9150449853405299277976) (lf 131956831551590) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12839492374438441861148) (lf 9297996781644673400884) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727732019293) (lf 120955675049996) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 122608365592731) (lf 1116999921246863400) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362592303) (lf 9371720694350722990108) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668572) (lf 9298167929425630068808) (lf 140752589668572) (lf 140752589668572)) (node (lf 70926889590849) (lf 122056797306916) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1597603) (lf 3244337) (lf 1153051255569743952) (lf 1597603)) (node (lf 101166412513416) (lf 1026943873429831776) (lf 101166412513416) (lf 101166412513416)) (node (lf 1794243) (lf 1080958479843557416) (lf 1794243) (lf 1794243)) (node (lf 139104396091597) (lf 135802974158896) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112711552966797) (lf 3195245) (lf 112711552966797) (lf 112711552966797)) (node (lf 4094107701) (lf 900814493138354220) (lf 4094107701) (lf 4094107701)) (node (lf 16711868617) (lf 8265006130714777223212) (lf 16711868617) (lf 16711868617)) (node (lf 8389566565) (lf 990866690986606600) (lf 8389566565) (lf 8389566565))) (node (node (lf 102815008776339) (lf 878307490654584856) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738222026797) (lf 7084324427007554584600) (lf 35738222026797) (lf 35738222026797)) (node (lf 8265136760400524181660) (lf 9150611980239078457396) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304224768189) (lf 8191345237617185357836) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 1297089473536049176) (lf 878307492130979886) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 12819226783) (lf 7379562406379015110684) (lf 12819226783) (lf 12819226783)) (node (lf 134156258156770) (lf 8412724220483030745172) (lf 134156258156770) (lf 134156258156770)) (node (lf 141304224751857) (lf 15972810800) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 4764917767) (lf 3522875) (lf 4764917767) (lf 4764917767)) (node (lf 4094009381) (lf 1144040762276560998) (lf 4094009381) (lf 4094009381)) (node (lf 16040714439) (lf 9150449844055423057960) (lf 16040714439) (lf 16040714439)) (node (lf 13503516619794991923246) (lf 16577691740) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9731932296) (lf 3539315) (lf 9731932296) (lf 9731932296)) (node (lf 1515671) (lf 864793392700719162) (lf 1515671) (lf 1515671)) (node (lf 1117010369560772760) (lf 9150539918246993887276) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 9298276040562678857908) (lf 8781541966586139164680) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 51129237069837) (lf 963877533110681628) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570810925) (lf 1117024659184746520) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025195735) (lf 9150593969139103825978) (lf 123710025195735) (lf 123710025195735)) (node (lf 9445872513900345000124) (lf 7305757414586021543962) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88255274378863047984037892) (lf 1035935128759353396) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231151800) (lf 8412724189696705167388) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1108016365720846534) (lf 9150621013826612281444) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3195139) (lf 140750105870396) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9740205152083657170950) (lf 3195211) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 103915460010125) (lf 774704907478728732) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698602707) (lf 9371954888128416448552) (lf 14698602707) (lf 14698602707)) (node (lf 8855513644349823500462) (lf 1112510067527876678) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182981059645553131524) (lf 3383707) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 8120639541) (lf 131954818285640) (lf 8120639541) (lf 8120639541)) (node (lf 14832853147) (lf 1144046258291195948) (lf 14832853147) (lf 14832853147)) (node (lf 8523849851) (lf 738667307924226060) (lf 8523849851) (lf 8523849851))) (node (node (lf 103364630364300) (lf 1026927928028200990) (lf 103364630364300) (lf 103364630364300)) (node (lf 139101174472885) (lf 8486258964412544385052) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371950412022486253726) (lf 1080989267780206656) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 140204578824415) (lf 999883785980477466) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 6641602578041397330052) (lf 954870336271843392) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 118211393167559) (lf 9372062967922403770396) (lf 118211393167559) (lf 118211393167559)) (node (lf 1621361843396739112) (lf 16577003528) (lf 1621361843396739112) (lf 1621361843396739112)) (node (lf 3178773) (lf 15972810832) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548883) (lf 3227941) (lf 9445732873716808532038) (lf 548883)) (node (lf 3288670245) (lf 1026937276360065108) (lf 3288670245) (lf 3288670245)) (node (lf 876623) (lf 9371846796239801221150) (lf 876623) (lf 876623)) (node (lf 1639370194860933164) (lf 135800021450778) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 7379454317793767399556) (lf 3277149) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11215908654132681343016) (lf 810740301567524904) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14967038103) (lf 9150395803058917769260) (lf 14967038103) (lf 14967038103)) (node (lf 2056419) (lf 84671522357256) (lf 2056419) (lf 2056419))) (node (node (lf 466969) (lf 123158389719136) (lf 466969) (lf 466969)) (node (lf 4228341787) (lf 139654084034686) (lf 4228341787) (lf 4228341787)) (node (lf 139103322218715) (lf 8412580087702768582708) (lf 139103322218715) (lf 139103322218715)) (node (lf 70926889492541) (lf 140746884644876) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 2080612377) (lf 878304193461829676) (lf 2080612377) (lf 2080612377)) (node (lf 4228341791) (lf 9150368772665060474908) (lf 4228341791) (lf 4228341791)) (node (lf 15772475619) (lf 9150611991234194735176) (lf 15772475619) (lf 15772475619)) (node (lf 14167680482238152835136) (lf 891802891542118436) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 73733) (lf 3375413) (lf 73733) (lf 73733)) (node (lf 7181131821) (lf 1117015865977405536) (lf 7181131821) (lf 7181131821)) (node (lf 15906611405) (lf 1080959579355201576) (lf 15906611405) (lf 15906611405)) (node (lf 139104127590573) (lf 12617441340) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918828892453732493) (lf 3162479) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 134702591025317) (lf 1026915282704957484) (lf 134702591025317) (lf 134702591025317)) (node (lf 16711950549) (lf 9371810775139363586092) (lf 16711950549) (lf 16711950549)) (node (lf 7852564533) (lf 8117414143935113560072) (lf 7852564533) (lf 7852564533))) (node (node (lf 981886983952629915) (lf 1026927927625547800) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 33539064504349) (lf 9297933715856727310360) (lf 33539064504349) (lf 33539064504349)) (node (lf 9298167940976408625308) (lf 9150449853951027707962) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304224719085) (lf 8707863078881247084556) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 319523) (lf 1035935128356700206) (lf 319523) (lf 319523)) (node (lf 4362592317) (lf 9150449837458353291292) (lf 4362592317) (lf 4362592317)) (node (lf 134156258156708) (lf 1117024663211278420) (lf 134156258156708) (lf 134156258156708)) (node (lf 141304224686273) (lf 999907975236206640) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 11208302727) (lf 3309885) (lf 11208302727) (lf 11208302727)) (node (lf 7315365933) (lf 1135043458626453624) (lf 7315365933) (lf 7315365933)) (node (lf 1958095) (lf 8486403086197690269736) (lf 1958095) (lf 1958095)) (node (lf 132507192090799) (lf 16577708126) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5570256915) (lf 3424633) (lf 5570256915) (lf 5570256915)) (node (lf 1466519) (lf 1116994971833925690) (lf 1466519) (lf 1466519)) (node (lf 6376104027) (lf 9150548925446248644652) (lf 6376104027) (lf 6376104027)) (node (lf 974935) (lf 1062924286098538504) (lf 974935) (lf 974935))) (node (node (lf 761885) (lf 131951864864796) (lf 761885) (lf 761885)) (node (lf 95509714830349899516968988) (lf 7895918118056491204636) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 140202833862815) (lf 1117024661466447930) (lf 140202833862815) (lf 140202833862815)) (node (lf 2089087) (lf 120956614574106) (lf 2089087) (lf 2089087))) (node (node (lf 125905424130211) (lf 1144021519816441908) (lf 125905424130211) (lf 125905424130211)) (node (lf 581699) (lf 9371954881531346681884) (lf 581699) (lf 581699)) (node (lf 9076870067985174806694) (lf 1117024664419237990) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178761) (lf 8707755018878469062716) (lf 3178761) (lf 3178761)))) (node (node (node (lf 92919001325703) (lf 3178833) (lf 92919001325703) (lf 92919001325703)) (node (lf 103365704188044) (lf 864776900026302492) (lf 103365704188044) (lf 103365704188044)) (node (lf 1744981) (lf 9298185926231953539112) (lf 1744981) (lf 1744981)) (node (lf 141303419363565) (lf 1153057307581481030) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5838725143) (lf 3539327) (lf 5838725143) (lf 5838725143)) (node (lf 8120639529) (lf 1008922874427998292) (lf 8120639529) (lf 8120639529)) (node (lf 14698569883) (lf 1080962878292787246) (lf 14698569883) (lf 14698569883)) (node (lf 8523833403) (lf 8707601870102859120652) (lf 8523833403) (lf 8523833403))) (node (node (lf 990895282651873420) (lf 878296496611885096) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 103915996946589) (lf 9371702679952213475356) (lf 103915996946589) (lf 103915996946589)) (node (lf 6510338141) (lf 1135039060378615872) (lf 6510338141) (lf 6510338141)) (node (lf 9445881521099734106302) (lf 8191345245313766752282) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8412526040113556504708) (lf 1035935129564659776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023044231) (lf 8412471989217083588638) (lf 127008023044231) (lf 127008023044231)) (node (lf 893035) (lf 12013633548) (lf 893035) (lf 893035)) (node (lf 3326229) (lf 130856648556636) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204357) (lf 3457321) (lf 999920069864292432) (lf 1204357)) (node (lf 3288670217) (lf 1135023667417153620) (lf 3288670217) (lf 3288670217)) (node (lf 1486246157188972610) (lf 1135039058096914462) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 139104396091627) (lf 891811143516471332) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 147337511141389) (lf 3277151) (lf 147337511141389) (lf 147337511141389)) (node (lf 1369129474381414440) (lf 954855489643642920) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 9076798001593970114710) (lf 7822257251347178405932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1859763) (lf 738665108900970504) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 16107724944) (lf 1269787) (lf 1269787)) (node (lf 138001394393243) (lf 6198808653873847435288) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218709) (lf 9371810779537410097204) (lf 139103322218709) (lf 139103322218709)) (node (lf 68726792364093) (lf 8707754992490189996044) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6510092319) (lf 1026927928967725100) (lf 6510092319) (lf 6510092319)) (node (lf 8523341855) (lf 7379508363183486566428) (lf 8523341855) (lf 8523341855)) (node (lf 1876069) (lf 9150620998433449492552) (lf 1876069) (lf 1876069)) (node (lf 141304359002337) (lf 8707854084876131860516) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 303109) (lf 3522869) (lf 303109) (lf 303109)) (node (lf 1342130966965370924) (lf 131956696973379) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1695823) (lf 7379535391378320605224) (lf 1695823) (lf 1695823)) (node (lf 9298240007368016167084) (lf 16577511494) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11745353873) (lf 3285391) (lf 11745353873) (lf 11745353873)) (node (lf 1098981675520925874) (lf 1144008873016803372) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16711852185) (lf 8486403088396713525292) (lf 16711852185) (lf 16711852185)) (node (lf 16712114389) (lf 122054918258696) (lf 16712114389) (lf 16712114389))) (node (node (lf 237595) (lf 1135014318682636312) (lf 237595) (lf 237595)) (node (lf 68723570860061) (lf 9371729699350954491928) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690001951) (lf 8412616119798322495546) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224653501) (lf 6936714446720102334490) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1017911383462019235) (lf 1144021519413788718) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8657575997) (lf 8486403079600620503068) (lf 8657575997) (lf 8657575997)) (node (lf 7449927751) (lf 9298185957018279116896) (lf 7449927751) (lf 7449927751)) (node (lf 141303419248833) (lf 1062970465587003440) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1630343) (lf 3522881) (lf 1630343) (lf 1630343)) (node (lf 59926672416805) (lf 774702708455473176) (lf 59926672416805) (lf 59926672416805)) (node (lf 184723389923400) (lf 9371846801737359360040) (lf 184723389923400) (lf 184723389923400)) (node (lf 140203907735759) (lf 15973376110) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 945853788618670227) (lf 3187075) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1368215) (lf 1026926277821235264) (lf 1368215) (lf 1368215)) (node (lf 6376087635) (lf 9298167914032467279916) (lf 6376087635) (lf 6376087635)) (node (lf 2023639) (lf 9445732839631948070920) (lf 2023639) (lf 2023639))) (node (node (lf 4093878285) (lf 1144021518205829148) (lf 4093878285) (lf 4093878285)) (node (lf 103916399665325) (lf 6346436651858344083484) (lf 103916399665325) (lf 103916399665325)) (node (lf 122609976598687) (lf 9150485886046581620800) (lf 122609976598687) (lf 122609976598687)) (node (lf 115457138711704186634747966) (lf 140747824168986) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 99517413531813) (lf 963877535123947578) (lf 99517413531813) (lf 99517413531813)) (node (lf 1859779) (lf 9298185919634883772444) (lf 1859779) (lf 1859779)) (node (lf 8121016393) (lf 1144050660901109880) (lf 8121016393) (lf 8121016393)) (node (lf 3293449) (lf 120959567364166) (lf 3293449) (lf 3293449)))) (node (node (node (lf 110510650499205) (lf 3293521) (lf 110510650499205) (lf 110510650499205)) (node (lf 1062952877763625100) (lf 1026906486611935260) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14832804051) (lf 1117024660258488360) (lf 14832804051) (lf 14832804051)) (node (lf 17181843692) (lf 140754065293392) (lf 17181843692) (lf 17181843692))) (node (node (lf 10268893319) (lf 107212585435160) (lf 10268893319) (lf 10268893319)) (node (lf 12416622745) (lf 1144031962760986710) (lf 12416622745) (lf 12416622745)) (node (lf 68725718605909) (lf 9371846805035894243374) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980598971) (lf 990868890009862156) (lf 16980598971) (lf 16980598971))) (node (node (lf 6375596059) (lf 900827139132686376) (lf 6375596059) (lf 6375596059)) (node (lf 7084401006900703232156) (lf 7084324429206577840156) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 70925010313297) (lf 9372081002112122585152) (lf 70925010313297) (lf 70925010313297)) (node (lf 2105473) (lf 990882084149395492) (lf 2105473) (lf 2105473))) (node (node (lf 6912598055) (lf 1144021520621748288) (lf 6912598055) (lf 6912598055)) (node (lf 8486466154191170060422) (lf 7822194193255813709854) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1007723) (lf 98415686582284) (lf 1007723) (lf 1007723)) (node (lf 3244315) (lf 140752387571806) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 155653) (lf 3178785) (lf 1062958370958999622) (lf 155653)) (node (lf 15503515811) (lf 1035937878545055816) (lf 15503515811) (lf 15503515811)) (node (lf 4899528713) (lf 9150359766565317345310) (lf 4899528713) (lf 4899528713)) (node (lf 16846282987) (lf 1112511163147206668) (lf 16846282987) (lf 16846282987))) (node (node (lf 110512261177481) (lf 3359063) (lf 110512261177481) (lf 110512261177481)) (node (lf 16040452263) (lf 1144000076923781148) (lf 16040452263) (lf 16040452263)) (node (lf 52232641372183) (lf 9372080988917983051816) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007267) (lf 1071978769118249054) (lf 2007267) (lf 2007267))) (node (node (lf 14429708439) (lf 107214061830190) (lf 14429708439) (lf 14429708439)) (node (lf 12416524441) (lf 1144037460319125600) (lf 12416524441) (lf 12416524441)) (node (lf 68725718556701) (lf 7084387492795500675124) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846119099) (lf 8117414146134136815628) (lf 16846119099) (lf 16846119099))) (node (node (lf 122606218076311) (lf 1035935127954047016) (lf 122606218076311) (lf 122606218076311)) (node (lf 9298023808193998979228) (lf 1080958479038251036) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 141302345490653) (lf 8412724213885960978504) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023808577) (lf 108862657576996) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1597575) (lf 3326251) (lf 1071978764487606352) (lf 1597575)) (node (lf 828755251310133384) (lf 131955758227542) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1695939) (lf 7822194198753371848744) (lf 1695939) (lf 1695939)) (node (lf 139104396091621) (lf 1466416) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 112710479126669) (lf 3539303) (lf 112710479126669) (lf 112710479126669)) (node (lf 1466531) (lf 810742500590780460) (lf 1466531) (lf 1466531)) (node (lf 15101255881) (lf 9371783753541599313964) (lf 15101255881) (lf 15101255881)) (node (lf 8121131109) (lf 9127198728) (lf 8121131109) (lf 8121131109))) (node (node (lf 10404369013426366930962) (lf 878294296514854936) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1126004372998078618) (lf 6346391613663047041048) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 121510330736797) (lf 1080987067951611956) (lf 121510330736797) (lf 121510330736797)) (node (lf 114852675792886373586534460) (lf 1062926485121794060) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1297071879068287000) (lf 1135014320024813612) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 12819325103) (lf 1080966175619760156) (lf 12819325103) (lf 12819325103)) (node (lf 13134604257418382426148) (lf 9298276015816687157320) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 141304358904033) (lf 14764703792) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1543577607) (lf 3359035) (lf 1543577607) (lf 1543577607)) (node (lf 4094042157) (lf 131956831969382) (lf 4094042157) (lf 4094042157)) (node (lf 7449731143) (lf 7379562412976084877352) (lf 7449731143) (lf 7449731143)) (node (lf 1957999) (lf 14764703795) (lf 1957999) (lf 1957999))) (node (node (lf 113261375897744) (lf 3391859) (lf 113261375897744) (lf 113261375897744)) (node (lf 1515699) (lf 864790094165835828) (lf 1515699) (lf 1515699)) (node (lf 1117015867253227720) (lf 7896161321232462676012) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16443547861) (lf 8117459179931387346952) (lf 16443547861) (lf 16443547861))) (node (node (lf 4093878299) (lf 878307490923020316) (lf 4093878299) (lf 4093878299)) (node (lf 68723839311917) (lf 1080987066072563736) (lf 68723839311917) (lf 68723839311917)) (node (lf 105784551419033653416149022) (lf 1080980471284400186) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139104127525053) (lf 10335158298) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 55528894341157) (lf 963877534721294388) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197728441) (lf 8412670146501176623132) (lf 141300197728441) (lf 141300197728441)) (node (lf 131407143526567) (lf 9372063005305799114848) (lf 131407143526567) (lf 131407143526567)) (node (lf 9482770504547611443392) (lf 122058407919676) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 9740061028098481635332) (lf 3342663) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59927477723173) (lf 1134990678645768216) (lf 59927477723173) (lf 59927477723173)) (node (lf 14430150867) (lf 1080987067146305576) (lf 14430150867) (lf 14430150867)) (node (lf 140203773452463) (lf 108863664291910) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10182836931263069306884) (lf 3441021) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 4362543157) (lf 1008916277358231624) (lf 4362543157) (lf 4362543157)) (node (lf 14967087323) (lf 1080990365949673516) (lf 14967087323) (lf 14967087323)) (node (lf 17249018041) (lf 8117261023746805940236) (lf 17249018041) (lf 17249018041))) (node (node (lf 121506572230797) (lf 954870333990141982) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100906021021) (lf 7822176177757792567324) (lf 139100906021021) (lf 139100906021021)) (node (lf 9371954918371161194654) (lf 9150593972437638709312) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304358887647) (lf 8781541976481743814682) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 99517413499013) (lf 1135014320964337722) (lf 99517413499013) (lf 99517413499013)) (node (lf 98530627489893313900199942) (lf 1135039057962696732) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6778593321) (lf 9127223304) (lf 6778593321) (lf 6778593321)) (node (lf 3260685) (lf 14764703824) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 286727) (lf 3293473) (lf 8707854103567829532742) (lf 286727)) (node (lf 1384489) (lf 1144024269602144328) (lf 1384489) (lf 1384489)) (node (lf 13490503816) (lf 1080969474288910366) (lf 13490503816) (lf 13490503816)) (node (lf 59930565189677) (lf 806234503587856410) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 7379454313395251101828) (lf 3539287) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 35737416622125) (lf 1134993977180651550) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134471) (lf 7084360466799689891884) (lf 14430134471) (lf 14430134471)) (node (lf 2023651) (lf 76974940848136) (lf 2023651) (lf 2023651))) (node (node (lf 204823) (lf 109964250185800) (lf 204823) (lf 204823)) (node (lf 1531963) (lf 1135033559599251558) (lf 1531963) (lf 1531963)) (node (lf 12839492372788973043740) (lf 7822284277342989189172) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 68727732019261) (lf 122055186694156) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14966579351) (lf 1135014319756378152) (lf 14966579351) (lf 14966579351)) (node (lf 4362592287) (lf 7379481341585722294300) (lf 4362592287) (lf 4362592287)) (node (lf 1859683) (lf 9371954905720602493000) (lf 1859683) (lf 1859683)) (node (lf 70926889394241) (lf 129753378816036) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 873787397950718084) (lf 3260721) (lf 1153052355081388112) (lf 873787397950718084)) (node (lf 101166412497032) (lf 1035951072684589152) (lf 101166412497032) (lf 101166412497032)) (node (lf 1925315) (lf 9150359772062875484200) (lf 1925315) (lf 1925315)) (node (lf 139104396091565) (lf 135804450734128) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 774704907479523460) (lf 3260781) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4094074917) (lf 954857688666898476) (lf 4094074917) (lf 4094074917)) (node (lf 14430052505) (lf 1080969475228434476) (lf 14430052505) (lf 14430052505)) (node (lf 8389566549) (lf 999873890375565320) (lf 8389566549) (lf 8389566549))) (node (node (lf 120407194820755) (lf 900827138058944536) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738222026781) (lf 7822194189957278826520) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298167940976811344028) (lf 9371972909123995729972) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139105067180253) (lf 8707854071681992327180) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1297089473536032792) (lf 900827139535339566) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 17114325167) (lf 7822284264148849655836) (lf 17114325167) (lf 17114325167)) (node (lf 129757741858980) (lf 1080987070099095636) (lf 129757741858980) (lf 129757741858980)) (node (lf 141304224751841) (lf 17180917808) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 4765048839) (lf 3178813) (lf 4765048839) (lf 4765048839)) (node (lf 3020201997) (lf 136355549569144) (lf 3020201997) (lf 3020201997)) (node (lf 1695943) (lf 9371810772940340330536) (lf 1695943) (lf 1695943)) (node (lf 13503584176538449985582) (lf 14898937907) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (node (lf 2023609) (lf 954865385248292922) (lf 2023609) (lf 2023609)) (node (lf 1117015867253129368) (lf 9298113870836938735660) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 991351) (lf 9445624753240890982408) (lf 991351) (lf 991351))) (node (node (lf 51131384569883) (lf 1008913529384468508) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570810909) (lf 1144046256949018648) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025195679) (lf 9298167921729048674362) (lf 123710025195679) (lf 123710025195679)) (node (lf 9445872513899808129212) (lf 8117414153830718210074) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88255274414894044227608580) (lf 131954483036212) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 140750441922748) (lf 1080987066340999196) (lf 140750441922748) (lf 140750441922748)) (node (lf 1108016365720846502) (lf 1117024664285020260) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3318163) (lf 891816085681651772) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205152083657170948) (lf 3260747) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 130304812884133) (lf 783712106733486108) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430134419) (lf 8486529186987256873000) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762365821102) (lf 1112511167039520838) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10182981059645553180676) (lf 3408255) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 4362543145) (lf 1117002668415320136) (lf 4362543145) (lf 4362543145)) (node (lf 14967070931) (lf 9298276000423524368428) (lf 14967070931) (lf 14967070931)) (node (lf 8389615723) (lf 90169349013516) (lf 8389615723) (lf 8389615723))) (node (node (lf 120956816408716) (lf 1035935127282958366) (lf 120956816408716) (lf 120956816408716)) (node (lf 106115557073053) (lf 1080956280014962716) (lf 106115557073053) (lf 106115557073053)) (node (lf 1843297) (lf 9150611986836148224064) (lf 1843297) (lf 1843297)) (node (lf 140204578824383) (lf 1062934181703188506) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8412526040113757855906) (lf 963877535526600768) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 113812943986823) (lf 9372080982320913285148) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925227) (lf 98415418146824) (lf 1925227) (lf 1925227)) (node (lf 3195157) (lf 17180917840) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 548899) (lf 3260709) (lf 8781713137456840015942) (lf 548899)) (node (lf 2751766537) (lf 1035944475614822484) (lf 2751766537) (lf 2751766537)) (node (lf 745539) (lf 1080987066475216926) (lf 745539) (lf 745539)) (node (lf 1639378441399517228) (lf 1112511164086730778) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 1155085) (lf 3293533) (lf 1155085) (lf 1155085)) (node (lf 1369121227842879528) (lf 837761899331797032) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14430036119) (lf 9297969755648862617644) (lf 14430036119) (lf 14430036119)) (node (lf 2056403) (lf 7305604282303086018568) (lf 2056403) (lf 2056403))) (node (node (lf 10268893321) (lf 125357412974692) (lf 10268893321) (lf 10268893321)) (node (lf 8254873627) (lf 1135043455203901560) (lf 8254873627) (lf 8254873627)) (node (lf 123709890977949) (lf 1080969475765305396) (lf 123709890977949) (lf 123709890977949)) (node (lf 70926889361469) (lf 891789697402585100) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 6509813789) (lf 878307491996762156) (lf 6509813789) (lf 6509813789)) (node (lf 8523341883) (lf 9297942725255005323292) (lf 8523341883) (lf 8523341883)) (node (lf 15504007331) (lf 9298185943824139583560) (lf 15504007331) (lf 15504007331)) (node (lf 14167680481138641207360) (lf 8191246171619522560036) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 2483101701) (lf 3391797) (lf 2483101701) (lf 2483101701)) (node (lf 7181131823) (lf 1135030264486920288) (lf 7181131823) (lf 7181131823)) (node (lf 14832738445) (lf 7379508369780556333096) (lf 14832738445) (lf 14832738445)) (node (lf 130307497500845) (lf 16577429564) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 918828892453707908) (lf 3211631) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 134702859460773) (lf 131952939237420) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101239449) (lf 7896107278036934131756) (lf 15101239449) (lf 15101239449)) (node (lf 7852433461) (lf 108860778528776) (lf 7852433461) (lf 7852433461))) (node (node (lf 981886983818403986) (lf 1035935126880305176) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 68723570860085) (lf 7084333434206809341976) (lf 68723570860085) (lf 68723570860085)) (node (lf 1826911) (lf 9298023806540972556346) (lf 1826911) (lf 1826911)) (node (lf 141304224719069) (lf 8781650055176219508748) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 811043) (lf 131954482987054) (lf 811043) (lf 811043)) (node (lf 4362592305) (lf 9298023790048298139676) (lf 4362592305) (lf 4362592305)) (node (lf 1892455) (lf 1135039061720793172) (lf 1892455) (lf 1892455)) (node (lf 141303956250849) (lf 120952453726256) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 13355786375) (lf 13355786375)) (node (lf 7315234829) (lf 1144050657881211000) (lf 7315234829) (lf 7315234829)) (node (lf 53331750412361) (lf 1080973873006575656) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735783) (lf 15839158380) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10403111059) (lf 3449251) (lf 10403111059) (lf 10403111059)) (node (lf 1564839) (lf 1135009370343440442) (lf 1564839) (lf 1564839)) (node (lf 6241869907) (lf 9371909854331165917228) (lf 6241869907) (lf 6241869907)) (node (lf 2040055) (lf 1071931485487497224) (lf 2040055) (lf 2040055))) (node (node (lf 4093878285) (lf 131954482839580) (lf 4093878285) (lf 4093878285)) (node (lf 106115557187765) (lf 8264852999531353325596) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202699612375) (lf 1135039059975962682) (lf 140202699612375) (lf 140202699612375)) (node (lf 70927023726687) (lf 122056126218266) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 99517413499043) (lf 878307492936286266) (lf 99517413499043) (lf 99517413499043)) (node (lf 680003) (lf 8486529180390187106332) (lf 680003) (lf 680003)) (node (lf 8121016421) (lf 1135039062928752742) (lf 8121016421) (lf 8121016421)) (node (lf 3211529) (lf 8781541995173441486908) (lf 3211529) (lf 3211529)))) (node (node (node (lf 110511187370119) (lf 3211601) (lf 110511187370119) (lf 110511187370119)) (node (lf 129754989961380) (lf 900805697045331996) (lf 129754989961380) (lf 129754989961380)) (node (lf 6241820755) (lf 9371972902526925963304) (lf 6241820755) (lf 6241820755)) (node (lf 16175186156) (lf 135804450734160) (lf 16175186156) (lf 16175186156))) (node (node (lf 84023517438318590189256710) (lf 3211649) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8120639513) (lf 1135023663994601556) (lf 8120639513) (lf 8120639513)) (node (lf 16846119067) (lf 1080966176827719726) (lf 16846119067) (lf 16846119067)) (node (lf 17114833147) (lf 9395634188) (lf 17114833147) (lf 17114833147))) (node (node (lf 120958896808076) (lf 878297596123529256) (lf 120958896808076) (lf 120958896808076)) (node (lf 139100905971885) (lf 6420241642551826022428) (lf 139100905971885) (lf 139100905971885)) (node (lf 70925010329681) (lf 1144046259633373248) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445881521099733975230) (lf 11006246948) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8412526040113757855876) (lf 131954483134528) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486466157489772093634) (lf 1080956280149180446) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8255299691) (lf 9396215820) (lf 8255299691) (lf 8255299691)) (node (lf 3227927) (lf 140752253354076) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1335429) (lf 3162411) (lf 1062970465587003472) (lf 1335429)) (node (lf 3825541129) (lf 1144030866671910996) (lf 3825541129) (lf 3825541129)) (node (lf 1695949) (lf 9298275992726942973982) (lf 1695949) (lf 1695949)) (node (lf 132507057873069) (lf 990890335318802468) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1206988891270258692) (lf 3318163) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 434227) (lf 1008898685172187176) (lf 434227) (lf 434227)) (node (lf 15101255893) (lf 8264979109117012951084) (lf 15101255893) (lf 15101255893)) (node (lf 1728691) (lf 6936714436824497684488) (lf 1728691) (lf 1728691))) (node (node (lf 32437673631771) (lf 136352529252472) (lf 32437673631771) (lf 32437673631771)) (node (lf 855787295844221082) (lf 6346382606463792283672) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709890928797) (lf 8265042163909842763828) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852675792889672658419804) (lf 8781541968785162420236) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 4362313753) (lf 1035935128222482476) (lf 4362313753) (lf 4362313753)) (node (lf 12953575611) (lf 1080962877084827676) (lf 12953575611) (lf 12953575611)) (node (lf 7315693667) (lf 9371981927318366765128) (lf 7315693667) (lf 7315693667)) (node (lf 141304359002305) (lf 9445723847825856102436) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 9463472261) (lf 3359031) (lf 9463472261) (lf 9463472261)) (node (lf 1342130966965354530) (lf 131956697751652) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 5436465223) (lf 8264979106917989695528) (lf 5436465223) (lf 5436465223)) (node (lf 8855504637150434525356) (lf 655411) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13892837521) (lf 3309935) (lf 13892837521) (lf 13892837521)) (node (lf 1098979476296319140) (lf 1008901983707070510) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16711950537) (lf 1080973873275011116) (lf 16711950537) (lf 16711950537)) (node (lf 16712114357) (lf 129751499767816) (lf 16712114357) (lf 16712114357))) (node (node (lf 1946378253) (lf 878288799225069596) (lf 1946378253) (lf 1946378253)) (node (lf 35738221977645) (lf 7084360455804573614104) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825498701903) (lf 1080973874214535226) (lf 69825498701903) (lf 69825498701903)) (node (lf 141304224522429) (lf 90170288537626) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1351717) (lf 878304193998700596) (lf 1351717) (lf 1351717)) (node (lf 4362543153) (lf 1080973872201269276) (lf 4362543153) (lf 4362543153)) (node (lf 7449927719) (lf 1117024664016584800) (lf 7449927719) (lf 7449927719)) (node (lf 9482770506747171700960) (lf 1062971565098647600) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 13355901063) (lf 3547567) (lf 13355901063) (lf 13355901063)) (node (lf 33538393350157) (lf 864774701003046936) (lf 33538393350157) (lf 33538393350157)) (node (lf 184724396580942) (lf 8265096200508301541416) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203907735727) (lf 15972884590) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3557007385) (lf 3219847) (lf 3557007385) (lf 3557007385)) (node (lf 2023591) (lf 131954281414720) (lf 2023591) (lf 2023591)) (node (lf 8255168603) (lf 9371954890327439704108) (lf 8255168603) (lf 8255168603)) (node (lf 2039929) (lf 6936669403027247153164) (lf 2039929) (lf 2039929))) (node (node (lf 6241361933) (lf 878297595452440606) (lf 6241361933) (lf 6241361933)) (node (lf 103916399665309) (lf 6420223628153316507676) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202699579551) (lf 9371846814931498893376) (lf 140202699579551) (lf 140202699579551)) (node (lf 115457138711704186634616894) (lf 891797393983979546) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 95119098552453) (lf 1008913531397734458) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630279) (lf 9371972895929856196636) (lf 1630279) (lf 1630279)) (node (lf 8121016361) (lf 1144052859924365436) (lf 8121016361) (lf 8121016361)) (node (lf 3326217) (lf 122059079008326) (lf 3326217) (lf 3326217)))) (node (node (node (lf 92919001325701) (lf 3342673) (lf 92919001325701) (lf 92919001325701)) (node (lf 1433647) (lf 1035913685866692636) (lf 1433647) (lf 1433647)) (node (lf 16443482325) (lf 1135039058768003112) (lf 16443482325) (lf 16443482325)) (node (lf 1007733) (lf 1112511168515915868) (lf 1007733) (lf 1007733))) (node (node (lf 14429659287) (lf 107212853870620) (lf 14429659287) (lf 14429659287)) (node (lf 16711622837) (lf 1035951069262037088) (lf 16711622837) (lf 16711622837)) (node (lf 68725718605853) (lf 1080980470479093806) (lf 68725718605853) (lf 68725718605853)) (node (lf 17114816747) (lf 999876089398820876) (lf 17114816747) (lf 17114816747))) (node (node (lf 6375596055) (lf 954870334661230632) (lf 6375596055) (lf 6375596055)) (node (lf 9298023808194401697964) (lf 7379472334386467536924) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 6510321745) (lf 1080980472223924296) (lf 6510321745) (lf 6510321745)) (node (lf 70927023841401) (lf 999889283538354212) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 11745435815) (lf 954873085252239432) (lf 11745435815) (lf 11745435815)) (node (lf 8486466157489704943750) (lf 7895981169550786134046) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 990868890009886732) (lf 16040960235) (lf 16040960235)) (node (lf 3277083) (lf 130857722298476) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 286725) (lf 3211553) (lf 1071965570347958342) (lf 286725)) (node (lf 15503581351) (lf 131954818703432) (lf 15503581351) (lf 15503581351)) (node (lf 5436416009) (lf 9371720695450234617886) (lf 5436416009) (lf 5436416009)) (node (lf 1126030764565946594) (lf 1062926485121556492) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 110512261243017) (lf 3408215) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040583343) (lf 963857191340261406) (lf 16040583343) (lf 16040583343)) (node (lf 12618104422856248672278) (lf 7084333445201925619756) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007251) (lf 1153043562411065438) (lf 2007251) (lf 2007251))) (node (node (lf 14429642887) (lf 107214464483380) (lf 14429642887) (lf 14429642887)) (node (lf 16711622825) (lf 131956697333860) (lf 16711622825) (lf 16711622825)) (node (lf 12839492374438441861204) (lf 7379535397975390371892) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9372081034554964132026) (lf 108861046964236) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 12819095707) (lf 131952670171176) (lf 12819095707) (lf 12819095707)) (node (lf 1564735) (lf 9150359765465805717532) (lf 1564735) (lf 1564735)) (node (lf 17248821471) (lf 1080987069293789256) (lf 17248821471) (lf 17248821471)) (node (lf 70927023611969) (lf 11006509092) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1335443) (lf 3178801) (lf 1153043558988234832) (lf 1335443)) (node (lf 101166412513444) (lf 1135024766928781398) (lf 101166412513444) (lf 101166412513444)) (node (lf 1794255) (lf 8264916056523206393896) (lf 1794255) (lf 1794255)) (node (lf 132507057823949) (lf 974896) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 112711552868493) (lf 3309929) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466515) (lf 837764098355052588) (lf 1466515) (lf 1466515)) (node (lf 16711950551) (lf 7379562415175108132908) (lf 16711950551) (lf 16711950551)) (node (lf 8121131093) (lf 891787497708060680) (lf 8121131093) (lf 8121131093))) (node (node (lf 102815008792731) (lf 878297595049787416) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548349) (lf 1080956279746527256) (lf 1548349) (lf 1548349)) (node (lf 139103053717661) (lf 9150593965840568942644) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224768237) (lf 1071933684510752780) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1297089471254331416) (lf 1144021519279570988) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 12819325087) (lf 9150422815860589019164) (lf 12819325087) (lf 12819325087)) (node (lf 130307497681061) (lf 9372062992111659581512) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304358904001) (lf 14898937904) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 2617319431) (lf 3391803) (lf 2617319431) (lf 2617319431)) (node (lf 3288702989) (lf 1117019164512288870) (lf 3288702989) (lf 3288702989)) (node (lf 7449862223) (lf 8265006128515753967656) (lf 7449862223) (lf 7449862223)) (node (lf 69826438291503) (lf 14765416540) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 113261375897734) (lf 3424627) (lf 113261375897734) (lf 113261375897734)) (node (lf 1564857) (lf 900818891184865332) (lf 1564857) (lf 1564857)) (node (lf 1008923978503880856) (lf 8265096202707324796972) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16443547829) (lf 8191246156226359771144) (lf 16443547829) (lf 16443547829))) (node (node (lf 6241361947) (lf 900827138327379996) (lf 6241361947) (lf 6241361947)) (node (lf 68723839311901) (lf 1080989265095852056) (lf 68723839311901) (lf 68723839311901)) (node (lf 105785658228184424664121374) (lf 8486511182484352008250) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445872513900345131228) (lf 84667764441114) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88253503491431971867082756) (lf 1008913530995081268) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115624304824) (lf 1080980469271134236) (lf 106115624304824) (lf 106115624304824)) (node (lf 127008828350631) (lf 9372081019704308629600) (lf 127008828350631) (lf 127008828350631)) (node (lf 9482761497348356702400) (lf 129754989428796) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 9740205143286557491204) (lf 3457353) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59926403915789) (lf 711654512695427100) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698586323) (lf 9150593959243499175976) (lf 14698586323) (lf 14698586323)) (node (lf 9372026984762366017742) (lf 135802974240838) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10182981046451145162756) (lf 3539325) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 3825639465) (lf 1026930675867746376) (lf 3825639465) (lf 3825639465)) (node (lf 14832853203) (lf 1117024660526923820) (lf 14832853203) (lf 14832853203)) (node (lf 1153058410315284664) (lf 8191048000041778364428) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121508719730843) (lf 963877533244899358) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557138605) (lf 8264898035527627112476) (lf 106115557138605) (lf 106115557138605)) (node (lf 9371954918371161129118) (lf 9298167925027583557696) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304358887615) (lf 9445624763136495632410) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 125906229502117) (lf 1144021520219095098) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 1144046257217454108) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8120770601) (lf 12013600776) (lf 8120770601) (lf 8120770601)) (node (lf 3293453) (lf 14898937936) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 548871) (lf 3326241) (lf 9445723866517553774662) (lf 548871)) (node (lf 3288670247) (lf 963886881576763476) (lf 3288670247) (lf 3288670247)) (node (lf 647235) (lf 8412616104405159706654) (lf 647235) (lf 647235)) (node (lf 68726792429613) (lf 12013748250) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7379454317793297612932) (lf 3178845) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 35737416622121) (lf 1144001176435408926) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430134423) (lf 7379508371979579588652) (lf 14430134423) (lf 14430134423)) (node (lf 2023635) (lf 630578719991365640) (lf 2023635) (lf 2023635))) (node (node (lf 1677910025) (lf 116561319952468) (lf 1677910025) (lf 1677910025)) (node (lf 4094124059) (lf 136355549151352) (lf 4094124059) (lf 4094124059)) (node (lf 12839492374438441811996) (lf 7896071253637961613364) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70926889558109) (lf 129751768203276) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 14966841503) (lf 1144021519011135528) (lf 14966841503) (lf 14966841503)) (node (lf 8523358271) (lf 7895990175650529263644) (lf 8523358271) (lf 8523358271)) (node (lf 6913040483) (lf 8486529204579442917448) (lf 6913040483) (lf 6913040483)) (node (lf 70926620958785) (lf 130852890460196) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1089541) (lf 3309873) (lf 9445732885811436437596) (lf 1089541)) (node (lf 3959808045) (lf 131956428505155) (lf 3959808045) (lf 3959808045)) (node (lf 1925339) (lf 9297933724652820332584) (lf 1925339) (lf 1925339)) (node (lf 132507057627309) (lf 12616958003) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 918820095555379332) (lf 3309933) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 93091568025198314593337380) (lf 963864887921655852) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711868569) (lf 9150449846254446313516) (lf 16711868569) (lf 16711868569)) (node (lf 8389566517) (lf 103363220307976) (lf 8389566517) (lf 8389566517))) (node (node (lf 837756402579759250) (lf 954870333587488792) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723839311931) (lf 8264916047727113371672) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298167940976811278492) (lf 8265006138411358617658) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 139105067180221) (lf 8781641047976964751372) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1335331) (lf 954870335063883822) (lf 1335331) (lf 1335331)) (node (lf 17114325151) (lf 8265006121918684200988) (lf 17114325151) (lf 17114325151)) (node (lf 134155788370084) (lf 9298185950421209350228) (lf 134155788370084) (lf 134155788370084)) (node (lf 141304224751809) (lf 108857020432432) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1122439) (lf 3195197) (lf 1122439) (lf 1122439)) (node (lf 7315234853) (lf 138554572824700) (lf 7315234853) (lf 7315234853)) (node (lf 16040845519) (lf 8265042157312772997160) (lf 16040845519) (lf 16040845519)) (node (lf 13503584176538181550126) (lf 14899634270) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 188435) (lf 3375481) (lf 188435) (lf 188435)) (node (lf 1564851) (lf 1008908580776837178) (lf 1564851) (lf 1564851)) (node (lf 1117015867118911640) (lf 9371900847131911159852) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 1040503) (lf 990866690986868744) (lf 1040503) (lf 1040503))) (node (node (lf 237581) (lf 1026927927893983260) (lf 237581) (lf 237581)) (node (lf 95507501207548606221221916) (lf 6346391615862070296604) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 140202833862871) (lf 9150611983537613340730) (lf 140202833862871) (lf 140202833862871)) (node (lf 9335178535360133824700) (lf 108861986488346) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 95119098552483) (lf 1116999922052169780) (lf 95119098552483) (lf 95119098552483)) (node (lf 140750441922744) (lf 9150593952646429409308) (lf 140750441922744) (lf 140750441922744)) (node (lf 1108012517094375590) (lf 9298276031209849946212) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3547567) (lf 8117459208518689669180) (lf 3547567) (lf 3547567)))) (node (node (node (lf 84122371432583) (lf 3293515) (lf 84122371432583) (lf 84122371432583)) (node (lf 130303739076749) (lf 810733704497758236) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569875) (lf 1080989266169593896) (lf 14698569875) (lf 14698569875)) (node (lf 9372026984762097385646) (lf 1071965574978715718) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 2080579607) (lf 3441023) (lf 2080579607) (lf 2080579607)) (node (lf 4362543129) (lf 1135017066924834888) (lf 4362543129) (lf 4362543129)) (node (lf 16846151899) (lf 9372062976718496792620) (lf 16846151899) (lf 16846151899)) (node (lf 8389615707) (lf 738667310071709708) (lf 8389615707) (lf 8389615707))) (node (node (lf 120958896808090) (lf 1116999920575774750) (lf 120958896808090) (lf 120958896808090)) (node (lf 139101174472877) (lf 9150341751067296202780) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332690051153) (lf 1080990367291850816) (lf 53332690051153) (lf 53332690051153)) (node (lf 140203773386943) (lf 1071941381092147226) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8412490009117514285188) (lf 1008913531800387648) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023060679) (lf 6346436652957855711262) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449976939) (lf 135798813491208) (lf 7449976939) (lf 7449976939)) (node (lf 3227925) (lf 122060555403356) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 9518817198302440767492) (lf 3309861) (lf 9445795924111591833670) (lf 9518817198302440767492)) (node (lf 31339370061833) (lf 131955624009812) (lf 31339370061833) (lf 31339370061833)) (node (lf 876611) (lf 9150611968144450551838) (lf 876611) (lf 876611)) (node (lf 1639378441399468076) (lf 1071955127940530202) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 147336437276676) (lf 3342685) (lf 147336437276676) (lf 147336437276676)) (node (lf 1369129474381430828) (lf 864783497096069160) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 122609976631495) (lf 7084387488397454164012) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056371) (lf 693629114774667272) (lf 2056371) (lf 2056371))) (node (node (lf 12416393353) (lf 126456924602470) (lf 12416393353) (lf 12416393353)) (node (lf 94905178124558541550665754) (lf 1144050654458658936) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766869) (lf 9150449850652492824628) (lf 139103053766869) (lf 139103053766869)) (node (lf 68727329366109) (lf 8117459182130410602508) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 4362330137) (lf 900827139401121836) (lf 4362330137) (lf 4362330137)) (node (lf 4228243487) (lf 6862999529118679597084) (lf 4228243487) (lf 4228243487)) (node (lf 15772442787) (lf 9371972920119112007752) (lf 15772442787) (lf 15772442787)) (node (lf 141304359002361) (lf 8707755005684329529380) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 106501) (lf 3424565) (lf 106501) (lf 106501)) (node (lf 1342104577880981538) (lf 1144037463741677664) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 15906480269) (lf 1080962877890134056) (lf 15906480269) (lf 15906480269)) (node (lf 139104127393965) (lf 13288128563) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10671497351) (lf 3244399) (lf 10671497351) (lf 10671497351)) (node (lf 846777897163571364) (lf 1116987275252531244) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16711852233) (lf 8265042159511796252716) (lf 16711852233) (lf 16711852233)) (node (lf 16980582645) (lf 9127460872) (lf 16980582645) (lf 16980582645))) (node (node (lf 981886983952621714) (lf 131954482806808) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 33539064438813) (lf 1080959578281459736) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332690001999) (lf 9371810782835944980538) (lf 53332690001999) (lf 53332690001999)) (node (lf 141304224719037) (lf 9445732841830971326476) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 11208532131) (lf 1116999921649516590) (lf 11208532131) (lf 11208532131)) (node (lf 4362575921) (lf 9371810766343270563868) (lf 4362575921) (lf 4362575921)) (node (lf 7449927779) (lf 1080987070233313366) (lf 7449927779) (lf 7449927779)) (node (lf 141303956250817) (lf 122052099571760) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1237127) (lf 3408193) (lf 1237127) (lf 1237127)) (node (lf 33538393350181) (lf 1144052856904466556) (lf 33538393350181) (lf 33538393350181)) (node (lf 1513262256791076936) (lf 9150485872852442087464) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 132507192058063) (lf 16577822828) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14161207443) (lf 3473785) (lf 14161207443) (lf 14161207443)) (node (lf 1564823) (lf 900825488254632000) (lf 1564823) (lf 1564823)) (node (lf 8255152219) (lf 1080987067414741036) (lf 8255152219) (lf 8255152219)) (node (lf 2089207) (lf 8191345235418162102280) (lf 2089207) (lf 2089207))) (node (node (lf 6241361933) (lf 1116999920441557020) (lf 6241361933) (lf 6241361933)) (node (lf 106115557187757) (lf 8412426952121298173980) (lf 106115557187757) (lf 106115557187757)) (node (lf 122610245099679) (lf 8265042170506912530496) (lf 122610245099679) (lf 122610245099679)) (node (lf 69826438225983) (lf 129752707727386) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 125905692565667) (lf 900827140340645946) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630403) (lf 1080989265364287516) (lf 1630403) (lf 1630403)) (node (lf 6913040457) (lf 1144046262183510118) (lf 6913040457) (lf 6913040457)) (node (lf 3227913) (lf 9445624781828193304636) (lf 3227913) (lf 3227913)))) (node (node (node (lf 84122371432581) (lf 3244369) (lf 84122371432581) (lf 84122371432581)) (node (lf 129753983254668) (lf 954848892573876252) (lf 129753983254668) (lf 129753983254668)) (node (lf 7852499029) (lf 1080990365681238056) (lf 7852499029) (lf 7852499029)) (node (lf 140753663541484) (lf 122057803939920) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10268893331) (lf 3277185) (lf 10268893331) (lf 10268893331)) (node (lf 12953526453) (lf 1144030863249358932) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956933029675162) (lf 8265042160611307880494) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599019) (lf 891789696731316236) (lf 16980599019) (lf 16980599019))) (node (node (lf 1302559) (lf 878300894658461736) (lf 1302559) (lf 1302559)) (node (lf 139100905971869) (lf 6641602571436743295004) (lf 139100905971869) (lf 139100905971869)) (node (lf 6510338129) (lf 9298276011418640646208) (lf 6510338129) (lf 6510338129)) (node (lf 9445881518900173848766) (lf 891802890870849572) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1368103) (lf 1116999922857476160) (lf 1368103) (lf 1368103)) (node (lf 7896134315035445444742) (lf 7084324430306089467934) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909419) (lf 16577036300) (lf 909419) (lf 909419)) (node (lf 3162395) (lf 129757271130206) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1597573) (lf 3195179) (lf 1071977664975962192) (lf 1597573)) (node (lf 89462576903014139050622984) (lf 1008923977362178134) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1679555) (lf 6862963506918730334248) (lf 1679555) (lf 1679555)) (node (lf 139104127639781) (lf 999897534573559844) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 86321394720901) (lf 3342687) (lf 86321394720901) (lf 86321394720901)) (node (lf 483379) (lf 131952670801960) (lf 483379) (lf 483379)) (node (lf 14430150857) (lf 1080966176693501996) (lf 14430150857) (lf 14430150857)) (node (lf 9224480056518695862450) (lf 90169080578056) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10404224882845128286226) (lf 138551552508028) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1126004373065261234) (lf 7084252369413516525592) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 139103322218701) (lf 9298059832039456702516) (lf 139103322218701) (lf 139103322218701)) (node (lf 114852675792889672658419772) (lf 9445624755439914237964) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6509797401) (lf 131952938606636) (lf 6509797401) (lf 6509797401)) (node (lf 12953575599) (lf 9297969746852769595420) (lf 12953575599) (lf 12953575599)) (node (lf 7852630117) (lf 1117024662405972040) (lf 7852630117) (lf 7852630117)) (node (lf 141304358969585) (lf 12616958000) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 11074084997) (lf 3408183) (lf 11074084997) (lf 11074084997)) (node (lf 1342130966965370914) (lf 1117018065000661092) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 6376005711) (lf 8412553059507934543912) (lf 6376005711) (lf 6376005711)) (node (lf 9298240007368015970476) (lf 1466448) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 95668115996806) (lf 3342703) (lf 95668115996806) (lf 95668115996806)) (node (lf 1098981675319574692) (lf 131953073455150) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101141145) (lf 9150485875051465343020) (lf 15101141145) (lf 15101141145)) (node (lf 16980549861) (lf 130851011411976) (lf 16980549861) (lf 16980549861))) (node (node (lf 4093878299) (lf 878294296783290396) (lf 4093878299) (lf 4093878299)) (node (lf 35738221977629) (lf 7822284261949826400280) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825498701855) (lf 9150485882748046737466) (lf 69825498701855) (lf 69825498701855)) (node (lf 139104664527069) (lf 738675006653104154) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 29140078370853) (lf 878307492533633076) (lf 29140078370853) (lf 29140078370853)) (node (lf 8657575985) (lf 9150485866255372320796) (lf 8657575985) (lf 8657575985)) (node (lf 6912794663) (lf 1135039062526099552) (lf 6912794663) (lf 6912794663)) (node (lf 9482770506747171700928) (lf 108864268189756) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 13356032135) (lf 3162439) (lf 13356032135) (lf 13356032135)) (node (lf 59927477755949) (lf 900803498022076440) (lf 59927477755949) (lf 59927477755949)) (node (lf 184724396580936) (lf 1080980470076440616) (lf 184724396580936) (lf 184724396580936)) (node (lf 140203773485287) (lf 16577839214) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 5704491033) (lf 3375485) (lf 5704491033) (lf 5704491033)) (node (lf 2023575) (lf 1116998270368809024) (lf 2023575) (lf 2023575)) (node (lf 6376087579) (lf 8486529189186280128556) (lf 6376087579) (lf 6376087579)) (node (lf 13872528070710259515448) (lf 84671790792716) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6241624093) (lf 878300893987373086) (lf 6241624093) (lf 6241624093)) (node (lf 139100906021045) (lf 6862945485923151052828) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202699514015) (lf 8412724209487914467392) (lf 140202699514015) (lf 140202699514015)) (node (lf 141304358985967) (lf 8117459189826991996954) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 125905692598437) (lf 1035935129162006586) (lf 125905692598437) (lf 125905692598437)) (node (lf 56630687899719) (lf 1080990364875931676) (lf 56630687899719) (lf 56630687899719)) (node (lf 6912811049) (lf 9372081032898448162936) (lf 6912811049) (lf 6912811049)) (node (lf 3178765) (lf 129755660517446) (lf 3178765) (lf 3178765)))) (node (node (node (lf 110511187370117) (lf 3375445) (lf 110511187370117) (lf 110511187370117)) (node (lf 3288719399) (lf 131951865495580) (lf 3288719399) (lf 3288719399)) (node (lf 134155184283858) (lf 1144046258022760488) (lf 134155184283858) (lf 134155184283858)) (node (lf 111830139851395718072385586) (lf 1112518865097424988) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10671546515) (lf 107212988088350) (lf 10671546515) (lf 10671546515)) (node (lf 12953526441) (lf 131956428898400) (lf 12953526441) (lf 12953526441)) (node (lf 68725987057749) (lf 1080987067548958766) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114816731) (lf 1062926485121531916) (lf 17114816731) (lf 17114816731))) (node (node (lf 6375858207) (lf 963877533915988008) (lf 6375858207) (lf 6375858207)) (node (lf 9298023808194401697948) (lf 7822194192156302082076) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8657838173) (lf 9298113886230101524552) (lf 8657838173) (lf 8657838173)) (node (lf 70927023841377) (lf 1062939679261065252) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 11342766215) (lf 963880284506996808) (lf 11342766215) (lf 11342766215)) (node (lf 1646665) (lf 8264916051025648255006) (lf 1646665) (lf 1646665)) (node (lf 15906726115) (lf 990890333708189708) (lf 15906726115) (lf 15906726115)) (node (lf 3293467) (lf 140753327095916) (lf 3293467) (lf 3293467)))))) (node (node (node (node (node (lf 548869) (lf 3244321) (lf 1153030364848586822) (lf 548869)) (node (lf 15503515783) (lf 1117002671837872200) (lf 15503515783) (lf 15503515783)) (node (lf 1477224663142154248) (lf 7084360459103108497438) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1941613) (lf 1062926485860220940) (lf 1941613) (lf 1941613))) (node (node (lf 6198790635083801870468) (lf 3424599) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130854635823270) (lf 1008893187614048286) (lf 130854635823270) (lf 130854635823270)) (node (lf 12618104419007622332438) (lf 1080959579623637036) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007219) (lf 1153052358504087662) (lf 2007219) (lf 2007219))) (node (node (lf 7895918115861830975622) (lf 107214867136570) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622809) (lf 1135032460087623780) (lf 16711622809) (lf 16711622809)) (node (lf 12839366271999406669852) (lf 8264979113515059462196) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2072701) (lf 9395896332) (lf 2072701) (lf 2072701))) (node (node (lf 14966579355) (lf 131954482937896) (lf 14966579355) (lf 14966579355)) (node (lf 4362592315) (lf 9297933718055750565916) (lf 4362592315) (lf 4362592315)) (node (lf 17248821469) (lf 9150593976835685220424) (lf 17248821469) (lf 17248821469)) (node (lf 70926889590881) (lf 120957285662756) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1597587) (lf 3211569) (lf 1071986461069115472) (lf 1597587)) (node (lf 92919873962120) (lf 1144031966183538774) (lf 92919873962120) (lf 92919873962120)) (node (lf 1925327) (lf 8412490009113151242280) (lf 1925327) (lf 1925327)) (node (lf 132507057823917) (lf 2023472) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 95118293049477) (lf 3178861) (lf 95118293049477) (lf 95118293049477)) (node (lf 1482805) (lf 864785696119324716) (lf 1482805) (lf 1482805)) (node (lf 15101255833) (lf 7822284272944942678060) (lf 15101255833) (lf 15101255833)) (node (lf 8121131061) (lf 74772159791112) (lf 8121131061) (lf 8121131061))) (node (node (lf 120407194837147) (lf 878300893584719896) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738222026805) (lf 6420241640352802766872) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298167940976811344076) (lf 9298167918430513791028) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304224768221) (lf 1152998479011381260) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 1297089473536049180) (lf 878300895061114926) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 17114325179) (lf 9297996768450533867548) (lf 17114325179) (lf 17114325179)) (node (lf 134706081079461) (lf 9372081006510169096264) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304358772929) (lf 15838576688) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 4764803079) (lf 3440955) (lf 4764803079) (lf 4764803079)) (node (lf 7315267629) (lf 1135033563021803622) (lf 7315267629) (lf 7315267629)) (node (lf 14966972615) (lf 1080969474959999016) (lf 14966972615) (lf 14966972615)) (node (lf 13503584176538450182222) (lf 14764925020) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 9731940489) (lf 3473779) (lf 9731940489) (lf 9731940489)) (node (lf 1515687) (lf 131953476108340) (lf 1515687) (lf 1515687)) (node (lf 1117015867253227672) (lf 1080980470344876076) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16443416757) (lf 8707754990291166740488) (lf 16443416757) (lf 16443416757))) (node (node (lf 33537051025421) (lf 954870333855924252) (lf 33537051025421) (lf 33537051025421)) (node (lf 33538661785629) (lf 1080990364607496216) (lf 33538661785629) (lf 33538661785629)) (node (lf 105785658228184424395685918) (lf 1080987068354265146) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9445872513900345131196) (lf 103364428267546) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88255274414894044227608610) (lf 1026927929504596020) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1153027620231151800) (lf 1080981568782778396) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131407143297191) (lf 1080990369707769956) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162371) (lf 130854501072956) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740205152082650513412) (lf 3162443) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 59927477723149) (lf 756690508969213980) (lf 59927477723149) (lf 59927477723149)) (node (lf 14295916691) (lf 9298167911833444024360) (lf 14295916691) (lf 14295916691)) (node (lf 9372026984762366017710) (lf 990900781685899334) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10182981059645553180690) (lf 3359103) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 3825639449) (lf 1035937875122503752) (lf 3825639449) (lf 3825639449)) (node (lf 16846135515) (lf 1135039059036438572) (lf 16846135515) (lf 16846135515)) (node (lf 2056315) (lf 9445426597056309575692) (lf 2056315) (lf 2056315))) (node (node (lf 121508719730829) (lf 1008913529518686238) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557138589) (lf 8412471988117571960860) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371954918370892693662) (lf 9371954901322555981888) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304358756543) (lf 990876586591518746) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 125906229436549) (lf 900827140743299136) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821732469624815622) (lf 9298275991627431346204) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1621351947657871400) (lf 9127780360) (lf 1621351947657871400) (lf 1621351947657871400)) (node (lf 3326221) (lf 15838576720) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 286739) (lf 3195173) (lf 8707863110767084290118) (lf 286739)) (node (lf 26940786647049) (lf 1008922877850550356) (lf 26940786647049) (lf 26940786647049)) (node (lf 745551) (lf 1080973872335487006) (lf 745551) (lf 745551)) (node (lf 1639378441399517284) (lf 1112497969947000858) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 7379454317793767399558) (lf 3195229) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 35737416605737) (lf 774711504548495400) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967038151) (lf 8264952087519248678956) (lf 14967038151) (lf 14967038151)) (node (lf 2023603) (lf 8117197971152999383048) (lf 2023603) (lf 2023603))) (node (node (lf 204809) (lf 117660831580246) (lf 204809) (lf 204809)) (node (lf 8254890043) (lf 138554572406908) (lf 8254890043) (lf 8254890043)) (node (lf 123709890978005) (lf 8265006135112823734324) (lf 123709890978005) (lf 123709890978005)) (node (lf 70926889492573) (lf 130851279847436) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 999903581552459926) (lf 878300894926897196) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228341807) (lf 1080959578549895196) (lf 4228341807) (lf 4228341807)) (node (lf 15504023779) (lf 1080989268317077576) (lf 15504023779) (lf 15504023779)) (node (lf 14167680482238421467232) (lf 140748495257636) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 872488965) (lf 3326257) (lf 9445804944504986124382) (lf 872488965)) (node (lf 7181033517) (lf 131956429316192) (lf 7181033517) (lf 7181033517)) (node (lf 1053962173398220994) (lf 9371720700947792756776) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 139104127590605) (lf 12617932860) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918828891648401540) (lf 3342701) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103916265447589) (lf 1008900884195442732) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101239497) (lf 9298023798844391161900) (lf 15101239497) (lf 15101239497)) (node (lf 7852564565) (lf 7305757404690416893960) (lf 7852564565) (lf 7852564565))) (node (node (lf 981871590655615122) (lf 1008913529116033048) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33539064504365) (lf 1080958478769815576) (lf 33539064504365) (lf 33539064504365)) (node (lf 9298154428528259072156) (lf 1080969476167958586) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 139105067049149) (lf 9445723834631716569100) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 303139) (lf 1008913530592428078) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 1080969474154692636) (lf 1581121) (lf 1581121)) (node (lf 1099008066820260004) (lf 1080990368634028116) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141304224686305) (lf 990900775847247920) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 10134560903) (lf 3277117) (lf 10134560903) (lf 10134560903)) (node (lf 4094009357) (lf 139654084452478) (lf 4094009357) (lf 4094009357)) (node (lf 1827023) (lf 8412616109902717845544) (lf 1827023) (lf 1827023)) (node (lf 140203907735787) (lf 14899142750) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 221203) (lf 3408249) (lf 221203) (lf 221203)) (node (lf 1466535) (lf 131953878761530) (lf 1466535) (lf 1466535)) (node (lf 1794139) (lf 8265105209906579554348) (lf 1794139) (lf 1794139)) (node (lf 974951) (lf 999873890375827464) (lf 974951) (lf 974951))) (node (node (lf 499741) (lf 1035935127148740636) (lf 499741) (lf 499741)) (node (lf 95509714830349899919622172) (lf 7379409283991684235292) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 123710025097375) (lf 1080990366889197626) (lf 123710025097375) (lf 123710025097375)) (node (lf 9445872510601273245884) (lf 10335420442) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 99517145063587) (lf 1135014320561684532) (lf 99517145063587) (lf 99517145063587)) (node (lf 140750441906360) (lf 9298167905236374257692) (lf 140750441906360) (lf 140750441906360)) (node (lf 1108016365720617126) (lf 9372063007504822370404) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3383707) (lf 8191246184813662093372) (lf 3383707) (lf 3383707)))) (node (node (node (lf 92918464454791) (lf 3342667) (lf 92918464454791) (lf 92918464454791)) (node (lf 130304812884109) (lf 837755302262030364) (lf 130304812884109) (lf 130304812884109)) (node (lf 8043744303020015894674) (lf 9150611973642008690728) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372022478413690945710) (lf 1153030368271532102) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5838675991) (lf 3506559) (lf 5838675991) (lf 5838675991)) (node (lf 8120705081) (lf 1144024266179592264) (lf 8120705081) (lf 8120705081)) (node (lf 14967070875) (lf 9372080991117006307372) (lf 14967070875) (lf 14967070875)) (node (lf 8389615675) (lf 8117306059743079727116) (lf 8389615675) (lf 8389615675))) (node (node (lf 990895282651873420) (lf 1144021518340046878) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139101174472861) (lf 9297915703657241051164) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010329693) (lf 1117024661869101120) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445881521099734106334) (lf 1153006175592775706) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8412526037914533249156) (lf 1026927930309902400) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127007083520135) (lf 7379454321087469649950) (lf 127007083520135) (lf 127007083520135)) (node (lf 8255283307) (lf 9395658764) (lf 8255283307) (lf 8255283307)) (node (lf 3277077) (lf 129757136912476) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1106053) (lf 3326245) (lf 9445804931310846591046) (lf 1106053)) (node (lf 3825606697) (lf 1117009268907638868) (lf 3825606697) (lf 3825606697)) (node (lf 876635) (lf 1117024659587399710) (lf 876635) (lf 876635)) (node (lf 132507057873125) (lf 12013830180) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 147337511018500) (lf 3162463) (lf 147337511018500) (lf 147337511018500)) (node (lf 1369129474381430824) (lf 900812294115098664) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 118211661586583) (lf 7379535393577343860780) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859795) (lf 8191047997842755108872) (lf 1859795) (lf 1859795))) (node (node (lf 101165338640520) (lf 16107307075) (lf 101165338640520) (lf 101165338640520)) (node (lf 138001528627387) (lf 1144052853481914492) (lf 138001528627387) (lf 138001528627387)) (node (lf 139103053766813) (lf 9298023803242437673012) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727329366077) (lf 8191246158425383026700) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6509813785) (lf 1008913530458210348) (lf 6509813785) (lf 6509813785)) (node (lf 8523341871) (lf 7084360458003596869660) (lf 8523341871) (lf 8523341871)) (node (lf 8634112179769926238370) (lf 1080990367828721736) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304359002353) (lf 999889283538616356) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 2483134469) (lf 3506485) (lf 2483134469) (lf 2483134469)) (node (lf 1342130966160048162) (lf 1035953271707844708) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 129757137707148) (lf 7084387486198430908456) (lf 129757137707148) (lf 129757137707148)) (node (lf 9298240007368016167116) (lf 13289021510) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11745239175) (lf 3260783) (lf 11745239175) (lf 11745239175)) (node (lf 9002857885867424759972) (lf 1135001673762045996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295834777) (lf 8412616112101741101100) (lf 14295834777) (lf 14295834777)) (node (lf 16712114405) (lf 120955406614536) (lf 16712114405) (lf 16712114405))) (node (node (lf 1286173) (lf 1116999920173121560) (lf 1286173) (lf 1286173)) (node (lf 68723570860077) (lf 9150368770466037219352) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701911) (lf 8265042167208377647162) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224653533) (lf 9445804899425009385484) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15235063971) (lf 1135014320159031342) (lf 15235063971) (lf 15235063971)) (node (lf 70922862567473) (lf 8412616103305648078876) (lf 70922862567473) (lf 70922862567473)) (node (lf 6913024071) (lf 9150612004428334268512) (lf 6913024071) (lf 6913024071)) (node (lf 141303956119745) (lf 999920069864292400) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1368199) (lf 3440961) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 702645114417414168) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513262256791076936) (lf 9298059825442386935848) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 132507192058031) (lf 15972810803) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161240211) (lf 3539321) (lf 14161240211) (lf 14161240211)) (node (lf 2023615) (lf 1008911879311720512) (lf 2023615) (lf 2023615)) (node (lf 6241869851) (lf 9150593961442522431532) (lf 6241869851) (lf 6241869851)) (node (lf 2023655) (lf 9445723832432693313544) (lf 2023655) (lf 2023655))) (node (node (lf 6241624093) (lf 1135014318951071772) (lf 6241624093) (lf 6241624093)) (node (lf 106115557187741) (lf 9150296715071022415900) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202699612319) (lf 1080973874617188416) (lf 140202699612319) (lf 140202699612319)) (node (lf 115457138711704186634747998) (lf 130852219371546) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 125906229436579) (lf 954870335869190202) (lf 125906229436579) (lf 125906229436579)) (node (lf 1728707) (lf 9150611967044938924060) (lf 1728707) (lf 1728707)) (node (lf 6913040425) (lf 1135043461646352504) (lf 6913040425) (lf 6913040425)) (node (lf 3260681) (lf 13288210502) (lf 3260681) (lf 3260681)))) (node (node (node (lf 92918464454789) (lf 3260753) (lf 92918464454789) (lf 92918464454789)) (node (lf 129754989961356) (lf 1008892088102420508) (lf 129754989961356) (lf 129754989961356)) (node (lf 1531287651155091538) (lf 9150620980841263448104) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 17181843694) (lf 135804584968272) (lf 17181843694) (lf 17181843694))) (node (node (lf 10671562903) (lf 3309953) (lf 10671562903) (lf 10671562903)) (node (lf 12416622761) (lf 1008923973939626070) (lf 12416622761) (lf 12416622761)) (node (lf 1810525) (lf 1080973873409228846) (lf 1810525) (lf 1810525)) (node (lf 16980599003) (lf 76971183046668) (lf 16980599003) (lf 16980599003))) (node (node (lf 2080595991) (lf 878307491728326696) (lf 2080595991) (lf 2080595991)) (node (lf 139100905906333) (lf 6862963500321660567580) (lf 139100905906333) (lf 139100905906333)) (node (lf 8657838175) (lf 9372062987713613070400) (lf 8657838175) (lf 8657838175)) (node (lf 9408965512754617893054) (lf 90165322580004) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3154452519) (lf 1135014321366990912) (lf 3154452519) (lf 3154452519)) (node (lf 8486430125394151096454) (lf 7379472335485979164702) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 876643) (lf 1112497969007476748) (lf 876643) (lf 876643)) (node (lf 3195163) (lf 130856782774366) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1204359) (lf 3244331) (lf 1153042459476590672) (lf 1204359)) (node (lf 92919941079177) (lf 1026938375871692886) (lf 92919941079177) (lf 92919941079177)) (node (lf 1794253) (lf 7084324435803647606824) (lf 1794253) (lf 1794253)) (node (lf 130307900350637) (lf 1153019921904435236) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 95117487743109) (lf 3514795) (lf 95117487743109) (lf 95117487743109)) (node (lf 1482931) (lf 1134999474738790440) (lf 1482931) (lf 1482931)) (node (lf 16711868629) (lf 9150422824656682041388) (lf 16711868629) (lf 16711868629)) (node (lf 2007157) (lf 738665111048454152) (lf 2007157) (lf 2007157))) (node (node (lf 10404368998033204142098) (lf 139651064135806) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 9224227824150620029082) (lf 8264843990133075312664) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890863261) (lf 9371846808334429126708) (lf 123709890863261) (lf 123709890863261)) (node (lf 114852675792889672658288700) (lf 990868890010124300) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6510092317) (lf 131954482970668) (lf 6510092317) (lf 6510092317)) (node (lf 12953575583) (lf 7084387479601361141788) (lf 12953575583) (lf 12953575583)) (node (lf 7315693605) (lf 1135039060915486792) (lf 7315693605) (lf 7315693605)) (node (lf 141304358969569) (lf 13288128560) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 11074117765) (lf 3424567) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 1135032463510175844) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 1080966176425066536) (lf 7449747535) (lf 7449747535)) (node (lf 9298226494919463764140) (lf 974928) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 113260302041222) (lf 3482023) (lf 113260302041222) (lf 113260302041222)) (node (lf 516119) (lf 1135002773273673774) (lf 516119) (lf 516119)) (node (lf 16711950489) (lf 9298059827641410191404) (lf 16711950489) (lf 16711950489)) (node (lf 16980549845) (lf 140746616209416) (lf 16980549845) (lf 16980549845))) (node (node (lf 6241361947) (lf 878300893853155356) (lf 6241361947) (lf 6241361947)) (node (lf 68723839311925) (lf 1080973871932833816) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825364418591) (lf 9298059835337991585850) (lf 69825364418591) (lf 69825364418591)) (node (lf 139104664527037) (lf 8117306067439661121562) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 55528357437477) (lf 900827139937992756) (lf 55528357437477) (lf 55528357437477)) (node (lf 96718788228421268288241712) (lf 9298059818845317169180) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 108203214782563297027211302) (lf 1144046261780856928) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 9482770506747171569856) (lf 12617121852) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1122313) (lf 3211591) (lf 1122313) (lf 1122313)) (node (lf 59926672416781) (lf 954846693550620696) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728595) (lf 9298113868637915480104) (lf 1728595) (lf 1728595)) (node (lf 131407411994799) (lf 17181335680) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5704687641) (lf 3391869) (lf 5704687641) (lf 5704687641)) (node (lf 9076653869361316282518) (lf 1135012668878323776) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6107586587) (lf 9150611975841031946284) (lf 6107586587) (lf 6107586587)) (node (lf 17249018101) (lf 7305604284502109274124) (lf 17249018101) (lf 17249018101))) (node (node (lf 51131384569869) (lf 878307491057238046) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916399599773) (lf 7084306414808068325404) (lf 103916399599773) (lf 103916399599773)) (node (lf 9371954918371161194702) (lf 8486511185782886891584) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304358985951) (lf 8191246166121964421146) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 125906229469349) (lf 131954483085370) (lf 125906229469349) (lf 125906229469349)) (node (lf 56630687883271) (lf 9150620974244193681436) (lf 56630687883271) (lf 56630687883271)) (node (lf 8121000009) (lf 806234502379896840) (lf 8121000009) (lf 8121000009)) (node (lf 3195149) (lf 130855172161606) (lf 3195149) (lf 3195149)))) (node (node (node (lf 92919001391241) (lf 3424597) (lf 92919001391241) (lf 92919001391241)) (node (lf 4228259887) (lf 1116978479159509020) (lf 4228259887) (lf 4228259887)) (node (lf 1761367) (lf 9298275998224501112872) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 1071977669606621276) (lf 2023669) (lf 2023669))) (node (node (lf 14429642899) (lf 107213659177000) (lf 14429642899) (lf 14429642899)) (node (lf 12953526425) (lf 1117015862554853472) (lf 12953526425) (lf 12953526425)) (node (lf 53332555767837) (lf 1117024660661141550) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114816699) (lf 103363488743436) (lf 17114816699) (lf 17114816699))) (node (node (lf 10551960982613777399830) (lf 1008913530189774888) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9298023808194401632412) (lf 8264916049926136627228) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8657838161) (lf 9371900862525073948744) (lf 8657838161) (lf 8657838161)) (node (lf 70927023841345) (lf 103365099356196) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 15503532199) (lf 1008916280780783688) (lf 15503532199) (lf 15503532199)) (node (lf 5436416071) (lf 8412490003615593103390) (lf 5436416071) (lf 5436416071)) (node (lf 16846266603) (lf 990868891822161932) (lf 16846266603) (lf 16846266603)) (node (lf 3326235) (lf 990900775847329862) (lf 3326235) (lf 3326235)))))))
set_option maxRecDepth 524288 in
private def p37742 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x450e20f841b22831b6436a855ea27f0b3c34c85caa05b15fc81643f78afe0fda89ec14121d90fde2bd913907ee10f4207856b083e106c7f98ff908663c44247856102ea061c8948f58a2770a9c0f7513987ee10ec2bf8fe0a22300bc03343f7a2220fdc21d843f081e15ac20f841b1fbe1d8c2b28175030e3d342bd8fd908663c14894c13b2252442a3fdc8b90ff544de7828fdd04ce44d604c87dd226723643fa912b861a0482888d12b07ee10fc2b5841f083644442198f0f0ec644c6247855ea2230fdc247911107ed44be3b18564a2570fdc21f840f0ad644aa394c7290e6a1a72896c211210944ae20f841d0836123c2b0855f02ea1d8c02c81872126102475e8f57005e04ec04a91298fba23643fa90eca24f081414350eb914e22b446c889b0fea1f948755125a226025a891c71904ce057c88dc61320a6026288cc6130ace224a88bc41d222b0a94151802aa227414c30950838ce608646294d5784be2292607c0c10cae2ba2452c02f0432420a1fbd113087610f4229843f1fee3f6c88b843307ee3c2c20d8059018a02fc88c8ff51e163e9412f80c90812303c65d8199032609dc6ab836b17750fde21e911708663c2c21d8fdb00b210fc7fb91131fea114c208841d083605d488a80c122363e9412f80c908120fd41fb85b30ca62294890c14d013122962198f0b04be15ac3f287df1136236c456882d114a201430986110e0e167c7c4803d223e05340d183af0f7e1b6c25685e90416023288fc109034202341058298a237106c21e843b1fb6016488a80c1222e10fc7fb84210cd219ac2e085c70eba1d9402c8e4d1ca215ac88d841d08360fd424584930d3a0b7c39986df08f61f1417f84cca23710cc20480c8a22b10f488b84331e1610ec7ed843f1fee114c05c9119222a2ba288cc0590836195c8459115a23e102475c5113887a10c488a91212236114c2b58421083e106c88991190ce21d8c5748565017219aa890c4310af615fc7f9511b886210f488d9114a23f00bc13d8fa504320914841511d913620b288dc4310876108420d9113223219c43b1866507da15ec7ec5119887610fc2478fdea22f10f488ac57b1fd9444e2189111887e15ac20f841b0abe1d8c2bd8ff0a21f0064886c4350165442e01a814d012944262bd845ca20f00d404d90530c21159e44d88ac8ac7159c2128562a20b109c2168560a2071964327842ea16f1b541d390b68ee71b543b95101860a08a215cc29f05f20ae218dc2a1063521be4378418a1ff115c87ec7e710a621ea18dc3a50635433646587d491cf433447350fb91b622a287cc6b90dc943de1d087a5079943d62538568a1e70b1c1e64315853a046c18a50f1853a0c52474c8e911cd43be16a83cca1db033c08f50eb812a000c08f50e9823e41543ee50e788b6439644b88d910e120d64698834908723a442150e383fe1732859c6d3216543862478560a1bf11e434e50dd8d7a188c3a250db8da60c1485950d9875619a286bc2d3058a08a286ac2fd21a70e841e346e58da60c14372508d8da61b92441d0cd110520e636082ba90030b0484688008f9b1f3441c476f8daa1bcc3b750d1829a04e40a88ee2a19f0a7c1b482f50d820ae285cc6d72171433647488cca19718ac3a5485790ae234646988d0a1931af43a442bd853e0af246ac6f30e8d206640c88bf11a9431e14f82f50571431646d8804a1871af431185a90d221d12860c6c10e9121663e68858a17f163c2d450bd853e0ae285dc6d30d6e42e416386e491831b4c35d82fb0dc91f3e3e788c10cf942e62c785cc90ab2154419c8e1106542de37f877290771f3c41d82c0a16b081432b85cea1671ad437250b18de61a72857c6c5057542b608382dea08f0a8482350ab85421b5437f869c856f0a7c15b42bb853e0aea854cfa70e1e3e8a853c24b049a3bf2823c6ff208d3df67be82531dd1429612985f10c25428e4748882a1431bcc3b8509f836a082284ec8b90fdd1d3e274812e856b0a7c15a474b8e9e1a043a5509b85421be41904c4b85420c6a2d8c6bf0e9916ae36b82030b26172a1e7c5ab0d0616c21e5c3cf058a0f2a624cc4b188a1e046244d6f9ade375c3bf8dd8a1331b0c2d4509799521e0c66d5095860608a2849c48f07e91f2e3e588a4a12309b421a803f015d423e16983c6a11b234c41f508b87aa0fda844c2a501fa4122115c1ff0b9d089e11382c70455421e102858f0b95421601b82572107025c840c29320ff1f7c46d8826a0fb02fc060808b0112040c1d48303209141ee2019066a0f3236440d50778132142483ac7e320e722e444850718066084c03348218f962082837c5fb085d205644d8814a0db13ac34e506b91b62072834c4ef085d414601b9051012d419e0238066a0cb17d41408236a0c70c0c112506185fe0f3282fc8e11185217646c885ca0bb17c4308505b855a0b0441888e91075416608781a4a0af206c46c87dc8f330eb43798798a0ab23643fa5053915a226c3f2505183921f84408c8cb1021413e2cf8610a09b13f4355871ea097118424247998daa15443cc8772a0931b5c0ff82dea08f0e9c1915045874e1bfc18f504388a20312820c1d103c200aa81fc2050ba140f66e885d718f140ee2ea8d9ca07307fc2e55037893203ec2665035814205ca819c05b07f540c61718327077d076e0e681db0055) (ReplayFast.packedGroup 6 0x456403087070872138c78d90031e261c4483b83b5200e1f942c1889b0a5a20b414a827b233e10e4064804d232d3c6e89b9159087210fc0a791391e32404c1da90770fbe236c402914501923c6c8d0857f234705d40d35145a2b23c640308707009a451289cd13700c21c448d18f1b829e10fc271915900c21c1c21c8f1b076a41dc3f287df1136236c4168805052a09ec89c80c2a3470184388843f226e45643838439019201348a28f1b89c63c7478d858322d646542965145876a053c271843920ee1f943ef889b11b620b4402829504f6031489cc175030e069c0b49144a26f466c89b91590872103c0a791391e2602641da87e5113620b414a827b018605d40c391291eb544e60a78061083e1c1c89c8a7d08720ed453883cb0f721e942958a770abe114c24e8a72a273147c8ac827722722aba8d0d16b079609dc553519fa32a030a89bd19b226e3f5a8cec295034e464613d8175018944de21f814f23223f7c89b814f22b210e48b583b5079609dc5bc5191a322466e7eb9199887a3f6a8cbc0c5232b061c0b45191826e03248ac91911fbe147c09b804d232a44de0ba81871e9a103c89b5195883e456421c916b0aca03141da83cb2327196c13b8caaa32310fc7898099076a1f9444d882d231f0a0414a518d848e184a8c5d0ed1eb94626013842ea30b1db42b2517f8ec619aa8bec6f9063944ce217911b87b21a72426c8db10993f4e17f83c490370d3c40d88d910953f462b785089f9709dc559406180c23f2c0a780611fa2446c7e98175076a461420890012006184c45488ab2266236c45c8f5b100a213c0d181a7069e15c41858fff0866058c2748133003202b4087918a9fa70ed40308fd1230a45f421c84112006184c45488ab1fa6236c45c8f5b104e213c14a829906a20d3c13d820b041e0a9c18580c3018a3e4400f8017004204b405081e8a237018488d8fcaa2bf04f47ad511b829e01847e58fd100c210448c2911b02ea061c1da915f231245fc7b0515f80c24614208913322bd462e0638ec0a23701848c283b52235461612e9002a237018421c84112236457c45488ab11b622e4413884f052a0d3c13d830b018a007c7ad84ef026945f621c916d1d81446e2088fd322bd3f467e8814f029a3c027e8c41122fa3f44780825f223545f60308f1322b2018420880990fca226c456915f8c26400a8acc25d04b63c627e9c8ab1172213c7e7c30d069d3d2642987e680c301840ba9169087a3f4c7e78fd1030e45647a450eb881e04ec87551598822184c45388d90fea04e4876c40f21d93f4e8b4843d08723f4c8ac83b5115222b446d889b104e1f9414a827b22be3b1402680c1018e41dc78b515f9fa610f48ac83b522d245f27e9cfd322bd202645c8808a2bf45a40308175030e0ed48af9189027a46128c4c43908223d847498613009a031c45480c111b609ec8c3c827052946161da8439082244cc3098ec7009a031c060917984f645e414a91839036460646c8824a2bf01840ba916922be054c09e8edea2bf10448af8edf22363d828afc411081e44cc30991291e3144ce2079133114d3f5646d888e9fa701840c3916902ea104420791830c263d841da813d22ca209c46d87f721d9057e1da916480c310fc8b4815f087a10e420880611f9e3f547e88fd30c2645ac4558fcd11722244207857b202b05442844061887e45a40af843d08721044207915f22da018476391710c2646047614061a2d210f41da806122fa4562030d015082245a41da80612306184a030d00b0af601828c1c3b522f901868b48061201546062bd8157229722ac8398508a02b0ed421f916902be457c21c84110866138c8c09017202a0f2c30988a911b6209c14a827b018a007c011842f0c06452c737876d22060c746978135061a3d928c0c439076a10448b78763202645fe309917d9152236c4139164a2f716142b25179882209ec1868238a2bf10e41da915f11b6209c14a827b22ef030c8bac0c522e70134064515f882222a4309915ea2e33b147648ecb22d7138c3b1916aa2df138c8b5c5830ac945a612182471fa1458e35f874682bf458c208815f0c2622ac45c88911152236c3bc843922d245b475783cb22d545b602680c7017d45ae4138439081e0edc14a827b01860314063801f004615fc8b58ec302ae14228b5c57f087a3b143bc84391f2b16047ca51698822057c30988a911b621cc2bf9167880a11728b2c21905313e562198ca901422eb43a78f95027a3d7a8b1c41102be184c45488db104e10e48b1804d22c203128b1c0c90186458613d915d877a0a520afcfd1076e10e40af915d087a403c3bc83cb0afe018456b89ed1952402c0528f9589c6455a0afcfd108723c648af88db104e0a5414c827b0416031400f801700420134763802f041e025c7ca87e5113621448b0813702be051c805874f1ec145861a882a704ee07a28afcf190fbe41da8aecfd1076e10f4807856b00c21604805507782a60262030cfd102ba3f4483b8f190872103c28488931122223c44d88b911b620b443b8805052a0a6422e827b0186031c7638061035541de207815f20ed456e65780a115bd4566208900f1f9e097430951578aca35848aad1030ce9454e0178096a2a311748a7c299229b447443c514b8b0215928a4c4112249451e36c86d50ad145162b583f70a59)) (q (ReplayFast.packedGroup 6 0x4f43a78f6898170d3c1a882a71da5064e0c98c0a90970d3c09090551095302e21d8fe68327138c7b78433079610e4208825d076a3e5c30988a91156236c45c8805104e213c0c98175030e10ec6054193a006159406180c50046455c8aa81929f2f10ec3888fea9edf3dbc220843b08223c84812902104be1c44889912a9edf10ec21c84e3076a218c7b6cf2304b641dc3f2889b105a0a5413d917702ea061c6008f6a90c70ed421d841104ba218c0ba81871ec61c4430988ab115a22e444d884f0fca41dc770813d1f9d3d8e7938c011edd218e12e83b5088610ec21c841122ee159413d88630e22184c45488db230d218e1e5919320550f9e0308443088210ec21c83e72042409c8b583b502ea061c7b5813d18023c8c21988630e0e43b43fa88d91096090c7e74c01827a103c12d913487cf01841f3900f0822097430988ab1172213c45488db104e2014220843b1802053c1da8439069e0d441538ed302ea0a540d1827b1f26043c7674ed3876a45b47678295053209ec105820f018603147cb801f002e00840f480a10e9e0c347b44c018822097430988ab1172213c45488db104e2014221843b08723d8c600916b02ea061c605c14f076a10e414a827b1f260d3c0d1830d021e3a52600c3b508720a5413d8f931da6302c0ba81871eda04f46004c0ba2de030c3cb879b1ac2064e6058cab032602845d7500f882209741f38613115a226c3f28061201e44ae220843b20ee3c82807c06104ba10441f38613115a226c3f2900f114e23643fa843b0872103c8b58175030e41dc770813d2255405e83b8ee1027a43b2807c443087641dc79243e787ce1c1c0308f63087611047f24f63886610e4431844308763fa23f3d1810fe90f9e03083e70e0e0974221844108763f9421c84e30a5a218c3f38f2490c73d8c0c3916a8fcf10e41da90770fca226c416829504f646548bb43e7888210ec7f2843b1e0e107c221843b0872403c3b1916b0abe05d40c3847f04ba10ec208840f081a3d3c1da815320ee43ac3f287e70fba184444d885311b220b443187f50532047c2eb85e300120f9a807c25d0872103c1da815320ee1f943ee889b11b220b43fa829504f645dc0ba818722563db2805cfd510e540260b680aca00b22a446d8872a00709ec14a4f63a2d606347b1406180c23ef27b2c0e51ec31f4c3f5c8db0fd501ae035800100d13d7e16a83c49e331f5446588289d931b2434e4ec78f821eec18083c48fdb232c3f64887819e048a29ac8d3110d114e0fd8286863b0a8418e406180c21c1c78c84532006456412e8711200e3b1c21987070a6a405c0ba83b50872457c7ad91791f263b04600c10f21da2d460d1853b8fea236440145358866405c21c9001076a3994207915f1eb605e476480c3018a015429a856b1ec914d6219853b014214b45a984e50a6a12645a8453b97ea2ff4600853b0f4a3012764d1791eb53b1e80385830866138c29683b502c63d6c09b852708e210e47638ec902ea43b43fa88d9104a200c14a81a304f6043c7c98ec09d93058c7ad80cf026e45b4760810f006203943f688cb1052463a763d0070b0610cc271852d02c610e4802916b02ea0634764445380c210f42298ec720121c648074ec780c2114c8b48f1908723d7c0ba81872272402c7b083b50af6055c8bc91451f26202c7639171913620b48b2513988721c647ae83b5027a45e47c98ec304320a6441388db0fee462a7c9c04d018e03027afc06108a645a478c843922da3d7c8058ec7076a08642028299229a44227afc7191fb11fbe3b1917a88a73c642199169087a01843838453201e1c448088f9302ea1fbc7af5137809a00ec063808a8fdf0ed421e813d21da1fd446c882510060a640d1820b0212043c3f78ec49f2710f4388901108661c1c7c98f5f9ebe405e0b184e91f2b161c2964f93887a3e4a406c85310193e4e09e843922da3b141da8411081e033c08780311f2a232c3f680e3054e0ccc15581231f261fd401f88d9114e209430882950532166413d820b226e07ba7cac7f92271114e21f91691e320184383840f08a605d40c681871d921c447b0857f027a3d968a2880511b61fdc8954ec9886610e47648f631eca0ed409e90ed0fea236441288030532068c1058109021e1fbc7654f6389c6160c3b185270abe1b64231849f08f61efc1e282c31e3610bc1ec869d18961c1278dc6030c021a72764cf63076a04f487687f511b2209440182990346082c084810f1d921fbe026803b018e021a229c4e31e3210cc030870708a6058c2c0852c88a701843838f1922d2114c388857f0ef20f2c1db843d08723d848bc80c3018a007c0118f9488a7138c21c845322d60f2c1da814f086610e43f78163025e250c5d7801f085e194406247ef9cde10e47b2917901860314011842f0c060c841868c9501422e7a229c439087e10f48b6917109c610cc80b8583076a14b4293813702c611c47b1810f019e00c407287ed0fde232c45c8829100e1f5c14a81ab04f6114c062804100c93c660308f1b1e32456680187191ffd3c660308f1b1e32456421c840f076a054c83b87e50fba1f7c44d88d911b620b43fa8805052a09ec8cc917702ea061c8a2857b22563d7278ccf190e323c528a2c3b5034d44e620780cf061a048a89bc02101893c6e78d919aa0270bd41e24f1ba26e) (q (ReplayFast.packedGroup 6 0x1d6e366875a8eaf1b343ab47598d9a1d621f0c3d107c10f961e883e4917f174c81d42ad85360ab21f1c3d107c522e61c39030913f0a848be487f889e3d2a42dc44d22d5212642d884890d3234c43442c191a60b02429c8d310fd208e4298822902f214c40b47ff90a61ffa3f8c8530fe120fe46d883e802b236c00a480f91b6203a444c89f1111220644f888090cb22fc432419391c2064a458c8e111bd211647088449137226c47b48519136214244bc8b911e903ce46580f290c3232c43047f391b21fca3e3c8d90f8d21b646c88b090d7236444b467d919219f2434c8c50cf9219e463867c883321ac20c483f90d2106241ec86d08311fce4338418858320fc16047c9907a0b02079c7f301e500563e480148f8f1f1c00a50e38dae438a850c6d5214142d636b90b4a1ab1e9486a50878dae421a115c6d704550fee1ea83fa87e70f541f9503387aa40ca191c2a106450c8615083208eef1b543bb47718daa1dc2237c3d708dd1dd636a877481b30a9406c45cd8dae173281fc6d7207d174636b85d08b931b5c2e450398dae40e22e5c6d70b95173e36b85ce87f30f541fc43f587aa0fd22cbc3d90b2d06e615181b889331b6424c50c588a24312347c68f227d45a63d490da913322e444c50e98282033c874809aa2cb1124217504589ce4112870c44721c122ee44d88baa2bf17c41299106a2b31d4c3255155809e45528abc253012d455602882dea2971c1c2678526a27300bc89c47db90a61f6a89cc091226b21cc3ef8094a25f0ffc22c409188021162047c08f002e0242895c7190a11444e0239110a0bf16143e141f3858219f482f883c83d707cc00d81eaa18b015c14180c0a0ef060416f504589ca1a72815c0050016018a73ac1531ce940a611c902790421ff2420c2c110b621023fbc8db0fed40962848f6d8356223e862888e9e9713bc0c38f6c9db73d2c76d813f1e053d2e09d81551e95408e10c806aa0431f4c3efc8db0fbd40760ee8226a0370ef43878adea02f0f5c217500f9f821c3c7e45003805e01a27e7c2a120893e5e4f689f90f0227d27b7c797093a149a7b6c12f1ed7007c05f4f698dfa1dca7b1c7190c253d7e0178219012e3c8e83f8298990731fc633878119053b4683f82949d9f001411b4ecd8eca0a143354b4d85fe3d7c08b431f85420e9418f48c382a604f40ab8ee287cf1044207871907cd22a65708ad70f022b72448c0c30cb61592427c57d0a11212e150831e8feb1fd407288d90fd120be1da8294903b214c41743e7a296184a034c21920f50186030843b00d23efa0c9c8c30cf901a60308441087610e4208840f03260f9c034901920421c640ab825d076a184c45488ab11b622e44028827109e22441a8850b103a05d45a6481d876a45b48b28ece8fab103c425406980c210ec034819307ce3b340c38f6b04860ed480d8157061a10ec21c87d51f262072766c43b04860ed480d81571d9a13bc76883cb0e9640a43898ed3a2b62eca768c43b0886409c21c87ee9d9b10ec7b5830d076a055c21d8f6b087245b440eced1043210442078299104e236c3fb881d1803048c007823a8fab104413d8295104e41ac11c406987ce064c03080690876061c3ea882d827a055c7b347d580d2061c0ba83b504ba10ec208840f0faa184c45488ab11b622e4402884f11220d3c4168c010a15302e1868e9498030ed41a88b4d81be068a3eac3b504ba103c38c8f67105a04843fa88d9104a10e414a829904f608647c98ecc80d3053c1da825d088610ec20887d509de2d340348613115222ac46d88b9104e213c1a7830b026a007c8019042969b0ed412e84390822407438c8613115222ac46d88b9104e213c14a834f04f60c2c456c0c510c7007c09a47d5887245b41da825d087610444318069887245b421d87191d9a011c1da825d0432100c14c882911961f54087806890c7184c45488ab11b622e4413884f069e0ed418691651d2920b61868f668a3f00840f643e783260184220843b08220f9c80c8f21224640821f3c06108760ed421c8f6d00c210ec0c9841104ba0f9c0ba81870a3e1c6430988a7115a236444d87f50fca405a28fcf1f18023d9a1f3c0610876064c12e83b504ee0f9c2c283cb0e9632bc3888719203d0f9e21d844307ce10e48bb8277050a097441683b50a3e05bc277912f10c520b60a981571e3d147e5bc8b4d16fe0f140cb82ff16350f9e208901d22463c920c9c061088210ec21c8411032615ac1f3851f105a40948108711076e097430988a91156236c45c8805104e213c6058175029e069a416c5810325147e2c3819287cf15ac21d8439076a147c791825b02a60f9c83b451f8876110c2b5882d0b060ed427184390822097428f8175030e3d8c3888613115222b446d889b100a1f9483b91451ceb04f4770451f879645dc0a78e7504ee32ac4c98b790ca2147c2174e75a05619d43888baf0a4235c2416c441087610e4790902104be054c1da912b07cf1f943ef889b11b620b44028295034e09ec0ba9176832701841f38f6f0796110421d84390822064c81290210e220edc12e8613114e22a445588d911b622e43fa8827109e302c0ba814f0882110c21d902308720d3c73a84e921da3da273ac30b1cee39d4219830d1ed2058c5d98943026614a421780d70d7e3c6a605c29504f6031400f8c0b026e) (ReplayFast.packedGroup 6 0x17846ce53099fba3e9c8018eba87db12641f684cca60f0f5402c88c68a8f05d423f8546a60b097c3095075a0ea141a981c4d70a114c062499048a5ff014c1fa52fd89a210f441f52fb893e0fd2298c56b0a5714ac20f8530a5f30ea414352f78276097c04c431f8df20c7a831c089011607ec83152f58112022c0fd9238a353135c8d452f3a1fa116a978c5f104754bbe01a92b0a5db011c1f151938076464c7c952eb88a23e4a974c409011a12b41fa4641918207a231cc63908421902973c657040a172a972c1fb04494b8e2778130840300ac88a820105bd1bd637a86f7085d4b861cb8758a5bf005c01081f0a5bb0a0411c5285806e167c94252db8de243c296cc6ab0a061c7a96bc059089603026ccc6e90eb136463cb83ab0cb642826c6c37505710c7e092831e98a3363462a8c510ba6313a6c6cd910bc2176c6c64d919b32175c6c852d5887a11548728540a5a717ec31e52d18de61dca7e8c4d11fa14b3e27192cd889a10ba965c03704ca025a964c43f08b14b1e2cf9050a58b15b422a512f808e44bc961d28f01214b061d68776a527161c94952bf8bd61c1c31e52bd884e4416882855f075a1dc295dc4e325154ae6216863aa56f13a429452b58b0646aa8fec03123f94ace95990fd25394ace01792b182aa0252957c7db08ad4ab618592ab89d204ca954c491020d46ae22691aaa54f001411d51ed8c8218ec37a91eca54b10b431b52a384f6030a950c17510b544fe89f8870a53f1fcc438529b849a4a6a94ec57b08ad4a6e2f8859f0c2249cc40bc817115d4a66019920311b21f6e3ed887aa52f1d8c2b15295887649f2949c7370a4d4a463ef887311b14a3e4308874a51b402c286528b889e1582944d00511b14a1e43c8458a50b18448298096a50743f404b528189ae20fa8ffc031008e23648ff8874a4ff00c48ff527d88b249ee43992798fbe4482445c88b090949de2c1852c99ff00ec06380ac986330c42f28cfea4eb17ec33552658d8a4992939c1af039149c637c884aa3c3110c8f0526f831602fa936c58f0d3949ae3fb906b24b2047a8c5c5f1048e462c30852699082235a933c49307e948a63e79228a4cb079415b5263a2da0ea47c95261889e06348b6525f8be2091c11b525d8be208da902c133240a04ba47ac4090896014c84588f507e9496e02983d50812231a92cc00f046d495e33883caa4ab10cc0b180aca4a71c3c2be850ca4a30b64143524f89c6123c926842f0b220fea926c48f0b960fea916d22d0e9d005606781af0029492692480e4a49714b429486bf0dea1a72924c00900c948ce38092328cbb138c247858107f619742af5247819e48821d3c6ff074e1dc257dcae315ee0f7457d486f889e061c8b6480191621c723f8c7f110dd05fe400817ea48b011c018840323fa490e3e8885d225d490603182a7041607a291fc2030b2606e291ec5810a4d48ee26a90f0a473045408982dea267138c21885810a5214b423d84790e5647bc899518589ae48842b89055230948de22287f2a46b11bc34e523387460c72918c283050a0b7a917c18b031a0b7a8d8c571236148b60c2922b885e04cc380831ca453237438e522782120692912c1d70055488e109806aa44305e490fc4dd023d48762c38526a39b05348e6521b89260b7a90cc5f5046d485e22880bea42b015402b82dea0630c2c8185077830a41da8e6c02f239a011c8fe52138a760692908c02103dd415e2f882530476415c04c51f787aa47da907c05d05bd483606780e4a417122423752098bda1842903c5fb20d148161d2889ea407084c83d52018fbe442a8ffd0cd23fb043c03251fb86220c4c0f951f9886a09b401f80b2a3ef17ec8b251f584ae025a8f9c1cf0055338e2dc8ce2a3e3110c2dc83e0a3df17fc8f6c5fd0d3947ae0f481ed0b4e42f28f4c021010d479e12285f522a63d2443751e5a08a1a742ff842ea3c7177c5b651e18bea20fa8efc48b08dd477601281eca223454c8109110a3b7091404b51d9801641428eac4310b4e16948ea51d789e21a7280bc73d0e56411480b869ca3ab411429685290e56437a8e9c3a3113d474612b91cba396400a8e7c24522a547368108094a39740848a951c988a245b28e3c649116622d4835886120ca471600583e4a3871cc434e51c18e6e18da8dfc037035e026c8ded05720c946ee3ee809aa3730e9c37f8776a36f163c2e551b58f2a1d22897c443225d46ce13d8292a363134428351af9e9202528d6c85d0fa146ae3b1855ea353033c8d3c145023d469616f810181fa040401551a18d8611f28cfc1af046d41a62269068a337014c01551998e1e184a8cbc599039146562f8883ea327106c056518b8fe6229a8c2c88d0a0d46068aa8086a2fb1d6c43488eca2f7135c090517982b600d404d51778c26105c284513fa0aa135c89f811ea2d7415426b8123227f00443f9513989ae221a897c5b907c943a60178094a12717c43f9507d89ba237a825c25f22a540ee22483f4a06f114406150318be208e27a5c44b00b20312766c6ff074e0c72607c44b00b202fa448c451112123de2288c0e91eb013483e48e18db240da46fc03521d1236e21d913891b310ec897409188760242469c4511d99232e22691849193090485348c7888e424a2dfc6cf0b7d12163688484918b1b4482546dd8d961b72243c6d1090d)))) (q (q (ReplayFast.packedGroup 6 0x4f8c7ee489190f620343b3c15120b1015e7b7841f0836231c01f914b0156492c7e281611eaa1d9c0ba817900ae3fd23b3c4331fde3f9c2bd93d10a7646a202bc8910aca02fc06186750ece015c143524b918e3dbc7d38fe7229610cc7f782430af62aba8a5c4331fde3f9c20f841b04d202a47e2914b1eaa0c340a58a6f14ee3f3c625856d074a15947fa514b90fe3fd42b6815714ed439e2fa92dc9edf231c01f90e707fa017c7f38f6f1fde15ec88493d30815439e7f38f6f1fde231c01f80af04d23f140568137021e3e9c7f383b50af62b8c0d5840110123f7443b805927c53dbe7d388c7007e02bc1348fc5015a04dc11f81631eaa043c1da8031061a3dbc40288270356068c9e785750afe05d41408ff51ffa216c7fd4f6f819e1fac3fb884d01ca048c1a784712295231e9f38f8b00663e9c1078fe7118e3f74023843b0802019c3e987d1219a1fdc42e887525da117423f856b0aea3fd49f092ba918f4f9c33c85871fce01641ea8f6f118e3fd421e857508960fd4245847f21164f9c92593e51fce10f4873524b8866394c72a84cf09ba10bc7aa859102c6492a9f3cf6f1f1600cc7d3820f1fde3f9c2bd927f1fba0f54225805921160fd423f93e310e221ac4638ff509a210f49f2c54302ea4f3406253e387aa3f9c9cd88c71fe949fe023840124fd4f6e2258059181e0fd40ba847f0a85444e16c82229edf3e2c7d3820f27b63f9c8898f6f1e1949fe93f80909edf15ac1fe857f0aea15ec7fe8ff51fde113c2718433021e01ac3e990cd0fee21d49f092bb1ede45ba9f0c175030e3d5409c90ed08b1444e7d38fe7041e017c0499085222609ec7ee93df81924b5a9edd3db1f154f7617c82b4a7b70ff47d38fe7041e4f6622e93d790ea4f56866810f00d54f4e43d880d10f2447483d8ebb25ae303c13d8175279e4f4405553cf9f4e08fc9e78293041e3e2a9e8c13720b14f3e7d3823f04d220bc7e253bd8b8e19ca83dd3cf1fce031c204907b1e1a442c3ef887308b610f49de53cf80b2112c96b840921164f3632b8672a79709040d78293104e44748358879046e104422c539d80b221e49ce88bb082e191a957c48f255d45ae18685f522d54f2606787eb0fee2134071811d032a0d329e3c27b1f254f1626b93aca017402c28453c3826e04e40a88f551fde1d3c219801901654f06215802aa53f4a7c22a53bf9fba4ef69838ff4a7771aec15c53b98b023fd2900d20110e54ede18390b29ab31e146ac451f802e147a901c03324054ed6324882311794ece029908aa763163c2e4527f8fb6019a889c40101221f6c8895243a4fe21d283dc57524b63fd2201c0470806490c83d5081a10202629d7c2451e1910563ef92ee8827104c0088415275a0c343fe882104754eb6186814b02454eae219816326a54ea617b82b4a74f055c8a253a5843e06d40f453a38b4e169434e53a1841616640f5539fa5e64bba9cec44b10f221c445d886b0a8a15040ba847f018a0fec13d85b30c994e6e2b69399887a116a1fbc45907ee11729cbc43f087a3fda95cc41f25714e5614e839110814e4e22880590b82422a9c8c43f08b54626279831923114e3e2d385a520891fee0f681eb036e0acc34e44198be209441868419107a1fec4108123001e4bc29c6c43504de02c29c5c3b50531469e26b91a6a257055c2b884d122554a8e82a9079024208d40ba92a2a713091c2f8845b270f401430853859f26498c97a5383886210b430c852ea703011c1f2537f84be025a9bec41104ca18428a4c25f22914dee0aa91af8a1246bc44a537989de125406b846ea6ef0f5446353758e7218e283ad07501314dce271929388624a4a462c0f111891d5e3748756a41f0ba436e405b80b6483a9b8c035012a43f498c52b782c64ada9b7c07f26db0c0c9b4936b85b208a29b4c07f26cf0c0c08b53658afe1172957c4e3088e157a032d2af00c94d8e47084c2a6c3011441d50ff8bc232b25d5c08101912cee0508276963b2eac58e80dd1675342e87f80949677036c6854b1d96762c728b2c3d522c92cf608781aa96772cec0708b3ca6bf053c7e2535d80b2112c1fa535b829e06aa9acc1ef04e54d5e53f935594f217845335189a31204ca9a9c03b01594d4600b9210a69f05d4821534d919a1b729a5c02503dd4d26186811ca68f0ca45614bab963a2e5c06f8baaa68b1a9436e53438a321afc3a253418aa20eb43ba532d8866059c059434785a60f3219ac341068e0cd46814c899912322c5ba832716f1322e644832b0662322a650c0cf006a4cb40914c8996ee322419e8c9499274d046578c93064e32829a0d341192a0ccc6455341865a0cfc644533f880a379299ec0331c2d4c3e69f930f1d694cee39d852aa673084463653378ff621da99ac7df10e61162999c67125a51fe640887f8a66303fc015532f8b820fea996c7fb0fc6026a995c42d084a4ca636b86d50cdd4c9e36382baa64b1ba46cc871f264722c447553218a6e2312627c59f189d40ce2e09032a61f100c7eb4d3f87fe1014759434b86960cc469f530ba61e4c2a98fc42d083e19c431b531d8f9a23925eec5db17b9353e2ed8d4ea637210c46e53198876116298bc42d084a4c5636b86d50cc94c4e14a8061250f447494353118b3e385a987d30f18f2178c6e5530f8bca177c636530da2aa0232985cc531b1e) (ReplayFast.packedGroup 6 0x4cba819c4492065464e0639192a5b70e4c96d520b89d6482a89cc14522715126227818d0756031296ec43325b94c9e17c93269b1b1b046c653bf884e18f258bc5f504752b8658a8ae10f122c5a3e8c431277d1f1e3e387d100cd511e2749164a88b1c1c297544385ea0f32a20c743286150fe2688542a1cb43942a2543d8d8a16a286cd0d90cc950ee3f68806a87315ec2835437821e038a9c0c43b08024e02a1ac4310e8650c40c7943389c648f2a18c4e902ca14baa17c26f015d3d2644a8f4925dd50b600583e2a85748e40465429812243f48bc5337a81e4cdc9145427888e10ba408c811103d50968ca8872a847144421752c5887a4b12a10c4d10a11507e12288a4a83b1f3c46e871ea2370f5c88d5247a4a2063a916c019003a48b2914c139248d1bae3759228a83709b431f5419801a019aa0bc00d23f95056087920d82724832a09c04723f94a6e019929a8393002c0e45021805e400c810937ea8230f4426884410fe54a6e109929aa81f15d422e540d821e2c6293ec24b24f94ade21992b6a81741ac92f540989a248daa03c21124e5474e1b091d28cdb111c22685c88ccf19b42138666a80b16a4218847c9db71bbc38f48c391863b6aa01c5391189500636382b8a7ff183438e53fd8692070c15653fb85e64d129fcc8d10db94fde35382aca7eb1b0415b520f8d4e483a9f9c6ef21e14fc63bf93ef8dd21d6a9f6c3a306454fae1d1866aa7d31ba41c688310f9a23a4472875b0ae21c7a9f3d07920aa08e411a8417001e048a9f2c8b1119d4f8e39487bea7c30ff404653d38e7614b29e8c6f10eb54f3e17b86c503be0aea9e6c2fb21794f0e8028612a77f1d0c31e53b9922200aa869c3010f42434a97ac3a925e941fe14a907f01354eb63a8847f0abd4d8614c907f01314a8e35b86e4a0f70c0c16f47e786d60f2a02bcfe7275a4d84951867300ae3aec7d3907b1e1a00ec21980c725d64724056827b02ea04dc0b381631f8a3d541da830d019e0a543f3811ca0f7015c75d907b1fba3f9c95193b91fea4efc0c38f5502764a4404c53bf9fce4a8c9d6936100ae3aec9dc8ff5009a19cc7d3885b20863ff413d857f077a116c8a68294a7734eb42ba920108b54eb602b8ebb087641ec7ee53619fde3f9c951867300ae3aec7d380910af621cc43c887b0fbe1fdc88e880d26c23d548bc8f0d00764eb49d38fc502c2031c97580ab04f609a414982111f154eb6339817500ae472475d536180ae3aec09f80991e1a46a40ba91c8a54719cc7f380571d763e9c11f907b08a23f7421d82451e1a00ec063916d015e02ac0ba82431f8a05847aa92a323524cdc048534985260bac14a53099f8a096c78652dd82ce224295dc16301654a8e2198feea49706bc83251f5806e47d23a0c7410d3946b602c908aa2df010c9b04057a2de3e9c02b8f0d005e017c8ed87e1219a4c228b7c0571e1a46b48b78fa7048a0a4c13d92d700ae017c06451ad84323e9a8b8c059005545be41387df1f4e015c8e78f0ca0b3124c2e382de96a709549c54891807e41620afc40508b102462bd845a80af015c2b5815f01223d54448843301523fbc8b791711f8902467d3815f026e015c2b5816302c23fbc7e2810f076a06ac4048877012122460af80570ad62d4c050916f1f8a45c44488feea2e3057c09b80570ad6135c048887310f63f54406850927a21c4c0bc8ffd0b0a3fd28b7c13702ce3fbc26b80910062043c067887310f63f543f587f7101a1424071913903561c1c153830b075e0dea5a9c15f16a63f140b393e7229700fc13480ae96a73e9c0af813700ae15ac1da8b531fde043c0d588050fee491c9dc4b539f4e057c09b84f727ce00fc057823f061a024443988710fee41ac5a990e708a23fea5a9c4d7061a4eb400792a2918f10ac337415f82be015c448c5870cf1057e02b856b1fde4f9c048887310f61fac3fb880d02be1d9c01f80b3083e3e9c2b58175278622447e28031021e06ac1d783bd1ffa1ebc1c1837f054e0c2c0719139019604bc7aa48918ad6492a0afcfa71fde4f9c0488879223a057a02bcfa7118e00fc7f3889100ae05d45a98fef0af6024443d880d274e4f447e2905984d202ca5a9c05702ea2244463803f1f4e2d4c0598fa704d23f141da823f26be043c0d1917110152d4e09b816702c63f147aa83b5021e033c0d188050fee4d2202bc89100ae3f9c463803f1f4e452c7f78b53016604dc0b381631f8a3d541da810f22de06ac40288090fee21dc923845d1fea100482c8fdca2df3f9c7d385751fea416495d8fdd00c211fc023840107c646b48fe4b539fce0284134935f16a615d42bf8ff51ffa113c271916f0f2e14b25a9cfa71f8a0ed45a98bad07961ec429684e309d23fd40bc8f54a297231c7d3809110f244748a5815f847e09a40af8fc4a297024443d880d1fce15ec44888c7007e3e9c059813727a2452c7fa81791eaa05847e2924b821e0ed40d5514b812221d48668fe720b23f74023840123f941662278059018a123c9e683fa81233f9c884809127360ff49df489180ae3f9c02f8fa70836107c21980a3014a3fbc2bd889127862dfc087914b051e41628a5c57b163e2eb40d582ff1012045c87b887701f6157c9cd8ff4a0b3043c58f805f26da2d927b7c2fd0799224602b8fe708663fbc2bd8175016a22441fb809107fa)) (q (ReplayFast.packedGroup 6 0x40b62bd902cab4b15f480c4bcf975a2f3c3bf8bd096eb2dd4ad1cc4b19112de6a3a8fbe96eb2dd40998b79113e0cfc5c35097a12e335a70dc1551c3504866ce8d970bb6314a08ec11d0242003c20b823aab0307ac8ee9580a1c3138c8704a7b94ce175c53d55a186ae04d2acfc87325913b662c48cb49daf0c34ace4ed59db23b542b98ed6ab3b103c2088c00ab370c2c58b5383885a14ba79fc24b1e7d1c2e3a184310c7d0d3e3a19382861f1c2c187834eab330e843355597853e0a8c0f4554f853e553aacac8e90eb5564e0a39591861a4bc4007811cab1f1c441dc8350ab1b03dc08b558b8ea222a43c1878515fd562627a842eaa8b5514ac3c8bb10f24b22ac2c6c505710fe602983f8ab0716ccaa2558186ba04ca3e1c6d30daa1f0a82cc4490f8a1f04371876500b60fd482c908aaaff1d443e0557da3ae04d28ddc30d028e4f9c8dd50df88f6437aabdc155109f1c3c427557989d205942965577854e07a2abac43f29094d3e13d934ea84315c4a105573861a4f9aab8c1fb2201218e2778862aadf0884824556d870e07caab5c44128f955a610c8402aacf41dc7a55565a9a21f92ab1c3bd035555861ec81b700554a5e2c29296aabf0abc16f45f38be6136c3f9555d8bc22f52aadc499098555662748134aaaf04ec91055558d7a16baaa2c43f2a89554e270955189be5072941d2832631553e17a82deaa9b102c574554b848a2aa2aa4c0590896422c97cd2d7040a4be2aa3c00b24b955162f68648aa87208492f554188fe05d4a1f553faa4e21caa9ec71902961422a9dd42508b154e62478562aa6f500485e86c10a5554d61ce83c6a27706b489d547b827a51ea7b6c5712256055c7b655338e0e14c2a3dd4cb100a1fdca3d4b5182f22d449145531829e0392a97c5ed08861fcaa96c27b292e0182a95c7b9079554a6404882a8eeb0e843ba552789a24652a92c7010641548e2e383faaa4304f4a3dc30d28f5547e27185830a51547612e938aaa3706dc2cb465d87aa19728c6c5f123195466a4e85b32115545e14094a8aa2b082c0f7551383362daaa88c4892355543e1e1837a845f08bc14b550d861a04f45cf550b90ea4334811c10f204549de2719276aa13161c66a550780b2541624783faa47b138c383923ca9fb01641ea94fca2ef097438c815722ed540e3b48704aa030ed4a7fc28104860a52a7ec4330cbb197496754fb804a07c2a7cc46103e553de3398adaa9eb48e404354f386e207baa78c4a90f7d494616a9250a9df0e7c1b583c4a05340a408e54ed81a600aaa75c29f054607baa74c5f12821539e06394e6856b076417b83710569539e01d843326a602bca72c16704e5417e3b1905ea9c711648a68292a9c3178458654df8b725272a6ec243271506a61d9817d034e03740d454db8442087c16f47c984fa09fc3e440f3819a0124085848301e54c4e1da9312a9b303dc16f482f84ba20baa6bc5b91b2d532e0bc94caa9ab053c8a254d38be209348cf54d191765272a67c3a3050d52a612194a8a93b17d4a4e54cd804a07a2a65c13d228953260c694c7850a3d2aa62c3ab073a1efaa43c44b290d530e2b3905ca98309747b14f6b889e061c7b58134a0bb091c82e54bf8bae0a4aa5cc4d7297152f613d92d6911f15a425385648a1b06ac447850c8c970a0432554ada95a1852a5dc00f01d152e609f8506a94352842c387270e66437c95b52bb88664aeaa5bc285031a410aa5ac3bd0aee069a446d411111a44aa99dc1650b0e4ceaa59d0770172427aa58c5810866138c0b38528a27f44fc04854af8866058c274852e8feb043c9148139019e1fd22a1c243027a0c34873902728f513760bc84dd0a8552b6a558298a23344ac38c9118a95743ec4134419827a1062a54c3b5027a0c3414a93e71049529e42287c8a94b09a4a2c54a389d204c224dc49b0a5d52862198163293f161ca4952f9981e4be496b549d85021922a4dc1ad03d952661cf83c4a92f05d47a55385809a031c01d9384a92b0ef414c54478866511aa49c52d0a5611ec8225491809a00f488a522583ce48928eec01923b9523e14f82a303e149be2aa83fa80ab0154937548d89ae05242844863830e218c821548b87aa102c4855489883e10b431e54878dae1b6402c83faa70710c431c93830c7d3b662b685791db152169418458a90715442ad84c6a9031b5c1fd5219835e48628f2c43123c94a960aa91b0a05f10c48178737254a4a4a9dfc41b277d51fe21e947d89ba1fca91bc4d10bea48daa3dc4dd02f20482a3cc2a5054204ca816c575205951de2b98456a8eb15fc7e454738ad614a2a38c66b0ea21512a37c221010d475e27991d6a73315d49cc546d883e51ae216863ea8d30ff49bb546790e64e6aa32c575087a4bcaa31c6c121795186411887a812b4bcc04a545f89161a72a2ec01d005207a2a2dc44f0189516615781eaa8af106c213863e856f1b1415b54558d021a442d6545387f6514636c810305bd513e1bd81250705513639c92d0a897050408e5159888a45629f4c6bd0b5945ae3be93e89917052c8b54335866a322a974c05325d132860a08ca0a25f1014897528584ca4a128c2c13f230946fe12291bea49b111c926465d888e19729fec6a927f9104e0098412a85f10d4a1753f785d24fda9d2c03d27494fc61c693f0a7a30e4c9e8532f8892) (q (ReplayFast.packedGroup 6 0x27cc6978d131ae20b9421786ad2bae187c4718d69106a0704156407784e20a8414f873906f609ac3e282231c460a8c152828d19fa28bc57e8c63019201dc037802a99fb0a340d082cf058612e41128b2499e30a544d98abd0192013488a8cf100ea160c59a81a119f9321e74182812432321c1358e1c9ad7321413882230bf635ac3388ddf1c3257640c38de10fbe21cc9cc8e4c9ad735ac16682c3079a0a8414f82710e860df409b8e5f15b22c6404c87e3101232141118e230afe0ef480a4d6b9c460b3416183cd15b21a1c6f087e50fbe447443993991cce39bc8468e810afe0ef422e82990bca178c65686271ad53a067408e8522120164a344e6f9cce37843ef88731c3610e42fd8c8515b2088c7118695059a19ac3a887731cde3a048848ddf00b20ff42ad83f49cdf1f7c43987e5113644742bf83bd0f2211742f282989ccf2c646f087df10e6386c21d87e3101232141118e231cde399c2bf83bd02aa40568d18dde9c37116c048857f1d01386616682d108a2377c3358763031d38263bb87ba9bbf11446ef90429bc32c641388ad91bc2388a6fec5cd0cdd377e8b980c299e31a1c34d829f19e226cc55e80c9009a445403a8b3508fa037c67d4c8584e22b641118e2304f6321438387431bbe15fc8ae8827223a3f5443c8e091bfa024420790149c13388c56c827b1bbe457441387df04e232143a18de1813247d409b8e1b04d657e26efc271190a1d0c39c870715b2088c7048e810af605548bc87e30fbe41cc4398509081e0242642cb1904e22b6471182a1053e321404c91f5026e04ec1c0826b1c36574c7054c8584e2388c13d8ad905420a7c3f2911d052a0a4c1d7837b04d6084470b4ac38422386230cd14d08b909c671782230c3209c416682c3078a32147118e2f076a088c30c82cd05860f140648ac30c562b6a642ce23076a0a8414f9491137a274c19989f70c5627ca30cce2f1c46088c56c82cd05860f14150829f076a32246498aa71326568c0b9955909d210c42928521017202ec0c38ca9190a10bc2bf8575050218742fd8619205d2b661118ad91be12c661118df095b30914711422384462b6401d82c305420a7c02680c7222e44549a980af0846241c482916d29de24241938e17229638ba56cc2231c462b6401d82cd058601340639115285e0f1471783b512112b660dd82232bce00ec7298e370be210ec02680c7222e44549a980af084609cc8b6816102ce05d4706913f1c89088e6f293131c2e2b64111826f2536394a111cde516320b0c1678e232626088c70b820f04822a3a56cce2f1c460ed4711931316322b6416682c3078a0b3c11195fd15292b6616682c3078a0b3c11186990d0e0a7c6ef8de104aa0ed455395f115862b6431885ae9633388c989927f01422c6293fd31305460a94a0695ff005601646f2933d2c02386493f8e22ac03388c6f2820f04820a8c15295ff0056016416182cf2626088caf1840b184157fe16182cf1c464c4c1118de52bfe090470b55ff92e257f61078e16a81b0274a0655f9859a0b0c150829f06f20e0439c83cca81b388c9898b1985a20b0c08b82cf0446385c6f2820f281a043c7228b192bba57de09c8e0ca627388c16782c305460a7c01f95f926264454afe80b52bee0b3416183c505420a94050812d1c5e38341da950cabfb388c16682c32bf20f1434a86870542424471783b515922b0c3a695dd061a3832989ce232bf20f5421180232bc657f411f826d2bfe388c0608e2f04f64c4aaffc429059a0b0c1e280a128f23834717813d076a250aafec03f2bf70a8c16782c3053e57daafcc03f059e0b0c151829f04d257de11481e8a81b0544a0655f5806249fe10c927e95870a8414f8ac315920ccc56f55f3a1f64172af8ca9503822b0aaf7c4170a1557b62b38610abd700bc2029484aab30a841529558abd310148fe51ff880247faaf3c03b2335579608b84c6abc737942008e36abc310c48fb55df8ec616143e0524d80b24932209c2510825342e01a8d0aa3370a8c15283d5233557760b195d2a48710ec200804724864a727b5c4ef1ed5576e5d98333173d57660b295d2abaf1ab476d485390a611daaeac26f2219574e2749478a27f04fc89f55d18022488224dc49b0a59573e2c885caab9b1b1434e5537875a3d2a0afc7df10e6057a9cfc1511e114e1e0ba8327034508ae11593b10b5607b2945c4250a5d48b617c9536a20b061c0624427884e16042449104a38b13bc0c3928aa0fb15ec9cf48b582f241f2427c4d7027e213a201c0330426100a44ec43324aa13a40b1922c90c317b42218649116622d48358861238a497220cc24d0831115644e9228883317c42cf938708a9104e26b84130831572e4399398ab9305d483e489d89ba1ffc44e55c78afe116a9dac5f5276a4862a32d4652215571612682531dd52e6e5ea8b6b03822e6aae1c98f03822662ad1c1692b4509962cf814d04c9570601c814f0556038aadfc80f100940168029208ab7b093493955bb84a25642adcc5f1049a184202ac44f00a956de34585aca7d30f6420e842b0c7a4fa431d55b58bea5044438940e99bb337461385db19bd56ce31e86390bfa16b2ad8c383289e05aaad7c6d9098d56b628b863eab5717845c255a9873e03dc0c7544b819e512aad3c14d26e1099613287418bda441a397c72f0e81) (ReplayFast.packedGroup 6 0x97412f8efe9e633cc412d82671f753cc677d825d1e6156465bf8b8709fa2df2ac4c4ab21161262abdd225056d200637783931b3223ac1238800a2270c0c9b4807f222555ae37888e905024b82919c603085d3dae7b592330185558e20a8872aa63195c7a5552f8026497aa79c03b018e02ba83dc451009a4314044808b1c2a03e483d46a38d461b72a75c43f0121525e36381f0a0df1144837545b8e6e14aa946c57b251a4a720e5c03300c5071e0e58005038d3a86a138f7904323a82a13c21104263aa26b2c7f720d65642693cd27064e3592a12c6970d2213d22cac02903721a5c34885952b115036a068c6d0ba631d2a06c5e10bb6371a3ffc7ff115d205eade881720b922563ff8894a72315ec8b35277818e23d2926c15b1a151f1e10981af0f8d4866a1288d8a00b40149c84065808e01928bdc43319fd20e617b81d91071429e23d943280a3023c045805124713df61429042846b45ec81382349ae70a0c83b47238dde1c7498d90f08e4307ec90c467b8e4219ec3914d0d853e0bdc16f4d038f2a1dba603cd191a1a14fc6034cd386920cdc6814ccf821e54c25fed0a71ef92fee5fd8ccf17fa14fc66d4bfb99a62fec29b8c0499a714e429e8cd29a130ca41a1833b1a1135be93b8d6f249a35ca3e3c3d1008e10043e350678066083c8334e9b8432084474d521382f2484a93bc75124ed46b63c191ac91ef0cccaeb48f591ee23d29e9c3d12ad503ce0bd80f28feb00c43fa51e187a24782925c2412495386e2d28e1a973f0c045cf4e7f886a39fa8fdc29d23f5493e223924ea73b11149ce53c9829e4f22924c03124911feea7587faa7031bec21753498eba199299fc4ef030e1fba909d2290aea04e40879212a67b0f44a975319a9a221e2989c0c72121019e019820f00cd386e0db85c11c35019621d840100c94c16136863aa5f7199486c8f68a5870ef47e452b38bda4c12948c27b283d421e32b90868c9316e42f684430c9149fea7981eca4f7006400f808a8043008400d808a9f33095c12f8f98a4ef35bc93b924d8f06493293bc77b1ae149363c48ddaa4330ea4a2852118efa358a8d6c77b0f0235928c7c2fd2a69460e02b91778b3e3baa32fc65f040a573a8b9c0c727553e5639b8f9490ef15b4268850720e621dc9cd51718932131a8b5c7f724514526226866f0cd21d8c33c507189de0f54a13502f84de4cb280ac24510460ef47684e878bda5302742c4730cf93a0e0c385649d0315ec04888731faa43ec8bb4e7f84de39be39c93329cdb097c8bc87e50fc6159c8399199082e55ea733cb6f01422a7a711c02f0135387e0b0889099130134a2d45938406164c2e64b9f8f6a4232130c26104b6095c7bf42619f3a09847b9433599120cd45cf8b9506522e5a5cfc33b065e2e7a07cc0f701f202fa56fc77b15bd3876ac58b029c3717f42cb4e19896a4bea70ac0c1075202fa705c03d242202326f0c03d03da0bdca6d915529d935ae2188737266535a6200843b25651fbe22687ee9a2715f4ab14cfd88d603fc06c4c018b0e4f4a411c24522f11ffe3ff8823180133c63fb906b2b3a20fa643c0771c793216961938096330164225908a95b316cca4e42a3859e0b0c11482a2959f4b24439948520d62b0e002906494af11348bf42a385460a7c01f826d03d123de15182a507aa45c241ac5fb08624b3a34cc225010d187e10882928c3709046104583880a41c2172c27b2259088e832828100f3460c149407780ee394c17280791c2e52441ea8e37252201e41728e231c2e52442148b1904be026497b813728f2383203cce231632097c93d82231c4603241728b19267e4b2422e845907ee160c21c841104be0b3416883d500b24b5c607911504f600b404b91490fca159c88e861126920a5414986a91cb2186c03c83fb0c3e19442178555031e12ac0d0819f024e295a30fc5d7161101e6150829f0cae198c5678ac716220c9c03c461b80b223dc8454583abc64c6471b42e5963209c62f8928480f345ac15640778c3e1f7c4398d6b163232141388ad91c4601dc03c82e52bb2160c22d857f05023a1a2c1c40f087e10ec7368e15292e237a172c0770c3e1f7c4398d6b0b06386a03cce23059a0b0c1e6861f0fbe21cc3f28821223a35ac1388ad905420a7c8ae8e87087e486470d8e1f0e8609ac1bd40778c3e1f7c43987e5223a35ac642827115b2088c71182a1053e1ce434788d900ee0a5414983af06f609ac56183d500b24b5c2259115211601e4064407780ee187c3ef887311b235ac34793991c4620d4172844f0122442421f83fd235a39b203bc61f0fbe21cc46c82710e724e643f2911d1ad62b647118699059e0a8414f807706f60ebc14a88350c364934736461b8c3e1f9488e8e2315b2463a03bc61f0fbe21cc03b88d927321f944108d6b04e22b64711826b0c36321c7418e1d106a4862643c431089e138c21783d51c6d20d61408e828c3f2c641388ad91c4602648fa8de1026e04ecaec95f904d6382a03bc2711ad6321456c82231c461f943ef911d104221cc9cc8c8719e201dc17280910b0710fc72c42e5850239fa03bce2304462b641388c850e721f9488e8d6b10421f7c4399399190e33c4227868709ee10c4271858324ee149c03b836b1566267c06494912b6501de13887390ef20c9456c8e2305420a7c1bd80770532))))) (q (q (q (ReplayFast.packedGroup 6 0xadc9328bab097a14ac21b8b5497572d845ef8b8b16f60a247ce43f1853e0ff45ed8b6d0d8a55ec85c858f07e101ee17c8225212a01ec038808503be073c5b4894d0bbe2554015494d929a00aa5b4c94500550fae2e8833702d22bcc1f58bdb07df2edc5d5935680e701cc06483ee96cf2d9caf18bd696cf2f4c5b385d316d12f4e2ed85e117a50fae2e88337219e31bcb07839f05ae58346c195a317de2fdc0398bf107d6102a5fbc2f90d8a0adc0f39401053e55ecab08429085612ac81b48c78846231a5f8c0c901852fbe17c86c524ca433c2e8833702d22bcc5b690bf236e4ccc1e54b559b060a7c0ef940d2172163c8c94b0794ea1a9453f40bd809a02f2456c28914cd206635286ab17cd0e1647493d0866f1744637960f073e0e146c195a328022c1c27b8433115a363415c8dcb07961a1434f86bb0d8a4f7401e87790b0e50cc90e8b550f7610a4216941b23c6582c0e980af010220647e18bef17e2177c2f08c5718720cdc6104bf197e2178c69e8da3066e32f25f8cc2b18820cdc63f4bef97de2fc42f28cdf1b9a0cdc6a64bf19b2634e419b8cb697df31c461e8337184d2066339864317de34dc5f888191b6d2fc62ef85e318c92fbe5fb8bef0a7a2fc460d85df17ff178462c4bf1982a36542f28c7297df2fbc60a8c0d0bca2fc25f7cc1b0bbe17845f74bf79b1e338429e8bf70bbe2ffa670cc2f0bc233826c7cc030a7a33b260dcc1b0a7a363c6ee4c1b9836363e3068056982b305429e8dce9a6f362c69b8d891b1e32d28f1c05300e6556a456cb070ba231bc21988aca3bf0bc49a25193a3be172a798c7870efa2fa25dccbdb176d2db65dc8b6c97b72f6c2f191e297b72f5c2f28b66960f0be42e8816d2c1a464c08b48ad85f2045c85e86c50d761a0c9ee803f16aa02cc05681d3010201b4b0583d5169d1746579960f073e360cad194010ba210842168131026a363415c8dcb00320f2c34086830d761b149ee921d02e62d548ee903504da49ec30284bd0956232c3dd8a851f862c1c5ed8fec8ba3583c1cf960d2b46174420d841f1159363e19b932496af2aa455a85df156129ee87188be8ba358346c194010ba2363415c8dcb07961aec36293dd16ae1eec53d817328364bac3394bdb8e32015a583cb07162617847334b578ba2372c9ee82b90d8a00f435d83cb0f7212f42c3817326162d560ec9369015d2d3e2e68c5094f713a429345d19b1e54ac2e882f92c1e0e7c85e86c50d762bcc6c18a7b1b724da45ed928b0a7a2d3c5ab85df16a92f6e5f48bc10bbe2f6a6dcca7714ca14f45414c6b8aea3f8a53dd5a32c1e0e7c098812d05f242f436286bb27ba13a400c90cf25c62bcc7e18a7b1b71239e47393d0976f31ac5db4db9a5163fb42bd8fe494f70be40ec80b30c7e08a4798807f14d11746ad1960f073e04c417c90bd0d8a1a0c9ee90cf15e636e431f81d90796045c98f80810812174453d8a78a5172f345e485e116c936e6ad1960f073e0be408b82f9217a1b1409680190102021405682772c01363eb0695a32c1e0e7c0988425025a007c17c90bd0d8a1aec34190cf1b0619ac1e587bb097a129c6c74af3ac1e0e7cb068d832b460be409b8af307961ee43db8db9025a04c485e84a7003e109421686830d8a12f43358d8f87ea174445fc8bf1b1d48b621a86369b732bcc1e5858715f136b620d928a9b5336a427f85011b5936a66d485031b71316e0db869c95f32be40ab813d1ea12be67e0813f1e8d2bceb07839f2c1a360cad182f9217a1aec9ee8117007a1a14a008af3010201b42618af91e96238257cc137245a4f749718a8d18de230c05981d30056108c214856495e74f7417c8117007a04dc9168af325c62a3405688c295e74f7417c8117007a04dc85e86bb0d0a500457980ad0156107420f81d3026231bcb05807300a64d8a579c1372c0604b4098801f084a0302578c13715e22bca57bcc5b0a06319a546c41b083e1592542caf715f22a3429b8a8495f314e429e8af8ac1f0be41e2560d85f20e741e25217a42e0a1ab05c2f900564f7401e8116a377093c8dd5609873e063a637c2f918dd581e3c08beaaa4701742249522ac0b1e1c5f15603826e48b44615601825a47749ee55ff836a07b2afec7b511814e0e21093829ceb39d47df55f98a7e23125decbc10ef62ef257bcb0315ee14fc543500fabf2403c7e255f98e261c447f743f187e240da63ac6bb21792f7e5df8ba1066e2dea090cbdf024217642f28c74a81b2f845ee8b6a97732ee42ec85e516d12ee65b085db177140de23787050d39374631185a89b071b541d0954e903331842f28d82843b0bc410e88190db9173e1ea85cc87df0fbc81b85ce98f30e7436b82052a9d2f7e0908dd10bba31e25b6cbbd16da17745ef44378c4a10da8efc4490cd610b48ef8f1a917f22fcafc8d969b970be408b4dc98102045a6e3d40d149531de3bd8c6898d72d842f08bbc98a331ac6284c6fa17a1a1406c4c6b98d617542f185df18ed31ae63585d90bba31ba635cc6b0bca37226c7cd8f1b8e17646e555f98bbe3742af8ccdf184e179465b55e397be175c5b6540d8bc2261a81ed40d207a372aaecc5030a02283a578c5030a022bc2aebc5850f75573e31e85a8ab670e6c18e55a385f20e6c85e868106394c265798a7709fa29d2579ca8115e613fc5804fbba612) (ReplayFast.packedGroup 6 0x29961b2836706d20f042c28a651506130c36c954f2bfe57c455fc59f1f0d2ae617c811700ea4da403e814900e60d941f883c115722a0e36986bb1506553a55cc07307820be408b807526d201f40a48365261631443dc86d70986553caff82bb0d0a4ef447043f191820fc2556d3e51db50e4e1c98bb6950b01ec96c86e919451a5e03e8697150a0534039836726d22ee2542c07306ce2a1434b807d02aa29cc53c85df14fd2aae55b8a690a062aaa543c39f073a02f2542c07306ce2a140a68a78950b01cc1b4836500fa1a5c5ab820102922a14589860d1fdd2a1603e85df00e60d9c0a68a7290a71bbc18a931b00f51a5e17c81170d761b4c03e807306ca0be415d803d0d2e01fcaff954f0782230234bc2f90d760aec369807306ca0a7c57888c10782536a03ec4c105f23724039832506d20d4c1b284bd09560d9c54488531b060e145b1820102920be403e80ab15ee045c04291dd0d2e553c1cf83c10ac62a140968a871ee11a5e73e825f1c010e165568ab7154a2abc55f86971572237429b838490a701cc1b48367097a2a245b184ab040205241b28353064a0be4169807d079a02ac3bc8bc915ee2ac45568ab715561a5c23086a910a6238a5e4c07d00e60d9417c95ff010a045a5e1c44708152d8e25e820100e60d9c1b482f9022e02045448fa280fb0be403e811696ab094c7dc43eb9b520faa532d59116aa299466c4b558a0614046624a7b96aa29ec28084fd16c52d5662f8c6709fe2dba55fc7870efa33b254fca9f05122afa57bcf991e5609647774a7b95ee2d92532c4ff19951a5e55b8aa5156a1a8476d43f9885200aa100c07306ca0804259836906ce36b40a4835305f20fe400c801f004a12fc25384bd0b0e0fd45328afb026203643428697057607b433c8a7a95f70e7c1e64a6589d2139406c43f98402129c6e5820114ca2bec20e83f895f701cc1b4820109660d9c6e58a650a5e10a41fcc6d30d1619fc16d86d705f212f415d83f903fa2d3a532c20114ca0e8417c87a707992a0eaff82ba94cb01cc100814905f2299435d82b3097a161c1e6867905a608949854a6580e60da41b382010966372c9c1836506a60be414f8a6515060aea569c24517f92a0e34883d90d2e00f40fe87fa94cb411481b420185f2080408b43f18cf24c2a100c07306ce0da4295932706ca00f4100834f843e57fa100c07306ce0da42959327007a0d942508479097212dc1008425085213a406c81fd069d0806039836706d214ac17c84b7097211e42508d83264e0d941a9829f0a5a106c20e855f040204cc098801f004a47741cf83f51bc24da48448e511c8238e42ba8afa8403106c01e807306ca0364100834f8a3e55841fa8b4e840310740fec03d00e247ca0a4c07306ca0d9c1b4946d02920d3c21884b30a590526039836706ca372c10081fd0291080601d910c83fb0be4039836906a60d9c1b281fd28da515c31c81330262007c1cf954f0cfe0aec8ee83cd07e219c4143414995a60a7c17c807306d20d4c1b3836503fa360ca369457064a08040a48b5514ca36e45408a6f14f229a45418a770dde0e44354877d27fe2ede991875a96ab05240398dcb010201fc1b483650c720d9cafe8bb882930a7c17c807306d20d94a2b946d03fa360c6e58ad3040218e4afe814900fe02046288c7916150526039836906ca07f46c18ad3053e0be4a2b946d029208061cf94510abe063a0a4c07306d20d4c1b3836503fa360c6e58ad30c7257f45aa81492a9e0f040a68201010a12ac5438a851dc9052636c8a851c0639ec0a48e12961701b40624ad380e60da41b286390f7207f46c1946d28ae2b4c039836906ca18e417c83ee840301cc1b483650c7257f46e5835306ce07f4a368131271a2eac100803d15e201c40e7802b15eb33f406c846709852bc601e851f0115080617c9327044a0802569c39f15a343d42c4420195122a1c5ab8f3f1dc507f60fe807306ca0be4100811700ea57fc993807306d20d9431c82f905a608041e68367022e01d488681fd01021ed41a78bb9159705349cf4a8b9d12084c7744a8995e24c22543ca89150e05049aa42019b9607f4039836504024c9c0da803d03d905060a281411e5d2a1e5438a8b023629dc3c38a8095172b4c3c38acc950f2a1c3c38a8a951329fc568811b15110806039836506ce0b4c17c82db053e45541b486392bfa0fbc0fe8bab28ae181c1a98325079a43dc3bc80c118f22edcaff820105761a1434f80d902322f0c5788aa10cf62c2c58985db153d2a8647188dd11a2210c56592db162a2a848ef8af495972b4454991df15952f0e5408a6f15060e4c3914bb780fa3142100c2d305b608025d5c41d085618fa100c20101812d56a2b8a8d28d61592579c46708f907f6039836906ca515c0fd81fd07e117468ed82451e450fc6060807f1b950fbe3dc83cc87d72f645e184fd179101ce17c807305a60f1218ac39106290cde9fc88e2856f14f41cc93ee80f70ce476d407385f231d42e8833702d231bc579960f05ae360cad1940105f2433c03d83eb083a107c21083f100e655ec1f7407385f25004ad18d832c1e0b5c57985d118de0cdc0b490cf00f60fac20e841f08420fc41cf960d056e2d9c0398bb6856f0be4a0095a31b06583c16b8af30ba231bc19b8169219e01ec1f5841d083e10841f8960d0d8a)) (q (ReplayFast.packedGroup 6 0x528c23e439383ce075c362829f07250e4602881490102130c1c88070872748949e083f900f50e460368b0b1e963224211849908d648921a3ca8707990cde03882f9215d080614f954f22aa082203dc7052235014603893cf00f60be410082c1068e12f402882d7079901ee03d8201096601c4362807306ca0d9c1a9836905f242bc25381e707220e4ca44833721a22bec098450398ba140c63d43938b5201c425e81490b1e04821a3c0710b1e080417c84a7022e12f41a391b70b9a195497f405180f60804259807100e60d941b3835306d20be414f90af094e045c0eb81e707220144868858909de4b8c099839f003e0824aa74051a70636b457d8b0b00a20e84337867687234cb405983cd0d2e162219bd3830fa101ee17c8201058201cc1b3807b16b60cdc25e8b8a866f01cc1b381490bca2e4203dc07b04020524039836706a60da417c84bd079a0e841c88289066d0e467d5839107262dbc3bd8b7087270e4c2f28bbc872717945df4391845a2e9219bc22d16b90c565f08b6b0bca2eea03dc20109660524039836506ce0d4c1b482f900f60b045b98b5916ee2e1c5c283cd07422e243bd8fab2ad623341c942c1873a0f3203dc14900e60d941b4807b185a33ac2f284bd197d01ee0a4807306ca0cdc03d8ce50582129c66842c1829201cc1b282f904020d4c64f86ef21ee0c9457d8ced18060c5442385352bf101ee19b807306ca0d4c17c807b193a307416090f719450b0603984b306d20c943bd86e911c501ee19b86ab0a0601cc1b28353064a0be4377807b185243dc617877b10a64b6446e884311d21b1a03dc6ef053a1b2c355850300e60d9419282f1151a0e4418a88471092239403d877b0bca2a3c6c184a703ea0b0407884bd19652a3e0398365097a3302546c201096601cc1b28369064a0be45558a8d151d2aae10082f907420f32547cafb18092a36377877b11c7238c96c433789660524039836506a60da41928c231992326417886ef155633343bd8a8f066e2a344234aab896601cc1a9836519320a740a48cc90d96080419282f91b06129c57d81f519862fe41c8831501e2529a547c4b300e60d4c1b28c9902923324350836900f6238e4718a8d91a20e4a429cc1d10a62fb219bc13f25b5080619b82010f7212cc0a4807306d22a346eb85031b612a3619b82010f7201cc259836506a60da45468c79151e140c6d784bd0bb235ea547c7b91ba612f42ec8d9e951b2a342818ce71a0208b46a94a8d998e33ec1168d42950b1a943508db287270bc425e86dd0d4a1a842f28d7c866f1ee4039836506ce0d4c5d18b83066e08b45c7433780e60d9c3dc814917c201c463c8bdd279e2daa100c7b900e60d9c1a9833717460cdc54282010f7205240398367045a2e3c63c940c866f01cc3bc832507260cdc54786ab15561bbc76d88e311ba234442188e9062a1e9c3dc8779029201cc1928a8d182e1b1c6ec4a8d8ef22a32555c337151e1aac1c982010f7201cc1e08779029201c41a982f915561b5c63c954f03ea42bc08b81bb00be2ac410e8d5095630a246794aab9a9e3542547c7b900e60d4c1b48d530f721de4547884311d22aac03983690f4e1ee46ed4aab80e60da419286f1062a4b6c9e881190a66582460c4a8f866e0e4c3dc80730ef205241b488cd23be375a546c2f10db90cde3dc807309660da46d987b9096601cc1a98d4307261ee425981491b6201cc3bc832505e21a8419b8eda87272a143dc84b307263172542d3cf00e10e4e039835306d20c941c946c7a5b64f4408c85332c110e4e3d387b90ef2161461f83930232046cb048bf2872731f496d86f11092239496c8c7a84031e9c3dc80730ef212cc1b2836706a60da4192858704022e0c66390d1023232746738ce907264c6c96d43938d562a12100c2f9097a01c49e79137022d02f60ba80bc83fb0e843b9414980e2130417c93cf022e44dc17c807300e212e425f84ad02921b145cf836706d214ac1a9832511821de45658bc517962f945f18ba3178e1ba48268537072505261d087a1079901f637e906c80eb3fb40ad8f0a80e301f425c82f9022e0524039836706ca01f499380750d8e08041b484b3096e2bc45798071039e00f40fe93b911f6140448e434f807a0d3a0a4c20102922a34547824516a92a3e03a807306ca01f425b8b56951b01cc1b3836500fa4c9c03a8a8304020ebc0848ef9151a2ac455a8a8f04160a6441490cd0bbe2d5c03580851d1d2a3e1b28ab5156217845474a8d840205241238f2a950700fc055407580e60d9403e9369264e0be408b80752bfe147c8ee9561010212849ae8b4e8d2f107c20d839f074215a21f8cabf1fdd01f634b820100e60d941b382f900fa045c1f58f0900fa01cc1b3836506d22aac03e807306ce0fc41b48a8302a22a02541c60d02a229e2532c24717f90fc603e8697029201cc1b2836705f2045c78683eb807602aa03ec2f926d2045c0a4869707d63c3403e913687df1ee433c43eba6d201f40a4807307d60f041f843eb94ca0be408b807526d201f4100807306ca0d9c1b48a83261631441f786d72a9e57fc54683eb14f618342f185e11b452a36123824d1ef1299617c811700ea4da434b807d04020524039836506ce2ae492d8a6511820f341cf83a1151a4c2c62895f10b2607b48c14a8d8166106c20f8ad11519) (q (ReplayFast.packedGroup 6 0x1a8c6d3834517820ad45ff46a385f20c949328d9510722ffa1dfc34119820c7c68f8bf105f236941df883906e6306462c43bf868233046d2831f1a3e1a8c46788b11ab6362c3c68da70f7e1a847e4835906e235045e085011db50d065f88da5063e347c35188d710b2233c4588d5b1b161e3417783410d4e369c3df86a11f92067c5e0835b1a820e1c37783bf048e1c72353cd8d0d4d0d061a183411b4e36345e04bf19b162fc46ad46a39ab6362c3518bf183422d02351cd5b05de362c3c693451afe50043518c59184633042f08d9505de1b7435085db1b42369c6cd835d210e35041168cf88d47356c177878d279e1a8c6ca431f9b4a362c6ad878d241e356c6c5831f0d4f067c5e0431f9b4a0bbc353831f119e20cc15681bb03422d04577936f18b22fc40de8da11b2a33043138c27814209d218fc325067a0cfc1938bc11b4e350418f8199182116c629285b098474d142f08d7f1b2a07949934a7f824a0e9453f4a8186be2a0260dc1d92751306693285e11b29305e17e83c4982b4e140b54c0d845a35025fcc389077d2fc62f08da4973f0bd41b283c496cb1adc5cf493da66a02623bac05b07f5193e90a80c48abb038406e892683f31e945f881f904de19e2143c20f16c907e61d087a5079a0b1c0fc80c90aba1dd41438c888abb196c6ef41f983f2196c1d087a5079a0bf41648bf106da0dac1aa864f0ee6155c2a8886317f2157449e4bf3829a2fca49ec653220614b4602894f0bb624f2602c15102723d425fcc3a10f4a2fc41b59061079a0b240fc864f0ee615442ab830117f2440c49b8955033a28c25fcc7a50ab92fce09c8edc8c9f1964327876917e6063a0fcc3a10f4a0f34180906117e20db41b587750ee24d040fc85570ab61a045fc4bf3a3121576316867883f31bec37e87a50eea15745f941498d9e07e40a44c0391a2483a5fec0ed27292fe642984c697ef178451b4bf3885e18b433a4bf18f4a0f2a102c665040a19aa5e6c5f10fca1f74410952f0fe52b4e2c985cd07b200aa532c3b502a64d82464ca6515a623247784bc9979a2f22265c4c521f2132a5f7c5fb0862114498a911b208a41ba54fc1fb153d2fb60d6951497d336ec6de87891ac12f9620485c127652f7e97991f497bb10f42b98bdba5e64dfa5ecc8b322b10fce36c86d707e52f5e12b948497a7370c6e287891acd23de3c384fd11ed2f4616282c9024a063a5e6cbcd195e1dec6564bcd8f061dfc6754bc999de32c43c48cec978f0bd417e81ee978b10ac20e826f174a18f25decba504de2eaa5dbc7250e62446a5d2c72d0e7e446a5d1c3b50af62eb221bc43705252c0e1208b02971f10149114b8b8dea458a5c3c433016503ee07d958896ef32d468d833b1aa92dce7ea883f257e14225b8c56d09a24a7a5b7c4ef025d2d8e12c8f9c908b21149f94b5788d24e8a5aacb5517d21e145e64b558f061e345e84b4f9c2a063a02ec05d0b8e422a585c44f27092c1e2dc8b0385024ed2430c5b905022182580d56523b501e603c924a95ff17c41288f6295ef15e422e4af1abe621ca561c2451586476a568d2f5017d2afe396869c95731134338917e8a3b1474a1148838d4a57e444186dc95630c048464aad87423da2555d51316492a861d491a4953f0ea4a6c4a8f8d5a0cfc1564a8d89da157a544c375218123be1b89034911314fc1cc95f927de22244774a858d764f32540c12506350bee35d82fb05750416082933094ff0d8c9384a75880a4b22537c6430ef21d4c3b78da11baa17642ee8dd90dca31f2535d0d114f929a6268856d235d244e2c2913091c712d425787c4909304d40b54819a122031c151468d9892320c3bf87890f16370a345d11d292919ee03b8e628aa710f4a424437904e41ac8cf4395819203021c2d28920b90d1e452833784f64f7a10ec9130ba6246a100c5d9147907d6002940a82930e54076883a80e7154c7b440718cd21dc2036caff16021dec58140519b9601440a4807100e60d9c1a9836900da0d1c19b804d03ea077c3bc86c5064a009c20e84291802214c09990d11092251c4aa8957128224f440c91df09fa2ab20fac04d00e60cdc03881e703ae077c1a3806d078201440a486c506ca0d9c1a98369064a00ac0fa86d70d161a3406c8119040212dca029579043a05345b6421d8dae38040a88b6c84031b543dd868b05b61b643bc852b0986020421b85a90c0e4ccc143852b0daa1b645448aa11c560e1433d8a9e83eb01cc1b3836900a20cdc03881d703ce013401581f500da0c941a98149068e077c25b852b01021de45448acb14ea299c5408b0714fe29bc76d93e523bd07d6039806d0782553c0fa82f906d20d4c1b3836500e205240288337009a079c0eb81df0d8a0a7c0458af501ae087434885a5040202e491892e30ce6382210ecaf501ae022c34e84f30262017c05c80bb043a43dc38286171e3619ca10ec1bb0f761bec8c494050ef2238c53485e5150a33dc65d8289043929a66298c31187e08b461448e39b3a30c4672822d1aa1195612382531de50e461ec85ac868f01cc1b28367018e0faa100c6c5053e49b4100406d868e01b417c82c100e60cdc03886c506ce0d4c1b483cd05ae0e7c1d083930722119c32a80d8868f0be41a348ad94d622b4534485387ae1074296847c9093252c91246c7979658145f04655873e) (ReplayFast.packedGroup 6 0x1a6c09084b12415153e311803f03c20b44032815b062a172c01e801d0032169431786bd0e921a5437a86f9088e153cabe930f118605c45dd43158e721eac0b983150cc3053c42c415b82b600fc3308f068def00fc6f8466182b601942b582d1005a1c1c03ecfe300fa3f9220ac205217219920adc623005a00fc01e815b082a10142acc0c915d1142e46d8ff8882b1c1c537415b85a200fc78482d1007a3adc032856b05a200fc2028fed087a2b2c685407d89a24dea032c415007a01dc0ad807d0dee00fc016870714de105403b815b0a1601f437b82d103ce00f401f802d0c5e18c431184050ab23c2c78284d10ada10f496283d100ca346c43980db16e5156620285590ada36122acc0750ab1172e36b86608a171874317862322ca4c5c2e5407d80fa1874311869b0a15056e20a86f7007e00b400b86230e0e217c5ab8f0f1ad2056c7ef8a6926ee3fda5abc405225e4b246c288730ada1f7c9778f0b26ee3c1242fc6f7082a00f401f802d002e1c1c42f930f26ee29be7458eb911b7056c534485f882a1bdc01e803f1d7a4b24ab18e8a8def1054168803d002e188c37b885f26ee3adc2028d8518d63fb242fcd3f27623f646cb876f8b723fc237bc41500ee01f42d2861d0c461bdc36b85cb0b9a1144102472b829a43a237bc4510cc9172e30e862f1832459437b93a2882b10541688fe28a171134332441585a2007430e862f0d7a105423e8465085e142c2278fe48a17172c20a803f0c46134423887071b0a15bc7f587391f7e05747838f490a15172e35e82d1082a11f4231803d084b4d74987441585a200f40f0803f005a005c35e86231c7a3904783815b0b96105498793771fca10949d187250e55109600b8019091611bc21283f48e57134478387071fd615bc8d745cb8b960efc0b983148b971ce41b78ab10629105601e8eb5007e3c1c7208e3d003a187431785cb1f7e1ce439693a3082a13149db84c28b9700f475a8e411c7a0b440f3803f003a006430e862f0c622ddc2e593a30e4a15f47f545cb864a3c1c20a846f09e205c42e5441588fe11a4245842f1fae10e4976841510bd1a6e36b801d0b4a1874317866d085e1bd428ac4eb2745144627693a287d31444290920485a30b4400e861d0c5e0fa4217851d190e14542d286bd16ae4114347c6d309850fa631182d10e5607842d2845108964ec464383e921be1986369812087d3114422593b10c460b4401e930f089e1094395873703c200fc00c862f0d7a048436993a308de12942948d85026e0fa43308f1d29ae3cda330c6611e2e535c799466194de15cc79243e9807a1af42ac83e91d7e3f8446d8fea8ab33f9475c88db1fb50fa653785731fd10b460f3803d007e007400c85a50c3a18bc31886bd05a20fa42ac842f0a3a2d5c822851505ba0b2caf245cba1360cd22acc44b08150fa639585a50d7a1b4c25a93a3208a12a423743c9829a37d2168c7370e860b0c85982d1059a0b0c15083c902d21dba168c2c30d360b44aac84e92ba610bc2928521022e131c2ac83e9093101f60f3803d0c3a18bc318866107fa01f416685cb17861cdc274868f21412f0e01e803f005a1c1c6f28df11c8a056c95891cd0fc638dc8399071284239322e5c2a1007e172c39c87370f3605c43b7c3351c5d172e16686f3007a00fc00e802d0e0e1dcc85088350d1e133c72f8df11c8a05342be91ae80fb198437986d503ce00f40f0803f003a00b400b85a50c3a18bc31886bd0c464e8c03e85cb0d1e133c278876f1ed21dde1d68f7c8ee3086454e476f8e0e1ce439b879b02e2230c7e783351f863f0477f8571235d1a3e8b2840a8b971bcc36a803f003230b43b792c10eee46e439c87372afa172c0b888c3281901f636a807d178610ba330cc870c5e1a3c37986d503c2169430e86bd0c4619849d1468f8de6169430e862f0d7a1a3c3b68763190e1dc2347c61d0c5e07842d286bd0c461a3c0908c2d8f2a42cc16290a08d1f1b5400e868f0cda01f421746618de61984681876f0eee172c0904661807e007460c8c2d0e721cdc3ca81210cc210bc278817111860c52616c6f30ee20b4c16285cd21660482615cf6918470b4c2e690d89833005c22483f508d247da3b8d2d1003a1b543b8807d25992d5e36c86f716ad172e16987650b95304631587a90e952a7e1818a9e981b1bcc35a87950e8d0afe29b88e921464fbc15f932097ff0bf487b4bf98ef61ba496c4bf186d21ec417a9534978321545fc4b41873a3f4a57dc6b70b51235e4db87891369023e3cb90a08043088401e808f00420be40f44859829a0544781404f809e53b23f3c4ef089e3a0a353c2531d9e455a061c39f073a030a076c0ed071620ea351c6a10f0e1b7221bc367218d0efe3d68ab085534c7415640f78d76347c07b8b410d72037c6bf40f7897e362c07b8c11055206646ad42a98d7235fc35d8d1f01ee304435a8da70dbe12fc6c584ad1b0203845e09403110a20cc29c85630d6e36541df8cf905524ff43f38cc085530aa47e187e7086d03de36f86e101ee2bec6ad40f78d7235fc35180f70d6a369c35d8d1f0d6e36541718a8f038231649b48aee8d4712b46c084610d6a369c25f8d8b09fa1a7c41b888108ed10de1ab8c0d19810efe1ce830107990d062f88436863f36946ad831f1a3e2fc417c834119820efc19292651b2a)))) (q (q (ReplayFast.packedGroup 6 0x337a670d18f21aa231a66fc42b08461b9435c8cdf21a6463c3374cdf937a279c4f480df098224a2668ca3f0baa282263ac9a10ba6266210eccc5044e1bdc6688201010608725ffcbff05fa0b04337420198ea08045004c758baa31d2668ccc50dee0c1411282d325ca1b9435c868122d223042d98401083a19dc46387732866334466f8ce1199a12fc5b98a2899c317544df80df125612fc5b989fe99bf27ec2ea8a1099a31b9435c88c1044e020c04288f9120a037c4864ccd938e332e6658a10998b1bdc66285d70bb6177451e8a01118212d44e38a110982332e06f8930998b26042ea85d312f2262425a88c1193b25d463fc97b098232725bbc33b1efd1bde3138b7718fe217c3138b7718fe0f641ea86770dee16b436286c3198a176c60c89cd142e102c0408cc981be24da662c5b307aa26244ba897b0bb22e9c2058081193b037c4914c198bb6177450346f78b4e189c2d98b7718fe30bc311840107b20f5c37b88c72156327460c8cbf0bb608b44f04c9da8ba0bd487b4c3189fa252a616c2451e091bde5bb862728ba16cc63f8c2f0c461004011802707aa196c61682f52a6a0d4c1c986f71c7130b660c85db14a230b452946f78046009c1ea83931c4e390412283ff1bea1bdc6614b778c46189c2d984010856108c95186771862169c0ef8cc519962ddc664866e96ef16cc6638c3d07b20f5c8558bff06f632745bb4ccb9862169c33b92a30c46189c2d983d907ae332c46390ab1202240c11689069997100432d8cca998b30c433b92a30c4616cc200842b08460f547cf8cc50cde3324665c91f123a1dec48d4cc988020f546638cc3261e17641108a5114a61dfc16089f4998b077c2d386230c4e0f641eb83d5215633146638c3d04863ef45ff837a987b30f44ca4cc787aa020c2054cc587aa42447828245120130c633b92a30c46189c2d984010046108c1ea822718623e0c7cf8cc70cb63312663c3d51f06082c2d9842b083a0074211866f04f64b9484282fd1e0a02bc0418cc3077a17644fa4c31844e19dc95186230c4e16cc200842b083a00742118c31198e19bc8c78bc904c202bc0418cc3193b17641ff8c9d1f7d09861308eff1de609547754cc7844e196c86a8cc707fe2ddc041891d12361e244844c3187b216b43629455044e19dc95186230c4e16cc2008c310cb6331c1ff8cc90106281c504878917fe279a664c401123a246c3c48bff1211331e113802308463e847c28cc5848230f44ca8083018130c6113842b0046108c33781fb25ca0a1417e837b17920c8ca2792170106330c61883ff04823e82661ca0714121dec5054cc187aa38e42dc8e5c997f235c4d44cb3848632be1ea8fa90b723e7a651c3d907ae32bc4f189f706761e0c4e78ca314a932be1ec83d706920d0c3bd89bd13a627e4651c6c52155306660c898a993b29441a189f490bf217c47f4c9987aa3ef42dc8fc698ff0f64014801d0c8231f635b85ac98f313040434c758ba6281a639c3d507b2172471c8e5d0b72290a638ca4b1486317e2ed8986989310741ec83d728ba16b48f64c4188561074859908d0d6e18da343c2c30d0e42325e2cbc5148d30f64d085d9133530c61ea8f8507fe3e0a617c9a11336176c4b84c2d8efe27d260cc9770f1226225e2ca450f1227c25e1ca470bba262a5d3c979140e176c5014b7793ce281c3c48a0896e715f42bf8fe296af2934525878913e529be3798a4f0f06292a534c9c50f0a2742200c3d508023f82395c7f720d656ea08ec30d023910062008f111fd60ffc7f5872b26e1236e17e82c0911f09644cc407d885201f242fc5db123521662148423111d1cae200814d1e211a6e8c891448cdb438c4bb461d937a0ccc4e944019fd610047d543298652264c19789bc86530ca4193898e880319b430e83d51fc210ec00e902f285e3fcc200809110ea433406394131d7d10061ea8fe108023afc1fe8e6100ee108c9c2466d8cf219b230ec3cb1f920ed4484869b0c3a250a34dc0a10486264a336c0770d3619b47308bc48def031c205469b923219b434d841d07aa3f847fe843b08b221d486686f711223e3c06390671d7d1bde0508247133d1a6e1ea89191fc210040638ebe8cdb3f241e583b513e518760a78fc88b97082c08480868a9f0f54987948a8a931af42d4450b8b72253a282c44f09da48ca0f1c1d303c600aa168c2c921dd0a96aed8327067e2e9a0adc4e92bc101f6013812f06be04d203ac2a501ae4e8a032c2c7217a4e9200bc0170e720b4401f862300ca00b6330802c80cb00f401f80c8805b05cc53e401782b60b4401f802d0e0e005c0328feb1fe6142c7884065802e00fc168802d0e0e01947f28f071fc615bc03e4065802e01941fe82d100ea21cc18a8af71fd901d638386230c6218bc01f81e705a201941fe8505007a1f7c7ea80750a921cac75b407580ea43a475c45498e0e05347e845059e163c2421e84d10ae64b146918a2d10e63f545b980e10a090c5621e9476802f00f40328c870816005c223848f0d360fea0adc2d10b1201941fe82d1007a005c30e862f02b61a6c20584472a09056e2b5802d0e0e2f0c37b814d1c8a383426b91ae80cb0b440f0803f003a005c2d2861d0c5e188c032815b062a153c16182cf2166048433690b9085e15241fa454f8a9e1cb431181e100ca056c2e580192746) (ReplayFast.packedGroup 6 0x57140de81611e764c0c7c3494396e6100249dc0f700e210044a18ceb127625544a2878b0f0a255c4ac86b50de61d124a2c93b12aa2514460893e928b252c49d895519d60f5c4a2892119de255c35a847d129933be153893b12aa33ac07b894300e210041ec83d70e0e1dfc807895906fa42ac35c894d81be251a4a2c93b097e255249dcceb01ee250c2008029003a008c01387890f1a1e0c4ab894b12b2254c3cc86f321ba24ec4a68195124212f42ef894499d703dc4a184010046108c6758cef12aa1e343c1894b12b2254c6c88799018933be07b894319d601c420083d907ae1b4c677894b0f0a2564679cc870e5e3032677c0f7128633ac36983d907ae146425f89471242321c3978a8501be24fa675c4010852107429689570a5e1e2425889548cab19549d78fa6873b0e74acc4cd192e217844cc4bab8aa242da42fc3d907aa2eaa1aac85f122903de1e5802308460d541b5836f06ce334417e80f699a301c4668945d19d619e46744ced931628242f18a3e99d7015c7d38f8b0422261a674c99f147618345264ce19b8e28ea668c3d9005200741e785a9056607a21aac3550046108c6688cdf19c203de1e682c101ed33861ec83d5058e0bf42e68c7099bf01c433c4cd191820c04859838107360f321aac07106aa19e44a9435580e20db41b283550cf229344e58cd101b624d2668c401097e418452583a10ef6293a1aac02708520d54099836d083a14b46024cc58d7e11f2661c9a7124a037c4d64cbf87b20f5432b903e99473efc1868f4e98ff046c7a341bfab8606f40df89c698e731cc52a8785146531ce3c5877f1469317e3c5878d14a1087610e8a510f1a28ca620c42b083a0f6431e863704d631f25f8ca530efe29421e3c3b9077a3e72130c78713d908763c4878b146107e60118423073a03de1cf80c480e30f641ea8071043a03dc0fc862b0c46231c1e382610bc2177c5d2ca0321c625e2463c3d9005200741ea8a45147a26842e490e30cae26240f689b5037e0a247b94261843a07e4311862b190e01c4215841d07b200a400e842307aa0f1c2f088c70daa1bcc80b8ba5218207c41308bab8ca61722130c41d003a260c4cd822704c2020c05748c78c4618ac643840111421e0c3368bab13062fc4463867697e30bf4014801d17e207c49724bab87b20f5436b85cd174a277e163908e91430f641ea8a4921c62632336c3d907aa19b44f843c78c46321c20083d907aa28dc36b85c90b9a194c5d282c705a629041e3878313dd07e607b821d00e210041ec83d503f222842e485cd0ca6277c5d585e1147e1dec5204bab85a60b1c2008a5114a61dfc1e689f496ef178c2f28a3c93bf08741ea83d900e203dc0fc88a10b92194c2e6840116ee2944529877f13be27d25bbc3d507b201c410e80f703f222842e486570c4e173416982d90ca610042f28cc30816277c65f8bc905123e841168ca31f3a2ddc2b584af07aa3e7c21d80230846117443988710fbe21741f28001018a4baca1a8ef325623e8a5bbd1ad17a629543c589f893bf0b4c87948a1880229145e28a470bca1dec3c38a03149228ac1d084bd095e24cc50983cd01be0bd44e441f981ee0874038840103f229145e28a4713061dec17e90f7149107e61ec83d503f2172237bc3d907aa28dc871898083f30f641ea90e30ca626244c5877b131903de10e840107b20f540fc85c921c61734973865321760b1c16990b3211a03dc1e689f712ee27bc4fc85e30efa279c25d89ec81ef230400e802903de100437b80f7147e26dc1468f730382273a07bc4010f161dfc51a8a410976178c07b46f793161dfc4c645a387aa3e747de8f7f1f7e08441ff8c7f12f107e646086d3043a321c0388029003a27240fc862b0c46436c35a8ba503da266c4c183bf037a2ddc4f841f9918201c44e48401148e07e4524877d0b4507e60388a47043a10ac20e86f713e22d9431f81f912291bde46089c908021e2c2d1ca2b097e12c449980df1425087603883d907aa290c87185cd058e0b4c6208dc70b460f344f94071843a1bdc5d588a1043a317c37b8bab189216cc51d8a4b13e60bf40388c8713bd01c6200842b083a108c31e8a4d03ba1deca2a8225149e0b4c0fd807098bf10ac211931518e5277e318899f0d7a2e9488d918f0df226cc11689de9893317c5254bab98820c044f946f7843a10045d586d311821a1c62086f70dc2312463a8a3b130e18c42ee8a4d140a1e2c25d8a2e98eb175c4c34bab843a168c450c5d31495168e2d18a4a8def0c1462045a3875e10041eb86db0f062d5c51d8a4f0c621b5437993e9190e4e8a10ec4010052007464386f7198a08742d18bab03e2436c3608c75193222842e98783148232ce36a86f32235228637b8cc50b462eac86d88a0993327d42e989ee98eb1bdc2d18cc51756436c63a821d005200740f885b306d233846598c988b47087466286f70b661004315826b0b46174c51f87890cee33844f745a3998a1bdc2d188a18402331c48d45a399be331410e81d904d618ac37b840107aa168c51f89c70f160cfc5148fbd1f7e12ec1ff8a008b473314372869f19be08740ec862b03761bdc30384010052007401180270baa16342d188a10f9a334466384bb123a1e2c9dc4cd199a226fc547c2e3151d337e2d98cc5043a09ac33b8ce103b21bdc4fa89ef0baa)) (q (ReplayFast.packedGroup 6 0x46c06e821d0972273c0708a18843b08741b8813701ba22ac17cc429083a14b4258852e843b0dc40cd89388237230406ec0f7080220dc1e48371043a0be44f0835d004e04dc21481330802146c3cc896d0236383465980dd0d820ee217cc3c906ba1a5417c829f0d8232ca41bccdf16ad0f261ae802706e204dc214821d026603dc038840107b227d41e48b5713ee015c42f870f0f0e2f144f688d512be0eb42a887730d0216a464c43c981ee27d41ae83710e8e32cc35e89ef0bc2174c336435d81ee0d7466f89f286bb1004038835d0f0619e4527435d880220dc07b8261004e0dc409b8429043a04cc20e801d06ba03741dc837311ad0ee61eb8cc50771037606e837086bb0dc4038874b01bb037428c83b8843b0dc407b80710802087413083c9106e1be41ae934305f20ee21e4c40101ee0874130837100e227d44fc877b13ee1be41ae934306c226f2130c97f1f2d087607b840107b20f5c8558881079208744fa826113ed0f261b8813700e210a420e801d0d7e14a41e4874a91af02cc868488186e204dc440904691ab274c09b8429083a046c7a8852f032212cc49448818852009c0998bab025d20de5f887890f0629523c5c6d50de6321c88d4747826e10a4a3c95f686c303844f442f988020f641eb878305f21afc23e851912fe1b543798c8721bd0be61b8813700e210a420e801d004e0be43a58acb01660d840998c0487930d840598aca85f30dc409b8429083a14a417c81370852009c15d8799025e3f3c1e48747137603844eb4747865631fa1e4c95d01c2258a17cc3d907ae0aec36a8c870e5d0aee50d80e113a10376200837101ee27d428d8519142e0aec06e893685771b0414f8137083a0f641eb82f905720aec397889107910d7636086f906ba1d1a28dc97f0daa1bcc643911b0d7e1b041dcca1701c227321b8c0710802146c07b837107b216a435e89e286e30ee41b88029003a07c44a6893b08021e2c1bb83c68f17146c34ac0f700e2278c200452187b250f21dcc401127625341dc837119de34021dcc0710802146c07b893b077225342908b5700ae0dc40ef81d911ae1e2451e860d134119d61ec8afa8a37146c4a683c70801146e28d893b06e201c41ec8029003a2bec93f451b80e219e4951894d080224ec5348371118225143c581bb077213dc4e58a2f14761ac4547851b094a20dc50a8a231102118423b43718d2a0bec34a894d077224ec07b807108020dc43c487830a422d5c6778a550cea015a290c4010a420dd446a43718d2a25341dc893b00e210041b889430a42235636088d512fd0dc60b38371119226824a1c40100e203dc5ab805714a21c4449d8f7f1236309c12689a08d2b253449d80f700e210044a18695138a2d5c10e805714a629445f8860d1342309c67c4a538d2a250c2cc89c512760ee4200894d043a146c36480f707b20f5c3c4878314aa42ac1e38cf706f52716200894d0d2a24ec1dc852112fe1b541ec83d7190e1cbc1e3497f92fe28d43c18a3092ff1e343c28a528d2b25341dc893b00e210044e285210d6a1a545348c0d0dca25fc3c2898c94df293c3c28a2e94d31b4c1dc83d907ae28a6343872e8d2b271435a893b077214844a18599129a01c42008a290d2a385c3a38377037d28a635a86d307b20f5c397911b181a1be453481c11efe0c9c4ed878513c927164a18599145229bc6768a6f14120f641ea90e3138929be1dc8429083a12d425d852694532534200878b077224ec66f89cb145e146c50a80df097e24d24a1c94d077224ec038840114de317c4a18a3f138e1e2c514851b097e332a62fc3cf147e1e2451e4a6f87b21484537955514521e3451e4a6f87b20f5c369894314521e146798a4087730ee44a649e38cf22d5a4a6c0710cf203dc4f943b9877222ae200807121520ef4200478f87ba290a1dcc93b00e21004014801d0f1e0ee43a5837506ee22ac0f886bd218629bc3a248ab80e21d2c1bb88ab0cf2267a455c831049a09047d34831929a3e2a1dcc78f127603dc038840118be2d5c528805719f6235c681823f037600a400e83b9078e0dc41af826924fe273c4f1859927ee0e1c30a88311156210c83983bd1f463bcc284948d2475340e52883d907aa07748718a3f0ba62f1246bc40114a21e0c52a807101ee2d5c02b89a31a02340c46b828b0caa09441168f9d13c605848234d038756196c2294d0180e20f64014801d03da50f40f44cfb880229443c18a5500e203dc5ab805719ee19d64d1867511ae0a2c67d45af8d8a16ba67dc24d1ee519d6038865b0ce933e60118423017e030432d934099ef01c4613891c99df0dc41e34ceb87723e723c7c78f128927162ea8a46934b1ae423e494387b2250a4a2ccdf1499250e35b85ae8f1f24ec03883d70e961ad43a286f906ea250c479878f128a271c51484bf126211f406f8a10928b0dd41bb8029003a1ad447981f107aa25144e289cb131e12fc02b91691192182c493897502c206fc79d8f831f0e3e140ca843b227d25161ba83770052007435a88f303e20c9417186b1128a26944cf899122d225c40df8f87055a17c44188613108622ac96d9073260526960e1894d848e3dca4a2c0571f16070c4cf48f387b216a23c7c6b500e21d14379893b0e960dd44e88377134a00a436d8401003a1e3c52788f300ae45a47ea8641131a) (q (ReplayFast.packedGroup 6 0x23f448f86d90da6243c441891a8e6b021405787270e661cec39a4529815e0214214841d11f614a435f878b08021cec3938355120a0cf439acc87123916c619d899086ab021405787270e661cec1ec83d7053e1a74165946285371b4cad742618de61ad48da40ed8a6e288a057c085003a107413080af015a0ddc2a7842900520f5c0118423004e0f5448493b9123218ac608873512361de43cb86cb0e9a24141aa829b241e1be453f91d3119a16c447e85651206428c486940301da243c47c84ab11c11d361308919010a107400e80ad015e1cd43cb891f0a9e24241bb8c1112361de43158029004e008c9dc86c11b1a22243a688f9121a1b9c46493fa8d4b23dc90786dd0d4a27021aac029003a008c01393b91236247c4838355120a239c90748c9871a233447483550eb51cd61bb90ca84c31cd4130878b92862442130c40104c2021448c87a91235098639a82610f161002130c6db04c11e2e04289490a9e253447b8d8d122224243bc808505de06644868905268a23f44678a7f1066241c19393f7037605cc1bb873911911cd604286b50e6a246c48884010a9e1e3448447359292021439a817284c3153c042878b04c125262a78029003a008c013890911f6067c9dc49438a9e242404287850f16247a48ec029004e007401193b9010a10a41ec83d7084632cc34e891f22820d547e148ff93d614dc4fc48f78d7e22261eb852508f9210e1ec83d5132617222d7c6b51235153e03880850f6224621aac5af13410afe52786451485022616d82cf176d021604288ff123202142a7801d0046021c04584bd098201c404487bf10be0d52044c085003a008c2a78087011612ac0898115098212f448e80710ef224643d28051011227844a184290846157c17886dd119a233c42188b1111223dc4e182bf13a1222621484230abe287451a888912ce0e7cad483c502320c9496d8bf913b604944a548f781c223dc4ac89d912920e6c1ab8fd292b3428ca0182bf12de27944ac81252b512786042801d0046153c043808b096e24324ebca3d0bb628da4c0c7b50cea27ba46bc9771316262417982ef0ba61b744c088cf079e148441981bb12ea235c15649cb936e32fc52349c79312174c4c045af8a6614dc390890e83cb07942d749c58856107431b92650c79250e4a1891a91af235c4c549a5947e271c19f89ee934314f447e4993885600740118423004e0f541028ad30cc9250e04289428b5f0f642d7498f87b20f5c14f95cc92c70e1c391493b93260cfc4c7461d927618724afc75d1d91245636986d50f790dc649a83711395242e5258a430ba628ea2e7c3d90b9d021648c808512392406164936a8e430f5c1ea810309310bce1ec869f0d421aa42d48a3c856b0bcc36e40898d5a1a844e6408581120214390894d12021c84484838d0112021447c80710ef210ac20e87b3095e246c48693fb0336233447d80df11d224146cc82b5279e190c31f8672811324041ec83d521c6321c04440fb95a20302044c75108560074011842307aa2454485854f0112257c07d8a9f0cde240c32288599fbe0ffc7f440fb922a1d441eb802308460f5447e885901f6243c1ee853f1fb5257e369895e8e4301c41ec83d521c61ed4390896292ff080437b8a030bbe2912390c0710f721ed417e89010dd21de41ec83d521c6321c014801d0046009c042891512364ee447c82f30d46233447482b712e223f4481839f0e42243c29b93d1033a241c1e2835711f525c632292e0920301c4480807107b20f54871891f0f3a1e8c4a68963010b0f54042494d80520074011802712990216042840a92c72454485895f8bb2246a4a6c9092772068447c49018f4a247a464c8c912012516215841d07b2235435b81dd2b9d250e2a7801d004631e404545398a72289a49dc33f065a26ea496c32d13b9235e4ba833f12ed23561ec8c7c915700c4667442789ca109a440c42d257901ee1d0807a857f1df415f4837886a506a3e1c34319a50ade3be82b68f3311245f2474781ea31ba3a2c58121c10efe35a83be80bb112402e472f864a2dd234ac7c320b102d605a94b28d0f197492744278d26109a2f9c2532b25157601894368a5f10fcae3430f84a20c3a28dc4450be5146609c8b5087935774a5043b987b20f54871437181be28520e1c5d9130506fe0df898112ea070c4b8436187ae26921aec62705f307741e742bb92aa036c49b421d86a60e4a03dc42b08520b5c1cd807a8293262c2f08a3e82370a7c369842b08521aec88d870506a62a1207bc6270ce903b617683d907aa03b40a481f7122a438c47f40dd87b20f545d240b38aba270406d892c80e3100407b837101ba087408d807101660be425882ba85f31004038894d06e21dfc1ae40b398e627e44fb877d13d901c608d821d01ba1b4c1b8813701ee01c42008429083a0f64014801d07ae009c35a82f907721d1c88d872f0df204cc1b080b3079245a433a9358879329bc4f943b985f2037436983d907ae28a417c851901ba12fc08d8371026e03dc20083c716390d860a68eff02863b7217cc0dd0d6a0dc409b807108561074211874b0e8a4624602421d81ba230407b83b9043a26f44fb80dd06e204dc038840107b20f5c17c900f06fa42ac35c83608773037435a86871965087606e8371026e10a420e821d097214bc455837106bb) (ReplayFast.packedGroup 6 0xad446788b10a7a16b436186c51426159606f89c88a7b01c45db8a470ef20f5c9d181df0dce27241a4871c87bb3e841ea83d90c0e0f74352867521c6091c61e43dd9f4214f403d86070ce639041ea8fd7190e01c4042842b08520f64014801d084607b40f8820b21c60bdc4bf87a90f6a1ccc3d986bb0b5e19bc88d930f03f61c1403f83a305be0f742ea899b0c1a291a1eec07100f61ecc3da87330b5e181c37b893113020f740ca8a1f12d21244390453d8c0e0f3c7c2859f111d127e0b38c0084cf054c133809886c326244da8209851a27d203dca050a7a1a3c03d8a0500e202142158429003a008c01383d50da61b7c37184bf094a1e7c3d5911b261e210c4c98705011a176415f81fb01720e8c856407b86c201c42d8868f0aca1bcc36f911b04121d8403d87c084130f641ea83610b62108c34780710de61b7c88d854f0b9228142ec930f0046127c15f875f0412131439080c484130214014802300fe082224fc3d907aa0d842d8868f0aca01c437986df2236153c2e48a05261e16a43e0861d093e2d0230ec01d004618722d4c3610b621a3c03886f30dbe446c2a783d5140a4c3c00e80230b5248e430ec453011916a620e868f06c216c403886f30dbe446c1ec83d721561e841ea85650a9e1724502930f08524874042801d0046009c0fd808d178602e409a861d150a127e62085a9093d1876042861d10b20df427f8fc090b305b40b580a106f51bce29e8a048d1f28141ea8e3707fe38f22d8c6d90d1d15965028565223616c435e82008acb0f5c03883d9176e108c5028361010a10a41ea86810de616a44c98843093e13142ec82bf0172159215fc2bf136517661ea8858893f0f54987808500fe24421b0ca05093e0f541b08e3712360f6400e8023096212cc100930f011a1b0c84c890d2235127e1ea83610bb238dc48d80711fae292c35c849f223619147ed8575145d0d8604283d907aa0d8425c930f00fe24742a785c90241247648d8361190e12e448f911a86c30f5498783ff06c12436038842b083a0f64392863d0c6e07742d6454f923a01c21b0c921003a008c046891b1c7a1e3c038842b07b20f5c1b089450d86153c3e2847d00f60bf41e2836b0fa242621b0ce3d0f1e10ac20e863706c23f9a3c7c07107ae1afc23e872722350d863038e3d00e210741ec8ce906c23f8ca4f890d0f8a127c1dc878e86c333a4038808509ee05441b087c51216254a490c07107ae12c42c3847d123f1b0c100491d8eba264a48dc3d51c7228141ff8e408f1f1e3c5114919a51e0f92488ca3b18ea290a487ca1709fa2942486c08506d62cea485c36b206924263528902920f07ec33444ff920e28644ab84ff1465241eaec8c31128d2416040840a8acb1594928849892070f641ea890b21c633822a4c3d90a9123f60d0893281db10a4211855f1f8628bc0768a4e91f7020c11446f985421be42d848f993ae17842eb8a4491ef331c04248e78bc22902470c9f5051e2622464c3d5081502ce0598947127e037c49048898d7a0f64014801d0b5216b439c863123d516c636986b522350ca619489d30b6226ea441c9bd12ea0a344d34857810a0ddc59d482d905a24fc19589ba905b0cf419389408c8b10a4211875f0abd0aa604282a90f1627444e489270c8a06544d380b912b91e2e3568a8f263a1c72154c9bd12521ab417382a90e391d363c589f70e9a26f23c5c78b139e0cec4d1478b868624ea3c2c82d1f7d1d6e0b095d48e6b10ac214841d07b20f5c361847d07221a74a4f858704421c143df835700f60f12352c5210052007439a453f92f627a414689ac8a7b1764525421d8046009c10e945c815f1af4057420187b20f545bb820112fe1bdc87185df131114e629e8a350a7225ba29ec53d12ce14dc4b2453d8a7a14fc50e42e387b20f5c17145d987b20f542f285d90d4a261a3a6c2a7069224ea39ac1e9079d1a968718a428a9f10a436188528413082491c440193ce27fc2a78a070f1a10041778029003a008c01387bf033e06640d08b6912c224ac6c68a7f137e1a944ea88571171153e4f387330a9e282a399c79d00e11a8e4ff86a313cd16be4f389ff14161e14200854f140e16bc3df46a3834224aa2d7c9ff141600a400e8023004e16bc4fd88f7033e2da22d7c2ef0f0a0214014801d0046009c9a2819f119a2da40cc896114fe2754ab580b91355153e3c284010052007401180270f5228242a7832506860d1419f832d132a2da44df89d5277624ac0cb8a8112c1153e3c284010f5228242a788eb11621ba482689fb034212e4495454fa7e20adc299853712c21c844fe45298a5201c42a78a0b13fe27f429b8a090dd201c43bc8a070f760bc465f86a3135623341cb95948a53282450586e900e21de44ff85291406153c50387bb05e232fc35189ab119a0e5c474875b056e14cc39089608a9f1ed4421452980e230643da8a0481bb082c06e80850ef21ee43d787a313ce282450582ef0d421ba436e88cd11d24fc44b889ab0172258429f89fd094e065449545258c0e4262042c08500e10d564fa8c9913de178433640af87b23742042c0af010a1ebc48c42e3853e1b0434e40af8a9e2424014801d0046009c9dc80af010a250c3c685ae815f02bc04285290a4a24341ec83d708021ccc3938355120a0b8c39a8327120e0a8453f90ab0d3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b0c31b42bb857627321c8c5b301ba0e440de807b015e01c430380b507b24264290808507aa102c04083dd11ee1de446b85db139a332450b43dd80e210a420e83d5010a487430386730856108c1d787b90f4a19bc13d890b09fe3e8c7ec8fe3052a453446c4391837a181c06e82f9933e0be4624435d810a10a420e852712150c164c5828d13ed0ba64c6828d13f10b0e03d83fd07aa3f7c78795a71fd1037606e81bc855307b40fc428984ba3dfa10ec26316c507e61268830837b16cc03d88f911ee271a06ec23f00e210ac214841d07b207e410580dd05520b0c31e9333195e238414487b9136a28c4a62821d0b5a1b0c3629293121e27340de8f86843b10ac20e823f0c7a01c43d2933328ba0bd4660821d07890b0e0fc820b015e3122154c5db03f108961288fc6840301c439c8e2f1c662eda0fcc23f00f601c43bc808507b20f5406e81c3190e23dc05786710816262c4c48cc101021a8449182b5119e22c40fc85ad0d861b144bd80df12e907e6303823f00e21de41eb945d27461b9c38e8325068625dc0fc9012838701c4215841d07b20f5c2118c490c7a4fa435e873903be070c98a8993176e1e6c85583291c5d070e038808900f602146608bb7058623ea06ec23f016b01ec0428cc70d4901f636f911a80f701ec038807d038602d43da87b307b902d603d83d907aa02d4871820b12fe02bc05a807b00fa281c03880dd00fa281c05a820b00f60f641ea90e312fe0d7410089bf05d2265450483490d42070c50586e9010a01c43bc86dd119e22c49b7871d0a4a13320e1c07d00f60f641ea80b521c6021410580710ef21e943ce87a30f2e279c4bf8a070d462824177835d00fe425435089950402089c0fd8343137e06ec4d582ad05162f0203ec07b07b20f5405a90e3041601f4038808507ae4c3c1ff807f03861e943ce87a30f2e25fc266835d0d860804855874d04130dec7de41c380f602d41ea807d07fe3e7c71c83d921c6082c6438071085610a420e8029003a108c0e187a90f6a1ecc18286df22361c141858209044a19cc337827b25ca0e440f882a9047e3ef4149835f231209a44128c0121a24f9c7a6439180e21b7c214841d07aa2a141ad8853180213fc7ec4225841201c403d81c30f5210ac2148c8707aa01f41ff8e390dbe446c38287b5261e02d420e86710c7e1764112835986b22a12112c41d085618fc038807b0ce20f547cf8e3907b2438c1058c870852108c1128f8305523ef45de835f23123c1460090d1237d0aa64d285d5148e272419f866c844b1074215863f07aa3e7c10f826b299e3ef44d282810baa26c2104c07100f6070c3d4842b0852321c1ea807d07fe38e436f911b0e0a1b9c3da8085016a3e7c987807f07b2438c3bc867506ba23543038671040206ec2ec874d1f7a0aa418b89f71346114c14589b683870f5403e83ff1c720f6405a90e30416321c038897f03862edc2a442018d8a077c1c841c3816a01ec10583d907aa438c4bf835d00fa0ffc71c8085261e01fc6438071085210741eb93cf0e6a487426684c91fb215ac3dc858508fe1d347ed84991f7a10f416482d920fa11541128f051c3e3d3205ac07d00f601c400e802307aa02d41f7930f04020ffc04681151112070c42f820883870fbc0e185e5183229120e1c1c3131108261ea807100f60fbc1008f9f0ef210a420e83d9197e4ec432186710d4a148484c921d04123f621f7c07b00e21de41ea8979140e30642f08a03140232fc42f93b11356282c3218671072e15242908a09137e366460188ec816b01ec03887b50e661ecc05a83dd8b5e100205ac07100f61ecc39987a90da601f4643842b0852107400e802308460f5498783ff011a1b7c25c84ad223648742af87051fb23f6c27f8539024a305203ec07b190e01c4042842b0852107400e802307aa39047d083dd0b5201f442f80b50f521ed43d985af261e023436f84b9223648743828fe309fe0d7c81a40b580f601f442f8cbf0b5214f430386730c860f747d080710ef210a420e83d9016a08042a48521213248747f1820982a208244c48975131a262c4b9920f0dd2233447492e0841302142f28955136a242c10440b580f601f442f8cbf0b5214f43038fa112f2281c4d585e1051a28044f3854907de14a203ec5a90b622e9c29e860707b216a42d88c5121320f3c2a483dd1c82321c03880850852107400e802307aa4c3c046921d022a3f8c0a88b6d014205ac81a80b500f916c62d4807b0a7a181c3398fa11c820f5464380710856007401184230f6a1ccc3d985af0cde4c3c04686e3022648c22d4c07b0a7a181c33983dd047e3e847208c8700e210ac21483d908460f5410590e306ba25fc3d487330cde09ec36f82932236209c382906b206114f61ee83d51fae01ec038808507b2015c33886271fd217242dc8a03146e4c3c10085e30f6a1ecc4c189f1145601fc47e43dd9f420f547eb807b00e20f641ee80570ce23fa42e485b91406266c29e89830bca0a3c52287b513e114f61ea8fd707b201c403d83dd00ae19c42e48fe90b72280c9878e41190e2edc523899b083a10ac31f8779010a01fc29e8a450f6a1ccc46a89f1149206ec0ef83430dd20aa229ec3d51fae01c403d83dd00ae19c47f485b907b217240428a03261e01fc4998e41190e2edc523899b083a10ac31f87790d42) (ReplayFast.packedGroup 6 0xf641eb84bb09521f04322854f215601ec00084b5097612a403e86d107b20f542e48429083a149c0448ff11fbe395c7fb8481090615c451589db0b7a16dcab6408980f6000425a84bb095201f436883d907aa1724214841d0a4e130452185b90b6a16ec71a8fdb1fb215c44ed892f141e0e1c07794f880fb0f641ea85c9085210742938a25141a287451084fd0ede3f62011c07d000201ec01188f7095202bc044897c80470ebc000807b00461adc4798c41096a12ec26080b4804701ec0428cc70046244205ac42b083a02d431e874d11e633a47e240b5816610a420e8527206a021203ec47f000201ec03e88f7096a02bc0448c9c815f01ec00084bb010a01c44648081096a02cc21584290f3a321c36986df22361c1420e85270846157c47b835f28ba2354666863f037e015c1f881f91f0a3e242b68996811301ec0008085096a232404088f7075e0f64057808925ce330c14681f6815f00043a6945d1efe23540df408980f6000425a80851192020447b8029003a03dc0f78ccd0bae291c4e4833f0b4501f6000807b096a13041b840278046009c03e807b00021a04479808507aa12d4260891101063af47598935142a16e42b2407d80e210ac2119348804f0004369807b00e2021436f88f322363794041891080470004369807107b20074011802707aa210c56985c9059e1d7403e400180f6036c04480af00e203743de83d5016a107421580010c6e12bc36b93b10eba12f44c7837081bb02d4000807107b20f5433885c881b702d404480af00e21f1442f87be816b02bc06e807b010a0f544f880b51456102c04088fc816b037452280af13e20bbc0448a470d420004303807b00e21de404284bd126602d43d184af0b0e292436e8a130dd2233c0cd88b1129e037c38e89c9068623bc4cd40b581ba291405789f105de022452386a10002181c03887790856107431b89150f7a1b7446788b1016a263c37386ff125a1c7205ac0dd00f612f449989c901be12bc5094089815e000406e8201011227c405a829f0542272419389dc816b037404480b51456000403887310852108c5db8cb30db245045248a210a6e394205ac0dd011201c43d78a428113000403880890b9d02be000807107aa02bc3d88089016a0ee485c8ce0816b01c405787b101ba290a057c00100f601c4042842b083a02d43d2863d0c6e02bc1f78c70815f02d420e842b000201c43d280af0c7a1e9c36a807b010a0f6400e8023004e0f542e48ad30eba0b6416782c722360f741ae8dc9016502d603d808507aa2414000807107b20f5405a85c90ce2210a05ac0b50002181c06e80710ef202145228a47149224cc4e486a10dd20ad406d88cf129e22c438e871b064a0d2427b9035133502d61ea80010c0e0374038877907b20bd405786710f7217245228a47149224cc51586a10dd20ad446688cf11d222c415b871d12d60c94a4c40af85ea10ac20e863d06ca2712000c07b00e202141ec83d5037a102c04080b5029202bc0f2909900021ee41ae80b2800306f403d800102920f6484c80b503ca02bc04288f707aa102c03885c903ee0204321885f197e1de413c88830a7e483c46680df11d224e41548924829302d403d808507aa000420580810dae321c0a482bb10ae1e3c05942bb87ae321c00086d700e20f640a4872907aa0074013802315a60b1ca31414981ba06f403d88f707aa102c0fb814905760c144e542bb84f206f403d88f707aa0004205807107b217240fb864310be32fc3bc82f3057623b446886dd05de0d5215dc0710ef20aa44dc89a9071a3662154c0710ef20ba437492e084f306f403d88f707aa000420581f7197e0d820a4c0b500f602141ea81bd0002102c040801d004e008c56982d3058e01c43dc8149126e28c40cb896d29de2e7c15d414980f623dc0a4807b010a0f54205808100e223dc3bc86a104f21b7415a82f1124509e60de80710f7202d40008cbf003a009c011807b07aa2b4c06e808508160f642e48081058e0b64321885f04f2239c4504279919a23a4038877907ae0f543748d990eae4b841cc8533135e24944ad84990a6e0674a778b8c816b06f403d83d501ba23dc20581f704f202d466888c684f3091c02b41f780f60ff404283d51f3e3e8421d845910e61f7c063910b1de500060de807b010a03741fe83d5055207dc7cf8fa10876321422c8ea310e221741f28001018e4a0c77941f781ba291417c8a470d4206f4154807b11ee260c17886cb07fa01c43bc8429083a0f541b683af0f721e945158a4904f2253c29685011fb23f8c721843b08b221e4438911d10ba0a541f286dd03ee0e5c024926884f301c43d28a490f7228ac52386a1010a0aa44cd807b11ee260c178877907b200a400e80a106d609e436e88cd11d20adc4b594ef06ba42645e3436d81ba0be40de807b11ee260c4f8828d13620db432d867286db03744f880710f7e01ec25e8933010a02e40ca896a85f306f406e8a4500f623dc4c180af17ed0aa603d88f700ae00a400e823f016a0aa2112c42b0846199415f8224837b06f448488f700f5070e1b683c4837b0f5403d840b037a01ec042808101060f64670909906e106f60f2890281bb070c1c8805701ba0be40de41c3837a03742d9807b038623dc3138c2e838706f403d8085038631241f7c08320390f76215841d0d7e)) (q (ReplayFast.packedGroup 6 0x1b2e13794f28d7708cc14946af844e57d47488e9d028a0f6c2058211152e2d84050861a8d4b50bc0b646a38bf60e34226863f05da0dd439f84eb18b607c234fc03b018e10d4a1790088d33102c54b44fba1f6091c8ca918d09f62dea347c57b076a090c65d8ca52a5632d2343c08318c5183643c911d086a10ec1088b5304822c1c3068fc68cdb1a1c3368f7f1d3a0ed410c8c4318a654ac62646879ee619d69018ea28cdb480c1088b531d5919162058ebb0c3b0f3c627460d99fe53cc09b823f0b51079622681e48bb313b417645cf8796149456a45cb889e44122e4d2dd0b760ed4a7f91ff1d7916d67e283b50b6916ee8ff8eac8b6b3f14a7f8ffa8b6309ec6ef45af8af610ec22d45a990f6203443c911d08a211822d1d2431d751596756886f1e8d153e21a8fee8a930ef48ae827b191205d40c38bf3034d14fe9d686468a5b10cc2968e9c8a7b10cc2968eba8a7317ec8e0453789d210cc228917305da37a43008603231a437ca2245359e86484c7d24225818e0892296d4f329ca33fa24fc433093d14a62ba947a8a4b0f746758faa8a4345b47c99263248d147621984e3089e0bb2285ca87182d141639e90a68a033d04a7f8f3889ff1c3c9e18090890f05d4a38448190de3e9223bcf53089e118601d80c7009a3e4c8b6827b02ea0a4c2e581a4885f0f44a93442b87a210ec2bd953f08b510a61da8b530b9606aa07dc04d01f50bae7d18e4908523fc4925828110420bac43c820b25920ff489b4429a5d60e5c13d83fd29a6518422c44238d9e1b441f0441d8502497a200c5f9107d0e9e01d8f731f1a031ca1783a687df41dc6ef43dd876a4b0a1ecc03b018e013483192ea87af236c1e6839f1bbd0f56226931520da0bb21dcc87320d63fc47d1924b1f0d0e9ea808f7e872f00ec063907a87230904a4a41e3806e0ffc1259282800300040f1404f8002013a1c6c0010a090e1e0008b8a86e7000428e4101800204021b8c00115410416000810486db000483743658002481a1b0c00110690d76000922486b30004a484355800247921a0c00122290ca600086f4860b000496742fb800248aa17cc0010d0d0bce000906885e3000488142ef80024102176c001085d076e00081da8057000401542eb84b20d02174c2d900a24e92171c4ef2b422dba167c0d527450b0e43982bf8fbe41ac56142bb80ea04d215bc243050217d48e342b58b66175c8d98668855321e445d94de85430edc654429d8b3e0e12146d319259108d618681af0469046e2cf8211023509e60679028844b00049d5845124c6013401d91c9218a424441a818f059203e434c42078002472421a906f024e4d4a101c70306410806268856d0a1102f613d80bc83f3090458341f788da4e8a0f4c56d249907963b18414837f48bc32741bd89c64ad20a4c3b7053104863ed92c4823718540e3833f053103de34284f481df2bdc1db914e80f30a04107824100f103b66888d290f0634aa075c37327e9039e0ff90b881bf135c89440dd8efe1e0c58940db81d6000c07340b5829a15d404a40b3a26a14ba057c001074e20d485b40898002080c103802a810b00047b493810ee501f621d891911b101eea708b0480e34c2c85c81208053016496b844b04f6560c1fd40278432084c7bd40238da20a74378875911d623b40c985350b16121c1ed85cc803b0cfc3c5400187aa0074014841d085210ac038807b00021b4c011869f004e321c47b84bb0f521e7488d8705096a149c03e867501ee2354338822b016a07a203ec02300fa28fc3578a1880fb008c35586a91421009e011869f00021b4c03d8071190e446c0138a3b11e61c9425a8a4d0d562852013c023000201ec35784b51429008e00080710046009c3d687a913e5009e011800100f601c4042842b08521074014801d07aa01f404480af0f6e1e844c984b50a4e046c059890b0c7a19d40138ce903e23f747fd84031f1502be01189f701120004369807b00e210a420e83d907ae0f5425a84bb0dbe12a429389e913da1f044f5846109fa42ac36884771fb2391472189d310fa446c37787cf0a9e16dc2e489f08113000403d80710852107421184bb0f6a1e744f689f7096a12a429389e911fe157c27e8fec80fb0004260807a804701ec01182eb05da23dc000807b0982248a011c3af000201ec038808500461e543d4807d1086264c04480db1cb1022601183af011201c400087ab0df21ea43ca86d300f602141ec83d7176e1ca425480af107203b459d882c815f000403887950f52210c1d7807d1221022603e800100e21ea4369842b083a0f641eb863b01121ca403880010f5210ac03e841d0c761e5403d80851086264c0578ffb01b7244415f80832ae102be00080710f2a1ea4421807d00f60214014801d015e07b40419571044a267a057c00100e21ea4215807d083a18ec0fc899e81130074729948f262207e44cc407d80021ad437c86d300e223cc39282010c620b8c194402380021b4c03d8071085610a420e83d907aa008c14f86bb223601f425d879d0e0a12d4293808900ae19c42e480af11aa02d605a835b11220c6427f82c321a2142c7ec40b5950a0002057c42908560a7c00086d30d76446c382841d06b218fa044c00100f623dc303867506b20004014801d03da0bea03ec023053e000436986bb22361b9c1d7807b00e2) (q (ReplayFast.packedGroup 6 0x3c4433885851b0a1a1c57e456589c217ec28081e307fe02f421d856d09a24b1443c8871223a21ac0268ef3042214de243867107223c42243c45104820a4c13d84872085140627084f903c602f446c88730fee17ec7848431060a0db478584e909f748a476e44f983c602f421d8f0f03f23bca270c1e3017a1abc78644818ce24dd20f1c1e31ee609141ff929488ef161ca2d4461806e2f5a215d2fd28cd106639287bc880706046ef43a78bf62ae2144c25f290902f61ff8289017a45cc1d391ff1d450e9e14480bd22e60e9c144840311b221e488e85c888070e9c14480bd02c613a42198403044e10647ca867688330f6c2058c530422086474e4403874e0f6c28082270816420a1d3c289017a45cc14480bd09d210cc22882ed0c02180c0b183a723f24b74aee84031d763f1472a8047021e47f41da814f0fae20240d590df28e5100e05e828902c6577421d845923fe21cc87d8536874f0a2405e9173051202f4274843307b60db48ff8500856f05d4a6a429d879619e45d74289874e0ffc15b829d05124c4c7f743b9886a53ca1d3c3ff08ee0a74144803f07721d6c75b8fa3074e3f021dcc3ff056e0a747f743a7808e47f410c84e0856f11dc14e828900ee23647248fa32bea3adc4378fed0aea091c43083851fe2166422892eb239216a493181811ae6053ca6d94a51f810a761ff829d074e0adc14483b926263e9a1dcc43b253a21e488e857b018e42442158325029e090c2d485b4874f0adc14483ff053a236443983ff0c0e0e9c35d84d109010e9e21d90fb023215ec02f83d11d020e9c134816102a2091c8ca918d09f62dfc27c84af16f90e9e2b285f116e23f0a15bc289056e0ffc14e83db08160ffc01f85a304da1d6c9218ea30d1e3ab215bc28908760f441ed85af07fe21cc205829d24863a8c74085bb04d2058427d428987fe0ada10ec21d05110bae268856d20164e6a15bc0bd056e0e9c20180c7087601dc1758fef040e21bc1dc940f1fd9100e05e82b7074e089c75084191fde10d41ed840b18a63adc9018403219a3fc443a83650ce240b422e441991b2167c57886ca874f3e1c15bc0bd08760adc1d3929d10e6031c20c84611f4e120410384d123c23ea2230c879223a15ec01d821116a610ac3ad860c8857015c7e2815102c229f220cc43b0af610621d3c2b7017a10ec1ed840b044e15ec94e887910ea447486692030cda3a8c0b0815104222d8215bc0bd08760adc2158f8b253a21e488e80c7040e0e9a215c2b7017a21bc2158f88856f490c74e40bd856e3d0c8ff8461056e11dc21980bd02ce236443990fb19fe4b7432240bd856e3e7423081390da23a8c128830d018e3ea4964887310e2359405e93e68da30adc7ce84610272033c75185f104a20c3497591c904f605d481446459d3209362f8824d209d188630090de8a5b11fc0de4461856e3e9c2309313056e118401d8477205e3e742198f7300720aaca798225047e3ea418693c92b3d118615b8fa7056e11dc75192450a6a0d847d4434d8432547215bd1ff08ee14b496e843b056e116443c911d08660d3474886d71e8e08fc417827b10c24bac7ab434d88764b7422c887b101a21e488e8873109a41ac87d843309ee0f4409c93370c420d347188e2d1f86031ca79804d0a3a113c11f80c10bd6118413d86130c2220fc2bf82390dde16742cd95508c433ab41a6c03f076a547412e820b20ba0c342cc92f122760d32296d1ff056e11dc21d845910e6203c303852d04b200e42cf94068a03089c74e82110c890adeafa82b688530c941da83cb18850ade15b84291eaa42440638e9088530adc7488f55007601dc23b8433205e031ca79804d19fe089409b8f47085215ac2ba8f5309c6147422785ff0bfa18848a090df286510a622e887910f6447440683b50852140215bc3db08ee0adc01f92dd266e1b447e28ebb00ae3fd41da804d018e2b6c9308c171fa6021a368d33725ba424413680c708163ab475c830d04861474a928c968a7b17ecad6836c856f14f41ed8139056e40bc0b3803b0816089c5b082111d390ade219843b0de253cc112823f0da23e347bf85b9056d1b4621d8211160e1b447e346f19d5a3a7410886d08dcf0ef48a746d1848200e49c582ab061a4f2441346cba3fe3aa2270cf1929b911de14e8f511c8e390c067813923fe3adc23b88d910e621e487d87f7223a48a47f6844f22da3e4c7d1817504f6047c41784e109be091c1c2918d22ba1a96354859b283911de14e91ff1d6e00ec7f7854f0d490a7614e84770d963d0a23bc29d0d3e490c751429d8da20a74afa88d910f6203443c911d10e610ec1e88f551d2205442bd9195048e134423b429d8da20a7446c88730fee44e41e8843b2502033c26b95f50dce46549e282311f8a015c13480c715651b9e8ca8eba8da357d414e843504da1b4436bd4f31d211b4614e826d086a236443c911d10e61fdcafa843b07a20f6c94091390af648a4a79840b1d7208c41198cb522ba161475f46af91b2167c43990fb2b710a7614e8f43053a1abc365c4d70d7710ec1e892191f4d1abe067829d1ee600e434f86ae8d4b031c3528cfe8d5f3dcc3e38ea2853b1abc35d8f55053a3cea35dc3d10876135c35d953b1f151aee46c88730fee44e41e8843b250221e488e821104821aea357c4350d5e1b2c21a816d19fd) (ReplayFast.packedGroup 6 0x12470f83df07ca3ecc739901f1ece100408783bd0a324062242c0491e0d120e10c82131eed10ee1218fa0885f0864545442388463bca213c4510cb602141d6917488030db41c6851487c30f84200442384823baa200c0491f4209047c243e188020f82210c2d321724362200c0491e0e3f9c02f83db261e08fc2288047009247e415185fb086a04dc17684cf07de0f947d9901f048608648fe83bd1f7e1f4c3ec8e1f0fee44747b38887045a0a5a1f2c04907ca3e821f7c4350bf647e433893330e4a39fc98a863b274613c40b643e5a3f204dc02f83db261e011c0248feb23fa043c3eb88091a250f8611f83df80923ad402483df29e63c1a1efcf07086a3f9a1ccc25322f10e1622892fb06d90aa6205930f19750a7618b87048537097c49e4291848a2b3a118cb55175908be32a9178817b4e9c1da81750b620a42024c3ff2b4e0122025c7272439012602580bd1e1602f40248f0f1de615d421d83ff055211720f1c4312881012e025858103c602f41ff804b09c6012446c887910e222ec42e843b089e3c3c2dc85ed0a7e47c20f1c0bd0092012c03b858109c63c3422784310a0a450417691ef084e11e49b94049845e02f411883ff03c63c347858ef3281e15d4439887910f643ec835911d101a012477f8fbb105e54741a6827b04163a2c6ef803d02ea09dc8a28385231a0ce42cc949b25e101261ff80bd045e503c438885d10f2447443990fb1bde37cc779804b09ee10ec1e883250caa54ec1c28191231a0f8c26c859b0b3a064ca0e83bd22ba0a643e485d700920f92118c23100960c142f5822f07fe02f421d8f0d1de6195446c838510e621e443890fb223a2174309829b1dfe547438885d71e2214b41f04231845e02f42108f0d017a08bc77988d910f2447402581e307b647fc745803d009a0a6c1238eff04620ed4417814f030e09ec0b49149053a022467e81bc853702f411791ff1d1637bc779843b07fe2364438885d084621ec4068879223a21cc87d804b09ee0f4419286552a760e148c686ed0b36167411881871dba137ca0e857f0a9108c642d8c8922c23c42117c3ff0876116405e81e300960d8421883d1045e0db42749337046108ce135870a846302f476e422f90f2447443987f710e210c427b80771df6380c1b684cf09ce139427487f327463b9429c813909f2221c118823322b9085e2fd86710cc9012e8ff804a834f161414d84c70dc648ba025c04b017a3c22025c04b017a3bca079c7150b3a183a025c43b07fe4a7443c88bb017a537c78783ff08764a7443d880d10f244742bd80bd01e6012c1e8843b017a15ec1ff929d10e621e488e887b101a085c438885d084622eca6f83ef09aa226c7ea853302a237bc1ef883f287214242fb847508e619f43e7819311ba221438e83bd1a2608bc0d3810b041a231442083e10732176c3c843df817a0ffc6f7815108764a74438885d084621ec4068879223a21cc835857b0a66105c26984d71dba0f7c0c383bd1a26377c0d3810b04f60a5c106842f080206cc2db823d07c22ff4445442f82a211d4386928c880321c442e842310e641ac33e8193272a221411e84852859085e10b83bb052e09ec6ef8175030e43440d343efa53a21cc2f88247250213fc78783df9dba4cfc788404b80960f7a1f1c21707760a621efc0bd1e1503ce9d383b5048601f60ba85b10529012e1ff940f0b9215d40f180bd08760f44439887910e221d487d911d00960f7c6fd8dff1d1e3bcc8ca81912712091c8c684d90b3216742cd807d032603cc3e4882f22ba50721efc43b085d012e05e804b1e11064626d840080fb3be4700807705c2085c1dd85bb05320a5ca3f823f04f63b8c1a783ee809721ec406887110ba21e488e83d1017a21cc7ea83ff0876135497e85f7032238147038efd0b76012c03e83e30b7a120c1ef404b817a381c702804b00920f7e268857502a250e423a8473035207ca0c8c3d110e64bf421d80bd09aa21c4435885d10f244747ea887b0b9215d41ed83ff0bb202f477985eb101a16ec0c885bb0bee0ffc05e843b0a0201f41f185bd09060f7a280c5bb0bee02f4025804907bf3c441ef8acb29690f7e6f78df309a205f44208acb287211d474241918ce220341ff8077017a10ec22888d3262a0f7c03e83e30b6616f424186650cd20a0c91c8def009a114426885750ea215140ba80bf0d9e19c43bc85ff03221e7c28085db16910f7e3388451262a234c3bc81e309a215d41ff80bd08760f6c6f98def07be15149d387511dfe1054240c26b09010f7e024804b009a114426886430aea01dc0ba817d03220314420828311e248e43ac8b4b25aa198c1ef8b468bff013422886710ef213442ba8afd1b0a02045a181910a8a304c3a880b924e90646268817502fa06540c880c5108250e4a10827b11ca1aac14a82430e391766064954d0ce216242058ae28b9315d41ff845d10f222ec05e843b0b923cb4a6f8ef88b9302f443883d1246e3c3a2ddc217077608ba29cc4310ce214e22dac4d72a7916be00c934a8b5317fc2ec45a38bfa546a270c5f50c95078e0f180bd09c23baa044c08915a515960648a9c8a032c940418b3e845f08bc14c44f99e6a0d8479744e1a532138226ac4d5080113860f180bd1d1613e42b2850109c2078c1ff80bd087615ec94e88791e163bcc88e82110722)))) (q (q (ReplayFast.packedGroup 6 0x21c488e886b0a6d18667d28fa30c323bca33ac0150ce919f61d7957e8ceb3e7c78291f50fbe21cc9cc8fda8cdb496c7f2464b881240ea322c4092765186e2c386948c33055401b857b087a0252307c57f0aea4042306c52514e117e630c938a8bef17dc7ba82431f0117de12482411f3914b633885fb22ca112428a86370e4a14b427a84692a451766a9182de8ba319fcadb45cfa2aa035401545bd84d65162261c63507ab0ca486042958e5a13d203ec43107a900560248015052a47e421a826d007e01f495d88190986384424244c3802a0a5440c807d007e09b49968d6b0796012429285fb086a0c1495d84c31f7e1b6416e82cb05ae19fc34486d51cee063c85e884b02f2301c5fa832f1811130e00a829523f201f41368435090b0db49c7853c852b0a542fd807d08620c1214ac295009201f4218848507aa3b82242c049052a01f47908df91dee00540bc9229027241544018595098501a60508ac8802b01f421883d5052a01242fd80151dee3ddc7a2851d044a19d40348fb4802b012400a8f8480d345ac3e94015852a121400a804907b616f403445bb861a089c2dd45bd84de089c1f2930f0816186a190c13d16b901a61ed8049090a0a5400a8321041e3efc12a814f044e4c3c205806916c20284610432188620db427383211f7e3a54186822707ca16ee98785ad881630e2034c22707ca0ad200ac04907a23bb47468ee1008e00cc03480150fa5121614a82250909151613787d0898752d4793429589860a5403e8431009217ec026836d060a13a42d683590b2a15147df8fe51e9e3fac2bb947a8b5b01f4261804908620db427484cf0bf60c147c28fe51e9e095c2ec459588620db427385390ce216942d38bee8a8b10c41b684e709ca024c2fd874304d608cc6b5863d274616dc2ca44c3809201f42fd8431060a3ed488587dd20aa48a47a283d589d20db214ac0491f42012475a91d105290ad69878698852b01f402482951d3e37ac6f684310bf60db412284cf09ca13a427393a31d2a08cc650830d1f7d0a5604980c907b64c3c2058219021e2a5c52e890126cd08361c683d4840f15bc79341f38d3e070e063820682fb102c5bd407d80fa01247d0407d80fa05f430381c300923e148fa87dd10d61f9488e821107b616ec122930f009a11447f185fb052616f413d866b018a0e9c3a881751fca110426885710a8905f60248607038616ec03e8fe308a2091471e83db261e45e43f190730fba01340aa87e5223a202414a8feb02fa3efc43580930bf605cc0f9820d17a90a562be85fe80fb181c0e18049048a472c75a8fe30092181c0e1807d048a0a547df8f850422299214ac0490c0e070c03e85ad009a16ec12285fb0e723e142288211035e41448fa87e5223a0ad43ee886b0f9600dc02485d1052617a41d7827b0db6295c3e28fe50ad61104268848680fb012403e8fe2841b0ed4228809314ca0a542f0827b0cd605cc5d787a117c101f603e83db0816181c0e185bb012615620f9c0491f7e17ec98a83db082a1d4476687630eba3f9422084d1098615c42a28f4f02ea01d4096417d82aa38ec71f87790bf64c5430383db064a120420a87630eba3f949d19421254a504422f86ab0bee1baa03ec0490c0e070c2dd85fb08a20d6412285cf012645e43f287e3223a20240be8fbf076a01f414a857104f6295c7f2417da2f21f9488e83e30fc641cc3ee886b009238ec71f85fb262a0f6c39c826b090232ec5598ce7082a020c3a887630eba30a47f293a3041a11042688571254a50442a0854508be1aac2fb85f901e205f40f9407d876a01f49d345cf8c0e070c02485cf1fd611442be804d048a05548bc87e50fc6447440485ff877a46722edc26b079517660bc88de8b7b01242d645bb8ce2181c0e1809300923f8c7f585bb0afa05541de882304f61f8c2de8dde8b9f0f6c20586070386024c02480c90b9e176411383e5152d176630381c3012603241ed840b04d6552a2d6c5ad1f0917260c08185069e172483b418b831a062c1a7922f0b93536ca2c45bb8b763faa2dec809234516ee80a8fe28b6f114432d8427018116b612b91f504223fac34587e48b2b0b2c3698e7926560b042abc2451791152632d85571911132e041807f09951456a2a85148a7f2f241478d75242235da296c4f50b2a11b40154515a84a13d434285ac8a0b10847b444f9a45a03de19480f70e91134e33886271db1130e2b8947a8387070c0248fe689073a6c7ce43e18172022433443df88ca11a42614301973e0f14180834583de164c81e42a3844207441b841c387c2121421a836d0bf6114402483db07be3efc27c82a30a0a102c987822709a63ad41a2848311a62a5c81a8b610f0a13cc18e8c3906560cc419c8c431866315c17a81c2868b089c21a8eb509060d1431883290e921ad498542a3886a0db42fd8451212209b4063863b25a60a8c2d3832907de1d2227cc3df086a0db402483db0ce213e4282840b261e134c31583e5068b089c62b82271f7e0f2c2e7903516c20d14621450588a245b467f812702d9140601584ff88da036227cc671212209b41e580c708164c3c2928ca487bf10d42fd804907b609bc73f94f308164c3c269803f23f20f7c41b8cb70e7e0dd40f581f10dca164c26accbd0ba632e2269c22718420f962418eb487bf321c21a826f1cfe) (ReplayFast.packedGroup 6 0x27c54e401b806e000c1138027086a47dc00d8ed5079616242928c451d42120c751825502ae32a404a8ba28037000c01b8077004e089c05a801b01c3084475140b58ce217ec4698037086a47dca43805908924ccc31d873123ae163c9c9932f0cca19a425480b4803719c42fd843523ee13c41138077012a006c91680e1234229ec75b401b886a47dc04a86710bf618c4398801a81c310d48fb80950ce217ec2788227290e016403b922d23420c54251932f01c10c5627891a1012a089ca43939301c3475c3628c3516d6038462e41c1862a3112056d4c9290e11242e38657037d009e0018037086a47dc0138059044e521c2248077015a0704a6484eb057a541c0b68c4b0b8e195c91f81bf059203641fc809f04262be45ad8b5d045a2d62172c3cb0a4a2d7a15ec05908924b5c607865724dd070605686710006089c17240ad800600dc21a91f7004e089c03b85fb015a10d48fb84490bf6145419e922d2572029c194809f09ea1a1423282bd0382084c54c80e1152107065368a790382299a056c38d095613e457c80ac89f318ec8649488815b089c05644ab806e10d422485fb0ec6085c2e0820d0e6248b435b95d6867b016421a91f7089217ec28a852d09f1009e0018027044e19c401b843523ee13bc172c5890796084c81681c98a4a3112013c0030392089c013833d0d7a1b0c109850305c90cf601b8059000610d48fb84490bf64c5403b81c9044e009c09b84ef23ae163c9c9932f21b219a4332849d0956128c2498085095248c415e83090f36084c53d82e5829e3f020e4c0270bf600dc9168137086a47dc27780770006006c39886c10b120f2c1138213188e318c61a833d16f1009e22485fb262a00dc21a91f709e601dc00180270c76522435e90c9044e475c2c790d90cd2199413080b58f3601649c98283265e12ac24982df057a0c22056c213015a028454e40ad84262daa013c037086a47dc03b80030bf60254013863100361b041138b9a8037112498a84f30e92475c46985c10b2e227c3348025003604b405c80ac804f00dc21a91f7012a08fc2fd8003245a4074013942716d5009e2028026812b02840938c0e804f13bc2cc8033004e4b14439880f0426072405a4027804e2daa01bc095006e3e1204ac03705ca02522a9d1d723ed11865518aa5064e2a9a172c03705ca3c1a18acc670efe31a2172c03700063e8417293de83e7198453e403783e63bac0f980031d3a07cc01b8405005e0d847b982450aa63e220f9c00303e60054759800303e63a2c2248315006e1184299815b00060ff49ae80590926141e064861888c3000c01b81f3085f0d8475c4315806e056c0f9843100060db41b084cf062a10f42308ea2862b3aac74b912d04f63d2c0ba912883e710140f98423000607cc283842f044e3bcc2ad8f110dce0c522adc6710ac9141e0f9803706c23c2a0f9c1f30496101401b8361004e454c28387e50b32447429c8fa5292a3fe2283d1d9222100de00180371d3a00dc7758507006e00547c14507806e141a2a6c2190bcd141e00193df04f6507c7b94457a5224f7a0f9c405087a49f20e1c43d21ca115a01bc1f3006e070c00193df04f644b47d144558b7e17a21d3c54d0b110bde2ad83fa806f07cc0e180030af64f7c13d824b006e025c3f287df104221cc8cf841108b5095e23f8540846b03242c48a9a83e7070c00181f3080a084c77993df04f64f2a0f9c0031d15048609088748387070c00a8fd8838707cc00181c30426089c06482b4844b43f48b341c3802a3a948fa87e5223a095c10881c3292a3b2a0f9c0151e09070e8fa87df10e64e6c76282e5074d0486866810f171d02d62c184050241000e00a8003016a10d40e1803b044a33fca7980c7047e09bc7df81f311ea3e420f9d2eb04f647240ba8137018e00ec47a8f5b046a3ffa05ac1f3016a0d8403e80031e9e3f947d08f85027605e401b82570422026c3f287dd223a205482a9495243e3fac00791970a7102f69148f4e816b07cc05a80031fc63e1433685fb1f42084412b803702aa026c3f2911d292a3fac33888d30fc641cc40488151c7a521c0268571254a508405e84710e0e3efc204879924e640ec02e85990916124c16f86e307864c2c3de82f712bd07ce0018f06816b000c04ac0151fad000e001822503e5000e05a8f7308aa141c03e83611dd63cec7c4843d02764e642ba809510e6000c3fb95568a0f3e1c28387df10e64e6c92d8f888a0f208c7754455802a3e0c05ac015016a10d411294f319fe09bc11f8137038608ec975827b018e00ec10883d905260ff4412911d10f2442447a8fcd2ae63d7211dc0c7007623d47cf40b588aa141c11d80b523ea1f7c43987e5223a095c02684092076124c92d8451225a084413d9399292a3d2c0c783ad24ea19c47fc40b58a0e115401b8675087a02d233ad25b1f4918665a780be8a6f0ff496244558a0e496c11d85071e1615d421e8edd009a102481d847f08a9141e33a80151e0a3e7c8fa87e5223a095c00a912d0422525413d83a71fc108ee00a823b030e377c13d925b1e0a44b47cf423b809a01f408c86070c32084429b803723ea095c3f287e30fbe299488e882120e621cc14c949527323fb42bd81552852103c20891af0a0e06bc3558963047514de03e8619042217ec7848f0b0af610f4268939b10f2)) (q (ReplayFast.packedGroup 6 0xfea124c901049208a215ec3ad075219aa12ac4af07e909268248906840f1afc85841e99e3e081c79041c9a3ae04ba0dcc4051d59052e02d83fd00ba486c81d41439b7e36ec3c18d6082472dacaae8be081df3f0c7e48573046103ae0ac815d1e5d009e0138c930f86345c1978d3281b33c447fc8ff3087a07a2057c4051d7d029e5df8b7b06862ea201bcd1b196a0d246c44027875e3424649401ba8a2016c81d4003802a17ec00180370036029c01380d904de39fc2a281670e861c2c80380eb044e0f94987840b015e315c62c877f0ef6310c5b28c5481b3006c00a80a71f22000c76082131f7e009c01b843500fa0db47ad82030b75009e053801b002a3ffc0138015014e006c01b8e7f200e3e440018ec104263eb41208151021e5254a948d12804f006c00a80a71ffe006c7df8015014e3e4412480031d82084c01b843506da089c0138f5b0406052c07740278006006c00a80a7006e3eb421a836d1f7e3e4412481af1d82084c01984ef2002055c1da8571004d029e01b80d9086a47dc27385fb288e029c13781670e861c2c075832301d60b141cd90af070503ae1c0837f05ea42ba053c01b1f7e000c0758e9f006e036475382550bf6511c74a83e5044e0d8421a91f70406302c05340eb80363efc001803701b20f9411385fb288e0d8421a91f7040603ac7bb8f3d04860c34053cc1d014e0c82075c0d900363efc00183e5044e03ac6b582490a4a0f2c60f40eb806600dc21a91f70bf60364a23801b00060f94267823f1f7e3d3c65181af0556033c0a181c50ff2048a053c0590892028405390c5017e18640808103206606e206cc00300363ad406c801b1f09036601b801b190e03ac1728e7f04de000c1f282270392521c02c803704de10d48fb84490bf60e34a6484eb2a0e0c8c2e0923f0d3a1cfc31f94890d8a0af405683810592027406c802a85cb03ac01b801b086a47dc2778e7f04de000c1f28227039316247d08241184a2dcc7f540ef861a0cf2075c01b1f0a006c64380ef1f7e000c1f2822702da03ac3c2831505c903be01b843523ee006c7df800309de0f94075c0331fca3e847f1843b02ae15c41da81af004f0aac08781ab2b7e071200dc027002a3e0c01380370006005400d8227261e102c759826f1cfe084c2148c208037009c0018015044e03bc75282110006009c00a8eaf003600dc21a807d06da3a4c101930f01d503be0018015006e006c0138227086a01f41b682030426101407780eb1f7903be00d807d004e00547a640eb861a16b2013c037003617eca2383610006009c74e84051f124cdc79d4027800600dc00d82270bf6009c077826f0e1617442fd854504de1c2c3a1816700ee10d48fb84e5288e11241b08ea301d60ff49c9935d16320d5424986570d8a3d2cb04838281d7084407593371d2103be01b801b0006009c2fd94471d4610bc75685291d21009e00180370036089c0778026833b12741fd40ef8bf609bc385859902ce39fc10980ef080a084c019824124e62d6440a87d910f22e3c0ce845c81d73d4c120813916b1009e2028037086a47dc2fd801b288e080c001822706c2009c10980eb048207241c883cb1ea63fe41e3830d186d07267e49475078e0cc2075cf9d1f563d0c7d2857304920c3461d80eb2a560f1c61b4027806e10d48fb85fb0036511c1018003044e0d843388d6b047e084c0758fc30b0e15d4631401b8036000c74e80370392006c73f8003080a140c75080271f35145639f863e8a07006c2bd84051ee608649ec44838e060c720e4c1c90006006c74e4391876a15d48a841c980363e1c00d8f731efe090c2bd84051ee63dfc10c85f88037000c00a81c91d66072401b801b1cfe000c00a840507224034a138faf0afe0ef412091508723048488441c98906000c75b803700360e4403b848304de10d42fd844d05da13ac1c68059290e541ca34857b0b6617040e4869d0e7e51b42cc845d10f21f2c10885e68907000c01b801b0722089c21a85fb089a0bb4275838d1cfe09bc03b8059290e5324a8385b30b821a7439f863d28da195c329859923421adc7a585550a9640ec1fe8213098e0424830806b0d1a1f647d587cb0a990e4600184831d6e000c01b801b090639fc7518ebf1d724e6c43c911d04220e42241c037003639fc0018483284e40b4255c40527b1120e01b801b1cfe000c2c48e7f0af609bc1138213184a10a612080ef9f561014013d3d726c9006e01b843506da009c1b28203002a006c2fb800301de3b0c7578e93061a052c752822704220cf65ae8a9301423072198c40522a1009e00a801b0006009c0778ec51d4a3abc2948e9281df009c00a801b006e17dc00180ee865714a47a640ef844e4c3c2058f9f041e308415a80a115f22d82013c0150036000c759801b006e10d41b684f3002a17dc00185fb044e4c3c2058fbd1f3e083c1da842918422a5c621867111a602845cf95b316c230cc1988c388037000c013801b1d5a3adc03b831500064c1c1fe81c904aa08440778ebe862b19c425541c980063a8a075ca9d185230fc0508b6b06620cac19c8c35188e31ec17a80ea81c33b349f5831c813f016405a40958bf619c44698ec68037000c01380e1003600dc0018227004e025404f40b59632128c1fd409f9daa0f2c2c481c8812b10d48fb8515044e0164338852d2572) (q (ReplayFast.packedGroup 6 0x2f241e3868d029614fc14791ad0f0e35e2092c0730c4a19c4001802d04d607ac86b8f6f0249075e86b8901045241240fd866e82970a2c2b785791f6901ce20f8003005a09ac22485fb262a18e4039829f055e075c0f3814b06a60e7402d802b046a09241e6428b9f6e15cc7d942358bf64c541028705059e0b7a0a5c003005a09ac31c807303ce075c0ef82af053e11242fd9315086a107c11a8249216e23041bf816b0516052c15e876b05750a2e2c480d916e62fa2124c75d0eca4e8c02d802b01aa11ac2ec4235853e112498a82050cd60dc411a87c10f7a12ec25280ed07ea0e8c00f884906fd08d64608d6f1f563fac816823480e7000c016826b089217ec21a8c8700e6159486b824907060dec5e880c9181d07de5598adb05162af2039c003086a321c016826b0c7211242fd9315019204941ce81f700e60f0c3ae93a309161dd433192d680e703242c492d700e6198c58c83fd16e603620fbc5fb089204941ce84350192000c016826b0b06321c31c9315083e08140fb83c305be0cbc0768493095e0c6a197cc8707860b7c02d80c904d6160c31c87bb1c32124c18dc46f27461c1418c835714d507de064858903ed0bce27f8afc824b10d40648003005a09ac1c1837b02d6049460741e9848a07a20fbcafd09fe2c443be8b0e83e705ac1ab957c81db016c93382de80e7032457e402d800600b421a91f900e60d940b64073805a000c84880732bce47e421a91f7007e09b470d84490bf60fbc0b685890b1e13cc2d384f9106e0d0c35f86b500fe0c6a070c65b01c101ce00180730b4e00b421a91f91c362064a4380ec83a7196ca9b8f6881db154c0b64073805a10d48fb800304da47e422485fb106e18ec38383290ce20d0c86090d707aa4b7c44f807301d907266528c8d064e325a076c5fb0c7619c41e5813702da049c1798f4b0b12195c58c83fd03a60cbc0e481f703e603b419d8d5c865f0cf427f878d0f0232c468c832f1a6913fe8168fea867b13fc292833c89ff32b464f8327192107de0e481f70ba635141978d2083ef35241978d2483e7090c7d541d39f7e51d47e181d305d621ec758880d0a4a2cf2098c40907e900b601692570b5903be2248053075200f48cd802b03ee47da016c1f300a6000c01e802d01de077cac2813086430d7427f91f681af035c03a875d064103be0f98003007a00b42d38e1b089216b433886250b1e05c407792a325d116b622481f300a60ea4001802d0bf60d642aa85ad00ba165e91c85968b5b10240f945978892014c1d4803d011a40ec0e8810529b513b601e83c51fa651ba077c0031c36169c22480530752189464385530c4e19c4461836d080213b41018589066a03ba2c7c44900a60ea48cd855283e7000c01685a71c3607cc6438625290e154c0b89257005a07cc31280030b4e163c85e81d703ce0b24280c0590a020db22c7c8c3005a07cc31186250c4e19c406491f70406009c7ce8fc9077a29c20f9c17303e5036606c8fea8b070064a6641f3819207ca2b2d0d705fa09222adcb89170a1e045bf4349889202fc70a8348893b2b6c586878316210f56880952309520172053cb0f161a1e2456d402d814e00b41ea4461954e1e2455b43d5879619840b9860c868718ac31483d503d50c5618a8460805b19c4053802c8037017400d40a7814e03240298081207612b403f81730cc22ee218dc0830999072664d8c8f064e32a207bc01929f5029e2fd80a7063618a400181c9019208848b2808308924ecc3388c87068602b407b43438636112400181c90192088402980832766195c1d4821f190e559a18dc1c90192014c041903b08924ecc00182210bf60d642aa930083a711747df40eb88d2119426340a782e6029a070cd55051633d2000c00303a645d40808000814f038433883cb06362a140708671089203240e48c1b01064ecc32b8653014e2f24330834b01d63e741a18be70f062faa1a5cbb517661dec5d840eb85162e443c48b92814f3f2424e80eb17022e142ef80a686670ccc1a58d050672347218dc003019203843388c8708920f2c33085650ab6088404193b30cae194c05691750b120c6c1528fbf1f9215fc5e74565990e112402983a90006156c1108083043e41dca9893b28ab7014c001803d0261072600180c9007a014c09840e18c7203240298003007a05cc0e485fb01c2155622482bd298d153676693eb189507260ec813188120232070c0030c7200f40298637222e107c22483a91c36038420480531c164d7467e81da81c304c476680e10cd6199434080b9039216bc069956e826304c4099818129b616ba2a2c42f179d0006316800109fe0db2057c0af1fd50cce5df8ba106662e62152c2a5172a2e741968b9681bb2b8406e8adf15b914b666c8cd70f1232a2281cc8318ee3192276c4490ca6191224ecfab04863f22217cf312c0e2f9a214c4ed2a0501ce224865300e60fea17bc4490ca60bda20ccaeb0ef62bba1f2c1851ef90f1e5e991ad1b821dfc6b143a98db25202077c0ef1f7d08d62c480c9046a2b5c1478aae8693321c22492d7218a195ca29433f95ae2aec1458aae867b34541978d30864310648e187bc862b0c541979346862b2b0419d8ac885cb0b946938d4a85cb0b9419f83331a590b96683832d1a1d01ee03d8a9c833b01640ce8b18840f1124331820708c6) (ReplayFast.packedGroup 6 0x8c2d3803d00b6163c016826b1cde11242fd8589014e2ac4077822103a20b441e682cd07360e841ce86230892014c1d4803d0bf6102481d848b27461c1457a83f881df029c05a839f298d03b627f857f0aee569205ac003005a09ac011803d2b2e017622480530752102402e942a814f000c016826b00b6008c05381df03a202d4077872d062e0dea05ac00306b2087c110844900e5029e001802d00b6386c01185a7007a163c001826b007a565c22480530752102402e903b011a122c67e923927461cb43b5831707260dea039c05307521024076405b8006008c016805b007a014c88b862f083e11241d485fb08120174076903b09164e8c3b5829c80b7008c00182c5058e00f4029911708920ea420485968047000c016826b1c3617ec0118073032a000c01680730902008c02d80f5079a123c34b405b800600b421a8c8704d601cc240814100b6008c70d84490bf6029c05a81890c5203242479523045207ac28f82b307521a74214831906b60a7a0c4c5fb262a18e40a5c73f157d02d61358449092a548c1148254814f10d420f8003005a01cc02d802304d6112415792df014e18a424780b50ca656c42b440a780e6000c016826b055e4b7c1658435190e016c0118e1b089218e439f872d0d3a12541fa84af26f243440b580c914f901ce01180030296016c01184490bf6107c21a8625014e0e7403983cd0f4e244a039c5fb0892000c0168c870aca008c13582af0b06032403980af830e0b8a053c625086a107c01180a7091e321c22485fb0046062406480ae83130af43b68568815f548c224931500aa0b7a053c4490046029c3b1841f1225029e21a802d0c5e000c13582af07060dec22485fb0c4a4c54643805b0046029c9d1831902d5029e064816b26f212c425780a7015e2ba202dc023000600b41358e1b0bf6016c0c481958c7e321c39f872d032a521c34e419589d645920c4c02300b6000c0a5cc87290e1002078c4eb0a21016e011802d0006107c078848100b603d41e6839f119503d617e85bc80b703c4001802d086a321c0119143083e09ac07a86290296016c4658189074a060e0b5837e8297112415792df2a0a195c9ef40f5886a0324001802d04d603c464380232286107c70d84490bf618e439f872d0d3a1254a918561057a03d416f818300e503d6011841f0892450c001802d086a321c078826b0c721cfc70d872d0d3a12542af9523019212040a085bd055e425496f84c7040e03d40fb8faa80b7112402d848f0ac20bdc2af414191820f540f540f595fa2c343c68ada81e310d4011862501e203248e2807281e3123c0114073a1a205ac53e4023800600b413580731cde162401140d9889201741f980ec804701cc0f08023000600b41358e6f064a17ec32180d923f200fc8fb835706de0b44556883725a614042d38b6503a205041fe80f109fe052c2bf8eb50432320c3be8787190103c607a8fab1fd603c46348c3b184a319463386a1100103d607a850282832c649ae865708d23d2c23e95a907d903d60788eb504323e82078c0f104323a4499b8eb881e33d0c99b8fa481b3000c016807303c2008c1358e6f0892016416885068047000c016826b00e639bc2c4807303c2000c016826b1cde11242fd81951f56008c31d863f0e7e1cb40eb91f709ea11a4a9180eb212a07ac28f837507f647e432b8141019222b2011c003005a09ac0398e6f03c2065422485fb0c8607a407a872d0c4613d497d845f08d211942e380d9212247e41ba836309fe1554a26866b0172304c6d58d231b6a35846df8d470d6603c41c5802281eb01cc0f081e9000600b4135805901ea1a4c236835d04920dea07ac02d000609ac0398e6f03c2169c0f481fd00b213d423e870306f60d741908cfd01ea131a124c235064507a603991f683c3000c016826b1c3617ec8fb948709e213cc64391d7274614520cac003005a09ac0398e6f0bf6065431d863f0e7e1cb40eb91f709ea11a4a9180eb212a16f40f5851f06ea47e412441d39152562c70e878d16290656001802d04d601cc22485fb03a61cb400b86232bf64c549d191f708da11a402c855526ba0d74a2683230cd60de40b59091017207a40a184c10329074e0398003005a09ac73792d323ee169c0e981fd03ce07840e889010a0107f6460908d06f60b14381832281b302bc06c41e98afe15dc7f241959ac2304c0ca8b4281ef07a45e54073800600b413584490bf601cc396862f0c521ce407b836903fa07ac10282fd045103de01680730e7218a42fd80f70aaa4b420f4cbe10f1a2eba07bc4490bf601cc3149315005a18bc396873f083e000c1358e1b040a321c34e81e90916095448090d71a1a4b7c1fa84af01ee11ba12ac41f23ba147c12a846e83d3000c016826b00e61cfc317873903ae18a421a80c9093a0bca0ebc8c10dca07aa092c14b03d215e42b982451e5101ce001802d00e60494157828b21ee075a14fd0d126ad0a2e0398671024a23040168003055e0acc3128c87086a09ac70d844903ae1b5432d8653216e0a2c86b877501920aec1d3829e857713fc0a5857f03d2118455a429f957608b6557822d15990a2e36a84490a3e427c1fd849309160b7c3b5869c83af01cc3128003005a09ac2fd8449190e049415781d70a3e10d4124c0c9069105060a0814d1dcd08d61d294c683cf))))) (q (q (q (ReplayFast.packedGroup 6 0x9ac1e580dd0b6e02145bc813102d2056421740a788620db427385a50b4e189c5f74085800201b4011800304d6007402680dd0ad610c41b684e509ce01f401e86d311824e8c04285af2ac2029a075cfad0ae63ec206ec01500023f8403e843106da080c7cf8fbd076e03ac287851301ba16dc07f834b2a1a054c76f40ff918212fc58e40eb9ac20b942db88c1078d021601e806f039a1b9426586850d72126407f83f90a4d01b601184310002000c00a85fb0c7e16942d381f6804700740019313000601b413583cb00da00740768023002a000411f800304d63f840268f9f0b123ef41db8d61010a18b42db83c6810b230404290b705c903766b88baf067234ba042c3b70db6021410581491056225c3c987131fb10216460803d03de164c04281c11abe175c6ae4085918212fc25d8e0a80db00740268023000601b41e580f505820f341cf904280db00540008023003a3f8407685890006013431c806d0daa42dc32d9043075a1dcc34081d70a5a009c1bf85c902d501b67f080ed0b1201b466d8ca90efe3362036cc2d1f3d00de0f588c101ba3f82013c027006d014601580ef15e6132201bcf9d048a3c02011c001000617ec2d280230c66189c228836d18561052011c0230006007401e8451009a43140608e15017e00dc36a92390546021a01bc01d0046000c2d38001002a00dc2c480ed00da3f8201bc03d25464234320811523d1008e00185a5000217ec01180370c66189c2288c23010900de01190b70006169c2d28001002a17ec09984510b1203b47f0803718462fa43b983cd07964184168869305ea12641c08137098e11c47eb8fd910ee3f6a01bc625084d009e121824f1de9008e00085fb006e009c00e80230102020c0008189002a0db42c480eb1fc2079c168814a804f00042fd8027006f189c2288414804f000c2d38ab1118200540008e39031216942fd81e1004d008e00081890006007400a85fb0046065496984510b1203b47f08037078e039c5ff4037803a0134001803d011a00040c4858906da005401181950b4e16942fd8fe11c72079c8eb8113079601440b5803707010656135862703ba3f846b789df00e103be23580ee831317ec20d86250829008e2d3803d2546423408a804d0119007600085fb261e008c21881fd0c6e07a400e86530cb2102c04290d7031100760f4801500024c3c2058fe1032a07a400180230bf607f411988c10796000c000840b003907a60118001261e102c06484310002000c00a92dd23f209b41e5836d090a144c36986d503d239c20fec0030002008c00a85a70b4a10c40fbc36d1c724112011c0010816008a098cf170ae63c4a011c001261e008c098418995ca0ad42eb8ae6803b4c3c0dd860715da2b145778ad50dd21dfc00e4023800617ec01188370191056e7808f9d114a3aba011c001002a102c98780231fc2062421a858903ee03b41b68aad02b507de00181890b1210d413692d3002a00047f08023261e102c0f486d505e21bf41ef93a283d30c7c0ad91ad1ab107861b691d7006d065620c8aec83130324000930f081604c20adcd8b1b121dec6c3403788a242dc381832305a60a146fe402786f6009c7de40238002000c987840b0b4e169436988c115624a8c01186250c4e0db48eb858901da134c0fe8c4d006e35541478f9c8047000485d85fb004618cc1c240238006169c55888c1000200542fd93bf082a42dc011414b89324684263413391822ac4011c023041104c62c480ed15c503be08284988047230455880268003000c01183590001006e204861a800317ec00184491c36006c0ad80230862014c1d4901722ca139c27293a30c7e411401e840921be23d481d84930002073428040018bf6006c21886370892008c20493b30cae18fc001883700a600f40ad92e900021b22053c169292501ce16890d705fa41245ff4023990e006c21880031c3611242fd9487202e000c00d94871c3617ec01188370192578482284e7086218dc86f805b00b20d22011c003290e386c2d3802280b71b8415886c880474114af0401b8046496c00d402d84d6523c21a86a323f1006e001802d00b61204135858901da01cc07a801b014e236c1e68abb073608b200dc5fb000600b402d8073016a03d424080ed0b12008c22482c1014e006c1cf9174816b47e41b78836814f120413585fb03d6477446090cf06a60d9c41b946d02664344945407380461024001802d00b612040768589004601cc05a81310892014c0ca803d04d6523c1d48e1b276640ec07780a68263014c2248083276640ec0a584690262062431491f6831317ec2aa4131800609ac31c86570261052e001803d04d6523c22480530752386c0c48657029604c6001803d04d6523c2248053075217ec41b91750b9208d40c140b5889200b4039805b0046014c098800304d600f4224948f00a60ea470d85fb08124ecc24581890ff6194c396831728da1c12039c003005a016c011803d04d6523c1a78449016a088403940a78c72029c32b833f1f55006e001803d04d6523c22480530752536c1108e1b0bf6020c9d9903b0036125c0c4865722ea10d470f8837052a47da0cac003004600f4016826b00b6523c1a78481089223040eb873f0dc201cc11a837a82830acc39f86c881df1cfc396945e814f18e432983c680b7008c92d80031c36) (ReplayFast.packedGroup 6 0x17ec0408451010a022c7f08095040a19942e686830d221d2403e837302d2050c07b814d0261025696883ad0756377a045c08104d608cc39692b903d63f842c48a892b02434407b408588a217ec0018081002a000433d801d118242cc35a81eb0b5e4d4416482c50b7a18d496883290cca1d24044807d007a141a040c4352609019600a80010cf6007400185fb0b4a169c311862f041a0054000867b003a008e31786230045013e01381c91f7900de04593a2804717ec228836d0a0a105200ec001000617ec00e844d004619c43b184150902161404a4023800617ec01b8065009e008a01bc00300ca00dc011801d009a1004a5b82cb0799019601b8023003a000c0328075809a52dc036c3cb01ea0f32032c431086a000c01b803d0046007422680010bf616942d381890c66189436a876d0ed24e8c04594430b06013404483cb079a19a405782ff0646021c1c080b903e500de0018023003a17ec01b804f0002000c00a806c809f176c31f40378046007422685fb006e008c00e8003009e189431681eb0a3e0bd4a5b83cc809f0004205843500e900de03985fb0ac9008e00e80230ce2577a011c01d00ca0134a5b83610006013c2fd8023106e000400a8fe1006e02141b2863f071a0c8c13581d90101021620f862d010a1b4c36a81331c51021610f8221009a52dc22694db037e48bc248865b0ad100de00a800100ca007400185fb004620dc02783611fc20134a5b803706ca18fc1c6836d064609ac2a4816f118602145b38545216a152c6444037802a0004032801d000617ec0118837009e3f8402694b7089a107c31681eb118203e436a9329228e02e401b40f9807a01348ee80891f3e03e40138fbd076e337487f8c1e81f30d3c91c91dd009a062c2de92a905bd0216460808181f23ef2027c0030bf6008c41b8065007a00742268001002a4c5431b8639086209ac02694b7010207340ec94db009e05cc330854d054a3ef2040c0150002007400185fb004620dc31b84310c7201947f0826b083e02040428d6f1d9a40f43318c8910c615440b788c30d8d0216026803d089a230425484bb098216bc2b083e1010d020600e804d296e000c31c826b0bf6113498a803d011a48e40da8205050607bc0158ecd10c61d1a011c065003a000400180150246052402694b70b4e169401e844d0bf64c5420a820d0ed218cc9d1808b0296008c86294f480470134a5b844d0bf64c5420a87692746022c24485a50b4e083431980f101fe0d84040810706ba119ca4180231912198c04241078b060c24083414b918212d42c1920a8247019400e80010006005409181498c4a189c20094f30da61b547148e710267155c6fb4123803a019402694b706c2000c2d385a5007a113400085fb262a105407f820d01e21da431993a30116023491c82c7036a47ac015848908ce008a07fc5fb086a0832032c0010816000c000930f002a17ec03288371fc2032456a83bd1f3d03760008075a61e1562032c003003a000400a80650c4a01b671c840080cb000c2d385a5003a000498785fb01ba0832010cae503d623042f08aea803b000400185fb003a19c4010826b00ca00f403a8637083601b41ce8c17060101b600e86710bf601d431b841b262a0194010800311a601b407f94db0106029a07fc01d0ce201d403688e30006019429c8021009a00f4135826d01fe1f1425e8113810e40d4330812281ff19c42fd863708364c5498f84a90dbe12ec04a875d01fe2a142d7406d8006019400e80750a72008433885fb11a60054000826d04d618dc7de841b262a00f483d806d039a0764a6d804f206a198462582a480db007433880752616000c010826b150a01940268003007a007433885fb00ea18dc20d931520f614e401088d3002a00041358fbd0b5e07bc04481b5042e01b481a8ecd066503feab0923481f305c446182a480eb000c032803d0042007433880010bf616942d381d50c661144026859506da00ac98a84150dfa475c23684f480cb000c000930f004209b400e8671004b102c2ac4021803a19c400080030bf635ac31c9333277e10d40c4931508421d749d180f90116009401087a1078a0b1c07f4021804a000c00e86710c724ccc2fd93bf262a000421081890eba4e8c07c808b086a169ca448d6b0042238c03a806501ff42e4042407581162a14254858308dd0096001801d0ce218e499985fb277e4c54000842103121d749d180f9011600f403a87a10f4e0f0c07f8107004a03bc23384c6820f4c54210808b007a4554043835d01124e9433482df0172123408340ff85d248e2045c03d044207442e794da80eb000c00e86710bf64efc98a863900024ccc0c4875d2746108421a94891ad600844718023094612a43e2402388de01d40114021800603e401e801d0ce217ec9df93150c72000499981890eba4e8c210843529120084026808d01fe1f1425984a7022a022a07fc00327460c1c25c84ad011711bc08980752462063c8ba4021807a022c010915481f30074338800108164c3c99980dd886a1562042c66102e65032036c3fd24721b8c98640238646060a00ec023000601b4136801d086253ca036c023000601b403e801d009a11440428619014f013405f8e15007a0b2416e80f9020207348c04085802a00040368fe1004610c42fd8003014e18dc03e801d009a)) (q (ReplayFast.packedGroup 6 0x76219854e802f16942d1401584b62992001c5f10d4d00060108015000219ec00e80170f361ce433880030bf6114446984150cca164c011803d178e0f12011c0010042005433d801d002e1e6c2fd867108a210541df8064802f0084338802d20be009401086710bf6114498a80030046087c00a80010cf6234c91c94db009a007439c80170102009c016803d0e621cdc7de8037010602fc0538181020203f495c88c302de073c3974037a0f622fc2c98050805b000c0118025043e00f400a80010cf6007401087310e6e19c42fd86d30f561e5422888d3009a49d433294db247202242c980d5020a040423e84c50106485a012c0010bf600843388003002e020498780248047005c011802d0006008433885fb002a000433d801d0e7202043988737009a00f481e83450b2607b415c8112805b00842fd80030ce2005c0408023019201ea011c017002a000433d801d00421ce433880030bf61e54011803d08a219942c98a8503dd008e00a80010cf6007401087950f5617ec0018671002e020439c87370e0e4c3c22888d3040a199493a8027113e173413d815b150a07ac2d7863506da102c01187e702e2230c5d08b99064e2ea2011c40b04f650940118127017219845394023825a04dc7eb80231d863ebc4528f1480470bac7ed4017802a000433d801d00421ce439b86710e0e000c2fd81e5004647e409b801701ce00b401b91f9212219c42fd84510cd2013c05b82ee809f169433880d702d900b600080170006008c8fc81370bf6008433881e5002a19ec00e87390e6e1c1c369806d1f863efc1758fcc802f008c2fd8001004219c400a867b003a18bc00180170c621ce439b845129e610542058261005900de7328e6b05d639a2011c5fb0002008433880150cf6007431880030e4a1ce401181df08a2234c98a889f006e4c3c205804e80db1c949d180e703be07442fd867103ca005c31887ab0f2a199c0fd9101006e0e8c18a807f00de020c17780ef08ce1312011c5fb0002008433880150cf6007431786310006169439287310e721cdc011845111a60db40269315113e475c9d18fbd02de11b41ae8334804717ec00080210ce2000c00a867b003a005c31887390816114401687950829008600a80010cf600740018021004647e41b783ca80470054000867b003a00840118743079501962058064805b01c416381b523d5008e0108015000219ec00e8003004600b403a8003002a000433d801d004600b40108451077e17ec205806500e601f2011c003002a000433d801d00421144011806d00fa0bf41eb406d88a217ec1ce806c80fb18ac0f58369068501962b2930a805b17ec2d285a70c4618bc10640218006008401f806504da01f41b08015000219ec00e8435089a16a48fc8a8903d60d94a79808b005a05b2010c07d06c201f42268065002a000433d801d000617ec010803d009a0214a5b8095015e18a41b2838d06da13ac191862b043e088433d8e3901a61cfc3608fbd02de0cd2069c1bf0d3a42d4a8d40af843e088402694b7010a00f422685fb262a536c91781bf00aa020c45f859321c6198c08286830d2215a43a4826b2571025622680950c5618a41a181eb23ba0d941ba808921a22d9a04ad03d068a164c0f6826b0985008603e844d00ca0054000867b003a000c2fd930f0816021406e862b0c5216a417684eb0042240486b808b012a1a74064951b0b8642d468692df0181025631586830e7e438c01384d5196d022e16582db0451021646090b321b61ad42de81eb0e9218d41c6407d800601f4032843504da47e429e800300fa47e409b8015000219ec00e808521b61c1c2c4808b012a4c3c20590d725a203b40574095802a000433d801d0e0e000c03e909123f204dc2fd80650102022c07a858904da021486d808301da034c0708095015d03867de83b71aba177c6b140d3800601f48488085002a000433d801d23f201942c4803f04da436c39f872d06ea07c40db80fe812b038465a408ba00e4044175900c80fb0054000867b003a021486d80650bf6022c218874308a201f41b683731fc2145c069862b01ee025473a860f0285034e00a80010cf600743a180270bf611441b984310bf618ec0018015000219ec00e87431f7a034c07580f90daa1964329951b202d034e1508f9e81170054000867b003a021486d808b0c563f842c4810681170054000867b003a021486d8fe10116009c2c480ed012a425a045c589011601340428003044200f400a80010cf60074396873f1fc2436c083862906da0254091802b08da13d4069812b1bbe38e49184123802a000433d801d0006436c0db80ff03a5041e07680950285022e00a80010cf600747f0808521b6435c968858908164c3c0458125015d0146037808300a103fe03f80831c721a742658463099902be6c38d550f060c7a042c00300ca0054000867b003a021431581eb0c5202bc8fc837508a214f41a140f9876e32b43c08cb081eb3eb47d882eb1f5d02be0018065002a000433d801d010a18ac0f588c10a3e477431485fb08a20db42db8021007a5584057802706863f847de807d0a7a0dcc80b855b1bee051c70740af83d62304360867b04660dd47f0858901da08c48688e3923ad0086987840b0192008415a408ba61e102c65a8cbd0f1a3292042c065002a000433d801d0006) (q (ReplayFast.packedGroup 6 0x35491840a7887a029c75f40d5855e2b1c0dd816515660c9448b84f70e760f0c587837d15b62a3c35681290f9a076c4728a9d0e3e1ba42f784db162220f433185671612175c30840bd809210f475980a78aea047203fcfbb1f95006e001808d1d6a3c1c12f91530fba415405e800301560324783801b02ca053453e401b81923ad4783825f1f7e0ed413b8aa7169a001e0878a58800701fc055800300ee035496e8433011a01248b980a70a42112c1958fbc800701fc046843d0156049c2ba845b10e61fdc00184fb087a116c43987df04be2fcc04c4003809210f42ba845b10f222ec03b80031e223c14204801b16322b647874003823210f422d887320d643ec3ef832509ee097c5ed8005000e4e24852819100064bc4354871f04fe4c6c9f94143a90e38e2099c25f2241049e03f808d009a3eec21e857508b621cc43c887b0fbe44744068049024e112c8908eff105e053c34d4131a9b6017206ac0ab29ce01fc046843d0aea03548bb9388824f3c141338fbc824713a424f40b784b2097c775407f8156023471e807f016e10cc96e9173014e3efc7a785431fd102de03f808d01563c1c05b81231fd211142f681271e9e04ec97b87dd20aa5744a3e41278bda1114192825f1c7638fc27b8165006a05348909107224a25443f287dd0d52146c41087f309b210740d9941c82473c1c12f8123116a3d3a091cfeb0e760c9471e84f702ca006c0a68e3b1c7e3f5c22083d10be2097c04c8be30fca1f742b387f320ba136c26c86a4816f3c1c12f8fbf02a602643f2911d016e54047f440b79e0e3efc13b825f02a602643f2911d0ace0ed4417801517064174655827b041616646ef81eb29320ac421b407f8156539c0468f851e0e47d43f2856700fe167c9be407f9f0a3c1c8fa87dd10d61f9488e8259009a0f3c2cf821101f209949428b05053201fc7f484170bd62d140d08486815702340558fef1fce02dc0968eba816f3f9c0248fdd08123fbc2b6843d09a2116c43988710fbe21ac9ed80c7045e3c32055c08d016e02ac21e812318d64e6402488751fb243349c483f1007e49dc75b84052045048e05580b7011a048c098843d273621cc87d8aff09a2049c1348247133a4652093d39b10ea433443984d1087a06e475685f1232a086409394188247023405580b702624e6c43a90cd10f24474439856d044e0f3c0918219153a26146368c6325fa182c3048c2905320bac050819b155601ac25e84a7084904c6268843d273621cc06381428247089c1e780f91d3902ae05b808d0156048c7f18eb50be2091c0988571043244647df826919aa30a401081ff212a043c59741319fae22347df82690551048e05580ff844e0f3c09940ab816e02347f18123015603fc7df40ab809a031c01d8269229602ac20d816122da3e4c30c8f4f02ea09ec08091a9035a550c3fe40ff84ba03fa091cfe31f0a13441e7859f1472462c22284411fd23f5c20483d8816f02dc091808d026205060248f04826310f412f804928523f6205bc123011a3f8c7838fd704be02dc8bc4123828204c404681231e124e6c438886b10e615b421e906b09a24654009925f04f61024083412382620234091843d18d603520a0c131011a10f40a08f0909a24e6c43980c90287245c8ca4141811a04c412f843d024657ac75b4131826202347f18f0702aa097c8bc87e320e65084384871522563efc40487dd20aa1f942b380ed0ae238ec71f805f07b648a40d48473081241742cd886910ce211c43290f1080e34ec5dd835f197504ce07c8f848263032496b8f071d6a09ec6ab412da7361014a85411b84ba046a095c5752711049e003842a824b49e4ae5412384be10f4a14411d805e2f6a089c5870aea2bf2083d35d2a823d2a082c10f0a3103fe2f8911881fb2a1c7e940f98b3e4ce207bc65f07f503b626881550ae241d2073c3b51ed902dea7487dc811b3e947fa808d01ce3f9475c8219080a03b407b8fed25ba3f0c05b834c81ef101407ac21901df4f5c9c840ed879e089c0758c6c81cf02340738fe481d7167c7c440e78076012406388f51fb5038603092870699037610c84aa811b3fd47f28049011a0324785825f1fb63ae4a5e88a4811b3c2c7f28ff900e601247ed84090896394412f807704e23e2401e808d1fda006c7e18277002a32ec10585e525d2339200dc4090e76006c1e183c101b102362f8803d08124e4c9ae84930916014c12f857b22f2448c3f287df1f86159c88e88730e52417422e85e305320ebc34a84a7094a02343de877729b5035e112904a81ab00d45ed40d384be084496340bba342525c23e40b7a7aa20a2053c451239253cc063926322e6029c0c740b19d0e22bc40e9500815f159c8c640ad8422205a04fc3bd012b0a0412282bf230d022e43c80898b665342042c24f023902060b184e9086202c4887874f030a02ec17d407d829e2eba03dc2c3273101d6087935a80df112c02c8753087a15cc438806f273a21ac13d85b31e96151c1fd407380924e5c7fb8fdb05220afc02c844b07fa22cca8c4071857e22ca037c44b00b215cc222875310f221c49ce88bb10d616cc8ac83fb082e095a036c5f505020afc5ec406580923e7a028c48305d9013e2c295108097321c0564037848e2182016c5a70281009e2238912804b139c025402388623e52010c44b013d) (ReplayFast.packedGroup 6 0x19c7868655068d040e21f81830521019e006800100ce115c787406780ce10140068281087e016422582911e160864964887900de447445d8f11052e0a4ca4e84e1075e090c2d987511dfe2c641fd8739094653c2033c0010896541c06492f880af003403b80590432089c081806700ae3e2c3b88241035e1014614822318a602947fd818918c606142bd815d8cba3fba033c00d0432019c0ae818b1f1105760068001043205747fb818b880a057e2ba93d882bb01e40064067801a000402c844b2a0e51a42d980671f1a10fc0ae949c80cf000410c9487006601e472d8e57048205247f891090af621cc43c887522a2203c3e590cd07660ef41dd92730bd2019c8b785a12699040e00682270432040c7868057048a09d46144103801a0004081939702be3bac7c684050521057e0af819082070034000805927be51a413d818b2592040c787419b9f8e14a47ab4195a8da149a0c8d1f500f23c3a0c5c8730fbe062c8e78422831721e488e88730fbe454c149820f1dd5062625e810f1649061602b8ff50ae6000a0c1c3fd15b22c62045c059091e022c1fd414ba60e111c02c848f07f616cc1fe843f051904860b2849a81ef52fca4e40d58d9a1b3c3264081889e016424780f71e9500a600094870291008e2f8814a803705d40e1400d9d46006c0008fa700523e94011800d1f46389c0248f9f01024b747ce85f104a24e6443990fb0fee184ca9087111e8602f47d54081803600047d380291f4a00347d18f73044e0f3c2cf821318da03542c3857518c100a600d800d1f46008c21980491f3e016432e401b804600347d18e27190e00a496e80491f3e006c7d3826d0292020429a401b80923e7c7d4860700360116225805908661474247814505f20fec37d85c50c0900a67b981211f51006e7d281590035008e0068fa300ca3bcc011800100b2101432a91532bd61f7c21e88731f4a0fdc32e40239de601940068fa31c4e321c7d4843f008a29d4af58873047e1f7c874813700523e9c0a48fa500de3eac39b858700464754a3640299f5229d4032800d1f46181c33980291f4a01bc0464029a7be1d1424780b9005101167d4843f1de601147b9417f82b202320b9c0491d65034612985f102ea01646f18de728d2061c748813b013224f43f287dd0fbe103c875882120aa21cc08f90a50c225674042936501a2166c2ce8313283905c687d824c82df098c82741498862112c27185a905da17f42c0848f21be4dcc44041458b024aba014d35d07fa561c014400d9d460194225800d00023e9c0a48fa5091e541c0b681451e8505b6225818709de3d2c3318568829300040a48fa6829704fc26b814a801b00347d4415980de14ba006ce251c4200340ac401b8ce6006a0b5c0d50ca61b8c9f1415d91760572028c31d0e0201420aec87914e90566087815901f9056e21e856d287d0516087857b019e051401884d7272221cc43a887b1faa1fac3fb90cd101a213c28480e322722e3c0d58a8f10aa22e20acca7510ea43345c740fd82a203f20a5c5b5061a094444a41498be210149c8887508564334a0b4121824229d2094c24d1d39049e96587df10e61f942b3859f26fa0242022c24b2bd5010e1328f82801b10fc087857b02ba53ac202887110ea21ec64590cd101a47f4035876703560034022804304360ec491b817e81fb043c2bd8a75080a21cc43a887b0fd64334406924923fa01ac3b381ab08ea0024022804304360e2c82d855c810f013428580fd010d0496437869e824708442cf8039233e2044ade411d8e321f943f1856720e657bca604113807a536c0434103a25a3e3207fc0491fb1035633c80010ced02b612d8ed1013102ae12d803502b241fa053c59f01590236001801b1f4d01f629d8766803702340018fab003601f47d080a71f4601fc75180ab24263d0a055ce2701a9029e0328fa080fb006c001808d00fa3e8203fc03b24ed01f621e809110ea433443884d12126003448b80c72bd23a8a03ac0530c9500761ff8f9e8037000c779808d28ca3e84001c08d015613dc0018ffd1fce006c00e807502ce048c7aa8cff24263aea03ac08d0156000c7fe8fe71f8a01d42948f5480eb3f9c00d857502c6161c9af8bca80373f9c78686550249000e055808d0006006c03f807525ba01f475f929b1f1d01f621e8575273221cc24f8587099e28b48ca4075800601fc04680ab003601d403e8f590a523f2203ec575273221ec406807d01fe040c1238587014d040e9cc803f10ea43342ba8b87047e161c5e5840504320cc40cd806a814f33540508afc80fb3ab4a658e9080eb01fc00d8003015602340b1807507960f7403e8fc880eb029c02481430aea4e6443d880d01aa3ef41da807481ff0874139950881ab13a4219844b05da161c1e492b70b22067205ec4e90866112c05e40a780923ab47598575273221e443d911d101a20bc13d82b71e9501fe04680ab0006006c03f8eb51f7e0ed405381051e9d029e7df83b5014d02f617686010791029e0b18fbf1d6a043c0a78b21169a2eba03fd2dd01fd006e00180ab011a006c064807f02263c4203fc08d0006006c064843d017a112c02c8c0f00fe1864081935d07fa2fcc14d407f811a000c00d80a7019202ac05e92d7181e016412f8ab30092050c03f8077087a09d406a954907fa00d414440d58302)))) (q (q (ReplayFast.packedGroup 6 0x4e64438886b10f24474439880f21f615d421e8eeb016e45dc108805702360a4ca4a9005038e185414c841704f63c3c356838900ea11fc2a081072649013e779800d009208ea022c0491e0a00a4785867302fe3c3a020c57b00cd00a60068029007a01dc020925b00923f647828e390af601342279263018e3e4c02a80fb0226045425e8afd246219ca014c00d00ee0104014804524b615ec02783fd003a0ffc7c18e3904b2167c80283971fbd013e006925b0af61174024887302e23e0a022c049001a496c7ec4041808200a4219800d008a10cc182800d24b60124006803b1f7a3e7c1da80c725d6021c3288ada808300a4020800d0092496c7ef4041801a496c024804125ba003401d8fbd1f3e0ed4063808729ed0106219800d008201160b38cfe808317b4006925b00923ef47c18f9f042205bca55951c8053003492d814080374a142088bde802f113c9e3864880230844014400d802e05cc006801700823a2c00880c925ae09ec00d8eb9087a15d49cc8bdb03ea21ca00dc017008203246078e8b0022006c27b80d08083005c00880451d724e6443990fb0252005c0228eb90082006c6f48011001a4b74756918d0a521c4474880bd1d7d011600d843300b21974020c01700823ae475e80110c0e05640274041802e3af40068045008101c610585ae808b006c00886070089006e00b8eb70af6005c00d8eb680830084745401b802e378c6f380711d724e6c4398871008221ac045847f26ba0ff400d408ba0d60034008843d09a2056c0ba8f4b232a09eca9740718896005c6f2801100823af4983848f07fa541ca91845d02da21cc43d8e911faa203409f94b9109e11c475f929702ea489c0d34041887e116c43c911d11760102027c67301190106008800d048e0a0407b938880370044006939b10e641ac87d84d10ada10f412385f120ba4634a9d919901e6166c384801307a6497c0c9827b04fe23ac7a58d990035005e008800d0092005c0278f05261e097c10c8040809f0034008804f002e101400682190022181c04580710122112c00b93df2a0e198c0a24071802e101400886070ce63c3c038817f1e1501c6225801700e20042048cf0b087a195419b94e28117005c784800d0432004430393df04f61954149911d10f24e42038d3df2a0e09ec2d99544809f097c82587e1219a08642028f5f01ae06840354041abd622940209110802f003402480110c0e005c987840b043201c40278fd925ba03847de40718c0e3e0c113861c809f003400b8219261e03ba025c4eb009d005e006840504324f5c006801100e2005c123804b080a521ca07936508b21034207841129fa3f0c7fc834d017a209c7a9813d061a33c2038c00d00964b7421984050432016400b865d02be004494d8f888097005c025800d0022091c20282190c860124045887310f221d487d911d0f9643341a6949507c60a4c0358e311f8238b413f827d021a17c482e883b108203cc2cd8070811700340088247080a4e449b284591f82060c7f9834d267e209c57c8f510fee41ac76b404b880a003410c93d7009501c646688a30dba1152025c017009601dc202948708924e448b3818307ee4d942b59507091e452c7f985c70b8246ac94b8763245e10b427580b900e219aa025c405001a08649eb8011001a086420282270c0e0f3c03b948708924e448b3818326ca0fc42b59507091e3fcc63685c12356012c2758071878605aa037c0311eca01aa033c25d00cd005e00b800d00924c3c0378fde80af0964827401780ae0044303800d0ce6005c96e8045011a01c420292c902b221e47e1911d069901c600680111f8e3fdc10c840504ba0e4200bc0110c0e003433982270432005c0384057801a015c7f8840501ea0032038c607079e03e47c640679d02055c1f340118092004475980110092019c7ee4041887209ec020839480cf0004024801100ce3f7a037d50b2591019e00680578432005e20293d714e9004600b80111d7500a60d78241044500460008057002e003475e8011050200a401f826d25ba4aec033402980023af400682811d3a492c1209079104a187c0064011802e01dc02b80291d7200340008ebd087e3adc03791f9026e4e6c43b82eb02b20a042fa887310f21aac21587f720d6447445d801300225404270823d24421d54391406f9d6e00a475c800d00023af421f8e9d24962c0c41085b310f214dc58c40679d5a52a4748402980ce00a475b4067801a000475e843f0896022c0484057802e3aec000800d1d163af4010c0710205005e00680170042061406e402180b200340108875219a51a48114021802e00847fd805928d20fdc884815c8043112c006843f011629d200bc06700ae003403b800123f2005c0108ff700de04b47f8406fa5ba058c0cd402180020164a43800d28d208640a480ef1fe1005e03b805700ce00348fc813704da10d402c844b290e06ec21f814b14ea21e445d949d0b662c6400b83fb0042067424584a901aa01bc1aa85a70e7a0652037c43f10f222ec2708751223a0a047f6821900de540414b8ff31f820ebc39c87be81ab0164225843f10f222eca4e85b307f611fc270828101aa21c4435911d10e641ac7ea85f50af6540407e92fd23620804037875509ba004c3558723047903f672580fc83073fb42ba91668297052c0064067801a) (q (ReplayFast.packedGroup 6 0x64c0f5834f007a060422f8a85247201748b8404182f603340858040810b554c89e4013802601ca03bd1bb23220212009c01d002600a404f80b6804b55dc0744013816e004c012801d012a0ed499d807a804b02dc12280130b0e0094027801d00364bdc140813b2a2e1f94840811b011a01ec2b3882104161c1c01e9209083a14ac2cc81ad24fd00960098587016e10c49b9929308ee009409b8077011b023400840778026139421680b7048a0d6407d826b04664e8c36c82dd05ae1b5403b818f17f503ee00b8168811b46fc00e401380e6011400e80b7011a09142fa8012811b02dc92d82bf1166023402440b7802e0032009c8230fca1f74410906500265024021403b829a0ed405640178076005c044c01d002201fc024808900e500ee00b80010022013c975827b0be202dc0394017809a00ec1a080c721220084027807301f6005c22891c925d604a4931817504f64b741348247008a0fac09381610202006c0d691a9204e497200bc073018e4244027801d006e17b403d825d02560114743911900fe229c021804910da005a095c073006e01ec1da80c72122013c12e801d0bda00ec09640fb80e6031c848804f00761664095801d0bda00dc03d825d076a03ec096d17b24aa10cc09b8107010e0a0491e811e81f701cc01b807b076a031c848804f04ba00742f6804d008a446403f804300924ec433992610b7213b46b64037803a01cc0639091009e0084026803b0682452c20d807f01f600dc024412b80e6031c848804f239205d42f8824702524b74134804507d6058400d91a92bda1ff2094c073018e424402782470be24bac13d91c902ea114403d8129008a227400d814f010e09e2094c07300f60ed40639091009e091c2f891c902ea055c077886f2232010a093d4db069e557c0f5403787fa00da091c0310245049603280430fea006a08dc25f0235048e08780e482430904008411f903608e2086c10f2482157202fc05f00e6043c086411b8132414c959411580f6013c058801c821b040c03241078086150c00d4103802201241078047039503fe1408567223a2084904829320ca16645f640fd80f2004207cc7eb20d6496407240f7848a00bc22284d123ce476c00991bc81eb097414c40f38002013a077c01b00f61c6404387d5082503ae2928066816715f405940e38c061882033c07b0e960f2c0338ed281c3549410182ec80cf1c4438c806681bf167c00840dd815e224a06bc5f104a6449206ad2ad25e103464498567233102f627482ec816f091c09140b3877a1c3c2864091a70e04d2042c1470109023622194de8117113c0df4089888607e2001c0030875021e0018ca280f7000c7df4077800639da039c0031f41019e001901e80cb000c75a4057800638ea029c0031c7d013e0018fe68093000c7eb404580063f8a021c0031fc900a60018fea8043000c720401d80063fa200dc0031e9d00460018f84801b3c1c001c01b0022000c00080491fbe48040018001001a4e6492d8ff6803700440018001001a3c3c024807f1fbd0046008801b00420124049843f003a03fc6169428803b012400e807b1fb500760248143012610fc0018077089e30b48998291050204dc01a90810bba2c0200dc00d008a0046006801d00920044014800d003a012421f8f050036102443c808916310076006802900063e8c779812500fe3e9400e95b51f3d00a6006804f0092010c008c02900fe00447c14043809e01240018431087e0034782925b08123c2c9ae8b190aea11fc2d9949d116e22f444c881d09ba010c76e874309d20482021d5011dfd00a600193130019006e024800d29d64e647ec925b1fd9000e001800d00363c340248fdd24b651947fa401b80060034024807f1fb9000e01480530092050c006804d00ee006c01e80430896496c20483f50926000c0988f7d07ca05d412f910b029a1f943ee87df0ace208482a88732732393c7258f5322be42942f990ed11be037c2ce859b0dda571caa8400380ae0034021925b0052014c3398ff7000600d45ee4057801a010c92d802900a6190c339800302b201ca021c01b0052014c02480431fbe1144006804d0092097c01a910b029a1f943ee87e30fbe447482a880910e64e647ed805717b611742ff84111fc2441c99f85e31e9a0a4c9a790ec80af0034026804922161f7c43993991fb652dc3ee9055029a00d401e814300ee15ec2bf80ff1fc24cfc0de885b1e9a33f424881750056536c87681b5051248e49f040438052014c32186730bda10fc024825f006a442c0a6957517b644943f280b30e8215ac383911d11763f842f185d50c8e19f414c401b8052014c006801b24b6442c3f287df10e64e6407594c280370034026804904be3e0c0218fdf23ea006c093912d0422034c94287e50fba15d42bf80ff04f6003c20b911d20aa3f6c7f0885b0b960a640ba8f4d033e047a029c029001a0116032925b28ca3e92020c1a32876038a014c029001a013c022805300fe00340248fdb273221cc3fb805701fe01040638fbd04d22a0c91481611e99015e006939910f620342ba804925ba3ef4a6591731e99014e006807f00923e0c7ed859f087a04aa022c00d009e01dc0148df51e1610f42ba9399009221c4782886b00a6102402b803d008a4d7423f849309ba04c41f28edc80af00340248f050812) (ReplayFast.packedGroup 6 0x10d42d48021005a007c86b87fa803f0634227920b09d6122400f94490ad100b6039801900a20104013805f00c2013c00b800d29620904008801300ca043c033809d086a00742278021190e01a417685fd005a47bc90591dd248a40e4036402d8e7e00b4159805b10b21b7c1e6406980e60074140844f086a16a4010842d09d64ae4a3680b50ff6023c39c873f08a61b9459c802916661e0c59b406780e642440904019803201ec0a7801300ca043c028844f002e0034039805f00820ed458d8a59030e13bc59480a305da0f2c040933f0092491400e4019803201a4033801c80d303cc039805100be018200cc01300ca043c0288017001a061c2778161025e01cc00c805f25762c6c0a8804480cf004c032810f00a2005c006801b296201140338a5900d201cc8739027227101a600d813900260194087805100e6017c1408061164e2cac02780b908ea11cc591817700d2202c68980290b0a1ce459684fd166101a6029911d104241940d881b300ba08548fd405180a2019e02f807280a301cc0098065021e005c0068051004e0104050816706ee019c5318a5f008a0ef427e80290b0a2982028c01300ca043c11f844f002e00340c384ef00ea21fc971812f014a0c2c00f82ed0b9617ac13d83a30472014440f8e1f219a0204081405f889e005c006801300ca01ac11f8069030e13bc03a887f25c604bc052830b003e0bb42e585eb010209ec1d1823900a2207c70f90cd00bd01d62778187089e058405480a11ed60bb2034c06b0026005c00680650036009c020813906d602840b3826f04d20ddc022804f002201a480d820f00522a64733858509fa2a6a035c017001a01cc00980650212113c10c8075091e4c1ca8383fd097a01ac8e287d30fae01043fb8809004e123c8e2801b019e04dc0b38045234e344c0ba80291e96158c94b83ab224d01d6032821900620124987840b2ad20074079824715524db4610406daa0e0122034d1130606015408b406180c20ef40148017001a009c0208167008a004c032810f0036091c5958585165a13f40cc91a9015e1ff2030c013002e0034013804100ce091c030406780ca043c134836b0142004402a8a5b041e045c1818a9480c3004c0328017001a009c020810f02ce01142278021190e018403382ff2b1a045c16a849105a2193c94b925080cf005c00680270082059c022801300ca043c00d84d7027214cc02980570042321c653847508e601a48ad806706c632541888313204a2dcc014804b0ec61ca4658858b22f901a638784fd0052161465440678c0e19cc655406196562ca41b78b310e1e13f4014858516590106013801b0272005c00680130047019403d801b008201ec00183b5003600040798069008a019c01180ef08261d8c2b581752a720182034c0f300f6000c043801b089e10cc070810f006605d442d83cb00d23252019c72b100a068a013c01b0272113c00b800d004e01ec1da806d000203cc12e808700ea00cc2f88aff09ae1ffa03ac07b01d60f2c21980e12a1901b603d8041aa2e0072019c0450866547a013c01b0272010400b800d00da00a4019826900ea013c01382470ce62e0a013c891083e09a403a804f00261d8c123802700ef4c3c0be4033802e00340148075009e004c03280110066029a03ac045002601948fc873900221614107822714f501b600b800d0026019403680f3009e00748fc80fc80db0104022870f01ba213a020c0172962003200bc013012601cc02080430192005c09b813b10fe006a020c073002601940498041003a03cc036827b20424f7c024406d80260194a0f8072808301cc122801300ca00bc0298057088a0a0407b806d0082013c82580d7012a2c043f28bcd0ace208426c84db2412439c354858d065a5072020c073002e04ec00d815502a601140f1807a802f091400980651c461f9488e801700820176149804781e60a0400e40178026019471187e1219a024c064802f021e005c96b8049008e01040314017802601940878e230fc243343f2882104f6005c020c0130432019200bc02f2a8e018a00ac021190e48bc83b804327a6006a009c017001a053400b801300020034039804f04be02643ee90550fca2084228804d0be2005400d804100ee0c3495340418026000400a801b002e0034039804f04be02643f188090fba41543f2911d0ace0134852905d0082037c0098001009e005c00680731cda00a412f804d007a006c000804f0be21f7482a87e5104248a48d4804302ea1fbc821929704f633f411b81ad07f10106354805300ae00040278045008200a4914804310b605d42cd808480830004027825f00a60ef48ae827b04fa410c0ba913d2896068c26f81110216166c8fd40158026000400b800d00e6013c12f80990fc620243f2911d0ace1144026801500f601040148e6d008a42942ff81652a650106026801307ca000402785f10fca159c3ee80730042321c99d933f008a010ca08905d0092037c03a8493007a04c200ac0130002013c2f88017001a01cc12f80990fca44742b38325076a09dc00a82a70556004407a93a10c21005600b801300020034039804f04be02643f28851076a0c3c1928035009a0f9488e856700a6015c0108c8706a2563c38c8717005201142c3933f00860104055801520ba0f8c13d87c90416166406f859b2086))) (q (ReplayFast.packedGroup 6 0x1c0068001003a00242388021190e4b7403d800300e60054136804f001e019402680c722e6041c585926100aa12dc089400f850201ec1da94ff104e1fac835925d001e22aa00ac007001a002c00892dd086601cc01f800908e22e1c95d94f3026e008c0924007800e09140394007829a001c032802f0002007400484711c461f943f088210fda048ca0a80cb001e006c00a804501da010c27781872b3604d200ac00700ca00bc0a68e230fc2043c00484710fda048c06d94150036003c06587e310121f944108001003a13a400a807b162e0c2c048401582ca566c955400780e6002c0088001003a00240038607008e005401d807a802b181c238826b00e6011c01a814d007a09142fa809b0fca1f8488e88210fda017411b820b001e06b40124007806a0534039800b002200f4000801d001211c4027825f02661f943f088210fda03fc83282a729750006005801100120004003804d00e6005c0068655029a006400a807b076a007c6ef827b0159007e0038073009a00240058011002e003407980010caa006400a807b076a04cc3f188090fba41543f2911d029a00f422884710042321c0ba94d5034603d408e911f008a12d423c847b1e36007c00d80bd0a4609dcad5915e803f003408c8087289500661f294b71efa006cae48042802b321c010800908e2002c008845101e6001c0398017001a053401a800102661f9441087e10fda00642f883250ace1f7432a803305920b6401c801f0416020c06c8049210200542d84039800e01cc00080090016004400b800d01e604cc3f288210caa003c067925d003609ec20140338be201cc09987e10fda1f944108567006a0534008803d009a014c02b8021190e536c00f80cb001e033c066802b20ae49740da838f05be0b843e488452249007e2f88073002200f4029805701d2039415382e7021618442cc86b103de0ab40d688330f92497200cc03d009a030405f8e1504f6497c00781ad01ca04040848112802f013422884710042321c1cb80c70252498c13492dd150601140b084b70036044c0678055230a010a003c0f300160044004847100ca001c00b92dd001a094c01780970fca1f8441087ed0032007ca0a801a803f11c40b281230196003c06a4019a5ba05340064017808a0544003800b0022002400b8019008a03cc2f8847100e6091c00f802901a2494a00fc471024a01cc00d804500ca11c400f827b01e6091c26b85f104320a4c41388291faa41ac93590cd2972497c0cb902a803f0194079824704d2011400d84d708e2008464380330fa61f647ea87f7223a52e400f804904320f4414c9195033243b2019c06504d20084643801f00924c3ca09401f8b0a012c3b184512a0e123ca6485c70b822a3404583230e520abca874019808a03cc032800d0732094c3f090cd00e6032480188a5297a012200bc045000e0194079800b002200240398247002e09a40b0810f163612dc250805e802f01cc0798247001211c400680ed1cda010c99f8028800f019403d800700e60ed400b8019008a055c00f804501e6043c99f80e70085007e03d80f30e3209442f880010036021c07784132a5a047a00cc00700f601cc00b83b5001211c400c801f00360194079810f024a4a84019401f88a2001c2198c870042002407180bc8033053c03d401780f601cc1da80f304a21144000800900520f2c388801708660e1c8ad814f1765005e03d80f3000201140ab80ea800f0194079807b04a211440008073019209dc1da8aa701863f4c003401380ca006c092810f019e483403787e907fa4cf49838048801706ec0d78073002600340a6800a802700e40398013014e03ca009c1bb00260224032401380f20072005c08d01a603ca004c01300ca0064018810f003e01ec0398003002e004410782ab00120714005800f00c63d84ae04009821e204c40a909d0fb2570400481ca802f005c006807b0006004c032810f008601cc1da85190036053c018803f0082181c000826d008e007495d85f5008a15c40d58805100e1fac83590cd046e002c00781ad021901060098017001a01cc032810f008601ec1da85190036000c0a7804f01ce011495b94af0ad61c1c1f481ab0196201440590fb0fd6447430a855d053216641538070803f01cc0098065021e00c400c8043002e0034013801f00360584020804502a2014402d8b1b094e12f402fd35d00ed016e134826f0022013c10780df102d0146020804502a200640218571002e003400f801b02c2004c0138065021e2dfc58f8a7704d2444c14380108083005c00680190086007c00d8013004e019421981e328624b7402787070e760044014820f077a037ca56401f802601940878017001a48a40bc8139020a007c82a83bd008a200c01481670e7614c40d2402780ca010c090803f25ba011400f801b0eb6009a00fc571245205e403e401980a2005c006801900e6017c016806101e6005c00680510032007c016c073030e13bc001807b02c204bc8878027848e013a00fc07300be00640098065021e01442278017001a01040138061009e10d42d482410022007c016835b27da0c8c96f818d0189007e039801d0502113c2d4801300ca008464380f127460bb400f861704322c942298b34805b01cc00c80510082009c02f8061009e005c00682410022004c033809d089e) (q (ReplayFast.packedGroup 3 0x56003800d001211c40058011000200740078045000600dc03980050146005200bc007001a0024238800b0022000400e800f008a000c01b8073000a028c20d8269007e004c00ac00f008a010c2b8807300160044003800d0002000c01b806504d200240878151004e2c6c2598b7e80270164a8385ab0056119c05d4005886a013c0328269150604dc0b080310036135c10c8012800701cc00580110002001c006800f00f600242388045002a005c0328157003a045430380470bea000ca80882720d64194002810f01f1005e01f801d00fe0ee40018049045619cc671401580f6007413680730162013a007c00b0022) (ReplayFast.packedGroup 2 0x4847100160044000801d000e003401f800f000600dc1348065000a387c092844f00264914024400580160044003800d0002000c01b806500e609a40078045003a00242388435009e17b400280a3002e01241e88443002a043c0188151016600a42c28019003600b48e284a11635006626b87f12419)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37742 : (runProg 6 (evenMask 217) (s37742,get4 s37742 0) p37742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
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
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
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
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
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
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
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
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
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
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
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
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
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
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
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
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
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
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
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
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h34 h38 h52 h56 h71 h74 h80 h85 h88 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s37742 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3463,(R Z7771 u104 104),(R u1 Z3 1)⟩,⟨(R u91 Z973 91),Z4568,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1825,(R Z5218 u56 56),Z1825,Z1825⟩,⟨(R u101 Z2738 101),Z6080,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z185,Z3713,Z185,Z185⟩,⟨(R u21 Z1152 21),(R Z4766 u8 8),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2181,Z5416,Z2181,Z2181⟩,⟨(R u121 Z2931 121),Z6670,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z3992 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1427 91),(R Z4887 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2345,(R Z5582 u56 56),Z2345,Z2345⟩,⟨(R u121 Z3149 121),Z6983,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u71 Z761 71),Z4292,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1551,Z5096,Z1551,Z1551⟩,⟨(R u108 Z2462 108),Z5767,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3270,Z7513,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3524,(R Z7809 u104 104),(R u65 Z26 65)⟩,⟨Z1029,Z4632,Z1029,Z1029⟩,⟨(R u101 Z1892 101),Z5317,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2788,(R (R (R Z6453 u34 34) u88 88) u98 98),Z2788,Z2788⟩⟩,⟨⟨Z287,Z3783,Z287,Z287⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4798 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2253 108),Z5452,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2947 57),Z6800,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z642 u5 5),Z4052,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1498 u85 85),(R Z4917 u56 56),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2371,Z5633,Z2371,Z2371⟩,⟨Z3182,(R Z7011 u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u16 Z796 16),Z4360,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u91 Z1586 91),Z5128,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2556 52),(R Z5785 u56 56),(R u52 Z2556 52),(R u52 Z2556 52)⟩,⟨Z3297,(R (R (R (R Z7644 u34 34) u88 88) u98 98) u104 104),Z3297,Z3297⟩⟩⟩,⟨⟨⟨Z88,Z3579,Z88,Z88⟩,⟨(R u21 Z1096 21),Z4692,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 Z1969 37),Z5360,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2805,(R (R (R Z6540 u34 34) u98 98) u104 104),Z2805,Z2805⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z3833,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R u27 Z1377 27),(R Z4826 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2269 108),Z5472,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2979 121),(R Z6848 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u10 Z676 10),Z4144,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1514,Z5020,Z1514,Z1514⟩,⟨Z2403,Z5671,Z2403,Z2403⟩,⟨Z3203,Z7318,Z3203,Z3203⟩⟩,⟨⟨Z898,Z4436,Z898,Z898⟩,⟨Z1636,Z5156,Z1636,Z1636⟩,⟨Z2632,Z5850,Z2632,Z2632⟩,⟨Z3314,(R (R Z7691 u34 34) u98 98),Z3314,Z3314⟩⟩⟩,⟨⟨⟨Z161,Z3645,Z161,Z161⟩,⟨Z1112,(R Z4744 u8 8),Z1112,Z1112⟩,⟨(R u57 Z2067 57),Z5397,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2849,(R (R Z6568 u34 34) u98 98),Z2849,Z2849⟩⟩,⟨⟨(R u10 Z478 10),Z3875,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1394,(R Z4858 u8 8),Z1394,Z1394⟩,⟨(R u37 Z2296 37),Z5498,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u108 Z3094 108),(R Z6924 u104 104),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z705,Z4216,Z705,Z705⟩,⟨Z1535,Z5078,Z1535,Z1535⟩,⟨Z2430,(R Z5734 u56 56),Z2430,Z2430⟩,⟨Z3241,Z7367,Z3241,Z3241⟩⟩,⟨⟨Z925,Z4504,Z925,Z925⟩,⟨Z1786,(R Z5187 u56 56),Z1786,Z1786⟩,⟨(R u52 Z2662 52),Z5986,(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3375,(R (R Z7740 u34 34) u98 98),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3472,Z7782,(R u1 Z9 1)⟩,⟨Z985,Z4584,Z985,Z985⟩,⟨(R u108 Z1853 108),Z5247,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2758,Z6098,Z2758,Z2758⟩⟩,⟨⟨Z189,Z3722,Z189,Z189⟩,⟨Z1202,(R Z4781 u8 8),Z1202,Z1202⟩,⟨(R u108 Z2197 108),Z5431,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2935 121),(R Z6719 u88 88),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z565,(R Z4008 u8 8),Z565,Z565⟩,⟨Z1446,(R (R Z4894 u8 8) u56 56),Z1446,Z1446⟩,⟨(R Z2353 u38 38),Z5596,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3166,(R (R Z6995 u34 34) u98 98),Z3166,Z3166⟩⟩,⟨⟨Z766,Z4304,Z766,Z766⟩,⟨(R u27 Z1558 27),Z5101,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2485 u80 80) u104 104),Z5772,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3277,(R (R Z7526 u34 34) u98 98),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3547,(R Z7816 u104 104),(R u65 Z33 65)⟩,⟨(R (R Z1040 u88 88) u116 116),Z4652,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u101 Z1898 101),(R Z5323 u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2793,(R Z6460 u88 88),Z2793,Z2793⟩⟩,⟨⟨Z293,Z3811,Z293,Z293⟩,⟨(R u10 Z1319 10),(R Z4803 u8 8),(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u108 Z2257 108),Z5457,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2951 57),(R Z6823 u88 88),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z656,Z4080,Z656,Z656⟩,⟨Z1502,Z4955,Z1502,Z1502⟩,⟨Z2377,Z5640,Z2377,Z2377⟩,⟨Z3188,Z7022,Z3188,Z3188⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4380,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u91 Z1596 91),Z5138,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2588 u98 98) u116 116),Z5796,(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3301,(R (R (R Z7650 u34 34) u88 88) u98 98),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3596,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1100 21),Z4708,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1996 101),Z5370,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2829 u56 56),(R (R Z6548 u34 34) u98 98),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z3841,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1381 91),(R Z4838 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2273 108),Z5478,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2998,Z6854,Z2998,Z2998⟩⟩,⟨⟨Z680,Z4160,Z680,Z680⟩,⟨Z1518,(R Z5051 u56 56),Z1518,Z1518⟩,⟨Z2409,Z5690,Z2409,Z2409⟩,⟨Z3207,Z7344,Z3207,Z3207⟩⟩,⟨⟨Z906,Z4452,Z906,Z906⟩,⟨(R Z1655 u80 80),Z5172,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2641 u116 116),Z5854,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3319,(R (R Z7696 u34 34) u98 98),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3663,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1138,(R Z4753 u8 8),Z1138,Z1138⟩,⟨(R u121 Z2102 121),Z5402,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2855,Z6580,Z2855,Z2855⟩⟩,⟨⟨(R u10 Z484 10),Z3881,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u27 Z1398 27),(R (R Z4864 u8 8) u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2311 101),(R Z5505 u56 56),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3106 57),(R Z6947 u88 88),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4232,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1539,Z5083,Z1539,Z1539⟩,⟨Z2434,(R Z5739 u56 56),Z2434,Z2434⟩,⟨Z3251,(R Z7372 u104 104),Z3251,Z3251⟩⟩,⟨⟨Z930,Z4520,Z930,Z930⟩,⟨Z1796,Z5191,Z1796,Z1796⟩,⟨(R (R u52 Z2672 52) u56 56),(R (R Z5992 u34 34) u98 98),(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,⟨Z3412,(R (R (R Z7746 u34 34) u98 98) u104 104),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3491,Z7790,(R u1 Z16 1)⟩,⟨(R u52 Z1002 52),Z4600,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u37 Z1880 37),Z5276,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6264 u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z193,Z3746,Z193,Z193⟩,⟨(R Z1222 u8 8),(R Z4786 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2203 108),Z5440,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2939 121),(R (R Z6769 u34 34) u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u16 (R u10 Z577 10) 16),(R Z4024 u8 8),(R u16 (R u10 Z577 10) 16),(R u16 (R u10 Z577 10) 16)⟩,⟨(R u21 Z1461 21),(R (R Z4900 u8 8) u56 56),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2358,Z5602,Z2358,Z2358⟩,⟨Z3173,(R (R Z7000 u34 34) u98 98),Z3173,Z3173⟩⟩,⟨⟨(R u16 Z778 16),Z4324,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u27 Z1565 27),Z5112,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2525 121),Z5776,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R Z3289 u56 56),(R Z7531 u104 104),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3563,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u21 Z1051 21),Z4664,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z1939 101),(R Z5336 u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2797,(R (R Z6495 u34 34) u98 98),Z2797,Z2797⟩⟩,⟨⟨(R Z297 u69 69),Z3818,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1348,(R Z4807 u8 8),Z1348,Z1348⟩,⟨(R u108 Z2261 108),Z5463,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z2955 57),Z6833,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4100,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1506,Z4964,Z1506,Z1506⟩,⟨Z2381,Z5660,Z2381,Z2381⟩,⟨Z3195,Z7028,Z3195,Z3195⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4404,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u16 Z1609 16),Z5145,(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z5811 u56 56),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3305,(R Z7655 u88 88),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3603,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1104 21),Z4724,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z5377,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨Z2836,(R (R Z6552 u34 34) u98 98),Z2836,Z2836⟩⟩,⟨⟨(R u1 Z424 1),Z3860,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1385 91),(R Z4846 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2278 37),Z5485,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6860 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u16 (R u10 Z684 10) 16),(R Z4175 u56 56),(R u16 (R u10 Z684 10) 16),(R u16 (R u10 Z684 10) 16)⟩,⟨Z1526,Z5065,Z1526,Z1526⟩,⟨Z2418,(R Z5702 u56 56),Z2418,Z2418⟩,⟨Z3211,(R (R Z7356 u34 34) u98 98),Z3211,Z3211⟩⟩,⟨⟨Z913,Z4468,Z913,Z913⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5177,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2646,(R Z5863 u56 56),Z2646,Z2646⟩,⟨Z3351,Z7702,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z175,Z3689,Z175,Z175⟩,⟨(R (R Z1142 u85 85) u88 88),(R Z4757 u8 8),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨Z2117,Z5406,Z2117,Z2117⟩,⟨Z2887,Z6600,Z2887,Z2887⟩⟩,⟨⟨(R u27 Z531 27),Z3886,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1403 27),(R Z4869 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2320 101),(R Z5517 u56 56),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3118 57),Z6956,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z722 u74 74),Z4256,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1543,Z5087,Z1543,Z1543⟩,⟨(R u16 Z2439 16),(R Z5748 u56 56),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3259,Z7383,Z3259,Z3259⟩⟩,⟨⟨Z934,Z4536,Z934,Z934⟩,⟨Z1811,Z5202,Z1811,Z1811⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z6062 u34 34) u98 98),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3420,(R (R Z7757 u34 34) u98 98),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3512,(R Z7803 u104 104),(R u65 Z21 65)⟩,⟨(R u52 Z1008 52),Z4616,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5308 u56 56),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2781,Z6366,Z2781,Z2781⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3754,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4790 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2222,Z5445,Z2222,Z2222⟩,⟨(R u121 Z2943 121),(R Z6794 u88 88),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z618,(R (R Z4036 u8 8) u56 56),Z618,Z618⟩,⟨Z1483,Z4905,Z1483,Z1483⟩,⟨Z2367,Z5607,Z2367,Z2367⟩,⟨Z3178,Z7006,Z3178,Z3178⟩⟩,⟨⟨(R u16 Z787 16),Z4348,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u27 Z1572 27),Z5117,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2541,Z5780,Z2541,Z2541⟩,⟨Z3293,Z7554,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3570,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z4679 u56 56),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1958,Z5353,Z1958,Z1958⟩,⟨Z2801,(R (R Z6536 u34 34) u98 98),Z2801,Z2801⟩⟩,⟨⟨(R u71 Z334 71),Z3823,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R Z1356 u74 74),(R Z4812 u8 8),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2265 108),Z5468,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2975 121),(R (R Z6843 u34 34) u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u16 (R u10 Z672 10) 16),Z4116,(R u16 (R u10 Z672 10) 16),(R u16 (R u10 Z672 10) 16)⟩,⟨Z1510,Z4978,Z1510,Z1510⟩,⟨Z2389,Z5666,Z2389,Z2389⟩,⟨Z3199,Z7309,Z3199,Z3199⟩⟩,⟨⟨(R Z878 u85 85),Z4420,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u16 Z1622 16),Z5152,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u52 Z2600 52),Z5841,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3310,(R Z7675 u88 88),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3619,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,(R Z4736 u8 8),Z1108,Z1108⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z5381,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨Z2840,(R (R Z6562 u34 34) u98 98),Z2840,Z2840⟩⟩,⟨⟨(R Z455 u74 74),Z3866,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1390 91),(R Z4853 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2287 37),Z5492,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6877,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u10 Z688 10),Z4188,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1531,Z5073,Z1531,Z1531⟩,⟨Z2426,Z5714,Z2426,Z2426⟩,⟨Z3233,(R (R Z7361 u34 34) u98 98),Z3233,Z3233⟩⟩,⟨⟨Z920,Z4484,Z920,Z920⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5181,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2655 52),(R Z5870 u56 56),(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3357,(R (R Z7735 u34 34) u98 98),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z180,Z3694,Z180,Z180⟩,⟨(R Z1147 u88 88),(R Z4762 u8 8),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u108 Z2144 108),(R Z5412 u56 56),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z6628 u104 104),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u91 Z546 91),(R Z3976 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1423 91),(R Z4882 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2335,Z5550,Z2335,Z2335⟩,⟨(R u121 Z3138 121),(R Z6976 u88 88),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u16 Z728 16),Z4276,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1547,Z5091,Z1547,Z1547⟩,⟨Z2449,Z5752,Z2449,Z2449⟩,⟨Z3264,(R Z7506 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u27 Z954 27),Z4552,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1815,Z5213,Z1815,Z1815⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z6070 u104 104),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3445,(R (R Z7762 u34 34) u98 98),Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3469,(R Z7773 u104 104),(R u1 Z5 1)⟩,⟨(R u91 Z977 91),Z4572,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u52 Z1828 52),Z5219,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u101 Z2740 101),Z6084,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z186,Z3716,Z186,Z186⟩,⟨(R u71 Z1193 71),(R Z4767 u8 8),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2188,Z5417,Z2188,Z2188⟩,⟨(R u121 Z2932 121),Z6682,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z3996 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1428 91),(R Z4888 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2348,Z5587,Z2348,Z2348⟩,⟨(R u121 Z3150 121),Z6986,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z763,Z4296,Z763,Z763⟩,⟨Z1552,(R Z5098 u56 56),Z1552,Z1552⟩,⟨Z2464,Z5768,Z2464,Z2464⟩,⟨Z3271,(R (R Z7522 u34 34) u98 98),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3525,(R Z7810 u104 104),(R u65 Z27 65)⟩,⟨(R Z1036 u88 88),(R Z4636 u56 56),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1894 101),Z5318,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2790,(R (R (R Z6454 u34 34) u88 88) u98 98),Z2790,Z2790⟩⟩,⟨⟨Z288,Z3792,Z288,Z288⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4800 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2254 108),Z5453,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2948 57),(R (R (R Z6819 u34 34) u88 88) u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z643 u5 5),Z4060,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1499 u85 85),Z4922,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2373,(R Z5634 u56 56),Z2373,Z2373⟩,⟨Z3184,(R Z7013 u104 104),Z3184,Z3184⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4364,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u91 Z1590 91),(R Z5134 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2566 u34 34),Z5786,(R Z2566 u34 34),(R Z2566 u34 34)⟩,⟨Z3298,(R (R (R Z7646 u34 34) u88 88) u98 98),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3589,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1097 21),(R Z4696 u56 56),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1970 37),Z5363,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2806,(R (R Z6545 u34 34) u98 98),Z2806,Z2806⟩⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z3835,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R u91 Z1378 91),(R Z4827 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2270 108),Z5473,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2980 121),Z6850,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u10 Z677 10),Z4148,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1515,(R Z5038 u56 56),Z1515,Z1515⟩,⟨Z2404,(R Z5676 u56 56),Z2404,Z2404⟩,⟨Z3204,(R (R (R Z7333 u34 34) u88 88) u98 98),Z3204,Z3204⟩⟩,⟨⟨Z901,Z4440,Z901,Z901⟩,⟨Z1645,Z5159,Z1645,Z1645⟩,⟨Z2633,Z5851,Z2633,Z2633⟩,⟨Z3315,(R (R Z7692 u34 34) u98 98),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3651,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1113,(R Z4749 u8 8),Z1113,Z1113⟩,⟨(R u121 Z2093 121),(R Z5399 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2850,(R Z6570 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u10 Z480 10),Z3876,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u27 Z1395 27),(R Z4861 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2304 101),(R Z5499 u56 56),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u108 Z3097 108),Z6926,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z706,Z4220,Z706,Z706⟩,⟨Z1536,Z5079,Z1536,Z1536⟩,⟨Z2431,Z5735,Z2431,Z2431⟩,⟨Z3245,Z7368,Z3245,Z3245⟩⟩,⟨⟨Z926,Z4508,Z926,Z926⟩,⟨Z1787,(R Z5188 u56 56),Z1787,Z1787⟩,⟨(R u52 Z2663 52),(R (R Z5989 u34 34) u98 98),(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3376,(R (R (R Z7742 u34 34) u98 98) u104 104),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3473,Z7784,(R u1 Z10 1)⟩,⟨Z989,Z4588,Z989,Z989⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R Z5264 u56 56),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨Z2760,Z6238,Z2760,Z2760⟩⟩,⟨⟨Z190,Z3724,Z190,Z190⟩,⟨Z1203,(R Z4782 u8 8),Z1203,Z1203⟩,⟨(R u108 Z2198 108),Z5432,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2936 121),(R (R Z6721 u34 34) u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u16 (R u10 Z566 10) 16),(R Z4012 u8 8),(R u16 (R u10 Z566 10) 16),(R u16 (R u10 Z566 10) 16)⟩,⟨Z1447,(R Z4896 u8 8),Z1447,Z1447⟩,⟨(R Z2354 u38 38),Z5599,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3167,(R (R Z6996 u34 34) u98 98),Z3167,Z3167⟩⟩,⟨⟨(R u71 Z768 71),Z4308,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u27 Z1559 27),Z5105,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2488,Z5773,Z2488,Z2488⟩,⟨Z3280,(R (R Z7528 u34 34) u98 98),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3548,(R Z7817 u104 104),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z1041 u88 88) u116 116),Z4656,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u101 Z1899 101),Z5324,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2794,(R Z6472 u88 88),Z2794,Z2794⟩⟩,⟨⟨(R Z294 u69 69),Z3814,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u10 Z1324 10),(R Z4804 u8 8),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u108 Z2258 108),(R Z5460 u56 56),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2952 57),(R Z6824 u88 88),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z657,Z4084,Z657,Z657⟩,⟨Z1503,Z4957,Z1503,Z1503⟩,⟨Z2378,Z5642,Z2378,Z2378⟩,⟨Z3192,Z7024,Z3192,Z3192⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4384,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u91 Z1597 91),Z5139,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2590 u98 98) u116 116),(R Z5798 u56 56),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,⟨Z3302,(R (R (R Z7651 u34 34) u88 88) u98 98),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3598,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u21 Z1101 21),(R Z4712 u56 56),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z5372,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨(R Z2830 u56 56),(R (R Z6549 u34 34) u98 98),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z406,Z3854,Z406,Z406⟩,⟨(R u91 Z1382 91),(R Z4840 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2274 108),Z5479,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6855,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z681,Z4164,Z681,Z681⟩,⟨Z1519,(R Z5053 u56 56),Z1519,Z1519⟩,⟨Z2412,Z5691,Z2412,Z2412⟩,⟨Z3208,Z7347,Z3208,Z3208⟩⟩,⟨⟨Z909,(R Z4456 u56 56),Z909,Z909⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5174 u56 56),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2642 u116 116),(R Z5857 u56 56),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3326,(R Z7697 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3666,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1139,(R Z4754 u8 8),Z1139,Z1139⟩,⟨(R u121 Z2106 121),Z5403,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2856,Z6584,Z2856,Z2856⟩⟩,⟨⟨(R u10 Z485 10),Z3882,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u27 Z1399 27),(R Z4865 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2313 101),Z5506,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3110 57),(R (R Z6949 u34 34) u98 98),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4236,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1540,(R Z5084 u56 56),Z1540,Z1540⟩,⟨Z2435,Z5740,Z2435,Z2435⟩,⟨Z3252,(R Z7374 u104 104),Z3252,Z3252⟩⟩,⟨⟨Z931,Z4524,Z931,Z931⟩,⟨Z1798,Z5192,Z1798,Z1798⟩,⟨Z2700,(R Z5998 u104 104),Z2700,Z2700⟩,⟨Z3413,(R (R (R Z7747 u34 34) u98 98) u104 104),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3493,Z7794,(R u1 Z17 1)⟩,⟨(R u52 Z1005 52),Z4604,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u37 Z1882 37),(R Z5294 u56 56),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6276,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z247,Z3747,Z247,Z247⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4787 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2205 108),Z5441,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2940 121),Z6770,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4028 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u21 Z1467 21),(R Z4901 u8 8),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2359,(R Z5604 u56 56),Z2359,Z2359⟩,⟨Z3174,(R Z7001 u104 104),Z3174,Z3174⟩⟩,⟨⟨(R u16 Z781 16),Z4328,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u27 Z1566 27),Z5113,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2529 121),Z5777,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R Z3290 u56 56),Z7534,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3564,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1057 21),Z4668,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1940 101),Z5342,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2798,(R (R Z6496 u34 34) u98 98),Z2798,Z2798⟩⟩,⟨⟨(R Z298 u69 69),Z3820,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1351,(R (R Z4809 u8 8) u56 56),Z1351,Z1351⟩,⟨(R u108 Z2262 108),Z5465,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z2956 57),(R (R Z6839 u34 34) u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4104,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1507,Z4968,Z1507,Z1507⟩,⟨Z2382,Z5661,Z2382,Z2382⟩,⟨Z3196,Z7029,Z3196,Z3196⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4408 u56 56),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u16 Z1614 16),Z5146,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2594,(R Z5812 u56 56),Z2594,Z2594⟩,⟨Z3307,(R (R Z7661 u88 88) u104 104),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3613,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1105 21),Z4728,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2016,(R Z5378 u56 56),Z2016,Z2016⟩,⟨Z2837,(R (R Z6558 u34 34) u98 98),Z2837,Z2837⟩⟩,⟨⟨(R u65 Z443 65),Z3861,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1387 91),(R Z4847 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2281 37),Z5487,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6861 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u16 Z685 16),(R Z4176 u56 56),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1527,Z5066,Z1527,Z1527⟩,⟨Z2420,(R Z5703 u56 56),Z2420,Z2420⟩,⟨Z3219,(R (R Z7357 u34 34) u98 98),Z3219,Z3219⟩⟩,⟨⟨Z914,Z4472,Z914,Z914⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5178,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u52 Z2649 52),(R Z5864 u56 56),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3352,Z7703,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z176,Z3690,Z176,Z176⟩,⟨(R (R Z1143 u85 85) u88 88),(R Z4758 u8 8),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u10 Z2124 10),Z5407,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z6608 u104 104),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z534,Z3888,Z534,Z534⟩,⟨(R u27 Z1404 27),(R Z4874 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2322 101),(R Z5528 u56 56),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3132 121),(R (R (R Z6972 u34 34) u88 88) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4260,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1544,Z5088,Z1544,Z1544⟩,⟨Z2443,(R Z5749 u56 56),Z2443,Z2443⟩,⟨Z3260,(R (R (R Z7502 u34 34) u88 88) u98 98),Z3260,Z3260⟩⟩,⟨⟨Z935,(R Z4540 u56 56),Z935,Z935⟩,⟨Z1812,(R Z5204 u56 56),Z1812,Z1812⟩,⟨(R u37 Z2714 37),(R (R Z6063 u34 34) u98 98),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3425,(R (R Z7758 u34 34) u98 98),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3517,(R Z7805 u104 104),(R u65 Z22 65)⟩,⟨(R u52 Z1009 52),Z4620,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u101 Z1889 101),Z5310,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2783,Z6378,Z2783,Z2783⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3756,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4792 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2250 108),Z5447,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2944 121),Z6795,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z621,(R Z4040 u8 8),Z621,Z621⟩,⟨(R Z1494 u85 85),Z4906,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2368,Z5610,Z2368,Z2368⟩,⟨Z3179,Z7007,Z3179,Z3179⟩⟩,⟨⟨(R u16 Z789 16),Z4352,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u91 Z1580 91),(R Z5123 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2542 52),Z5782,(R u52 Z2542 52),(R u52 Z2542 52)⟩,⟨Z3294,Z7556,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z4680 u56 56),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1959 37),Z5356,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2802,(R (R (R Z6537 u34 34) u98 98) u104 104),Z2802,Z2802⟩⟩,⟨⟨(R u71 Z335 71),Z3824,(R u71 Z335 71),(R u71 Z335 71)⟩,⟨(R Z1357 u74 74),(R Z4819 u8 8),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u108 Z2266 108),(R Z5469 u56 56),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2976 121),(R (R Z6845 u34 34) u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u16 Z673 16),Z4124,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1511,Z4980,Z1511,Z1511⟩,⟨Z2390,(R Z5668 u56 56),Z2390,Z2390⟩,⟨Z3200,(R (R Z7310 u34 34) u98 98),Z3200,Z3200⟩⟩,⟨⟨Z883,Z4424,Z883,Z883⟩,⟨(R u16 Z1623 16),(R Z5153 u56 56),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u52 Z2601 52),(R Z5847 u56 56),(R u52 Z2601 52),(R u52 Z2601 52)⟩,⟨Z3311,(R Z7679 u88 88),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3620,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1109,(R Z4740 u8 8),Z1109,Z1109⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5383,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2841,(R (R Z6563 u34 34) u98 98),Z2841,Z2841⟩⟩,⟨⟨(R u10 Z471 10),Z3868,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u91 Z1391 91),(R (R Z4855 u8 8) u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2290 37),Z5493,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3052,Z6921,Z3052,Z3052⟩⟩,⟨⟨(R u10 Z689 10),Z4200,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1532,Z5074,Z1532,Z1532⟩,⟨Z2427,Z5716,Z2427,Z2427⟩,⟨Z3234,(R Z7362 u104 104),Z3234,Z3234⟩⟩,⟨⟨Z921,Z4488,Z921,Z921⟩,⟨Z1765,Z5182,Z1765,Z1765⟩,⟨(R u52 Z2656 52),(R Z5871 u56 56),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3359,(R (R Z7736 u34 34) u98 98),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z181,Z3696,Z181,Z181⟩,⟨Z1148,(R Z4763 u8 8),Z1148,Z1148⟩,⟨(R u108 Z2155 108),(R Z5413 u56 56),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2915 57),Z6656,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z548 91),(R Z3980 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1424 91),(R Z4884 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2339,(R Z5555 u56 56),Z2339,Z2339⟩,⟨(R u121 Z3142 121),(R Z6977 u88 88),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u16 Z731 16),Z4280,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1548,Z5092,Z1548,Z1548⟩,⟨(R u16 Z2450 16),(R Z5757 u56 56),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3265,(R Z7507 u88 88),Z3265,Z3265⟩⟩,⟨⟨(R u91 Z967 91),Z4556,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1817,Z5214,Z1817,Z1817⟩,⟨(R u101 Z2729 101),Z6077,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3446,(R (R Z7766 u34 34) u98 98),Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3470,(R Z7774 u104 104),(R u1 Z6 1)⟩,⟨(R u91 Z980 91),(R Z4576 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u52 Z1837 52),Z5221,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2748 u85 85),Z6089,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z187,Z3718,Z187,Z187⟩,⟨(R u71 Z1194 71),(R Z4776 u8 8),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R Z2193 u44 44),Z5420,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2933 121),Z6686,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4000 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1429 91),(R (R Z4890 u8 8) u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2350 u38 38),Z5588,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3155,(R (R Z6992 u34 34) u98 98),Z3155,Z3155⟩⟩,⟨⟨(R u71 Z764 71),(R Z4299 u56 56),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1553,Z5099,Z1553,Z1553⟩,⟨(R u108 Z2467 108),(R Z5770 u56 56),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3274,(R (R (R Z7523 u34 34) u98 98) u104 104),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3545,(R Z7811 u104 104),(R u65 Z31 65)⟩,⟨(R (R Z1037 u88 88) u116 116),Z4644,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u101 Z1895 101),Z5320,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2791,(R (R (R Z6455 u34 34) u88 88) u98 98),Z2791,Z2791⟩⟩,⟨⟨Z289,Z3799,Z289,Z289⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4801 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2255 108),Z5454,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2949 57),(R Z6820 u88 88),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z647,Z4068,Z647,Z647⟩,⟨Z1500,(R Z4948 u56 56),Z1500,Z1500⟩,⟨Z2374,Z5635,Z2374,Z2374⟩,⟨Z3186,(R Z7014 u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4368,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u91 Z1591 91),Z5135,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2574,Z5787,Z2574,Z2574⟩,⟨Z3299,(R (R (R Z7647 u34 34) u88 88) u98 98),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3591,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 Z1098 21),Z4700,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1972 37),Z5366,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2824,(R (R Z6546 u34 34) u98 98),Z2824,Z2824⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z3837,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u91 Z1379 91),(R Z4828 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2271 108),Z5474,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2981 121),Z6851,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u10 Z678 10),Z4152,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1516,(R Z5043 u56 56),Z1516,Z1516⟩,⟨Z2406,Z5688,Z2406,Z2406⟩,⟨Z3205,(R (R Z7335 u88 88) u104 104),Z3205,Z3205⟩⟩,⟨⟨Z904,Z4444,Z904,Z904⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5161 u56 56),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2636,Z5852,Z2636,Z2636⟩,⟨Z3316,(R (R Z7694 u34 34) u98 98),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3656,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1114,(R Z4751 u8 8),Z1114,Z1114⟩,⟨(R u121 Z2096 121),Z5400,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2853,(R Z6572 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u10 Z481 10),Z3879,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u27 Z1396 27),(R Z4862 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2307 101),(R Z5503 u56 56),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3100 u116 116),Z6927,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z707,Z4224,Z707,Z707⟩,⟨Z1537,Z5081,Z1537,Z1537⟩,⟨Z2432,Z5736,Z2432,Z2432⟩,⟨Z3246,Z7369,Z3246,Z3246⟩⟩,⟨⟨Z927,Z4512,Z927,Z927⟩,⟨Z1788,(R Z5189 u56 56),Z1788,Z1788⟩,⟨(R u52 Z2667 52),(R (R Z5990 u34 34) u98 98),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3378,(R (R (R Z7743 u34 34) u98 98) u104 104),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3475,Z7786,(R u1 Z11 1)⟩,⟨(R u52 Z996 52),Z4592,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨(R u37 Z1878 37),Z5271,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2771,(R (R Z6254 u34 34) u98 98),Z2771,Z2771⟩⟩,⟨⟨Z191,Z3742,Z191,Z191⟩,⟨Z1206,(R Z4783 u8 8),Z1206,Z1206⟩,⟨(R u108 Z2200 108),Z5433,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z2937 121),(R Z6723 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4016 u8 8),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u21 Z1455 21),(R (R Z4898 u8 8) u56 56),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2355 u38 38),Z5600,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3170,(R (R Z6998 u34 34) u98 98),Z3170,Z3170⟩⟩,⟨⟨(R u71 Z770 71),Z4312,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u27 Z1560 27),Z5107,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u57 Z2490 57),Z5774,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3283,(R (R Z7529 u34 34) u98 98),Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z35,Z3550,Z7836,Z35⟩,⟨(R u21 Z1044 21),(R Z4659 u56 56),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1901 101),Z5325,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2795,(R (R Z6493 u34 34) u98 98),Z2795,Z2795⟩⟩,⟨⟨(R Z295 u69 69),Z3816,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1329,(R Z4805 u8 8),Z1329,Z1329⟩,⟨(R u108 Z2259 108),Z5461,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2953 57),(R (R Z6829 u34 34) u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4088,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1504,Z4959,Z1504,Z1504⟩,⟨Z2379,Z5656,Z2379,Z2379⟩,⟨Z3193,Z7025,Z3193,Z3193⟩⟩,⟨⟨Z830,Z4388,Z830,Z830⟩,⟨(R u91 Z1598 91),Z5141,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2591 u98 98) u116 116),Z5805,(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,⟨Z3303,(R (R Z7652 u88 88) u104 104),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3599,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u21 Z1102 21),(R Z4716 u56 56),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1998 101),Z5375,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2831 u56 56),(R (R Z6550 u34 34) u98 98),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3858,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u91 Z1383 91),(R Z4842 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2275 108),Z5480,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6857 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u16 (R u10 Z682 10) 16),Z4168,(R u16 (R u10 Z682 10) 16),(R u16 (R u10 Z682 10) 16)⟩,⟨Z1521,Z5058,Z1521,Z1521⟩,⟨Z2414,Z5695,Z2414,Z2414⟩,⟨Z3209,(R (R Z7353 u34 34) u98 98),Z3209,Z3209⟩⟩,⟨⟨Z910,Z4460,Z910,Z910⟩,⟨(R (R Z1657 u80 80) u88 88),Z5175,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2644 u116 116),Z5860,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3339,Z7699,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z172,Z3668,Z172,Z172⟩,⟨Z1140,(R Z4755 u8 8),Z1140,Z1140⟩,⟨(R u121 Z2109 121),(R Z5404 u56 56),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2857,Z6594,Z2857,Z2857⟩⟩,⟨⟨(R u27 Z518 27),Z3883,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1400 27),(R Z4866 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2316 101),Z5507,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3111 57),(R Z6951 u104 104),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4244,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1541,Z5085,Z1541,Z1541⟩,⟨Z2437,(R Z5743 u56 56),Z2437,Z2437⟩,⟨Z3257,(R Z7375 u104 104),Z3257,Z3257⟩⟩,⟨⟨Z932,Z4528,Z932,Z932⟩,⟨Z1799,Z5193,Z1799,Z1799⟩,⟨(R u37 Z2703 37),(R Z6000 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3415,(R (R Z7754 u34 34) u98 98),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3495,Z7795,(R (R u1 Z18 1) u5 5)⟩,⟨Z1006,(R Z4608 u56 56),Z1006,Z1006⟩,⟨(R u37 Z1883 37),Z5300,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6286,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3749,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4788 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2207,Z5443,Z2207,Z2207⟩,⟨(R u121 Z2941 121),(R Z6771 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4032 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1470,(R Z4902 u8 8),Z1470,Z1470⟩,⟨Z2361,Z5605,Z2361,Z2361⟩,⟨Z3175,Z7003,Z3175,Z3175⟩⟩,⟨⟨(R u16 Z783 16),Z4332,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u27 Z1570 27),Z5115,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2532 121),Z5778,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3291,Z7536,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3566,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4672,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1941 101),(R Z5348 u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2799,(R (R Z6533 u34 34) u98 98),Z2799,Z2799⟩⟩,⟨⟨(R u71 Z331 71),Z3821,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1354 u74 74),(R Z4810 u8 8),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u108 Z2263 108),Z5466,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2973 121),(R (R (R Z6840 u34 34) u98 98) u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4108 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1508,(R Z4975 u56 56),Z1508,Z1508⟩,⟨Z2387,Z5662,Z2387,Z2387⟩,⟨Z3197,Z7030,Z3197,Z3197⟩⟩,⟨⟨(R u65 Z859 65),Z4412,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u16 Z1620 16),Z5147,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u52 Z2595 52),(R Z5819 u56 56),(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3308,(R (R Z7662 u88 88) u104 104),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3615,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1106,Z4732,Z1106,Z1106⟩,⟨(R (R Z2032 u38 38) u56 56),Z5379,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨Z2838,(R (R Z6560 u34 34) u98 98),Z2838,Z2838⟩⟩,⟨⟨(R u65 Z447 65),Z3862,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1388 91),(R Z4849 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2284 37),(R Z5490 u56 56),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6869,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u16 Z686 16),Z4180,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1528,Z5067,Z1528,Z1528⟩,⟨Z2421,Z5710,Z2421,Z2421⟩,⟨Z3231,(R (R Z7359 u34 34) u98 98),Z3231,Z3231⟩⟩,⟨⟨Z916,Z4476,Z916,Z916⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5179 u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2650 52),(R Z5865 u56 56),(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3353,Z7704,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z178,Z3691,Z178,Z178⟩,⟨(R (R Z1144 u85 85) u88 88),(R Z4759 u8 8),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u10 Z2136 10),(R Z5408 u56 56),(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6610 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u91 Z541 91),Z3890,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1421 91),(R Z4875 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2325,Z5544,Z2325,Z2325⟩,⟨(R u121 Z3136 121),(R Z6973 u88 88),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z724,Z4264,Z724,Z724⟩,⟨Z1545,Z5089,Z1545,Z1545⟩,⟨(R u16 Z2444 16),Z5750,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3262,(R Z7503 u88 88),Z3262,Z3262⟩⟩,⟨⟨Z936,Z4544,Z936,Z936⟩,⟨Z1813,Z5211,Z1813,Z1813⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6064 u34 34) u98 98),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3441,(R (R Z7760 u34 34) u98 98),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3519,(R Z7806 u104 104),(R u65 Z23 65)⟩,⟨Z1010,Z4624,Z1010,Z1010⟩,⟨(R u101 Z1890 101),Z5315,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2784,Z6382,Z2784,Z2784⟩⟩,⟨⟨Z284,Z3757,Z284,Z284⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4795 u8 8) u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2251 108),(R Z5450 u56 56),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2945 121),(R (R Z6796 u34 34) u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4044 u8 8),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1495 u85 85),Z4910,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2369,Z5615,Z2369,Z2369⟩,⟨Z3180,Z7008,Z3180,Z3180⟩⟩,⟨⟨(R u16 Z790 16),(R Z4355 u56 56),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u91 Z1584 91),Z5125,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2552 52),(R Z5783 u56 56),(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3295,(R (R (R Z7633 u34 34) u88 88) u98 98),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3574,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4684,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1960 37),Z5357,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2803,(R (R (R Z6538 u34 34) u98 98) u104 104),Z2803,Z2803⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z3825,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R Z1358 u74 74),(R (R Z4822 u8 8) u56 56),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2267 108),Z5470,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2977 121),(R (R Z6846 u34 34) u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u16 Z674 16),Z4128,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1512,Z5003,Z1512,Z1512⟩,⟨Z2392,Z5669,Z2392,Z2392⟩,⟨Z3201,(R Z7312 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z894,Z4428,Z894,Z894⟩,⟨(R u16 Z1626 16),Z5154,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u52 Z2604 52),(R Z5848 u56 56),(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3312,(R (R Z7688 u34 34) u98 98),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3642,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1110,(R Z4741 u8 8),Z1110,Z1110⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z5386 u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨Z2843,(R (R Z6564 u34 34) u98 98),Z2843,Z2843⟩⟩,⟨⟨(R u10 Z472 10),Z3873,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u91 Z1392 91),(R Z4856 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2291 37),Z5494,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3075 u44 44),(R (R Z6922 u34 34) u98 98),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u10 Z690 10),Z4204,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1533,Z5076,Z1533,Z1533⟩,⟨Z2428,Z5732,Z2428,Z2428⟩,⟨Z3239,Z7364,Z3239,Z3239⟩⟩,⟨⟨Z922,Z4496,Z922,Z922⟩,⟨Z1773,(R Z5183 u56 56),Z1773,Z1773⟩,⟨(R u52 Z2657 52),Z5872,(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3372,(R (R Z7738 u34 34) u98 98),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z182,Z3707,Z182,Z182⟩,⟨(R u21 Z1149 21),(R (R Z4764 u8 8) u56 56),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R (R Z2168 u74 74) u98 98),(R Z5414 u56 56),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u57 Z2929 57),Z6664,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z550 91),(R Z3984 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1425 91),(R (R Z4885 u8 8) u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2341,(R Z5568 u56 56),Z2341,Z2341⟩,⟨(R u121 Z3143 121),(R Z6979 u88 88),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u16 Z734 16),Z4284,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1549,Z5093,Z1549,Z1549⟩,⟨(R u16 Z2451 16),Z5759,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3267,(R Z7509 u88 88),Z3267,Z3267⟩⟩,⟨⟨(R u91 Z970 91),Z4560,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1818,Z5215,Z1818,Z1818⟩,⟨(R u101 Z2732 101),Z6078,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3447,(R (R Z7767 u34 34) u98 98),Z3447,Z3447⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3471,(R Z7775 u104 104),(R u1 Z7 1)⟩,⟨(R u91 Z982 91),Z4580,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1840 u34 34) u44 44),Z5236,(R (R Z1840 u34 34) u44 44),(R (R Z1840 u34 34) u44 44)⟩,⟨Z2753,Z6091,Z2753,Z2753⟩⟩,⟨⟨Z188,Z3719,Z188,Z188⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z4777 u8 8),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R Z2194 u44 44),(R Z5427 u56 56),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2934 121),Z6710,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z560,(R Z4004 u8 8),Z560,Z560⟩,⟨(R u91 Z1430 91),(R Z4892 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2351 u38 38),Z5591,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3158,(R (R (R Z6993 u34 34) u98 98) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u71 Z765 71),(R Z4300 u56 56),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u27 Z1554 27),Z5100,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u108 Z2473 108),Z5771,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3276,(R (R Z7525 u34 34) u98 98),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3546,(R Z7815 u104 104),(R u65 Z32 65)⟩,⟨(R (R Z1038 u88 88) u116 116),Z4648,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u101 Z1896 101),Z5321,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2792,(R (R (R Z6456 u34 34) u88 88) u98 98),Z2792,Z2792⟩⟩,⟨⟨Z290,Z3810,Z290,Z290⟩,⟨Z1307,(R Z4802 u8 8),Z1307,Z1307⟩,⟨(R u108 Z2256 108),Z5455,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2950 57),(R (R Z6821 u88 88) u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z648,Z4072,Z648,Z648⟩,⟨Z1501,Z4952,Z1501,Z1501⟩,⟨Z2376,Z5636,Z2376,Z2376⟩,⟨Z3187,(R Z7015 u104 104),Z3187,Z3187⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4372,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u91 Z1592 91),Z5136,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2585,Z5788,Z2585,Z2585⟩,⟨Z3300,(R (R (R Z7649 u34 34) u88 88) u98 98),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3593,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1099 21),Z4704,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1995 101),(R Z5369 u56 56),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2827 u56 56),(R (R Z6547 u34 34) u98 98),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u71 Z380 71),Z3839,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u91 Z1380 91),(R (R Z4834 u8 8) u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2272 108),(R Z5477 u56 56),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2982 121),Z6853,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z679,Z4156,Z679,Z679⟩,⟨Z1517,(R Z5047 u56 56),Z1517,Z1517⟩,⟨Z2407,(R Z5689 u56 56),Z2407,Z2407⟩,⟨Z3206,(R (R Z7343 u34 34) u98 98),Z3206,Z3206⟩⟩,⟨⟨Z905,Z4448,Z905,Z905⟩,⟨(R Z1654 u88 88),(R Z5168 u56 56),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2639,(R Z5853 u56 56),Z2639,Z2639⟩,⟨Z3317,(R (R Z7695 u34 34) u98 98),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3661,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1115,(R Z4752 u8 8),Z1115,Z1115⟩,⟨(R u121 Z2100 121),Z5401,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2854,Z6578,Z2854,Z2854⟩⟩,⟨⟨(R u10 Z482 10),Z3880,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u27 Z1397 27),(R Z4863 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2310 101),(R Z5504 u56 56),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3105,Z6931,Z3105,Z3105⟩⟩,⟨⟨Z717,Z4228,Z717,Z717⟩,⟨Z1538,Z5082,Z1538,Z1538⟩,⟨Z2433,Z5737,Z2433,Z2433⟩,⟨Z3247,(R Z7371 u104 104),Z3247,Z3247⟩⟩,⟨⟨Z929,Z4516,Z929,Z929⟩,⟨Z1789,Z5190,Z1789,Z1789⟩,⟨(R (R u52 Z2670 52) u56 56),(R (R Z5991 u34 34) u98 98),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,⟨Z3380,(R (R (R Z7745 u34 34) u98 98) u104 104),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3489,Z7788,(R u1 Z15 1)⟩,⟨Z1001,Z4596,Z1001,Z1001⟩,⟨(R u37 Z1879 37),(R Z5273 u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6260,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z192,Z3743,Z192,Z192⟩,⟨Z1212,(R Z4784 u8 8),Z1212,Z1212⟩,⟨(R u108 Z2201 108),Z5436,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2938 121),Z6725,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u16 (R u10 Z576 10) 16),(R Z4020 u8 8),(R u16 (R u10 Z576 10) 16),(R u16 (R u10 Z576 10) 16)⟩,⟨(R u21 Z1456 21),(R (R Z4899 u8 8) u56 56),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2356,Z5601,Z2356,Z2356⟩,⟨Z3172,(R (R Z6999 u34 34) u98 98),Z3172,Z3172⟩⟩,⟨⟨(R Z773 u80 80),Z4320,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1564 27),(R Z5111 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2516 121),(R Z5775 u56 56),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3285 u56 56),(R (R Z7530 u34 34) u98 98),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3551,Z7848,(R u1 Z36 1)⟩,⟨(R u21 Z1046 21),(R Z4660 u56 56),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5326,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2796,(R (R Z6494 u34 34) u98 98),Z2796,Z2796⟩⟩,⟨⟨(R Z296 u69 69),Z3817,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1344,(R Z4806 u8 8),Z1344,Z1344⟩,⟨(R u108 Z2260 108),Z5462,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z2954 57),Z6830,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4096,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1505,(R Z4962 u56 56),Z1505,Z1505⟩,⟨Z2380,(R Z5659 u56 56),Z2380,Z2380⟩,⟨Z3194,Z7026,Z3194,Z3194⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4396,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1606,(R Z5144 u56 56),Z1606,Z1606⟩,⟨(R Z2592 u98 98),(R Z5807 u56 56),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3304,(R Z7654 u88 88),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3602,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1103 21),(R Z4720 u56 56),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 (R u71 Z1999 71) 101),Z5376,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨Z2834,(R (R Z6551 u34 34) u98 98),Z2834,Z2834⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3859,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1384 91),(R (R Z4845 u8 8) u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2276,Z5481,Z2276,Z2276⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6858 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u16 (R u10 Z683 10) 16),Z4172,(R u16 (R u10 Z683 10) 16),(R u16 (R u10 Z683 10) 16)⟩,⟨Z1524,Z5063,Z1524,Z1524⟩,⟨Z2417,(R Z5698 u56 56),Z2417,Z2417⟩,⟨Z3210,(R (R (R Z7354 u34 34) u98 98) u104 104),Z3210,Z3210⟩⟩,⟨⟨Z911,Z4464,Z911,Z911⟩,⟨(R (R Z1658 u80 80) u88 88),Z5176,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R Z2645 u116 116),Z5861,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3341,Z7700,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z173,Z3670,Z173,Z173⟩,⟨Z1141,(R Z4756 u8 8),Z1141,Z1141⟩,⟨Z2112,Z5405,Z2112,Z2112⟩,⟨Z2858,Z6598,Z2858,Z2858⟩⟩,⟨⟨(R u27 Z522 27),Z3885,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1401 27),(R Z4867 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2317 101),Z5508,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3112 57),Z6953,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z721 u80 80),Z4252,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1542,Z5086,Z1542,Z1542⟩,⟨Z2438,(R Z5747 u56 56),Z2438,Z2438⟩,⟨Z3258,(R Z7376 u104 104),Z3258,Z3258⟩⟩,⟨⟨Z933,Z4532,Z933,Z933⟩,⟨Z1801,Z5198,Z1801,Z1801⟩,⟨(R u37 Z2708 37),(R (R Z6061 u34 34) u98 98),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3417,(R (R Z7756 u34 34) u98 98),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3496,Z7796,(R u65 Z19 65)⟩,⟨(R u52 Z1007 52),Z4612,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u37 Z1885 37),(R Z5307 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2780,(R (R Z6362 u34 34) u98 98),Z2780,Z2780⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3750,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4789 u8 8),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2211,Z5444,Z2211,Z2211⟩,⟨(R u121 Z2942 121),Z6774,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R (R Z4035 u8 8) u56 56),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1477,(R Z4903 u8 8),Z1477,Z1477⟩,⟨Z2365,Z5606,Z2365,Z2365⟩,⟨Z3176,Z7004,Z3176,Z3176⟩⟩,⟨⟨(R u16 Z784 16),Z4344,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u27 Z1571 27),Z5116,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2537,(R Z5779 u56 56),Z2537,Z2537⟩,⟨Z3292,(R Z7541 u104 104),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3569,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4676,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R Z1957 u98 98) u104 104),Z5352,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2800,(R (R Z6534 u34 34) u98 98),Z2800,Z2800⟩⟩,⟨⟨(R u71 Z332 71),Z3822,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1355,(R Z4811 u8 8),Z1355,Z1355⟩,⟨(R u108 Z2264 108),Z5467,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2974 121),(R (R Z6842 u34 34) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z671,Z4112,Z671,Z671⟩,⟨Z1509,Z4976,Z1509,Z1509⟩,⟨Z2388,Z5665,Z2388,Z2388⟩,⟨Z3198,Z7036,Z3198,Z3198⟩⟩,⟨⟨(R u65 Z866 65),Z4416,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1621,Z5151,Z1621,Z1621⟩,⟨(R u52 Z2597 52),Z5840,(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3309,(R Z7673 u88 88),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3616,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1107,(R Z4733 u8 8),Z1107,Z1107⟩,⟨(R (R Z2033 u8 8) u38 38),Z5380,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2839,(R (R Z6561 u34 34) u98 98),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z450 65),Z3864,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1389 91),(R Z4852 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2285 37),Z5491,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6873,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u16 Z687 16),Z4184,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1529,Z5070,Z1529,Z1529⟩,⟨Z2424,(R Z5713 u56 56),Z2424,Z2424⟩,⟨Z3232,(R (R Z7360 u34 34) u98 98),Z3232,Z3232⟩⟩,⟨⟨Z918,Z4480,Z918,Z918⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5180,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2651 52),(R Z5869 u56 56),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3355,(R (R (R Z7733 u34 34) u98 98) u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z179,Z3692,Z179,Z179⟩,⟨(R (R Z1145 u85 85) u88 88),(R Z4761 u8 8),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R (R Z2138 u34 34) u44 44),Z5409,(R (R Z2138 u34 34) u44 44),(R (R Z2138 u34 34) u44 44)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z6612 u104 104),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u91 Z544 91),Z3891,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1422 91),(R Z4876 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2329,(R Z5547 u56 56),Z2329,Z2329⟩,⟨(R u121 Z3137 121),(R (R Z6974 u88 88) u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u16 Z725 16),Z4272,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1546,Z5090,Z1546,Z1546⟩,⟨(R u16 Z2445 16),Z5751,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3263,(R (R Z7504 u88 88) u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u27 Z941 27),Z4548,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1814,Z5212,Z1814,Z1814⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6068,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3443,(R (R Z7761 u34 34) u98 98),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3521,(R Z7807 u104 104),(R u65 Z25 65)⟩,⟨Z1018,Z4628,Z1018,Z1018⟩,⟨(R u101 Z1891 101),Z5316,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2786,Z6398,Z2786,Z2786⟩⟩,⟨⟨Z285,Z3763,Z285,Z285⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4797 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2252 108),Z5451,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z2946,(R Z6798 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R Z640 u5 5),(R Z4048 u8 8),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1496,Z4914,Z1496,Z1496⟩,⟨Z2370,Z5616,Z2370,Z2370⟩,⟨Z3181,(R Z7010 u104 104),Z3181,Z3181⟩⟩,⟨⟨(R u16 Z793 16),(R Z4356 u56 56),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u91 Z1585 91),Z5127,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2554 52),(R Z5784 u56 56),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3296,(R (R (R Z7643 u34 34) u88 88) u98 98),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3575,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1095,Z4688,Z1095,Z1095⟩,⟨(R u37 Z1961 37),(R Z5359 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2804,(R (R (R Z6539 u34 34) u98 98) u104 104),Z2804,Z2804⟩⟩,⟨⟨(R u71 (R Z348 u69 69) 71),Z3830,(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨(R u27 Z1372 27),(R Z4824 u8 8),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2268 108),Z5471,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2978 121),(R (R Z6847 u34 34) u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u16 Z675 16),Z4140,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1513,(R Z5017 u56 56),Z1513,Z1513⟩,⟨Z2401,Z5670,Z2401,Z2401⟩,⟨Z3202,Z7314,Z3202,Z3202⟩⟩,⟨⟨Z896,Z4432,Z896,Z896⟩,⟨Z1628,Z5155,Z1628,Z1628⟩,⟨Z2620,(R Z5849 u56 56),Z2620,Z2620⟩,⟨Z3313,(R (R (R Z7689 u34 34) u98 98) u104 104),Z3313,Z3313⟩⟩⟩,⟨⟨⟨Z141,Z3644,Z141,Z141⟩,⟨Z1111,(R Z4742 u8 8),Z1111,Z1111⟩,⟨Z2064,Z5388,Z2064,Z2064⟩,⟨Z2845,(R (R Z6566 u34 34) u98 98),Z2845,Z2845⟩⟩,⟨⟨(R u10 Z475 10),Z3874,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1393 91),(R Z4857 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2294 37),Z5496,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u108 Z3090 108),Z6923,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z691,Z4212,Z691,Z691⟩,⟨Z1534,Z5077,Z1534,Z1534⟩,⟨Z2429,Z5733,Z2429,Z2429⟩,⟨Z3240,Z7365,Z3240,Z3240⟩⟩,⟨⟨Z924,(R Z4500 u56 56),Z924,Z924⟩,⟨Z1785,Z5184,Z1785,Z1785⟩,⟨(R u52 Z2661 52),Z5974,(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3373,(R (R Z7739 u34 34) u98 98),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z184,Z3710,Z184,Z184⟩,⟨(R u21 Z1150 21),(R Z4765 u8 8),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨Z2170,Z5415,Z2170,Z2170⟩,⟨(R u121 Z2930 121),Z6666,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z3988 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1426 91),(R Z4886 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2342,(R Z5581 u56 56),Z2342,Z2342⟩,⟨(R u121 Z3144 121),(R (R Z6982 u34 34) u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z750 u7 7),Z4288,(R Z750 u7 7),(R Z750 u7 7)⟩,⟨Z1550,Z5095,Z1550,Z1550⟩,⟨(R u16 Z2455 16),Z5760,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3268,(R (R Z7512 u34 34) u98 98),Z3268,Z3268⟩⟩,⟨⟨(R u91 Z971 91),Z4564,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u52 Z1824 52),Z5216,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u101 Z2734 101),Z6079,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3449,(R Z7770 u104 104),Z3449,Z3449⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37742 ok37742)
