import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s28615 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457383) (lf 57349) (lf 57349)) (node (lf 7449600047) (lf 7895990175650529263644) (lf 7449600047) (lf 7449600047)) (node (lf 8120885333) (lf 1117010368754810966) (lf 8120885333) (lf 8120885333)) (node (lf 2023669) (lf 13959299114) (lf 2023669) (lf 2023669))) (node (node (lf 1155211) (lf 810734803673841694) (lf 1155211) (lf 1155211)) (node (lf 16711622825) (lf 6862999530218191224862) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862875) (lf 1112503466565697548) (lf 140202833862875) (lf 140202833862875)) (node (lf 16846250171) (lf 8707908122574102265882) (lf 16846250171) (lf 16846250171))) (node (node (lf 1286173) (lf 131955757334539) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 8486457129393218813992) (lf 17114325167) (lf 17114325167)) (node (lf 134705812644005) (lf 1112519963803762768) (lf 134705812644005) (lf 134705812644005)) (lf 70926620958785)) (node (node (lf 125905692565667) (lf 7084387477402337886232) (lf 125905692565667) (lf 125905692565667)) (node (lf 1712333) (lf 1080969475362652206) (lf 1712333) (lf 1712333)) (node (lf 16846282987) (lf 122055186694156) (lf 16846282987) (lf 16846282987)) (lf 3178801))) (node (node (node (lf 1138823) (lf 3342703) (lf 1138823) (lf 1138823)) (node (lf 1532083) (lf 7822257242551085383708) (lf 1532083) (lf 1532083)) (node (lf 6241869851) (lf 1080987070099095636) (lf 6241869851) (lf 6241869851)) (node (lf 2007157) (lf 120959567364166) (lf 2007157) (lf 2007157))) (node (node (lf 221203) (lf 1116985074618007563) (lf 221203) (lf 221203)) (node (lf 35738222026781) (lf 810742502201393192) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510338141) (lf 16577429564) (lf 6510338141) (lf 6510338141)) (node (lf 114852675792886373586534460) (lf 999907975236206634) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506572230797) (lf 139654083993726) (lf 121506572230797) (lf 121506572230797)) (node (lf 14295834757) (lf 1080990365681238056) (lf 14295834757) (lf 14295834757)) (node (lf 131407277777095) (lf 120955406614536) (lf 131407277777095) (lf 131407277777095)) (lf 141303419248833)) (node (node (lf 6912598055) (lf 9298113859841822457880) (lf 6912598055) (lf 6912598055)) (node (lf 14027448519) (lf 8486340042399976734772) (lf 14027448519) (lf 14027448519)) (node (lf 139104396091597) (lf 891789696731267084) (lf 139104396091597) (lf 139104396091597)) (lf 3440955))) (node (node (node (lf 11074117765) (lf 3391869) (lf 11074117765) (lf 11074117765)) (node (lf 1564857) (lf 7896161312436369653788) (lf 1564857) (lf 1564857)) (node (lf 53332555816989) (lf 1117024664016584800) (lf 53332555816989) (lf 53332555816989)) (node (lf 16443547829) (lf 140752253354076) (lf 16443547829) (lf 16443547829))) (node (node (lf 1237015) (lf 864786795295408174) (lf 1237015) (lf 1237015)) (node (lf 139100906021037) (lf 9297942731852075089960) (lf 139100906021037) (lf 139100906021037)) (node (lf 141302345474257) (lf 15973376110) (lf 141302345474257) (lf 141302345474257)) (node (lf 9445872513900345131228) (lf 8781587036667273412678) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10671595673) (lf 9297861658262689251352) (lf 10671595673) (lf 10671595673)) (node (lf 963883583378350214) (lf 837768498280611892) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1621353597059760168) (lf 8707601867903835865096) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3326217)) (node (node (lf 7046766601) (lf 1117024659184746520) (lf 7046766601) (lf 7046766601)) (node (lf 132506252353737) (lf 1080969476167958586) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192090855) (lf 8560226075896518934540) (lf 132507192090855) (lf 132507192090855)) (lf 3293511))) (node (node (node (lf 1188963496369373188) (lf 131951597019160) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 3825639465) (lf 1080989265364287516) (lf 3825639465) (lf 3825639465)) (node (lf 123709890928845) (lf 9127780360) (lf 123709890928845) (lf 123709890928845)) (node (lf 1153058410315284664) (lf 1044919782924959770) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1677910025) (lf 131954280783936) (lf 1677910025) (lf 1677910025)) (node (lf 4362592315) (lf 9297996775047603634216) (lf 4362592315) (lf 4362592315)) (node (lf 59930162520101) (lf 114361222430762) (lf 59930162520101) (lf 59930162520101)) (node (lf 140203773386943) (lf 8781650092559614853200) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2885984291) (lf 8486258962213521129496) (lf 2885984291) (lf 2885984291)) (node (lf 876623) (lf 1117009267364134996) (lf 876623) (lf 876623)) (node (lf 136905372803273) (lf 8781587002582412951560) (lf 136905372803273) (lf 136905372803273)) (lf 3326235)) (node (node (lf 10994736881380318601226) (lf 6862945485923151052828) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 761941) (lf 9150548936441364922432) (lf 761941) (lf 761941)) (node (lf 141303419363561) (lf 127553684439066) (lf 141303419363561) (lf 141303419363561)) (lf 3227993)))) (node (node (node (node (lf 90119) (lf 3309929) (lf 90119) (lf 90119)) (node (lf 15973343398) (lf 9150368772665060474908) (lf 15973343398) (lf 15973343398)) (node (lf 8120885273) (lf 1035953272043389028) (lf 8120885273) (lf 8120885273)) (node (lf 2007219) (lf 15838576682) (lf 2007219) (lf 2007219))) (node (node (lf 147335430619140) (lf 810740295393411083) (lf 147335430619140) (lf 147335430619140)) (node (lf 34638576050203) (lf 8486313008707584557086) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202699612375) (lf 1153019920293822476) (lf 140202699612375) (lf 140202699612375)) (node (lf 68727732019293) (lf 7305757420083579682852) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 33537051025421) (lf 131956428857440) (lf 33537051025421) (lf 33537051025421)) (node (lf 11806492703664705601592) (lf 8265105207707556298792) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15906676901) (lf 1112519965682810988) (lf 15906676901) (lf 15906676901)) (lf 141304359002305)) (node (node (lf 125905424130181) (lf 8264979098121896673304) (lf 125905424130181) (lf 125905424130181)) (node (lf 1941709) (lf 1035937877135769646) (lf 1941709) (lf 1941709)) (node (lf 1639378441399517284) (lf 140746884644876) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3375413))) (node (node (node (lf 1335435) (lf 3424627) (lf 1335435) (lf 1335435)) (node (lf 4094107701) (lf 9150422815860589019164) (lf 4094107701) (lf 4094107701)) (node (lf 14967087323) (lf 1144046260975550548) (lf 14967087323) (lf 14967087323)) (node (lf 8389566565) (lf 130855172161606) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161240211) (lf 95669055479854) (lf 14161240211) (lf 14161240211)) (node (lf 68723570860061) (lf 1026915284315570216) (lf 68723570860061) (lf 68723570860061)) (node (lf 8657838175) (lf 13960110160) (lf 8657838175) (lf 8657838175)) (node (lf 139105067180221) (lf 1153035862406725674) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14832607389) (lf 5829873772398985314328) (lf 14832607389) (lf 14832607389)) (node (lf 125358017413252) (lf 1144046258022760488) (lf 125358017413252) (lf 125358017413252)) (node (lf 127008828350631) (lf 130851011411976) (lf 127008828350631) (lf 127008828350631)) (lf 9482770506746634698944)) (node (node (lf 11745419427) (lf 9298122867041077215256) (lf 11745419427) (lf 11745419427)) (node (lf 16040714439) (lf 8265006135112823734324) (lf 16040714439) (lf 16040714439)) (node (lf 139104127393965) (lf 1071933684510441484) (lf 139104127393965) (lf 139104127393965)) (lf 3277117))) (node (node (node (lf 1543577607) (lf 3359103) (lf 1543577607) (lf 1543577607)) (node (lf 1564851) (lf 8265105201110486532124) (lf 1564851) (lf 1564851)) (node (lf 68725987057693) (lf 9372063005305799114848) (lf 68725987057693) (lf 68725987057693)) (node (lf 974951) (lf 140752387571806) (lf 974951) (lf 974951))) (node (node (lf 10268893331) (lf 1135002772938129454) (lf 10268893331) (lf 10268893331)) (node (lf 106115557073053) (lf 8264952085320225423400) (lf 106115557073053) (lf 106115557073053)) (node (lf 1153045214564942032) (lf 17181892736) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9335178535360133824700) (lf 8781641079862801956934) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1581215) (lf 6862900447727854010392) (lf 1581215) (lf 1581215)) (node (lf 14027399367) (lf 1008908582655885370) (lf 14027399367) (lf 14027399367)) (node (lf 128108608659657) (lf 990866690986557448) (lf 128108608659657) (lf 128108608659657)) (lf 3260685)) (node (node (lf 101716168319113) (lf 6420178592157042720796) (lf 101716168319113) (lf 101716168319113)) (node (lf 8855446076609906966728) (lf 1080981570796044346) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 140203907735759) (lf 9445723834631716569100) (lf 140203907735759) (lf 140203907735759)) (lf 3244363))) (node (node (node (lf 11342520455) (lf 94568470110236) (lf 11342520455) (lf 11342520455)) (node (lf 4362543129) (lf 9150620974244193681436) (lf 4362543129) (lf 4362543129)) (node (lf 139103053717661) (lf 1044933528968298504) (lf 139103053717661) (lf 139103053717661)) (node (lf 8523849851) (lf 8191246166121964421146) (lf 8523849851) (lf 8523849851))) (node (node (lf 101165338640520) (lf 123158725222496) (lf 101165338640520) (lf 101165338640520)) (node (lf 4228341807) (lf 8265006128515753967656) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076773038304280612) (lf 1071960077420576828) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 9445881518900173848766) (lf 9445804936808404729936) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 15235080355) (lf 954857689203769368) (lf 15235080355) (lf 15235080355)) (node (lf 12175328519692063621130) (lf 131956429127776) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 9150666052579048063144) (lf 8781641045777941495816) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3490079)) (node (node (lf 130303739076749) (lf 8412471988117571960860) (lf 130303739076749) (lf 130303739076749)) (node (lf 1761367) (lf 9371954901322555981888) (lf 1761367) (lf 1761367)) (node (lf 132507057856721) (lf 11006197796) (lf 132507057856721) (lf 132507057856721)) (lf 3244381)))) (node (node (node (node (lf 286731) (lf 3260781) (lf 286731) (lf 286731)) (node (lf 167130062766120) (lf 7896017197248293535772) (lf 167130062766120) (lf 167130062766120)) (node (lf 8120967193) (lf 1117019164847833190) (lf 8120967193) (lf 8120967193)) (node (lf 2023603) (lf 114361826410556) (lf 2023603) (lf 2023603))) (node (node (lf 13758734477) (lf 864783491727163403) (lf 13758734477) (lf 13758734477)) (node (lf 105016045559963) (lf 9150422816960100646942) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699579551) (lf 12013830180) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889361469) (lf 8707755005684329529380) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 6241361933) (lf 1035953267949748324) (lf 6241361933) (lf 6241361933)) (node (lf 17248559293) (lf 8486511172588747358248) (lf 17248559293) (lf 17248559293)) (node (lf 57731273482311) (lf 7305541231908302716936) (lf 57731273482311) (lf 57731273482311)) (lf 141304358904033)) (node (node (lf 8412526040113757855906) (lf 9297996766251510611992) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15906480269) (lf 1080987067548958766) (lf 15906480269) (lf 15906480269)) (node (lf 200119438647396) (lf 8117261023746805940236) (lf 200119438647396) (lf 200119438647396)) (lf 3359031))) (node (node (node (lf 872488965) (lf 3408249) (lf 872488965) (lf 872488965)) (node (lf 134702859460773) (lf 9150449837458353291292) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967070931) (lf 9371954913417183887446) (lf 14967070931) (lf 14967070931)) (node (lf 16980582645) (lf 127557308317776) (lf 16980582645) (lf 16980582645))) (node (node (lf 5704687641) (lf 13423181963) (lf 5704687641) (lf 5704687641)) (node (lf 68723570810909) (lf 6862972514117985091624) (lf 68723570810909) (lf 68723570810909)) (node (lf 70925010313297) (lf 14899634270) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224719037) (lf 8560181066288524214332) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10551960982613777399830) (lf 6862891440528599253016) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12027736550504854511682) (lf 864786797510000686) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9076843046387410583718) (lf 7305604282303086018568) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3318163)) (node (node (lf 15503515783) (lf 9150593950447406153752) (lf 15503515783) (lf 15503515783)) (node (lf 184724396580942) (lf 1080987067951611956) (lf 184724396580942) (lf 184724396580942)) (node (lf 9298240007368015970476) (lf 8117459182130410602508) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3440961))) (node (node (node (lf 10134560903) (lf 3277185) (lf 10134560903) (lf 10134560903)) (node (lf 1564823) (lf 9150548916650155622428) (lf 1564823) (lf 1564823)) (node (lf 12839492374438441861148) (lf 1117024664285020260) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2023655) (lf 130857722298476) (lf 2023655) (lf 2023655))) (node (node (lf 14429642899) (lf 864793392365174842) (lf 14429642899) (lf 14429642899)) (node (lf 139100905971869) (lf 9150395800859894513704) (lf 139100905971869) (lf 139100905971869)) (node (lf 15772459235) (lf 1112511164086730778) (lf 15772459235) (lf 15772459235)) (node (lf 115457138711704186634747966) (lf 8781650087062056714310) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1581213) (lf 8486213926217247342616) (lf 1581213) (lf 1581213)) (node (lf 114912455614601) (lf 131954281644096) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789404841) (lf 7674737322161552801800) (lf 132506789404841) (lf 132506789404841)) (lf 3227925)) (node (node (lf 828755251310133384) (lf 8264852999531353325596) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14698586323) (lf 9150593969139103825978) (lf 14698586323) (lf 14698586323)) (node (lf 9372026984762366017710) (lf 8781713105571002810380) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3178833))) (node (node (node (lf 11342651529) (lf 954848892238331932) (lf 11342651529) (lf 11342651529)) (node (lf 8120639513) (lf 1144046257217454108) (lf 8120639513) (lf 8120639513)) (node (lf 9298167940976811278492) (lf 9395658764) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8523833403) (lf 8191291202118238208026) (lf 8523833403) (lf 8523833403))) (node (node (lf 85232590831888008332066826) (lf 16107765899) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8523341871) (lf 9371810772940340330536) (lf 8523341871) (lf 8523341871)) (node (lf 128108474425509) (lf 1153057307581481030) (lf 128108474425509) (lf 128108474425509)) (lf 70927023841377)) (node (node (lf 10773132748219717271556) (lf 6862972505321892069400) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1679499) (lf 136355549380728) (lf 1679499) (lf 1679499)) (node (lf 7449976939) (lf 8781695088973470040072) (lf 7449976939) (lf 7449976939)) (lf 3260709)) (node (node (lf 129753983254668) (lf 9297915703657241051164) (lf 129753983254668) (lf 129753983254668)) (node (lf 122609976631447) (lf 1144046259633373248) (lf 122609976631447) (lf 122609976631447)) (node (lf 1085498367919587536) (lf 120957285662756) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3277151)))) (node (node (node (node (lf 1106053) (lf 3211631) (lf 1106053) (lf 1106053)) (node (lf 434227) (lf 1080962877084827676) (lf 434227) (lf 434227)) (node (lf 1549304248956272664) (lf 1135043458961997944) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 1859795) (lf 129754989428796) (lf 1859795) (lf 1859795))) (node (node (lf 1712269) (lf 1026913083346157608) (lf 1712269) (lf 1712269)) (node (lf 1126003273486450842) (lf 9150593953745941037086) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9371954918371161129118) (lf 2023466) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 114852675792889672658419772) (lf 8781587017975575740452) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537361549) (lf 1144039659006836836) (lf 10537361549) (lf 10537361549)) (node (lf 680003) (lf 9371954888128416448552) (lf 680003) (lf 680003)) (node (lf 108203214755541699262988326) (lf 9127149576) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 141304224686305)) (node (node (lf 8412526040113757855876) (lf 1117002668952191000) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7449747535) (lf 1117024660661141550) (lf 7449747535) (lf 7449747535)) (node (lf 130307900350637) (lf 9445426597056309575692) (lf 130307900350637) (lf 130307900350637)) (lf 3506487))) (node (node (node (lf 2483134469) (lf 3539321) (lf 2483134469) (lf 2483134469)) (node (lf 1098979476296319140) (lf 1008916278163537948) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16846119067) (lf 1135039061855010902) (lf 16846119067) (lf 16846119067)) (node (lf 16980549861) (lf 122060555403356) (lf 16980549861) (lf 16980549861))) (node (node (lf 10182981059645553180690) (lf 16107536523) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 106115557187757) (lf 8412499016312405999656) (lf 106115557187757) (lf 106115557187757)) (node (lf 15101321437) (lf 15570231400) (lf 15101321437) (lf 15101321437)) (node (lf 139104664527069) (lf 8117504250012521594950) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14966579355) (lf 8412417942723020161048) (lf 14966579355) (lf 14966579355)) (node (lf 118210990497927) (lf 131953073684526) (lf 118210990497927) (lf 118210990497927)) (node (lf 66527500755045) (lf 6936714436824497684488) (lf 66527500755045) (lf 66527500755045)) (lf 3211529)) (node (node (lf 2751766537) (lf 9150611964845915668504) (lf 2751766537) (lf 2751766537)) (node (lf 184724396580942) (lf 1117024661063794740) (lf 184724396580942) (lf 184724396580942)) (node (lf 69826438324327) (lf 8781541968785162420236) (lf 69826438324327) (lf 69826438324327)) (lf 3162439))) (node (node (node (lf 13356032135) (lf 837753102903230488) (lf 13356032135) (lf 13356032135)) (node (lf 2023575) (lf 9150593952646429409308) (lf 2023575) (lf 2023575)) (node (lf 139103322218715) (lf 1144050660901109880) (lf 139103322218715) (lf 139103322218715)) (node (lf 113643749955258445950943288) (lf 8191093043734633545754) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7895918115861830975622) (lf 1116994971498381370) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9298023808194401697948) (lf 8264979106917989695528) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15772442787) (lf 990890335318802468) (lf 15772442787) (lf 15772442787)) (node (lf 141304358887647) (lf 8781641085360360095824) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1843353) (lf 6641584554839210524696) (lf 1843353) (lf 1843353)) (node (lf 15638012041) (lf 16107765932) (lf 15638012041) (lf 15638012041)) (node (lf 132506789388489) (lf 8781541966586139164680) (lf 132506789388489) (lf 132506789388489)) (lf 3195163)) (node (node (lf 1044936279962468488) (lf 9297870667660967264284) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14698569875) (lf 1135039059975962682) (lf 14698569875) (lf 14698569875)) (node (lf 9372022478413690945710) (lf 108861986488346) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3293521))) (node (node (node (lf 7379454317793297612932) (lf 1035913685531148316) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16711622837) (lf 6862945487022662680606) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701855) (lf 806234502648332300) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980598971) (lf 8191345245313766752282) (lf 16980598971) (lf 16980598971))) (node (node (lf 8043492070650799079562) (lf 1026937272601968724) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325103) (lf 131954818482216) (lf 12819325103) (lf 12819325103)) (node (lf 134706081112293) (lf 1044949474772582480) (lf 134706081112293) (lf 134706081112293)) (lf 70927023611969)) (node (node (lf 10773348927599102173188) (lf 7896017195049270280216) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1925339) (lf 8486313017503677579310) (lf 1925339) (lf 1925339)) (node (lf 16040960235) (lf 103363488743436) (lf 16040960235) (lf 16040960235)) (lf 3195179)) (node (node (lf 3154468903) (lf 1008900885000749084) (lf 3154468903) (lf 3154468903)) (node (lf 1108003719927611542) (lf 131955624050772) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1007733) (lf 130852890460196) (lf 1007733) (lf 1007733)) (lf 3539301))))) (node (node (node (node (node (lf 155653) (lf 3539303) (lf 155653) (lf 155653)) (node (lf 11142328850567594852390) (lf 8264925057125391384604) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5839167513) (lf 1035951073020133472) (lf 5839167513) (lf 5839167513)) (node (lf 2056437) (lf 14764703786) (lf 2056437) (lf 2056437))) (node (node (lf 1269899) (lf 131951999082526) (lf 1269899) (lf 1269899)) (node (lf 16711622809) (lf 7896017198347805163550) (lf 16711622809) (lf 16711622809)) (node (lf 123710025195679) (lf 1044933529236733964) (lf 123710025195679) (lf 123710025195679)) (node (lf 16846119099) (lf 8781695098869074690074) (lf 16846119099) (lf 16846119099))) (node (node (lf 1946378253) (lf 131955757768790) (lf 1946378253) (lf 1946378253)) (node (lf 17114325151) (lf 1080980470076440616) (lf 17114325151) (lf 17114325151)) (node (lf 15638241445) (lf 1153035865829670992) (lf 15638241445) (lf 15638241445)) (lf 14167680481138641207360)) (node (node (lf 99517413531813) (lf 900822190256504856) (lf 99517413531813) (lf 99517413531813)) (node (lf 14832771277) (lf 9150449847353957941294) (lf 14832771277) (lf 14832771277)) (node (lf 1126030764565946594) (lf 127552744914956) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3211569))) (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 8264979100320919928860) (lf 1466531) (lf 1466531)) (node (lf 6376087635) (lf 9150593983432754987092) (lf 6376087635) (lf 6376087635)) (node (lf 8389599349) (lf 122059079008326) (lf 8389599349) (lf 8389599349))) (node (node (lf 679955) (lf 1116985074618228776) (lf 679955) (lf 679955)) (node (lf 68723839311931) (lf 837764099965665320) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690051153) (lf 13289021510) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224768221) (lf 1071965570347876394) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 121508719730843) (lf 1135043454868357240) (lf 121508719730843) (lf 121508719730843)) (node (lf 15369576581) (lf 9150620980841263448104) (lf 15369576581) (lf 15369576581)) (node (lf 131407277777063) (lf 122054918258696) (lf 131407277777063) (lf 131407277777063)) (lf 9482770506747171700960)) (node (node (lf 11745435815) (lf 8265105198911463276568) (lf 11745435815) (lf 11745435815)) (node (lf 14966989007) (lf 1080966177230372916) (lf 14966989007) (lf 14966989007)) (node (lf 139104396091565) (lf 936825693676060684) (lf 139104396091565) (lf 139104396091565)) (lf 3506491))) (node (node (node (lf 1155205) (lf 3416479) (lf 1155205) (lf 1155205)) (node (lf 1515687) (lf 8265096193911231774748) (lf 1515687) (lf 1515687)) (node (lf 68725718605853) (lf 1135039062526099552) (lf 68725718605853) (lf 68725718605853)) (node (lf 16443416757) (lf 127558247841886) (lf 16443416757) (lf 16443416757))) (node (node (lf 2080579607) (lf 1026916381881040942) (lf 2080579607) (lf 2080579607)) (node (lf 106115557138605) (lf 9371729708147047514152) (lf 106115557138605) (lf 106115557138605)) (node (lf 15101305041) (lf 16577839214) (lf 15101305041) (lf 15101305041)) (node (lf 9445872513900345131196) (lf 9445669823322025230406) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1302685) (lf 6198817661073102192664) (lf 1302685) (lf 1302685)) (node (lf 1035941177416278150) (lf 864790096044884020) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1621361843598311464) (lf 8781388844198808289288) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3178765)) (node (node (lf 92919941079177) (lf 1135039057694261272) (lf 92919941079177) (lf 92919941079177)) (node (lf 15101206729) (lf 1008916280176803898) (lf 15101206729) (lf 15101206729)) (node (lf 140203907735787) (lf 8781587004781436207116) (lf 140203907735787) (lf 140203907735787)) (lf 3342663))) (node (node (node (lf 1188972292462395396) (lf 131951596429336) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 3825639449) (lf 9150611967044938924060) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218709) (lf 16577003528) (lf 139103322218709) (lf 139103322218709)) (node (lf 1121531563521933496) (lf 8117414153830718210074) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 204809) (lf 1116998270033264704) (lf 204809) (lf 204809)) (node (lf 4362592303) (lf 9371783751342576058408) (lf 4362592303) (lf 4362592303)) (node (lf 64328745951333) (lf 130853897093162) (lf 64328745951333) (lf 64328745951333)) (node (lf 9445881521099734106334) (lf 9445732879214366670928) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 2886000675) (lf 1080956279746527256) (lf 2886000675) (lf 2886000675)) (node (lf 647179) (lf 131955758039126) (lf 647179) (lf 647179)) (node (lf 136905372803241) (lf 8191345235418162102280) (lf 136905372803241) (lf 136905372803241)) (lf 3490077)) (node (node (lf 10994736881380117200906) (lf 7084306414808068325404) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14832804051) (lf 1080987068756918336) (lf 14832804051) (lf 14832804051)) (node (lf 132507192074449) (lf 129752707727386) (lf 132507192074449) (lf 132507192074449)) (lf 3277145)))) (node (node (node (node (lf 155655) (lf 3178861) (lf 155655) (lf 155655)) (node (lf 15973466287) (lf 9297942725255005323292) (lf 15973466287) (lf 15973466287)) (node (lf 8120967253) (lf 131956697792612) (lf 8120967253) (lf 8120967253)) (node (lf 2056439) (lf 15972810794) (lf 2056439) (lf 2056439))) (node (node (lf 147336437276682) (lf 810740296400142376) (lf 147336437276682) (lf 147336437276682)) (node (lf 94905178124558541550665770) (lf 9150395795362336374814) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610245099679) (lf 12013748250) (lf 122610245099679) (lf 122610245099679)) (node (lf 68727732019261) (lf 7674737337554715590692) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 51129237069837) (lf 131956428505155) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953575613) (lf 8412679160297501147176) (lf 12953575613) (lf 12953575613)) (node (lf 16443547813) (lf 1153052358504087662) (lf 16443547813) (lf 16443547813)) (lf 141304358969585)) (node (node (lf 99517413499013) (lf 8412553050711841521688) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679501) (lf 1117002670428586030) (lf 1679501) (lf 1679501)) (node (lf 200118431989860) (lf 6936669403027247153164) (lf 200118431989860) (lf 200118431989860)) (lf 3391797))) (node (node (node (lf 1335443) (lf 3539315) (lf 1335443) (lf 1335443)) (node (lf 4094074917) (lf 9297996768450533867548) (lf 4094074917) (lf 4094074917)) (node (lf 14832853203) (lf 8412724221582542372950) (lf 14832853203) (lf 14832853203)) (node (lf 8389566549) (lf 140750776959046) (lf 8389566549) (lf 8389566549))) (node (node (lf 945853788618670227) (lf 98967590363188) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 35738221977629) (lf 131952939434024) (lf 35738221977629) (lf 35738221977629)) (node (lf 70925010329681) (lf 13959618640) (lf 70925010329681) (lf 70925010329681)) (node (lf 139105067049149) (lf 1071978764487606314) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121508719730829) (lf 6198808653873847435288) (lf 121508719730829) (lf 121508719730829)) (node (lf 125358554284164) (lf 9298275998224501112872) (lf 125358554284164) (lf 125358554284164)) (node (lf 131407143297191) (lf 140746616209416) (lf 131407143297191) (lf 131407143297191)) (lf 9482770504547611443392)) (node (node (lf 15503515811) (lf 8412724187497681911832) (lf 15503515811) (lf 15503515811)) (node (lf 16040845519) (lf 131954818580532) (lf 16040845519) (lf 16040845519)) (node (lf 9298240007368016167116) (lf 7305757406889440149516) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3350935))) (node (node (node (lf 2617319431) (lf 3383707) (lf 2617319431) (lf 2617319431)) (node (lf 1466535) (lf 8412679153700431380508) (lf 1466535) (lf 1466535)) (node (lf 68725718556701) (lf 9372081019704308629600) (lf 68725718556701) (lf 68725718556701)) (node (lf 974935) (lf 129757942218856) (lf 974935) (lf 974935))) (node (node (lf 10268893319) (lf 1144009972192886830) (lf 10268893319) (lf 10268893319)) (node (lf 139101174472877) (lf 8412526037910170271784) (lf 139101174472877) (lf 139101174472877)) (node (lf 6913040483) (lf 846775146571595802) (lf 6913040483) (lf 6913040483)) (node (lf 9445872510601273245884) (lf 9445723866517553774662) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1843359) (lf 7822131139562495524888) (lf 1843359) (lf 1843359)) (node (lf 15638012103) (lf 131953878990906) (lf 15638012103) (lf 15638012103)) (node (lf 128108608659625) (lf 1071931485487185928) (lf 128108608659625) (lf 128108608659625)) (lf 3293453)) (node (node (lf 128105521160357) (lf 6641539521041959993372) (lf 128105521160357) (lf 128105521160357)) (node (lf 6107619411) (lf 8412724206189379584058) (lf 6107619411) (lf 6107619411)) (node (lf 140203907735727) (lf 8707863078881247084556) (lf 140203907735727) (lf 140203907735727)) (lf 3260747))) (node (node (node (lf 13490004103) (lf 783712106397941788) (lf 13490004103) (lf 13490004103)) (node (lf 8120705081) (lf 9298194926834138529820) (lf 8120705081) (lf 8120705081)) (node (lf 9298167940976811344076) (lf 1112516660436992008) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8389615723) (lf 8781541976481743814682) (lf 8389615723) (lf 8389615723))) (node (node (lf 32437673631771) (lf 125357748478052) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341791) (lf 1080969474959999016) (lf 4228341791) (lf 4228341791)) (node (lf 13134604255219359170596) (lf 936857586157355078) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 9408965512754617893054) (lf 9445732885811436437596) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1017911383462019235) (lf 1008900884732313624) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1695949) (lf 1117015864433901664) (lf 1695949) (lf 1695949)) (node (lf 9150666052579047833768) (lf 9445723832432693313544) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3178789)) (node (node (lf 130304812884109) (lf 8486258964412544385052) (lf 130304812884109) (lf 130304812884109)) (node (lf 5839151175) (lf 1080990367291850816) (lf 5839151175) (lf 5839151175)) (node (lf 141303419347153) (lf 103365099356196) (lf 141303419347153) (lf 141303419347153)) (lf 3277149)))) (node (node (node (node (lf 286739) (lf 3309933) (lf 286739) (lf 286739)) (node (lf 20401471528) (lf 8264952078723155656732) (lf 20401471528) (lf 20401471528)) (node (lf 1549304248956272724) (lf 136355549610104) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2056419) (lf 120958896275516) (lf 2056419) (lf 2056419))) (node (node (lf 7527046286980775231620) (lf 864783491928686632) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 855787295844221082) (lf 131954818400286) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9371954918371161194702) (lf 11006828580) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 68727329366109) (lf 8781541981979301953572) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6241624093) (lf 131956697292900) (lf 6241624093) (lf 6241624093)) (node (lf 17248559289) (lf 1080987067146305576) (lf 17248559289) (lf 17248559289)) (node (lf 61029942616135) (lf 8559919828922833928200) (lf 61029942616135) (lf 61029942616135)) (lf 141304358904001)) (node (node (lf 8412490009117514285188) (lf 963880281621315608) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1695823) (lf 9150593962542034059310) (lf 1695823) (lf 1695823)) (node (lf 139104396091627) (lf 8191048000041778364428) (lf 139104396091627) (lf 139104396091627)) (lf 3408183))) (node (node (node (lf 73733) (lf 3424633) (lf 73733) (lf 73733)) (node (lf 846777897163571364) (lf 9298023790048298139676) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16846151899) (lf 1080989269256601686) (lf 16846151899) (lf 16846151899)) (node (lf 16712114405) (lf 129756331606096) (lf 16712114405) (lf 16712114405))) (node (node (lf 5704687645) (lf 116559776407636) (lf 5704687645) (lf 5704687645)) (node (lf 11658630518499585720348) (lf 7084333443002902364200) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 8657838161) (lf 14899142750) (lf 8657838161) (lf 8657838161)) (node (lf 141304224653533) (lf 8707755018878469062716) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1288081174635470870) (lf 900805697581842456) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12027664488512300269574) (lf 109962841129006) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076870068535266164902) (lf 7674539163777948139528) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3547567)) (node (node (lf 8486285992611741450374) (lf 9298167903037351002136) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 184724396580942) (lf 9298167918430513791028) (lf 184724396580942) (lf 184724396580942)) (node (lf 9298226494919463764140) (lf 8191246158425383026700) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3473729))) (node (node (node (lf 11208302727) (lf 702645114081869848) (lf 11208302727) (lf 11208302727)) (node (lf 2023615) (lf 8412724189696705167388) (lf 2023615) (lf 2023615)) (node (lf 12839492372788973043740) (lf 1117024664419237990) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2023639) (lf 140753327095916) (lf 2023639) (lf 2023639))) (node (node (lf 10671546503) (lf 1008908580441292858) (lf 10671546503) (lf 10671546503)) (node (lf 139100905906333) (lf 9297969753449839362088) (lf 139100905906333) (lf 139100905906333)) (node (lf 15369789603) (lf 98417296883748) (lf 15369789603) (lf 15369789603)) (node (lf 115457138711704186634616894) (lf 9445732873716808532038) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1843357) (lf 9150296712871999160344) (lf 1843357) (lf 1843357)) (node (lf 128106595147913) (lf 1135012670757371968) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835915977) (lf 8117459179931387346952) (lf 136904835915977) (lf 136904835915977)) (lf 3277077)) (node (node (lf 1044936279962468516) (lf 8412426952121298173980) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14295916691) (lf 9298167921729048674362) (lf 14295916691) (lf 14295916691)) (node (lf 8855513644349823500462) (lf 90170288537626) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3211601))) (node (node (node (lf 13490135177) (lf 963856091493089308) (lf 13490135177) (lf 13490135177)) (node (lf 12953526453) (lf 9298275991627431346204) (lf 12953526453) (lf 12953526453)) (node (lf 9298154428528259072156) (lf 12013633548) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 17114833147) (lf 8560226083593100328986) (lf 17114833147) (lf 17114833147))) (node (node (lf 85232590957989897477251082) (lf 16107765827) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953575611) (lf 963880282695057448) (lf 12953575611) (lf 12953575611)) (node (lf 15906676963) (lf 990906279244038224) (lf 15906676963) (lf 15906676963)) (lf 70927023841345)) (node (node (lf 10773348927599102173218) (lf 9297942723055982067736) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1794255) (lf 138554572636284) (lf 1794255) (lf 1794255)) (node (lf 8255283307) (lf 84671790792716) (lf 8255283307) (lf 8255283307)) (lf 3309861)) (node (node (lf 129754989961356) (lf 810742501396086812) (lf 129754989961356) (lf 129754989961356)) (node (lf 122609976533143) (lf 9298276011418640646208) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153054011731837136) (lf 122056797306916) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3244399) (lf 1138821) (lf 1138821)) (node (lf 483379) (lf 9150395794262824747036) (lf 483379) (lf 483379)) (node (lf 1549304248956256280) (lf 8265105231896812109908) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 1859763) (lf 130854501072956) (lf 1859763) (lf 1859763))) (node (node (lf 1712265) (lf 131952669949963) (lf 1712265) (lf 1712265)) (node (lf 1126004372998078618) (lf 9150620975343705309214) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9371954918370892693662) (lf 12616958003) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 114852675792889672658288700) (lf 9445669804630327558180) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12684861595) (lf 1135033559263707238) (lf 12684861595) (lf 12684861595)) (node (lf 811075) (lf 1080989266169593896) (lf 811075) (lf 811075)) (node (lf 108203214782563847118569510) (lf 103363220307976) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 141304224686273)) (node (node (lf 1368103) (lf 7896161310237346398232) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 900822192135553076) (lf 6375989319) (lf 6375989319)) (node (lf 139104127639725) (lf 7305649320498383061004) (lf 139104127639725) (lf 139104127639725)) (lf 3522871))) (node (node (node (lf 303109) (lf 3187075) (lf 303109) (lf 303109)) (node (lf 1098981675319574692) (lf 1035937875927810076) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9224371956933029675162) (lf 1080989269927690336) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980549845) (lf 127558113624156) (lf 16980549845) (lf 16980549845))) (node (node (lf 10182981059645284696068) (lf 136350985707640) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 139101174472891) (lf 8486285992607378423848) (lf 139101174472891) (lf 139101174472891)) (node (lf 141302345490641) (lf 16577790056) (lf 141302345490641) (lf 141302345490641)) (node (lf 139104664527037) (lf 8191291226307494019142) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14966579351) (lf 8486204919017992585240) (lf 14966579351) (lf 14966579351)) (node (lf 127007083520135) (lf 1116988376643207214) (lf 127007083520135) (lf 127007083520135)) (node (lf 57731273498665) (lf 7305649318299359805448) (lf 57731273498665) (lf 57731273498665)) (lf 3227913)) (node (node (lf 7046766629) (lf 9298185917435860516888) (lf 7046766629) (lf 7046766629)) (node (lf 22549364817) (lf 1135039059573309492) (lf 22549364817) (lf 22549364817)) (node (lf 69826438291535) (lf 9445624755439914237964) (lf 69826438291535) (lf 69826438291535)) (lf 3211591))) (node (node (node (lf 891803995751907463) (lf 109961364463640) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 9076653869361316282518) (lf 9298167905236374257692) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103053766869) (lf 1144052859924365436) (lf 139103053766869) (lf 139103053766869)) (node (lf 141303956185273) (lf 8781388854094412939290) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1253401) (lf 1008911878976176192) (lf 1253401) (lf 1253401)) (node (lf 9298023808194401632412) (lf 8412553059507934543912) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1053968771944571042) (lf 1071955128611618852) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 141304358887615) (lf 9445723872015111913552) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1843393) (lf 6862945483724127797272) (lf 1843393) (lf 1843393)) (node (lf 1044949476249747592) (lf 136352865026168) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132506789388457) (lf 9445624753240890982408) (lf 132506789388457) (lf 132506789388457)) (lf 3244315)) (node (node (lf 1044936279962452104) (lf 774711505353768988) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 981902380739747986) (lf 131954818678848) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 132507192107241) (lf 114359544709146) (lf 132507192107241) (lf 132507192107241)) (lf 3342673))) (node (node (node (lf 106507) (lf 131951865454620) (lf 106507) (lf 106507)) (node (lf 12953526441) (lf 8264898036627138740254) (lf 12953526441) (lf 12953526441)) (node (lf 69825364418591) (lf 98415686270988) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114816747) (lf 8560280126788628873242) (lf 17114816747) (lf 17114816747))) (node (node (lf 8043618172539944263818) (lf 131955623551060) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325087) (lf 1117002670025932840) (lf 12819325087) (lf 12819325087)) (node (lf 15906709733) (lf 1112516665268830288) (lf 15906709733) (lf 15906709733)) (lf 70926889590881)) (node (node (lf 95119098552483) (lf 8412526029114077249560) (lf 95119098552483) (lf 95119098552483)) (node (lf 1794187) (lf 8264979110216524578862) (lf 1794187) (lf 1794187)) (node (lf 15906726115) (lf 108861046964236) (lf 15906726115) (lf 15906726115)) (lf 3309867)) (node (node (lf 4228243499) (lf 6641611578635998052380) (lf 4228243499) (lf 4228243499)) (node (lf 1108007568553853078) (lf 1008923977697722454) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007715) (lf 140748495257636) (lf 1007715) (lf 1007715)) (lf 3359079))))) (node (node (node (node (node (lf 286725) (lf 3211625) (lf 286725) (lf 286725)) (node (lf 12752117926) (lf 8486285986010308657180) (lf 12752117926) (lf 12752117926)) (node (lf 8120967255) (lf 131956429357152) (lf 8120967255) (lf 8120967255)) (node (lf 2007267) (lf 14898937898) (lf 2007267) (lf 2007267))) (node (node (lf 1155085) (lf 1116979578335592478) (lf 1155085) (lf 1155085)) (node (lf 1531963) (lf 8264952079822667284510) (lf 1531963) (lf 1531963)) (node (lf 140202833862871) (lf 1112516660705427468) (lf 140202833862871) (lf 140202833862871)) (node (lf 9372081034554964132026) (lf 9445777885523826507802) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 4093878299) (lf 1026943869671735392) (lf 4093878299) (lf 4093878299)) (node (lf 1581121) (lf 9150539916047970631720) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 1112518865231642718) (lf 16443613413) (lf 16443613413)) (lf 141304359002361)) (node (node (lf 95119098552453) (lf 7822257240352062128152) (lf 95119098552453) (lf 95119098552453)) (node (lf 15906513101) (lf 1008916279371497518) (lf 15906513101) (lf 15906513101)) (node (lf 1941613) (lf 129751768203276) (lf 1941613) (lf 1941613)) (lf 3244337))) (node (node (node (lf 1335431) (lf 3359091) (lf 1335431) (lf 1335431)) (node (lf 1466515) (lf 8412553052910864777244) (lf 1466515) (lf 1466515)) (node (lf 6376087579) (lf 1117024663211278420) (lf 6376087579) (lf 6376087579)) (node (lf 8121131109) (lf 127556637229126) (lf 8121131109) (lf 8121131109))) (node (node (lf 10403111059) (lf 1134999473395925003) (lf 10403111059) (lf 10403111059)) (node (lf 33539064504349) (lf 864785697729937448) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010329693) (lf 16577511494) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224768189) (lf 1153030364848504874) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 12684861581) (lf 1144050654123114616) (lf 12684861581) (lf 12684861581)) (node (lf 125358554317000) (lf 1117024660258488360) (lf 125358554317000) (lf 125358554317000)) (node (lf 128108608413863) (lf 127552476479496) (lf 128108608413863) (lf 128108608413863)) (lf 9482770506747171700928)) (node (node (lf 11342766215) (lf 1080981568514342936) (lf 11342766215) (lf 11342766215)) (node (lf 16040730831) (lf 9150422829054728552500) (lf 16040730831) (lf 16040730831)) (node (lf 132507057627309) (lf 1044912086343565324) (lf 132507057627309) (lf 132507057627309)) (lf 3522875))) (node (node (node (lf 1351813) (lf 3441021) (lf 1351813) (lf 1351813)) (node (lf 1515671) (lf 1080980469271134236) (lf 1515671) (lf 1515671)) (node (lf 68725987057749) (lf 1144046261780856928) (lf 68725987057749) (lf 68725987057749)) (node (lf 991351) (lf 129757271130206) (lf 991351) (lf 991351))) (node (node (lf 5838675991) (lf 131953073414190) (lf 5838675991) (lf 5838675991)) (node (lf 106115557138589) (lf 6862999535715749363752) (lf 106115557138589) (lf 106115557138589)) (node (lf 17248821469) (lf 17181335680) (lf 17248821469) (lf 17248821469)) (node (lf 9445872513900345000124) (lf 8191345269503022563398) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12953313437) (lf 6420178589958019465240) (lf 12953313437) (lf 12953313437)) (node (lf 1035945575462789254) (lf 1135006073687605300) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1621361843598295080) (lf 891787497708011528) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3195149)) (node (node (lf 128104447402149) (lf 1144046256949018648) (lf 128104447402149) (lf 128104447402149)) (node (lf 16174948553) (lf 131954818629690) (lf 16174948553) (lf 16174948553)) (node (lf 140203907735783) (lf 9445669791436188024844) (lf 140203907735783) (lf 140203907735783)) (lf 3162443))) (node (node (node (lf 9740061028098481635332) (lf 1134990678310223896) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8120639541) (lf 9298185919634883772444) (lf 8120639541) (lf 8120639541)) (node (lf 123709890928797) (lf 806234502379896840) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153058410315186360) (lf 8560136011600552755226) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10268893321) (lf 1135012668542779456) (lf 10268893321) (lf 10268893321)) (node (lf 4362592287) (lf 900825489865179176) (lf 4362592287) (lf 4362592287)) (node (lf 59930430971941) (lf 990895284127760444) (lf 59930430971941) (lf 59930430971941)) (node (lf 9445881521099734106302) (lf 8781695128555888640080) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11208532131) (lf 9150341748868272947224) (lf 11208532131) (lf 11208532131)) (node (lf 876611) (lf 1026943871886327904) (lf 876611) (lf 876611)) (node (lf 132506789159081) (lf 8560280116893024223240) (lf 132506789159081) (lf 132506789159081)) (lf 3359007)) (node (node (lf 103915460010125) (lf 900812294920142876) (lf 103915460010125) (lf 103915460010125)) (node (lf 16443482325) (lf 9150593972437638709312) (lf 16443482325) (lf 16443482325)) (node (lf 141303419363537) (lf 130852219371546) (lf 141303419363537) (lf 141303419363537)) (lf 3178845)))) (node (node (node (node (lf 286727) (lf 3195245) (lf 286727) (lf 286727)) (node (lf 130854635823270) (lf 6862999529118679597084) (lf 130854635823270) (lf 130854635823270)) (node (lf 6510256153) (lf 1117018065336205412) (lf 6510256153) (lf 6510256153)) (node (lf 2023651) (lf 17180917802) (lf 2023651) (lf 2023651))) (node (node (lf 1206980094170578948) (lf 837761893560287243) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 94905178124558541550665754) (lf 9297969747952281223198) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699612319) (lf 16577151002) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926889492573) (lf 8117459195324550135844) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 51131384569883) (lf 1117015862219309152) (lf 51131384569883) (lf 51131384569883)) (node (lf 17248559295) (lf 1080981569588084776) (lf 17248559295) (lf 17248559295)) (node (lf 9003074085041039229092) (lf 76974940848136) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 141304358969569)) (node (node (lf 125906229502117) (lf 8486340027006813945880) (lf 125906229502117) (lf 125906229502117)) (node (lf 15906611405) (lf 1144024268192858158) (lf 15906611405) (lf 15906611405)) (node (lf 200119438647402) (lf 7305604284502109274124) (lf 200119438647402) (lf 200119438647402)) (lf 3424565))) (node (node (node (lf 729663413244969092) (lf 3252619) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 93091568025198314593337380) (lf 9371783744745506291740) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16846135515) (lf 1080987070233313366) (lf 16846135515) (lf 16846135515)) (node (lf 8389566517) (lf 120960238452816) (lf 8389566517) (lf 8389566517))) (node (node (lf 3557007385) (lf 102266125246522) (lf 3557007385) (lf 3557007385)) (node (lf 68723839311925) (lf 1144008874627416104) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510321745) (lf 16577593424) (lf 6510321745) (lf 6510321745)) (node (lf 141304224719085) (lf 1153049056546455594) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 990895282651873420) (lf 6420169582758764707864) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 125358554316932) (lf 9372062974519473537064) (lf 125358554316932) (lf 125358554316932)) (node (lf 9076870068535266394310) (lf 693629112224530440) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 9482761497348356702400)) (node (node (lf 11745419399) (lf 8486511163792654336024) (lf 11745419399) (lf 11745419399)) (node (lf 1071978771065200838) (lf 1080980470881746996) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 9298240007368016167084) (lf 8117414146134136815628) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3375425))) (node (node (node (lf 4764803079) (lf 3408255) (lf 4764803079) (lf 4764803079)) (node (lf 1466519) (lf 8486466129995403804700) (lf 1466519) (lf 1466519)) (node (lf 12839492374438441861204) (lf 1080990369707769956) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2040055) (lf 130857453863016) (lf 2040055) (lf 2040055))) (node (node (lf 14429659287) (lf 1008905281906409524) (lf 14429659287) (lf 14429659287)) (node (lf 139101174472861) (lf 8486313014205142695976) (lf 139101174472861) (lf 139101174472861)) (node (lf 6778806307) (lf 936847139119169562) (lf 6778806307) (lf 6778806307)) (node (lf 2089087) (lf 8560289158177139441734) (lf 2089087) (lf 2089087))) (node (node (lf 1286297) (lf 8264852997332330070040) (lf 1286297) (lf 1286297)) (node (lf 13490512009) (lf 1135009372222488634) (lf 13490512009) (lf 13490512009)) (node (lf 136905372803303) (lf 7305757404690416893960) (lf 136905372803303) (lf 136905372803303)) (lf 3326221)) (node (node (lf 128104447385737) (lf 6862900449926877265948) (lf 128104447385737) (lf 128104447385737)) (node (lf 102157552558725185994768402) (lf 8486511182484352008250) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 140203773452495) (lf 8707908114877520871436) (lf 140203773452495) (lf 140203773452495)) (lf 3293515))) (node (node (node (lf 92919001325703) (lf 810733704162213916) (lf 92919001325703) (lf 92919001325703)) (node (lf 3825541145) (lf 1117024659453181980) (lf 3825541145) (lf 3825541145)) (node (lf 8265136760400524181660) (lf 1071955126732570632) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 8389615707) (lf 9445624763136495632410) (lf 8389615707) (lf 8389615707))) (node (node (lf 50031738724379) (lf 126457260105830) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341883) (lf 9150449844055423057960) (lf 8523341883) (lf 8523341883)) (node (lf 130307766132963) (lf 1112503470458011718) (lf 130307766132963) (lf 130307766132963)) (node (lf 2105473) (lf 9445777921807710224476) (lf 2105473) (lf 2105473))) (node (node (lf 1351717) (lf 131952939302936) (lf 1351717) (lf 1351717)) (node (lf 1794253) (lf 1135030262943416416) (lf 1794253) (lf 1794253)) (node (lf 9150666052578913616040) (lf 9445732839631948070920) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3195173)) (node (node (lf 103365704188044) (lf 1080956280014962716) (lf 103365704188044) (lf 103365704188044)) (node (lf 6376054855) (lf 1117024661869101120) (lf 6376054855) (lf 6376054855)) (node (lf 141303419314385) (lf 108862657576996) (lf 141303419314385) (lf 141303419314385)) (lf 3342685)))) (node (node (node (node (lf 548899) (lf 3342701) (lf 548899) (lf 548899)) (node (lf 20401618990) (lf 8412526031313100505116) (lf 20401618990) (lf 20401618990)) (node (lf 1549291054145634328) (lf 138554572865660) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2056403) (lf 122058407919676) (lf 2056403) (lf 2056403))) (node (node (lf 1155209) (lf 109962438205480) (lf 1155209) (lf 1155209)) (node (lf 1126004373065261234) (lf 8265105202209998159902) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8265145767599913156766) (lf 16577232932) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 68727329366077) (lf 8117504231320823922724) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51131384569869) (lf 1117018061242564708) (lf 51131384569869) (lf 51131384569869)) (node (lf 1153027620231151800) (lf 9150593959243499175976) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 57731273252903) (lf 84671522357256) (lf 57731273252903) (lf 57731273252903)) (lf 141304224751857)) (node (node (lf 8412526037914533249156) (lf 1008916277895102488) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436465223) (lf 8486529190285791756334) (lf 5436465223) (lf 5436465223)) (node (lf 132507057873069) (lf 8559982881516640485388) (lf 132507057873069) (lf 132507057873069)) (lf 3424567))) (node (node (node (lf 2483101701) (lf 3449251) (lf 2483101701) (lf 2483101701)) (node (lf 9002857885867424759972) (lf 9371810766343270563868) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967070875) (lf 1080990368768245846) (lf 14967070875) (lf 14967070875)) (node (lf 16712114389) (lf 130855843250256) (lf 16712114389) (lf 16712114389))) (node (node (lf 10182836931263069306884) (lf 123156846174304) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 11658900736126696767516) (lf 900815594260381736) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 123710025212113) (lf 16577708126) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304224653501) (lf 8781541995173441486908) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10671579287) (lf 7895909108658213191704) (lf 10671579287) (lf 10671579287)) (node (lf 12027736546106338197510) (lf 1008901985586118702) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870067985174806694) (lf 8191047997842755108872) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3383707)) (node (node (lf 1384489) (lf 9371954879332323426328) (lf 1384489) (lf 1384489)) (node (lf 22549241934) (lf 1080990366486544436) (lf 22549241934) (lf 22549241934)) (node (lf 9298240007367613317292) (lf 8560181039900245147660) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3522881))) (node (node (node (lf 13355786375) (lf 711652313336627224) (lf 13355786375) (lf 13355786375)) (node (lf 1368215) (lf 8486511165991677591580) (lf 1368215) (lf 1368215)) (node (lf 12839492374438441811996) (lf 1135039062928752742) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8658034793) (lf 140753461313646) (lf 8658034793) (lf 8658034793))) (node (node (lf 14429708439) (lf 1026922978950807610) (lf 14429708439) (lf 14429708439)) (node (lf 7084401006900703232156) (lf 9371756729744811786280) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15772475619) (lf 846775147242684452) (lf 15772475619) (lf 15772475619)) (node (lf 141304358985967) (lf 8191345275000580702288) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 15101075613) (lf 9297870665461944008728) (lf 15101075613) (lf 15101075613)) (node (lf 15638077641) (lf 117661167353942) (lf 15638077641) (lf 15638077641)) (node (lf 136904835915945) (lf 8560181037701221892104) (lf 136904835915945) (lf 136904835915945)) (lf 3326229)) (node (node (lf 1044928033423917192) (lf 8486213928416270598172) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14698602707) (lf 9150611983537613340730) (lf 14698602707) (lf 14698602707)) (node (lf 9372026984762365821102) (lf 10335109146) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3244369))) (node (node (node (lf 13490266249) (lf 1008892087766876188) (lf 13490266249) (lf 13490266249)) (node (lf 12416622761) (lf 9372062967922403770396) (lf 12416622761) (lf 12416622761)) (node (lf 9298167940976408625308) (lf 9396215820) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16980599019) (lf 8781587012478017601562) (lf 16980599019) (lf 16980599019))) (node (node (lf 85232590957988797898440714) (lf 136352864755832) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953575599) (lf 1026930677478359080) (lf 12953575599) (lf 12953575599)) (node (lf 130307497681061) (lf 999913478498795600) (lf 130307497681061) (lf 130307497681061)) (lf 70927023808609)) (node (node (lf 10773348921001831055364) (lf 6862999526919656341528) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1925327) (lf 139654084264062) (lf 1925327) (lf 1925327)) (node (lf 7315742763) (lf 90169349013516) (lf 7315742763) (lf 7315742763)) (lf 3326245)) (node (node (lf 1062952877763625100) (lf 837764099160358940) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1108007568553951430) (lf 9372081002112122585152) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153054011731804368) (lf 127554355527716) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 417827) (lf 9297969746852769595420) (lf 417827) (lf 417827)) (node (lf 1794139) (lf 1080981572540874836) (lf 1794139) (lf 1794139)) (node (lf 1728691) (lf 140750105870396) (lf 1728691) (lf 1728691))) (node (node (lf 13959790728) (lf 131952670761000) (lf 13959790728) (lf 13959790728)) (node (lf 1548349) (lf 9298194927933650157598) (lf 1548349) (lf 1548349)) (node (lf 9371950412022486253726) (lf 12617932860) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 114852675792889672121417788) (lf 8707863092075386617892) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14832345243) (lf 136355549110392) (lf 14832345243) (lf 14832345243)) (node (lf 15369609417) (lf 9150611973642008690728) (lf 15369609417) (lf 15369609417)) (node (lf 131407277777123) (lf 108860778528776) (lf 131407277777123) (lf 131407277777123)) (lf 141303956250849)) (node (node (lf 3154452519) (lf 8265096191712208519192) (lf 3154452519) (lf 3154452519)) (node (lf 7449731143) (lf 7822257255745224917044) (lf 7449731143) (lf 7449731143)) (node (lf 139104396091621) (lf 7674584201973245181964) (lf 139104396091621) (lf 139104396091621)) (lf 3359035))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (node (lf 93696104730989123072213014) (lf 131954818383900) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1810525) (lf 1080990369439334496) (lf 1810525) (lf 1810525)) (node (lf 16980549813) (lf 129757136912476) (lf 16980549813) (lf 16980549813))) (node (node (lf 10182981059645553131524) (lf 810743599766863918) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 103916399665325) (lf 1080959579355201576) (lf 103916399665325) (lf 103916399665325)) (node (lf 15101321425) (lf 15839158380) (lf 15101321425) (lf 15101321425)) (node (lf 139104664395965) (lf 8560226107782356140102) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14966841503) (lf 1080949682676662296) (lf 14966841503) (lf 14966841503)) (node (lf 127008023044231) (lf 1135002775152721966) (lf 127008023044231) (lf 127008023044231)) (node (lf 66527500754985) (lf 7674584199774221926408) (lf 66527500754985) (lf 66527500754985)) (lf 3260681)) (node (node (lf 57728185999397) (lf 9150620972045170425880) (lf 57728185999397) (lf 57728185999397)) (node (lf 16174948559) (lf 9298276004821570879540) (lf 16174948559) (lf 16174948559)) (node (lf 13503584176538450182222) (lf 8117504218126684389388) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3227975))) (node (node (node (lf 1122313) (lf 1008889888743620632) (lf 1122313) (lf 1122313)) (node (lf 1515577) (lf 9371954881531346681884) (lf 1515577) (lf 1515577)) (node (lf 121510733455517) (lf 9127223304) (lf 121510733455517) (lf 121510733455517)) (node (lf 1153058410315284712) (lf 846761396367867930) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1677910025) (lf 1026926277485690944) (lf 1677910025) (lf 1677910025)) (node (lf 9298010295745849426076) (lf 1080966176425066536) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1876069) (lf 103366105989162) (lf 1876069) (lf 1876069)) (node (lf 141304358756543) (lf 8560289163674697580624) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1008911880251736216) (lf 900812294651707416) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 647235) (lf 1008922876307046484) (lf 647235) (lf 647235)) (node (lf 136904835899593) (lf 8117504215927661133832) (lf 136904835899593) (lf 136904835899593)) (lf 3277083)) (node (node (lf 10994520702000933650442) (lf 6420223628153316507676) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1744981) (lf 1080980471687053376) (lf 1744981) (lf 1744981)) (node (lf 141303419363565) (lf 120956614574106) (lf 141303419363565) (lf 141303419363565)) (lf 3195219))) (node (node (node (lf 221195) (lf 1116978478823964700) (lf 221195) (lf 221195)) (node (lf 16711688377) (lf 9150341752166807830558) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424664186958) (lf 1112497969007476748) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 17114816731) (lf 9445723842328297963546) (lf 17114816731) (lf 17114816731))) (node (node (lf 8043618171440365453450) (lf 1135023663659057236) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17114325179) (lf 7896161319033439420456) (lf 17114325179) (lf 17114325179)) (node (lf 130307766132901) (lf 1062963873282097232) (lf 130307766132901) (lf 130307766132901)) (lf 70926889590849)) (node (node (lf 125905424130211) (lf 8486313005409049673752) (lf 125905424130211) (lf 125905424130211)) (node (lf 1925259) (lf 9150422825756193669166) (lf 1925259) (lf 1925259)) (node (lf 16846266603) (lf 114358605185036) (lf 16846266603) (lf 16846266603)) (lf 3326251)) (node (node (lf 7449468971) (lf 6862972507520915324956) (lf 7449468971) (lf 7449468971)) (node (lf 9076798001593970114710) (lf 1035945575461994582) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007667) (lf 12616957994) (lf 1007667) (lf 1007667)) (lf 3408231))))) (node (node (node (node (node (lf 548869) (lf 3228009) (lf 548869) (lf 548869)) (node (lf 130854635823270) (lf 1080959578549895196) (lf 130854635823270) (lf 130854635823270)) (node (lf 6510272537) (lf 1117015866312949856) (lf 6510272537) (lf 6510272537)) (node (lf 2007251) (lf 15570108458) (lf 2007251) (lf 2007251))) (node (node (lf 1206980094170578948) (lf 94569275416616) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 33539064422427) (lf 8412526032412612132894) (lf 33539064422427) (lf 33539064422427)) (node (lf 140202833862863) (lf 1071955127001006092) (lf 140202833862863) (lf 140202833862863)) (node (lf 2072701) (lf 1071946878649974820) (lf 2072701) (lf 2072701))) (node (node (lf 6241361947) (lf 131956428505099) (lf 6241361947) (lf 6241361947)) (node (lf 8657575997) (lf 9371900844932887904296) (lf 8657575997) (lf 8657575997)) (node (lf 134706081079461) (lf 1071986465699643500) (lf 134706081079461) (lf 134706081079461)) (lf 141304359002353)) (node (node (lf 125905692598437) (lf 7896044216647034552344) (lf 125905692598437) (lf 125905692598437)) (node (lf 1810637) (lf 1026930677881012270) (lf 1810637) (lf 1810637)) (node (lf 68726792478821) (lf 130851279847436) (lf 68726792478821) (lf 68726792478821)) (lf 3309873))) (node (node (node (lf 1204363) (lf 3391859) (lf 1204363) (lf 1204363)) (node (lf 1482805) (lf 8486340029205837201436) (lf 1482805) (lf 1482805)) (node (lf 6107586587) (lf 1135039061720793172) (lf 6107586587) (lf 6107586587)) (node (lf 8121131061) (lf 129755660517446) (lf 8121131061) (lf 8121131061))) (node (node (lf 14161207443) (lf 1134999473396146216) (lf 14161207443) (lf 14161207443)) (node (lf 68723570860085) (lf 1008900885806055464) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338129) (lf 13959299123) (lf 6510338129) (lf 6510338129)) (node (lf 139105067180253) (lf 999913472794427434) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14832345229) (lf 1144052853146370172) (lf 14832345229) (lf 14832345229)) (node (lf 116561924391044) (lf 1135039058768003112) (lf 116561924391044) (lf 116561924391044)) (node (lf 131407143526599) (lf 129751499767816) (lf 131407143526599) (lf 131407143526599)) (lf 9482770506747171569856)) (node (node (lf 15503532199) (lf 9150548914451132366872) (lf 15503532199) (lf 15503532199)) (node (lf 14966972615) (lf 9297996781644673400884) (lf 14966972615) (lf 14966972615)) (node (lf 139104127590573) (lf 1062926485121482764) (lf 139104127590573) (lf 139104127590573)) (lf 3195197))) (node (node (node (lf 1105927) (lf 3539325) (lf 1105927) (lf 1105927)) (node (lf 2023609) (lf 9150539909450900865052) (lf 2023609) (lf 2023609)) (node (lf 53332555767837) (lf 9298276029010826690656) (lf 53332555767837) (lf 53332555767837)) (node (lf 1040503) (lf 130856782774366) (lf 1040503) (lf 1040503))) (node (node (lf 5838725143) (lf 1116988374428614702) (lf 5838725143) (lf 5838725143)) (node (lf 139101174472885) (lf 7084360464600666636328) (lf 139101174472885) (lf 139101174472885)) (node (lf 17248821457) (lf 17180917879) (lf 17248821457) (lf 17248821457)) (node (lf 9445872513899808129212) (lf 8560280150977884684358) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1302681) (lf 6641539518842936737816) (lf 1302681) (lf 1302681)) (node (lf 1035945575865442438) (lf 864793394579767354) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 132506789404901) (lf 936823494652805128) (lf 132506789404901) (lf 132506789404901)) (lf 3244301)) (node (node (lf 128104447402121) (lf 9298275989428408090648) (lf 128104447402121) (lf 128104447402121)) (node (lf 16175079633) (lf 1117002671233892410) (lf 16175079633) (lf 16175079633)) (node (lf 132507192058031) (lf 8191345237617185357836) (lf 132507192058031) (lf 132507192058031)) (lf 3195211))) (node (node (node (lf 1188972293469052932) (lf 711654512359882780) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 4362543145) (lf 1080990364875931676) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218701) (lf 1112497968739041288) (lf 139103322218701) (lf 139103322218701)) (node (lf 2056315) (lf 7674737332057157451802) (lf 2056315) (lf 2056315))) (node (node (lf 12416393353) (lf 1144019867797536832) (lf 12416393353) (lf 12416393353)) (node (lf 8523358271) (lf 7822284270745919422504) (lf 8523358271) (lf 8523358271)) (node (lf 64328745918501) (lf 1112510066856788028) (lf 64328745918501) (lf 64328745918501)) (node (lf 9445881521099733975230) (lf 9445777915210640457808) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15235063971) (lf 9371702677753190219800) (lf 15235063971) (lf 15235063971)) (node (lf 876635) (lf 1035951071141085280) (lf 876635) (lf 876635)) (node (lf 136904835670185) (lf 8707854069482969071624) (lf 136904835670185) (lf 136904835670185)) (lf 3440927)) (node (node (lf 130304812884133) (lf 8264898035527627112476) (lf 130304812884133) (lf 130304812884133)) (node (lf 134155184283858) (lf 9298167925027583557696) (lf 134155184283858) (lf 134155184283858)) (node (lf 141303419347177) (lf 140747824168986) (lf 141303419347177) (lf 141303419347177)) (lf 3195229)))) (node (node (node (node (lf 548871) (lf 3244397) (lf 548871) (lf 548871)) (node (lf 4362461225) (lf 7084360458003596869660) (lf 4362461225) (lf 4362461225)) (node (lf 8120868889) (lf 131956832010342) (lf 8120868889) (lf 8120868889)) (node (lf 2023635) (lf 108864268189756) (lf 2023635) (lf 2023635))) (node (node (lf 11611119757) (lf 837761894164414504) (lf 11611119757) (lf 11611119757)) (node (lf 94905178115550791936065562) (lf 8264979101420431556638) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 140202699579599) (lf 11006271524) (lf 140202699579599) (lf 140202699579599)) (node (lf 70926889492541) (lf 8191246171619522560036) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 4093878285) (lf 1135030260728823904) (lf 4093878285) (lf 4093878285)) (node (lf 12953559225) (lf 9150548923247225389096) (lf 12953559225) (lf 12953559225)) (node (lf 1892455) (lf 630578717441228808) (lf 1892455) (lf 1892455)) (lf 141304358969537)) (node (node (lf 6641602578041397330052) (lf 9150422813661565763608) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14832738445) (lf 8486511175887282241582) (lf 14832738445) (lf 14832738445)) (node (lf 1639378441399517284) (lf 7674539165976971395084) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3522869))) (node (node (node (lf 1089541) (lf 3375481) (lf 1089541) (lf 1089541)) (node (lf 103916265447589) (lf 1080969474154692636) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832853147) (lf 9150593984532266614870) (lf 14832853147) (lf 14832853147)) (node (lf 7852564533) (lf 122059750096976) (lf 7852564533) (lf 7852564533))) (node (node (lf 5704491033) (lf 105564660129856) (lf 5704491033) (lf 5704491033)) (node (lf 68723839311901) (lf 6641611585233067819048) (lf 68723839311901) (lf 68723839311901)) (node (lf 8657838173) (lf 14765416540) (lf 8657838173) (lf 8657838173)) (node (lf 141304224719069) (lf 7674737350748855124028) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1302559) (lf 6641530511643681980440) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 9372080988917983051816) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 6936669400828223897608) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3162371)) (node (node (lf 15503581351) (lf 1080987066072563736) (lf 15503581351) (lf 15503581351)) (node (lf 1712209) (lf 1080981570393391156) (lf 1712209) (lf 1712209)) (node (lf 8855504637150434525356) (lf 7674737324360576057356) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3408193))) (node (node (node (lf 4765048839) (lf 3441023) (lf 4765048839) (lf 4765048839)) (node (lf 1564839) (lf 1080981568782778396) (lf 1564839) (lf 1564839)) (node (lf 12839366271999406669852) (lf 9150621013826612281444) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2089207) (lf 140753058660456) (lf 2089207) (lf 2089207))) (node (node (lf 10671546515) (lf 1026919680415924276) (lf 10671546515) (lf 10671546515)) (node (lf 139100905971885) (lf 1080962877890134056) (lf 139100905971885) (lf 139100905971885)) (node (lf 15504023779) (lf 1112503467505221658) (lf 15504023779) (lf 15504023779)) (node (lf 70927023726687) (lf 8707863110767084290118) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 12953297049) (lf 8412426949922274918424) (lf 12953297049) (lf 12953297049)) (node (lf 128107132035271) (lf 1008911881190768704) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789404873) (lf 8560136001704948105224) (lf 132506789404873) (lf 132506789404873)) (lf 3195157)) (node (node (lf 128105521160329) (lf 7895918118056491204636) (lf 128105521160329) (lf 128105521160329)) (node (lf 14430150867) (lf 1080987068354265146) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762366017742) (lf 8781695091172493295628) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3342667))) (node (node (node (lf 92919001325701) (lf 837755301926486044) (lf 92919001325701) (lf 92919001325701)) (node (lf 8120639529) (lf 1135039057962696732) (lf 8120639529) (lf 8120639529)) (node (lf 9298167940976811344028) (lf 1153019920025387016) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8389615675) (lf 8117504225823265783834) (lf 8389615675) (lf 8389615675))) (node (node (lf 85231410240267290920763402) (lf 16107765771) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228243487) (lf 9298023796645367906344) (lf 4228243487) (lf 4228243487)) (node (lf 15638241507) (lf 1112519963132674118) (lf 15638241507) (lf 15638241507)) (node (lf 70927023841401) (lf 9445795937305731367006) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 55528894308389) (lf 1116987275789402136) (lf 55528894308389) (lf 55528894308389)) (node (lf 1925325) (lf 1144037462198173792) (lf 1925325) (lf 1925325)) (node (lf 1925227) (lf 8707908112678497615880) (lf 1925227) (lf 1925227)) (lf 3227941)) (node (node (lf 129754989961380) (lf 9150341751067296202780) (lf 129754989961380) (lf 129754989961380)) (node (lf 122609976631495) (lf 1135039060378615872) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153054011731837160) (lf 114360215797796) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3162463)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 20401618984) (lf 8486313007608072929308) (lf 20401618984) (lf 20401618984)) (node (lf 1549304248285167640) (lf 139654084493438) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 2056371) (lf 127555966140476) (lf 2056371) (lf 2056371))) (node (node (lf 14026907785) (lf 954855485616971816) (lf 14026907785) (lf 14026907785)) (node (lf 9224227824150620029082) (lf 8486511167091189219358) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9371954918371161194654) (lf 1466410) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 68726792364093) (lf 8191291207615796346916) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10478164998020038606860) (lf 1135032459752079460) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 581699) (lf 9298167911833444024360) (lf 581699) (lf 581699)) (node (lf 108203214782563847118798886) (lf 90169080578056) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 141304224751809)) (node (node (lf 8412526040113556504708) (lf 131954818351128) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6376005711) (lf 9298194936729743179822) (lf 6376005711) (lf 6376005711)) (node (lf 139104127639781) (lf 8707556834106585333772) (lf 139104127639781) (lf 139104127639781)) (lf 3473719))) (node (node (node (lf 106501) (lf 3473785) (lf 106501) (lf 106501)) (node (lf 1098981675520925874) (lf 963880281889751068) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14698569883) (lf 1117024663345496150) (lf 14698569883) (lf 14698569883)) (node (lf 16712114357) (lf 140751448047696) (lf 16712114357) (lf 16712114357))) (node (node (lf 10182981046451145162756) (lf 125355869429860) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 106115557187765) (lf 8264925063722461151272) (lf 106115557187765) (lf 106115557187765)) (node (lf 141302345490653) (lf 15570722920) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224522429) (lf 8781695117560772362300) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12819095707) (lf 8264843990133075312664) (lf 12819095707) (lf 12819095707)) (node (lf 127008023060679) (lf 1035923583350390830) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 8707556831907562078216) (lf 1908841) (lf 1908841)) (lf 3178761)) (node (node (lf 2751782921) (lf 8486529178191163850776) (lf 2751782921) (lf 2751782921)) (node (lf 184724396580942) (lf 9150620987438333214772) (lf 184724396580942) (lf 184724396580942)) (node (lf 1957999) (lf 8707754992490189996044) (lf 1957999) (lf 1957999)) (lf 3547567))) (node (node (node (lf 13355901063) (lf 94568201674776) (lf 13355901063) (lf 13355901063)) (node (lf 2023591) (lf 1080987066340999196) (lf 2023591) (lf 2023591)) (node (lf 123709890978005) (lf 1135043461646352504) (lf 123709890978005) (lf 123709890978005)) (node (lf 8121032761) (lf 738675004102967322) (lf 8121032761) (lf 8121032761))) (node (node (lf 14429642887) (lf 131953878720570) (lf 14429642887) (lf 14429642887)) (node (lf 9298023808194401697964) (lf 7084387486198430908456) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15504007331) (lf 936847139790258212) (lf 15504007331) (lf 15504007331)) (node (lf 141304358985951) (lf 8560280156475442823248) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 1581209) (lf 774711505085333528) (lf 1581209) (lf 1581209)) (node (lf 14027399305) (lf 123158725492832) (lf 14027399305) (lf 14027399305)) (node (lf 136905372803301) (lf 8707754990291166740488) (lf 136905372803301) (lf 136905372803301)) (lf 3162395)) (node (node (lf 8560118005452542083208) (lf 9150296715071022415900) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14430134419) (lf 9150620990736868098106) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762097385646) (lf 103364428267546) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3260753))) (node (node (node (lf 110512261243017) (lf 1026906486276390940) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416622745) (lf 9372080982320913285148) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 16577036300) (lf 1826911) (lf 1826911)) (node (lf 16980599003) (lf 9445669799132769419290) (lf 16980599003) (lf 16980599003))) (node (node (lf 6862900449933387776138) (lf 1008922874092453972) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17114341567) (lf 1035937876733116456) (lf 17114341567) (lf 17114341567)) (node (lf 15369789605) (lf 1112511167710609488) (lf 15369789605) (lf 15369789605)) (lf 70927023808577)) (node (node (lf 10773348927598900822020) (lf 7084360455804573614104) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1695883) (lf 6862999539014284247086) (lf 1695883) (lf 1695883)) (node (lf 7449960491) (lf 9395585036) (lf 7449960491) (lf 7449960491)) (lf 3162411)) (node (node (lf 1433647) (lf 864785696924631068) (lf 1433647) (lf 1433647)) (node (lf 1108007568553951382) (lf 1008922878186094676) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153054011597586640) (lf 129753378816036) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3391845)))) (node (node (node (node (lf 1335429) (lf 3309935) (lf 1335429) (lf 1335429)) (node (lf 1482931) (lf 7084387479601361141788) (lf 1482931) (lf 1482931)) (node (lf 6376104027) (lf 9150548947436481200212) (lf 6376104027) (lf 6376104027)) (node (lf 9224480056518695862450) (lf 114362497499206) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1204243) (lf 131952670171176) (lf 1204243) (lf 1204243)) (node (lf 35738222026805) (lf 783720904437121064) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843297) (lf 12617441340) (lf 1843297) (lf 1843297)) (node (lf 114852565098911132447113276) (lf 990900775847247914) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 103914386186381) (lf 138554572365948) (lf 103914386186381) (lf 103914386186381)) (node (lf 15369674953) (lf 9298185926231953539112) (lf 15369674953) (lf 15369674953)) (node (lf 128108608643271) (lf 114358336749576) (lf 128108608643271) (lf 128108608643271)) (lf 141303956250817)) (node (node (lf 6912548903) (lf 9150539907251877609496) (lf 6912548903) (lf 6912548903)) (node (lf 7449862223) (lf 8264979113515059462196) (lf 7449862223) (lf 7449862223)) (node (lf 132507057823917) (lf 8707601870102859120652) (lf 132507057823917) (lf 132507057823917)) (lf 3391803))) (node (node (node (lf 1122437) (lf 3375485) (lf 1122437) (lf 1122437)) (node (lf 1515699) (lf 1117002669220626460) (lf 1515699) (lf 1515699)) (node (lf 68725987057755) (lf 9150621011627589025888) (lf 68725987057755) (lf 68725987057755)) (node (lf 16443547861) (lf 130856648556636) (lf 16443547861) (lf 16443547861))) (node (node (lf 10182981059645553180676) (lf 837765197531136046) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 139100906021045) (lf 9150368779262130241576) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248821471) (lf 16577822828) (lf 17248821471) (lf 17248821471)) (node (lf 139104127525053) (lf 8707800060372300988486) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 999903581552459926) (lf 9150287705672744402968) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1035945575865450695) (lf 1144009974407479342) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 66527500738601) (lf 8117306057544056471560) (lf 66527500738601) (lf 66527500738601)) (lf 3293449)) (node (node (lf 57727112224777) (lf 9298194924635115274264) (lf 57727112224777) (lf 57727112224777)) (node (lf 16174948557) (lf 8265006138411358617658) (lf 16174948557) (lf 16174948557)) (node (lf 13503516619794991923246) (lf 8191291194421656813580) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3260743))) (node (node (node (lf 9740061028098481635332) (lf 1026904287253135384) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 4362543157) (lf 8486529180390187106332) (lf 4362543157) (lf 4362543157)) (node (lf 139103053766813) (lf 12013600776) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445854497302812360888) (lf 999883785980166170) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 204823) (lf 131954281373760) (lf 204823) (lf 204823)) (node (lf 9298023808193998979228) (lf 9150422822457658785832) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 59930430972003) (lf 135802974158890) (lf 59930430972003) (lf 59930430972003)) (node (lf 140204578824415) (lf 8707863116264642429008) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1335331) (lf 8264898033328603856920) (lf 1335331) (lf 1335331)) (node (lf 745551) (lf 131955623821396) (lf 745551) (lf 745551)) (node (lf 136904835899561) (lf 8560226073697495678984) (lf 136904835899561) (lf 136904835899561)) (lf 3293467)) (node (node (lf 10994736874783047434250) (lf 6641584557038233780252) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 696403) (lf 1080981571198697536) (lf 696403) (lf 696403)) (node (lf 132507192107217) (lf 122056126218266) (lf 132507192107217) (lf 132507192107217)) (lf 3277139))) (node (node (node (lf 352267) (lf 1134992877333479452) (lf 352267) (lf 352267)) (node (lf 12416524441) (lf 9297915704756752678942) (lf 12416524441) (lf 12416524441)) (node (lf 123710025195735) (lf 936847138179645452) (lf 123710025195735) (lf 123710025195735)) (node (lf 17114816699) (lf 8560289133987883630618) (lf 17114816699) (lf 17114816699))) (node (node (lf 8043618172539877081226) (lf 1026938372113596502) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819226783) (lf 8265096200508301541416) (lf 12819226783) (lf 12819226783)) (node (lf 16443580645) (lf 1071971072536854608) (lf 16443580645) (lf 16443580645)) (lf 70926889394241)) (node (node (lf 99517413499043) (lf 9297969744653746339864) (lf 99517413499043) (lf 99517413499043)) (node (lf 1053962173398220938) (lf 900825490267832366) (lf 1053962173398220938) (lf 1053962173398220938)) (node (lf 16040943843) (lf 120955675049996) (lf 16040943843) (lf 16040943843)) (lf 3457327)) (node (node (lf 7449468967) (lf 900815593455075356) (lf 7449468967) (lf 7449468967)) (node (lf 6510272597) (lf 131955758268502) (lf 6510272597) (lf 6510272597)) (node (lf 111830139851395718072385586) (lf 13288128554) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3424615))))))
set_option maxRecDepth 524288 in
private def p28615 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3764097836306be03cc1438dfe9d430a1c7504fa986c60d7c7d450178f0608523bbc77710761e023f3c83d0fcd401e1cc839707260d841af90071c52389c7118e2b1c1e404436c858d1c42204440e87eb097e126421a8dd9021a12b422850158ca60fe27fbc80d107a3fda809c4290931404621486d9096e1262807c4b10775403625c838f024e10a424c846d08e21b7c805c63b0d8540261c580430a060ca2803c3611c4e1634406883d200b1f4c800500380623fd2800c4b307753ffe01880889ffb0eec7fdc2171ff31e1c3ec4ff78fa60eea7fac3611fb93fce329864f09393fc61b6836b1fdf194c32784929fdb092c30d852e810f021c3a18745107620f43ab873901e2002c0314feb844e06527f4c03100c51d7640e875c9fcf1b6424c4fe5807e01e2352c6a50d62187a7f1c055069a0d0a7f0c2050bb13cb60dd8f2c9fbf05b40f84fdd9faa02227edc697022a3f662c68f0101150c36186831304b53f5e112822300593f56780858c9fa706e40b84fd1895a38e2795c0311e553f3e290834b06853cae0e08f2a8f0f1fcc3c34eeb8fb61fb41d9835f089d3b5676a8fcf094e12b47754fcf9daa3b6c2508ee29dab12a425984af1da93f360cf8ef29f9700dc0468f010b15204e3f988129f930e2c049449b808a0caa24bc49b06e6125a7e3c37506f212527c2c5c90b860dfa7b1c0d107ed249e32782fd1ec51b9e32786e6924b087c13b82368527020c110829291cf04a41f348e5924a249c47286ef11cd249e37b86fd124d3d5e7c2891c91c7058477f48db91c6236c7ab890c9f8b0914120813e9f8712e42384fc181121d1441e873900c11f3e3e783689f7f02241d98fbd8e9a1eac3ed429385f60a4a440c64d0cc121be143810910dd215644088549e6719347994fbb905a1cea7c1cf8310f91996326827d0ac219927dcc64d0cc93e1e10281af0b9d21267c388489f6f20f44064f138c9a3c4a7dac2831e25221642a841111093eb62b18fac851b086c075828c9f67086c1464fb18f5a3ebe425884891c7236c4714fad8c9a0a0432f4fab90761d5c7d4c0a101e13e9e35f84709f4b03c478187429e67159c7994fa381aa3e861e783f89f3f1fbc41d87d08f6b1ed43db88469f3b02041e2807501391e3641a878c8f3b212c3ce42ff85fe08120d3c1a70a61068e17a81a29f3713b430f4f618c9a0a047b04f998c9a3d8279bc21b05d603ac322827101863cda0d1c1a304093e5e30a86c49f2b0c042e94f939212247438088de9edf18e47b74f7181023dc27c8c27b1f1f0bdc18a492192121bd44904f37826208f479b87669f1b044c6c84f8390ea1bec43f478f85fa3e0a399c7330f1d3e2e32786730dc5220605688809f13087c16382730c7a08da7c3c84b105d3e1648f86fd11bd3e0e04182210cfe0a6a7c0c08103e60204014801b0b3e3dfe0ca81ec9efb1ec4419c83510653dee31c86c48477087c11d45598ab23de61e285f69eef172c1044823810608844114f758ce61b0a7b9c21f04e608da7b8c5a303e53dbe2ce86c29edb1e2c41848db9eda243c37e88da9edb1bec38088e49ed718f436248d9850e23627b4c7330f69208e17982929003208c40048258c9a18dc13c865e8e6b1cd441285fe9ecf133c2984f658f5e1e2e421878a9ec719fc37347918e6a1e4411e47fb90961fea7b0c6310cbd3d7e32082389df7088477d4f5d8442193c33f861e846b087c11a4239843e08e27adc0810052006c0ca8193059e07ca492c923124a1bcc4714f598cde0a2e10d828a9df719fc77d4f578dfe248a4b7c5750b19082e33986e484130824127820a92d325bc2058968836705940d94753903a1d4a365c42f01f108ce10f82328d8f1b2c30186c69eab278c56382a515ad3d4e110867905313d461358265158d3d3e32980cd079e0fda7a6c64d0c66267a7a5c6130a193d2611082929e7f193479f4f478c761b22784c23d1e121eb257ec64d15f93d1632881ab09ae14ba7a1c6030c2a0f9a7a0c6b30e5a11ac79fc2810c6a198a5b7cbed18ae1bcc62c4b4f969e1bdc5b7480984fe0762398c73110113cf613d81d91e77093c18a4f3984fa199277cc0431df13cde41a87949e6b1934799c2810cc9076e0ed82510dd12016406883d10093cc632985c306fe0f54244867d07ee0944373477f90461dfa4d3c6d9097617541bc849283b7193c1fb86150dc507560ea824303b5267e1408662933b26744cf89a707fe26c2584c2830cc92bf61418662880310045878b1507fe2c12200cafd1612100457f4afd880a102c57e499d9336268c200899c93371014205899a9e5f18cc32e48ed912a14f44764f2d80723cae0448f2984261d1441e878283bf01fc0ef4f2790761dda792c7491e4720743f54f21806a06fc031477b8e621dea3b9c7f30ee53c7e218861e9e3b177c2bc85ae8ef320f43bc4f1b886a0dfa77fc0391dfe022603d80889e3306e478bc04d00c53c562bb81fd03bd3c4e31886609e23210c41347b990761ee2787c76d1e1b20f439c4f0b8aea162a784c84b0f213c1e3bb883b0e853c16072825a9e0720ec3ab4f0190261fcc3a54eff82ea3bf63a3876f905a1dba315c4450c561a6a77dc2fd0535062617e867f052d05f60be818900593be61c5832898a7314c29d8b249def069c2974ef5819a0fda779c4cb0a2d3bc60bd81850059) (q (ReplayFast.packedGroup 6 0x20d43c9477d8f561df23bac7ab0ee91d863d587608eab1eac3aa43cd907a0f323e2c83d0f891db641e876c8ec71fd43b148179086209a403c84310811fde42187f68f3f210c3cf476590961d923e4c81d0f911fbe40e88508fc720743f147e1905a201a3efc82d0fc11ef641687bc8f2f20ec3cb40179076005a3eec83b102d1f3641d87ee8bff20ac2ff47cb905217fa1e6c7dd07991f263ef83cc86d31f2c1b447c78f920da23e2c7c706d11e663e683688f2f1f141b4423d8f3208f23cac79704791e4e3ca823c8e5f1e4c11e40178e5e005a7e4c03f06513ed63268fb49f2302047e446658e3e19920d3c651034d3d8e1eb8f628417193c1054f678ca23d9a7a8c7131f211b2e04186ca84df09bc7a84b098c9a2c22797c64d1e5d3ce63268f38933f19344cf40fb810603ea07bc08301ed03f604180fc81ff020c07f46e38c9e1b8a14dc22105350a6611082988dd7193c37546e58c9e1b9207cc08301f1024e04080928cc71934331465f8c9a197a32ec64d0cb91ba632786e8815708940554237843e08da298c6510a6114d632885348a5b19442964ef78ca23bda297c6510a5d14ce328853282d7088c0b54ef58ca63bd21fac65307e90ff632983fc87ef194c1fb43fb8ca60fea308c6111fd93d362af8f4c8fe320743f84fa580f6040c0508fa501194186022838707ca417e285832c9dc30ea41bf481f885a3b823a8c82d0ea202da3f9c7f3103d417627784ff0c3d416e1c3835b0651416603d85751f95415e028805304b5415634384dd0b21414e1d58429097212520ccc03303311d063d587409e231954603474d8e9a1eac3ed83b48e8b1d1441e87390333038c0304191847a17fc7888792803f066400f8190a0a30f4421d4ee18856187a75fcebf07360e7477041cf839e096a827c73d00c11d7e3bd875e8f3708f43db879aa04f1ca4813872a8eb320f43ac504d807a07340cc504b87020c9a824c73919cf20f43a24ce599ca339c12d5047830e0752822c0331e2d410e0228328a08300c481c503f822604146ee4e79885211b26e3c40d08a5364e73c8dc7021a364a73cc109022a39e280ec67d0dcd3f6634b858c810f00c404347a98d8e1d5e0f98b72852f088417d829686c70f3c76041898c26160429885d881e706241ca8e1103120e6c1ca8e2f1c663f6409c8ddb020a0e541cd8e2f0272376c097836306c20d7c3ab8e2d0d2e1634079880a8eaf0e541cd8e2f0eae04e46ed812f06c20e3c09387a91f511d5e09c8ddb025e35f41b1835f01161d0c079c83b0eae40dc0794fd983120e741ca8e35073638bc1c98fd9021e35f480681131c593f660c483951c660e7471a839b1c5e0e4c1b0835f1fb235f48068e2d0d2e4072806d01120193f661b183611fb23f6c7164fd987260d8c1b090111fb238da3ffc8350ffd40f608781131b793f663478fd8a0770f3c30f47a98d0e1ea42c6503983823c5a413c8270bfd3aa673b82871d511da63fa8768a06f0a1c700503587c2113a819c44f1d5f1f9c3e9480d901a20f43e941898312383a750c74d0f561f6c8004981870e26020c4ceaf03123a82818c0b7205b1ce43a7c83d0e9d1cee416873b1f85399e1c083551f55062673380990311019e07181c10066019c10b873b105a1e120c4c1891cce3abc713868f205a1304715502d9af61a3c087902d1af60e0c1c983631c5617941e4809b06aa022c68e8e250e8a00c40e0883d0e72038c033502d9c460e7c7144981930211aa7d1c3e507c63b024c0c3e507c63e824bbc6531f4506267578e670312389a330c5e307910fe6249865301aa0fe20c4c687096a0e0c214846b08e20f941f18143096a0e0c343842908e2047434783931fe6125424c83f9048a093412880cd046e06244c08661062a40b44bb809b01c6356a4c0c393096a10a424c898105460ab4816870b174540be416875093030e4c25a8429092a3fcc343838308d60f3c1fc80cd08e2026c0a8897701c634724bbc977054e2602816c2a3055a2e7c4ba84111749406e0e0900781c63f0e0198066852b088414a4fab8bda0f22733ce1f1d5e3a841cb8e671d5e1a1c1c781271c463ea62148fc29f433b041bf4ed18ca63e82760c5810afe187a733ceaf1cce3a8671386971c41399e75783871cce387c1b183971b663b3c3478ed3098a3b042178fab1cd2022c3a1883b0eae0d8c1af80a11d4203d2760c68706c60d7c238846b020204741ee808b1d8239a2733c68706c60d7c21484b908e211ac080811d07ba3ea46d78ed11ccd3ea6214839306c60e647138d7b1c523764347808b1c561d0c7f3883b025e3ea2768c08b1d8300dc05087430e8e20ec41687570ea203d415380bc9d7f3acc760839f1d753ace1cc83971da13abe8038ebf1d663abc80d80991b553afe81680991d7d3c36786880ca05b401c70f4fe7897e3f9a801c6e109313afe8038ebf0136400a815c5e520531b642ea50278c621b22801ce271af6400c68e4ebf9b5e043c75f50258cf20a527d4c7571f511e9e41e87a6a0472b8414f8ad2a0431294228501f84f60c5280ec58d10221fae40e87eb07c2114a80dc0371fe93eae6d981091cd13afe1b183611d7e3f646d747a986c60d7c7d5880a856b204415a881d0f5140663d5874ca00f0d848038e271c1e1634405883b0eae0e5c71181391bb204141cb8e230272) (ReplayFast.packedGroup 6 0x1f1223ac07f224d11be237836d08e946c625683b283af09fc0eb4fd59faa0232365c11d0d9546be21a81390929034e21080d2a35b0f8484551ab8aea078a869c3b321a61f4a199c04d066516d62b3899e8b5b16b41b785b4a35310d407d51a78cea19dc1bf51a585e21b428d1c5391055468600c8025032d467e0fe81e09e2b0d4c02a8f14a33b0e1c1bf519b871e049c23651999e9a3cfc19551978e561ca4318899ea27f00e4272913ea32b19c47d951938cd21b428c8c2e7061130462e286e8981b0b941844c099f0a1b9257bc3811f912bd66048afb15ee14e457a4c09981a14fc29e8c08981b304429d8c0c9f3f0e5c1d88f9f08f9463e3ea83b4a31b15e42d8518b8ce61b9a8c4c3a1069e0c94193854700320d0a8c3c5e9230b0e141e45021883e40828c1c42907560dfa82dc04520b5460601c8088a2ff0d842c5517d87320ed28bdcfe7228a212a8bcc68708d545de3cb880b0b1945d61ba8fc709260c0c372517382c606840ef50f1a1e203e28b8c11d085e11b28b7c37908d945b625b80f0a2d740647755169a2960eca8b3c68708e145967dd8198a2c701340cc40f1875603c28b0c77919ce01ec2ba87c501160224076800503c5457e791844c8ad319342b450d7886a435a7f5c6b3098a11c41bc85aa81773fac05d515599ce45543e983b2a2bb11ac8adc57d0af60f948acc3e30c3d455602687430e8e1ee47dd9154a2af038c05b515580c2101c19951538f2e1f428a8c57509ca162c8a387758eea20528a7c7d10761453601a90ed1096452e3a087daa2931acc235505b8a12416a8a3c16102e945163de87d4a28715d42c5880d1095450640987d9076944fe2c58f0101113ef64258fbd011144f621087c4a2770ed47e587d2a273134c267802d068a0d0c1d38f62a26f0e9c1a151358af21752899c17522630034031512f86964022896c35b1df144ae2198431222544a6409879890731e6c41c41a9835205aa3e3c7bd0f8d449e2ba87c4a1cb0d64872512587523e82891c57503bd43be07e90ef01f1448613286588017002c05b511f88e211b431d86750c3d002e0058060a23b19fc17e86e4a237201c34c47bf8fc61efa88cc3cf07cd445e7a18582a22b10e421b9112a09f02dc3a9904ea22713cc282861ea2233edc0e7510f8a060652886c3ed17fd442e0d584d702d5073e2b8858a838f071c0e751098c721432883c39f0f2d4416015809f032a089c05a510387ae4052880c00b016d41de1cd83ed20ed43fe214846aa1fb1e2411650fb82ca096a7f3c39d1fcd43e686d837ea1ef00940ca50f580b2096a879c5792113020c84450f188e603f4877c2fb103943b60df8f169e2b0ea478a50eb894a1132874c39103d2010404950e78af23b82864c637219143961c484fb1f91438e1f690dca1c319e414b47e987da422c3f490dca1bf131423850dd873a144c19850db8afa15ec30f50d98c8208ea86bc13901f143561828216a1a7339c81247e98f7a1fa2868c3ed0665433e03d85771ffe1f3e80c87cea19b094410550cb87120dfa863c389218d3f362bc83a90bb63f32864c2791101431e2849042a18b09e411b50c3838242847ff50c1886e187a85fc38d0b5642f635c881f06fd412682490408e8b013401881110e8941268248ffea177339c7ff50b98b7e206440d87790f7a20a485bc00d066942d61c690b38d6616aa858c389069a14247e450af807205840468f079e0e20a2856c1b901c60192855c743011942a602285090659429e396872b0ce61baa852c2fd0cfe1baa7cdc4f91f35428e267852e8f2b20043ca50a18e8e427e7dd9006a13b1a1c229509b879e0fda3a2c745011942662bc85db0b5d249632189249e0b039c782508b883e422a84bd019011942561c485050b6618ec19650938c761b1239bc7b90e6d03c636c849281a7028408380f0819f033c069802ca1231a342c8508f82c2077a846c521067d422e250844ea1130eac78d4017802e1cdc03140dd81ba017a843c327210b18fc2865083807605e405e908189ba0f74196507f80aa00b283ec379107941ee346858ca0f33d3c1a050778e6e1ee4199500d8756403283ac1df0efa1f3a427c6d30f56213a839c3790b9d13c60b384f0902f205c3fe50718a3e0d0a831c26920c541be3d88308a0db0c243cf87aea0d70594016506986ce1142833c4f70a16187a832c4351079418e78483088bff3da42ff502b8db21ca2812c111011540463c9884ea00710847f6c0a101e93f9e28983349f9f00c40464fcd8a42174a28ec3a9068113c6278851d09b53f2e6738fa5806e02227a0c67f05fa0a52798c4b908520eac24c4f158a420d0a779c04503253afe1c38fc89d670e347a049a78b923cc20c4c60b0311266e03d8fca90a300dc7d2484b872a0ed2421c3ab134d21061d5902a907b0eac7f3483b8756400a41ac6491f99076e32781da905b10444cd41dd80fe07720f1c07f03c520ae3248ef28a33192428c451b8c92146a28bc6490a2d078603f81e0905301fc78a46598c8a1962369c6470da51b4632386d0851f086c14740ef80fa03ba07ac07d01e90cc618b8330866b0c5c19a48278a72304a078c07d01e108b610c822c86670c5c199408b80f6022a046c07b0119207611090248feb3afc1ca8eb28f970ea47e747b7875640423d2c7b70f491eae41a87ca8f27))) (q (q (ReplayFast.packedGroup 6 0x233c16480b310ed244611890c925062452475c231053a244446e81511046056c0ab887711aa241442f82a5119e43244754911853a3d944678f73122222627b2c29f24e92446040829d03e6244c2d189170546235492a88ff841e230a118c6ed11fe08c446a88b7057b1e3c48c81e1122e02040f981f1053a0ae415e816d11ba233c173825f0c5a3d92118c23111ba23fc04088b7062207ca133c267113116d631a85b4846308c445b48eb88222452133cf9d11d508c617088ff0dda020448981f303e20a7411887b10612097c1338f688463020447f81f102da07cc14e86ed0f1a20cc118891504d649f446782cf0306245c44c8623041e1964461853d0412171c4884231810223fc0f8816d03e60a7438a8917046222640c192708463020447f81f103e600a400d81b5032a083c11888c324b2178410452819fbe08b2938c8cf04be18b411648ff91fe244a7b4c8990306233a47fc6ed0bba08244618f69122a49c447f88d525022374941c15b02ae2414208885ea5030ba42c287b5122e168c45b47b584d6188c151866f06121ed434c48ff922a020c3c788231e920a647a9872704a218540ac84bf10be0fdc20488fea4e3177410488c30bce17ac2c286ed053a1ad490f891711ba188c13582e306121ebc40386990cde19a446a878f12313da62ee8209118602042f5809d0bce1614376837d06e21c7c38e870b0e2a237448c89170b660b8c3349271053a4a0431086370d32233c423825f1ed20c22940c99f041e2262938c0810052006c0f6927124b2267c0ca5271920a00a400d863724e2065293fc0831e920a6412086030cc53cd62b18f34a4fb189c116527b84e649e631e8234a4ef1c5c13e8f12a4eb0ab446a81e1122d49ce3ce8fb2a4e323ac03b885f0822103448a8f3f11f149be094925ea4db18c432e525581064952935c6f30da719a436952698c4e3d961168f6506110be617c85d4a4cf3d0c8f052658052006c8648f350329078604182c11ea507767938f0303c207741b3801301e9498e34d9261900e20c277ecefd02ed497e35b8470a4bb19c436949219242247223cc67108f21b4a435c8c102a221aa92dc63724b309e43314f738102060c0f6490f8c863dca225c8fd121e112c47b525786f60dc4261846ca4ab0be47a452538d7e16c27d3c1291f4d23f69298447089223f2929c871088a21fa928c0d706723b427c7c7051e251c3e13e870f1f1d493e31a8afca49b1b7409e84988ebf09441fb413588420a1c09a875f233d492e3e9884aa4933fe410a5247895a434a922c21304ce0852921c12b2465490608a808aa47f0584414523d806248ee0448ce70fa645f235ec6bd0c3d48d621483a3246948e60dc8216a46f40943a38fbb203547de02491f6810f01ec0435235896a1262919c04103ca024a8cfc577233d48c68a583ba90430134912884a83bf15dc0b085bf1042077a917ceaf08a12576071895ca45b19542578c06a1db00d487648218efa2082915c3a106a201541a15229899e14b2913c065205a02d2912d14b00c53c5e0268f170e6e3f9a911cf29011504d6143810d01e90296052813501f108ce13a8232a443070c0b2818e8a0f141c27a861e8773128c1dc521f862217d290ec03f0655486e34b85711fa9486610d82eb0f3514662658518a42f0b2c363521587320eda909c15321d1410e1c09042a13315e41c69183203a0dfa3aec4fd072207a484c436980fa15d414383690f321d743bd80f5002646aa908c575076e20342c5520f86b23f22906c38106920c928b9d17310550cd60268334a41713cc2829209903e11aa903c0d507ed481627e85aca12f0e041a483268fdb114484b87eca4070e1425d85eb0791480631d83e6a29310a425b9148a3ff0d2c82150f580ae43d28fec38b064d47ee21483a7092547e6021832ca3ef012c3c84b5d96d6103c5ae51f5811e07ca846c3a9211947ce0669014a2d345a403051f1803243da7e0c0311f8147be1c3832ca3db00ac0ca51eb8aca07528f4c38723cf00fc196473b8e761d1a8f2c10f0119478e1c38324a3c3118c31d86c0a3bb0e3c0958092a26f405489b83f696870fdc4164b41a0ce27de022832c93e72d045a189f3053e27da5a1cb4105420a945a151d1814200dc8e880f496a7148410285d2968327d45a082ab168d2d16110821f23b91ece09482da8eff1dfc5a98b45053e2d323bfc77f168e0a9c5a1477f85460ab45a040cb8efe1eca064c0cb019200b28efc1290d6e11ba8eec12906221adc16c51db83762c6a8ecc1bb045605e28ebc5dd231913b6276881ea3ab034401651d38a4e0d1a8e8c75d0e9202325fdc6510c9e17624ccc64304712656403884c9327264c5fd8995080a26625fdc409080e301a4c9cbfb132610446004a2594ca28541538a24a39f129c1dcc397077135060e081bb1a8147361bc836d0bba16aa890c62722411cce399884694cf14f453351cb8f3a20fa8e4c6510c9e173a8e3c4a71c89308e02b8342983f016c7eb4c1b8aa6198a4cec9d913960a9c4e6482d933a20b460d84070806308a60dcc1f081a30ba416c40f105a102460d51c5a0ae01e28e1c1cd0139470657c8c0b0a7e304a8dfc3a50bca0f228dec3e1237146ee2b883990f2d454e8a983b6a37304448128f25089d46de3e983b4a36b113c8d9cf230fae0eda893c41f072e) (ReplayFast.packedGroup 6 0x45561ca9154a6670de423953318732391a73cc4b51cf14cbe1a98340a65b1afc1c685b2a6570fc424a532985ee1752993c1bf228d4c9678988810c6a11ca077c2872356004c07752bf8c02182c32792be9cdf04540848e6e933f429c8cb899f0c061baa991c43b06fd4c8629886130dcd0b5e34382d6a63f1a3c96152bda57a1fcc3ec917ca63b1bbc23e47cf8ae21f3a98dc68d25854aee95d874aa6333c8c229434580aa0d12635cc6b18d2096a98bc4c3070611c298ac5710b114c4e0878e10a623193c2e8530f883e1132986c1031bb5148e291917c85ab087c11082d4a6170d9c22653098d1e3f72983c3610b194c16326864f0e554c0e1b58494a437045490d50ab850e04240ee90aaa603090c07452ff870613048df4123885e048c2384fab870613047d550ff870612d487f473b83721cec8c040bb8026057c05d50138972404a97ec11d25452076188811b02b90aee17982bb10394bee088868d1fa94be6165815ca5ef0e6c9454f1783823c5a97ac74b0fe64a7a117c22f04b5298629f8a60a57b0e6495e52f3825211ba978c39f25154bbe0718107016d4bb625c842910754bae143919ea57b15c42df514f895a4af41cc914e90ef473c8a28876876320341d852e98ca6193c24b52e78d2e164283ac1fd0aee058483a52e58a261502228c697021a1142971c70904154b863ea91ce88f711ec60b52df901a164296ec2f5062920de4148777106d4b6e2b8839d0f2d4b6600691aaa5af0bdc37452d58d020a62969c52b068d4b468988170a59f08ac0b852cd8012175a965c16709b5441e03f9106a593143c1a152bd80fa4af2963c4ad07750ad618382b4a58b1a5c961c5710b1920de0fe82149003200441b419184020642960c07d25194afe3648724a57b10848dd52bb9026164295cc21f0446065295bc56f0b194046289929e9ff30ed47fc82128da3404436852b58392070c12d52b387ba104a94fc577253d4ac6015818ea55f01cc4d252ad90263c2a955cf630059163e2ba91470eea163a3eec7dd0b7945de2b89176856b1a3c15a858ca54f4a9c2c852a9802602f2291d1bb0fa106ce29181b280231dbc0088174a54f085c7db8782a54b1e7c39752a3885e03ea945c07d25154a8688f837ea53f07f42df5259871e496294ec03d03e14a6e10f8223032d4a66210810b08a14a5e1b683790b614a561cc83951ab135b625184b11ad94a4e3288346a5230e342d5837908d54a3e1ce8332a51b0e5c945c4250f2d441e20f8577220d4a260268fe6a50f089411080fca50b1d3404450c188724302941c36d06f216ca93ec7d3077149ee31e8236a4eb1df43ed5271845e007a11ac641046949ae32980d504b515a63288568a3b30e3435f81291f5144e601d91d88c1b183489c485f9f16217a3dac6fd0f69474608191d09fd70e347f54fdb80f63f6a7e9c0351fa522de13288b68897040422552659e5e4992926c4bf249946261c09188879b0c641e647c986321f22421c5e51085488601e922085cf0b9c935525d85da4972901c3a32405474e1d491d2983718d460d51df898a477a8cac2ed2329419609c9064a007041c80148358a7620d2921c38f24850b16162890ea3fb0b1c93d51f9808647f24ccc38b23f109de13b8998a4d3033476844f18afe13c27b1c6531ec5494e1c69252a4b310bc770421d843608740f15255885e04742384f959f2a173a2a5c4cf0a963bda8e1c429097211b28d9c50309353e460218f90a3270d2c77c516b869a3f2257bc35715ed3f4e10e82191fa545962169112866b0e5419a50d182360a4409b80f6a15304e421a811b01f10a0e1418880a0df0e841a0445988b20dfa39ac735107e1a6a330c3a50cc13bae0f485b28eab3bac3a08755001541ae003800f00c5245e01a89169f3b00d40dc88209f0f18d432e4f73801a05d27b6c3e308ae3e827b4c4dd20853d9626e81ce9eb70d542819042932b0c5c20f839b0f2d246626e8324922f06fc8a849159f761f548d84913a12616aa488c04d10ed24168b2874691ff0e241aa84fb0651113e2278397236523e61dd914b200d23b6256902502220f848b548eb871242a246ec03f069a0c9a46acf0f02e1233e0568fc291870f3c1fa45d7883e441a2e8c5d706ea174245bd27d1eda4482049c3910125226602c906a90ef0e6c868485f8dd2249c17b82da88f319bc34d42bd85da11e2133c37d06ee3e1c10442319e02022a0f0c8b711d621dc46e885f122a09ac0f089170dfa099c15e88d505c241bc475887711ba217c48a81e1122e1bf4118808104ce07c415e88d505c22264461820902da188c135878d106649f432c8913119e14dc2e381830bee0f14476489982da09ac1078899030649a4467426790be245443b88dd03c2245c37e862311d60df41b885850b5623e4461820f04cd23e61048f770b6e246417386692326265434c41e18102078447c81f083c3078447cc5a312250786489823110ee237442f891511f2060c475826b02da233c93e878b0f5e078446a82e101020c243808905078e470c2fb48f98102244c2d18f5b03e1217e43b88dd0462432446780810052006c4898f35032a07c447f865d161218d442f80b111f123fe44c85db041223fa43bc23106fa0dc4040802900362444941891524ee09f479c88810c6a21dc0f981ed0b56158c0ca487791f2)) (q (ReplayFast.packedGroup 6 0x3b049d9541d896a506e1d183c88d43028408280b681fb0f4c1e880fc8d3b1d1c7dd902f001517e634e85f90d41506610f827504b5505e1758f589efb3df48904ab185c60b8455853e58dee2c9262dc4771da92dbe9f28b6f18b62fc29ecc03f27b1005e18b804d002d505609390e89e3300d478c53b587124ed2a09c03f069a015403c4d4f9a9e50260dc93fb838237d26a7cd4f037634e29f2c6cd27c94f8e37b93e2a1bf0e3486f5395808a4e529b6c2a726d94bde1348c0c838b0c5c97b41b3838a06ca92cc08324b11ed617087b4a77b12e4a04539989ea4fea9b9c27d27794bb60229372a20701149cc448785da121a7b6c13d25d90346068910299fb4e3c67e4b5387522d4a230c4611ed93ace9828eb2a44f00cc913400b8066002a882c01d2209447e1bc911ea82319ec1bf5035895a40d2a07c63f07cd50368aa8fcea8173d0424b518f809a0e540cc8fbb231d5026214919aa80f129c70a50738db203c41d59072a5b70c5c96d540599ce1f4c9635033876e0f74819540388864b0a83cc34d00aa07342818fe522d648741b59078a67b06ec42584e5267a4b92a00c35920114ffe2ee85aea15b00d485653fd80864e4a9fdc1670a4e4eda9fcc03125094fde3e58019272545a61ca91688eab00cc25680e30ea944a62b89129039d4fd630c850ca7e707a42d753f19f2a08129f7c5cf1f2a4072787c4c7237d0dd61ba85aa80cb019478793268c0b186430283e6a7b70d543305289a7b64a222cec59d22114fb619f93eb9846426a9f4c24104094f9e32a8c12a68712849a145bf8a2615c41ce85be8603172c18086e4a7cb2dbc9f28c5b8dee316a9f2c6ef17dd316e37e8c5aa7c71bbc37a8be6a7c3093430e83f6a7bf09ec96e53dd809a24449edc7c30e8206629ecd16b069a015430693c2a7af00dc7df50df8d66437a227c4a3083e113a9eac4dd13314f4e4cc8f910b4e11ca9e8c03f1f920c9c31f84d10a194f3e1d585d90ba61b642fb538b8b5e4e2c2d553cd83d647729e5c12503d63e423aac3e10ea94f2600c805921460ca29e3c1390d9540ae25f902a9f473e8c9d953c5897646fa9e1d16b210a23729e0c3992361047e08f9232a2930e348a444d78356135c29853bf8c6a44629dec71f0aae197a9ddc5571e5d4ee62848af69b1736b40838d8aa76f15ec26d530184aa4c029dad11322d525de21480f112ee1eda9d9c387230543de01e90f700f1121e338828a8903121c240837e9de7142477951d7871a1acc8eb53b1821602323e2c10901191df61eb80d101551d8631a888081eb1d843be80f483c701fc3ac877903c61f128b0c0371fa9001e6738089000e45829d7c039227e0d8494253ad824a43a29d5d17d0fa64a143bc93a9800a20a29c8c435044208949c853a7875640a29d2c6bf25e54e8e08e9286a74315e41c69182a72b092c11f81d927314e3e9c78cbd272a317c872809518e64e8c9d08c90a747431c03a9398a74332dc125823f02da00e40dd81d31f7a328c83f834d11294e561258249049a01749d08c7326f24ddc02d8c91192e08149ca81b9006a1ce439f8fbb0eda1e1c3ea82130776451c03784dd0af20ea477c833b0ba617742598cc4a74301749cfc3af273b021404e539387124e4a9cdc0371f794e66111821f0a1206529cbc3e713314e5662f838904960934023805b1e4232dc9c9c4fb06960ca29c8c13901fd4e3e01f8043271b0ebc04e538b8d6a07b29c4c16103724e1e41481fd0eee084a9c2c0e30e754e0e4258ca280df33040fe8c9680db01bc036802ca7030e2427d85aaa09b079c27e904ca6ff14240f6537d85562b12410c033038220825d1c2ad05462e8a9bbc04303d24dda9bdc36708a54de604080431fad05de01d8176a6ef088c10f8509032d4dd615491aaa6e7088c10f910ea16f0e241a590b6a6e30e34873507f8446089483f536f82424a1a50fca33054e287a9b6c62d08f1024e0f58092a50f10bc94351bb8442087c8dd936d17a60a7c5d9536d8442087c15182ad173d46ee110821f17522efc1538be69e033c040e7400f837e3f0a004c009001e46ea9b5c4dd07ba0caa9b4c34b26c94d9e26a852e89370f9c24d53658a064d8a853c241214d13e640987d923611156792845489db13e427647ef86e611ca381c7030fde1f5a93ed12724f94d8e022838706514d86026917981c63f022c4c38720c201148f784dd09ee162440f9178a6bf0d6c8634123871a048a8b2c42b22c94d76026935aa69f4d3c488535b8332452c8be50b789f60c923e3c317083e1f1c488481b8d1a4c523dec571073a16fc40c881b0ef21ef485b9122a6b3436c99653578eea162a3b8c111204a1dc43a45355807e3f5a9a9c03901194d4632a8c40987f12cc61f534f8f7a4b829a6c03724754d2e1cc934980724a129a3c38708e14d1630a86c2a6870fb461640cd819a0fea0bbc22b02ed3bf6087822b1dfa02329a0c80d039d4cfe2a0933d8fc21f523b8cf2323591d4e3a987709a13040c7314d079a0e342412d4f978c0e3e5a99dc0ff01f2046c14a41238d7e048a51bca37147e101451c53398d6e048a99bc57113351af635586bca0df2d3c5b54d6d9826303c29e8af89ad7043c0818d2e86a301541a8906e9ac735b46b184ab1ad5078e1af836101eb03d400981e2a66b05843e9876d02e130c625486cf1861) (ReplayFast.packedGroup 6 0x88410f849105424df2248c221043e277c14f89e0888b33f430b8609020212447088ab90d92049c222449182020494222d16118fd03fe315830501e2088410f868710b6384416c80ff0c1218745a2812511ce33cc63f83e10ee22bfc25f8cf481ff18ac003818f0be233f42dd86170492001c078849f060a1a1c39386eb0442087c42d8e1105b2182430e88e710b638441828221043e1a1c16c849f0e4e040411284010912124407f8ccd01422d140928cf318fe111401b9025160a1d1c20887508b77001c67f80f10e16153438883050442087c343885b1c220b642b88b45024a33cc63f843f088a01ec812889716022c1c3a185bb0f2d1c461828221043e1a1c42d8e1105b2182430e88e68c57001c0c785f101e22b6c31585610e3e2b92315c53713c638440038cff0dda182430e8221043e0c445638ad711262bb43379121105e20c4403936d087a2c2c578871115d218ac1f38ae696173ebc3ce91a5090e497410891070f01278e7088311163a38443768221043e2a945638ad715de2bb435b82d30e0e448467989e315e220bc083867105da49ca56dc0f115b62c2c58ec71f0e2a2bba585c0f1031e001c2f88adb053a14dc30b86090442087c15e8f5515de2bb438c86c915d211a42058ae6857b1bb4110821f0e261c6c3908b2f15c22b4c5958b17054a44844f8882f028a3ebc15e8a7e95b72b2c38f87210442087c56d8ac515922b4415489df0822053c4ac4adb854e0ac456c8adf13c2053c208895a9597088410f8ac7054e2b5a0c7c00719fe03c42f38cf9031e338255cc221043e408c42dc221043e0a8c1568ac4831f001c2f386110c12092c124823f03fa081c54f8abb0b3e2ae429c8663157d03c600386170496092411f86e50be616149c78cff1a06081c67081fd031e2a7c66b81e7062a03c4708418f800e092c12481fd247e081c54f8ac31e4e168c3c08ac10de60842003c0070bbe1614a2f4007800e32f2078c3071565001e8048cb710b603c48048007047e092c0ec8223043e2b2c0209225031e137404781e518be4de402381c1043e2c2c39c8adb1f6e3c2c66e4b0b8066018a56dc7390e7e3edc3c38591042e0ab415789de959708fc12581d90c361824110821f18d6143477c9379008e317c5858cd709ca3c845548acb15b61ce439f808f1f6e1e1c4f48591042e0a94343830505b23842585d379133249440238c6b0c1208fc331939719222c2c58e8f21080a48c2474c2ad0dfa387242dc099000d03c604a8007a01218241258249047e088c30e824d044a51748bf8c73195232dc9c785850bee4e6c65183a900aa001c1b08397227e32c464886d9097e00f4331907f289a512c10285d901e220f4a1988e911ea10440a3885a800f4e6c6518055271e4d540418c971916001c8db517f98e651748bf945fa71e32a28bfd45d1952402411f824b03b2317c7ff80310e964a149cb881322fd517604d85df201232f411f824b03b24e5c62f8c731ffe1d2c4098f0b192d4e5e26e8cb709ca4e5c648545b872e4a129cbc04525714e0e304861d272d31aea04824b049208fc1268c6b03763192912c041257140262f19383013a516c62f85e1049609346629379008e016c1a59009192240040dc80352449516e2f18ca8a8b34bb46485383812a3c542f18ca918e63e9467387d32705515e17780c30f2143e628290f8a8ab310c3778c4497a32f440758a98a8a70bdc3735451948a295c2228a6ea89f19f478f460f8c1e0f9a6c5c03d1b1551361be802ca8970dec0164e7b885e10ac0554d8b8386362a6cace7b0222366432a8d949b93041c0818dc8a8930e24196428d85d60a3223cc2a908f1314ea248c5314c55126a2489e90a7227aaa24c53d0a7e297a53ac6fb0de229d24f2c9e5147d511e29b853115e92126424925c904f209c6055445872216aa3f7c36b0fdd510e1b8837b08d951061548f8c9cf739ec32a8e7ca87f0dac1b684989b27364c70a4a779c3a38542558e1094bb1bd453b4a5b94b2296c3778a5ca5a701641d492d2a87b1ffc28b4f8d8df638726c5c165032534267c68d8b022234226c5cf8d1b154cce1b79332a8770dac1a15439868a0d041d48f44981f1934327872294cf29b453389ec93cb279429e8a3a904f209c6074f8d821e04147c64c5394d214ec4f74a2d944628a437a8a2c96372c6c6298c50a86f2be429d8c0ea86b0bcc14a5433866e40528d2c6710f3a3ebc24381fd23494bbe01983e125dd2bee32a8afaa863166c36353418b96081a2c0c58106fd3efe01c8fbea53312ec7334dc78842371c94c4b8da68245f25c2c65d1e5e18c42d54b7f96fe2e1437c8b8ca85f19ec371542d87da12a420953fb8bbe46128b7c36f22dd4c9e13e9324a647189c890911ba23620c2968c0350f061e143b68fbb25a105e601a805e82e705e400281729acb35949fd8d3e9acb06ec0dc8d649e97180c7a54be797660a7c5f34ead8c32184c21d4c4d806a4c9a590d31910211f1e1cd87c689b305ac30c861309b24c8a58dcc4d163614e45904c4d8a7e14f4626433d9ec600b419e80d707f53a1670e8e85050e3ab2a15c0f510291dd68a387751e1543e689590f8a853043414389e08b27164c1bf5427827604f495a54258af20eac86554238baa173c0d78530a8430e2446e541f8456387290ad341242945a60269168a767)))) (q (q (q (ReplayFast.packedGroup 6 0x1c1068ca300de001c660851315762cdc0dd8c91031e13742cf8cbd0b7e444440c421f8446088429b818504960924003820d01da185c304823f04de32f462f85eb03821b9432f8cc500de2b0c10f8abf07821bd455b426f844214dc0c2800704de330462f939718e63c047ff426f8442001c0c2824b04920834076824d00de4de402d834918be070455a4223830a092400380ed0c2e18442a7854d0a8e17b42f486e5198a32f457b8c5f1df233042b88c7300623ffc7ee874b0f0e51640dc92390de61bf4596422181da08842f68cb6844303b41e2822101da001c62f8223060a01bc04c821518e642ec3c14223998a001c07682490c2e1b94125820d00de0f1c5bf4221813603b210fcb8916662e2c2cf8539170d06160c28007047e092c0ec81d30492083410f8187000e089403788a900d205f210fc0ed030a08fc1258af703b1061600381b501da185c304824b049208fc126855b0ac617b42f486e504de07340c28d071a1631b410f83150d8633a4183868f078e2fd49f18bf2843f087c1478c86843f01040f2929a830b001c07682210ab6158c2b285ed0bd209bc10f818507420d0c8d081cd0492185c37281b5047e317c1e382bd062a088a15ec1e518e60a3e0378f291ffd088e6628cbd0c2e18243618c9d060e1a3c8dd8bf50dea2fca0c2c0ed0bd2001c2ad85630bda09bc0e68cbd078e15c41258249041a093402d86170dca01bc0da82130f06339c7db858d0132088c0c2828f057a232c7eb42bd8dde1bc45c9428f99123ffc63742238446087c0cb8b3b167e00bc3778089191109be125823f01360742110c5510c21084603a81d881db32a412580ed047e001c9c785850be2156c2b2821103a2182430e936509350846304861d1d7e0f9c90e40ed800e32a40768cc122fa1f4c67380951f4a31ca0c7c03d257103b60038ca901da317c66081b9271e48f48be87d31f6e073c26e8c73244a32420a7c4cb01ff1ff43fb84ea81e3137488840ed81e2001c30b8609043e03fc9c785850be214dc076818f053a08440b6822103ea049c3648ab904de2b2c38f8721029e08ac5688ac908222562137cab9163a0af457742218442087c5518aa1053e0a9c5528b1d057908461478101271e15c413782d704224bb463c4211853a161430b8609024e1b2455c82110f063edc7ec858b19b21374912426fa71e022c3a588130f0e163442d8216831f09bc0c7828f05af07f49768cd2851f4bb466d418f84de0a3c1888125031e4e3c2c28221043e05b417382d7190d0b9e0fe816d024a4e3c2c28221043e31ec16bc1f1006e0b5c7ee428f99d207f466e426f84de0a3c9768cd4851f09bc376824b04920c441038221043e2acc54f8ab1155e097c169830915821ec4316878d045909be9c78585049609240b68c9d024a081c0f88a9e831f09bc9c740ed8a6e4e3c003818f01da09be2ba857119c5063e110821f09223d5438f82bd031e0a9c15489de831f088410f8ac505622782076c5370dda088410f80ed031e2b5c56289e10e261c7c38d872115c62b7c5708ad90cd2189c890844924c5063e0768537271e1bb4003826f0b7611040c782e705d20bac17682110f063edc3ac87790b1a0a3c576871316590a3e3379121116e20c48478807051e034c9b644418dda1a1c38d87070e2a1634449889115e22bb4405919522424a3442442e781da001c13785bb0a6e4e3c2c286ed0442087c0c782e704ca448445b882f10621e2c2208aa515de0b6422244418dda001c188871319d2110459784451559110624391a5247e1ddc10842e78dda001c57688a305ce2cac1888713107e19bc6748b2d1f5e46947d986d304224bc43c0418f8dda1c7c385871d15e22ba4220818f107d16ee29b86ed0f421e94419884722421104173caed0e360b9a220c6ed0e3e1c7458e8ae9095a4db2173c6ed15da27bc595872126da112458a426f8dda087c56389df06221c4c38f871b0e4233a456a8ad115a62b242dd867105da188c224828b23961a6a076c6ed000e088410f830501da2b14170844115a60b643378ce90b760a2c3cf884d0f5e0c241378ad10e161c7456a8ac9094e0b9a2ddc24b0492087c0fe8207155d110617086ed0e321c1c38a8ac915aa2b4413583090f5a063e7d784a724b903b61828537271e1bb412f818f05c20c243d887ad0f5e1e34419879d1f5e201c89080ed0d0e1c1c38a858d1142228c596880b232a4a3492e40eda71e1bb4003824b049208fc1268221043e0b646748399088233949b69287114a229c4f88ccb01da45da220c585088219bc2228fb3020e276a220c8a5114e27c459591770e3a110458b44458c5a08b40b681ee831f0c1429b80070496092411f824d0442087c55189e1031e2b8416c85bb19d233941cc84448b770c141108537031e2b8412f938f0b0a1bb42628ad90b761c2c57184a705ce3ec48c845bb898a088410f82d90dda185c1248adf0e4e22dc375816d1f520e3c0fa44458442223444784490886454a0c7c25f0dda1c1c38a871081ff03c437680070442087c67f818f19fa17c42b885370c560c1407f8445092238445a282d919e61c1c38a858d101616ec12f85d70e232b8c56f8f7d2321175e12f82e106121ec43d688331f5e448445088a3165a175c92e45bb8442087c444888b158a2b4456a85d704d646447d8925c8923) (ReplayFast.packedGroup 6 0x1e2e3c587951502273405689488f2b067c32485b70ffa2f545d2898f16fa20d410c80c30f291ff63fe8b9f082225d23fec19f0c9216dc10c87fd018610445e58b7b106a1e5617787948ffb067c32485b7131625c441a82ef1f0a200c244879b018e261a3c5c95b15b2104456f450185ee1c4c1618f5102a23e040ab81491e820c04372895f0b6e1b9c8d48477062a09740ad870f060a1e2c4ac85010b46167c7c28489033e1ff4175821b0c9225ec4d580c3047a1da409880eb1496101c5294501860a1c4c17b82c30e1e3d440a8815b02ae0c5412e83010dca1b9c23b8f8102923d048d485b70f1625644af800703e607bc04c900d0bee485c2788f8502da067c175821b0c9211dc3278489289e1ff4310850112f626ac06187910f1208b40568a24935726ec49c89ab137227a637d82b11c3925ee4bd89b785d6086c32480c3047a1da409880eb12cb28442038a128ffb067c32488351006486406180c70ffa25e24afc0910b4a07ca3fec8350ffa1fdc265853b02de18bc275495992b2257c4b28539136e24ac20889e6936f0a940758e1d1cca085c2ed85e30f061e1c70c8e111f6e1f641dd83b50df64c1a4acc9df12b22b444db8aae92bf26744af896593de02b44b2495f929e279c4af8ab7136f068479b499d854a0a9c4f88f6f13d1253e70e86fb042e1e0c7db85911c32168c2cf8b1e8f171e2c53e8a7b0822250a3c5c78b136e253c4a980ad13ad253e4a789d1015a25324a7c94f13a63dbc4ec899d1f19253e1528e1d0df610444a78f6f12a926de5458a85150e272c7b7944115191e2e41a87fd0f1626dc4a38a8b08222a124dbc62f02de08b415289d113ae104449449618dca171437391a908ee0c045728961153625442088a9692c326dc5888b23082225824dbc97d15d2313c4db8b9515ce297a574cae9137b29a405689bc95d314fc57489ad12760a940758e1d1cca12cc2f18e1095d32ba42088a5495d33cdc0ce8411171d25f65bc8bb7142e25f4573c19d1e6d2b964c68bd708222f32161c27305860c520d7c5cf035e1752571c3890a1216ba570c03923c92b6e1c4832695af135c0164ad58af2176c2e74837860e20da569c03f20950ec625883b121212b2e3a59180958f0fb498e942c9587079c2d64abf83ce4d6255dc5e12055229e142822705b1223e6208c430dfa2f8a446c88f0206239c4508d6b111a04046998037114e4764a2d8d34914f34cc69b9285072e3fd41c388a71a692ae6262925e9233437c2f38918956b05747e286629567056c23848a19142239c9864aa18caa50b40578418914322844468103006e04045504aad870e23741f183e522d601541a6803f06e60dec21688a320fe183430f4aa58b8a1c9a550c3871bc60224942874b06c20e5c1ca8ff51026162c34384dd1f5245ac7344a9f9e5e3e1c8f749e3862240aa4edc387007e0d64907832709de13fc1f1881f0d7a11c248cc4ed1fd52286081810f1bae0404081888d006e476487288a103ce02243a58ce70ee61f4c48c84dd239e39fc72c8e5f0376451a48cc08919ce1f4c1c6916b076a3ef41cb8e68914347640448ce70fa622848e78cd09143476435f8585271e0e344508471093e0edc1cb8dde91cf040c447809b1a29232e9148bfc916f0dcc98b48a78d0e3ea2452c81f2541228e3298651067d22868b29282883319542548418911f223c8bc4893885610b488985aa911f2234447810302024c340268037112602243a38fbb20363782449c4c31126378c6ec88978bd20e841a79184912700dc044874b10260e0c26183550cc232346458dd91bca147c8b392c291233eec970488f90b6223608181111bb9147e1c3842b085a417419283e506e60de440f851f09b600941a1488b9892312c37e8be890b7040c42d80e3006e4e149a68e5b01121d1c8aa8fbb1cd63f0c9b481c11d05216e0718103006e02247e0874722aa011c7dd8fc30382216a444c81f07c63b048ce485b9bb21f2c6f0484da2565092424c429096e25dc235484784e609ec0ca4831883e1a348754807a34e402a3f8c24f04820762245c48b240d1f5e1758fb302621da43d147bd87020c923d2c29b05b11e762bc83850bbe2e123cbc42924dd1e0621a80f88eef0f7448c47598ae244fa1a9c05506a601e23a8c1fd04251c861ea848908751b2e01f83871d7e1b2c19383d320b91c7e337828c8e3b0e8c1df837e8e373d0c4cc4719874610c41bf47158692431a388c3851e391c2e32a8b248dd72d648238af88a57016429583428da7177c2ea41df83fa077a338c51303fa1ef2334c41f21160abc2264637a5ea0222315c63b0c3b0f441f34609883e424434684a50baf457c40845bb86b24d922dcc5751fb111968a092c288bb119422e8469130111861f284608a9f425c00c83408a9b0e041aa832889374ea4044446787561774814445988ce1162248c27d0cbd121e17b901c850718d4141444585a23daa220c637218909e631b82790471035e06b91d485cf0f3c89b41a5834a3bc216bd42f1f1616c215ed0e9071e1424475915b08d23baa147c3dd27a909be1f6836706c2129c13787f108fa16e48e79145066109be3eb91ce84470e646c3422182a22fba10fc03127621d1c817818f81424bba0c2c61d0c120f9a076c6d9110101be1c1941c800f03b4111821f245608840c2824b0492)) (q (ReplayFast.packedGroup 6 0x146e324821b128224b4494893f282e0ba40d0826525490ff629b821b0c5e24b449482e903420ff41328261127e3eb449543fd8c9208b43c487fb0f22146c06080c7065e0ff449a462f8a6e098c11687890ff6104431781a1081620ac4eb937313a518be504856113fd07860a4820d04360bdc3898157033e0b2c164829d05860c14429886d10d6219c43c81f104c615940b6840b21f906962e287130b0a167c2d285db1f0a1244436887f10f221f47c181e10a724c8a0b2c149091e02442e485c30b8a056c32780070dbe12540b283cf0c3e06942cf85a5276e00a47c241a5834a07c2048c08101223e120d2c00720ce4b2a0b2c14902b6123c2e484950dbe170c2e585c504ba0bdc38982c3033e0ae416482cb01f60c3c0ab864f000e1df4317870f0cca3e1404887650c3e0fc412d81f1008a05940d2910e8ecb13c40f8470fa79e1c74332c853081a21c2317c46f0b8a1c4c2cf85a50bb63e1424881e110f223f443e8f830a723bb2247c2f70e26067c164815725ae1b9433d848f10a61c742f985f503d617f6872809c8acb18bc316862714ca4dcc539448f85ee1c4c372867b0c064b5c12e819f05920b2c187815b091e10341778870891f1c742f985a506fe123c29ec411080e220452844e981860ba43b2813284bb0bdc38982c3033e0b24165820d02920c3c0ad815704ba24dc4e88a131eee098c05884e9148514d620585018f124a02274ca0310ea1d8452c864505de1b9460485b70b8a169452a81a112c2200c51c91a30ab2294a177d3471e850976274820d04ba03ac389819f053a0ae416482cb029203ec0ad8157136619bc38f87a30ec614d44468091022e0bbc280453590ba1c4c17b8f8518124b5c33d847706fe1f5c24780c71345140604885a51b2d13a638982f70586067c14e82c9059608340ad8149057203ec12e80c301d622340568bb3119a19bc38f87d70f4611dc3b1945325ae045c33d85c91f0a432c0488d9705df1a346cc425d85ee1c4c161814902b6055c4a680ad150906760ce89ea841b05240cf82c905720bdc38982c3041a097417784e91749102e324853485df097417b8713033e0ae4161815b05de18d42058b9f081a2e72205c19f05920ae405880ad14410bbe389827d110109760cf82b902ae08344c786651305083617b871302ae067c16582c905720a74161820d06021b942db85c502b60bbc4ba8931132225c44c6898904ca1bec0d089830a02256c12e853d08150bbe14e827105de14043fe42ef8c8a15945628a81141a2e9c5bb8ba1173e030c311819d05de14f412e86fb0bfa1a6e41c86588acb191410c80ad1456289c4e68a2313c227f44bd853d0df6515c41791208a6b0684a2b440b8bf644844008516841b067c15c82f70e260b0c106826504e225d2106c15b04190976208825d131908360cf82b905920b2c38782f70e260b0c106840b1786140603a856523d6079c7bc440b853a14d42808667082225d44c886270df61124205869b130a211441991210a72260c18f898a8e1f234c2088858841b067c16582c905720bdc38982c3041a1fe429ac67b0cfa1404208898d1322171460886fb08921c742f991d91c810836333819f05960b2415c829d05ee1c4c161820d04ba1406208893084bb10444ad8975132214f431386fb0892498c32c420d833e0b2415c82f70e260b0c3fc419f85ee1c4c16183150e1e3d440a8815b02ae0524121825d1e8214043398535041a1e2c3ca819f0ff32e7c51180ad1311067e32487f9141a28ac49889e10432189c37d819f0a7a19644179457268227f23fcc411106a25d23c5cba5131e13a60568a28841b14d4280867b0cfa0bdc38982c31ea205447c0815702923d0418a825d02b61c3c10684e912924b5a274c67d0ce619ec33384770dbe1c7432480fb0be617d42c2859f0b4a14dc238878b13de275c5318a1b127e067c0b784cb0c5e25843fc84e88f17253c3c58a9917a226c406187d6929f0aa41528bbc8f1725f40758a8b015a254a106c53505ee1c4c7a882c31f020c5412185010cfa19ec339815102ae05240ad894f25ae08341df878a841b11dc7a080fb06fe123c106895912be261c70e899d129a1bec4aa499d81d6375a4c3c2a9054a25fa4bece1d1c2212c4731495f926a101449b495992b210444af497b833e06844ee4961818648624afc409149125664ac8f370822102454a4959833e06842088ab6929f19ec33e89488a6b0bdc3898f5105863e04280867d0cf614d44a4c5c912be0dfa29ac2f70e260b0c3878f5102a2056c0ab8149062a3e047a082430a02184c33e867b0a6a2b9433992d708ee1c7410689591292253c70e8c3f1c212566544897d1599253e4a48e1d129e26b437d89be929f104454b8b11171e2b9c52a45358b8a304429a83a706fe1c743c5c5a50be5140617b871305863d440a8815702923d040ad870f060a1b9c18086e508ee46a42e2895f0a022b944b084dd0b3e3dbc7d4878b129e26f45db494f929e256415482a7142d256670e8e190d1a1bec7318a9701d629524a7ca6b153a2e5c57389be92930a941538a6a8f172c445668b23133a253a280c2f70e260b0c7a881511f02055c0a48f4106021b944af86e7062a09740ad870f0a021e2c2cf8f6f0ab22f1c5cd87fd131224c441ac9e913211ff62088bc28f2b2a4454784111291) (ReplayFast.packedGroup 6 0x6967db87e709621a34985907a83431e34419865909ca08b20cec6730c621c14361419b83ca3e420b2c969081a10445b041318c8e191459641178e0e082a075c359069a14c2064c5f90e6608b2063c3d307a243ba036c27f019201b407440c5830608ca060c42908e102ce3a6808a81230bdc0cf830f01221c4c2438489029211dc16482cb06da3ea421a815b041a055c14e82c3022e031404a80c102ca066c063894d12aa11240988dc90df6254c05987611295031e0758131018e268c22489a8818f03ac09880c704da19bc4d9888d095e36620cdc979128e031c1fe4165815a0594446819b01d604c46cc84b11b1d066e2038a8282cb2a145d980eb0186123a060c713012219f418084870912056c0ab819f0592066c17b8713012219f437285c5090e12240ad8157033e0b240608a551276101c52640c1841a0ba40cf82c90e260244243848905ee19f437285c5057211dc187815b0292086c0ab82c3034203040d28935018e067417b871302ae067c16482c3125e09941308164834b259405881a51492290c204876114b1069620384110a7a290431a8a50818b045c003864f05ee067c187809106e61c4c24384890cfa1b942e2825d0b6e0524180847705920b2c1b68fa9086a10741bc815b041a055c14e82c3013a07ac0f293cf03c206cc06280c105120ae40cd81a5142e29ac52a893b04c618b427484110f1229a411685570ac6297c0b789ea834b14dc10d81a1034a24bc49a80c704c21e6c401882b12721564499426184ca098449f8563125506960d0828d034a26da146c0c30342086c131819d8f261d9c099419b940624b42038a00818b0ae410d80c505d606744fd892d1416281413180c3282e1e843c9819b03a225ea0cec0c5057214dc0ce8941125e24ec49a94170342031c3d0851b0ffe155c4158938833b14dc0ce8a17034a0a3215cc6490c9629320cec26301860bac29b821b051a29ac52a8411282e29a43d08563033a1e4a146c0c305d6086c0d089610e5e200c3cf85170bf60a2a062c21b139e24a44ea89cb1392276432580c504c6068417492a51eb106ce0d981071c5906ce1468317072a0ae408381b31c790ae60838e02851b041c710425da1ea0d1a0f0cddb1bb207846968f9d1cad07866f18395062e06ce23a924a822f0bdc38980910cfa1b94243848902b6055c1e285e3022d059679c893e822f3ce44c940c193a2273c203892881233ddc389819f05ee0b0c16482cb029202440b28157018202741df83bd03664c5c08b885483675044604409183d6026404885f2822f059410680eb0182097417b8713033e0a7415c82c90596052407d830f02b6055c0988447089206cc08b81e10cce09b406187611341078637386e50b86172424a809d277e112c38e41178e2605240cf82c9057203ec12e8165041a03ac098844905ee055c16582c3022e271c0568bbc822f09740b28149033e0b2415c80fb041a03ac09884490182056c17b871302ae0b2c14e82c3082225fc0f081170c061b942f1809c83c303ac6ca41b3894a07844738d988183059412e8713033e0ae416482cb041a052407d815b02ae026c04a80c1243e17dc2e285a508e23e1479c888501d604c422481e1123623240d081b283c312942518e76836703ac098844912463cdc4324131911a3642060c095033e026c0b2825d041a05240ad81570181045e29b82650c4e104408b895508921bec23c92610cb1045e29b84110c9e001c07580b3022e1c7c14689a10cce1b9c37285c90bb61d9481d8494822f1e843d188330ec6448444684af022d030617b871305860a74165830f01820b2418782cb05ee1c4c872864f000e415c2f985c90eca04c412d81b303e104c609886df1daa0bbc97941318c9e1b9c995861e818314dc32786070c42180c37386e508ee16dc2e285c90bb63c5424a929d202a030409881e1081610441fec94707fa25fa205cbbd07fa2a2a0f0c0071e6a15848e24131815a102c28082e903c2068413282610a6a03ac13681310bf650f43b3453592a63cd44a14501928a0ff44b9448f8cde1f5a205c9bf12a20ff6337826d81d61f5a0f0c2e9043619240d087910a01059612e82f70e260b0c0cf829d05920b2c106814902b6086c0ab8305091e17142e585c30b9202440b286070c42180c373849503c20ff44298941125a24ec38e8f8505d219240d0809d0b4a4f3c29b826d1e2a24fc80a82650df6030434d43fd8b96188404885c30b8a086c13183fd081602742ef871d10d6219c29a88788817170c2e585c50436026c9e785850b4a3e1443f886b10ce21e4337840b107e1a7c257869887fb098c2e585c50b6e14dc136841114d228244eb864903422584401840d1056291c31f8a6284db178c04886350aae158490e809c83c3170c2e585c50b6e272c49789fb10da285c0d0871d1f0a19242d293cf0a6e06944b084111006286c415855714290696138826d14363cd44ef416585ee1c4c161819f053a0b24165820d0292123c04885cb0b8a16dc12e815b02ae0594a298667034a07847c283bf0bee14dc1fe89cb125e27ec50b856504e209b450d8fad13bd159632481a112c2200c4158a1508224dcc50d43fd8e2617dc2e28157033e0b241fe893b082229a42b08a3a87fb067c16482cb0aca1c4c2fb94530c2a172c2db8149041a055c14e8fdf07f9))) (q (q (ReplayFast.packedGroup 6 0xcc3cf87a71bea13ec19683dd1bd604141eb479f8142010c9e6838f1bd237f4082879e83bb010c9e68095024e24bc68b8d2518c6346c01d8919020a08ac69581dd200124be04a8d188f2f02543cb918f1a41233628188cd065924a68c78d48856700cc0b082b2919b066407183dd20611e9e01980a100fa005a3cfc1b90f4e3c623cbc7971042233404a8d148f2f1e5c4668929072a066c3cf94011cca398427c8e808f3f0e544978933076a13e43ea879f1a5d24ce69b8931925a3862497ce5d1a5a24b60898754925343a408080950eaa34520cdc1250335248e01d81130456105448dc22b210523f609280928f2f025446687971ba50ace0dc82b31e311e5e1ca87971a291906320899891cf3e7468c47a784561e9c39c48cd872a0efe1df83b488eb11d468c48a1898a34aa442c11921ad22061578b2690ff0d6c57c48799a4e3c646fb4875895a21b2438cfb7212242040d2486d8d2e4c2c7ec42fd87560bf2435c43306fd219e04a8d2081ff03fc42548659a2e0e5468c8d21247e49d48d84335a516345207fc7d30aea3edc785896f0d261f443dc87d30ef203fc19a44459e86111242dc8551aed02ee00280ba90b315e485945698b3244b42b48998906f058441b48179c0e48fc726456989f616548ad824704ae07442b444e787761f4c3bc923f1b4d05de10285d08027004c0bb4423872a0c5c23a84230ef23edc1ca8317242225bc2ba847522e61384273866d102d21560fe912285670acc39c48459e3e0dfa41fc07d2279080e2568fbe81970c2406582028ab320142a0443f872a0c5c91f85590ef63c9c3ec880b076e10fc9614839970a1c2a406c80d0b7115de0fe8577217120d626b85d8835706ac2984833871e048405490f0905f0f9427f89989057212c27292de9007265440548018a3611b21b2c01506ca4d5c0ba43bf8fa61f9c1df47ff876a203496247fd96b2023c51e479589ca06ec3ca44f989f216e23fdc113089d1fe623a91b68faf1a0c14c47a78e9e1db484142b38eda4b3a0eec28702c21f4c3e8876d0f4e07740b8820f0565179e2f390b48f7f194498847bb8e8243b23d1c2f70e12462a265c42922d903fe26580ff22e51e8618382168f3f3eec8b1479b895a038c8b44797922a3c623cac59102e60ab410b47918c0e10ea3c5d00f060e3fea3c4c167032d1d9607183af01e60ed43e987d51f6e1d3c3bc8fbb12de002c0cc82a925b108e632182388ec70b3c93c474da05e4aa2399d0871f911cbe0418439224902fe31f903a81730f7490e4003817e000c05c41b1a23a4e8449341ab835606c4016471fa03a5044373471d89ca4cfc4254717806e223404647139ae206ec6a1470f954a1cb2383c3a107020d241a093c9067d1b4e84283288d972d9c5b2853b154d1a7e7e587ba85c30b84184469b86221cb232cc0a1244d188e1238253062909ae311826b2236196234cc24724f50a2e170906d051519fe326864f0e4919be0fe8e008ccb091412a81d881ab405406a8498851719bc17082a3051519167a087248c5f00ec77e462186f245d2073c2ab01cd186e0948ab88bf712dc3cb42bda6ee0af22fcc3911dd5172e02a94388a531bb429445a587464a622c0c50323fd159e1d293fa8acb0e0c73c42898c620a222b1c35715a5122e1ea848a8a570ea4295456185ee4b8a2acc07f20e914f601b93088a6b00dc97d436f86de447a299c38727a514a61d78ed48a3712dc4bb45178c9a4afa15bc2f304e60adc18a42758ac23e1a11cc275047114062b3819489d30bd4994449182ae01e2247c2f50409082e181820a88f3090c79d444b88424b6a224c65104a6095c3278fe0882b004c0b8401782c206e400b43d781c6413a17ec4330b01062e1c490f882ff05fc0c5802c844b015499741e58f7e10520f0c03f06da10c47e4940f064d045e50f80e7853e0ab4515402f82b2089407280e7007e07841b583a707563f24193844901a20f941e980ab023a04e497e8fa925d2125c33f8f5d1f1e0bf40f284cf022e01c46b680951b06026c02e802e83c3089401380e5007e07847e4832708920f941e98429233a02ac7f784d1023a22920f0c36d03c204f4a1f849505fa1df40a691a883c30e247f8836d044a008c073803f01363c14225814d028e055c24a80d10efa0f5c1a1852b0a4a46a429485f10cfe3d7437281e10656493c31d872c83c3078431c872c8897051ca1f4449807e3f24193863f03af0f4c1f3414186de4f42017c02f249e49a425c84291a4a075c1d58495235e05044508a3683af0f8c92781d71142493c25c814d146d075e042838709724e8c08e813925fa3ea497484970cfe0bf410586b720ce444c0fa8b5716aa10145ad402f87c60f941c3924f26c60ca475f801d005e4c049e381d7089611246928e251c62216ca0640e9849a08fc074444b870e0ca400d8af5288e1944299861b276511261c3832900363be475f8c83190a344c6e08db5276601349ad8dce888f020c21793708817181c9a243fd82763b421dfc421020e40d21dec11b060304e48d442e98af20e9436942c9848608dc91042c383fa3caa15cc1af1ece173a146c1110fd90a2638b849084ff2dc45ba86f516d109b60a6882c84c321341c4832884bb3d148518194846750dc605420d80aa06c429841e586b21b2a0f0c63320ba198a0d9c34b2119) (ReplayFast.packedGroup 6 0xefc6b940c781460e2402781bb018e00041ca84ad07661f543ef87d10f9a1ee43ec87310f0e4e6c00b8d81083e0fb4198847d0a1e1b3410981f70ba217746c486550a8a50b426e882084df09bc063804f00020e5425683b30fb21cc421e80a3273614dc00b832f0712361c6c0851303764b942a184dd0caa479c6c484bf05c61814296426f80024e6c00b826f1b0d0b8e601807516210006000939b037b005c68640cb871a1acc42c84c50a0a13cc18f92088003028c02781bb01964e6c00b8d7f071a4e6c0278017000236049d090f31eda47646b98f491af207b46bb82871159032e42587d30ef24e6c23a40a387be013c42587d90e6213940de80a3009e0fac272884b0fa63edc78587d90f0e1db41ca81bb07621e5438e8213042e145417180ca87d74cf402741bd837a195c2a240a3809e028c1efd39b079b005c6c24001872a129c43b83ed0776003400087d30fa21f543b687b90fbe05d419884dd0a724acc8f440a38376212c272882b0e3a1f4c3ec86490a223edc3b687870e621e542c581730a8a0d9c2b982190c4e195439a83eb07be028c1e64865a3b21e9e08e87a690430f748f345b187121acc2629297181e45742d8431387c6444c36a87230e520c4c33148019b1241946b9479b802e1e6c6bf4737a7ba3602258c10f1c2910fe217861a866708ac087800285170a8c145404fa736013a061c69726f63f6a027c43f0186013c00b83330962360c00b8533002e15a69c48d7689630e1c00b8f9d22fa1f4c7db8779039e48fc26e84b1241e3692258c0171a1d10fe061804f0962005c6bf426f84de10fa299cd0d21ca3612258c395095a0ecc3e9877908eb005c1998467a47e35da21fc395095a0ecc3e88317259a21da1fec64307cd0cce00b8d8685cb3edc3f386971fb2044c9bd40c3802e35d2027d39b002e360c00b8395065e35d4639804f1afe0e1c0618d8909660eec3e987d10faa3edc3e68fbb0fbe3c6468690e5007e0d6475f8d85064e13741ee83fd0b22162c6c08367158d030e00b804f1afe0e1c6ba832f0bc213140618d810852146c3db814308d9030e00b83ed094e030c68683591809030e1ca8f190e6e0cca027c01718e231d46ba8395095a0ecc3ea8fbb1e32343487283591b0a03fc6c485e1180a2d6425f81590296056c0fa8d81132e2a4c5ed829d10ee030c1348c0d05ca013c78443fd875610a41f184b91fde417436f8f3107fa124a211c57908cd0ace83e93a6824307c45ac40ff89620edc3e983b1034a02e626e80b8818f0ebc04e8017818e005c07f83af065e15a404a80c7002e048407f842f071e02041ca83af065e0acc92187a7075a0dfc21188211c89108e2b7842f075e0ed43e98fb70ef21634343847102b6052c26280fb0be650bc1428681052a09049928b6f1caa467c70642b381fe0e5423a83b51f3a1f4c6948779247e239a07fc095018e005c09080ff21d20e3c879842f00864f34159853307ca08ec19788c31f220ebc4008422856737cc7028d2305663852211c3ed27ba345c68d8d250456176c5d740ff818e005c1c78081065e10fc07f92430846463c69144239042005c0638121085e0e3c1ca83b50fa63edc9ee8d1b1a3225bc343868f114211c207fc32f0102031c1c78017087e16dc1ca8865104203fc1da934f07da129c3e987d118c2317468b8d190f72108c19848659be63e746914821a7ba349a2b4c095085e048402193cd1f2243a49b7838f010215a41bf87a70759200602193cd0a6e44b41ad859f0b4e1bac3fe8bab182a07040dd82b11a7112de25b88008f4f4f1c25c813923520344a0547978d4611c23b2d0771e3110fe9e39183097204e40688fc6818f1d943cb843f018e04648748e3c8ecb10fc3b28095104234823b2c585087e031c020832f1c76140c1c5809503360cb46908e1307ba1d94494843f812a10fa3cfc41f094648bc1dc443f818e005c08c90e9033610fc4988d26887f0e541da87d30faa1f9c7db8fbb095a0f8443691631a35031e06388671f3a37c4063c0950f3e10fc06380430f4e23f48a68d1b1a32212c0dd803b04564cd23d3c8211a4d1e7e06380951042345a21fc0c701ff212c3e98fb7012a208468b84e51e163462063c09501fe031c21f8f9d10ca34a221fc0431bee345c47e892d1bd5031e07f8017012a0464021843f1a4a031c693443f802e03fc21f8119012a010c3d388fd0f3e385c1598e068f4f0e5448a8878887f04640218df7018e37d207fc09501fe11d47ce8d29087e346223acd1726ba37e207fc017012a010c1c58395062e03fc1da87d310e234ac8328d23083e11d207fc0951f3a16dc68b80ff1bd1031e2bc88fd018d1e7e2bc80c78bb6010c1c584fb27020cb431d80c707cd0f5e21483ab1fde3e8a0efcfa327790776047859f13d901f628981de802f463c3cb8017012a34540938095071e0e541da87d31f6e1f4418b8d190aea25bc96086871f52348a00bc0171bc6010c3cb93cd012a049c87480171a2a374c6ea82b31bad005e3cb801700fa208404a8d2680fb14dc04a81271f220ebc197912d208e010c87493cd0b3e01f40e0887e80fb345c68d81bb020a27b200bc797024e02541c78043002e490c8748e1901420414693804d006623347254017812a0774050807d1a4e00cc6fb80171c110776021938f071e4f3405081dd009a)) (q (ReplayFast.packedGroup 6 0x444c0de8e770f4208ac96848ad860e12ac7fe48ab894e23e2450d00722964002276c5790bb647241c6837f213213b40de4087825e021a43cc3890b55021e0858421010d21de1cb913a90cf370432a8dc48ebf0f7426e862e802f025400b43d987b210ec1ea92d2862b18cc331431383da16b2149c22b021e0c5200bc38921ca219c00b834d00aa0ea446e8fe3155a147429588a3088e0f8c9b8886b23b207b414993b5000e22e2149c6a70af207b48c685c50d0a0a4c7a48f310ebd005e43382271c3e32946bd801723b20c4c6f64017807e43942c2938f002e35ec3a68ded06264e8425c81ed116a22ac259941e862700e44329284802f06f42ee8017098a1acc282831315b5219e1c48867069a015446e916b0a3a141488c486b9e9e504c0e9824507ed219e1138e1f044e38841138ded1af650148c047538af247241c490cb109a1d4a432c3971c45216e3e987e7077d1b361d585790bba12fc3664859883e044c8da4791850e2a8a3b2c2ad18291d4e2189449240216aa3a6c3890476190c28291e68c5f08ac570862f0e9a1d1a3a0c03b045644e43a980bc8e6f177435a89e289b3079c93844158dee29c218ac4150179089e18a822721d21d7409384d88c9304346c74227844e1e4218ac3150c91078e0f18738862b00046f78315044e1e442bc838d0102460c0008d1f1c5e01343b243df8f861d048564315844e1cda142c1eb24a5089e1138315273a1924000832f1c5e0fb42dd8e2f0af223ac28488c3037a0f7c7c38e37107e3844254830717c2056c6174227862a4e743248001065e43947188e2f1bde0fb401f81bb044e10bc08e80a521be0fec41f8a9f180201d45874227800206ec01c838d1bb64c340508425011a1d2c3a187470f0e1dcc781902f1fda246c84182851c22089c09486bf21aa0b62425c03723c90c569ce8649071a0214000832f0af2460c7b691d9211238447a4831503da16ec475851b1f0e376c700883f11b10c567b68579071a42248ec8f491c22460c25c91d7115a3aa418388af0292054418a905328860914768483f9c62195471b483ba4ca23d2415c10b1b8d208606b83fa90030a1c8e847cd911a3f3a3cac13d107519260008e2d0c9240943a3902f00021e543e68ddb031e347a3e6c64900020e2487987711c5d1e5687284d88c93000471680010c921e5439b8def1a3e376c0dc879b8142038c977902d1f851e5600087370f220e448798d1f27ba38ba3c8c0011af91cde0008669812a35f2324c4d900021d746be4515871215e484a85af0b66177428a4647894219a226cc0011c620e2432485850c8e02142bc80011c5a13646f7803903764604824874b1a3e1dcc39b8def1c02451c26e938a8e6f38dc5c28655182601d459244d9871215e428488eb093616ac1ee8e110d0e045404587491e46422c26c84528e6b12bc9a846498bba161432380011c5a38dc25783890ee246f426cce2f084219220d4c1a928950f6621d84d907b200b238ec49b212623aa388c2d325f1174e9f885d28c8f191c6c28001013238ca366c4230db206bc17f4691811e279a325c4370c56266490094448c8f191c04c864a8caf469c3c886c48c9700047168e31072215e404a8d1f0066070481c80430e721cfc3a7876d0f0e23f470889230f4237bc71b81e90a124ffa324d0f31bb50bfe17f8205092e094476846479afe360c3238d0d006640e439c874f0c92063c6b946498c8e34340008d7d070a43cc39b46478002026c6be462b810644541bf4573a81215cc6af4627832a135c58d457d933218aca224573a81206ec69e4515a34e1b12288c24f1ece3e52278c5090e21126e2bc81e715c50fae28483ea88fb339c3bc849a88eb043c059400190961f4c6738fa500010fae35f8ac287bf079c99643cd8c8e192c7cf41bd871a177442c40cba0c201148f792cb22b1005e2ee80ca8003463c1ef8001002e34342dd83cd002e31cc63b858507be0e1c0009061008a06f419783af1b06212c3e887d50f721f7c6bb914309ba47bc1f183eb1d82360425c91830a3617dc6c48451896624221e6c3df000241840de832f002e0ebc9c7845100ba0f341d9905b09e211d2228c3df037a0cbc00080170a66361428488eb08a236042538d8307761f443ea87b90fbe0faa23ac5790bb64e043538c770c3d11466bb93a123b212e44328f6d0a3635e46b98f491b120a1c25988d287d70f741ca832f08ee0fb425388c30662104c29c8655185613146c443df802e35fc1ef8017037a35fc1ca8317076a1f4c7db8d7700fe15d493e907b107e20046c043df802e00040de8d8510963abc2bc83890a1223ac1ee83df0d0e16ac2d985dd03ce36243488d7887bf0e241df84ad089a10846b990f31b010efe251930e837b005c0de8d868763108422841bd87be0ec41df800126ca0d649ae81bc877f0f341df81bd06b245f43e98fb7002e0e5418b8d7f229e4b146b98d79023608246bb87f903fa25bc22189fe87bf0ec400b8d83002e3614425917b0fa600343bc885a8763005c1d88d8687670f8c47543b18762463c1d943bf80661e6a1d9c585002e14ca1d8c3b1002e360a1d8c017072a144c8be87d90fe64a7c6bb426f803a47b2063c57d10d5028e2bd92ca8003005c000939b1ae9013e1ea83f48003013c8a6826f014600041ca939b002e0e2406390f305c7) (ReplayFast.packedGroup 6 0x42c400742f3945e27b41078a0685db3d0417c8f48822f045c5068a1d0546283a16ec8f7121a103c42e429b94b629d452e8a72850b222c9f18c470de62f92139c653252509861d48448847b25b45b8840916c5086610c8be717a5086610c82ad054e2efa10ccb9f05462ea20f5ce111c2a0e5c22780b31b5907760d782050ba906b65d18bbb053e2f620d4ce111cde19246de416fa18203e20b4c6d9097e1caa098cc4518821bdc5f1412b93da2984536404990fa21cc2048852802f49ac87a851c801f003c1138e1f11a602042bc83a90092005c2ed852115aa3e540b784ec802f234c02480810722439c216857924b2005c0f5812b0d7e4cb4098829b026209041798f5f05bd04c616e82db04e63d7a00bc00f1bde01242bc88d324b2003c7088131009215e446980810722439c92c87d7001e384400788d30092005c2b981d501020e44873842b085a049c4f09037088d04c60828dda8093234c0b481310bb60ea42bc85211f2a02041c890e7086a01240b7c24b16a505a646993cb001e37bc46980810722439c0b487d7002e003c2b981d51c2205bc7088ddb0f2238020b7c08f1c5a376ca148e0082d3003c00b857303aa003c65485790752234c46c844901020e448738437087210d40078e112226136c4cc85dd0b4605bc76a84c907ce2c5c32182b11591003e11381691bda05a400b82271a3a003c46981a902d2089c04093a10af2176c14284fb037a06e47118e0f115a38aa0d4c169044e37b40b48017044e347400b822711a6003c0b481d51c4a06fc89681271f22167c43f416991a6003c0b481eb008647720b4c8d301020e448738579001e16149c783a9089210ac21693a10086444c8f781bd07ca1174230845b103e511429393b7004a474c77a848b07ee269c0ae824525ba1762007c8d32796003a02cc6bb0b65003e113800f00b237b2031c68305290166469839100c643cc098800f002e345c0078df1001e234c0318585271e0164a048deb0f1637ea031c01700c6003c68b406391a616149c78063009301240984063801e37c446980631f22003c00b81d502a6502455384a31be5018e0078df10af20ea44698449002e075400780810722439ca0481690fae018a0b4c0810722439c2c2938f09b6445421b85dd0b4626647c383e71daa13243218ffd162e2c544748ac880c74b1ca0487d90f0e37ac03185dd02d1018e6f58dfb28121e82007c8d32796003c00b822700c634720cfc3dd02d5018e00782271c42234c113800f0722018c04082fd0b0a4e3c707857907560dfc2188ca5222606e43c589990d9a38aa031c00f11a6005c1138e0f00c638842ed88d3044e15e427d938113321a1c1ee8e2302d7216c1dc40639c4207540318f9102a6388c25181b9154d018e0ea80631c46128c2d3859f03723ff444081dc80c726641ee87fb1c45003e4698063001e005c1c890f30262020487387d71a42075468d8d25037605a43c585dd1a5501662ee805880c7005c46980630262075400780810722439c1d487d71a3634940dd81690bba358c32b84c915b22a9c58b82a90d2105a65558add011e27b415282a105522b3c5758b2704e61d8a098c0810722439c1d485791f9a176c0d64063801e234c040839121ce16149c78017086e012426d88d90bba07540b78d1b02263482024c0810722439c21b8439075215e42ed852123924fbc7cd80492889012e7a082f90529012635681692181003e46980810722439c325800f08620ea42c2938f002e15e4224804327fa213413081d5133214543a983e70c0a18d402592d302d6502496985dd0b4602041c890e70fae10c401a83a90af20124138820500c6125c2ec80cf0676039e055944a80c70ea42e2848d068e011c031873f1f761e1c3ea83bb042e023c0cf815d01b612b42598e1d1cfa039c082865880970ea419c833709121df40d485d8809311dc01a80810722439c1d485790b0a127c241848108fe0eec09887d30faa1db47dd80631f8600340238049009605c41a3821904c6171c7fe8ab1047a1da40998a7914fe1ed453e4271827a1b8424b421ba8122be202cc3a90af24724040839121ce10c417e84230db2173c0d78527040a187c17a86ad0e4a18cca22400f802e234c9fe80590bba50241c8864b0102439c0ea800f00ae13249fe827108760fdc3018f43043509c630383d507a2086e32e8400801f005c46983910c96010c02c85dd27fa075404090e707b2180c38d859f1f22054c76a865d0752195c2db83d90cce19f434183bb0faa3eec2be81bf1e42003c56c8b19162e2c540988049009609c410d82ed0dde1b422bed40915b22c6458b8b150dde3a1202cc01711a60e4432580430af2020487383a90afa14149fe81d50e4201642e9833b0c3a47e2390c3a907b219f48d385cf035e17548858205067a090417a851d0cc60c7c39284c9037210020d6c5210e4206b42e943d987520f62390c3a90a422b541a3867d0e41233e04789ec8c97005c32585db03aa177446980810722439c21b843511b2167c0b7899928123b5426483e70776190c3ea8ac91f76233a46cc1191f2105be2cf89991daa13241f38643011e279c529816f1425192e4698585271e136e1d48579239202041c8864b21cd05a61d4852709b605a42e948d3802e0272466c303231522d637684c8888f111c6998ccd199e))))) (q (q (q (ReplayFast.packedGroup 6 0x189a0bbc00f01fa05da0c9c075218d05de0bb800f014e177423f8585044e016404880490d6a1acc34384db032623ac86383dd022e00f458d86270c0a49ec12180ea8327029c2ee816902ef003c23f84db007a161411380590122012405387050bba1ab492d8663032a090c12084d702ed039e2d38b58814f003c07380a70313054487440a7801e431c284804501ce16141138059012201240d180a70d7e4e847c481d90431029e2bc800f07560e242248509008a039c2c2822700b20244024825b0b46064c0cb8d8b014e06220d1c00f218e14240228585044e0164048804901ce0a242bc81a30d4e1afca298f8903b2007c2d181c303b9076623c827b0421070e1c9862703863af40598db48347089c02c800f218e142447580e70b0a0244024825b0b46065c6c584c91daa076484986130a6201d40d141d98b46431c284843b058e084400f41978a1201147c4801f032e09ec0ec86650fe243ea12dc71d0936184c33984790a62123a0c4c5a327be3d440c48f6b09d1029e01e86bb0d520b1c1858789014d0866014819481cf003c073838921e623ac8638f87008a11fc2c2822700b20244024821920b61afc9d084631ea6096c2d180750325096e7c98e6d1d4a3874123c28711ad086600780e707120eac1138059218e011423f85850122012410c85a3032601d426d42198af21c740f5c6130ce6508a0c9c3ab0af2007c0c9863d089200a40b380c710890766123825703b1039e00780e701fb0164863807526bd039e23f8585044e01640488049001e15e407385a3003e23ac77984d703d603f422290e883d71a9c35f8699019503f60078585044e0164048804901ce168c779802908fe011400f882501fa145424585c909923b5483740fd844e016400785850122012407385a31de600a4475847f003e209431e85a105a20afc2648ed507ce0f4407e8f8513f22dac5a7848283471b2c71240e788fe16141138059012201240078579093638ac07388eb1f0e18ec02281a308d2118c24481c324f609048c5813114ee043c26c41c381ce189c1818eb083471b142648ed50ce604c208bcec71d7a05ac76640e787224fca048d38f19d501262bc81eb0756012404885dd0db20772048c04903d60164007857909b600f41c4847f0b5616cc0f3847901ce23ac1d5814902b6024403582ff0932125c2ec837b01a22b5a073c059001e15e423f838909b607ac02485b303ce0eac23c85ab21e600f408b817b203e068c7a882510bb214c430c815b0f2a01a407341178af201641c4800f08fe136c0f580490b66079c1d5844908f200f42488021004a01441bf884704b610c40ad901504e101260f583ab00b215e402485dd0db20ae443c404989b6012403a848c814f029c30f4049801e11fc2bc83890b66079c4758f8709b607ac01e822700b2045c0148195124a012425c88db1c55012600785790b66079c879822700b217e471588e511b612140a98d090091045e2bc83890b66079c87988eb007a17e41d593a106fe10c43eb80d9022e0ff48f8411782fe2b5c684812d022e314c75840d987fa09ba053c1c903864ad4a1390571e0a0fc405380d883d707ac2ee857908fe21e20f5c4db012a003c13a81e703d60e3426d8059044e15e4715821911d61424863890f007a10e4035807506e60dec216826f08922b5c0654219844e003c02c827503ce086453b84d9021e0a142548eba850b2194059421983d60e342bc8227001e016413a85090b56079c26d803d11d6431c1f28a9f07c601cc1fa82850c9e17242e292cb043222240a980490606383a142c059044e0a140a98e0f060e0ce4181c10f1af509d60f5838d001e15e428485b28433236c142864f103e3e120f5c4db012a089c02c800f09da079c23f84db0af20e2447590c70b5601d4039827509923b5424581eb02a20524048829b0432243c07bc26f01ed08667a1943483d7089c02c800f09da079c24583dd08fe15e42d5828511b6193c49385c90b8a3e1438f92cb0cfa0f44181861f02ba190c080821903d50aa65f78a2f05522f022bec88d1b62041c6c644ed88fe15e41c485b289d315e40cb81a31069123e24785d089b701641ad848c81ef03dc68444d99b6612ac6d7448da18e003a245cec31d9636ec7698e1d022a0e5c0594059a7ee003c858805888730544559443791f62474207886083bb13a40ee405988fe016400781e90139016600780590af210e41c69399075216bc2d98007086e42f221cc253075215e412b820517f510065ae896a85eb0ea402a82730a563c1403c4261a8aa310202cc00f2162003c17a81e7273215e402c847f071216bc2d980070d761aa421c826107de10c49698ee103b2100221cc579001e079c2d986a90d7616bc0039399048e187c218843884c3098430f443b84f6136202cc38900b2003c17a81e70af211fc2d986a9087610e62bc8ee1086f020404e4059801e0bd40f393990af2020c8738261086e10e49ca90c10a0e016221dc43b07a223aa244ca5714da1c0451744839b9222346cc4481988a310c3798be285eb003c28482f50102003c02081e90752145223fc509001d113e0b4872b27c21b6c7824447a80e3842211c01d25610ade81e8e1081f303e407d82b704dd005e29580168803006c014819287b342c404e4339946a28cc3778a3085f304dc00b42f5813a) (q (ReplayFast.packedGroup 6 0x81e7178203040e0272120c387168a186c1889305014d081e0008387241e13747118aad1e2a081a107c61b03ea2d62103ce491b02391c30d84b1266d080e72282031c5e083c1a591f9046a38e477c84dd258e12b43e98fb71e16081a11ac34b0a420ea49f581b284233d0c05f4203813a38bc10890791e2a38e46c08e471be60e6410142119c5e083e0008e22840f485475541678d6e418402283870622186c8ef84c5085a10ac40f872d20ce059c92d8f3f0329076610981cba13e1e120cfc19f1d2d06a63648f4720bd067e27281bb00721dd475340f7a2b64a42051c38924164a4200fc6ed03b2028c0078f8b003e1b3c0a9815914e2271445a8463015e30a200fc0010dda076405180f7003e0e5c255800f033e118c47590b70351067e37684c9014712ac000800f0dda07647c58c450d9e242400f84fb0b0a4e3c0cf85fd27fa266467780a2833f00042558c450d9e13ec343800f03964ff44cc819f1d91072e00784ab188a1b3c00086870dda081c7cb820f1b723ad40e58ec8841f480485b42078dda08d493b8f1317c6090c12082811626083c1038b9083533a4c7df8db883433a4c1158eb481ef03dc2d381531f2103de021944908c6132200fc01f001e1bb40ec8f8b01ee1b3c0ac89c504f6132207bc211003e000400786ed03b23e2c0ad80f703421ae4231865d23d250842cb8eb5075a0c1c0d441a18dda132400f40fb8cf203ea07bc01f02b6003c37681d91f16132435c84630cba23ac0ea81a101ed084600f86ed03b21afc264401f801e12ac0ec86ed1f1616149c7801f24da064c0a8815723fa084211ac193059a0b1c0ab821194ae2ec405689ae83b307649c0800f0dda097427d8585271e084413884c90c9a456c4758999266604a4189421180024e042b784ab0dda003c483890b09020984622927d0d9e09f49c08379071210e47648761216d076600784ab04de1b3c108828903b20e24376800f046a09d42644235a4260e2437682710dd24294a1792d705ae093c12085ab011e08d40e9809501f2353c5758b250dfa2c9a0ecc3890dda003c0ec426f801e12ac144826f07121bb415480810086484c45a8127012a2a7c0ad81d504e21ba4852942f0dc607a412785ab0c061fbc11d90a3063e03e46b68eb68553003c255826f07121bb40ecc8b503b209c4a1792d70b561424024428985120fac25583890dda003c137812903b209c437490a5285e4b5c12085ab1ebe0b62144c4ab0dda003c264826f8dda310c108826f0dde3ce462042858a0a16aa11ac509046907661c486ed001e3e1c7978b851f72197454f91e903b20c9412282430c0e00641ad83f726ce0d1a108c6ed188a4b5c7c5821084f71ae4231865d1852103c62c42759f0e2e140a9933284e3056c5b7426f8dda1204108c211111d0976a178f8b2701096e0fe847d202d07a6a1786e30cfa0dfa0e5c1150f3d03de57593e5165101261c4800f16de3d5c04e86e9285e1b8c12782410b56185433e90a303a6432c1d6834d28263bd41a2401f8092007c8748127275a07a407b416582ca100207bc8eb15c619d4849401f803e0274858825b1c55028e8ad845b075a432a034c93d14da103c522401f809203dc35f838d013a003c7c5801f014601d403481cb0576056c0a88149203e4a8c490825104fe3bc473d80ab07a611b2051c09d21ca028a0d4c19311be1162051c0f700921ae435f86a7013a00f400781a908f2188c7c4825d01460ecc30f426b94ae2f3c1528bb08353003c0248f8b01ee007c0c9846311d5064e09881930e021be462c419382622fc437a8bec803f012435f809d0882007c0e68f60803f193404e803d0092003c0c984fd003e06542cd802902ce09ac85f41938d72197207bc1a9029205440ad80490576027413781931f1249dc76a827101ee295a138c00f1f16169c13f426f801e01247c581a902b6079c1878f89013a41347cc827e8353003c0248f8b0352027401e8049001e18c413784fd039a007c0f394310b52110436281950cee00a41bf826b84d60eb2137d26d009109ae7da835284a74c044044227823603ea0e5cbdb18261bdc60b41a99daa1324098418994da10545174049809248140f485fc809301241c681cb001e142447581e107c641842d590db285e188c5b78cc882ab11ac0aa847281f306b415440498092062402482270396003c96b815b013a05240a88f390a120e2486385ab00ea0de413580f90351012612981e9009109ae245825b800238da12bcbdb0eca2eaa129c00f04a650bc284887884a7027411381cb001e07845b785090712431c2d580750af6122c296800116363b9a113c3d9242607a476a8b688433512c01688230d0906a614d81a91b2612ac130406380c63d24041837e84231ba437182410c06197a0f0cf8711d507661b583748397079c024c5090b59003e007804883874b5417641b186e64fba0d1c42b10650686a048712832f1bf4135417788520782067c265019d02fe32980be827f1e740244117872a219207ec78f0361028e27a80a2819f18940d040c98c5a0322053c34b0a3d024612b8090801f003c3ae85fc8123094c10287be80b3033c09f401fa1923c4c0e5801e8093003c2bc80a70bba142447583dd0b0a089c02c809100921acc02281770e121a1c0ee83ab01fa065c08b40fd81fa003a0cbc2891f12) (ReplayFast.packedGroup 6 0x1e471881ef15f237bc187831f23be38da03cc025002200ec2b981d51a3e38b4250832500ef056419c4025802200ec0128077069a015403c921d22d60dac1b883411ec63d3ca098ef116b101e61a68055007e13dc28580cd070e2ab446e83e300f20d1428e83410ca218442a5852f06ee187ca098255113205640a68147015603ec177407980aa3d8c7a780792825033628584f7069a015401f80cd068a14741a0852f06d60ddc46e81d71131033628584f7069a015401f86531ec601e4a098f4f02b22bf40ab832706d60dc47f188990a5e30142278c5a80ef0d3402a803f04e9009604a80110076009403b8051019a03c48f480eb16c60fb476184c516d210142038b71249e25b2075c01100ee03c40758ec319d633b40af40eb80760044012807700a2033407883ed186603ac0a08c7f1b8a057e0b381f282830fb461980eb23d205047088303006e043c0468a4f0e8604742348e731872161c0e2414186063b9c67c816681e300ec13b8d7c81d71944326814119f5033618f80cd063e142c27b831d09ba03ac1f6807101b64aba075cec319d636bc67684c5103e45c4075846a80e30fb403889a5183a3cbc20682ba81d71a1c95d8716819b03345b18b5f080601cc4b640cd80e6063406683ed01e103364d28c1d01622eba028c03f11860fd41fd8f63019a181c30c824504aa014433180eb02be0cb41b881a7041b2c6c71841a79de20b5c5af415f87ea181c1fd82450cc60334461843711860fa417f815e80f305f40c388b880ef0094008803b067a01dc03c807503e22d8c0d383ed1d79074e26286b70d35050661b8539186901e601f88c307ea0fec7b191e90c0e091412a805115ae198c0e98b1b052101de012801100760c7c02983f5028201dc11980788283014c1fa803b02820834119c2331dce3af48ef83ed03ea2d8a119c1a703ea477c7618e9b07da06ec586420d8076014c1fa814100f303c403c830b03e2069e5558b6303760b320a0cf4d0479035e75e807187da269461b840f1839014e30393f4804b00ec008805301ae01c40124079857e0fb460e4071819a0b1a012c03f00f2009403882c681af00fc8cc8141030e2d62038c8c307f60c9c1b880d680a700fc008803b00e2487475f81a7041a014c92791c10615014e461807900a608cc3028530846700ec11982a4834f004401f9199007601c40a0d21d11863afc0a088270c0a069a152c2a51d7901c6038861907ea0b1c01d420d9b8236740dd8af88283443475e407180223d2c0a0803f00761ccc286910906d60e1c303863307ea01c410683472452144415c815702b21cb4373420d841a0d1e6b6829186163702038c071047904de09b8291044d083610681a71fc90cf60f888b88673038c4b1432583aa15cc58942c7858e2ffa187c4e523b502be5818963155602bc467430b8ee23b5a181c39b07da2ffc18f807518662c3429d869f06610bfe1fa86070c32143406683fb048a035c331818105af2dc4207896c82bf2d7c60e81812555004601d815f05ae0e2c17f834b1df247e411a8011024e0f8c6568e3719521314053879720b900461a58ef909ba0e2c2c083031c5a107c00843039a7a35842b8858b10163c9c91f8d46802337bc0088e3485ff057c01d8d1f27ba387a176c41f09421a5c2264011873e06e401a836500210b5e0af809c85a306e48034011839e44a4008880e82bf02540af42cd87da3a2a154c10f0c5d057e01d815f1afa0d649b2827682bf057c6be41fb80aa0d647a685552876483a0afc15f1e2a0d6401d8e3711e607ec1c38aad041d07ee716841f00f637bc71a81fb230109de3b88e2c82bf00ec154815f18fe36bc6e283ed0cb609dc326803f06b2033446183fb065609442af91c481e303c475c415f8076057c13b82c787da387a0afc35927c2057a154c35900760aa46d783ed007e2ffc461832717f20e1c15fc3e11b790aee2628c2c85530d6401d82a927c2443467542a986b200ec0af82bb070e3afc27784ff054a0aa215dc35900760aec0ac815700e200dc2b6808909ba1d2c40985910d0e1cb43b88eda85770d6401d815f047b07c411e415f807e194c06688c307f63d8c193832b048a09440288371070e13748e2802d036a057c77f87711d290aa67618ced103e083a152c3ed04ef07c45b1423984ee08e403c427b83e22dc20fdc39f0f9d03c63b88dae807739140788e2f007607ec13d8e431a4607040cd8e15054a38142ba8e49196a32c426280e3200e1ce439f8fb70e9e1e1c4b78589042e000e15683dd055e000a152ce151c0a38e440692c685131bac77c427b81e200ec7218d231be6245c70241fb81e202720fcc2131f8607ec0fc80e120c503c604a8e2f0076391413d8e43007e00047118055069a2d6447880f11ec600b4778818128264704927921c81e30004711851d0682391c1b5917d065203c43e9427b9c8600fc12e8055069a09d6478826fa7b20dac7f1834122160cf212ec0011b664ebc7474241a0ce015431f851d0e5e081e02a8f4f0efa080e0be94128077080c1c38e2f0002081c7778cfd1a0a3b3c2628241014e0d2c9b4803b024e466c77c847107c61a8c82e403b9d3a00ec70a8dcb021e0274907875f11b9081e71780010406081c4178e2306961ff47249369069613141208e1504762eac15882a5055630545e282bb17b5))) (q (q (ReplayFast.packedGroup 6 0x3a5a0ebc00b03a6075c71b81d9955a0e2487284c50d66437c21c814d1d66504a0ebc1d303b2002c70f81d7073e438c3e087f3202238020ecc00b21ca33e47738cfb098a1acc0ba85b10146456c9bf90b483af0e24872800f1dd23b946808cff098a1acc0ba80a324aa38441ee915b111a39d485a80a109ba14243a08e9883a709dc71741c5871200fc872834d11ba45ac02a850507ce0f3c0168377068106b6914852d0c0a0cb20d3c51307da30d20d1c25510d5065e26e82a8832b387c7188def00fa38020c3c575038905d68ef81d30c6a0c4435b867f025213141c389db24aa493c55a40c5818a0dc40ba417b86d60dcc30d4175a2d60d3401f80c50e660ddc2678fe282d74ad417a40af83e23bec16d403b849a092c60f40119b6e4d24748400b8076002c008806d8002389a01dc0af012a002c008803b00da05ac1a584a7180a1314729416b801600440b5803a82df49642bf838b075210bc040924320c2449444481a282d7129c69383bb019f1f547dd8091a036392a036c0af0016004401d806d069647e471e84a707721f4c3ea87e70fbe0f741df834b0a6e394c47788f3180a49f40a5815b0cd62a4c5ed8647032e304c209870d08f501b6008800b007602bc0368091094e0eec3ea8fbb200e349a036ce4b00da066c70c84a707761f547dd87d90e620e5c06783dd203605ba067c19b1c32266426e80cf02a6056c7c88a4517ba06341558bac80db066c253816b07ba3864253839700da05be42c8d6682d70eec3ea8fbb0fb21cc44cc8c2109ba033e06783e11acd033e0e08545081e3f0a057c00b019e0e1c04e834d155a02bc2dd820f1ca502be067809d0016394c057833d0189059e6cf84e71ba1033e005803b1b0a1dc471e4091a81235046b740778c02183a005c00b012a033a033c8dd22d60d3404882408017033c008803b0016019c1cb84a70002049c1c58dff076e1f4c7db800112de38ac34384c500ed019e01d8011019e002c00084a71c420e5c000806709ba48446ff4067883e0e5c1db87d30ef23edc000899907ba0f340b381590296056c6ff8575043a019a0b3c90b120e30ec0b5858724f9057e819899881f3266482a846e80ef242c238841d0ff1002e06780110076002c1a58ef923f2137411a839701f1002e0058011007607541cb84a700ee346405d921080ef502403b8b1281f737c42728e3a81f303e4253921081f3129c90a8e0a817734942728d168017033c1c585810086004401d8397033603ec0938f91094e0edc3e987d10faa3edc3a787791f76057c2ba921112de1374343899907ba002c69584c51216495419a400b82ce03e40da80e3001602ec9ba4167a036385a0afc397076e1f547dd8d192036381a07dc0cf07161604008803b094e03ec1cb83b70faa3eec3e98fb70fce066c03f857502be0504690901b1c75057e70b8e131a360704835912681f70e5c1db87d31f6e1f9c0cd80fb1bf905060a092e681f7380c07d8141851e21b207dce0325ce37f207ccffd055e0ab44f68183143103c60dd84e502e9033e01d8011013a033c43b80eb800235ea067c0cf069a0482067c34d094e30145ac907903e60a741a6803f02b2052c0ad9413132e2a4c5ed91990306061c97b8c131756302c06787b0818b0d3402a803f04dd02be262803f069a0e1c19383e31d7e13dc830907900aa03ec0f982c9117241fc0a090a3068a3d8c77a820280f313947b98f2080db0704455406792de3c2c3fc84f90c521a2418d831911c2218c44185ff25ed01662048bfe805b01541e983cf0b9600b2015c36b11b900460088e32804b07048508fce802301e40128011007603ac0cd8e1100ce049c7c8802b225a13740c68187015e347c0e093dd1d7900ae68f8e371c62049c7c8819b1c22070406281c1008a0e2c0938f9120c2066c708808113320f8c0d384c50056016403689ed055e2baa015c4c5260a4e8c217925521de449401580f1032a496c853823680db01644f68b271ea62b741508aea80b31fc4332817b00b202ac036815c80cf03ac03c819b004a00ec033815f1a8e35446ae80f900fe15d4401405b80b600b20afc07901d6019c0088e31033638440198e2d02be1ce47db82e5051e4b9a0afd0391c3d019e03c80eb03363844012803b00ce357407c88111e46044c8d640f99c2235742dc8d4680cf01e4075819b1c220094008803b00ce3b6c77386c70d2e07045938b730fe2060c79e8bbb17de0aac0d68a6f02323d22062c4dd031a061c057cacf13da0aac15892a680cf057c71881c10512019c18f815302b23e440c380ae80cf066c708838b008a1c6c0d481a70a2e019c4cc819b018a190c31a8645035903164cc860527061c6c1f383d3033602040a9814b1f2205bc14c80f924b603140bf833b1635057e0cd8e1102be3b5c08984a101c6295c0a689ae82bf075c28584f70382066c708838b0102059c30a81a70c2e0504078815f1555059e0e0819b1c220e2c02281a9034e409c3968f4124b63d340b341d783360e2c0228ef913321c6c0d481c11c22069c813872d1e82496c2da8166834f0c140334167959e2b7414f8aea828302440a0861e82bf08240c38abd011e19bc4f681131db105061d48ec10daa469c0ee872881f72d1418884c5260a059a078c7f1133d03ae012809c819b07040ec4079802200942b981d51556) (ReplayFast.packedGroup 6 0x2dc00081cd01461bb405c8175096602b4712926d0caa01a40398c1282eb0d640904069896600040568e250caa2dc437682c105a64d4426483bd0afa08dc1ee8068815b1bb46218175099205644e18223219202b45dd422398ae09c424284091871073605186ed0f5102de05186ed016e0734111835900e649b40d289c116e20b3c1698bb9015a29b2111c0a30dda02e40e68121034a49b460941cd814602c43468e2c81631bb460a835900e606944e18c5721923e1c5dd80b1184d0696376883e8243073428191b30ada432414190f6816f1bb43638e110d1e0c1c05b40b9812a028c090822d017206941c3916b09ba0cf49ec8f15044612cc90892151b5102e61168121014606946bf834d017240120d2c22d01d6048205ccfb701720692116c12101460cf4114822d070e08e48b593d909ba3c547d2874b1026073c7858e86847300046f6422d814604841148df1045a0d3411980a2845b028c0908229000223b474642299d4246020cbc3971b010486090807302420d6401f80a30dda065c1a68229153e08b4094823d047237d432a827a847b1bb454f838723de014c8e180d787ea035c32a89c1184a100c61b40d781ae3b7211cc359007e1bb454f831f1c6219542728c50845b38440fa868f12da2dc45b98411081e2da42318b5e84531bb474a8ed70caa01d411441978146065c051868d087a1bb411982bf095e30545fc92671809065e1ac8197045908de5228a5724ce29ba119c1c7204a0f743a5921d10261374848422d8dda36746e08867037613942a28805212108a60dd830f1e5e2c920fdc03f03f502e605c909084432dc424f87010df609fc5a8856116e5087625986550e064002101c15b17dd071e088868d204a14d43a483672631065e257853506ce46f205bc2b7016d05d65378153188502de1108a6e8147025405b80a3001e05d46c480011c5639548588399269237ea0bac0a302ea02dc0008d7b016e028c007934d0323000471440d387ba065a051c0b70146064467e8d8500da394c1d380551fc6143c13980d31ca200dc1cc86371c11064605b80a3038e03ac6c483a7069a01541a083f302ee09cc7f1924d0322080c6398d7f017a0e1c2fd8ebf11ba18fc26790a3210a07cc1644203869a12fc2568c04838f02dc00081c71c560d347d288ed0e9639044098ebf09ba3c2c70641c7814602dc09983a7069a3f8c28788ed032200dc7d2874b1026071c78584dd1d7e38fc1cc8636838f48ec705419180aa0e9c139834d01a623c49aa4133800200dc4768e21070e17ec0799284817b14940e38f05282502ce08a8fdb06c202ca05bc0951afa02dc05180bd026647649894133817a02dc051813302223b6a099c2b7020212fc35a83110e521cb436b86dd21ca00bc0c840bd816e028c0998e3723b2384425c838d22921acc60792551bb600dc3e280a1006e0f743a587470ef640bc05e822b04064bac7004203801e33fc74c915b0a1242d2099ce37026602dc05184bf0d6a0c4439690e5005e496c6ed800f0712439401f81c5035a38b4872800f1c6a387c71880df006e409428986370e862fac5da8c551e06097c14590028323496c3d241339c6e384405b80a3097e003c1c4803f038a43940d680ef01be00dc42587430e8e1ee48178e2d1c3e38c41f08513187a0cc47f38407220103be0078e3481bf0e7470f402f897e00ba069c4bf069a034c2958f0502ee1e5205bc0b71af900be8548139103a01cc01740d39e2a1b6402a84bf069a504c28e852b232e0fcc18640b79c6e38cc07780a3032202dc7168e3503b23844087808b0e96204c0e784dd069a3afa05bc3a71c6a080c0888e110622329c65584bf08ee022c3a587430e8e1d244098f03205e4b0c0e786870d261a24396821d1bb6108401b83e10142034c80191bd017a02dc1758263080e037c09987c90ece1e343d584e10459087621e811b235e4efca2841fb83f64662101c11501161d2479181d787c2030a0c8c1d70322384471681d9870e17ea0c8ce2d021e12fc6538cab1c3e38d403d808b0e961d0c3a388130fe64b6c81792c3039e1a1c345869509ba07646ed8427070e47a490783dd006e028471880bd016e16fc26f822901be07fc0c841d9885204e49e3925501a24c0a0ebc10b0222075c04581d91c69075e08d82091c6a19bc503410b9c2204540eb808a81df38cc051810b01de0c4481586b71c5903be8328e11040638b46ed87b7025e212c3a587430ef63c0c0778e0084074194446410b814638cc0858202841f022c3f5874882170c44815868720ca376c0858e0101161d2c409896e840738448328ddb0842200470041d783ae38d20ecc74300f6387c2258dda83af1d2c40992c51c65028e04a80a28193028409a40a38016028c06481c503b23622064c0a301d6028c0058dc5019205d60ec81c4819336fc0078dc3073e43946e08daf21c61f043f990111b45028e00580a302ea16141c4803f21ca075c1a688dd2162015411c81d9153e392421e8397094e3efc6028bab1826056c231826504ae032460a41d7801e1fd489d41758146002c007800102ea07143fa92471d8905d6000800f072e071425383b70fa605d423e87711d3d05d63b88ec88147002c0e9838921ca075c7718cf519ee3b7426286b302ea028c92a8e1107ba456c4468e71216a028426e85090e82)) (q (ReplayFast.packedGroup 6 0x94499d40ef87523f8c293805504e60d3428e852b1e2a025401f80c503ea4f0c25f906502ee0fcca1f812d249a0c3417a941903f627cc870870e818702b404a8e1101de35f471680ff1c6a030c87290b11c6237bc3378f2c818702546be834d007e030a07fc0951afa38b41a6803f001e030e719811501161d2c3a488131e46030a077c34d00aa01241c38aad1d7e23741f283e3004e034c03385f1098a42c435990df0b3e13cc3a68439029a1dfc7f28f5d03f61c9a069c38711ba0f8c1a68ebf00aa02cc2a39413068a039489b4027870e23741f183e5155a015401f8049000e3c541d480671fc609cc26285c10a4e1714892861f004e00a43518685043249fc39340b38aa2156c7f1836b22d500f61a680550a3a0ea41f98177249a00f2056c0ef21ca0d6407f80d30166025475f84dd015a00047138e291af6043c99b40b381de03fc87280d301e60254059410b894e3f42059c0ad21ca01740598d7f1b0e1ffc29940d381de0d6401f8e110216034c716410b812a03bc87280ff021635f207fc04901de439407983590bc2048407f80951d7e02b426e80490bc243940008e271af6052c71540ff815a0254872835900ba02cc6bf8d8901fe14ca059c0011c4e02cc710414b8d1e0692090c04901de17848728359007e38447198e370242034e04a83870b763afc6be83271bde00dc06941219c5a08cc33440ef81de048404a814b1c524d346bd414b80020482035c0011c4212b4035412181de38d47188e1f01be144c2bb8e0081df025407780eb0cd203be00780f301de000423a8e0e81df0124033812101dd04c627291388243003c7198e11001e03cc08784c5070e022c3a588131c3e0c5c090868724aa21246ed8e2f084a0da4700412192de3802077ce2d1c22045404587491e46075c0078e3281870454973936b0185039e059924119ce1f4c1dc8e4481af473c3e98ce7109501ce039815c81730e5c99840b79c0e07f472640b5871a1acc262800703ce476490f861b0f664294216842b25061c9c3268506807b01541d48273007a05aa058c3cf08d5028e9568aca80eb08ac08780b480e31a5c2eb8fd880db383c7148dd9019237fa033c5f7001e17d2028c1bb22a101260338051071245ac00780a30dda43941a690b1012a0714556806d0092476425c81ed04422da2024c0e707121bb421c804880cf019c028800f01460254259806b80020eec6bd8e290fa611f46ff40699af638a49a58dec80cf014400780a30dda4394077806703c20824337883f1731019e87280ef01be0652028c0a300ce01a404a8051069a1bb4035812100da4f9c725406d869a04c2035c4b300da3c540b3806b1bed01b61a6806d1b3e37340dd93e703f62be2036c2291bed01ae7df83991ca101a6033805100d9019e7198051812a019c3438069007e028c37680b90b762a7c830838700a20d34556916b11ba10e427b83e316de3d5c327907f224a187c33d919d074e1ba40ed824f0a5e0d12028c0510002028c033868f0d0e01a401f86ed017216ec54f8387015a04a47d4807100ea052c0ad82711eae249c3d982d925fa06340c18e251d7e479c58d806b07c62b5c055825104aa4c82056c0011c1d019e02880a300d202e41c380b1015a01541a6916b11ba13dc1f1806708c602dc2289354816f1aac35e80bf0ca20d12033c38711ba0f8c2dd916b155a04a401f86ed153e247c7d4843920fe019c5b7892710be063416c40ad800200fc37685bb153e02dc25c84b3015a310205bc001022e12cc1db87d31f6e25bc7e58da08163028c034803f0dda02e42dd8a9f20c20e1c058834d155a45ac46e84f707c61d5c36184630c16185c33c86730326248423c8149224a469c97e852f074e081c1a240b180a2028c03480b90b7603cc05884b327ad02c60008dab1b6a0c1c10e4051814601a401f86ed017216ec54f838700a21a1c3478e1102523ea403880750296056c1388f57124e1ecc16c92fd031a060c75f91e700d60f8c0bf80ab04a21c7c37485cd041901d63768471111e121c13040718d0e1bb424f86fb0dfe1bc42388bed090e3162028c0a300d200fc37680b90b762a7c830838700a245ac46e84dd09ee0f8c0388591102a40640588fa518fe320435e4071870e45ac26e8aad0dda384418392a7036a504c0a6815902ae11c47ba819280a3387c05180b900d216ec01f86ed153e02dc06b838700ea12e40ac817508c60c9c8f784dd034a36fc0288070834b164440a90191f4905d60d28c5680eb01d462140d7a0c21bb4708830702ea102c3618679039a12e40ac846301ad07365f18f8902a209aa0bac203188502de0518069007e1bb405c85bb153e05d424f803f0dda16ec54f80b700eb16ec0d28129007e1bb42dd8a9f070e2dc416582cf032638c4609807300ea1c4431388cd063e470a05bcc570e0202da0bace11060e127c83086ed016e1b0c33981f304fd02de62b8bef0822055c4e140698172028c05b80690d1a1a1c37681750002388402a834d09660734098cb090261073660286ed099209c41d38485068104c60fd9412815b19547124069839a028c37680b902ea02dc034834d015a49b4259822d02b2055c1118131243a19cc28586c0845b504c1a680550446237490e836b06e2142c0be83410d823d8c3be86790779088e31d8f430d8102b625980ac80d3) (ReplayFast.packedGroup 6 0x7c9c6808f019e4da4921938f1c12392c04880cd1f7607f43ea8e510776037c8e340cfa71a023c00f938f197e37dc70493891ca2046c057c08103bd023e9c6808f003e0e2c2c080ae811f007c04780af9c7a033c963408fa71a007c1a58ef909ba4e3c6fb8e09006a06e48a3876b1e4e48fc0158e50803f0ebc007938d27fa042c021941511fa0754a048209271e048406b8127015e023c24f84c502b63ff42fa801f05e60aac567408f875e003c09781fd1c8e023c70d412f9c0a37f4047c4a7011d0486a0a93fd03aa0ebc02188fd001e2af42fa86b301ae049c2628ac113ba02bc55b8aaf0562111a085d38d27fa042c874810102420ebc00780cd0eaa38fc0fe8e0282431d5471d408f96262a9c7fe808f0b46279c1578b1682174e349fe83af001e5024090810b1c7d04b600586ed153e1c2a090c4ad11f1046e6fb91c7037223e2073c3ab01cd045602392c88193346c68a80c91a31035e1c68081074e10a41bf857b018e049c25c90df0c423fbc06b410b9be24e2470140ff8ad235d2077c59b16a103ae1cb8d2281cf1b642f085ce81bf0e3c0938fa9277a12e4214808107563fbc40380df0a3503961cc8e3e81bf0e3c04091830afe0ea409393bd09723ea41b7880707de132a06bc3ef06dd034e0b088d5200d032e021939301020e9c214919d06963be48fc84ef0b06049c25c867505dd03161c387cb03660d2c00c80210ca60c9c7d18234818704a48e140bd8002355a05ad15b22e102ce3eb92d51dc102be11d83e50c8101666098059132d02b632a8b9280ef0fb40f2407389ba14fc4fb83dd082d01ae1c39393216e006c8ad837e80d304e497e4063920a1f32024c34b216e13ec9df856c807b0a54340806280134f043ea87df1f761f4c7db87d1095a1d541f080e30332401c20d80090a7e110c98a401f875e387400f8e14805f38a40078e2680570d2c77c84ef23f20e2c04081b3046a0bf405f40278dda005e2f0800a8023012401380110056005c8728007070e0d6475f84ff09de155c01785f3000e0e1c1ac8ebf09de00fc19383e300d213fc2ab802f0252025401e8117000201ac9eb8d7a80d7000424f84b319e2276a034c12908523ea425c83ab1fde1af201ec0951afa00f48728e32807b0d6401b8ebf09ba02243a588131e163802017c3110d6e186c26287270c9e207a00bc017002200ac04a80eb0cd2005e008802b002e23b4016c0011c41005e008802b1c3e0044872807b005a0d6401380491c6638b400b85e1005e409471a8ddb08961d0a016c0110056025401680eb002200ac01681170002042c8698e20805b02540e98d7c802f38cc71682331c6d004601380950092019c03b8011002e02b40754017802201dc04a80eb038a0124013809500ee0044016806701d6001c2f8803d002d00b60088077004e0254024800700d2071406285f1005a35fc0cb82e280d3025400880eb00ed00460248067004e00442f88077012a000403580b5015a01a2035c049002217c40e280770022025403540118092019c0138011015e0c44003838702521adc0bd91df0c3607641bc842d07c613141c39255089201ca057c077002201240338007016600f447688771c7100b61a680550a3a3d8c01f802d015d02ce03b800f0092019c0998077000221dc7114011804e0124033800f0022005e02a83a904e6005a008c077001e012403381330002025408b8011017a129c05940bd8002097476640b380023efc6f6407780ee19a200bc3a91fc6149c2e2834d00aa1474188803f000e03149e184bf07de0db4a1f86a50f2a005c387828105e902b61c38aad0c3501de0248067004e02b42f8838900ee02cc02480ad0be201dc0e28e1e815b01dc0248067004e02b41c380b38c362ab470f40afa1a20bd203bc0951afa01dc0138049015e17c405991d91c5d02ce0248027015e17c41c4832f007e38c471a85130166079c3378209035a2cda059ce35065e037c05e40af80ee01240338027015a0e1c2fd8e2e80ef0e6c0248067004e01dc2f88277016a02f203bc07708ee009c024806706220254003800f015a0e1c09486b702f6477c30d84c507c60de42168449015e01ce8339363019601cc3878fc5183502be05781f10e4e09e416f40778092019c01380070166030c03b80ad0be101de059811b06221ad4475850903ce01dc6c5928305be04dc052822e81870e6c013804900ce02cc05680bd9c0238c46f7807d1c6902ce1c3843e815b009c02480670622001c13b80ad016638bc25f86d91c5a32b49868ddb084240941f088510e9204bc791883d287e125c229843308622d0434393bf0e4d02ce0178e2e815b02b4832800f1c6638c49868def09ca02ca056c00f015902ce82c8e00815b3b7c0cf8edc8057439478a802a804f02b401380b3015a009c06180950092001c0078f150752019c7f185c501a603bc01e80bc81a7384c4768d78817b02f40cb8d7f1b0a13e46bb40bd81ce035c71c4027869a01540248387155a3afc01380d311ba00ac03383e32162437c279814d1fca3bdc7f1834505ce0e9c0d140b3838a00ae1a6803f0092001c2f885f30166504c072802b0ca2151c05e916b06560dac1b68225249a3d3a015c34d00aa3f8c1a282e7005500b60e48f15069a015428e8f63075209cc295803f01060be40be916b06560db40168f4307ee)))) (q (q (q (ReplayFast.packedGroup 6 0x52433181688127328464e80af200e224470a4079805a00bc92180090716020400b801f1c2e32ec65b8e0702de15d40598de1050e041415a8e4f024e02bc2628e43094e288a017c02d0012007c03c8093192e37a464c802f015e473c7024093802e5024004801f122e324464a80af115637ca03cc0172812002465d8cb7015e22ac721402d812600b40e0801f00f2384c70180b70fa61f643ea8fb70ef21e1c7dd896f042e0a8c8d58005226102de00f8009012601e470185751c2600b40e083b5239e40041ae835f1c7239048328ddd207e401c14381e280f3024c016838b0086007c96384ad0fa61f9c7db81411936327c03c8dfc812700b41c58043053a066c00f80931c0637a401792c68127007c48b8c931be2323c03cc1c1003e12b49638ffd0fa61f643ea88710f0e3eec0fc402d802e381c00b802d1c2e024c03c8e3a805b005c00f819b281237d401a8e3b024a381c0b084ad258e3ff43e983051f6e1db43bc802c8127007c2dc8e3a80f3204c3ec92c6805f1f547dd87d30eda070401a80788013002400b801f075e44b426e8b8d03220026004838f075e007c2c280170be20204064924301260e6401781c122fa1f4c3ec8fb70f0e049c7fc80e5042e07f400583071bf900be0498399019205b400f8017000202dc8be8b8d1ff24af43e981b71f6e00ba049c3af00120324921838f003e161400b85f10102024c0e0812701a6039400580b9076a1f643c387a11c3503961d384291f52467434392b681a7070484f880e819300241c783af003e161400b85f103aa502444f889b024e03248be8523171a1f4c3ec841d09ba3edc3c389992586085c3438fa908e2002c2628f870dfa2c92064c017281207540048043075e007c2c285f1012604b400480170126007c1d785850be202440ea93bd063e0c3c6fc4093802e3932004c017001203941da87d90f0e38fc71d81c10ea2380a004c0930192066c1cc8017003e12b404780091c2d0326049819b003e12b496387d30fce3edc0a08e1a8127005c00f80931c7e45f43e98fb701f6073a049c3af002e007c2c285f128120754049801f1136227c25692c70a462c4c3e981531f6e500c4f64093802e007c96387d30ef2024c6fc84e5102d02460ea821a808306cc9f080c4802f005c9c6402fa58618a4017402d92de46ac0b88687114d005e06980410122045c000801f0b0a0ebc06483b50fa63edc00b92431bfe383c4b7868f0016178471540178082024408b801f01920ed43e98fb70fce034c000802d002e050406bc19b1c1d034e0208091022e14dc000801f019205b41da87d30fb23edc3bc87f31bfe01b471440c98082024408b8001076a1f547dd82d11bd902461a591f9008208d4020834b225e024477c84dd0126129c90a801e812302e477c84dd003e0ed43e98fb7039e391a020d38d01220e3c0408041074e010c1a58581064e20bc19488a309de032429088890a5608fc124800703a208142e880ed0ad5032602080cb0123010404880bd80860e2c015834b030a0c9a049c01f1bf200d40dc87751c150246020801f0b0a010c1a5838b065213fc277832701020e9c7a183e70b060f441bf4041a73e00046bd8091071e010400f81910732049c7d4868708c9024602080910322000406b40918716000400f8585075e140c4fb83dd033603cc1da87d30fce3edc0488e21258a383a048c01f1d9221d475a406d9e1625bc3148855253e058c0174041a73e00046bd8041010210a41d58043007612e47f780ae80834e7c0008d7b005a0e2c021806d0081023e00f83b70fa61f9c7db8140808312b40008ded037237fc000801f00821f4c7db88711ffa25bc71583050d0e2aea036c001003e16141d785030336266407983dd076a1f4c3f38fb7003e21d4707404180024b1c7104017803e16141d78529002e3b52017c14f0a31007e00f802f017a00041d7800f005e007c94a804100da43a463382bd1aa6040428484ad02be108408c8d30808300bc00f8d3b003e00bc0208d5503760ebc0078d5901223512020c02f003e01b40218c67075e003c6ac938f09f626640208d53279a456c6a685e71a8a20dc6ad4041805e007c1d7800f1ab24a548d887d30ef20102036c3af001e00bc00f8d59252a34449d58d44808348fc6a2402f805e000400f8e26805f000400f83af001e0104017806d008650549e68e93006606840dc80d31d4501b601780410002007ca0a80c91bd900be1d78001003e00bc020801f075e01b482d808e80db0e640208001003e4e3c27d808f076641840368abf21b6179c9fc8dab1b76368425983bb060e07f4924406d873231f49d58cde8083007c02083af000200ba020c001003e3884049810b21d201041d7800f0002007c47e811900d9024e085801f0002024c74693891d3d024e021800101921d54089810101263a22064c0010191042e1d7800f0002007c0858ec911da36e2085c01f000235ec1cc8001275623b474f40d79bda03269c48dfe811f000491e8da12712366a00fc01f1a4e007c9c7808f271a0ebc0078d29075e003ca0a820927fa346468b8d2503fa06ec090408f875e003c00f938d011e010487488fd023234840648d28811f007c9c683af001e4ff404740cf819e35a2047cd290732346468b8d2503fa023a067cd3f1aca3524048c161270d023e0dd8ff8803f) (ReplayFast.packedGroup 6 0x10c06988fd21d203cc064819501ea0824089822b13f5041e00880b307c210840838135012a063408041358142010c47e80f3026a037a080c0f303360402125c0bd005a04441f080110166038c34e9024848306e401a8fbb0ede44ca11fc031073e107c8678089002a3c1a0abc5792392055a11ec5750a6908ee25e941a809323fc00c8f5b06aa17a408590e50742225c1a18341032212f402442398bd6131c8c242379e4a20c211ac8ff2702006c0bbc00f098e12f426183a5070a057c2bc90cb234e08d40ad815302ee08cc0e287bc8467003c1d2838502be15e427d823282ef057c0bb8579001e0e948e483850a4e08dc0e2920c846f14142d38f7b05aa4304889905107aa153a11ac3c3001d08ce15c85110e3d06be0d7813e845f1e8c0ee422d8db207740b441af8d5a003c1d2815f0af21c143318163035e4fa2114d0c90a0103667c38f2f133102a60cd838b01020bf41d5811902724e4421a83011fe61e047a08295015212748338b4101a2036401587f0844b0f84176422387024f6a110c88d0d1a12bc045874b0e92204c791906920f501ce1ff8072843b12f41c083ab010604e49c88435235e0bf47f98795267607ec00e801701a1086e08883e108aa40920fdc3a5098607ea10cc3dd09ba1ef2108c521024108367c38f2f2419082e9f38207878e07e2102c57525f5019627281bf00c9080e1f68aa083f70e1c041917103a615fc0ac41a98f6e050c0d441f989523c420fac3832305079e27290ad1e1a4b9a0f2c3c51831078e0dd88e283bf01146fa41d781b60f7420682dc83a7020c217837e83a3173c19b91fa825b099c09641c587a207120e6c00f074a15e40af85cf070a16ac39487230a9209f418a41c98f761f0a0e2d201050a0f9a0dac3dd0ac506ce21484b5074600240d290cd1da1045e1c18116836307d40b241ad8f06084a0d4c429096d069625a842907f248d20d1c4e51899068662b891d0295067e3029116833306641e183c717f1066661083c517ed065e1d18f1a802f0d241c09097002e0ca20cad0d90476190c4cc4193a0ce410a093cf5b024e046a0c8c4c307060f2204fc09f110906369628697164106162728035037e163a0b7d36f02dd05fe02281a882fb00cc8ab417b801e009a090c349024105de1bc81b082eb0e74808416b89e2003a0b3c15f093504b6096913482c70ba400741618ace003a097c12f21e5057e2ef800e82bb00dc149415987ca22220abc3890c55053e2d0859281b30f4c06c40ad895e02b20a5d1a70d8105067c38f2f13ed049e7ad8126826f0d04024c5252136012412281d080ef131c733407592220f8407184a100ed004e570874b0e8e1dcc81783330eee004c01c8074826722344f2412f870a003a096c3a5001d01f61ce807c824f01143838349212e0fbca07904282430e841a193ed0032425a08dc3a10692410c0228707212e13dc1e783f704aa14bc611411789824ce2085c35509f61ef2060c4b50181032e01780cb01ff026405e40cb9afe00be017807901fe026405980cb019e4f7405b912f0201032e9de83dd016600cc07185b7019602dc02681990e721d3c080924301e61e9c35080e4820303249c480de81ff00bc07f802c8013002424a40ff80f234347ad80fe81f3050c91a4001800220fa07ac0010cdd03ce0008e1081db000465540eb800232b2072c0011bb5037e0008e0081a7000471a40cf800238ba066c0011c6103260008dee817b000471640b9800232a205bc0011c3d02ce0008d1e812b00047194093800238da03cc09b002100be017809900f2360c6868d77011f07f4066406d9a1a01b46bd4079813600ba036c04d251100be000802d1c62000404a866f019a347a016c0011af9007e624890d03d1005e30282108017447414b90128013082c24940038ac60d5c57b88c31195000600083af002100061d7939d001200040018d1c8013002400580031a19002e005800301d6348c8e784a70fa61f647db87790f0e1fcc0168d290006317c062801f239e1f6c2538c631a3200bc2ba819b02de005c68a8425050e041407a402d80060cbc68c801f03fa484491f929f042614ec036400b800603ac00f8d231a42128c0478d1b0336346490884dd232602ea004c0031a1a00241d38003003e16140058429005a024c24f8fef00f202041c591830afe16140ea93bd015e42140038c65061e31a2049c009001600b4001801f0b0a00bc03cc19b18be037a016c00318be00aa005c003001601e40cd802c80f3002405e802f0006002a017c003003e02ec68c8ff71e1500261c58081074e000c00f80090852049c7d4837f0d0e15bc2c688130fb245f469440098012066c001800b005b000c00f83bb0fa61f9c7db80170282348200bc0031a3500260018017001212b406740098006007c05d8008802f000c1a58ef909ba0024005c4ad1a410026001801f07761f4c7db8f0b242a352a001c3af013a000c00b8001003e16141d7802d225a1374017924301e60ed43e98fb71e1637fa001c01f0b0a005c00483a9071600b40179061248602cc03c81c1000622ac7024003803e0024016802f248601e40e080930b0a005c1d4838b20c202cc09381c1002e007c2c283af01c62284803800b0e721cfc0338fb70e9e1e1c262896f042e000c07c40b3824e020406f93bd1f52403411f8007100e)) (q (ReplayFast.packedGroup 6 0xd240278d1d0a5a069a0a9c3c90472054c0ad8d2b03d22e140c441c983ba07240da41dd82ce15e40af83a52196345c00d88ff03aa34940dd889c83930e940af8579239207240e8c38918be348435f88928393059c1d2888d1a2e074469580770d6a07248e641d182ce345c9a987491e4615e40af838920421a1c2d593810393346426e81e31a4906d60a58d0c83431bb434686550cba06820d7c1b52371066601890491c5608146ff4191a15e34620c6c28704a901ae7ad80a700d607c205dc4dd15ee02ea0c1c81520321c5a0b5c03b2225052e06580990283003c06941138102000a07ac5b704ae012a065c085019602640c6407f8f363762025c085019500b67038f5b01bd000e0168003007e36140258d8700fe35ec7ad8d830ce235da03fc02d0006012c03f8126809700b40018f5b1b0600b41d2807f1afe000c02585e5098e0e04787809b069234340e080f509ba27dc08990650f3635ca089cd7b00fe35fc6c088c3268503d668681c1005a03d44078fbb0fc23f0c2a2840f0822066418f8c3a81eb00fc07a8d848097360c6c4865500fe35fc257803f1b0a1a34001802d07020504025850b034207940a588f507822432025c38113ee410c03683c1121a012c623406d923a310462b91a723c1012e31d814a807f01b403f803f1b0e057c2bc802d070a000c28485ab02ce23ac1d28f5b0e2a07ac849804b1b064ee468681c11af235ec0b581131b02230c11783ed161a2f245ef8183053e2eba089c3a509761b6458981dd232d01b603f803f1b0e057c2bc802d070a000c28485ab02ce23ac1d28f5b0e2a07ac84981af1afe12841168d80807f000c016803f1b061c549dc806c80ff10f403f811281eb3c2c6bb407f805a098c07a803f00fe34346c181c11af60e0c00193dd01c636040d48d89028219545928253138105261d2819081eb00fc0168383000617940a0802d0bca362401f8d830706000c639865501ea23d41e382071b0201141eb832681eb0f14016409187ea0fec30382450cc501fe0488d8900fe360401683a5007e360c1c1800318e631dc2548655008a0d240a09097180e20ec2304091805a0d2497f407f805a0e946398c77096a01fc2f292ff09961edc36c83ef0292074476086af0e5101fe01683a5070612d403f8349079101fe03f802d1b1200fc03e8d830caa000c6398c77008a0d24821909709ee3e8c1f188bb0d7a3dc203fc03f1b1200b403e83a5070612d46398c7721fe030422e815111b501f67c3926d21fd00fe0168f5b0007000c6c380911af601fc6c1807d1b020fb40168d75037603d42b18357007e230c5799199180219546c485e517fd03d603f8d831aea01f46c080911af634340e48910800702446bd807f1b0601f46c083ed1aea00b42db851321c6000c3e187bb1a1901fe07a8d0d21ca3614016835507023f2426e809100fa158c46183dd1b0201fc6c380cb083e35ec1f6839b062e44a430489010bda362207ac07d1b0201fc6c380911af60fb46ba804d07be4a3a03fc0f51afe01fc6bb40f5805a0316261822280ff01fc01680911af601f46c081071b0a15d43e381e680fb00b403e80c501ea361a062cd75005a01f40808d850b4a3624065823b263501f60488d7b1aea360c0628d8700fa35da062c02d018a079e04d8d0c818b35d46c181bb03ce017401a81d5018a36146c182651ae9031639b80c483cf079c6bf80cb1b0e35d401683a3085212d41118d8318e631dc0f681bb04823614272826103ea26041eb857f0ac644240ea8aa884c322c445c888706ae47aa120d3a102be22e20f3c3e11af202446bd8d75005a026c25e8d0d009a42b439c8fb7048236140f392c51b06088c6c342419aea02446bd804d215a1cfc3c387390fce06e401a802d0202360c78b87a11b0e362409782610db235cc0e68421021a4272062c15f1b06362409f870a812335d41318d0d012231cc1208d87018a360c0df802d06924bfc0ea8266848300bc04841138196361a048c2631aea35fc08980908477202c79384668227343401680491b0a044c2f185691b0d044e01683a100ee36241a483810476360409082110a1e361c2b8839f02261b3c3ee4091805a0d241318d0d074235d46c181bf0122075411c8266812336146c18d7509ca098c68681bf005a0d240ea809104ce17946c381cf0482203a133cd83005a0d241068afb1b1109960288d7684c7026c01642619b1200b41c091be84bb05641c3857f03a5095e21e804284ab15d42dc84212855093e285831d1f4108c61188590849720640ba418d887a063211ac4dd1df108ae42587430f721d2c3f98813006e043c03d85710b7e0e74289931f25b6073c87190dd1faa16f433683cb09be138c178884e8433439471241959a42026c05e418d8b6e010a0b9c37f0c42057424940d58c2a10cc0ae80d5092505762199410826b18642c1871882330c1c5c041138fca202c40d87771061041e2bc815f046a088a080c5e9070a0d5411d40f5897a088a052c1290d7e22dc8c3409f870611aa037cfff0e8e40bc3a58773037208ac04f40238746130c2148fef00de001c1c1808324aa04748b891af278e029431d83e31da2007401188a50c1a0ca204fc15d043205ca021c0bd0496034c00880b3020e039408c8043012a04041f08113258a0634407841f205e033c04f817c8087) (ReplayFast.packedGroup 6 0x47648a484bf0746480c2f58fef02a21cb42da831f216a0c4c881915a807b03fc0018e03017a00242d28e3b013634841c080691e564f140fe8e3e8013002405e8e411c0600f403e838502b601740808e3b038202bc6f881d5271238fc0af8579107102be05e83850a1227dc79582c303ee38fc0b1815f0af2059c36f891280fb0024701803d1c7a02f425e83a30136348401880bd070215d4044874b1026162c26e80690792410c6f880fb2712178c71f4069817a0d541a48e3b2092388201ec009017a00a604c800280130024005c003013203ac05c804b015e034a004c02903120e8c25c84290012002c0a3814d092a495c1a49268801706241e280290972002c4848861080e240a005c189078a00a40058383010a00f4060812903e622e201ec189078a00a40058085097200f4094814308d207cc91a88b310ae06740eb403d8052002c0c483a30972495c31d83cf069206cc80a81a50dbe04ec3618711117100260c4800b085212e41d18fef070602141e4800700d207cc0f8812901864c5c35580b100120f3c01e400987060e8c21480090cc201f44c940b189720e8c1c183c9000e10a47f78147092a0f3c0c94069916200a201ec6ab010a064c0f8402983120e0c1d184b908520dfc01e857f00d20f2400385c3246a124c0a1802880d300f40c484b901360d240349053028615941eb8321007501a625c803d0312088c03e834907460e0c214837f0afe002c7f7808500d207cc058901523e6031c1268980818f201c0b24069870612e409480c300520934768403d801606241c184b900d2031c1a4803c818f0e8c2f783c880d306241c184b9074610a41bf800b00d20f2400380d5018e160c26a84d10686006419440ef88fa06b2063c38309720e8c2148173018e0dfa06ac4b90312002c01e40c78c26057407c8028807b0e0c1d18429007a05ca034c383074610a40b9834f007b035409a8174805310a41d18fef01dd002e01491d9001637f40c484b9007a01a46ea81091c1a0c1c21480c702a222bc46f85e91ee201f446d40c7a62e21ec2d18868805347640058dfd03120e8c25c8e0d060e325c2148fef07060dfc9d080c70c4215ec014815101df15941e7836e80530e8c1c1842906fe325c7f78191029e03ba005c18923b200f403483a30706002c07b80292742031c72a8e1b1bca1b9414382f7034d00a6005818923b200f403484b9003603f470e8e1b0052088c54f812d1c2d00a625c816102be00a400d91d9031202140a88f9300fa4324799855d1efe22e207ec18923b200f4034800b01fa057c08c82471bcd04660c484b923b200f4034800b01fa006c183811910de088c54f8de1025b223432a887c823312e40b0815f0052006c8ec8189010a05447c988af00fa157411481ec81fb39546f2830710de0a1c0a888d081ef002c0c491d9007a01a491a813d01ee046407e8e1a8233057c09640fd9caa3794183886f050e051446840f7801606248ec803d00d212e421483832742395470d8de5050e04240d38151264e28b201ec383074603f401e82fb2469002e8ec818907460e0c2db820902aa031c07b811901fa002c09c923481ef0e8c1c1842902aa0dfc8ec84b91c3a07f407b8b39166a053c2f480c1167a01f40a886fb0dfe2e0a07bcc9d08520e8c7f785950b32166c07b411980d2046405a8de6823301a40c483a3070610a42db820902aa0dfc08c82870212069c0a893170b3627d20d3c429097206241d181a716922d1c37f8b4b029e2d320d3c18907060e8c06384b908520dfc7f785950b32166c94880c1028648d4372824922b504661d1838308520dfc2db81fd060e069c08c85951661069e1d1838308520dfc25c81a7029e15842cd927704fd069e645842909720e8c7f78191a2b643fa0aad1d9070610a40c881a703fa0c1c0da88c5115223047b881550182232416282a7117906d60fe8307117e208c46041a783fa23142f4807d1c2e195446341918106379c05a8e1c831300449ce4175a02a069412886e482b7026c69040b1881602c2056d09f0eb5025e2a3854c807f025c001401f803e06d469181011a4a00fc69080ad025e34a468c8111204a42bc3a58d170fe61c540ba8d1c815b06d401f8d21003e348c0808d25097a056c69480ad24060d2468c847d04963472056cd29036a22340808d251a56346410481fd215e02b40f08d1682b700fc6908d15084206d4446801f1a46040425e816102b61b640e68687041d056e0af8d251a5604fc39a403f803e348c1d181b518c6317c21491d91a36346401f8d15050e02d4694942502be070c46b40b5806e07f4855403f8712020c01f8196803f0e2423b801f02b60dcc1d283a11a52347405a8d210986047492a917121be3e2c46183ed186234aa0adc01f031210bc0ad418998c6317c00f8083219600fc0adcd21016b1dc40da403f8712130c05a401f9a2a007c68d81b5021e109401b87c50e863c0c7f682871a31007e1c4801f02a600fc0ca415389863e9a01fc1c9029600fc6948477111a054c68b8f5b11d6046c69283dd0fd234720a9c14b007e0644694401f839234a40a985eb1a561b3c1b98477071217a4692814b007e19542548771032a130c9d28f87003d054e0a5803f18c60de40e484770712074421e888d1d5a054c0e2810a82a70dcc694837906f611dc1c48d2502a6))) (q (q (ReplayFast.packedGroup 6 0xe843a38fbb0e961cc43b98031006a393402384c300e71dc471f404781a63d6c6fc81b906920e041d08cc319820f248c4877101c638fc0bc8129014e0f8c023847120e21af200ec0d3098e0072036c0051c8e0054069810f07024f7407180251c5239341a48f5b002637e2034c5eb006f01bc9ee8e28803b001472380151ffe1d0c3a387b91f76244471483a11cce406c72640159a3201f40348d1b00e6349c2ba801d0006317c63180b3002a00dc425874b102614f469584c100da349402885891a2d01b60398d27016600541aa82230f7a3d94694406980e6349c2ba801d000602cc00a80691a420e0c261917125e61a1c0c1858c80d301cc69380691a5615d400e8535000501a600e8003000a348c00a91df00d10056004806d00e601fc693807b1a5215c40028d2309860e0c01b8fa51fba1d2c3a186870ef6495468a92f1002a215468c407f803a000c040807f032902060ca83dd006e02343a48f2321160014691407f803a0444001407b80da00140398d270012318c62f8d2300fa07ec68a8fa50e8601ec97f83491a32061c68e407b8012318c62f807d03f601b444684c307ba01ec69283a5000a348c6958f8709521954486845d14b101f60028d2300d201b203dc009074a001469180731a4e178c03b83551eb605246958d171a4208dc8c04073803e02ca037c3a106924612036c01d000501a63b88d20807b3e1c14d401d81320022005c1fd01dd002600880b2800b002c014801d0016001404d801f0e8a002200ec00b0136001400f8101001212f400e8e250e2a0d240ea94091bea480c8c0820d1c9e1d2c2578787162a48e437e821a803b002c04d8005003e007401e8e2900870b0c6ff403d80160e8c25e80050692461400381012406083400e870707de228c04d871503aa007c0e08009087a22540c587bd15ea1814297930112b900760058005097a05841a4812f0136007c0808009003a1d14712401d83821d1403f40058016001410e888d006e0074004808b0e961e1c0058005043a12f4111809b007a088469585e50db2010c911821703ee0c14159919702860bca021c00b097a00141c0803d0136002410e801d044234ac8df83490bca345421082231a4a022c3a48f230e8e1f7c3a587870376345c022804303ee0854182902b0d0e114c3f6882b00e608c2021c6d90bca210442185d106fa15fc06881aa807b00240458747205e3eec3a587310ee6002c002821d097a088c01e818f1bc100f600e800b000a087400481c120923cac0fb803d1bb206642f28087056500f60058005003a0e041d18349278a00d61a481c11fd2003402380f10686143c2a0854309ba19548218dfa803b002c25e8005044600241c0809b1a4e00747258031011a1d1c7dd90411c4e0d249e28e53041a48b2002c005003b04440044005800a00c4046874b0ef60074728800b006a3d6c6fb923f1c1100d600e80051ca2392c1618e08803b001400480351ffe1d1c817801d031e379200ec005006a3ffc3a3902f0012002c21e801d1c36038c1f09361066638a40938df8806b0014018800b097a0e8c0048571006a10d409c84991fb63f74346803d0b4a007491b8e16803b002c1c08083032e0e8c25e91af001210f4854819f003a425c068403d9c3a44741134035801600f41a48571006200247ff8fdd0e961a3440981cf09ba410c01a8de71ba616942728de0807b15c4018800900163f74346803d1c561694712808f1bfd00f6004857100623f743468fff0e8601ec0058f1725b610846f085a51bcd0016005809b1a4e34a42b8800b0136002425e8005027204441f08037038e40944cd921b1a561d1c26e8d1b0b4a207481790a90176036c980880922090016005809b001222340028349011608843a58d2b102616940e78f690175001668a8421111a15c403d8d1d062e0e7496d87990e861dec046800510523462005c03d01ca002c00180df001210f4021800f20ca025411e8092807b0044059800b000600d610f8008801703d406983ab01be052c04a85750012004405980b90016127c25f809320f6203c7dd80230056458c05b40238716052c04a80930d1a10f4066806701b200040d08c5700da18e44cc400b8012052c04a80f501a6020406f8011016610f400580930d1a0e2c17e8023019a019c0e081850192066c0bf80f3164e0c1c79e8bee8047037c00580930716052c04a8575001241ec4078fbb01ea034c00880b3017200ac05b804d0046049491990ad0191008e0058093001212bc06f814b012a15d483d88111e461a3407a80d3002210f436380f316da0ec40f780a901c9002e1c5814b012a03d406980df002202cc05c80eb00160c440929233019200d40dc8051019a178481581690d0e1ac42c784dd046a26642a980e706c641ca005c0f501a6419407280df0296025400480f3021a0632004c03d0016008c034803d001201f41c185fb097e026c2d28d271a3634940378d2903520d248df406f90961d2c3b981311a2e204c6308c5d0456073c68e84dd06924d8a011d0c3007a002403e83830bf6169470b93611c4a0d249e2806f004639346fa8de1016a00b203ec03d00120764079803d021e00440599361004a038c05b80cd070e16041a58013019101a6042803d0852002486f91d9023a01a4072814101e602d406f4069807a002421490df0d66) (ReplayFast.packedGroup 6 0xfd44c98013001a008c00080110bca4eec003800f01360052003c001078a004400383a5000a19540138cb504ba117400f8a3e804f00041e281f8804700041e280110bca4eec00983830ac647e41299301000605348b88f67026500861f18053008a412a006c01b002600140088001074a00341ab831f064600ec01083790afe45bc04f814d2212008c12782590c9a2d0a011c011004215fc00d8001074a003418f8379013e4424002916f029a0c8c0098023004d003e0078e2a804f000400883a5001a0c8c18f8005105a20840c08164804744247a68a9f24b6024435b83db23ea108a010c00100220e94006835700260c8c01d831f0706006c8e481d3233a10ac2168b4103aa0084319850d0cc6134c12282430156016a010c0050022004c0278001074a003418f826d000200441d2800d063e11bc88484cf14ce007e44680288037004c0008011074a00142bc815f2392432c215842d00360d5c00a801d003e0c8c0b5401f80020e0c00883a50af2074c0a5800302be06f42d5813f08be116c44688eb03aa04aa00ec013000a38949ee8e4280370e942bc90cb25fe058411984570f79004e00083490022004c0af81488027004c00d81128027004c0008349208613dc0229097000a004497f820d074a228c00e815900aa001c07493e100b1006e0008013008a425c1a4904309ee001400883a5114600841a0834327c2426c05f82510986020c1f1801100020e9400685c5003611a435e8f71111a21a200dc37d06f6020c000838308e21a140948f48802700041a4800500220e941c1801b23f2004a00dc01f06860074293801b0da5007e00c80570652426c8428527067d0076451834106864f84293815880270004008800506924bfc10683a523c6412c029801906820d0c77a85272212000426192f3036100460008011003a007c009802f0002026c0218014803f004c29b8001098600141c1807906921c1c08d801503aa007c0e0895c803f053477a8f4f085611b2009c013003a000400f8ded1eb6389200fc001098600141c1807907420d2400a83c9003e008c7ad8fab006201240158dfa8047046c6fa401f8692412c8c481de802700bc00e800109860e0c0b6801f00f20e841a480150792008c8f1904b231200641a180e3099e004c2ce92f31c2d008e00e801f02da001401180268057038c25486cf03b63d3c4da402780f2005401780e300f200540dc83e30002130c1c1834907420f24003816d010a004c01380311e9e0fdc0158551184500c61a483a106820cfc00c809680570e841a488a300d6255a013c00109860e0c1a483a10792075438385ef1c2e3d3c08b8129111a24aa011c00109860e0c1a483a1079201e400a80050bd208e472181d50e0e393ca0481db1e9e038c3678966803f00bc01c800109860e0c712835500460f740138e270432029400f8e0f01c6004a013c00109860e0c2b880891fba1d2c3a38687102640bc92a81cf1bb2223426e80a115ee05f400a402380020d54261838322e2478c085888d09ba4cdc713401d803a00bc000809b26c2005200ec0010023026c00e400f800a4f74724400980060264000c0050022000406980f501390006015800f004e000c00481c10126008c05e8001248603cc18381cb042d0006013800300120704007853700ce00440ea80d900022c92013c027005703340678023017a0024020802a804f430c004400f801205ec066800f2186000a007c17b019a009c00480c9037e003c04a80df03461dcc39f9006804f05ec06680cf004602f40758009248603cc0e080df004e03940b7802ba7ba02da013c009084a041414380ad1fd9008e00280cf007a037c002802301260044005800f004e033401580950012066c48b80c88057001407980df0022002c0078095019e1a5c4b788111e460892011c005019e129420f80110016003c04a868d001200cc011828d0005008e00280cf094a1bb4008800b017200249ee80b7075200ac011402da0b23812006c3810791002e01b801d001615c401a8003002a00c47ff8fdb1fba1d2c3a3868d0f0e1dcc7dd8073005a3f4c91c87590372084c1008069008e05c40068fff0e961e1c91c81b90e8e3eec018805f04d2084c10085710ee63f4c0398fdd0d1a3f6c18487b101c21e4a023c031008d01a60768cb3198e169465c404784be0c243d887ad008e001465940478f2647dc06e402d8016007401a80030ae200547ff874b1026162c3bd80311fba1a3401b8047099a137c42a802d019237cc6fd85a51be9011e005801d006a000c2b880151ffe1d2c409858b00623f743498069008e1fdc036407383fe06dc109406d83fa3cac2754069806e00147024047806e00740058571006a000c00a8fdb1ffe1d2c3bd878700623f7434687af008d01260028df2808f001470281fd233e096c92282e08017002c01bc0350079002e01b800b006a000c3a280148017001400580cf0092388a005c0350006007400a80051c8607040058e04807b1dc40014037806a00747048015000608fc0028e44806b032c00ec01d00060264069401d81a600540028e47003a394401a84c700d100d600e8e51000a391c0368e1b002a01cc7238e5501a60e14261815302524e9435f8123006e0dcc1bd8de50bd207a4081803c803b0014723806d1c36005400e80d31ffe1d0c3dc89111c52)) (q (ReplayFast.packedGroup 4 0x41a483811e1e3904106820a801700041d2800700120e0471c8caf029615e40af8107000638ec03c8015004a22349ee808302ae388400885aa801300040058079002a0024083814b001e000a008c17700dd003e0888771004a390a004c079002a00cc07183e100020e0400483550692003c7118e051c8a390c02680651be61d1400181c1208a1ce43a782e5031e385408f8dde801f005401983e1083e128403a8e271bfe389401e857500a201c406b8dec8013002403c8015001e00cc00083a51c46381472282111c8615d46588007000201440e08df3008a410c00b84dd067e162c2878558801f00cc0718001009a01d47028e45001e390c7ad8df30e760184001873f1df21374956400f80ea38147228575009a00cc071800100ca003c7b48df2801f39140e0858b1e1a4112005c0111c8e002c00780131c8a032c001800115ee13740164013801e00041ab90c71be6381406590af00050046000800b007e002c250841f035e0002007c001022200fa004c771001100360258e3e800f000400880c5000e01e400a4007801a001c08980830035003600381130106004c712888d0049001e000800d000e2bdc007801480370134031400f8002430c014400d8002026c00e8014800f000426180050022000400685e52776006c00983c50042) (ReplayFast.packedGroup 3 0x5000e00040048e390016065471f800d00ba038c00193dd1c420e841a481271be2003c71d80111c7a46043a587470fe63eec0dc8013022a05e2009c57100020e841cf85bd00ee1b3c720401186920e842f490b711fe006409b8120801f06540718001001a000c9ee8e21069237c41d08e3f0a6e1d640df87071c7a401c1f4873d0fc6106411c8e408017000401480070012002c71e8e39195e000400780150ac62bdc1ab8f430c0a137405f83511c42380c0088e3b1eb6028c6f840118aea0fb4000858b20b2203c5ff87df0bca080c720400f800e002471c800f27ba3882007c0070012000471c82111c76))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28615 : (runProg 6 (evenMask 217) (s28615,get4 s28615 0) p28615).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h7 h8 h10 h22 h24 h36 h38 h44 h56 h71 h72 h74 h80 h85 h98 h108
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s28615 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3789,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1157 24),Z5107,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u44 Z2226 44),(R Z5765 u36 36),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2930 121),(R (R (R Z7099 u7 7) u71 71) u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4202,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1429 91),Z5235,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2411,Z6072,Z2411,Z2411⟩,⟨(R u121 Z3149 121),Z7392,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z671,(R Z4633 u56 56),Z671,Z671⟩,⟨(R u91 Z1597 91),Z5385,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2582,Z6624,Z2582,Z2582⟩,Z3283⟩,⟨⟨Z916,Z4991,Z916,Z916⟩,⟨(R u101 (R u98 Z1932 98) 101),(R Z5538 u56 56),(R u101 (R u98 Z1932 98) 101),(R u101 (R u98 Z1932 98) 101)⟩,⟨(R u101 Z2740 101),(R (R Z6896 u7 7) u71 71),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3825,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5129,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2285 37),(R Z5798 u56 56),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2946,(R (R Z7139 u7 7) u71 71),Z2946,Z2946⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4301,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1503,(R Z5314 u22 22),Z1503,Z1503⟩,⟨(R u44 Z2436 44),(R (R Z6128 u7 7) u71 71),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3184,(R Z7600 u85 85),Z3184,Z3184⟩⟩,⟨⟨Z706,(R Z4718 u56 56),Z706,Z706⟩,⟨(R u98 Z1753 98),(R Z5408 u56 56),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2626,(R (R Z6742 u7 7) u71 71),Z2626,Z2626⟩,Z3310⟩,⟨⟨(R u27 Z954 27),Z5027,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1985 101),Z5593,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2793,(R Z6962 u85 85),Z2793,Z2793⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z1379 91),Z5157,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2333,(R Z5847 u56 56),Z2333,Z2333⟩,⟨(R u121 Z2981 121),(R (R Z7162 u7 7) u71 71),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z512,Z4378,Z512,Z512⟩,⟨Z1535,Z5338,Z1535,Z1535⟩,⟨Z2475,(R (R Z6162 u7 7) u71 71),Z2475,Z2475⟩,⟨Z3205,Z7774,Z3205,Z3205⟩⟩,⟨⟨(R u80 Z804 80),Z4919,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R Z1813 u97 97),(R Z5431 u22 22),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R (R Z2670 u36 36) u56 56),Z6803,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3359⟩,⟨⟨(R u24 Z1008 24),(R Z5051 u56 56),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z2054,(R Z5659 u56 56),Z2054,Z2054⟩,⟨Z2833,Z7012,Z2833,Z2833⟩,Z3649⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4106 u56 56),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u27 Z1396 27),(R Z5179 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2366,(R (R Z5959 u7 7) u71 71),Z2366,Z2366⟩,⟨(R Z3101 u108 108),(R Z7328 u85 85),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4539 u56 56),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u27 Z1554 27),Z5361,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2548,(R Z6418 u85 85),Z2548,Z2548⟩,⟨Z3257,Z7810,Z3257,Z3257⟩⟩,⟨⟨(R u1 Z836 1),Z4947,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u37 Z1880 37),(R Z5478 u22 22),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2690,Z6861,Z2690,Z2690⟩,Z3449⟩,⟨⟨(R Z1066 u22 22),Z5076,(R Z1066 u22 22),(R Z1066 u22 22)⟩,⟨(R u44 (R u10 Z2130 10) 44),Z5729,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨Z2890,(R (R Z7064 u7 7) u71 71),Z2890,Z2890⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3799,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R (R Z1197 u71 71) u85 85) u88 88),Z5112,(R (R (R Z1197 u71 71) u85 85) u88 88),(R (R (R Z1197 u71 71) u85 85) u88 88)⟩,⟨(R u44 Z2233 44),(R Z5774 u36 36),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2934 121),(R (R (R Z7104 u7 7) u71 71) u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z4261,(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨Z1461,Z5242,Z1461,Z1461⟩,⟨Z2420,Z6098,Z2420,Z2420⟩,⟨Z3166,Z7513,Z3166,Z3166⟩⟩,⟨⟨Z679,(R Z4658 u56 56),Z679,Z679⟩,⟨(R Z1629 u16 16),Z5390,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u98 Z2586 98),Z6704,(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3294⟩,⟨⟨Z925,Z4995,Z925,Z925⟩,⟨(R u101 (R u98 Z1937 98) 101),(R Z5546 u36 36),(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z6900 u7 7) u71 71),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3837,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u10 Z1319 10),Z5135,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u101 Z2304 101),(R Z5813 u56 56),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2951 57),(R (R Z7143 u7 7) u71 71),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4314 u22 22),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1510,(R Z5321 u22 22),Z1510,Z1510⟩,⟨(R u44 Z2441 44),(R (R Z6138 u7 7) u71 71),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3193,(R Z7611 u85 85),Z3193,Z3193⟩⟩,⟨⟨(R u80 Z713 80),Z4904,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z5414 u56 56),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2636,(R (R Z6746 u7 7) u71 71),Z2636,Z2636⟩,Z3314⟩,⟨⟨(R u91 Z973 91),Z5034,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1996 101),Z5601,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2799,(R Z6969 u85 85),Z2799,Z2799⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3880,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z1383 91),Z5165,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2345,Z5851,Z2345,Z2345⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7166 u7 7) u71 71),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4414,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1540,Z5345,Z1540,Z1540⟩,⟨(R Z2482 u108 108),(R (R Z6168 u7 7) u71 71),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3209,Z7785,Z3209,Z3209⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4925,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u98 Z1845 98),(R Z5447 u22 22),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2676,(R Z6812 u85 85),Z2676,Z2676⟩,Z3376⟩,⟨⟨Z1029,Z5059,Z1029,Z1029⟩,⟨Z2058,(R Z5683 u56 56),Z2058,Z2058⟩,⟨Z2840,Z7026,Z2840,Z2840⟩,Z3665⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4130 u22 22),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u27 Z1400 27),Z5184,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2374,Z6014,Z2374,Z2374⟩,⟨(R u57 Z3106 57),Z7365,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4562 u36 36),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u27 Z1564 27),Z5366,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2563,Z6526,Z2563,Z2563⟩,⟨Z3262,Z7817,Z3262,Z3262⟩⟩,⟨⟨(R u65 Z872 65),(R Z4957 u22 22),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z5490 u22 22) u56 56),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2695,Z6872,Z2695,Z2695⟩,Z3465⟩,⟨⟨Z1140,Z5082,Z1140,Z1140⟩,⟨Z2170,Z5737,Z2170,Z2170⟩,⟨Z2897,(R (R (R Z7082 u7 7) u71 71) u85 85),Z2897,Z2897⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3814,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R u24 (R Z1223 u22 22) 24) u56 56),Z5119,(R (R u24 (R Z1223 u22 22) 24) u56 56),(R (R u24 (R Z1223 u22 22) 24) u56 56)⟩,⟨(R u44 Z2242 44),(R Z5780 u36 36),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2938 121),(R (R Z7120 u7 7) u71 71),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u72 Z289 72),Z4269,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1476,Z5255,Z1476,Z1476⟩,⟨Z2427,(R (R Z6114 u7 7) u71 71),Z2427,Z2427⟩,⟨Z3174,Z7536,Z3174,Z3174⟩⟩,⟨⟨(R u10 Z689 10),Z4674,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u80 Z1648 80),Z5398,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2597,Z6722,Z2597,Z2597⟩,Z3298⟩,⟨⟨Z931,Z5000,Z931,Z931⟩,⟨(R u101 Z1941 101),(R Z5568 u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z6926,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3859,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1351,Z5145,Z1351,Z1351⟩,⟨(R u101 Z2313 101),Z5822,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2973 121),(R (R Z7148 u7 7) u71 71),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u10 Z475 10),(R (R Z4330 u22 22) u36 36),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1519,Z5328,Z1519,Z1519⟩,⟨Z2449,(R (R Z6150 u7 7) u71 71),Z2449,Z2449⟩,⟨Z3197,Z7701,Z3197,Z3197⟩⟩,⟨⟨(R Z747 u16 16),Z4909,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1786 u36 36),(R Z5420 u22 22),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2644,Z6770,Z2644,Z2644⟩,Z3326⟩,⟨⟨(R u91 Z982 91),Z5039,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5634 u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2803,Z7003,Z2803,Z2803⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3890,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1388 91),Z5169,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2353 u38 38),(R Z5857 u56 56),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7170 u7 7) u71 71),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4470,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1545,Z5349,Z1545,Z1545⟩,⟨(R u121 Z2519 121),Z6276,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3233,Z7789,Z3233,Z3233⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4932,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1851,(R (R Z5460 u22 22) u56 56),Z1851,Z1851⟩,⟨Z2680,Z6848,Z2680,Z2680⟩,Z3415⟩,⟨⟨(R Z1036 u88 88),Z5066,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u121 Z2096 121),Z5690,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2854,Z7034,Z2854,Z2854⟩,Z3689⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4154,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u27 Z1404 27),(R Z5189 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2379,(R (R Z6029 u7 7) u71 71),Z2379,Z2379⟩,⟨(R u57 Z3118 57),Z7372,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z640,(R (R Z4574 u36 36) u56 56),Z640,Z640⟩,⟨(R u27 Z1571 27),Z5372,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2571,Z6600,Z2571,Z2571⟩,Z3267⟩,⟨⟨(R Z904 u22 22),Z4967,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u101 Z1893 101),(R (R Z5503 u22 22) u56 56),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u37 Z2703 37),Z6879,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3493⟩,⟨⟨(R (R Z1144 u85 85) u88 88),Z5086,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨Z2209,(R Z5749 u56 56),Z2209,Z2209⟩,⟨(R Z2908 u88 88),(R (R Z7089 u7 7) u71 71),(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3820,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5123 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z5786 u36 36),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2942 121),(R (R Z7125 u7 7) u71 71),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4290,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R Z1498 u85 85),Z5295,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2432,(R (R (R Z6120 u7 7) u71 71) u85 85),Z2432,Z2432⟩,⟨Z3180,Z7544,Z3180,Z3180⟩⟩,⟨⟨(R u80 Z699 80),Z4690,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5402,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2618,(R (R (R Z6735 u7 7) u71 71) u85 85),Z2618,Z2618⟩,Z3304⟩,⟨⟨Z935,(R Z5018 u36 36),Z935,Z935⟩,⟨(R u37 Z1961 37),(R Z5581 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2786,Z6931,Z2786,Z2786⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3864,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1357 u74 74),(R Z5150 u36 36),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u101 Z2322 101),(R Z5833 u56 56),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2977 121),(R (R Z7158 u7 7) u71 71),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u10 Z482 10),(R (R Z4354 u22 22) u56 56),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1528,Z5334,Z1528,Z1528⟩,⟨(R u80 Z2465 80),(R (R Z6155 u7 7) u71 71),(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3201,Z7770,Z3201,Z3201⟩⟩,⟨⟨(R u80 Z754 80),Z4915,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1800,(R (R Z5427 u22 22) u56 56),Z1800,Z1800⟩,⟨Z2649,Z6795,Z2649,Z2649⟩,Z3352⟩,⟨⟨(R u24 Z1001 24),Z5044,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z5647 u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2817,Z7007,Z2817,Z2817⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4074,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1392 91),Z5175,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2358,(R Z5870 u56 56),Z2358,Z2358⟩,⟨Z3074,Z7315,Z3074,Z3074⟩⟩,⟨⟨Z560,Z4502,Z560,Z560⟩,⟨Z1549,Z5356,Z1549,Z1549⟩,⟨(R u121 Z2532 121),Z6378,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3245,Z7806,Z3245,Z3245⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4939,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u98 Z1860 98),(R (R (R Z5469 u22 22) u36 36) u56 56),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2685,Z6854,Z2685,Z2685⟩,Z3443⟩,⟨⟨(R Z1040 u88 88),Z5071,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u121 Z2109 121),(R Z5703 u56 56),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2858,(R (R Z7059 u7 7) u71 71),Z2858,Z2858⟩,Z3694⟩⟩,⟨⟨⟨Z191,Z4170,Z191,Z191⟩,⟨(R u91 Z1424 91),Z5196,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2392,Z6046,Z2392,Z2392⟩,⟨(R u121 Z3138 121),Z7383,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z666,Z4598,Z666,Z666⟩,⟨(R u91 Z1590 91),(R (R Z5378 u36 36) u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2578,Z6614,Z2578,Z2578⟩,Z3274⟩,⟨⟨(R Z909 u22 22),Z4983,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u101 Z1901 101),Z5516,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2729 101),(R (R Z6890 u7 7) u71 71),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3519⟩,⟨⟨(R u24 Z1149 24),(R Z5095 u22 22),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z2220 u108 108),(R (R Z5757 u36 36) u56 56),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2915 57),(R (R Z7093 u7 7) u71 71),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3792,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1174 u7 7),Z5108,(R Z1174 u7 7),(R Z1174 u7 7)⟩,⟨(R u44 Z2227 44),(R Z5769 u36 36),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2931 121),(R (R (R Z7101 u7 7) u71 71) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4239 u56 56),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1430 91),Z5239,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2412,Z6086,Z2412,Z2412⟩,⟨(R u121 Z3150 121),Z7393,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u10 Z676 10),(R Z4634 u56 56),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1598 91),(R Z5386 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u98 Z2583 98),Z6626,(R u98 Z2583 98),(R u98 Z2583 98)⟩,(R Z3290 u56 56)⟩,⟨⟨Z920,(R Z4992 u36 36),Z920,Z920⟩,⟨(R u101 Z1933 101),Z5539,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R Z2748 u85 85),(R (R Z6897 u7 7) u71 71),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5131,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2287 37),Z5799,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2947 57),(R (R Z7140 u7 7) u71 71),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4303,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1504,(R Z5315 u22 22),Z1504,Z1504⟩,⟨Z2437,(R (R Z6134 u7 7) u71 71),Z2437,Z2437⟩,⟨Z3187,(R Z7603 u85 85),Z3187,Z3187⟩⟩,⟨⟨Z707,Z4722,Z707,Z707⟩,⟨(R u98 Z1754 98),Z5409,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2627,(R (R Z6743 u7 7) u71 71),Z2627,Z2627⟩,Z3311⟩,⟨⟨(R u91 Z967 91),Z5029,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1986 101),(R Z5594 u56 56),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2794,(R Z6963 u85 85),Z2794,Z2794⟩,Z3595⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3875,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u91 Z1380 91),Z5158,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2339,(R Z5848 u56 56),Z2339,Z2339⟩,⟨(R u121 Z2982 121),(R (R Z7163 u7 7) u71 71),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4398,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1537,Z5339,Z1537,Z1537⟩,⟨(R u80 Z2476 80),(R (R Z6164 u7 7) u71 71),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3206,Z7775,Z3206,Z3206⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4921,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R Z1814 u97 97),(R Z5432 u22 22),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R (R Z2672 u36 36) u56 56),Z6804,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3372⟩,⟨⟨Z1018,(R Z5052 u56 56),Z1018,Z1018⟩,⟨(R u72 Z2055 72),(R Z5665 u36 36),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2834,Z7014,Z2834,Z2834⟩,Z3651⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4107 u56 56),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u27 Z1397 27),Z5180,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2367,(R (R Z5960 u7 7) u71 71),Z2367,Z2367⟩,⟨(R Z3102 u108 108),Z7347,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4542,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u27 Z1558 27),Z5362,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2552,(R Z6442 u85 85),Z2552,Z2552⟩,⟨Z3258,Z7811,Z3258,Z3258⟩⟩,⟨⟨(R u1 Z842 1),(R Z4948 u56 56),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u37 Z1881 37),(R (R Z5484 u22 22) u56 56),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2691,Z6869,Z2691,Z2691⟩,Z3456⟩,⟨⟨(R Z1067 u22 22),Z5077,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u98 Z2148 98),(R Z5734 u56 56),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2891,(R (R Z7065 u7 7) u71 71),Z2891,Z2891⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3810,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z1198 u71 71) u85 85) u88 88),Z5113,(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R (R Z1198 u71 71) u85 85) u88 88)⟩,⟨(R u44 Z2235 44),(R (R Z5775 u36 36) u56 56),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2935 121),(R (R (R Z7105 u7 7) u71 71) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z4263,(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨Z1469,Z5244,Z1469,Z1469⟩,⟨Z2421,(R (R Z6106 u7 7) u71 71),Z2421,Z2421⟩,⟨Z3167,Z7531,Z3167,Z3167⟩⟩,⟨⟨Z680,(R Z4659 u56 56),Z680,Z680⟩,⟨(R u80 Z1635 80),Z5391,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u98 Z2587 98),Z6710,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3295⟩,⟨⟨Z926,Z4996,Z926,Z926⟩,⟨(R u101 (R u98 Z1938 98) 101),(R Z5548 u36 36),(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z6921,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3841,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u10 Z1324 10),Z5136,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u101 Z2307 101),Z5817,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2952 57),(R (R Z7144 u7 7) u71 71),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4318 u22 22),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1512,(R (R Z5323 u22 22) u56 56),Z1512,Z1512⟩,⟨Z2443,(R (R Z6139 u7 7) u71 71),Z2443,Z2443⟩,⟨Z3194,(R Z7625 u85 85),Z3194,Z3194⟩⟩,⟨⟨Z717,Z4905,Z717,Z717⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5415,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2639,(R (R Z6747 u7 7) u71 71),Z2639,Z2639⟩,Z3315⟩,⟨⟨(R u91 Z977 91),Z5036,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1998 101),(R (R Z5613 u36 36) u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2800,Z6983,Z2800,Z2800⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z1384 91),Z5166,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2348,Z5852,Z2348,Z2348⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7167 u7 7) u71 71),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4418,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1541,Z5346,Z1541,Z1541⟩,⟨(R u57 Z2490 57),Z6250,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3210,Z7786,Z3210,Z3210⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4928,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u98 Z1847 98),(R (R Z5450 u22 22) u56 56),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2677,(R Z6816 u85 85),Z2677,Z2677⟩,Z3378⟩,⟨⟨Z1030,Z5060,Z1030,Z1030⟩,⟨(R u57 Z2076 57),Z5687,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2841,Z7028,Z2841,Z2841⟩,Z3666⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4134,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u27 Z1401 27),Z5185,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2376,Z6016,Z2376,Z2376⟩,⟨(R u57 Z3110 57),Z7368,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z621,(R Z4566 u36 36),Z621,Z621⟩,⟨(R u27 Z1565 27),(R Z5369 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2565 u34 34),Z6570,(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3263,Z7836,Z3263,Z3263⟩⟩,⟨⟨(R Z878 u85 85),(R Z4959 u22 22),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1889 101),(R Z5491 u22 22),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2698,Z6873,Z2698,Z2698⟩,Z3488⟩,⟨⟨Z1141,Z5083,Z1141,Z1141⟩,⟨(R u44 Z2172 44),(R Z5743 u56 56),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2899,(R (R Z7084 u7 7) u71 71),Z2899,Z2899⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3816,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),Z5120,(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R Z5783 u36 36) u56 56),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2939 121),(R (R Z7122 u7 7) u71 71),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z298,Z4271,Z298,Z298⟩,⟨(R Z1494 u85 85),(R (R Z5273 u36 36) u56 56),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2429,(R (R Z6115 u7 7) u71 71),Z2429,Z2429⟩,⟨Z3175,Z7537,Z3175,Z3175⟩⟩,⟨⟨(R u10 Z690 10),(R Z4678 u56 56),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u80 Z1651 80),(R Z5399 u56 56),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2600,Z6727,Z2600,Z2600⟩,Z3299⟩,⟨⟨Z932,(R Z5013 u36 36),Z932,Z932⟩,⟨Z1958,Z5569,Z1958,Z1958⟩,⟨Z2781,Z6927,Z2781,Z2781⟩,Z3574⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3860,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R Z1354 u74 74),Z5146,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u101 Z2316 101),(R Z5824 u56 56),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2974 121),(R (R Z7149 u7 7) u71 71),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u10 Z478 10),(R Z4334 u22 22),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R Z1521 u22 22),Z5329,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u44 Z2452 44),(R (R Z6151 u7 7) u71 71),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3198,Z7702,Z3198,Z3198⟩⟩,⟨⟨(R (R Z749 u7 7) u16 16),(R Z4911 u36 36),(R (R Z749 u7 7) u16 16),(R (R Z749 u7 7) u16 16)⟩,⟨(R Z1787 u36 36),(R (R Z5421 u22 22) u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2645,Z6771,Z2645,Z2645⟩,Z3339⟩,⟨⟨Z985,Z5040,Z985,Z985⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5636,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2804,Z7004,Z2804,Z2804⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4050,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1389 91),Z5172,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2354 u38 38),(R Z5863 u56 56),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7171 u7 7) u71 71),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4486,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1546,Z5350,Z1546,Z1546⟩,⟨(R u121 Z2523 121),(R Z6350 u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3234,Z7790,Z3234,Z3234⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4934,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1854,(R Z5462 u22 22),Z1854,Z1854⟩,⟨Z2681,Z6850,Z2681,Z2681⟩,Z3417⟩,⟨⟨(R Z1037 u88 88),Z5067,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u121 Z2100 121),Z5691,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2855,(R (R Z7054 u7 7) u71 71),Z2855,Z2855⟩,Z3690⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4158,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u91 Z1421 91),Z5190,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2380,(R (R Z6030 u7 7) u71 71),Z2380,Z2380⟩,⟨(R u121 Z3132 121),Z7373,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z642,(R (R Z4575 u36 36) u56 56),Z642,Z642⟩,⟨(R u91 Z1580 91),(R Z5374 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u98 Z2573 98),Z6606,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3268⟩,⟨⟨(R Z905 u22 22),Z4977,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u101 Z1895 101),(R (R Z5504 u22 22) u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u37 Z2708 37),(R (R Z6885 u7 7) u71 71),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3495⟩,⟨⟨(R (R Z1145 u85 85) u88 88),(R Z5089 u22 22),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨Z2214,Z5750,Z2214,Z2214⟩,⟨(R Z2909 u88 88),(R (R Z7090 u7 7) u71 71),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3821,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5124,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z5789,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2943 121),(R (R Z7126 u7 7) u71 71),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z4297 u56 56),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R Z1499 u85 85),Z5304,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2433,(R (R Z6125 u7 7) u71 71),Z2433,Z2433⟩,⟨Z3181,Z7545,Z3181,Z3181⟩⟩,⟨⟨(R u80 Z700 80),Z4702,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5404 u56 56),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2619,(R (R Z6737 u7 7) u71 71),Z2619,Z2619⟩,Z3305⟩,⟨⟨Z936,Z5021,Z936,Z936⟩,⟨(R u37 Z1969 37),(R Z5588 u36 36),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2788,Z6950,Z2788,Z2788⟩,Z3579⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3866,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R Z1358 u74 74),(R Z5152 u36 36),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2325,(R Z5839 u56 56),Z2325,Z2325⟩,⟨(R u121 Z2978 121),(R (R Z7159 u7 7) u71 71),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u10 Z483 10),(R Z4358 u22 22),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨Z1530,Z5335,Z1530,Z1530⟩,⟨Z2469,(R (R Z6156 u7 7) u71 71),Z2469,Z2469⟩,⟨Z3202,Z7771,Z3202,Z3202⟩⟩,⟨⟨(R u80 Z757 80),Z4916,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1801,(R Z5428 u22 22),Z1801,Z1801⟩,⟨Z2651,Z6797,Z2651,Z2651⟩,Z3353⟩,⟨⟨(R u24 Z1002 24),Z5045,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z5648 u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2823,Z7008,Z2823,Z2823⟩,Z3644⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z4082 u36 36),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u91 Z1393 91),Z5176,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2361,(R Z5871 u56 56),Z2361,Z2361⟩,⟨Z3096,Z7318,Z3096,Z3096⟩⟩,⟨⟨Z565,Z4526,Z565,Z565⟩,⟨Z1550,Z5357,Z1550,Z1550⟩,⟨(R Z2537 u97 97),Z6394,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3246,Z7807,Z3246,Z3246⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4940,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1869 u108 108),(R (R Z5470 u22 22) u36 36),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2686,Z6855,Z2686,Z2686⟩,Z3445⟩,⟨⟨(R Z1041 u88 88),(R Z5073 u22 22),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z2112 u97 97),(R (R Z5713 u36 36) u56 56),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2886,(R (R Z7060 u7 7) u71 71),Z2886,Z2886⟩,Z3696⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4174 u56 56),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1425 91),Z5201,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2401,(R Z6050 u85 85),Z2401,Z2401⟩,⟨(R u121 Z3142 121),Z7384,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z668,(R Z4606 u56 56),Z668,Z668⟩,⟨(R u91 Z1591 91),(R Z5379 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u98 Z2579 98),Z6616,(R u98 Z2579 98),(R u98 Z2579 98)⟩,Z3276⟩,⟨⟨Z910,Z4985,Z910,Z910⟩,⟨(R u101 Z1902 101),Z5525,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u101 Z2732 101),(R (R Z6892 u7 7) u71 71),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3524⟩,⟨⟨(R u24 Z1150 24),Z5102,(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨(R Z2221 u108 108),(R Z5761 u36 36),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2923 57),(R (R Z7094 u7 7) u71 71),(R u57 Z2923 57),(R u57 Z2923 57)⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3794,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1195 u71 71) u85 85) u88 88),Z5110,(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R (R Z1195 u71 71) u85 85) u88 88)⟩,⟨(R u44 Z2229 44),(R (R Z5770 u36 36) u56 56),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2932 121),(R (R (R Z7102 u7 7) u71 71) u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z247,Z4242,Z247,Z247⟩,⟨Z1447,Z5240,Z1447,Z1447⟩,⟨Z2414,Z6088,Z2414,Z2414⟩,⟨Z3155,Z7394,Z3155,Z3155⟩⟩,⟨⟨(R u10 Z677 10),Z4650,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1606,Z5387,Z1606,Z1606⟩,⟨(R u98 Z2584 98),Z6680,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3291⟩,⟨⟨Z921,Z4993,Z921,Z921⟩,⟨(R u101 Z1934 101),(R Z5544 u36 36),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2753,(R (R Z6898 u7 7) u71 71),Z2753,Z2753⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3833,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5132,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2291 37),(R Z5811 u56 56),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2948 57),(R (R Z7141 u7 7) u71 71),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4305,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1506,(R Z5316 u22 22),Z1506,Z1506⟩,⟨Z2438,(R (R Z6136 u7 7) u71 71),Z2438,Z2438⟩,⟨Z3188,(R Z7604 u85 85),Z3188,Z3188⟩⟩,⟨⟨(R u80 Z711 80),Z4726,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u98 (R Z1759 u97 97) 98),(R Z5412 u56 56),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2630,(R (R Z6744 u7 7) u71 71),Z2630,Z2630⟩,Z3312⟩,⟨⟨(R u91 Z970 91),(R Z5032 u56 56),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1987 101),Z5595,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2795,(R Z6967 u85 85),Z2795,Z2795⟩,Z3596⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3876,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u91 Z1381 91),(R Z5161 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2341,(R Z5849 u56 56),Z2341,Z2341⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7164 u7 7) u71 71),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4406 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1538,Z5340,Z1538,Z1538⟩,⟨(R u80 Z2477 80),(R (R Z6166 u7 7) u71 71),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3207,Z7782,Z3207,Z3207⟩⟩,⟨⟨(R u80 Z806 80),Z4923,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1815 u97 97),(R Z5441 u22 22),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R (R Z2673 u36 36) u56 56),(R Z6809 u85 85),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3373⟩,⟨⟨Z1019,(R Z5053 u56 56),Z1019,Z1019⟩,⟨(R u72 Z2056 72),(R (R Z5668 u36 36) u56 56),(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨Z2837,Z7015,Z2837,Z2837⟩,Z3661⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4114,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u27 Z1398 27),Z5181,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2368,Z5974,Z2368,Z2368⟩,⟨(R Z3103 u108 108),Z7349,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u80 Z596 80),Z4546,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u27 Z1559 27),(R Z5363 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2554,Z6510,Z2554,Z2554⟩,⟨Z3259,Z7813,Z3259,Z3259⟩⟩,⟨⟨(R u65 Z859 65),Z4949,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1883 37),(R Z5488 u22 22),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2692,Z6870,Z2692,Z2692⟩,Z3460⟩,⟨⟨Z1138,(R Z5078 u36 36),Z1138,Z1138⟩,⟨(R u98 Z2160 98),Z5735,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2893,(R (R Z7066 u7 7) u71 71),Z2893,Z2893⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3811,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1199 u71 71) u88 88),Z5115,(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨(R u44 Z2236 44),(R Z5776 u36 36),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2936 121),(R (R (R Z7106 u7 7) u71 71) u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4265,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1470,Z5245,Z1470,Z1470⟩,⟨Z2424,(R (R Z6108 u7 7) u71 71),Z2424,Z2424⟩,⟨Z3172,Z7533,Z3172,Z3172⟩⟩,⟨⟨Z681,Z4662,Z681,Z681⟩,⟨(R u80 Z1642 80),(R Z5393 u56 56),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2589,(R (R Z6713 u7 7) u71 71),Z2589,Z2589⟩,Z3296⟩,⟨⟨Z927,Z4997,Z927,Z927⟩,⟨(R u101 Z1939 101),(R Z5550 u36 36),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z6923,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,Z3566⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3854,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1329,Z5137,Z1329,Z1329⟩,⟨(R u101 Z2310 101),(R Z5819 u56 56),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2953 57),(R (R Z7146 u7 7) u71 71),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u10 Z471 10),(R Z4322 u22 22),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1513,(R Z5326 u22 22),Z1513,Z1513⟩,⟨(R u44 Z2446 44),(R (R Z6140 u7 7) u71 71),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3195,(R Z7629 u85 85),Z3195,Z3195⟩⟩,⟨⟨(R Z722 u74 74),Z4907,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5416,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨Z2641,(R Z6766 u85 85),Z2641,Z2641⟩,Z3316⟩,⟨⟨(R u91 Z979 91),Z5037,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z2009 u71 71),(R Z5621 u56 56),(R Z2009 u71 71),(R Z2009 u71 71)⟩,⟨Z2801,Z6986,Z2801,Z2801⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3882,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1385 91),Z5167,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2350 u38 38),(R Z5853 u56 56),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7168 u7 7) u71 71),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4442,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1542,Z5347,Z1542,Z1542⟩,⟨(R u57 Z2497 57),Z6262,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3211,Z7787,Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4930,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u98 Z1848 98),(R Z5452 u22 22),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2678,Z6830,Z2678,Z2678⟩,Z3380⟩,⟨⟨Z1031,Z5061,Z1031,Z1031⟩,⟨Z2086,Z5688,Z2086,Z2086⟩,⟨Z2849,Z7031,Z2849,Z2849⟩,Z3668⟩⟩,⟨⟨⟨Z175,Z4138,Z175,Z175⟩,⟨(R u27 Z1402 27),(R Z5187 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2377,Z6022,Z2377,Z2377⟩,⟨(R u57 Z3111 57),Z7369,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z628,(R Z4570 u36 36),Z628,Z628⟩,⟨(R u27 Z1566 27),Z5370,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2568,Z6572,Z2568,Z2568⟩,⟨Z3264,Z7839,Z3264,Z3264⟩⟩,⟨⟨Z883,(R (R Z4962 u22 22) u56 56),Z883,Z883⟩,⟨(R u101 Z1891 101),(R Z5492 u22 22),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2699,Z6877,Z2699,Z2699⟩,Z3489⟩,⟨⟨(R (R Z1142 u85 85) u88 88),(R Z5084 u56 56),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u44 Z2175 44),(R Z5747 u56 56),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2902,(R (R Z7086 u7 7) u71 71),Z2902,Z2902⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3817,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),Z5121,(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z5784 u36 36) u56 56),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2940 121),(R (R Z7123 u7 7) u71 71),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4274 u36 36),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R Z1495 u85 85),Z5285,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2430,(R (R Z6116 u7 7) u71 71),Z2430,Z2430⟩,⟨Z3176,Z7540,Z3176,Z3176⟩⟩,⟨⟨Z691,Z4682,Z691,Z691⟩,⟨(R Z1654 u88 88),Z5400,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2604,(R (R Z6732 u7 7) u71 71),Z2604,Z2604⟩,Z3301⟩,⟨⟨Z933,(R Z5014 u36 36),Z933,Z933⟩,⟨(R u37 Z1959 37),Z5572,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2783,Z6928,Z2783,Z2783⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1355,Z5147,Z1355,Z1355⟩,⟨(R u101 Z2317 101),(R Z5828 u56 56),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2975 121),(R (R Z7150 u7 7) u71 71),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u10 Z480 10),(R Z4342 u22 22),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R Z1524 u22 22),(R Z5330 u36 36),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2463,(R (R Z6152 u7 7) u71 71),Z2463,Z2463⟩,⟨Z3199,Z7703,Z3199,Z3199⟩⟩,⟨⟨(R u80 Z751 80),Z4913,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R Z1788 u36 36),(R Z5424 u22 22),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2646,Z6774,Z2646,Z2646⟩,Z3341⟩,⟨⟨Z989,Z5041,Z989,Z989⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z5643 u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2805,Z7005,Z2805,Z2805⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4054,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1390 91),Z5173,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2355 u38 38),(R Z5864 u56 56),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u44 Z3069 44),(R (R Z7172 u7 7) u71 71),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u91 Z557 91),Z4490,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1547,Z5351,Z1547,Z1547⟩,⟨(R u121 Z2525 121),Z6358,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3239,Z7803,Z3239,Z3239⟩⟩,⟨⟨(R u80 Z819 80),Z4935,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u98 Z1856 98),(R (R Z5465 u22 22) u36 36),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2682,Z6852,Z2682,Z2682⟩,Z3420⟩,⟨⟨(R Z1038 u88 88),Z5068,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u121 Z2102 121),Z5695,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2856,(R (R (R Z7055 u7 7) u71 71) u85 85),Z2856,Z2856⟩,Z3691⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4162,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u91 Z1422 91),Z5191,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2381,(R (R Z6031 u7 7) u71 71),Z2381,Z2381⟩,⟨(R u121 Z3136 121),Z7375,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z643,(R Z4578 u36 36),Z643,Z643⟩,⟨(R u91 Z1584 91),(R Z5376 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2574,Z6610,Z2574,Z2574⟩,Z3270⟩,⟨⟨(R Z906 u22 22),Z4979,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u101 Z1896 101),(R (R Z5505 u22 22) u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u37 Z2710 37),(R (R Z6887 u7 7) u71 71),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3496⟩,⟨⟨(R Z1147 u88 88),(R Z5090 u22 22),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2217 u108 108),Z5752,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z2910 u88 88),(R (R Z7091 u7 7) u71 71),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5125,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2276,(R Z5792 u56 56),Z2276,Z2276⟩,⟨(R u121 Z2944 121),(R (R Z7127 u7 7) u71 71),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R u72 (R Z402 u71 71) 72) u88 88),(R Z4298 u56 56),(R (R u72 (R Z402 u71 71) 72) u88 88),(R (R u72 (R Z402 u71 71) 72) u88 88)⟩,⟨Z1500,Z5305,Z1500,Z1500⟩,⟨Z2434,(R (R Z6126 u7 7) u71 71),Z2434,Z2434⟩,⟨Z3182,Z7558,Z3182,Z3182⟩⟩,⟨⟨(R u80 Z701 80),(R Z4710 u56 56),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u98 Z1750 98),Z5405,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2621,(R (R Z6739 u7 7) u71 71),Z2621,Z2621⟩,Z3307⟩,⟨⟨(R u27 Z941 27),Z5022,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1970 37),Z5589,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2790,Z6951,Z2790,Z2790⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u27 Z1377 27),(R (R Z5153 u36 36) u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2329,(R Z5843 u56 56),Z2329,Z2329⟩,⟨(R u121 Z2979 121),(R (R Z7160 u7 7) u71 71),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u10 Z484 10),Z4370,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1531,(R Z5336 u56 56),Z1531,Z1531⟩,⟨(R u80 Z2470 80),(R (R Z6158 u7 7) u71 71),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3203,Z7772,Z3203,Z3203⟩⟩,⟨⟨(R u80 Z760 80),(R Z4917 u56 56),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1811,(R Z5429 u22 22),Z1811,Z1811⟩,⟨Z2656,Z6798,Z2656,Z2656⟩,Z3355⟩,⟨⟨Z1004,Z5048,Z1004,Z1004⟩,⟨(R u72 Z2047 72),Z5650,(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨(R Z2827 u56 56),Z7010,(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3645⟩⟩,⟨⟨⟨Z141,Z4094,Z141,Z141⟩,⟨Z1394,Z5177,Z1394,Z1394⟩,⟨Z2362,(R (R Z5957 u7 7) u71 71),Z2362,Z2362⟩,⟨(R Z3099 u108 108),(R Z7321 u85 85),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u10 Z567 10),Z4530,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1551,(R Z5359 u56 56),Z1551,Z1551⟩,⟨Z2541,(R Z6406 u85 85),Z2541,Z2541⟩,⟨Z3247,Z7808,Z3247,Z3247⟩⟩,⟨⟨(R u80 Z826 80),(R Z4942 u36 36),(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u37 Z1878 37),(R Z5474 u22 22),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2687,Z6857,Z2687,Z2687⟩,Z3446⟩,⟨⟨(R Z1063 u22 22),Z5074,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z2117,(R Z5721 u56 56),Z2117,Z2117⟩,⟨Z2887,(R (R Z7062 u7 7) u71 71),Z2887,Z2887⟩,Z3699⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4178,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1427 91),Z5205,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2403,Z6068,Z2403,Z2403⟩,⟨(R u121 Z3143 121),Z7387,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z669,Z4614,Z669,Z669⟩,⟨(R u91 Z1592 91),Z5382,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2580,Z6618,Z2580,Z2580⟩,Z3277⟩,⟨⟨Z913,Z4986,Z913,Z913⟩,⟨(R u101 Z1903 101),Z5529,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u101 Z2734 101),(R (R Z6893 u7 7) u71 71),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3525⟩,⟨⟨(R u24 Z1152 24),Z5103,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2222,(R Z5763 u36 36),Z2222,Z2222⟩,⟨(R u57 Z2925 57),(R (R (R Z7096 u7 7) u71 71) u85 85),(R u57 Z2925 57),(R u57 Z2925 57)⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3795,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z5111 u56 56),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u44 Z2230 44),(R Z5771 u36 36),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2933 121),(R (R (R Z7103 u7 7) u71 71) u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4254 u22 22),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1455,Z5241,Z1455,Z1455⟩,⟨Z2416,Z6094,Z2416,Z2416⟩,⟨Z3158,(R Z7499 u85 85),Z3158,Z3158⟩⟩,⟨⟨(R u10 Z678 10),(R Z4657 u56 56),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u24 Z1621 24),Z5389,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2585,Z6702,Z2585,Z2585⟩,Z3292⟩,⟨⟨Z922,Z4994,Z922,Z922⟩,⟨(R u101 (R u98 Z1936 98) 101),(R Z5545 u36 36),(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨Z2758,(R (R Z6899 u7 7) u71 71),Z2758,Z2758⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3835,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1307,Z5133,Z1307,Z1307⟩,⟨(R u37 Z2294 37),(R Z5812 u56 56),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z2950 57),(R (R Z7142 u7 7) u71 71),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z447 65),Z4307,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1507,(R Z5320 u22 22),Z1507,Z1507⟩,⟨(R u44 Z2440 44),(R (R Z6137 u7 7) u71 71),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3192,(R Z7607 u85 85),Z3192,Z3192⟩⟩,⟨⟨(R u80 Z712 80),Z4730,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u98 (R Z1760 u97 97) 98),(R Z5413 u56 56),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨Z2632,(R (R Z6745 u7 7) u71 71),Z2632,Z2632⟩,Z3313⟩,⟨⟨(R u91 Z971 91),Z5033,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1995 101),Z5596,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2797,(R Z6968 u85 85),Z2797,Z2797⟩,Z3599⟩⟩,⟨⟨⟨Z88,Z3879,Z88,Z88⟩,⟨(R u91 Z1382 91),Z5162,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2342,Z5850,Z2342,Z2342⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7165 u7 7) u71 71),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4410,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1539,Z5341,Z1539,Z1539⟩,⟨(R u80 Z2481 80),(R (R Z6167 u7 7) u71 71),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3208,Z7783,Z3208,Z3208⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4924,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R Z1817 u97 97),(R Z5443 u22 22),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2674,(R Z6810 u85 85),Z2674,Z2674⟩,Z3375⟩,⟨⟨Z1025,Z5054,Z1025,Z1025⟩,⟨(R u72 Z2057 72),(R Z5669 u36 36),(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨Z2839,Z7022,Z2839,Z2839⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4122,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u27 Z1399 27),(R Z5183 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2369,Z5996,Z2369,Z2369⟩,⟨Z3105,Z7362,Z3105,Z3105⟩⟩,⟨⟨(R u80 Z608 80),Z4550,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u27 Z1560 27),Z5364,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2559,Z6512,Z2559,Z2559⟩,⟨Z3260,Z7814,Z3260,Z3260⟩⟩,⟨⟨(R u65 Z866 65),Z4951,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1885 37),(R Z5489 u22 22),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2693,Z6871,Z2693,Z2693⟩,Z3463⟩,⟨⟨Z1139,Z5081,Z1139,Z1139⟩,⟨(R (R Z2166 u74 74) u108 108),Z5736,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨Z2896,(R (R Z7067 u7 7) u71 71),Z2896,Z2896⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3813,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u24 Z1206 24),Z5116,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u44 Z2239 44),(R (R Z5779 u36 36) u56 56),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2937 121),(R (R Z7119 u7 7) u71 71),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u72 Z287 72),Z4267,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1472,Z5251,Z1472,Z1472⟩,⟨Z2425,(R (R Z6113 u7 7) u71 71),Z2425,Z2425⟩,⟨Z3173,Z7534,Z3173,Z3173⟩⟩,⟨⟨(R u10 Z688 10),Z4666,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u80 Z1644 80),Z5394,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2594,(R Z6718 u85 85),Z2594,Z2594⟩,Z3297⟩,⟨⟨Z930,Z4999,Z930,Z930⟩,⟨(R u101 Z1940 101),Z5567,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6924,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3570⟩⟩,⟨⟨⟨Z35,Z3858,Z35,Z35⟩,⟨Z1344,(R Z5144 u56 56),Z1344,Z1344⟩,⟨(R u101 Z2311 101),Z5820,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2955 57),(R (R Z7147 u7 7) u71 71),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u10 Z472 10),(R Z4326 u22 22),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1516,Z5327,Z1516,Z1516⟩,⟨(R u44 Z2447 44),(R (R Z6146 u7 7) u71 71),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3196,Z7697,Z3196,Z3196⟩⟩,⟨⟨Z724,Z4908,Z724,Z724⟩,⟨Z1765,Z5417,Z1765,Z1765⟩,⟨Z2642,Z6768,Z2642,Z2642⟩,Z3317⟩,⟨⟨(R u91 Z980 91),(R Z5038 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2011,(R Z5628 u56 56),Z2011,Z2011⟩,⟨Z2802,Z7001,Z2802,Z2802⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3883,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u91 Z1387 91),(R Z5168 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2351 u38 38),Z5854,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7169 u7 7) u71 71),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4446,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1544,(R Z5348 u56 56),Z1544,Z1544⟩,⟨(R u121 Z2516 121),Z6264,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3219,Z7788,Z3219,Z3219⟩⟩,⟨⟨(R u80 Z815 80),Z4931,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1850,(R Z5457 u22 22),Z1850,Z1850⟩,⟨Z2679,Z6835,Z2679,Z2679⟩,Z3413⟩,⟨⟨Z1035,Z5065,Z1035,Z1035⟩,⟨(R u121 Z2093 121),(R Z5689 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2853,Z7032,Z2853,Z2853⟩,Z3670⟩⟩,⟨⟨⟨Z181,Z4142,Z181,Z181⟩,⟨(R u27 Z1403 27),(R Z5188 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2378,Z6026,Z2378,Z2378⟩,⟨(R u57 Z3112 57),Z7371,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z639,(R (R Z4573 u36 36) u56 56),Z639,Z639⟩,⟨(R u27 Z1570 27),Z5371,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u98 Z2570 98),Z6596,(R u98 Z2570 98),(R u98 Z2570 98)⟩,⟨Z3265,Z7847,Z3265,Z3265⟩⟩,⟨⟨Z898,(R Z4963 u22 22),Z898,Z898⟩,⟨(R u101 Z1892 101),(R Z5493 u22 22),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2700,Z6878,Z2700,Z2700⟩,Z3491⟩,⟨⟨(R (R Z1143 u85 85) u88 88),Z5085,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨Z2207,(R Z5748 u56 56),Z2207,Z2207⟩,⟨(R Z2907 u88 88),(R (R Z7087 u7 7) u71 71),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3818,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),Z5122,(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨(R u44 (R Z2247 u36 36) 44),(R (R Z5785 u36 36) u56 56),(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨(R u121 Z2941 121),(R (R Z7124 u7 7) u71 71),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u72 Z392 72),Z4279,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1496,Z5293,Z1496,Z1496⟩,⟨Z2431,(R (R (R Z6118 u7 7) u71 71) u85 85),Z2431,Z2431⟩,⟨Z3178,Z7541,Z3178,Z3178⟩⟩,⟨⟨(R Z695 u16 16),Z4686,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5401,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2616,(R (R Z6734 u7 7) u71 71),Z2616,Z2616⟩,Z3303⟩,⟨⟨Z934,(R (R Z5017 u36 36) u56 56),Z934,Z934⟩,⟨(R u37 Z1960 37),Z5579,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2784,Z6929,Z2784,Z2784⟩,Z3577⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3862,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R Z1356 u74 74),(R Z5149 u36 36),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u101 Z2320 101),(R Z5832 u56 56),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2976 121),(R (R Z7151 u7 7) u71 71),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u10 Z481 10),(R Z4346 u22 22),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1527,Z5333,Z1527,Z1527⟩,⟨Z2464,(R (R Z6154 u7 7) u71 71),Z2464,Z2464⟩,⟨Z3200,Z7728,Z3200,Z3200⟩⟩,⟨⟨(R u80 Z753 80),Z4914,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1799,(R Z5426 u22 22),Z1799,Z1799⟩,⟨Z2647,Z6776,Z2647,Z2647⟩,Z3351⟩,⟨⟨(R u24 Z995 24),Z5042,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5644,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2806,Z7006,Z2806,Z2806⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4062 u22 22),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1391 91),(R Z5174 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2356,(R Z5869 u56 56),Z2356,Z2356⟩,⟨(R u44 Z3072 44),(R Z7307 u85 85),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4498 u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1548,Z5352,Z1548,Z1548⟩,⟨(R u121 Z2529 121),Z6370,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3240,Z7804,Z3240,Z3240⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R Z4937 u22 22),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u98 Z1857 98),(R (R Z5466 u22 22) u36 36),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2684,Z6853,Z2684,Z2684⟩,Z3441⟩,⟨⟨Z1039,Z5070,Z1039,Z1039⟩,⟨(R u121 Z2106 121),Z5699,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2857,(R (R Z7057 u7 7) u71 71),Z2857,Z2857⟩,Z3692⟩⟩,⟨⟨⟨Z187,Z4166,Z187,Z187⟩,⟨(R u91 Z1423 91),Z5192,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2382,(R (R Z6032 u7 7) u71 71),Z2382,Z2382⟩,⟨(R u121 Z3137 121),Z7376,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z665,Z4594,Z665,Z665⟩,⟨(R u91 Z1586 91),(R Z5377 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u98 Z2577 98),Z6612,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3271⟩,⟨⟨(R Z908 u22 22),Z4980,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u101 Z1897 101),Z5509,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u37 Z2716 37),(R (R (R Z6888 u7 7) u71 71) u85 85),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3517⟩,⟨⟨Z1148,(R Z5091 u22 22),Z1148,Z1148⟩,⟨(R Z2219 u108 108),(R Z5754 u36 36),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z2911 u88 88),(R (R Z7092 u7 7) u71 71),(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3824,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5127,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2278 37),Z5793,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2945 121),(R (R Z7137 u7 7) u71 71),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z406,(R Z4299 u56 56),Z406,Z406⟩,⟨Z1501,(R Z5313 u22 22),Z1501,Z1501⟩,⟨Z2435,(R (R Z6127 u7 7) u71 71),Z2435,Z2435⟩,⟨Z3183,(R Z7599 u85 85),Z3183,Z3183⟩⟩,⟨⟨Z705,(R Z4714 u56 56),Z705,Z705⟩,⟨(R u98 Z1752 98),Z5406,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2623,(R (R Z6740 u7 7) u71 71),Z2623,Z2623⟩,Z3308⟩,⟨⟨(R u27 Z945 27),Z5026,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1972 37),Z5591,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2792,Z6956,Z2792,Z2792⟩,Z3591⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3873,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u91 Z1378 91),(R Z5154 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2332,Z5844,Z2332,Z2332⟩,⟨(R u121 Z2980 121),(R (R Z7161 u7 7) u71 71),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u10 Z485 10),Z4374,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1533,Z5337,Z1533,Z1533⟩,⟨(R u80 Z2471 80),(R (R Z6160 u7 7) u71 71),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3204,Z7773,Z3204,Z3204⟩⟩,⟨⟨(R Z776 u71 71),Z4918,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R Z1812 u97 97),(R Z5430 u22 22),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2662,Z6800,Z2662,Z2662⟩,Z3357⟩,⟨⟨Z1005,Z5049,Z1005,Z1005⟩,⟨(R u72 Z2053 72),Z5656,(R u72 Z2053 72),(R u72 Z2053 72)⟩,⟨(R Z2829 u56 56),Z7011,(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3647⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4098,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u27 Z1395 27),Z5178,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2365,(R (R Z5958 u7 7) u71 71),Z2365,Z2365⟩,⟨Z3100,(R Z7327 u85 85),Z3100,Z3100⟩⟩,⟨⟨(R u44 (R u10 Z569 10) 44),(R Z4538 u56 56),(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨Z1552,Z5360,Z1552,Z1552⟩,⟨Z2542,(R Z6416 u85 85),Z2542,Z2542⟩,⟨Z3251,Z7809,Z3251,Z3251⟩⟩,⟨⟨Z830,Z4945,Z830,Z830⟩,⟨(R u37 Z1879 37),(R (R Z5477 u22 22) u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2688,Z6859,Z2688,Z2688⟩,Z3447⟩,⟨⟨(R Z1065 u22 22),Z5075,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u44 (R u10 Z2121 10) 44),(R Z5728 u56 56),(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,⟨Z2888,(R (R Z7063 u7 7) u71 71),Z2888,Z2888⟩,Z3703⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z4182,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u91 Z1428 91),Z5206,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2409,Z6070,Z2409,Z2409⟩,⟨(R u121 Z3144 121),Z7388,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z670,Z4626,Z670,Z670⟩,⟨(R u91 Z1596 91),Z5383,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u98 Z2581 98),Z6622,(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3280⟩,⟨⟨Z914,Z4989,Z914,Z914⟩,⟨(R u101 (R Z1904 u97 97) 101),(R Z5532 u36 36),(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,⟨(R u101 Z2738 101),(R (R Z6895 u7 7) u71 71),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3540⟩,⟨⟨(R u24 Z1155 24),(R Z5105 u36 36),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u44 Z2224 44),(R (R Z5764 u36 36) u56 56),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2929 57),(R (R (R Z7098 u7 7) u71 71) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3787⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28615 ok28615)
