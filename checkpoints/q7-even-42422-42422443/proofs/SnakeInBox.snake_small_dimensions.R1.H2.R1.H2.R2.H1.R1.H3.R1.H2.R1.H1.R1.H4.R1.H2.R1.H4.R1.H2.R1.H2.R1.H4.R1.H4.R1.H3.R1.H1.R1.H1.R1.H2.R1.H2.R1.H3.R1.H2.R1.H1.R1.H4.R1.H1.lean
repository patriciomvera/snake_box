import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s32363 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490121) (lf 57349) (lf 57349)) (node (lf 1335331) (lf 109964249792584) (lf 1335331) (lf 1335331)) (node (lf 17114325151) (lf 131954281021504) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 8707502790911056789516) (lf 1892455) (lf 1892455))) (node (node (lf 6198790635083801870468) (lf 3383707) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 163831125229602) (lf 1144050657881211000) (lf 163831125229602) (lf 163831125229602)) (node (lf 14027399305) (lf 891789700019830796) (lf 14027399305) (lf 14027399305)) (node (lf 111830139851395718072385586) (lf 6493992582353198022670) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161240211) (lf 837755301926486044) (lf 14161240211) (lf 14161240211)) (node (lf 8855301943827497320592) (lf 139647641436256) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6107603027) (lf 96765613596720) (lf 6107603027) (lf 6107603027)) (node (lf 2072701) (lf 8707800032884510294036) (lf 2072701) (lf 2072701))) (node (node (lf 8043618172539944263818) (lf 136352529481848) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105016045559963) (lf 131953073684526) (lf 105016045559963) (lf 105016045559963)) (node (lf 16846119067) (lf 78074453426190) (lf 16846119067) (lf 16846119067)) (node (lf 3195163) (lf 8707709976285125509168) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 95119098552483) (lf 1117009265149542484) (lf 95119098552483) (lf 95119098552483)) (node (lf 581699) (lf 76974941724684) (lf 581699) (lf 581699)) (node (lf 16711983305) (lf 6936714439023520940044) (lf 16711983305) (lf 16711983305))) (node (node (lf 95118293082253) (lf 13087637648) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062952877965025444) (lf 86871083057182) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1925339) (lf 1112496869630050318) (lf 1925339) (lf 1925339)) (node (lf 8121131093) (lf 7674692289463813898254) (lf 8121131093) (lf 8121131093))) (node (node (lf 7822230220957885309074) (lf 864777999202385950) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93091568007182266614972436) (lf 774706007795548188) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 2007253) (lf 135802303545404) (lf 2007253) (lf 2007253)) (node (lf 115457138711704186634616894) (lf 7305757414586021543962) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12684861595) (lf 1116988374428614702) (lf 12684861595) (lf 12684861595)) (node (lf 68723839311925) (lf 131954818515016) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825364451415) (lf 936833394015862810) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424553) (lf 1062946277673500720) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630814725) (lf 3457383) (lf 4630814725) (lf 4630814725)) (node (lf 3154452519) (lf 125357412614240) (lf 3154452519) (lf 3154452519)) (node (lf 1630279) (lf 107764153122884) (lf 1630279) (lf 1630279)) (node (lf 24428519524) (lf 7674692288364302270476) (lf 24428519524) (lf 24428519524))) (node (node (lf 113810124972175) (lf 13087408224) (lf 113810124972175) (lf 113810124972175)) (node (lf 855780697969049742) (lf 139649520631934) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6376005711) (lf 806241100657721370) (lf 6376005711) (lf 6376005711)) (node (lf 16443416757) (lf 8707863079980758712334) (lf 16443416757) (lf 16443416757))) (node (node (lf 1261038683667218452) (lf 864783496760524840) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 2023609) (lf 1144046257217454108) (lf 2023609) (lf 2023609)) (node (lf 14967038103) (lf 135802974634054) (lf 14967038103) (lf 14967038103)) (node (lf 3162371) (lf 936833393478991898) (lf 3162371) (lf 3162371))) (node (node (lf 10551960982613777399830) (lf 878307492936286266) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115557073053) (lf 9297969756748374245422) (lf 106115557073053) (lf 106115557073053)) (node (lf 193522637217886) (lf 999895883427070000) (lf 193522637217886) (lf 193522637217886)) (node (lf 3473717) (lf 8191246189211708604484) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9597689991) (lf 3391859) (lf 9597689991) (lf 9597689991)) (node (lf 92919941079177) (lf 131956831969382) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490512069) (lf 12013600896) (lf 13490512069) (lf 13490512069)) (node (lf 9298240007367613317292) (lf 8707863078881247084556) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 97316510998665) (lf 900803497686532120) (lf 97316510998665) (lf 97316510998665)) (node (lf 97318524493969) (lf 1116994971833925690) (lf 97318524493969) (lf 97318524493969)) (node (lf 1712209) (lf 936847139790258212) (lf 1712209) (lf 1712209)) (node (lf 2056315) (lf 792714906867990548) (lf 2056315) (lf 2056315))) (node (node (lf 17044376608787) (lf 102266125246522) (lf 17044376608787) (lf 17044376608787)) (node (lf 8120705081) (lf 6862999535715749363752) (lf 8120705081) (lf 8120705081)) (node (lf 136353804779672) (lf 882782501905924108) (lf 136353804779672) (lf 136353804779672)) (node (lf 3293453) (lf 7674728330355460833316) (lf 3293453) (lf 3293453))) (node (node (lf 10671595673) (lf 105562445185088) (lf 10671595673) (lf 10671595673)) (node (lf 4362592287) (lf 1144046258425413678) (lf 4362592287) (lf 4362592287)) (node (lf 15906676963) (lf 1062958372838277190) (lf 15906676963) (lf 15906676963)) (node (lf 3326269) (lf 999913475076243536) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 286727) (lf 3260747) (lf 286727) (lf 286727)) (node (lf 811043) (lf 1117002671837872200) (lf 811043) (lf 811043)) (node (lf 70922862534705) (lf 1135039060378615872) (lf 70922862534705) (lf 70922862534705)) (node (lf 15504007335) (lf 7305577262904345001996) (lf 15504007335) (lf 15504007335))) (node (node (lf 7379454317793767399558) (lf 85771235647516) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 163831125229602) (lf 131951597060120) (lf 163831125229602) (lf 163831125229602)) (node (lf 181425459019842) (lf 999876089398845452) (lf 181425459019842) (lf 181425459019842)) (node (lf 2007219) (lf 8191093037137563779086) (lf 2007219) (lf 2007219))) (node (node (lf 29139004497941) (lf 85771235885084) (lf 29139004497941) (lf 29139004497941)) (node (lf 483379) (lf 136355549151352) (lf 483379) (lf 483379)) (node (lf 8043744303020015894674) (lf 882808893070671932) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 14020088513050675347516) (lf 7305649328194964455450) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15944730714125) (lf 139651064365182) (lf 15944730714125) (lf 15944730714125)) (node (lf 1126004373065261234) (lf 864790096044884020) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 138553096569036) (lf 846758102933405716) (lf 138553096569036) (lf 138553096569036)) (node (lf 3326235) (lf 8191237171017337569328) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1335435) (lf 3318163) (lf 1335435) (lf 1335435)) (node (lf 125905692598437) (lf 117657073090646) (lf 125905692598437) (lf 125905692598437)) (node (lf 1859779) (lf 78074453352462) (lf 1859779) (lf 1859779)) (node (lf 16174882985) (lf 8191093036038052151308) (lf 16174882985) (lf 16174882985))) (node (node (lf 7527046280383705464964) (lf 107214464483380) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488437388) (lf 94569275457576) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027432133) (lf 1112503466699915278) (lf 14027432133) (lf 14027432133)) (node (lf 7852564565) (lf 7305793436785970806798) (lf 7852564565) (lf 7852564565))) (node (node (lf 1237015) (lf 86870747512862) (lf 1237015) (lf 1237015)) (node (lf 6936804533563976614036) (lf 131952939335708) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443416725) (lf 1112503470323793988) (lf 16443416725) (lf 16443416725)) (node (lf 1148555360443547838) (lf 846761400931418138) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 12684861581) (lf 1144021519413788718) (lf 12684861581) (lf 12684861581)) (node (lf 11658900734477227950108) (lf 16107536480) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 105784551419033653416149022) (lf 792723703497883684) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162411) (lf 8707746011679214305340) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221568645) (lf 3244397) (lf 13221568645) (lf 13221568645)) (node (lf 11745435815) (lf 16107724896) (lf 11745435815) (lf 11745435815)) (node (lf 8486466157489772093634) (lf 108860778930246) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 139104396091627) (lf 7305793435686459179020) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7600842271574581174410) (lf 16107307147) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 855780697969049742) (lf 1035923581471342638) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 647239) (lf 891811142845382682) (lf 647239) (lf 647239)) (node (lf 974951) (lf 7674539170375017906196) (lf 974951) (lf 974951))) (node (node (lf 84122774184073) (lf 1026927928699289640) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564839) (lf 131952939352094) (lf 1564839) (lf 1564839)) (node (lf 14430150857) (lf 1112518864292118608) (lf 14430150857) (lf 14430150857)) (node (lf 3318163) (lf 7231916400593078714404) (lf 3318163) (lf 3318163))) (node (node (lf 12819095707) (lf 131954483085370) (lf 12819095707) (lf 12819095707)) (node (lf 139100905971885) (lf 9297996778346138517550) (lf 139100905971885) (lf 139100905971885)) (node (lf 15772459235) (lf 891816089439748156) (lf 15772459235) (lf 15772459235)) (node (lf 3424567) (lf 8707800059272789360708) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134610055) (lf 3408249) (lf 10134610055) (lf 10134610055)) (node (lf 11342766217) (lf 1144040758518464614) (lf 11342766217) (lf 11342766217)) (node (lf 114912455614601) (lf 806229005090111500) (lf 114912455614601) (lf 114912455614601)) (node (lf 201217473626158) (lf 7231790287708884205582) (lf 201217473626158) (lf 201217473626158))) (node (node (lf 114910844559501) (lf 131954482806808) (lf 114910844559501) (lf 114910844559501)) (node (lf 132503030849681) (lf 1116998270368809024) (lf 132503030849681) (lf 132503030849681)) (node (lf 184724396580942) (lf 1062947929356861476) (lf 184724396580942) (lf 184724396580942)) (node (lf 8523833435) (lf 8191201126827155750932) (lf 8523833435) (lf 8523833435))) (node (node (lf 32437673615379) (lf 109964250415176) (lf 32437673615379) (lf 32437673615379)) (node (lf 12953526453) (lf 9297996775047603634216) (lf 12953526453) (lf 12953526453)) (node (lf 8255168603) (lf 1062926487001071628) (lf 8255168603) (lf 8255168603)) (node (lf 3244303) (lf 7674737337554715590692) (lf 3244303) (lf 3244303))) (node (node (lf 12953313433) (lf 1035933476740448320) (lf 12953313433) (lf 12953313433)) (node (lf 8523341883) (lf 9371810779537410097204) (lf 8523341883) (lf 8523341883)) (node (lf 130307497681061) (lf 114358337142864) (lf 130307497681061) (lf 130307497681061)) (lf 3440961)))) (node (node (node (node (lf 548899) (lf 3211601) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 1144024269602144328) (lf 1351717) (lf 1351717)) (node (lf 12953575613) (lf 1026930672914923592) (lf 12953575613) (lf 12953575613)) (node (lf 16711999717) (lf 666609719254876172) (lf 16711999717) (lf 16711999717))) (node (node (lf 1269899) (lf 107212585435160) (lf 1269899) (lf 1269899)) (node (lf 103915728511117) (lf 864776900026302492) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925325) (lf 98415686975500) (lf 1925325) (lf 1925325)) (node (lf 2056371) (lf 7231916388498450808846) (lf 2056371) (lf 2056371))) (node (node (lf 83417800140907063963435012) (lf 131954482839580) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1466531) (lf 7379400274593406222360) (lf 1466531) (lf 1466531)) (node (lf 1531287650685304852) (lf 936852081955274803) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16980549869) (lf 6936768489915630878746) (lf 16980549869) (lf 16980549869))) (node (node (lf 10537361557) (lf 878307492130979886) (lf 10537361557) (lf 10537361557)) (node (lf 1548349) (lf 1116991675178090548) (lf 1548349) (lf 1548349)) (node (lf 1135026967093543068) (lf 999880490264281108) (lf 1135026967093543068) (lf 1135026967093543068)) (node (lf 3490079) (lf 8191246178216592326704) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597603) (lf 3539297) (lf 1597603) (lf 1597603)) (node (lf 6641602578041397330052) (lf 131955757768790) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953868501719538221060) (lf 98416626565146) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1080990369708572840) (lf 7231916387398939181068) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 43432789794823) (lf 107215269789760) (lf 43432789794823) (lf 43432789794823)) (node (lf 3288719399) (lf 131952670801960) (lf 3288719399) (lf 3288719399)) (node (lf 1679557) (lf 806234503185203220) (lf 1679557) (lf 1679557)) (node (lf 16712114405) (lf 882783600880680974) (lf 16712114405) (lf 16712114405))) (node (node (lf 5838725143) (lf 131954482855966) (lf 5838725143) (lf 5838725143)) (node (lf 9002857884217955877012) (lf 1080966175619760156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 936857586157355078) (lf 1761367) (lf 1761367)) (node (lf 70927023841345) (lf 8707745992987516633114) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10537312397) (lf 131953476067380) (lf 10537312397) (lf 10537312397)) (node (lf 106115557187741) (lf 138554572636284) (lf 106115557187741) (lf 106115557187741)) (node (lf 1144036915530088654) (lf 936838891574001700) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3309867) (lf 8707755018878469062716) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074183301) (lf 3162479) (lf 11074183301) (lf 11074183301)) (node (lf 15503581351) (lf 138551552344160) (lf 15503581351) (lf 15503581351)) (node (lf 8486466157489704943750) (lf 114358337069136) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091565) (lf 882782501369053196) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 97316511015053) (lf 138551552508028) (lf 97316511015053) (lf 97316511015053)) (node (lf 1369129474381430824) (lf 864790094165835828) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 647183) (lf 1112511164086730778) (lf 647183) (lf 647183)) (node (lf 2023655) (lf 7674584206371291693076) (lf 2023655) (lf 2023655))) (node (node (lf 12416393365) (lf 1116985075893731368) (lf 12416393365) (lf 12416393365)) (node (lf 2023591) (lf 94569275064360) (lf 2023591) (lf 2023591)) (node (lf 14430052505) (lf 122054381592670) (lf 14430052505) (lf 14430052505)) (node (lf 3482023) (lf 792723702961012772) (lf 3482023) (lf 3482023))) (node (node (lf 12819095695) (lf 1144016569262653498) (lf 12819095695) (lf 12819095695)) (node (lf 9298023808194401697964) (lf 900815589428756526) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 59930162520133) (lf 103363220865084) (lf 59930162520133) (lf 59930162520133)) (node (lf 3359035) (lf 1062957272789778500) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13356032135) (lf 3506553) (lf 13356032135) (lf 13356032135)) (node (lf 101716168319113) (lf 138554572365948) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027399365) (lf 1112485874379390988) (lf 14027399365) (lf 14027399365)) (node (lf 132507057660081) (lf 666610818766503950) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14027202705) (lf 1143997877564981272) (lf 14027202705) (lf 14027202705)) (node (lf 132504104607917) (lf 131954818285640) (lf 132504104607917) (lf 132504104607917)) (node (lf 132505178546321) (lf 882803945067020336) (lf 132505178546321) (lf 132505178546321)) (node (lf 16980599019) (lf 7674728321559367811092) (lf 16980599019) (lf 16980599019))) (node (node (lf 10404368998033204142098) (lf 13087637600) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12953526441) (lf 131952670408744) (lf 12953526441) (lf 12953526441)) (node (lf 1827035) (lf 738668413341433870) (lf 1827035) (lf 1827035)) (node (lf 3227925) (lf 8707800041680603316260) (lf 3227925) (lf 3227925))) (node (node (lf 12953297041) (lf 1116998270033264704) (lf 12953297041) (lf 12953297041)) (node (lf 12953575599) (lf 1135039059573309492) (lf 12953575599) (lf 12953575599)) (node (lf 15906676901) (lf 5460875833932270125068) (lf 15906676901) (lf 15906676901)) (lf 3178821)))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1204357) (lf 1204357)) (node (lf 10773348927599102173218) (lf 1026937272601968724) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 12953526449) (lf 139654083887200) (lf 12953526449) (lf 12953526449)) (node (lf 16711999657) (lf 7674539165976971395084) (lf 16711999657) (lf 16711999657))) (node (node (lf 17985282052) (lf 107212988088350) (lf 17985282052) (lf 17985282052)) (node (lf 130304812884133) (lf 1116978479159509020) (lf 130304812884133) (lf 130304812884133)) (node (lf 1925327) (lf 806234502782550030) (lf 1925327) (lf 1925327)) (node (lf 9224480056518695862450) (lf 8707655914397899292686) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117110136316053) (lf 1144021518205829148) (lf 117110136316053) (lf 117110136316053)) (node (lf 33538661720085) (lf 131952939302936) (lf 33538661720085) (lf 33538661720085)) (node (lf 14295916693) (lf 999902483382517820) (lf 14295916693) (lf 14295916693)) (node (lf 1139548161054703804) (lf 8191147086930162090010) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 86322065875085) (lf 107214061436974) (lf 86322065875085) (lf 86322065875085)) (node (lf 33539064504349) (lf 1135009372222488634) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690034719) (lf 792718205939744794) (lf 53332690034719) (lf 53332690034719)) (node (lf 3309861) (lf 8707800048277673082928) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483134469) (lf 3506533) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 1135024766928781398) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7822338331541218279556) (lf 98418102960176) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906726115) (lf 8707655913298387664908) (lf 15906726115) (lf 15906726115))) (node (node (lf 1216014783430647814) (lf 116561319952468) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 3154436111) (lf 11543904352) (lf 3154436111) (lf 3154436111)) (node (lf 1679501) (lf 936847138716516372) (lf 1679501) (lf 1679501)) (node (lf 16980549845) (lf 891790800135438350) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429642887) (lf 94569275416616) (lf 14429642887) (lf 14429642887)) (node (lf 1515699) (lf 9371909845535072895004) (lf 1515699) (lf 1515699)) (node (lf 14967038163) (lf 1062958375723958342) (lf 14967038163) (lf 14967038163)) (node (lf 70926889590881) (lf 8707755000186771390490) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 17044242358287) (lf 1135014320561684532) (lf 17044242358287) (lf 17044242358287)) (node (lf 139100906021037) (lf 7084360467899201519662) (lf 139100906021037) (lf 139100906021037)) (node (lf 1144036915261587614) (lf 846773496096194608) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3309873) (lf 936852085176664124) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1105927) (lf 3309935) (lf 1105927) (lf 1105927)) (node (lf 10920724719606218145828) (lf 131956697751652) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 180325276262470) (lf 122054918463582) (lf 180325276262470) (lf 180325276262470)) (node (lf 9298240007368016167084) (lf 891789700623810572) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11879456911) (lf 94568201674776) (lf 11879456911) (lf 11879456911)) (node (lf 167130062790696) (lf 864793392700719162) (lf 167130062790696) (lf 167130062790696)) (node (lf 14966972615) (lf 846775147242684452) (lf 14966972615) (lf 14966972615)) (node (lf 1693419988264583224) (lf 7305703368091958116372) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 12416393353) (lf 95669055479854) (lf 12416393353) (lf 12416393353)) (node (lf 3825639449) (lf 7084333443002902364200) (lf 3825639449) (lf 3825639449)) (node (lf 16711852185) (lf 693631317556019212) (lf 16711852185) (lf 16711852185)) (node (lf 3178765) (lf 8191201135623248773156) (lf 3178765) (lf 3178765))) (node (node (lf 122606218076303) (lf 954868683447631936) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298023808193998979228) (lf 1144009971320225838) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13134604257418382426148) (lf 1062957273326649412) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3195197) (lf 8707863110767084290118) (lf 3195197) (lf 3195197)))) (node (node (node (lf 92919001325703) (lf 3416479) (lf 92919001325703) (lf 92919001325703)) (node (lf 12416589993) (lf 139654084452478) (lf 12416589993) (lf 12416589993)) (node (lf 13490495625) (lf 882782500765073420) (lf 13490495625) (lf 13490495625)) (node (lf 958547) (lf 7305604285601620901902) (lf 958547) (lf 958547))) (node (node (lf 10134659219) (lf 107213927710748) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607889) (lf 1144031962760986710) (lf 132504104607889) (lf 132504104607889)) (node (lf 1080978823360118928) (lf 936847140595564592) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 17114816731) (lf 7674737328758622568468) (lf 17114816731) (lf 17114816731))) (node (node (lf 87421711769747) (lf 16107536523) (lf 87421711769747) (lf 87421711769747)) (node (lf 9150449853405299277976) (lf 954858790057574446) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14967070931) (lf 891790800672309262) (lf 14967070931) (lf 14967070931)) (node (lf 3473689) (lf 7231970450385677025328) (lf 3473689) (lf 3473689))) (node (node (lf 105563720745112) (lf 1144019867797536832) (lf 105563720745112) (lf 105563720745112)) (node (lf 12819325087) (lf 131953878368314) (lf 12819325087) (lf 12819325087)) (node (lf 134706081079461) (lf 7231763265011608305676) (lf 134706081079461) (lf 134706081079461)) (lf 3342661))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 1035937878545055816) (lf 2617548835) (lf 2617548835)) (node (lf 1581121) (lf 9298194946625347829824) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 639588121490604044) (lf 6912794663) (lf 6912794663))) (node (node (lf 7379382255801213173892) (lf 3441023) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 19998818338) (lf 1144052856904466556) (lf 19998818338) (lf 19998818338)) (node (lf 1646729) (lf 1112497969007476748) (lf 1646729) (lf 1646729)) (node (lf 2056437) (lf 7231862345302922264590) (lf 2056437) (lf 2056437))) (node (node (lf 7748434236364146507923) (lf 864776899690758172) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8855301943827497287824) (lf 1035953268285292644) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14430150867) (lf 98418102894640) (lf 14430150867) (lf 14430150867)) (node (lf 70926889558125) (lf 936830094944108564) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 8043618171440365453450) (lf 138550008963196) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001394393243) (lf 1116988376643207214) (lf 138001394393243) (lf 138001394393243)) (node (lf 16980336797) (lf 693635715602530324) (lf 16980336797) (lf 16980336797)) (node (lf 3244315) (lf 846773495559323696) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 99517145063587) (lf 1117009268907638868) (lf 99517145063587) (lf 99517145063587)) (node (lf 1614019) (lf 135799082385420) (lf 1614019) (lf 1614019)) (node (lf 16711983273) (lf 7231862344203410636812) (lf 16711983273) (lf 16711983273))) (node (node (lf 112711552868493) (lf 95667176431662) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693858444) (lf 1116979578671136798) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1794187) (lf 891811142040076302) (lf 1794187) (lf 1794187)) (node (lf 8121131061) (lf 8191201123528620867598) (lf 8121131061) (lf 8121131061))) (node (node (lf 7822230218758660702340) (lf 878307491057238046) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916265447589) (lf 1080950782456741916) (lf 103916265447589) (lf 103916265447589)) (node (lf 1745045) (lf 891820490371940420) (lf 1745045) (lf 1745045)) (node (lf 140204578693311) (lf 7674692296060883664922) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 10537312397) (lf 1116999921649516590) (lf 10537312397) (lf 10537312397)) (node (lf 68723839311901) (lf 1117002670294368328) (lf 68723839311901) (lf 68723839311901)) (node (lf 52232909938719) (lf 999883788799164442) (lf 52232909938719) (lf 52232909938719)) (node (lf 3457321) (lf 7305793462074738245692) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9463472261) (lf 3539303) (lf 9463472261) (lf 9463472261)) (node (lf 6912548903) (lf 126453166162016) (lf 6912548903) (lf 6912548903)) (node (lf 56630687899719) (lf 135802840481860) (lf 56630687899719) (lf 56630687899719)) (node (lf 24428642413) (lf 8191201122429109239820) (lf 24428642413) (lf 24428642413))) (node (node (lf 6420178585566483398790) (lf 125353990381668) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 104465417232550) (lf 900815592649981998) (lf 104465417232550) (lf 104465417232550)) (node (lf 663631) (lf 1112485875318915098) (lf 663631) (lf 663631)) (node (lf 9298276040562678857908) (lf 999877191192526862) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 153935386189846) (lf 878307491728326696) (lf 153935386189846) (lf 153935386189846)) (node (lf 1564851) (lf 783720903766032414) (lf 1564851) (lf 1564851)) (node (lf 14430036119) (lf 999913478498795600) (lf 14430036119) (lf 14430036119)) (node (lf 3195139) (lf 8707863086577828479002) (lf 3195139) (lf 3195139))) (node (node (lf 10551960982613777367054) (lf 102263910301754) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 139101174472877) (lf 7084387489496965791790) (lf 139101174472877) (lf 139101174472877)) (node (lf 1585337444088922192) (lf 1062946278210371632) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3506485) (lf 8707755023276515573828) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10134560903) (lf 3473779) (lf 10134560903) (lf 10134560903)) (node (lf 11342766245) (lf 1117019160754192486) (lf 11342766245) (lf 11342766245)) (node (lf 110514274869385) (lf 9127854199) (lf 110514274869385) (lf 110514274869385)) (node (lf 8523669551) (lf 999876091680899084) (lf 8523669551) (lf 8523669551))) (node (node (lf 114908697043081) (lf 83572212629528) (lf 114908697043081) (lf 114908697043081)) (node (lf 132503030849705) (lf 1135009370343440442) (lf 132503030849705) (lf 132503030849705)) (node (lf 1513262256791076936) (lf 1112503468176310308) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8523849851) (lf 7231970434992514236436) (lf 8523849851) (lf 8523849851))) (node (node (lf 32437673631771) (lf 107214867365946) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825541145) (lf 7084360464600666636328) (lf 3825541145) (lf 3825541145)) (node (lf 136353670561944) (lf 891789701160681484) (lf 136353670561944) (lf 136353670561944)) (node (lf 3326221) (lf 8191237164420267802660) (lf 3326221) (lf 3326221))) (node (node (lf 10671595665) (lf 107215269396544) (lf 10671595665) (lf 10671595665)) (node (lf 8523358271) (lf 9298276001523035996206) (lf 8523358271) (lf 8523358271)) (node (lf 15369789637) (lf 108860779003974) (lf 15369789637) (lf 15369789637)) (node (lf 3350935) (lf 1062971566440939614) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548871) (lf 3293515) (lf 548871) (lf 548871)) (node (lf 11208532131) (lf 1135017066589290568) (lf 11208532131) (lf 11208532131)) (node (lf 11806208975238779568176) (lf 1144046259633373248) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15503777959) (lf 7674512144379207122956) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379454317793767399556) (lf 102263910064186) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 103915728511141) (lf 94568470151196) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695949) (lf 999897532962947084) (lf 1695949) (lf 1695949)) (node (lf 2056439) (lf 8707601871202370748430) (lf 2056439) (lf 2056439))) (node (node (lf 46731190542357) (lf 107212853477404) (lf 46731190542357) (lf 46731190542357)) (node (lf 417827) (lf 138554572406908) (lf 417827) (lf 417827)) (node (lf 1744981) (lf 891816085010481203) (lf 1744981) (lf 1744981)) (node (lf 16980599021) (lf 7674584209669826576410) (lf 16980599021) (lf 16980599021))) (node (node (lf 33537051025429) (lf 878300895061114926) (lf 33537051025429) (lf 33537051025429)) (node (lf 9224227824150620029082) (lf 900818893063913524) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 119860996178076) (lf 882786899952435220) (lf 119860996178076) (lf 119860996178076)) (node (lf 3359007) (lf 8707746005082144538672) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597579) (lf 3375457) (lf 1597579) (lf 1597579)) (node (lf 99517145063557) (lf 117660831187030) (lf 99517145063557) (lf 99517145063557)) (node (lf 1613893) (lf 135799216603150) (lf 1613893) (lf 1613893)) (node (lf 16711753897) (lf 8707601870102859120652) (lf 16711753897) (lf 16711753897))) (node (node (lf 7527046286980976582794) (lf 102264246198330) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1433647) (lf 837761899331797032) (lf 1433647) (lf 1433647)) (node (lf 1712333) (lf 1062947927880466446) (lf 1712333) (lf 1712333)) (node (lf 7852564533) (lf 7674728318260832927758) (lf 7852564533) (lf 7852564533))) (node (node (lf 2080579607) (lf 107212987695134) (lf 2080579607) (lf 2080579607)) (node (lf 9002857885867424759972) (lf 7379508363183486566428) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443416773) (lf 1062957276212330564) (lf 16443416773) (lf 16443416773)) (node (lf 140204243140798) (lf 7305793443383040573466) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1286285) (lf 878307492533633076) (lf 1286285) (lf 1286285)) (node (lf 11658900736126696718364) (lf 139649520484448) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 105785658228184424664121374) (lf 846766899026427940) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195179) (lf 882808889648119868) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000375941) (lf 3260781) (lf 10000375941) (lf 10000375941)) (node (lf 11342766215) (lf 136348770959456) (lf 11342766215) (lf 11342766215)) (node (lf 7896134315035445444742) (lf 135802974699590) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139104127639725) (lf 7674728317161321299980) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7600842271574514024582) (lf 16107724944) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 104465350049934) (lf 131953073455150) (lf 104465350049934) (lf 104465350049934)) (node (lf 5302181903) (lf 1112497969947000858) (lf 5302181903) (lf 5302181903)) (node (lf 974935) (lf 693635715065659412) (lf 974935) (lf 974935))) (node (node (lf 10268893321) (lf 1035935127954047016) (lf 10268893321) (lf 10268893321)) (node (lf 1564823) (lf 1144008873956327454) (lf 1564823) (lf 1564823)) (node (lf 16711868629) (lf 114361222824016) (lf 16711868629) (lf 16711868629)) (node (lf 3326211) (lf 7305703376888051138596) (lf 3326211) (lf 3326211))) (node (node (lf 14966579355) (lf 1116994971498381370) (lf 14966579355) (lf 14966579355)) (node (lf 139100905971869) (lf 8486367060699206123566) (lf 139100905971869) (lf 139100905971869)) (node (lf 15772475619) (lf 936852085713535036) (lf 15772475619) (lf 15772475619)) (node (lf 3473719) (lf 936856483223175236) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11208351879) (lf 3424633) (lf 11208351879) (lf 11208351879)) (node (lf 101716705222821) (lf 1144040762276560998) (lf 101716705222821) (lf 101716705222821)) (node (lf 1646791) (lf 1112473779751305228) (lf 1646791) (lf 1646791)) (node (lf 201219084238894) (lf 7305577264003856629774) (lf 201219084238894) (lf 201219084238894))) (node (node (lf 11879456905) (lf 1116976279800709144) (lf 11879456905) (lf 11879456905)) (node (lf 106114751766697) (lf 1135012668878323776) (lf 106114751766697) (lf 106114751766697)) (node (lf 184724396580936) (lf 98417297588260) (lf 184724396580936) (lf 184724396580936)) (node (lf 8523833403) (lf 8707709960891962720276) (lf 8523833403) (lf 8523833403))) (node (node (lf 50031738740763) (lf 116561320181844) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416622761) (lf 9150449844055423057960) (lf 12416622761) (lf 12416622761)) (node (lf 6376087579) (lf 76974941798412) (lf 6376087579) (lf 6376087579)) (node (lf 3293455) (lf 8707755005684329529380) (lf 3293455) (lf 3293455))) (node (node (lf 12953313425) (lf 1035935129564659776) (lf 12953313425) (lf 12953313425)) (node (lf 4228243487) (lf 131953475715124) (lf 4228243487) (lf 4228243487)) (node (lf 125909316706469) (lf 1062971566977810526) (lf 125909316706469) (lf 125909316706469)) (lf 3506497)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244369) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894275619) (lf 963886877818667092) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953575601) (lf 1144024264971386952) (lf 12953575601) (lf 12953575601)) (node (lf 16712081639) (lf 6493947545257412608012) (lf 16712081639) (lf 16712081639))) (node (node (lf 1155085) (lf 85771571781660) (lf 1155085) (lf 1155085)) (node (lf 130304812916909) (lf 900805697045331996) (lf 130304812916909) (lf 130304812916909)) (node (lf 1679499) (lf 135799082319884) (lf 1679499) (lf 1679499)) (node (lf 1859795) (lf 7305703364793423233038) (lf 1859795) (lf 1859795))) (node (node (lf 83418980732527781374738436) (lf 1116978478823964700) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466515) (lf 1080949682676662296) (lf 1466515) (lf 1466515)) (node (lf 1531287650685190164) (lf 936852088599216188) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 139104664527037) (lf 7231916395095520575514) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10537361549) (lf 900815592314437678) (lf 10537361549) (lf 10537361549)) (node (lf 35738222026805) (lf 1135006073687605300) (lf 35738222026805) (lf 35738222026805)) (node (lf 138552693850268) (lf 1062930885047582740) (lf 138552693850268) (lf 138552693850268)) (node (lf 3178789) (lf 8707755012281399296048) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7158066364012550996100) (lf 3375461) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113757855906) (lf 1117010364661170262) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11953940559313576148996) (lf 135800021909530) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1117019166727536808) (lf 7305703363693911605260) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 43433863667727) (lf 109960827592776) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637904994319) (lf 95669055520814) (lf 34637904994319) (lf 34637904994319)) (node (lf 15906480325) (lf 806241100255068180) (lf 15906480325) (lf 15906480325)) (node (lf 16712114389) (lf 7674737325460087685134) (lf 16712114389) (lf 16712114389))) (node (node (lf 10671562903) (lf 1116979578335592478) (lf 10671562903) (lf 10671562903)) (node (lf 466967) (lf 9297996768450533867548) (lf 466967) (lf 466967)) (node (lf 47834326425623) (lf 1112503470458011718) (lf 47834326425623) (lf 47834326425623)) (node (lf 70927023808609) (lf 882790197950447642) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 12684861589) (lf 131954483036212) (lf 12684861589) (lf 12684861589)) (node (lf 139101174472891) (lf 139654084264062) (lf 139101174472891) (lf 139101174472891)) (node (lf 1004422578034032798) (lf 999889286357303332) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3326251) (lf 891816088902877244) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221666949) (lf 3211631) (lf 13221666949) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 139647305891936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 135803645788240) (lf 1646665) (lf 1646665)) (node (lf 132507057627309) (lf 7674737324360576057356) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 114908697059469) (lf 139647641542782) (lf 114908697059469) (lf 114908697059469)) (node (lf 1369129474381430824) (lf 900818891184865332) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14027448519) (lf 1062947928685772826) (lf 14027448519) (lf 14027448519)) (node (lf 2023639) (lf 8191093040436098662420) (lf 2023639) (lf 2023639))) (node (node (lf 1253525) (lf 1116999921246863400) (lf 1253525) (lf 1253525)) (node (lf 9076653869361316282518) (lf 131952939434024) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711868569) (lf 135804585246814) (lf 16711868569) (lf 16711868569)) (node (lf 3514795) (lf 7231970443788607258660) (lf 3514795) (lf 3514795))) (node (node (lf 14966579343) (lf 1144021520219095098) (lf 14966579343) (lf 14966579343)) (node (lf 9298023808194401697948) (lf 9298059828740921819182) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 64328745918533) (lf 891820487486259268) (lf 64328745918533) (lf 64328745918533)) (node (lf 3391803) (lf 8191291226307494019142) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7305658333200028598407) (lf 3539321) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416524453) (lf 138554572824700) (lf 12416524453) (lf 12416524453)) (node (lf 14027399365) (lf 846775145632071692) (lf 14027399365) (lf 14027399365)) (node (lf 16174948529) (lf 6051225688587089690638) (lf 16174948529) (lf 16174948529))) (node (node (lf 7674638247921714299016) (lf 756690503801831452) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 132503030833297) (lf 117657408634966) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080978823360118984) (lf 1112496871911751728) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16980599003) (lf 8191237155624174780436) (lf 16980599003) (lf 16980599003))) (node (node (lf 10404369013426501156891) (lf 125355869429860) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12953526425) (lf 810743601981456430) (lf 12953526425) (lf 12953526425)) (node (lf 1794259) (lf 792711608869978126) (lf 1794259) (lf 1794259)) (node (lf 3375385) (lf 936838891037130788) (lf 3375385) (lf 3375385))) (node (node (lf 12953264273) (lf 1116999922857476160) (lf 12953264273) (lf 12953264273)) (node (lf 12953575583) (lf 1144046258828066868) (lf 12953575583) (lf 12953575583)) (node (lf 16443547845) (lf 6051171644292049518604) (lf 16443547845) (lf 16443547845)) (lf 3195205)))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 10773348921001831055364) (lf 1035944471856726100) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 869299194305118384) (lf 1144050660901109880) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16712081637) (lf 8191048000041778364428) (lf 16712081637) (lf 16712081637))) (node (node (lf 17985404941) (lf 92368641548328) (lf 17985404941) (lf 17985404941)) (node (lf 130303739076749) (lf 1134992877669023772) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695883) (lf 806241099852414990) (lf 1695883) (lf 1695883)) (node (lf 2007157) (lf 792711608333107214) (lf 2007157) (lf 2007157))) (node (node (lf 117110136348821) (lf 94568604327966) (lf 117110136348821) (lf 117110136348821)) (node (lf 93089501971846011145191444) (lf 7379508360984463310872) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14295916741) (lf 1112511166368432188) (lf 14295916741) (lf 14295916741)) (node (lf 2089087) (lf 8707655920994969059354) (lf 2089087) (lf 2089087))) (node (node (lf 103914386186389) (lf 1026927929101942830) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570860085) (lf 131954281644096) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701911) (lf 846761401468289050) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326245) (lf 936845488106897456) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630618117) (lf 3539301) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113757855876) (lf 1144031962425442390) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8412634141899923931268) (lf 135801498304560) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16846266603) (lf 792710508821479436) (lf 16846266603) (lf 16846266603))) (node (node (lf 1216014783430770703) (lf 117657408987222) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 385039) (lf 125355869470820) (lf 385039) (lf 385039)) (node (lf 15906480269) (lf 1062947928283119636) (lf 15906480269) (lf 15906480269)) (node (lf 16980549813) (lf 8191291195521168441358) (lf 16980549813) (lf 16980549813))) (node (node (lf 7895918115861830975622) (lf 107213927809064) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564857) (lf 131951865102364) (lf 1564857) (lf 1564857)) (node (lf 14430134471) (lf 1062958371697426502) (lf 14430134471) (lf 14430134471)) (node (lf 70926889590849) (lf 891797397205205018) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 52228882915351) (lf 1144013270727770164) (lf 52228882915351) (lf 52228882915351)) (node (lf 106115557138605) (lf 810743596881182766) (lf 106115557138605) (lf 106115557138605)) (node (lf 9371950412022486253726) (lf 882802293115224112) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3326257) (lf 8707863105269526151228) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1543626759) (lf 3342703) (lf 1543626759) (lf 1543626759)) (node (lf 1333096278779019300) (lf 1117018065000661092) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 180325276262468) (lf 135804585312350) (lf 180325276262468) (lf 180325276262468)) (node (lf 8855504637150434525356) (lf 8191291194421656813580) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14026940559) (lf 107213927677976) (lf 14026940559) (lf 14026940559)) (node (lf 106114751783085) (lf 102264245846074) (lf 106114751783085) (lf 106114751783085)) (node (lf 13893165199) (lf 882803944261713956) (lf 13893165199) (lf 13893165199)) (node (lf 1693423836756623416) (lf 7674638249566820237332) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1253513) (lf 107214062059566) (lf 1253513) (lf 1253513)) (node (lf 8120639541) (lf 9150368779262130241576) (lf 8120639541) (lf 8120639541)) (node (lf 136353804878024) (lf 738667313829806092) (lf 136353804878024) (lf 136353804878024)) (node (lf 3195149) (lf 8707709969688055742500) (lf 3195149) (lf 3195149))) (node (node (lf 122606218043535) (lf 954870336271843392) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564735) (lf 9150620984139798331438) (lf 1564735) (lf 1564735)) (node (lf 13134568224772871192612) (lf 107761267376196) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3244349) (lf 999907977518104646) (lf 3244349) (lf 3244349)))) (node (node (node (lf 110512261111943) (lf 3473789) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879653513) (lf 1135043454868357240) (lf 11879653513) (lf 11879653513)) (node (lf 13490495625) (lf 1112496869495832588) (lf 13490495625) (lf 13490495625)) (node (lf 958515) (lf 7674539167076483022862) (lf 958515) (lf 958515))) (node (node (lf 10403094675) (lf 783712106397941788) (lf 10403094675) (lf 10403094675)) (node (lf 7084346957107568115856) (lf 16107307104) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1080978823360086160) (lf 1112503468981616688) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 17114816699) (lf 8707754996888236507156) (lf 17114816699) (lf 17114816699))) (node (node (lf 102815008792731) (lf 16107536451) (lf 102815008792731) (lf 102815008792731)) (node (lf 1531963) (lf 963865989312331822) (lf 1531963) (lf 1531963)) (node (lf 16846151899) (lf 936826796946096142) (lf 16846151899) (lf 16846151899)) (node (lf 3490073) (lf 7305757426680649449520) (lf 3490073) (lf 3490073))) (node (node (lf 105563720745104) (lf 1144021520621748288) (lf 105563720745104) (lf 105563720745104)) (node (lf 17114325179) (lf 1080989267377553466) (lf 17114325179) (lf 17114325179)) (node (lf 130307497435301) (lf 7305550241306580729868) (lf 130307497435301) (lf 130307497435301)) (lf 3162439))))) (node (node (node (node (node (lf 548869) (lf 3195211) (lf 548869) (lf 548869)) (node (lf 303139) (lf 131954818703432) (lf 303139) (lf 303139)) (node (lf 70922862583857) (lf 9371981922920320254016) (lf 70922862583857) (lf 70922862583857)) (node (lf 13208400238163494748198) (lf 6493920523659648335884) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 7379454313395251101828) (lf 9664815171) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 19998916654) (lf 94568201715736) (lf 19998916654) (lf 19998916654)) (node (lf 647235) (lf 936847138179645452) (lf 647235) (lf 647235)) (node (lf 2007267) (lf 7305649321597894688782) (lf 2007267) (lf 2007267))) (node (node (lf 1220629) (lf 864776894858919964) (lf 1220629) (lf 1220629)) (node (lf 8855301943827363070096) (lf 1144039659342381156) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14295916691) (lf 96765614153776) (lf 14295916691) (lf 14295916691)) (node (lf 70926889492541) (lf 6936714446720102334490) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8043618172539877081226) (lf 138551552737404) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 138001528610971) (lf 1144009974407479342) (lf 138001528610971) (lf 138001528610971)) (node (lf 16980287645) (lf 738671711876317204) (lf 16980287645) (lf 16980287645)) (node (lf 3277083) (lf 7305793455477668479024) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597575) (lf 3162463) (lf 1597575) (lf 1597575)) (node (lf 99517413531813) (lf 1135023667417153620) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630403) (lf 78074452795406) (lf 1630403) (lf 1630403)) (node (lf 16712081609) (lf 7305649320498383061004) (lf 16712081609) (lf 16712081609))) (node (node (lf 6346382602072256233604) (lf 107214061830190) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062952877965025420) (lf 1134993977180651550) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1925259) (lf 1112497969141694478) (lf 1925259) (lf 1925259)) (node (lf 8389566565) (lf 8707709957593427836942) (lf 8389566565) (lf 8389566565))) (node (node (lf 7822230220957683957892) (lf 954870333990141982) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973625493) (lf 9371657643955939688476) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443416773) (lf 1112497972765573188) (lf 16443416773) (lf 16443416773)) (node (lf 140204511772894) (lf 8191201130125690634266) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 12684861589) (lf 1135014320159031342) (lf 12684861589) (lf 12684861589)) (node (lf 68723570810909) (lf 1144024268058640456) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825364451359) (lf 1062934183582466074) (lf 69825364451359) (lf 69825364451359)) (node (lf 3506473) (lf 7674728343549600366652) (lf 3506473) (lf 3506473)))) (node (node (node (lf 10000343173) (lf 3178861) (lf 10000343173) (lf 10000343173)) (node (lf 6912598055) (lf 126456924258400) (lf 6912598055) (lf 6912598055)) (node (lf 98530627489893313900199942) (lf 108860778528819) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 200119438647396) (lf 8707709956493916209164) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 7600770206283894702214) (lf 125357412974692) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 96768768655502) (lf 963865987433283630) (lf 96768768655502) (lf 96768768655502)) (node (lf 5436465167) (lf 882803943590625306) (lf 5436465167) (lf 5436465167)) (node (lf 991351) (lf 1062927585975828494) (lf 991351) (lf 991351))) (node (node (lf 153935386189844) (lf 92368305651752) (lf 153935386189844) (lf 153935386189844)) (node (lf 1466535) (lf 900814494077878302) (lf 1466535) (lf 1466535)) (node (lf 122609976631495) (lf 1112511167710609488) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227907) (lf 1062934183045595162) (lf 3227907) (lf 3227907))) (node (node (lf 10671579287) (lf 107214866743354) (lf 10671579287) (lf 10671579287)) (node (lf 139101174472861) (lf 1080966176827719726) (lf 139101174472861) (lf 139101174472861)) (node (lf 6913040483) (lf 96766151098416) (lf 6913040483) (lf 6913040483)) (node (lf 3522869) (lf 891820486949388356) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11208302727) (lf 3539315) (lf 11208302727) (lf 11208302727)) (node (lf 97318121824393) (lf 1117019164512288870) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027399367) (lf 806222408020246540) (lf 14027399367) (lf 14027399367)) (node (lf 201219084435534) (lf 1062926486464200716) (lf 201219084435534) (lf 201219084435534))) (node (node (lf 11879456909) (lf 107212585041944) (lf 11879456909) (lf 11879456909)) (node (lf 106114751783057) (lf 105562780729408) (lf 106114751783057) (lf 106114751783057)) (node (lf 1513262256791076936) (lf 999897534573559844) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8389615707) (lf 7305757411287486660628) (lf 8389615707) (lf 8389615707))) (node (node (lf 50029859676187) (lf 105564660129856) (lf 50029859676187) (lf 50029859676187)) (node (lf 8120639529) (lf 9297969753449839362088) (lf 8120639529) (lf 8120639529)) (node (lf 1794139) (lf 936825697434468364) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 8707745998485074772004) (lf 3162383) (lf 3162383))) (node (node (lf 12953313437) (lf 1026926277485690944) (lf 12953313437) (lf 12953313437)) (node (lf 4228341807) (lf 1080969475765305396) (lf 4228341807) (lf 4228341807)) (node (lf 15369789605) (lf 999913475613114448) (lf 15369789605) (lf 15369789605)) (lf 3375425)))) (node (node (node (node (lf 286739) (lf 3342667) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 1135017070347386952) (lf 15235063971) (lf 15235063971)) (node (lf 11806492703664705601592) (lf 9372062987713613070400) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1108012517094375590) (lf 8191020978444014092300) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1155211) (lf 105562444947520) (lf 1155211) (lf 1155211)) (node (lf 97318390243469) (lf 810733704497758236) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679555) (lf 1112511163147206668) (lf 1679555) (lf 1679555)) (node (lf 2056419) (lf 738668412804562958) (lf 2056419) (lf 2056419))) (node (node (lf 46732801155093) (lf 131951865454620) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482931) (lf 139654084034686) (lf 1482931) (lf 1482931)) (node (lf 1531287650685304900) (lf 891816092325429308) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 139105067180221) (lf 8191093043734633545754) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 33537051025421) (lf 878304193596047406) (lf 33537051025421) (lf 33537051025421)) (node (lf 1126003273486450842) (lf 98967590010932) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 138553096568988) (lf 891794099207192596) (lf 138553096568988) (lf 138553096568988)) (node (lf 3408159) (lf 882802292578353200) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1335443) (lf 3440993) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 1026938372113596502) (lf 125906229469349) (lf 125906229469349)) (node (lf 55531042054213) (lf 98416223911956) (lf 55531042054213) (lf 55531042054213)) (node (lf 1117024664420122824) (lf 738667313292935180) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 7527046286980775231620) (lf 107214867136570) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719375) (lf 963862688898400296) (lf 3288719375) (lf 3288719375)) (node (lf 15906513101) (lf 98415821193230) (lf 15906513101) (lf 15906513101)) (node (lf 7852433461) (lf 8191237152325639897102) (lf 7852433461) (lf 7852433461))) (node (node (lf 1677910023) (lf 1026927928028200990) (lf 1677910023) (lf 1677910023)) (node (lf 9002857885867424759956) (lf 1080962877084827676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295802005) (lf 1112518863486812228) (lf 14295802005) (lf 14295802005)) (node (lf 70927023841401) (lf 7674728324857902694426) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1548445) (lf 98965375418420) (lf 1548445) (lf 1548445)) (node (lf 106115557187765) (lf 1117019162968784998) (lf 106115557187765) (lf 106115557187765)) (node (lf 105785658228184424395685918) (lf 882795696045457444) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244331) (lf 7674737350748855124028) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074117765) (lf 3309933) (lf 11074117765) (lf 11074117765)) (node (lf 15503532199) (lf 136352529055840) (lf 15503532199) (lf 15503532199)) (node (lf 8486430125394151096454) (lf 114358336749619) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139104396091621) (lf 8191237151226128269324) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 79724190736521) (lf 136349106659448) (lf 79724190736521) (lf 79724190736521)) (node (lf 1450033) (lf 1144009972528431150) (lf 1450033) (lf 1450033)) (node (lf 778319) (lf 936847139119169562) (lf 778319) (lf 778319)) (node (lf 2040055) (lf 6936714443421567451156) (lf 2040055) (lf 2040055))) (node (node (lf 1253527) (lf 131952670761000) (lf 1253527) (lf 1253527)) (node (lf 2023615) (lf 1080959578684112926) (lf 2023615) (lf 2023615)) (node (lf 14430150809) (lf 135803645722704) (lf 14430150809) (lf 14430150809)) (node (lf 3416479) (lf 7674638258362913259556) (lf 3416479) (lf 3416479))) (node (node (lf 10671546511) (lf 1116999922454822970) (lf 10671546511) (lf 10671546511)) (node (lf 139100905906333) (lf 1080969475362652206) (lf 139100905906333) (lf 139100905906333)) (node (lf 8634112179769926238370) (lf 999902480496836668) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3506487) (lf 8707863109667572662340) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 13355835527) (lf 13355835527)) (node (lf 97318121808009) (lf 136355549110392) (lf 97318121808009) (lf 97318121808009)) (node (lf 13490512009) (lf 806234502648332300) (lf 13490512009) (lf 13490512009)) (node (lf 16175177937) (lf 7674512145478718750734) (lf 16175177937) (lf 16175177937))) (node (node (lf 14026940553) (lf 1116999920173121560) (lf 14026940553) (lf 14026940553)) (node (lf 132503030833321) (lf 1144019868133081152) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178595529) (lf 846775148047990832) (lf 132505178595529) (lf 132505178595529)) (node (lf 8255135803) (lf 846758102396534804) (lf 8255135803) (lf 8255135803))) (node (node (lf 50031738707987) (lf 117659288035414) (lf 50031738707987) (lf 50031738707987)) (node (lf 12416622745) (lf 9298023796645367906344) (lf 12416622745) (lf 12416622745)) (node (lf 6107586587) (lf 666610819303374862) (lf 6107586587) (lf 6107586587)) (node (lf 3326223) (lf 891802894763343908) (lf 3326223) (lf 3326223))) (node (node (lf 10537345169) (lf 131954281373760) (lf 10537345169) (lf 10537345169)) (node (lf 8523341855) (lf 1080989266974900276) (lf 8523341855) (lf 8523341855)) (node (lf 16443613413) (lf 122054918537310) (lf 16443613413) (lf 16443613413)) (lf 3522881)))) (node (node (node (node (lf 1106053) (lf 3293521) (lf 1106053) (lf 1106053)) (node (lf 55528894308389) (lf 116557561462868) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953559225) (lf 136355548954720) (lf 12953559225) (lf 12953559225)) (node (lf 16175128777) (lf 7231817308207136849932) (lf 16175128777) (lf 16175128777))) (node (node (lf 147336437276676) (lf 107212853870620) (lf 147336437276676) (lf 147336437276676)) (node (lf 130304007577741) (lf 85771571429404) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695939) (lf 806225706689396750) (lf 1695939) (lf 1695939)) (node (lf 1859763) (lf 7674638246268285353998) (lf 1859763) (lf 1859763))) (node (node (lf 83418980840616371454885892) (lf 1116999920441557020) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1482805) (lf 810742501127651352) (lf 1482805) (lf 1482805)) (node (lf 1745107) (lf 936852084572684348) (lf 1745107) (lf 1745107)) (node (lf 16980549821) (lf 7305703371390492999706) (lf 16980549821) (lf 16980549821))) (node (node (lf 12684861595) (lf 900827139535339566) (lf 12684861595) (lf 12684861595)) (node (lf 35738222026781) (lf 864793394579767354) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826911) (lf 81372988309524) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 891809491833110576) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3391845) (lf 1089541) (lf 1089541)) (node (lf 8412490009117514285188) (lf 1117010368419266646) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940565910645915652) (lf 98417297653796) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1117024664419893416) (lf 7674638245168773726220) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 1215997190170861574) (lf 109964250185800) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 4228259887) (lf 98967590404148) (lf 4228259887) (lf 4228259887)) (node (lf 13758931085) (lf 882803943187972116) (lf 13758931085) (lf 13758931085)) (node (lf 16712114357) (lf 8191246159524894654478) (lf 16712114357) (lf 16712114357))) (node (node (lf 14429642899) (lf 1116999920575774750) (lf 14429642899) (lf 14429642899)) (node (lf 319511) (lf 1080969474154692636) (lf 319511) (lf 319511)) (node (lf 12618104422856248672326) (lf 999907980940656710) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 70927023808577) (lf 7674737332057157451802) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 12684861581) (lf 1116991672963498036) (lf 12684861581) (lf 12684861581)) (node (lf 103916399665325) (lf 1144050656337707128) (lf 103916399665325) (lf 103916399665325)) (node (lf 1144036915530088606) (lf 1062939681140604964) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3178801) (lf 8191291220809935880252) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221798021) (lf 3260783) (lf 13221798021) (lf 13221798021)) (node (lf 1384489) (lf 139651063988320) (lf 1384489) (lf 1384489)) (node (lf 44535120453701) (lf 122054918258739) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104127590573) (lf 8191246158425383026700) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9731956873) (lf 139651064135806) (lf 9731956873) (lf 9731956873)) (node (lf 167129056133160) (lf 131953476108340) (lf 167129056133160) (lf 167129056133160)) (node (lf 14966989007) (lf 806241101328810020) (lf 14966989007) (lf 14966989007)) (node (lf 2039929) (lf 6936768486617095995412) (lf 2039929) (lf 2039929))) (node (node (lf 101715094446217) (lf 1135014319756378152) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543157) (lf 1144008874627416104) (lf 4362543157) (lf 4362543157)) (node (lf 16711852233) (lf 639588122027474956) (lf 16711852233) (lf 16711852233)) (node (lf 3547567) (lf 7305757420083579682852) (lf 3547567) (lf 3547567))) (node (node (lf 14966841503) (lf 900825487919087680) (lf 14966841503) (lf 14966841503)) (node (lf 9298023808194401632412) (lf 131953073061934) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 59930162274341) (lf 936856483760046148) (lf 59930162274341) (lf 59930162274341)) (node (lf 3440955) (lf 8707800060372300988486) (lf 3440955) (lf 3440955)))) (node (node (node (lf 92918464454791) (lf 3187075) (lf 92918464454791) (lf 92918464454791)) (node (lf 11342749833) (lf 139654083993726) (lf 11342749833) (lf 11342749833)) (node (lf 114912455598217) (lf 882782497342382092) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506990543024) (lf 6493947546356924235790) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1812111379) (lf 94568470110236) (lf 1812111379) (lf 1812111379)) (node (lf 106114751733905) (lf 1117010364996714582) (lf 106114751733905) (lf 106114751733905)) (node (lf 941365585509941392) (lf 891811144321777712) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16980598971) (lf 8707745989688981749780) (lf 16980598971) (lf 16980598971))) (node (node (lf 10404369013426366930962) (lf 125357413204068) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 16711688377) (lf 837765199745728558) (lf 16711688377) (lf 16711688377)) (node (lf 2056411) (lf 846754804398522382) (lf 2056411) (lf 2056411)) (node (lf 3408153) (lf 8707863092075386617892) (lf 3408153) (lf 3408153))) (node (node (lf 864778000343957648) (lf 1135012668542779456) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 17114341567) (lf 9150449853951027707962) (lf 17114341567) (lf 17114341567)) (node (lf 15369543845) (lf 6493893502061884063756) (lf 15369543845) (lf 15369543845)) (lf 3227973)))) (node (node (node (node (lf 1597573) (lf 3473749) (lf 1597573) (lf 1597573)) (node (lf 10773348927598900822020) (lf 131955623551060) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1597507) (lf 76974941167628) (lf 1597507) (lf 1597507)) (node (lf 16175112393) (lf 693631317019148300) (lf 16175112393) (lf 16175112393))) (node (node (lf 147336437276676) (lf 11543904395) (lf 147336437276676) (lf 147336437276676)) (node (lf 130304812884109) (lf 94568604368926) (lf 130304812884109) (lf 130304812884109)) (node (lf 1794243) (lf 846775145766289422) (lf 1794243) (lf 1794243)) (node (lf 8389599349) (lf 7231970431693979353102) (lf 8389599349) (lf 8389599349))) (node (node (lf 6641530511650192507012) (lf 783713205909569566) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025198314593337380) (lf 1080969473886257176) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916693) (lf 1062952878165819452) (lf 14295916693) (lf 14295916693)) (node (lf 8658083935) (lf 792718205402873882) (lf 8658083935) (lf 8658083935))) (node (node (lf 10537361557) (lf 131953073414190) (lf 10537361557) (lf 10537361557)) (node (lf 68723570860061) (lf 1135012670757371968) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690001951) (lf 882790198487318554) (lf 53332690001951) (lf 53332690001951)) (node (lf 3375401) (lf 8707863098672456384560) (lf 3375401) (lf 3375401)))) (node (node (node (lf 2483200005) (lf 3359079) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 1144031966183538774) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 103366106611772) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 137454793089250) (lf 7231970430594467725324) (lf 137454793089250) (lf 137454793089250))) (node (node (lf 9961593105864873598982) (lf 117660831580246) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 97318524477583) (lf 126455381098598) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695823) (lf 1112518860265586708) (lf 1695823) (lf 1695823)) (node (lf 16443547861) (lf 8707800029585975410702) (lf 16443547861) (lf 16443547861))) (node (node (lf 1261038683667218452) (lf 878297596123529256) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1515687) (lf 1117024659453181980) (lf 1515687) (lf 1515687)) (node (lf 14430134423) (lf 1112518863621029958) (lf 14430134423) (lf 14430134423)) (node (lf 70926889394241) (lf 8191291202118238208026) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 34636696870927) (lf 1144021519816441908) (lf 34636696870927) (lf 34636696870927)) (node (lf 106115557138589) (lf 1080962878292787246) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010329681) (lf 891809492369981488) (lf 70925010329681) (lf 70925010329681)) (node (lf 3375413) (lf 999902479959965756) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617368583) (lf 3482023) (lf 2617368583) (lf 2617368583)) (node (lf 1333096279248805926) (lf 1135032463510175844) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 114912455614661) (lf 129754385678444) (lf 114912455614661) (lf 114912455614661)) (node (lf 9298240007368015970476) (lf 8707800028486463782924) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 114910844559503) (lf 837753102903230488) (lf 114910844559503) (lf 114910844559503)) (node (lf 132503030849709) (lf 1026922979286351930) (lf 132503030849709) (lf 132503030849709)) (node (lf 14966972559) (lf 1112496871106445348) (lf 14966972559) (lf 14966972559)) (node (lf 2040053) (lf 8191147083631627206676) (lf 2040053) (lf 2040053))) (node (node (lf 1515673) (lf 98967590363188) (lf 1515673) (lf 1515673)) (node (lf 4362543145) (lf 9297942731852075089960) (lf 4362543145) (lf 4362543145)) (node (lf 117661972889752) (lf 792710509358350348) (lf 117661972889752) (lf 117661972889752)) (node (lf 3244301) (lf 846766898489557028) (lf 3244301) (lf 3244301))) (node (node (lf 122608365592719) (lf 963875882702389312) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362592315) (lf 9298194936729743179822) (lf 4362592315) (lf 4362592315)) (node (lf 13134604253569890156580) (lf 936857583271673926) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3277117) (lf 1062958372301406278) (lf 3277117) (lf 3277117)))) (node (node (node (lf 110510650499205) (lf 3539325) (lf 110510650499205) (lf 110510650499205)) (node (lf 12416524425) (lf 1135043458626453624) (lf 12416524425) (lf 12416524425)) (node (lf 1712329) (lf 891789696731340812) (lf 1712329) (lf 1712329)) (node (lf 1007699) (lf 8707556835206096961550) (lf 1007699) (lf 1007699))) (node (node (lf 14161191059) (lf 878297595318222876) (lf 14161191059) (lf 14161191059)) (node (lf 8855301943827497320616) (lf 136349106503776) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1080978823225868432) (lf 999897535378866224) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16846250171) (lf 891794098670321684) (lf 16846250171) (lf 16846250171))) (node (node (lf 6862900449933387776138) (lf 16107724972) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4094124059) (lf 95669055127598) (lf 4094124059) (lf 4094124059)) (node (lf 14967070875) (lf 999877191729397774) (lf 14967070875) (lf 14967070875)) (node (lf 3522841) (lf 7674692308155511570480) (lf 3522841) (lf 3522841))) (node (node (lf 105563720712336) (lf 963880280748900424) (lf 105563720712336) (lf 105563720712336)) (node (lf 12819226783) (lf 1144046259230720058) (lf 12819226783) (lf 12819226783)) (node (lf 134705543946405) (lf 7674485122781442850828) (lf 134705543946405) (lf 134705543946405)) (lf 3227975))))) (node (node (node (node (node (lf 155655) (lf 3244363) (lf 155655) (lf 155655)) (node (lf 319523) (lf 1117002668079775816) (lf 319523) (lf 319523)) (node (lf 70922862567473) (lf 1117024661869101120) (lf 70922862567473) (lf 70922862567473)) (node (lf 15504007367) (lf 7231790286609372577804) (lf 15504007367) (lf 15504007367))) (node (node (lf 7379454317793297612932) (lf 83572212391960) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 19998916642) (lf 900803498022076440) (lf 19998916642) (lf 19998916642)) (node (lf 745551) (lf 1112503466565697548) (lf 745551) (lf 745551)) (node (lf 2007251) (lf 7674584203072756809742) (lf 2007251) (lf 2007251))) (node (node (lf 29138736029715) (lf 878307490923020316) (lf 29138736029715) (lf 29138736029715)) (node (lf 434227) (lf 131956831551590) (lf 434227) (lf 434227)) (node (lf 14430134419) (lf 135801498239024) (lf 14430134419) (lf 14430134419)) (node (lf 14020102025499227619388) (lf 7231862351899992031258) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1286173) (lf 139649520590974) (lf 1286173) (lf 1286173)) (node (lf 855787295844221082) (lf 837768498280611892) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16980222109) (lf 792714907404861460) (lf 16980222109) (lf 16980222109)) (node (lf 3293467) (lf 7674728336952530599984) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1204363) (lf 3277151) (lf 1204363) (lf 1204363)) (node (lf 95119098552453) (lf 1144030866671910996) (lf 95119098552453) (lf 95119098552453)) (node (lf 1728707) (lf 98415821258766) (lf 1728707) (lf 1728707)) (node (lf 16712081577) (lf 7674584201973245181964) (lf 16712081577) (lf 16712081577))) (node (node (lf 7526974222789667537028) (lf 98965711314996) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062952877763625100) (lf 1144001176435408926) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8634058124478226382986) (lf 936847138313863182) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8389566517) (lf 846754803861651470) (lf 8389566517) (lf 8389566517))) (node (node (lf 7822230220957885309060) (lf 963877533244899358) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 103915996881045) (lf 837764099160358940) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295802005) (lf 936856486645727300) (lf 14295802005) (lf 14295802005)) (node (lf 140204511772862) (lf 8707709964190497603610) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 1286293) (lf 1144009972192886830) (lf 1286293) (lf 1286293)) (node (lf 11658900736126696767540) (lf 125355869110368) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 69825364418591) (lf 84671523192858) (lf 69825364418591) (lf 69825364418591)) (node (lf 3522857) (lf 8191237177614407335996) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11074084997) (lf 3195245) (lf 11074084997) (lf 11074084997)) (node (lf 11342766243) (lf 16107266144) (lf 11342766243) (lf 11342766243)) (node (lf 127008023060679) (lf 108863664750662) (lf 127008023060679) (lf 127008023060679)) (node (lf 200119438647396) (lf 846753704350023692) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 7600842263877932630150) (lf 126453502009446) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 104465417232526) (lf 1026916382216585262) (lf 104465417232526) (lf 104465417232526)) (node (lf 6375989319) (lf 1112496870435356698) (lf 6375989319) (lf 6375989319)) (node (lf 1040503) (lf 7231817312605183361044) (lf 1040503) (lf 1040503))) (node (node (lf 10268893333) (lf 107213658783784) (lf 10268893333) (lf 10268893333)) (node (lf 1466519) (lf 1035922482899238942) (lf 1466519) (lf 1466519)) (node (lf 9076798001593970114710) (lf 1062963873282097232) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3252619) (lf 6936768495413189017636) (lf 3252619) (lf 3252619))) (node (node (lf 10671579279) (lf 131953878720570) (lf 10671579279) (lf 10671579279)) (node (lf 103915996946589) (lf 9150422825756193669166) (lf 103915996946589) (lf 103915996946589)) (node (lf 15504023779) (lf 882808890184990780) (lf 15504023779) (lf 15504023779)) (node (lf 3359031) (lf 8191291225207982391364) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 13355786375) (lf 13355786375)) (node (lf 11879653543) (lf 1135033563021803622) (lf 11879653543) (lf 11879653543)) (node (lf 14027399367) (lf 806225706555179020) (lf 14027399367) (lf 14027399367)) (node (lf 201219084435502) (lf 6493920524759159963662) (lf 201219084435502) (lf 201219084435502))) (node (node (lf 14026940557) (lf 131951597019160) (lf 14026940557) (lf 14026940557)) (node (lf 132504104607919) (lf 131954281414720) (lf 132504104607919) (lf 132504104607919)) (node (lf 184723389923400) (lf 1112511164757819428) (lf 184723389923400) (lf 184723389923400)) (node (lf 8389615675) (lf 7674692292762348781588) (lf 8389615675) (lf 8389615675))) (node (node (lf 50031738724379) (lf 107215270019136) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120639513) (lf 7084387486198430908456) (lf 8120639513) (lf 8120639513)) (node (lf 6376087635) (lf 999876092217769996) (lf 6376087635) (lf 6376087635)) (node (lf 3211535) (lf 882795695508586532) (lf 3211535) (lf 3211535))) (node (node (lf 10671562897) (lf 1026927930309902400) (lf 10671562897) (lf 10671562897)) (node (lf 4228341791) (lf 9150449850652492824628) (lf 4228341791) (lf 4228341791)) (node (lf 130307497681093) (lf 1062963870396416080) (lf 130307497681093) (lf 130307497681093)) (lf 3408193)))) (node (node (node (node (lf 548883) (lf 3178833) (lf 548883) (lf 548883)) (node (lf 1017911383462019235) (lf 1144024265844047944) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 11806492703664705568816) (lf 9372081002112122585152) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16175128805) (lf 8707529812508821061644) (lf 16175128805) (lf 16175128805))) (node (node (lf 1171595) (lf 83572548526104) (lf 1171595) (lf 1171595)) (node (lf 130304007577765) (lf 837755302262030364) (lf 130304007577765) (lf 130304007577765)) (node (lf 1794253) (lf 1062947927746248716) (lf 1794253) (lf 1794253)) (node (lf 2056403) (lf 6936768483318561112078) (lf 2056403) (lf 2056403))) (node (node (lf 46732801187861) (lf 131951864864796) (lf 46732801187861) (lf 46732801187861)) (node (lf 1532083) (lf 1144050654458658936) (lf 1532083) (lf 1532083)) (node (lf 1531270608053633044) (lf 891816088298897468) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16980598973) (lf 738675009874329626) (lf 16980598973) (lf 16980598973))) (node (node (lf 33537050976269) (lf 864786795295408174) (lf 33537050976269) (lf 33537050976269)) (node (lf 1126004372998078618) (lf 131953476337716) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 138553096503452) (lf 936830095480979476) (lf 138553096503452) (lf 138553096503452)) (node (lf 3440927) (lf 7674737344151785357360) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 1035945571368353878) (lf 125906229502117) (lf 125906229502117)) (node (lf 55530236715013) (lf 84671522562074) (lf 55530236715013) (lf 55530236715013)) (node (lf 1117024664420122792) (lf 6936768482219049484300) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 1171471) (lf 105562781081664) (lf 1171471) (lf 1171471)) (node (lf 401455) (lf 92368641196072) (lf 401455) (lf 401455)) (node (lf 14027432077) (lf 806229005626982420) (lf 14027432077) (lf 14027432077)) (node (lf 16980582645) (lf 8707745986390446866446) (lf 16980582645) (lf 16980582645))) (node (node (lf 5838675991) (lf 131951999672350) (lf 5838675991) (lf 5838675991)) (node (lf 9002839869819446395028) (lf 9371756723147742019612) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443416725) (lf 107764153057348) (lf 16443416725) (lf 16443416725)) (node (lf 70927023841377) (lf 8191237158922709663770) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 103914386137229) (lf 107214464090164) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557187757) (lf 1144040760733057126) (lf 106115557187757) (lf 106115557187757)) (node (lf 140202699579551) (lf 891802895300214820) (lf 140202699579551) (lf 140202699579551)) (node (lf 3260715) (lf 8191246184813662093372) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221601413) (lf 3342701) (lf 13221601413) (lf 13221601413)) (node (lf 11745419399) (lf 138547794247776) (lf 11745419399) (lf 11745419399)) (node (lf 8486466154191170060422) (lf 114361222889552) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507057823917) (lf 8707745985290935238668) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9731956877) (lf 136352529252472) (lf 9731956877) (lf 9731956877)) (node (lf 35737416622121) (lf 837768496401563700) (lf 35737416622121) (lf 35737416622121)) (node (lf 6375989263) (lf 1112503467505221658) (lf 6375989263) (lf 6375989263)) (node (lf 2089207) (lf 7231862348601457147924) (lf 2089207) (lf 2089207))) (node (node (lf 10268876937) (lf 131954482937896) (lf 10268876937) (lf 10268876937)) (node (lf 1368215) (lf 783720904437121064) (lf 1368215) (lf 1368215)) (node (lf 16711868617) (lf 122057804218462) (lf 16711868617) (lf 16711868617)) (node (lf 3449251) (lf 8191147092427720228900) (lf 3449251) (lf 3449251))) (node (node (lf 14966579351) (lf 1135014320964337722) (lf 14966579351) (lf 14966579351)) (node (lf 7084401006900703232156) (lf 9298023799943902789678) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1876069) (lf 1062952875280138300) (lf 1876069) (lf 1876069)) (node (lf 3522871) (lf 999906878006476868) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355901063) (lf 3473785) (lf 13355901063) (lf 13355901063)) (node (lf 11879653541) (lf 136355549569144) (lf 11879653541) (lf 11879653541)) (node (lf 13490512009) (lf 806241099718197260) (lf 13490512009) (lf 13490512009)) (node (lf 16175177905) (lf 8707529813608332689422) (lf 16175177905) (lf 16175177905))) (node (node (lf 114910844559497) (lf 1135014318682636312) (lf 114910844559497) (lf 114910844559497)) (node (lf 106114751766673) (lf 109960827240520) (lf 106114751766673) (lf 106114751766673)) (node (lf 132505178579089) (lf 1112492473865175088) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114833147) (lf 7305793440084505690132) (lf 17114833147) (lf 17114833147))) (node (node (lf 10404224882845128286226) (lf 11543863392) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 16711622837) (lf 9371810772940340330536) (lf 16711622837) (lf 16711622837)) (node (lf 8255135771) (lf 693632417067646990) (lf 8255135771) (lf 8255135771)) (node (lf 3195157) (lf 8191291207615796346916) (lf 3195157) (lf 3195157))) (node (node (lf 12953297049) (lf 131954483134528) (lf 12953297049) (lf 12953297049)) (node (lf 12953575611) (lf 9298185932829023305780) (lf 12953575611) (lf 12953575611)) (node (lf 15906676933) (lf 129751499931756) (lf 15906676933) (lf 15906676933)) (lf 3547567)))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 1138821) (lf 1138821)) (node (lf 10773132748219717271556) (lf 116561319559252) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12953559217) (lf 138554572243040) (lf 12953559217) (lf 12953559217)) (node (lf 16175128745) (lf 7305604284502109274124) (lf 16175128745) (lf 16175128745))) (node (node (lf 147336437276676) (lf 86871083409438) (lf 147336437276676) (lf 147336437276676)) (node (lf 103915460010125) (lf 131951865495580) (lf 103915460010125) (lf 103915460010125)) (node (lf 1794255) (lf 806229005224329230) (lf 1794255) (lf 1794255)) (node (lf 1728691) (lf 8191147080333092323342) (lf 1728691) (lf 1728691))) (node (node (lf 99516339658901) (lf 1144000076588236828) (lf 99516339658901) (lf 99516339658901)) (node (lf 33538930286613) (lf 900814493675225112) (lf 33538930286613) (lf 33538930286613)) (node (lf 14295916741) (lf 1112503469786923068) (lf 14295916741) (lf 14295916741)) (node (lf 16980484285) (lf 7674638252865355120666) (lf 16980484285) (lf 16980484285))) (node (node (lf 1286299) (lf 95666840535086) (lf 1286299) (lf 1286299)) (node (lf 68723839311931) (lf 131953878990906) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825498701915) (lf 738675010411200538) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227941) (lf 8191291214212866113584) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409392645) (lf 3457381) (lf 1409392645) (lf 1409392645)) (node (lf 8412526037914533249156) (lf 1135024763170685014) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670172896167502018) (lf 135800692998180) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1117024664285675688) (lf 8191147079233580695564) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 1216014782356905990) (lf 116557897359444) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 3288719375) (lf 102266125287482) (lf 3288719375) (lf 3288719375)) (node (lf 1941709) (lf 891811142442729492) (lf 1941709) (lf 1941709)) (node (lf 16980549861) (lf 8707754993589701623822) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429708439) (lf 1144021518340046878) (lf 14429708439) (lf 14429708439)) (node (lf 93696104730989123072213014) (lf 1080981568782778396) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12618104422856248672278) (lf 1062958370958917683) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70927023611969) (lf 8191246166121964421146) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1302559) (lf 1116999922052169780) (lf 1302559) (lf 1302559)) (node (lf 139100906021045) (lf 6862999539014284247086) (lf 139100906021045) (lf 139100906021045)) (node (lf 1144036915530023070) (lf 90169081331748) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3211569) (lf 8707800054874742849596) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31339370061861) (lf 1035953267949748324) (lf 31339370061861) (lf 31339370061861)) (node (lf 180324806475844) (lf 122057804283998) (lf 180324806475844) (lf 180324806475844)) (node (lf 9298240007368016167116) (lf 8707754992490189996044) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 114908697059465) (lf 878287699444989976) (lf 114908697059465) (lf 114908697059465)) (node (lf 167130062790702) (lf 1135006071808557108) (lf 167130062790702) (lf 167130062790702)) (node (lf 14027448463) (lf 1112485875990003748) (lf 14027448463) (lf 14027448463)) (node (lf 13872528070710259515448) (lf 7231916391796985692180) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10268876937) (lf 1144021519011135528) (lf 10268876937) (lf 10268876937)) (node (lf 3825639465) (lf 6641611585233067819048) (lf 3825639465) (lf 3825639465)) (node (lf 14295834777) (lf 666609719791747084) (lf 14295834777) (lf 14295834777)) (node (lf 3383707) (lf 7674692301558441803812) (lf 3383707) (lf 3383707))) (node (node (lf 105014032031887) (lf 900827140743299136) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298010295745849426076) (lf 1116988373153349678) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 13134604257418382426180) (lf 999906878543347780) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3506491) (lf 936857582734803014) (lf 3506491) (lf 3506491)))) (node (node (node (lf 110510650499207) (lf 3219847) (lf 110510650499207) (lf 110510650499207)) (node (lf 101716705222793) (lf 139654083887171) (lf 101716705222793) (lf 101716705222793)) (node (lf 1646789) (lf 882803942651101196) (lf 1646789) (lf 1646789)) (node (lf 958563) (lf 7231817309306648477710) (lf 958563) (lf 958563))) (node (node (lf 1812127763) (lf 94568469520412) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607913) (lf 1135024763506229334) (lf 132504104607913) (lf 132504104607913)) (node (lf 8855378520966094717072) (lf 1112497971423395888) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17114816747) (lf 882786899415564308) (lf 17114816747) (lf 17114816747))) (node (node (lf 10404369013426501148690) (lf 126456924831846) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12416524441) (lf 900815594529030190) (lf 12416524441) (lf 12416524441)) (node (lf 1794203) (lf 882783601417551886) (lf 1794203) (lf 1794203)) (node (lf 3424537) (lf 1062939680603734052) (lf 3424537) (lf 3424537))) (node (node (lf 86871888822416) (lf 1135014321366990912) (lf 86871888822416) (lf 86871888822416)) (node (lf 12819325103) (lf 9371810782835944980538) (lf 12819325103) (lf 12819325103)) (node (lf 134706081079493) (lf 6936615359831718608908) (lf 134706081079493) (lf 134706081079493)) (lf 3293509)))) (node (node (node (node (lf 1138823) (lf 3490133) (lf 1138823) (lf 1138823)) (node (lf 10773348927599102173188) (lf 131955624009812) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 565315) (lf 98415687041036) (lf 565315) (lf 565315)) (node (lf 16175112361) (lf 6493992581253686394892) (lf 16175112361) (lf 16175112361))) (node (node (lf 95117487743109) (lf 11543904323) (lf 95117487743109) (lf 95117487743109)) (node (lf 846773498580074636) (lf 963857191340261406) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1925315) (lf 882803942785318926) (lf 1925315) (lf 1925315)) (node (lf 8121131109) (lf 7305757407988951777294) (lf 8121131109) (lf 8121131109))) (node (node (lf 7822122132367603810436) (lf 878297595452440606) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93091568025198314593337364) (lf 1135039057694261272) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1745093) (lf 103366106546236) (lf 1745093) (lf 1745093)) (node (lf 70927023595583) (lf 7231970438291049119770) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 10537361549) (lf 131954482987054) (lf 10537361549) (lf 10537361549)) (node (lf 35738221977629) (lf 1026930677746794568) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825498701855) (lf 891797397742075930) (lf 69825498701855) (lf 69825498701855)) (node (lf 3408169) (lf 999895882890199088) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4630683653) (lf 3408231) (lf 4630683653) (lf 4630683653)) (node (lf 2751782947) (lf 125353654517856) (lf 2751782947) (lf 2751782947)) (node (lf 8412670172895966150788) (lf 107761266884659) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1941613) (lf 7305757406889440149516) (lf 1941613) (lf 1941613))) (node (node (lf 96217938927759) (lf 9664815200) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015240155279) (lf 16107536528) (lf 105015240155279) (lf 105015240155279)) (node (lf 5436465223) (lf 806234503587856410) (lf 5436465223) (lf 5436465223)) (node (lf 16443547829) (lf 936826796409225230) (lf 16443547829) (lf 16443547829))) (node (node (lf 153933305790484) (lf 878304193193394216) (lf 153933305790484) (lf 153933305790484)) (node (lf 1515671) (lf 1135039057962696732) (lf 1515671) (lf 1515671)) (node (lf 14967038151) (lf 108863664685126) (lf 14967038151) (lf 14967038151)) (node (lf 70926620958785) (lf 8707800036183045177370) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 52228882915343) (lf 864793392365174842) (lf 52228882915343) (lf 52228882915343)) (node (lf 139101174472885) (lf 9150395804158429397038) (lf 139101174472885) (lf 139101174472885)) (node (lf 193520556818512) (lf 936845488643768368) (lf 193520556818512) (lf 193520556818512)) (node (lf 3391797) (lf 7674737355146901635140) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764852231) (lf 3359091) (lf 4764852231) (lf 4764852231)) (node (lf 97318121824421) (lf 1144039662764933220) (lf 97318121824421) (lf 97318121824421)) (node (lf 13490512069) (lf 9127854131) (lf 13490512069) (lf 13490512069)) (node (lf 9298226494919463764140) (lf 936825696897597452) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9731940489) (lf 878307490654584856) (lf 9731940489) (lf 9731940489)) (node (lf 106114751783081) (lf 131953878761530) (lf 106114751783081) (lf 106114751783081)) (node (lf 999913480378695822) (lf 891811143516471332) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 2039993) (lf 8707655917696434176020) (lf 2039993) (lf 2039993))) (node (node (lf 1269787) (lf 107214464712756) (lf 1269787) (lf 1269787)) (node (lf 4362543129) (lf 9371729708147047514152) (lf 4362543129) (lf 4362543129)) (node (lf 136353804877976) (lf 846753704886894604) (lf 136353804877976) (lf 136353804877976)) (node (lf 3260685) (lf 7305793448880598712356) (lf 3260685) (lf 3260685))) (node (node (lf 8191210140077751713934) (lf 963877535526600768) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592303) (lf 1135039059170656302) (lf 4362592303) (lf 4362592303)) (node (lf 13134604257418382180388) (lf 999907978054975558) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3309885) (lf 8707863116264642429008) (lf 3309885) (lf 3309885)))) (node (node (node (lf 110512261177481) (lf 3359103) (lf 110512261177481) (lf 110512261177481)) (node (lf 6789194545579406164104) (lf 1144050654123114616) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027399305) (lf 891811141905858572) (lf 14027399305) (lf 14027399305)) (node (lf 811091) (lf 693632416530776078) (lf 811091) (lf 811091))) (node (node (lf 10403111059) (lf 878300893853155356) (lf 10403111059) (lf 10403111059)) (node (lf 8855234388183685070992) (lf 138548129792096) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5839167571) (lf 1062947930162167856) (lf 5839167571) (lf 5839167571)) (node (lf 9372081034554964132026) (lf 8191291198819703324692) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8043492070650799079562) (lf 136350985707640) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 94905178124558541550665754) (lf 1026916384095633454) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14698569883) (lf 1062927586512699406) (lf 14698569883) (lf 14698569883)) (node (lf 3162395) (lf 8191201142220318539824) (lf 3162395) (lf 3162395))) (node (node (lf 105563586494608) (lf 109960491696200) (lf 105563586494608) (lf 105563586494608)) (node (lf 17114325167) (lf 1080980471687053376) (lf 17114325167) (lf 17114325167)) (node (lf 9003074083391570215076) (lf 8190993956846249820172) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424585))))))
set_option maxRecDepth 524288 in
private def p32363 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27d4527873b13c127d639c873f13e9282e4b78739130520c63be85bf0eaa20c24ffc5230249238636788e08f3f10043cf49fd8eaa1fb23bbc86d0eed217e1f783868f3f024404781370f3d210642e88408eeb1dd40a047578eae217c340477593d21dd23f3c7e713d321e43df49e58df61ca23e3c7570f8e0cda3d0c7e910da1e8241ec8811079276619b90090ee523861fa86ef11c21ca24eac4a30926162a4b9c69106a5231e1b188c68ef31e8c42e8778925f0fd43bd472b8d9e1caa475ca291486110c4ff48e18946126c0f485b291371afc197482189064182400c6ef0ef71b3c39344ff88aa311a18dc6cf0635116623e84f286370ffc39542e58936124c18d82e508fa19cc27942e586360b9422c84fe8ea71d4c3bd47a59b6211546d644ff933a228c179895888b30c6c22c84ff14d91e7e2d781de8ea3147c21c4535861e1b3c37d869889ff2334179897e88b30c6c475845911360bcc49c4459803e126c18d88eb0c4a184c2268493002e00ac30d843b059a090422c8087125e13fc29a845511c20d8c12e87a30ea21de43cf854b028604bc4fe479f802e007c3128459010e24bc249802b0c3610ec27f849b0c26113429a84550dba023c2ae89ff13aa16f429c82bb1af914d604782bb1af113fe04782bb1aed1166120801f09361894309844d0926005c015861b087619bc36e82cd0946009c2a985590a122754505897306ba09743ce879f0f421e943ab874d0e9e1d4c410883d10361fa4400845913b2295c50c8a2d147e1b2427f84430b7a14d24ecc9d9143628bc354842d09fe14324ecc3df0d9217143028663088628a451d873d146e102c37783910e3125ce04789e913ca27744b989d89417007c24d844d0926005c015843b05f2021483149d58056129401486130c36173431286cd13fe282c4ea82f920ad282e39e87371416283c3778a078e4e26861a1869892e7110c21682bb1d5125362518493129925464b9821512b90cae186832a865f0c3419748eb859a23ac2ac84a3092623244a6c1ed0b1523ae4a6824111ce0d8c12e87a30ea21de4464814311d604bc50e854b146124be04782bb1af523ae0a181450256042c49781e31219231e12e87a30ea21de40a1431b85ca0c6c82e48b38a9a162a22dc08d0052005c11b823507920a9218dc8b30cda11f40468029002e0c6c36f861b0dba231c15282a3046e0f241e384a30926163a22cc45908b623ac2218a57085a286a475ca2d085a284a463c95912720abc00b8029046a124c015843b011e25cc46382bb1d01231e10a895d061a0cbc4638dbb0baa370a463c01f002e1ab60ab80868637231c459866d08fa13844a88a63140e18cc4d0824112fe023415282a30722084411789b5060e0d5c12d879f0f4a1d343a987bf10020c7418d84590d4e1ab42218a7b144228cc1e6854d1226042447548c7916619b4309860f12fe292c0468029002e0a94151823707760f244f888c38e7a29ea45dc2a3077608da459c08f011a007c00b88b30c2a184c46680f320be021a45bc483010922ce047808d003e005c83290670936124c047802b003e005c04088a3119a231c30d86250876230c22688b320d2110c45d854b116e10b46bb82ad1b7541a60478d79055a36f2832c49b092600ac00f801720be233430d86250aa6156421d844d20c9419e0798483010d419604288b320c7230c46388bb116e10b42218dd2a0bf023c046815b01e5417600f801720ba417c830c15b010d417e24d8493011e023446484f301e54176047808d090611f482dc0f31191415639b89ec85cb023c16282e520aa1b4412882cb07e2416c174861311990b9604782c505ca0ba446690578c4a22ca172c08f05ca0b1282ac08f058a415482b82e594da1b3446482e520b727b4523873d0e6e29c453a83ff20b31bbc393505785d2186c466505588a618c417482dd11390b1e6b28d6108aa358a162c2c506920b1a829c153034e07fa828c57702fd413e0e481c503060c3c1c4868b06a50ca61868328a09b0c3c37a838ca0970c3c1c3440f87be103c19b90090fc940168028802a093069c296858aa08f06ac02780a6a08b068c046804b014d410e25e84cd09863acc75d8425208314fc225503f811a0a6c25d804d015140f6424903b90ce1fd281cc349083540de25c804b0362029a7f4c04f1fd140d643687c8889b10942265033811a013c25a80a8a06329fc525873713e10dde1b8837703f940be14680a8a05b023c063502b807240a604c902785aa40963ad88770f6d408e04780c5018e0214041813707fa0ddc1264ff1811a3fc2810c8750f511d1e04c875d0e8e1fd4219501f883e1754219501d883e175402084328e931d243d8501b829e047280cc67109f1405e020841f086608743fb879990521e623d5c8770f55405602f9013856e02e2808c0b91feb3fd43d5500f855e0a0a806c27b01091fee43a87faa0170c7419b87bd201322043e350078f52401643a8758a007017c05c500184ea02127ffc7591ffb21d43b24ffb82960d4a7fcc8750efd3fde3c08ff590ee1d9a7f9c84d10521d827f8c4af01513fbe3ae879790ce1e5a7f6c4d7018d13f6248849909e913ee27d848b09f90936368824d06a53fae1fd86fb07153fa625a843a9fcf1b3c7f2c2510c19099e13c826706a50886110822700652eb636286c91759) (ReplayFast.packedGroup 6 0x11e42368f8d1f2a00ec02f80b510ea1d963ac8096816b1d943bf8903016a121c15c817101ee103a490c1711ff21d6248bc8931227024478e808d1c76128c249818703123b84486c5230b1524263b187e30ff123ae0488f1d011a38ec00b802711d6061c0c48ee103ce148c08f4903816e02ec02e805b081d23c60468e3b0946124c01d80371f1a412477048eb836e023c74d84d1057602ec3b388770eb6023404d8e3a91cf1dac05d48e3904a21d4407487d811e0b123f6c7ed0fde21f23e8c8810fa11b6e36286da8eeb0ff416046d5876e413222dc5e10d310d3e50c831e85cb1dd418f423d869e0b9422d823d069e0b9447186cd0d5e186401584a50052188c36a48d38d9e0fd482c42e585ca0f0c1a7897890d7007c00b87e982b6020a393c53f0b65102e0ad81f887b7145434c434f85ca1c5401584a5005208f430f86170b9a189c1a7834106e20f6c3a7434f847a18a4313834f0d9e1b4c3a7856103e621aa1a7c01f093608f43148617089a187c31382e5094600a400b840b0e4e1d3c17b83c304721fa413f834f10d607cc0f585630ac216dc281854690d7234c46647e985ee18a400f801702b6020c07687170ce91c9e01584a5005208f430f86170dab17341edc6ef0e4e0f6c4d0440b80561294014823d0c3e185c2e6862705ca128c249830d077e0f2c3a786ef0d3214542c543db8dde128c24d8a3f0daa1c9a172c23d05ca0c341b586bb065a128c2498523072b069c2c542e5847a1294251849b092600ac014802705ca1fa4315862709e60f6c523840b072a25e21edc6af0dde0f6c2848539147d0e5604682eb072a0a7a3f4c23d0fd2238c1b88a6d0cf60fd420d82eb10d5238e5238a6d0e7e27b2435c7e912f11efe35b87be8fd30b9425184930b1621ac11e88e305ca1fa40f688cd117e1cfc45748e386e20fd4470c2f7083521ae172823d0e9e27540f787e98c52158a3a7c93920610b962c282e48cf7291c3998a7488b7291c205d05514e90e56047808d04ea09bc82d42e58d720244826823d094a00ac01482e5072a1bbc38c851507b629b4328897e87b71b3c30c86230b9a281a1cac23d0946126c0138017072a40c42aa85590a9604742d886270c32116c2058a46872b08f4251849b0056007c1ca83db0aaa15642a5844b0b62189c30c845b0816270c4d6890911c623ac1cc81091dc9116e24d801f0056112c4e889bb122e28ec50788f114d20e6408484431dc9102e4738a31136224344e381090b360e6477443db86e2128c24d80911496272c4da891314fe0e6453682f708360fcc49985b70b3e058c7924395804e005c4ff42e5847a1ae41ca808d05ca1bbc38583db148e0bdc152896e87b702343998a7505ee0a944c342e58d720e5411e8719125e0b943998a7505ee28b21cac9390dde1c644fa82e5948e19444b7423d9486116c17286c502ba054c470893907b625144f08365148e08f449083950cf61a6c35086a3120628544d681e70a9a0cbc4948a2904220f840988259066e40243ce439592420d9436280910db221ac45f874f03da079c3f4890912520f842058391072a41344e14921859e265c510896e92070f6c45f423d811e08f41208a2f132d0f6e17288e10e7e22bc172873f11c2116c521893907b615344a643db92820d9437786cf0d8a128c24d89dd115e07b40f38903124216cc2ce81310e520f6c1fd83ff137e263c18481630482070419b90350f1d24e64ae893891c3116c0f98a4305ca293c47088d3917e1ccc4694a4f88b607bc459c4a3092622ca521c2e51426116c2518493143b07bc2c747c587f628723aac7550f890c7e183831e947f1b3c51f481b90f2206a51fc6ef0e4928de18683bf06d21aec1964a3385e60a8a517c3ff05951e8e42e87a29443023c16e82c4943b024450dc30f0df60e3a4fcc369083524e64fc873f14a52326436886a8dab100429c85b28abf023c17382c488b7128c249845b0b16069c17286d508b6157c24984a30b12162c49c8a1b03e2227404688c9054a1c445108a32943702344ae8a1b12de294c3cf8a2f03f9286e0468029002e1cfc4fa89650d761adc3888237054d24e61e283cd14391d363a9887086630c34198445b85ca148c2908939035a286c38b874d03f207fc22d895d8e661cd44f0445b85ca1b54046895d12de294c3cf8a470ac20bcc151861d08b5257617286d5011a1cfc4b289ed13f20bcc3cf82a308b618742b0474d87220b9436283bf078623d44ae88d902120c1c1ad86a30e99217e187885e93071bbc38c4939811a24e44b78983142616140ff8a2f948e0bcc5174983811a00a400b8a2113060a7c15282370c9e291a4c1c2ef117d25463d1885d10dd24e625184930e721ccc4fa8a211306061c2c7893912a20bbc464c2f1119125464bc82f9113924e6048904d0052005c51686ef0e3228cc49c88d912c225e44ae823102120e6432689511d9928ce0468029002e0a7c32a8236945b023453a8a2f130d260e516898294430c341b4832c93eb28844fa4983811a260c2c2890d11ea28be32882a4930702340148017130629c414f82a50c9e08da516ca2d0b0a260c1788a70945b243417888f494431ccc39f89f912ca27b437786510e311efe32687188e9b0c7c3df874d10d21b6250ec9650e7e25ba50dc4a30926163c50983c1141528664f488689427)) (q (ReplayFast.packedGroup 6 0x1dba4f8c47d09f51e0e4f88783099a3f6281ac0db14d311c44dd49f182e61e0c3828a688f0740d425581730e0215c42c781ab0f051ffe43687fe8f07416c0b98701206a12ac2b885890a16163c8338eb71cae061c04d875910ea1dfc3b088290f72069c0cb8efb1e7200dc07a88870f0627c2833c70509a23ae23c1c39707421e0c08a906590ce1dc23c1c4870eba1e0c04d8e1720c703d40ba505f90ea1fc2411c86d1045417612482c2a0b712f481a81730e02416625585710b1215c40e980db0b6615244dd4389861e0e2282bc08f00c2035c0624a57897202340d58a07019e295a82ac5710b1d4126152823488f3108c0248479087540d60b984c31faa1c147eb5031898613347e9494590521ee43fac2af05ad05ce16684c302e63ec47d689451c7e12bc07387f494c721143214945938600d401d80371b923e8c772842308ea12a44a247f5811a1fd24ddc4ab09e905ce4dd817301ce12bc04682cd0feb06ac5314173937605cc2618fd51d66190c26788491fa6219c3fa9031011a121425c81ab0ae2411c2c580a71f7e142c01a804d086a17547b45031898626ec06f8ddc94ff00bc25349f181660b5a4ddc4c3097a26ec81889f114f712ac53f49f182e627c443b87b714f640d2818c4c302e626ec07689f110ee1edc818903585ae0ab46bc5031898626ec0768a7aa0130a9459450058b06129a4ddcfd51ca626ec4e1818d031e00ec79a8ef91f7e15dc682c4b12091340637a838896d3129c5b2c4290d3129fe23f84f494e30ab416b4a69899a3f6a3ecc8770fb1290e5b4839316c928a618a821e94430dc420d49cba04221120b9c08f09860b344e580cf02e63eb42578a7102e6272c06784c31f5a12bc8228ee51f6228840db81c71e42221c3c486430fc6213a0b9c9cb019e023c26182cd097a05cc0c38a69019e023c51681c71e6a062c81b8ef882e7130c4e580cf148606dc0e38173095e411453f86431e723bec443877f10ea1ed45148fdc94ff272c06784c3148606dc0e38173095e411442388770f6e29fc514c0cf011e101c16b82ab14523fb253fc84510ea1dfc77e8f3b110f121c4434173890e3f540b98f349487272c510c4bd1459272e26189cb1f6238fc7d689c301b6372401a803b006e01847d18ee508ea284e0a780829397130c4e581871486284c0e384cd1caa063479b4a138986272c53f80db030e023c25e8a13019221dc15587b7144207ea53fc4bd1ca637740c68a0f038e3cd2521c08f097a074c5098a0f10ee1edc6ee80db019207ec1558a2188060b5a4e5c487144206dc0e38a430c86395c4e58f389487213452188291c2e1d8404d4a21897a28845078a7b880e378a53ac2a5157d29c60c38a6294d312bc531c0a714af02ac02682a093773f544dd8e529443023c25e8a1310ee1edc16b82ab01960184510884d10521d8404d8d629443190c51047dd90ae1f723b1c7e30ec5294e0c6809a949f147c2c5417382e6190a525c7b705ad291e3d488750f69290e243817382e62112516c08f145928ee2b885b694631ae438c4a2f81f64142507c08f141d28b606780c5145300545034a21811e12f450988770f6e0b5c15580cb00c2378250ac2a50461284e04784bd13e2283e03080d50189281e25c808f019e27d60d580a693e3211c3218de093db265c40a45bb8da61b3c2dd49e5891e122c4f0c6d30d9e16c24eec1ad03fd27460c488868f0b215c3c249cb81361d640b9c8750efe0df40b949c78092021a4e1c9b1013126fe14582fa9377190c7f9809a936b0c4c188803293633fcc32149ad84aa0b624d0c7010c85265e41487b8931f074c2d94027804e006425d80ac92bb0554134835282ab09f40aa8086929b014c25889458a5a10e24a0c1cd03a20d4a49cc037013a24ce7f98640925320a442645b9896a02b22dac5b9092e16d248ec499094216ca48bc6cf07f62792394c6cf0e51244e1dc86f50e31240e186811706da0cb21c3c30f070d230e0a981f885730ae450988c31495240619f833b03bd2036406848891e31fcc40848eb89ca23763b187e3102d0e1e1fc8386912f07c42c7488f86ea0fd420d488d88fa13d2445c767111321dc423487f8c4e1582435c27504610dfe184816306fd1ec6184837e881f220443f42b9942627c20b2c56b037e05c205ac4a30122023424d808f1c763c7474d840f016a21ac0df8f9f0b6e1f144788165030e07b40f881ad05723e0c1be8095812a1d8441487b10509059647880b50936128c0488f1d011e3a6c43581bf1f3e16dc3e2808d1c7622240b18165111602643b0876310521f8c3d8880d050a02cc2444889894602d424d80911e3a023c74d886b037e3e7c2db87c5011a38ec1628888910f03d40b8486b811e0b14435488592120262207c40f016a225a3f9c8770fe5103e44280911e3a023c74d81bf1f3e06dc0468e3b0946126c48989170b6e1f14455837d1f0606947708037012e1d8c3f1880d081e21f4451440f8166223a15cc08f1d36024478e81b91a0a023471d8d01057202cc46e837d1f0606947708037081e025c802888e881f2234207888691bb237420789be911f05ac2444889911223ec48080b302d61224802809a881f0d7c207486b816a023c74d82bb123902d64758913036e023c74d8d0501223c740468e3b1a02245c0f081e5115e223c1af8dc510d6) (ReplayFast.packedGroup 6 0x265c82782d71103100c20543378ae20cdc3b3906d0813026401b803b1dce34147d24337816242947dc8dcb0b2a22046888d15209e02e405d800100ba016c04c8761132e0b5c20183e1081207e419b814f047e3b9c0c481c0a09f0ab485250498132000405c4881a14a026c3ac8ffd110241060db902f855a02ea440d0a501361d843a480b111023c8c2bb818106f6408e15682849a0309d40434b278df60fec1c44b2190ea3eb2440c09b0eb23fe47fe88811f6a2bb60df8165000e02da440d0a5016215c40af809b0eb20b3443b8fad09b216dc7f58093054a23dc5938b2102d61f2a242c2b70cd509de235844c84cb099413b83528167136c03680c48163069c77381971e4603d401b81871f6e024c04e87610eb2265c7fc90a31efa2bb424284bd0226221c49c81b70b9e372c4408a0f1eae3a8402380b301620b543a0825504024122576c187034e3b9c01b809d0eb2065c7918dcb15da3a844368a0f09ba136c7da8fad0ad610843e54aeda1463df40c381a71dce00dc04e87591ffa1d843a48a2f855a257605c892180120a0a440c5cf0baa3e9443cc46f0962415a43bcffd10eb0ab4801486d836e074c41a856b1f69219e25e80d9018a01b42648fac90cb12f426584cf1f5a3ed4393c5710e4d218e1878aec90bb01144ae48518122413a41bc061204520d601b89208e8f107c3a34155808a0552417c4d920811b5e046902e8c0b1b243024431883e10c221ac41f086910ce20f84328a6f1b2c29b46c58d8a1b5a36cc6c50db11c863638720863b0c1c18e4321860e0c82222c42108891fbe0c88a2e8fc70c3c68047a78fde1e9a3bec7ef0ef91d0e43687428e971f8c3a547e18fc61f823d9c7e30f651e6e3f1879a8f131f8c3c4476d8fc61db2401c8771005004e43b80128f2b21dc3ca481f905e207a414c85d106d1e4643c8790904b21e441a47d390f21f4a3c5c8810f151f7e41487de8e8b219c3a247fd90ce1ff23e5c8750f951d0643a8740901721d4428480990ea2092340c8650d01201e4318680891320242444805900e1222401c80509111f3640584888f97200c24443378f9a0cda3e4c7cb066d1d0e3e4833680271d0c009474b8e96004a3a2c74500251d063a08012a187064c053848f02fd400e2659002a0af012421d45b9811a16e2828c09120a10606048818082fb02440be41838122060a0c2c0910309114621284508893109422440c3811e030a065c08f01951c963678724871f0c3c1c7438d861e0e320bfc09102fd142621385088157023405540ad811a02b2052c08d014910e6211843882070c4c081432d861a0cb27f2c6d11fc91836368860c889f1094227444b884a112a2e6c4290b9910de2118436887f108c21f443d884610f221dc4230875083e188820e8193023c06440c5811e03127f6c08f1fd902a604680a8814f023405345478da6151a2fec4230bf92536211894ca06f135c82b4fe9811a40da42bc4231fd12156285858a904f19ac2d5885510ae209a490c18901ea248404e50c180ce053c022846d010505461a98151064a047285fc577149d17f602a84b10a5617f421f507b8aea41ea85ec42508be25323adc75b0ecd293e2588a4ea17715c485cc4d90e4d28be0478a2e818f0364047905302a6148c20c81f7128201ac15e80c7216f122c24b858aa16b036404781c720a207ec01080ff0826106406190b3857a0d4a42cc82910b1263e26e898ea163178c2f98698a15f108c28f843ea15b1c7433550ab89ba15c44c7475b90ee1d6a854ce41214f42346e550a59efa428e84f8dcaa143106484c509f81d6420e2419082a13721dc84d509d80a208d23a3c03b0baa1d1a84dc03b0eb71d6c04c509980c64262846c0df21194266032835293eb023407284b913e9425e2738811212b21dc3ad809aa127120c6e550918e02173c3235047896202340729046a11f40f4320508d811a12e40d58043014d422622a803b2112139a845c4b1011a411a844c81120da025a843c5bd09d1421604b8761109b20a44268646a107056c045c27b0113022400a808aa1031adc38c507f884612c428f8055087141f623e8560847709cc1a942338476006c119507b8ae61a62818c4c9206141e62418082a0ef09f41a950758e921e1a3e7c3370fde1f3a3c0c8770f0141ce3578718a0e3011c13a823a8ea3108c258847b00921d42837c423095210e2836c8770eb541ae21384a6a0d3108c02a843a9fd70c3c7f5506793c627ec39989f2a0bf15c42c5505b86e207fa517c1c7145d416637c8728a017120427d4ee588fa26ea3d4d05f0f51343e81282d69a170184022808095db34042c7438b861e0fe41c54ae9814222c2572caed15ca1ccc57441138992044a52bc5f5046d21860a781f68f77056c0fe47b98fc61eea1b9c1fb03ee0dcc20d479190c21a023c1c175001a0a1a3bfc04b033203ec092477186fa3682381c023046908fe417879082e7173c3204113a0b61e0c7d881730e020b342558fb30e06044c71f81ab20aa3ebc2678a571d3d044e2558d0b1a1e121482c8e9f099e3ebc2b890550b12061c0d381970a16026c7728f210ec21d643ae8037127203d4414887510ce1ee43a0877f0ee2221c0898115016602c40de81b906b20b540098215047e402a82cc4bd20b213347d74847908e21dc408505b8f06130c7d6476f90ee))) (q (q (ReplayFast.packedGroup 6 0x14e42844f7da24602da297c4b70e2214bc2c84f578b22060c791c3f90fc53b9e0c3809a9d4300ec04c4e418086037c0534dcb89b602cc816844d03a2182c1614d17a26a1d9a689c4bb0536013405640b1a14e02c2590c4bb01ca0a5405540b19b96056c05842098c16113a058cdcb212608246898d17011602c4750806101aa022413e8269228902c66e580b100ce3df47d640b19b963b9c72080b12126445c7d2803b164209d404c87591ffa1d843cc827d04aa148c05884b71eae082409083150656085c388800922621642773cdcb164209a413e8ee71efa3eb472080b11b96424c88b8fa5007602643ac8ff9016212dc21290931c8208246898d17105e3ed47fd91391e4615dc2c5858f0a4214543858699227a181c2e6802d10a321448284f7d9b96424c0458f7d1c8202c488b8fa5229f00ec89b421384260452590cdcb2126022c7be8e410162445c7d2803b01321d647fe914f008a2c84043514f9c8202c46e59093222e3e940458f7d007602643ac8ffd229e2c860338b20a29f372c849808b1efa3b9c043801d003239040588dcb2126445c7d2803b01321d647fc8ffd10ea3eb405884b721263904104882f1f6a44e479190f58aee43d4828514d837e20d288bc4b3222d022e075808aa1f7011c87d514b899e06fc05d5149812203ec08e8223006522060db8880a28f0474360811ea28b250406181f522870fc420d514183a61374507513f8ad6274289ec63b227718e434c513981ea06240b2513790ee026289ac7ab214b08148524a298a1610b45148120a26741ec34c863b094d17ee25985faa26315c42bb8fb51e4634562678d14a25f083430385cca13b00b411a45fb8bf641a2093d09d065904860938019024144b603684db01b202cc81682bd128210640ae81fe85a30f841685115838e032a888c4b70cae41ae388870b20f641ac34c50ff80a208d4016811e9ff712dc2f685e120f6163c2c5870b07b534560df80b690ef21dc3ac4d1180aa4442104c1ab1c82372c87f8ea100c2035410480b3036e07840e981c71f6a3c8c2b588351dce01148968082841343fc7508e41030e3eb488a8fa5007602743b0875d0ec61d2481d8fa50842372c06a8061016218fc6888d150992203489782ab050608147ab80471ff63df48838421041144be6e580d500c2448406184dd038e3ed42b58f22a22b372c02490ff1d42441606a806108f61fa287fce411b96061c05890ff1f5a441488a8f7ca25b11b46e55115855a134488a8f57225a3e9401d809d12bb1d843ac87491ffa2572896c4b308c617ec82b51158072081488a50f781d601240ad90f6a20b372c0c380b1057644b47d2803b013a1d843a48283040208148828f56a25b12cc23191178bde415a87fce41030e42547be90ff1f4a061c01d809d0ec21d246e590951efa02c415d911705063d5c1009105851e09b4882509590ea42543b350ff816239046e580eb21fe3d5c102803900be10840c381a7032e3b9c79180f522571d043b251178576445a87fc04909660a3c2fd826d21fe10fa88bc1870072445a894c5ef21d5445e1029116a24f118421d512580aa17ec21f51239ffe0272890d02d03c6032a22dc5ed08b5447e1ff877a8ddb11ac4174209886210cc35484c9055e403c40682850412140437685d91052201a88ec48b2237126432d511990821f2288bc09d200e0a0a88ac09d0ec21d248075113818a01a41a95111896617ec857510f9ffa443615d9002a2171e142444ffb808e0354030826d116d149631d86390a2f145c292869882b305647fd51098ff21d8c04b510788a61fa2882c047220717c411a51018cde17c432d50ff846a08cc01186c11206020287ec04d051a029287dc275010143e62ea82050c8a272c14150f788c6019c041474b8e961fe2402c5d501ea107c1028489101a20143c2879b207605c410e810f086943d60e490f390c6060a878c7010c8943be05e90ed9fea0a0a875c04f097242ba874c25505a9439e0108082a1cb081414150e380ce00ca870c54d0895437e29f8448a1bb1d9c05c50db8f560ab440190d980220a0a86bc2050e962032811c2ad2022408a86ac15b0111434e3e58844a1a3432c14150cf840a175414190cd93961902865c7b3101942a625a804f014d02c605890a8a1931e4441f50c783222182862c0eb04f60c0a852c2bb0505428626d806d0556032a827c20b00653ede029843e93fb0644827468193fa1a020a5c14b04c90546028815090db2164334486588f60222430c0fb02fd1c9e20990a0816302c439388611d42074c43248678962014c296843e90c3134405847278162218475088671efa044c05884bd0e4e21962668fb490c3219405843378ad620d2109c2130e8102c66898d17066e3a8405881c71e4621b47738dcb01aa053c685826912820dc482947ed8b461f2a058c3371d4202c43f680991b9600dc06a88611dcd1fb68528fb70ec224a432186410d4a0abc42c899705ae0b5433583e306ba1cc4371840d0e0f1fb438345eb89b601b406543379a26345c19b85eaa14741ec6824337866e06dc85287591ffa40ba827c0fb023d0cde6898d17066e1d9c83685eb813200d401b803b00723b9c7d28f570a5a12c468285fd087e10262b985750bd61a6219bd0a5066e3ed420485771e4606fc81744098812372c85280b10ec2) (ReplayFast.packedGroup 6 0x49ce23b92378a3e49ca914c7fb1ffa017c91480b70a6248da960c4ab09e54afe06c82bf057a05344a081fca57b12dc25086490b211196269846509e921560c38854a577142c92552b9829a07f295bc5f10cb11176254845d08714ad6257846901c613d2959c0f109f54ac623291f4905f033c33cc1d30165144e212845f105d143e212882e8667118483441458a2619e4287413f828a0ccc09f50a7895e4a4a104c071041101be03790a6a247048407d86b506de448c08f52af896a10e2956caed0eb14aae26984d50a8d4aa62b88a4ea54f21cc36c52a58ae213642d842f585ea2882951c18d15d94a86027843ea53f054c090495184b2254436c529da3c60c82475c8eb012d4a6e00c9050a53301b426d844aa52f08dc1505295932e29c2412c6d9104a21a253fca7f03054a4e02180a6a523117c21b528f89aa13d2946c4c309cd4a2e0288123251300b411b52878a624a162659228a507250481b5281856e0b5293fc0f502c949f60d38120a4f715dc8635279809a49de0d580a6a4eb063c04e5273896210da938c4b9035602aa937c1b3024149b625c81b5015949ae56a8ae707262b7a4ffc30d062627fa5cec06d04ed2e66659831919a92e566348c8b037e31925c9c1ad07a92e265c48b9d17260e4c5cc4b89a4d62e541cd8b88a4d70e5c1d08b86a4b7046492d5269834e14b40298124a4cf131405c5265901e139a931c80f09d12bb67fc8ffd099e2bb2930c81109cd497e02f8d62a4bb04d4019525b8d820cba92cc40f1055027e04f82a9008e03ca92bc4c501754956022804b01e5494e02f84cb0179494626284e6a49f00fc218524d89ce00fc91051858d464612925c03b110a10c2924c4bf09cd47668ec87b6a48f014408e524181ea4902922c0f503164902921c2d72352400a920d14b1fee059291fccab200634e291ed099010d48ee3ac8098888f151c2238562a473130c3e545ad836e14c42d65237836e16ca91ac04301be020a2c9c54b089516362c6848f0b2548ce1fe82c287171bd41c55231810602141248158a2ef010c8bb522f89ae13d22d5c71d0b5548b60da8291015526c64d8809ca457065c828522980be1112913c57d039616ca912c1d503f9237646e84e8a4471d843b58099000202da910c8f10861487e01d8096a43b18fc151521b8f46201a8bbc4bb22ed486623680870aa6112a90bc24304b5198630d82348cb319642488660a42b15f40c052138256050a378c6f10de6129a908c015004608e2907c45509c9483621184b1094d482e25c81ab0b15482625584f8a40f1a8c36c520580da136c816520387fe2002900c73123ff0f8c20651fd8952415a8fdc6bb12050e2e0bd838aa3f3131427391b7017147de3778728a3eb19b48f9c4ad09e546860df856b234202da8f5d07b0e1616228dfc0390131407e22980b1237e372480f91eaa3e30a34056501f9b7212fc80f51ef8e3a306280fc41f01ca06ac4fa86d7164200d46d5901f1b9d47ae2298d5f007622146e48d5f016200ec218850b097e107c8f591ed901a1d8c04c51eb897e15942c581872111407e80f85d50fee1fc449487cb0c8a473e2b291cea3d3162c2c9856523cf1c04531c7cb14c51b5e02686d6a3cb126448ec91d0b6210043bd51e38f461f028f0c0d903a607f28efc75b016d031e0d380c6a16b065c85a51dd8942196a8edc1970aee162a8ecd06d2355475e250858aa3ab1454290913c90c3066443051d383562c828e8c577030505360ae814d06a5473e380858ea33f10848cf51cd8f5641b4401809b0132059c0018286a39706440e58860a393071c0fb51c78d9a18ba89dc6610cb61bc489d51c58bea219a8e1c205050d47062f78866a37f11dc6e351bd84de0a3c182512b840a44aa8ddc4dd03a603128dcc1d303f546de3b68816a36b1f2c40751b381ca41123cdc79b109d086e102821aa363222432051af8c823fce7f98098a35b237404c51ab806e02628d4cffd0f6924861568ffd204224823d4c0410f52407a8d3c7ab201d46960108086a047132c81151a3855e0a128d0c76d101921b643687cca217442c0ba507982ae41e2293c5270245434e8699166a33f132440141db83b603128cec0410baa10d28cdc05f099602da8ccc4830111465e20f8802a32b11ec88b515388ee454a8c9c477129946461568282a31f060c791817ea31b09d411b483788da136c033844d106e112a8c5c067084a11b441751899ffa0adc490c921230f13448095181897246028c2c35b0d89460e0219181833e029a0ebc1d720a145fe1028012a2fb163c2c586b90de21a628bdc06d0ddb109437651798a1610c21fdc6fb07f61dea808d011214945de0708295015145d615d90eea2e7179c2fb8698a2e30aec8528ff5200545be334916d90b21daa8b5c51f08be10e28b4c04f096a147c23b8438a2cf1754320516588c6253283bc26920ed2da6385913d16d142ce06290b32059458e1b6832ca2c310b44f3515f8cea18da8aec51d227942ce1fe90b2a2b7067407d8182a2b3137425341d783ae129c0c186fd0711145e2b88588887710e421d85e30a2d455e034806b06a52076414881ca2ab1ad436f832aa2a7149c21c5151804608da8a2c7c70f3a0972898cff50175448e028832a8d5b011435650a780e20d4a849c887016d3ed607d80451f5b148c0ab811e9f4b)) (q (ReplayFast.packedGroup 6 0x15dc0cb8181003207e404383ef14414dfe3938e47202a37448df8f5d04ea4dfc6e887271c8e46fc7ae8047202a114c03390609f5b055c7d64d1fa02a374468f937e9a43018406a87e89a3f3744030901508a6348468f938189b6112c2a180d502b6283c044935983a241da95ad1ad09d14036024847b2019405680a9358a22f46b492850158e4e391c776909b1f553bb63a88dd08e4f1c9c2418dd08e4f347c69087271f72445c6e88043214e3fb475392b509da056c04484fb05da3bb2393d117202a37440218d211a3e4e0c7539381036e056c0fe808901060dc439390991f060fc41568ac2a707445c6e8804300c21fa29c0cdd10086445c80a84c526963ecc02f9265016d445e06f8dd0a02b374406f901501623744021815b21060224041827500ce3ecc22a8fab222e0a848195015a02a37429bfcfb308aa1d447d551899022203c3d59188a6fb115480e4a2f901e3ff440887ab145d429e07190a6a6f705fc24b80c4a6f31e5c3d6537788fa4b329bac4cd10d940662569018a6e712b49b8c47d26054a7e2c6858b0aea1c6435d929ea6df46b4946536d896e162a9b5c4d726d311f49604f57894e2d962138b6483af006400e81d690c312e40d880fb0aee3d5c4304b1b821e2c6a9b3c29b0cbd4d9626992c0a6c701548b55361855e40aa9afc09926bb1d84494817324e54d6e836935990224a329abc01522d541a623985f520d1472e2be91caa6ab15dc0cb8a4ea6a717bc939535181b219e29a7c4b308be17bc21b534d81ce49c2892c4b3224945ae258916aa697019c3f4510f855a131427391f91022002488753498972163a957c04f0a3e4aba9a3c53f0ab94d16238894ca687012c056533b81ce422a97cc187149d3bb67c18187095e3ecc97c81931dda3ca407a928f26763ef280ac0e3090240549a0c67309f540567c1848101c6405299fc0e309024cf6257928ea6770adc7fb50158086348468f933b1d4e3fb60309037202a3fb299dc2b7214e061c25792b5251e3ecc7de92f903263bb4794918581ea3fda50cd32514324612885c4bb0159413e1be910a80e31094038904ea67315042d953378e56245c1fa83d4a2c71b0408c9162a66b0d9436253338a460cb2998c3b320994cbe1f9932d826e077a995c76101314ca62ac811ca64f0e3c1fb82fc863f1a9c18f53258d460c72991c36926431aec19546e38e621b8c39047e787ee0e3a206c7e7081944c62689131214934b62688d2c9fdf00ec04c8909233929b67f7821c8dd71bac390467b8cf629b298fc36b0d7e08b4197531d80b601743a1531b8a1603d408a531986de0cb207bc12d01ed4c5e1e48590842f081410b40f7825603dc24380b6908f211c32150f9857643e2973c40f0f3948c638b865c85030ab480980bb0012058c14051fb822e128c249836d035a0cb48fd86c10b1143a646088bf0065430e0e381932186029c010848b018940561fe92309fe30b5c812809c89db038c7f840a5a5ce4c5c2768dd901da4354973931709ae3abc2698fc3014a3e2c15b84bd202a1dac4cb90e8a62f4b9c6ec8a7b81da29ea7fbc1bf02ca3fdc9294fad808a46947d651a9817646a416b531585aa0d7416b5313836a4bda988c0830c520202987c205201d4c3638a8698a61715c426a85b6a613036c81640f781ee04ac0b8530780da00ca982c32304e608c2981c0db245d49967fe9264a6030ab497fd01323520b5297ec0e709e94bde02692f6a5f712bc07380a6a5f312bc0739044a5ef0a5c05652e7814a19d2952c4dd03a628b294dc36d065144fe102913e841f083c019513f85aa1edc887c7ab050543ce102866925da0a0a86fc81510b21992052c0a51bb13f4626c90de9a5b4bc405c44e38a7e4a92052c0a508a64b9c07590d483eb443c40740a583ea393c0d581f51c9e039405292f715160bc454886251fa22a6439f8a94814b07d472784e3014a34b4773c29101ca49c2696cef5030e3ea40c58f31097227d42bb81c9003243ca052c1f51c9e061c02580a505e63fa2271c4e31a5a3bd2052c0e5014934b602589f489c7061c2718fa903163cc494d89f489c7061c20b80e503f507d63398fc909c63abc26284e71022203c8368ffd1bb219cc7e484c525ce34ac69681f523563bd20fac0eb008a053c0408059016e06dc3938ee703e9138e06c86731f9237648a08fcd25f619cc7e48dd922823f3426084e310221e040ad91411f9a01849738d0b1dea4be40db81c7227e3cc297cc1fd05ce030a481c6b512054bde97392f725f14bee2de8fd0a5f343546ec52f781d6376297ac3f509ba1caa979c2ab0cd51c0e00a8702a5e31dac42c866aa5df1cdc33552ed8f66216a975c4d308d24ba6033844ca5cf09ec6ec52e583a2099a971c31915ad3fb60308fec9fe3010c7f852e19282030a813c2b7204e026a4eec41713b94b7e3c392dd8e920a1a96dc1a9052202928c1c4b923054b6607f81c502fd4b5e1b583288bf317e42f48698904f031481681b70556209a8eec48f23b910f6024843ca5ab0d6c19052d386120f9c3e752d184864b3e2e2860494ff130c2744581812216041c18a7ea453132c91452cd8cda12b427b47bb81da1eea834c4a920d1220e4418720a5970df4964c4890f9a1e143a48782815712ec14e80aaa58f12bc07486d6a56b134c95a52c5908e1902961c03b0861) (q (ReplayFast.packedGroup 6 0x31b43a9894124262d12608d44102b6342c06a81ad03ee07fc20a81cd03a2056c06a91410856120c04482691c1e4ea4344869518da32442ff85d50b7a30429d4c269090641dc9d491ef8d9a1582707cc8d19162502685d44101aa056c8f782a91c1e069c68590530a460dc4715c58d26420482707ce2b1c8a383c18c8b8b890602245c5827d065147be0ad91411cc203540d681f703a239942de86750e5647baa20c0d500c243ee0ad90faa87f0fc41614081808e0354030815b03ee02040e881cd04c150f626693ce909b2134219543b8e0216323fad00f148e1fd2a1cc4c90f9550361fa872a8a331464a1c46fd8a4650321c6c6fd07191a069c58680a87303f47d25437841a173281ed03d0c8550d69f9860108994a2e285928aa5e74bcc2db543380da14fc22852f38e364bcaa18c003201d1a0615791a30f96190c16b93150cd61b9c1cb85010d0248025cec4db173950be26d923304a209da3d4c7a921c950b698b87f6a8570f1c11b4d01808e120c680484d909a1fdaa14c8450006509e8108282a84b15ac827542387422862a10c30d062208daa0fc5570b115076066804309724a4c054941b836a0a82a0cc31917150526022814901f2047aa0bc81104e31eac987426184e209841a946ad89061ab2864c5d12191168615588590f560a0c40180090dc6168433554158c024fca2d0c5a10889504e02094118baa4e6aa07c3f705855036193926ea817115462553e389b64f8a98bc5d525cf24a432048618e0a190a371c859132e24a415786430cd619a416a82d7262a1b8c97392168f371e6c32247dba0ca1f6a3f0c2af0cd51dfe32187e1109d06663bf8199097215dc7de931710c150262b590d3883e434aa03c3190755501691c880e8477098c11d540390a619ac38d85b6a80315dc2c853ffa79e203a9fec2af219d491e266841f1b6236848b393cf1089066e07d819b248d4fee0cf93f98aee0602103c2af083e133443686690ace15a4429885b11121eac3dc91670c82403c98a82d50ba61744103921b04b54fde8be84a6a46702cc9199204a7eb21649f9c2af0cd14fc640588448e2b4fbc2c5871520f54fbe2c7858d0a4241ea8adc57722b54fb615f80c907e60c0284ec0192139076e03481daa7d7378c2de8ddea7d30c9c0d293e7882e0f629f2c48f09421972859c0d900da02cc0e690b2a7c71b44369806d08a14f860e38180a7af0a3c33785f104de471c119830d27ad4af625b8659257a197a828c18d031e360a431c1c70aee065c828818100424f6c4314909813a242421853df807606349eec37d26834d0404e53db81b20afc0e880c2a7af036488e93d7057a0afc88993d9883209e418253d781b240b406482ff00d24b92685c14f1a154e5e1499396a7ab00ec9e9d1ad09cd44ce25b9132a733122c9cc53d189824f3e2b587caa79b19bc95b53ad84d64eb29e5c30d061e0f5a9e4c313061e060a9e3c45509cd4f163f18182a787115492451ed8076107c8f653c18aee163a9dfc197038e414401080c4a743035c9d053bd80c24eee06a8a12a77312842c748f191e213aa9dbc48f0942197a9dac66f272d1b5635d86d524f60cb240bc7b3102d4ece46e8096a76313740e980c8a75f00740188230a75b0c8c11953ab8916126432f432b8d7e0caa889c94122254ea6369813706a5471e36891c6910b221421a53a78e3a2eaa9d2c4b70e2e06b482a53a39016203a856c4cd21594e8626b848125992b0638e8ac0a73f1c745865391807611549c89248a73b0c9c119414b81d6052a895c0392255468626791a0887711dc21d5337947e4cda824c4c5209144c615d9130a433019c90c514d8ad64532811c05f20454e3e147938e94330d6c50c51bd8cde46f2880c28f2201391e25d8e46a64b0d6c99250c3819e430a371c3e30dc54b6e07292da8dd70fa437552d58d464b52916c4b92459454e0299152a40f0d6c9034fa58af23e929cdd08f0865077626e81dd07fe032a989c4b926254c8e1df9322a54312d4950525b86da496a9ccc4990cb94e5e38b8658a72b0a4c9185393a722139a918c4b72461049e0938232a72323c4219538f896e09ec3378047220217c411a820b041a126424180230c6218dc90c860ca71b00ec04c87610e924e2e184830b050d3ed60ce8fb4a70f065425b9386a71315dc0cb858ea70f15dc38b858ea70b1e143af921ea7070fc4164537f80764dba234c0ed08d14d0696e8760a29309d4044485d80ce11b4356842502ae011407d8191228e452408e81550656099442e8543038a04ea42ec06702aa217412686d3089d41e60229078a65703b4509522f839247f620981fa88d3134c23489baa02b4b0c42a921e9fdb12d436b45b9809e16e27dec04b03623ee625c80ac9f67118c82b4fab80723e0e3a4932a9ebb11d48fe4f29895648ba132c195070207240be414b84ca020c0a5808484cb0194031815904ca0222753c1cb0afa06540bf4e47853a02a26e8c0d71fd9347e2558464942701145094a2189aa4b02393ca211f72374407680ef1f0637445108fb909021c9c7238d1f04aa09d47ae84ab245e3a9c776c2b72055347e6e88a211f72120486a40ef9ba228847dc848101de4d02510cdd1213e4dfc3ac8ffd1a3e3a9c262901508a637447c18eed1f5611547d9815b00ce462c7de82b70176452c0db8f292456) (ReplayFast.packedGroup 6 0x3540ad8d3d09b611b422590c101662e8c0448543036e07440e38d491ee24eec65c8ccd0baa40060c489389a933f7c78083371e7d34f60ad80d52282018415a80811a92120c8008d2101120064134827d206234f40e881cd038e484c7b893bb2812333269ec15b01aa450401d841f1a7a02743b087591252459ca278b8b28b13dc613e815b275135260ad80d52282018415a841f1a8e35247ea8fdf098e120c8008d2101123dc400c826904fa250450780c3092e0b0c63883f70ad6061479f5459a87a3c2aa2bc84f0ec646faa2ac429041a00caa29c30d0245514626393cea89f459c7b7544b80764c5e04c93170ec14eee6708ce320ed4dd62cc87ca8ad315a43e552e1a37e479e3b08749261d33de2bb8184856b020401d841f23ce114c22a82b519ee36f403684db089a143c3008dc124b3130c04c87610eb241b442c9239102219942cb84e899ef0ad48f384530102018467b84db27c6462c2258543277603540ad8a0f26ea022267bc061056a479c22a845301023e4c67b8cf527762e8c06a815b1db23d2c04485d504d209f449c89411a7b061c0fb47218d6e17fa15ac08123ce114c01d841f25c234f404c87610eb241b449488591022130c26d806d089a1804274944b2472513432186650dca0ad4397872124b2170269ec45308aa34f401d84db00da11342878deb0982500e30093f5a7ea0262970c08123ce114c22a8d3d1bc200ec04c906d10221d8442c89290eb23124622841f098613a491c86410c861b942e985d125c2377c2cb85670cd619943c882b1107e4b3a970c5651892311426e81d3280616dc15582b10e3649843328021259e2e2c41f8d9f0ada1e4269ec03b174603540ad808904aa34f490282ab205134f612a815b01aa018401d8d3d01321d84494899705aa0aac06181d1039a09f49d4916719bd34f612a80d500c23dac69c8d3d205609a413e82ab25c151362618668a89748e42cb8664a893055c37e544782ae148c2b153f5a7ea1d82a22c1ad0b19510e1b48352a6eb06dc0e881c720ee33f466083371965491e84d8810a3cf4dfc0405001808e40028d6c6df0ac1465e0db8834a18746b4924482f8ad64dd2040d1e7105e114c86191970102491a6e5c06d1b95491e50a8a07254a01349235381a40a09449195247a48e37928f3c82f08a6430c8cb80811bcd430e4178081218639728bcc4db141d430e8618e1908a635940e38d21003248aa861c41f2186389c8b38845287a4e02861c4531aca2e8e0238d20942b2e8c861482f810220bc8f39179142a01345d194131e1545e641780cf2886479c0408a15002a00d402691bb018a122c0d59178a88720bc04081c72886281c0218da0a88720bc50a804d006a074c8f38081035612e48bcc41f28263dbc26693cf23d21fc48bc542f86fa468a9bdc15303460472909c1d31a8a350c4a051e7810220bc50a80431bcd2856503882f810239749098019142a0aac9bd942f23ce20baa17c0812703396c8a08d64a6f7285415581d3038e396c8f38e18942b005450a937b0185285600a92611cb600d420f81c71c3215ac9bd9205205a394c25e943914294dee06a8d64a4c313740e980caa42702041038d64a3cf133420f856b1006214c8568e5e942b1fc4218850b092e122c8f38588905f48ac70c40ff829a071c5c58197005a03fc0fc8353047610541b48a1481030204417845508a6033c5038015008601345d191bb0986484c6e58ddf1b3e50246d752138986033c8dd8455083e36946f08deb0ad609dc9028601055621b28cbc0431a4142ae2b2920a9823155c0ff4ba3802a006406781c703264dea417c081105e30445d18a07006a0134a088da897472e8c0404c119746370a417cc11105e2e8c0678a07002a0134a098daf285e4812417c41f1746378441784c3215637aa608cc11174612fc0678a070032005401a804d2376465c25c81ab1716107c8f494130a16365c21893cf0fe1465e1579196a36b1b4c36785b4a32f433c6d94c11897e107c6088ba32157281c00c804d171636d46d28d0b8ad631c6157820521a130465d192a51bd52e8e021820789063482040c42b0102114c22a8ba3182213041038c7118de357471980612701168683b81590111081e22a845308563044685806d09b6113430085a1183a308410350798ad6383e40188529a1710ac6088453083e0b1c030815b1a42340400c8e2522ce21149e78b8b1c2d30462298c1100da136c226850f1ace03540ad8a0f0c16022413e8e0e98230b1c8a08e54974735a472b85a181aa056c0448269246502062d08e391aba450471b84c109ce450471b8c6f18e2107c408880f0fe64f3c80e8e131c3e065c0404b17834e047a13bc4db04ed168658b8d690b42504c6ad4ba1a36a139a2d0cb170b421fbc0d3815300a2148c6ac90b70b1a047c0108ba11ace13042b5919724c12e860e985710b6e07744004b9f8b7a35aa5c5c1c72455168658b85a11ad11a062b58a628b43355c01f85a11ace130427388110fe610cc2e8924f0d52205442c89970f5622244078c21083e1a022d0c21109ba074c85585310a7e358c25f841f278e204440a880f0ff6111402c85a101952d168b1832d0d76163258bc15b1a160354030944118220aa483c8483171602245d08b1706b209f413486270c3e15845d18b9f0da61a7c36c85d510e2))))) (q (q (q (ReplayFast.packedGroup 6 0x44b20edc45501b2107c405943d215a0aac902940b188e42d46cf40c788aa427c07c803b03b6315c62d8ddf018e44b40d6946a83b7115484f80d9237645ec26e93b103b601aca058c47057e0d4c0a691e08a2303e49d3826f00764e6c2e789dd0ba2174c20f92b90e3a1334a2d8b55051602c438294650c8621144249021101615a43e5903b0cca159c218851110324e2c3ab4b5584de0844166870327b61cac5d28b55176618543128baf176a090c4a8c36512a14ae607c93a704de00ec9cd85cf13ba03649bf8d431a8a518ca3280b1082e0a2c4df93ad257d277606c91bb03a64ec4a38801500d646d415f82db28424ae20aec417137e27740ae92bea8e303648dd81d309ba4ec400a802300d646d415f8231061a51be0a6911323c310648f0546da89a216440a928ca74f03e401d841f28da4e6c2ea93a728b6338e6708ce3018e42d476882b51e1551b684f80f901b200ec8dd81d3276201ac8da82bf27361754a3682e705b62afaa36c1fd186a0532426c5d51099518ea318efe937f105c4df54638fde199c79e946301614e8e9d190aca8d73734a328d90a8b713049ea53a7a6fe3dba07cd22901f14c5e0e590b89fe73fcc3235305836e48aa87fc417035a0f4a07cd0ff007603e4982946121aa35ea982c0f908aa43fc01d945b213e35e44e1909f1b02309c61587051aea0a2c98281ad1afa4cdc2de93a6a1ff43fc01d944b262d51a67f98640a62f518474350ff80764c5c01d945b21fd448e0588de90e0a5194a3189b11b1e36840c381530a46448c2b154678046006c041540581e227c2982c6ed09b214fc2b88023260a4e760ea85b2a60b0054982806ea45303c475350ffa13e35c2193c50b064d38ae0ad80eb13b927f6255858e876f39ec0c48e6c849f50149464121a13a08cca2283b7030503e601d936f01f200ec04c87611252492c28580f10242093c0584121824203e40788ebf05f700ec04c876112522182090c2fb02410c9e380944485f700ec04c87611252492c285824f93425112090c0f901e203ac01d812101321d84494911710c202c207ccea701f20c9c01d9117213e4e720efc153034e148c71540f99d4e03e20a8c0fb02a103e6193803b01f2445c84f8de9213e00ec88b826f03be02c420b828b035a277417d81fb055606dc1fe8c4f18a6053412789fd0ece214c92990ad1bba1bb46f249fd91121eac32182850e020dec5c941df8076445ca33939b02a6069c82985230b9e0bc487f40f9a13e00ec07c8121a6de37a207cd09f04de0c14193803b222e02c4382946902a601440d390530a462c5c4fe81f7216e04842018413004203e40ef83150ae21bb404c87610eb21f7c91483ab031a3cd2a34c03b222e519ea328d8ea78b00649e25411812a3d02193c3271d4f19cc4f8408b829e022a193c32700764dfca088e86864f09bc01d832726fe329c6548ebf1cda4e6c2e794650162105c14593ad035a277417d81fb0266427415583fd06a60944a339465016226c43218189108a39ec4058ea7215a3aeaa33c701288a15642ab8632a8cb063c38289b0864f09bc0a9937f064d4fa601d89c2a73b50446d8466785164e72193cebf064e1fdc49486430e021c149f4432780a200ec21886670a160c9c4fe80b11cf6518e382818d13610c1620b8304a1ab114c075826d21a93fce01d8ff2826707fc09981faa7d302c414593e8a8b70aeca2d546189a2517e15d895ca8bb1a6428a853b0ab5516e262895d92ba0262910d22109cd0c161458304a87718dc31a85c70bfd02561be818d0129405683687f3202950062c483db8a420f6a484c03b0b12163c28581871211199636386c90cc94a2e2bb81a10b1d066e193819a9a930674a0048878956145a3b2c189012d199e01d84332586173c94542b5831250f43b240ff8c0218ca040c887056a199c7cc80810076024c20f917b1f2e02643b087590eba03fc494943d20763d3478b919d0baa065c13bc50b2876191207fd17b1f2e133403682770c1633ec67c8759287a1f2c78b8565038e2e2c0cb85eb003206041fb80fe910f0ad43338f8f1f32020401d841f01321d644438f4d0e8e114c6df8d21228200647cb945117163c5a443c2b50cce51046df46e382ae3402333c6e300da0ad4040803b1a9202643b08929132e2164321827722f6180444382ab0cce0b5a443c6e309b601b48bd80810076352404c87611252190c38088870eb20ad420f85eb2242071c9798eff287a3b22a04c5230241221e040803b1a9202643b08859132e24a43ac86e300da0ad48b386410c86173c44382ab05ae09dc8bd86010ccf199c3348731099a3f82443c1051ff24f8c03685eb24c206dc0e881cd038e09dc235860b28121804a2d8189110e4fcaa2dcccd06a608ec36f915ea8b3065c9fc52f38a46163269ec4c9101650e42b28d3d1bca50f46d081c7277e065c0c0848b0b1e07ec90dc3ef07661f8a69ec4dd03a64bcc9d84c518a4631360d3858c8dc70ad469e8d49010200ec04c87611252459c6288c4d083e37743ac84c92872190432186e50ba6174442c8997055e4fcc37182d5262a485c2b3921aa89f054c0d3858d03f24c8c09054099da23dbc19b8f0aa7c3065c2bb93e0a777008458b521381f2151a1bcc6df06f12c5e0a98523162d43061e181f89a9334f415a8de69a7b0ad404080612282) (ReplayFast.packedGroup 6 0xc3c1868417079e061c0d28195197a526c66954e7a15e007c8068c5ca15f12cc44f90aea9cb53946559195184d449e2599126a9cb227ca7294e6a93f527c61654e986320df465754e783423172a72c4b3215f17bc85751278bde449aa6dc29329b5538e20b83cea9c3072c0c2489f913e0154024804f006a307c61a80990ec21d24a6fd0a5184d227e0248c5d0092015461a804f183e005401a8053185a227c9708c38a9bb0c3c18981c702fb06540be54db861e0c3438b81ad07ad227e06c91bb291e315c618949f056a0a4c44f50e3861e0c34871548f861e0c4ca4754d9835a0f3a0d0c08f0341535e408880f20da3ff48245071853217c4838486b80860c44186829710d5535624188b4a9a721d415694cca9a30ab486754cf855a47e2a66cff521c92bae187830d15a32b4456c839b15d5532e2e78478a98f0234a635357811a108c02789b499cb337c2878ce48a274d5c2894cf7861e0c4c67b428d851a51eaa64c205290300f4a4054c780863522a56c28d009a52b2a62c80f14fd4f2e0d993caa8bf00dca2f54c3a316307aa60c28f28f552fe027916a94af0c441868a56a97b1d843a490a4a8f709b4a3d54bb89fe31029e5c717279552e63768c568a4f0c341898526a93f0c3c1868c31186a30f4871c31906fa2b3a475c03711d535261888313084a438a03ec52300f90686030949082af06849e4407d808a055c6a4407780ee01f44da4a91861e0c345478a8d07262a42885c29d22154f262bb93c8a27702043a88cf0841f12dc89d87110cb1015e03684db089a182c3038425213e023ca4f8057041d52de2f69132a93f09bc14785f1293e4f32a5ac00b247143c68788588a9671afc34c426b8a7609aaa58c03b295f115486154a78ec224a4a5354ad84de338a5b4c5230a32145c3888b68a9571154a0954a98c760e3aa53c8611bb5525e1029496a55f114c95754a581a2528e25c86d684d704041354b4586da2d12a50c4990a7224729dac45304de0a3c2f8866f279a4ed4a4fc2330c6e1c4498c549d8bea49caa4dc0f522553e9600c8fa4a9330a4c2f793b4a92f03d41be87450f5a470a0ebc4b9011e46042bb819f03ad13de33984f6a92b44f484e549386f64f82882c0492209524621180491369523e0e380c5291b125c0c2548b831a41d601c809ca0c741d48315489836e0cdaa43c0390569521642286409ba3012423a8dd0a90700e49e94ba792be08544ba4b8d8d1e1c625a8cb8d16a208545d352df8ad6062c1be820525be418aa40c319043951fea3e8e07007a388aa3ec039006e3b3a536c18f063229b404e4cbd997a32ec1a94c6b98d631a41a9547b808e338aa3cc47f1e5151ce4b99472a8ef1c742de8c18921312dc2b8871712114c3638b928a8e1f1c3c98654758766060a4b9c68b12e551ce24b848b216e28c42c740fd8a3a03f408f5051a0a2366c0c48d88a8e3069438b92f2a8df0f1c091426b8a2a142212fc26b04be0d4aa35c1c907025162a31c1530df9516e21984310b9e142c95e539b842a2ad2907c4bf241d4ae684f92b92736076c9bf8d7aa8a70a4c9da540b867a502a95cd09f24524ae40638d7ea88719c4a08c47f25654f7e1be93dea8170cec165534788d64d1a9efc4870f054eb610293de872b15c41ca53a788fa13548fa539b8cde50129c5c37d23854d969cb83890fc618ec32b53378942164295fc60722654ae60638de723c300ec88b515b88fa148c85b92c0a25b064408e512389063eb2478c8f10865427638b84b70cbd16ae268856b037e16aa791c71725793a9e0ed8ebe8d5b019c3564d498626514a69ec47f09ed18d636886cd0c6934ce0ed8e8699c70c341888230988f11fc9474bb582021a625d7c03b1ae20aec6b884d112b92eae2b2858e974b19cc5aac4d709f1286623384d309ed277693d915b1e4635224dfc47d1e5120be3399368903311f49b2467981ba135c9044667861a510a0b7c287001a05ba0edc03b28c103e63968a1881df1c6c57287350e6e2bf2063d09f01f2036475380f901b2076c90280ef018e15a66f484551bc5076e84f80f901b23a9c07c80ef018e0aac06c8de908a6107c22a8de309b619e4059806d089a37b40e38601105e369a0aec683066103be07c80d91d4e03e406c81db2762481481893a704de26fc07c80d92762031c077815d038e2064064415d883e4dfc7f0815d1e81076e07c80d91d4e076a182c5650309076e0ed826f01f20aac06380d90cce0c142b48849a77e206624588628ccf09bc06380f901b200ec20f82dd2736173c381909d23762064333937f1fc23c0c15a8b8b1e81206607c82ab018e2e2c2b4c0ef00764dfca0841db81f2076c288c0d91d4d076e15587a9018e4dfc7b94151832205420aec56b031a4b2a063c0f901b23a9c2888453213e03e406c803b0ad209bc0638c4f18a6057489140c7a13e03e401d84550986031c2ca871d0b7a076c42287590c82190c04e85cf0e0a061c40c8dc905164cdc5d5481981b2136c9f180b3240a01b441381c703a20af42b58c311b36444c14593ac8ad3144484f80f901b200ec20f85691032379467185d50c822114405943d215a0aac9028d3d1a6634c485a8f349033427c62782bf81b24ec415f81d3236a46ec03584dd28dd15a684f80f90076115406381db108a1d64320809d0baa061c6d78c37186a)) (q (ReplayFast.packedGroup 6 0x295a555c169061a0c4c6629269235632ba554d06d013200148e64a938a160452293c039222e309c02b8039222e031c64f8527192a12c40b494cb2002325a293c0530a4d2a1e03684db0899283e0d3815328110586022830d0626053c896405782c232ec02b8a0f19e2427c6204a0f941e2a1c66d886d18812a1e9708c76941f12ec62080df1c8240fc05590450326336c6848cb521c63312436c04719a50bae946881127a61eaca184077808a406a02bc161197601dc02b937f05d5015ea6d82eb007602643b08749213e0c34119866f08a6024c19c8313297630d40ef805729bd0bae187830d05d6283c436841705260f3a436c86d02d2474c6368c69141e2a1c6398a9321c6114c633808b183d2a4e10285cf061e31cc1be9017156e2a3c32a83a515c5283e436816923a631b463481a7035a319c6398a8721c50bae1a2834306720d1c507829505d605a46354a918afa2aa2175ca9310da0a54636829318e60c3c18690e306fa319c5678add042a2aac1758ad9073e069c5484aa9861e0c4ca704a93852a2a1e0758c1e941f21b41a28343141e474c636866f23ba447454380d915260b2c17e4a938d220d0c18681eb19222d442de8c8b0ef616da543c30d15524e6c55d4a0f90da283c13d8c1e941f2c848bb81a301ca06a40c9949e90db0c34119c28f04de17c4119417d813231ba03bc07719760c340be886d0b9e283c61a80411326307c04c81530eba40ec21a850b24f9283e2f8886d86220c34507805110da08e412a829b1872307c01d80990ec2265c15782d4941f30d44c98c39183e46fc3b08997055e0b5ca388c3d080e31824c9c30d0626012c9bd486d86220c340288236860b12ec067904482fb01dc43684ff02fa283c1828c7f18ca07d60fa928c82fb01dc65d886d132613fc0be8c1e932701dc65d80cf142a40fca4f80ab835202aa436c345132621b4067923290db107c18284531872309c15784c3152613a4543880310da1d9c4298601017619ac7e8859f18ad2a1e5ca876b10b24fcc33586010b2e2a1a5cac0b9017601642cc94b89527204440a880f100621647fe93f30cd602ec30085a5150f3f4462b4305860a107c261928d1022203c3f984310a1642ac3e549939326307c507c1db184d264e182841f068a0d0c03682c30bd649840e38c2d183e315c15a8c3092130d141a182c0860b00fc616417d807602649e9911721861d843ac84c119461d247fc8d3503a633dc484817c840f023c1888313084a4c1a03bc077002a00d40228047040e0c1484681db13250c168468993211a31b4182928d226a2042182c4c5083e0c3c189845518fe530c15d8205226243440db83051729081e84680d5291e081c5078c6702b6120c54384551b9631fa543cc6d061a2b4c5438319021231cc0d68a92941f283c04c8761132e03540ad8483011209545cc94af196d283e04c8761132e0354a478a0f02b6120c0448255173252bc6644b99a40a0aac16a4a0f813241b4408914126de114c22a8a0f097a136c69a90871a7d283e06a9141141e06dc19b8dcb1a69081e06a914118de32cc67e8cc1066e06dc05994af19e901de65d908d00ee334c1038993993632649708c6482fb3434664818d27bd01de03b814f06260c340d3811c80ef02bc65d908d068a0d0c03b82c11a3a05f46368c6f055a02bc4c9845518fe530c6a48091172a44c20becd1d098a00ec04c87610eb21d247fe937f08a6115469582ad017202ec02c81b702fa2e640ad808704aa40aa5ccccbf229633924c9cb9908de264c6a44d2ba14a335268ec30d20e101de65d807719a70c4418685f1231932f62168114973301045cc911718fd2e6602090030ece1da43f987fd08624a14285853116eb056c55ac4830ab901de057908d068a0d0c186829f05822dd40488d49197a11546698cd519da32cc5cc9419156a257c03b4cd388aa347265ec345015e0d0c160829f061a33d466f8d0d197a32da5bac345015e0d0c160908d053e34ac6698d1d08aa0ab4187830d16e62dd44ac94e91a923432695c29f061e0c346768cc117320df45c34d1d855a2acc4ad895900ee2dda669ccd9196232fc63682ad007e025265ec2ad06322dca65dcc5d197642346474cbb82c234ac2708c5d11f6076c65548fba13e020244fc30f061a105c14583ce8eb70c3c186829129c51d060d584b920bd05868578c5d215e0584a758cba82c342bc62e94e5215e058467f82ad015e227c8468741191e48fc01b875a8e8333fc05783450686531c6a48c8f01220b0466982ad12b2062415281ad11f505860b0889f22d50586857816119a605a60cb93c882c3227c3a0830d02c20c3c56790af02d2323c96d8cbc82d342bc3a0830d061e05845678345068e5394057889f08460c4418988a7006601cc68e8ce91a72017c21084c5007248ec7fe80b702c605a48954d1da8f60a2c65ec37d1a391d0685780eb18b90586a7290af1a72017c21084c5015e227c211834506220d1c187831329ce00cc039949b197a4b6c1458c8f19d2081401c80990eb23ff43a080b7036e05f466980f502d2058465d81a5151d05f6187831302f932f68578d1d113e0d141a18339068e53ac65e831919d209b452b54eb913e149e0a78526a93742bca72830d062640cca3d8c8f19d2526c68e831924d232eaa4dc05f08420d141a18339068e) (ReplayFast.packedGroup 6 0x15f498b50e18b9e3fde9628a7e965713542794b1b89ae4b0253dca7b1b892c460738464923b109429f84a70c762472085cb1102162c6a588cb11021a2caa53dcff71e3a065c53d8e9b01aa071c69ac15b03ed29ee7fb8f1d211a38ec53d8f9b1a06341c870845308aa3e540ad80671a023d4400d944b1f41006e033826b02b615dc0cb92d9096e34d47fd91db0b1e07247b885210e16021c34c801b21c7181c63350e194f63e6c84691e11c75403626290889fef423471d8a7b1f3600fc0c4900d1d36025c3ac906d15da20447cf8ff724a140368a08f9f211a38eca4480d500c2056c06181fd03ee06b416f919894f711a48068f9f09aa29ea859c47f0afd4036870900d1ff2165467b8e9b216649fc78e50b388fe12ac2bb80ed032e056c8ed84fb25b2022428a90b2a1c312ac0c390a71c76063c0c480ed0e4e3c74945857708fe056c0ff90ab28e940362558d031a0e1fc48708187214e38ec0c7818901da1c9c78e91db270e51ac2bb850b1f424b64961919d08a63d4483b8047201943863ac803f211a027471d50df9b8a3fde22a8ff693e319b44f8502f8a42145a806c089010a01940ac4ff7a3163e527ddc4bb053a4d0a7d9c5b30b6a15ec88f4fb186d64c827d4c36f26653e0611291549eb7135c2794ee98846179c8994c9780da498256ec4b1192d26b625789ac906f3b9c56e4765806e1d92103c207106d2d56210945094af148ca27485da7c62d520b0c16110b9121626884848eb7034c77441a983521d6a02ac05514ad3ca625c92768aff12ac947426b8afe09aa793c03b28f93bae14793cc9a8f015c6a34827899a209a109c03d042528a60208a28900b00fc4024e45899a437a721c4a122f91e0672180b10f023914752c0db1e513916721847d01611e0672180b108fa1e026e7cbd5063630623c0ce43016212ac7528fb31f76403421e8e451f02373c7d48ff71f62017c3c08767230d1e0672180b1268a3bac01b906d0f02027489c8f5b1e4d3fde72180b11fee11926e7c03b0132390c05887591ffa373c076846510ea3ec2806ce4301624a3c7fbc0ed1b9d3eee72180b10ce64aca7d9cea51c8602c47d98fb11f7610f46e780e32526061c8718fe91e4e3bac15d91849f77390c05880e7251d3ece72180b109a64bf27d7c2bb1fed3e9e0e380d901653dfe075900c9c87373c72187511f513d6e0c390be9c87390c6e74f598b7a1c9a721ce43102241b48468ea11c89390e27088fb1d4a49447218f591f01390e27088fb1d4a11547d882b7231610f40338453098a390c0ad8eeb1a023d6c91a8e45237e40ac8a6875904aa3c9c7fe8087205e00649824e4389c223ec8468f7f1f4e391495c8fb109c223ec7218ea49f4f138447d8e451efe053c0228ea500ce11bc043827515523d6a7bfc1a708a611547d8806725e6283c0aa86e326413d6684f8dce9d4701344fa4e43938e3e026e6c59d0879271e22a887980be533a074c67301d227c223ac4212871118e0019190887b373421e909f1efd10f66e684750162449c721843d29621d447d3443d9b9a3a8c7d391951b9a3ebc7518fa7087a449c7218fbb1b9a3ebc7518fa71eb246fc3b089290c82173c43c443d88c6019c13a85f5138e3ecc21e848b21c13a8e7d791271c8600ec23a80b109863734237809903b61d847518859225750545435127a11a3732884c15b2187120c8a450af81c2528a2f0c5e1296d415e02791269e4b06ac6894ee981a202026e8d35d237d34f614d865a9a37190468cc88b10e926b60718d3c9273126432b4671880626b223ad1091dd2430c7928dcd211a390c0c484691f5e03b42558d1b1a3242bc7d38dd108ea415c75184fb0b9e425449c8f7f0ce23eea857cdcd211a390c215912b215e3dfa895d1091dd237348468e4321863c940c484691f5e12ac84a8ea309024c0a88ec4ab26e1117628591e880a714b4029845ca213069c29190b714f63732873c4d1205d438e0719182a187065c8618dcca1ab135c06d93bea18712ac2bb858b25b211a4076847f02b6145427d80892167151c43f50af9f4e031ca218fbaa1570064873507d8dea0e3a11ad42b046941c600c8021010940de1f883fd03f90b7e16f83712285406e724805f1bf11eee01d910908690b8e0ad80ed08fe022427d82e304921eec313861720fa158c16492eb0a06450481b81cd0a8d1eee1f883fd0f75400625d81929a6b056c25b94592456065c9868019081607dc0438d2b87de0bd268ec41503fd34362bb819d0b1533de06b947899cb033c845419383263902669d053034e283c99192f28b8f171c2264cc5855a257265dc08101e532de14e926c995f14949064c978a5a0e5264ac1cb2455322e09592d3254d31ce39d942298d70c748f1825a98d303bc5804c678c7217322c9c5550b2513ae8c391b709d52e6681683fd01892e560239151010d068e0d18e4096ab136c85941358a0e04d40814b51809a47c256ec19f0aee12e44fa80e50b1e48bc9e24aab8972034c5aa44f9891e13e23c1c7890f661e0a554c039222d227e1f786fe8a4f149c02b80c715b2435462045278a4e227c02b80c7098a4944408906d15522aaa44fc057018e0c341898c9f195a326444f8c9d0e0a2b740c7926919292b7602b8643109e1ecc4d88003006e309c1438c9506fa058464b489f835a227a56cc05504de))) (q (q (ReplayFast.packedGroup 6 0x1a7436c413187ce04c45568af515ee0d9439c86da8cfb00ec44246679e32062476e4609891a163a29bc6ff16c91436367891c8a0b19bc2ff44a58be219d2249ca2f24610db61b286d8849b1fa41de83bf0ab21632098c1310b3a07043c7878d10461f4c29b867d06fd08ae06b88fa84470fcc1f886ea841721bc43488291036177433f850c823302047c5410396fe2ddc2168b78806714143f483bd075a0efc1b6830d0b1a496c08c85150ab2155c2a681f303d21044a2c81030416088c115824d09260d4425280330b9a4fba105c3ad28b210441de83bf0416124e43286670b6a124a105c417077a0efc2c686c1061a082c4fe915e8417082c1a884a120f618242e6491da36a124a282c7e907760ef41df93b7096e163a09ac135020614142ad44938d9a1b4c48e8cd11aa6124c54c8aa102c62a5439c8a9a95432b8c39c8ada95332a8439c8aa489272a64570816315450316246849f0cbd01ae03580c48067124c2468032894b129424f803286ff0f9c1bf46eb80c2030a207c40f0dd52a9e1b2824104b508262de8208953f122c24785b6923b24745698aa70b362a7a579c727087a16f40584ad38b3a167c57c4a13891a12742c547e986da284c3f4495184822542509ca1303de2d12509d1630d76284a517c491266d284e08b858c923b2c0457985a7154123ae2f8863690cb1b3c1fa86668fd3054c196424b87de0e22019c24b00651dd612480bf0ee9071602692fa821f1354772406f8ae211ac037401b9b721d4400d8ba5021e42cc058410fa11a38bc7bc801b2282462c7bd8455123901ee0ad88648037006c5d2807982b6466200dc275090601e45d2801b00921fa200dcba500f2284c76a908d1c5e10f403d8f7b00363a3c05981b7038e0cdc788401b9ef23d1c8468ba500361e0415485d5157e187c55d407b9ef22e9403c8a1325ae3b548468e2f00f602c421e8455038a3a3c80684e515a6043c96141c580f602c45d280791ef2115467681c5018607440e68f70838b10f4393831b0b7a1c74609407b80f233bc676847f26563b5413e826900f64a0c747407ba11a38bc23f843d174a056c51790ab229a3c444dd922b032e07240e2947280f310f48468ba500ce018c030807900f63a3c77085470a061a3c47580b11c76158a475cf47087a42345d288eb1ef24654393872505522b02770cf7b099638bc7a38039174a3b8405887271ea316f495a4ee18ac238ee31384fa91d701847478015211a38bc71d874711d61e0274dc15b00ce11b491a4e3b974a114c22a934b1ef528be5178ba5974a38bc06f8db8974b36e43a88f79174a035c0ed8e8e974b3de40588e3b1ef611545d24e3b9ef202c403380d502b63a3c47587811a02512c7a34ba581aa4784747491d9d1e47847bc406f8a7e143c03790b891d724742418f7b211a38ec71788eb1da924766dc801ba31610f42358cef19da423471d8e2f1daa006c8a68f1091d723ac8ca8f7891d7130c22a84b711d606247888577202a20449e348eb88aa130c80688eb1d1e450448e4459895a19b422c406f83aa01ba517c66d201524767ac843c81bb037426b90188413131451784e880df0824037814d23591eee15790d88f530aec69644e5898a1fc481d8ffd0ff6204c8cd92850b3a1392123c2251f6100ce123803289ef1bdc39244898ae22472100c5d50f7505e60bc81d7a3a61e020bcc0d102f24b1c2448dab1b8e17541008dc9240a0aac86690e482f303440bc8dc90402422c6e341798162130c068806d09b6481415584f71b8e107c0bc87a908a6143c21e856b03ae366a3d4c7a9294a36aa27bc0d1240a0aac2618fed1b5643cc3008461150d122626b80d1096a11cc27b420184021fdc4948489258e459c6d5448981621154a5294131b550806068820101624df4244420181a212bc5d241798f961fc442280d102f20804244d4a31b5508066e491d30f0202c4166937d1b8e12d480f817310ad05e624487850f9a1d24068808f084a01b40599205055606dc87282831b56003410090fd009a00cc0c3817902e2366a71dc15b0a46069c50785631f5a09d48aa421f8922475a10cc21f0006086250cc66d143137167a9837d1e0d1916102864513960a1a426c0411099341e21284d3094d06be0d78fba8ddb0d2419d827e816b371405a45198a7e13640a9851908d61bb49a38fd10ac214a430386df0d3201bc2bd939c816b02d47cf91511f36449c7c690df26fe38ea681d19b236e483a324c70b0c921c447ab4ab589560e56291839494f7073c0ea8260926724cc04d40b5956a3e5474d80b502ab134c95840b59d3629ec7708ab51f2a340c05a8d0702aa136c212846b0a46283c0a9855d0ac62e7435a853b257d055674d8a7b1dc22ad47ca8dc51ea203cc92a814f00ce11bc043815504ea51c40ef4f5194f63b840d391489d3729ec7708ab51f2a42f47c68dc5034e3e848a88f9b0982020474d917d229238ec74d8a7b1dc203cc92a814f00ce459423780871f1a09d47a885d50c8224a49114dc5a11a37128beca7b1dc206dc0df917ca31b48e4a62518580be46820ccc523033145f693d8f1ca2a3371453d8ee1008a11fc9dd932a956b11042ca8a7b1dc2054c6e280450293148c0d3814901fa151c55a514982a6283c628905303ee0efc1b4912d87e6106a53dca7b1f1a449e3a88dc48afb) (ReplayFast.packedGroup 6 0x34221b2c05706ca10d60638c1e87a70c4400f83d315b230d21e9c0571ba2007c8238311183d0d9663b852719b50c4684f801e844319cc00f40cd85864ec200fc01f019a036c00f89bf019903e639689fa803f03e461c810301f2088467f8c9b09a2007c1a180cd0d221dec1888cf525d61804307866903b23d744298cd519e217548d84311816a33fc1888cf106ca211432085cf0baa076466a43659ffa202c92990ad036e4c2c67e431180be33fc2688f5d0b9e46c486e42218cda033207cc0f9003e0d1406686950c1a183c33682211956309ca6381d91eba319464c94570869088606683450d2a1834336860f0c02007c11094c703b23d7418882ad19d213448794311856e1344334885320da22243ea8c6d22ce31da110c0cd0cda183c30a8601003e318462e82b709a219a41108853183e222436d8857186a459c6204221862241a40ed8c4081f303e41108c26862330d401c89c3237e1d844cb885905ae1cc42424221819a19b40818c6118ba0c3c1868921108a1ed416b8403080e30f40d689a107a503e607c8103019a19b4975834506860b241108cab195a326465184c927fa4c3c64f90210f563d7442288530b9e186c33588350c8d088608180cd0cda4bac268822119be34e469f93fd261e248469187ab108a1ed47ae885305ae173c33587310c8d088608183430d2203343bd866d09020d1416490030ed6265c16b822101c60a8c5c28b7d0e6e534c6754221a5d61a5c1a38ab315862b241518443095e2b14947854681f3007c02381d919c6193c1108211068a0d0c16486910d120ce4187830d0c36106c38c80f906ca2d645dc8bc317962f3c1ab86a706210d96187830d06ca0d7434e8bc117922f8c5ee83930d460a5a34ec35d061e0c3434e8bdb178e2efc12183970d7f1a9c635469d861e0c3439d8c730e4e0e5c5db436596ae2d6c6398b5c81f303e41678865056e327207cc3430d221dec187830d01f230345f48c0f17ee30145b783650d3a0c461cd8297848631aa07cc0f9052e198c601429784820c3c186829717ce2fd41ab86a7073631aa14bc69d154e1cb43d38873266903e6187830d16c62d9c5b58b6d073603e2110c01f03b2011c671864f0b9e0844066829720d2088465586bf28d23192110c221191e2484a42422188c6076c0524103855e0aec64d401f819a185c30f86290cda040c834830d0442134c226801f24220c44678841f10260a5c3e9481399fe326c26880b5019a1a54348881b19da13bc43088450f96159431e8d068623033430b861f0c5219b4081822109a6113402c827504aa309c113c2b709a24bfa110c0cd0c2e187c336810304ea0d141a182c9068e0c4c0398c39055e089c45288a304422aca113c255019a19b430b861f0c4e040c13a8c3910260d141a182c9068e01cc348877b055e095416a87b720da222432180e70622089c6308835134e26a44da48358e5a1cbc5eb431186220c3411c8b83170a00d439680991921040e1a2833904fe03b408147d3993633c40ed8c6e82070d1419c827f25d63d741a186910ef6095416487d30206204c41a85d5193221bc66f4835993e21bc6914813995621bc69c47d399aa33c467f85d502072c0c56386631609033608187d30c5203323e9c8e319f2040c12a8ca7056e134497f82d50002017c3db8c4f1a6241b4a63809919090336471810304aa1f4c65c8c4f011e33e41a2834300c20abc16a87b720da46ac6428043019a0b0c45289b48fa7238c9de8c4e8f1b204c946410391c6040a243c0d500f10f8e26188451016199442787b91ffa0adc242918701760b5c98a83e3296a169498e86e9110510d664c9167193d076602394208207040c627416d880e0b5a081c835123a05b46538343145e0d1416182af211a3214030878d0206121c25e84cd0196350c0db81d90fa505b641a891d145e0d141a18311061a02bc15b84d10592040c6a3816d19c201540238d27046e00fc2e78a430c823464698416d82da1d44693416d842210ac0b64103896e46544368d4b1a4e3384102900f0f5a1eac81d8853215a19ac6a184350a16120c28b864d0ca2040a21acd27061a10d410a8b730ca22f043978bba886b00fc21a407b81be01ea521d4c712ba3212517c8e3197201f46274077861a0c4c03b491d99f2238e02b863f0ce9232652382d2910b00dc4d8486f80be132c9804865861e0c34521830f061a0e5c1d08b60906b1a441a2834306721dec33a863f00ae33e46a582c3055e21945a78ce10532106c41a80b090cb0d141a182af261e0b0c5a78b5f204219443da8b5d0e620b4a41ac40716b1208e320888b2025206e05a86910d120d0c19c830f061a106c38c8ced0e0a143457547e99fea499a3eac099237e00ec66d44638c82211442790210ec6118c04c47d3906a33323c7d09f22751e3647d81a11a4d1ca60d48d088db70134a1045a9898216f427488e30b511afe64f8055193119fe2628cc48b5f31bc67a8cf9272233c2286cad707262b8a13bd4cd10e909363b0867d125209da0b6cd4719f233846938081219e0ab465341318b5e100409b87290d1e151a009c7ab040a200c009816d050d00ce12680330fd20eec1de83ad077e0e442c6925b0a9a07cc0f494590b1a145411686bf061a14342f286990dc22a7455b8a8b02c60dfc3ea88c902622bf457f8aaf06ca)) (q (ReplayFast.packedGroup 6 0xc24144460f8d760cb21f3c0cf015508fe3788a30822f045c94d41c187ce1ec40e0823f0fad16be12082cf04b1168e06c8b8b038e00840614013807a004a2d0c4c50576257400180010fd20a0a2c3c06708de021a1bfc6e706fd13be26a84ef094d02fe05f82c48a5f1284297915c8a4f0abc879450589ae4dda1f1c2b7108a213c49483e310161ee440a848505ae13b639b8a7e89a7173c8d744bd88f641fa254c2bb1a2e499a17fd431013101a6816806905fe4fb412f449b809a029a239c3f520b110d63839200824f0dbc35a812722a910ce2bd85b087a704bc0a143d18d6a4c620bdc17b070d0d9635a836f065d04e609c925c868f1aac10a929d04b50b2e27b8a3f0cb90a46001809c82b3034436b4103a066506c8544085810a019403185a0810b020c042826902b101ce0398103016e3102146c1ad152d08ae2e7867c8443132440640b7816e015c0818055003e501462741d989a220320d4c2050baa407442690170fee0e6c96e40b78c7e040c0398055003e1a54344830f061a02dc0ec94ad142a06a44c985ff0442175461e8bed29d22fea110c01f061e32fc66c8cb106fa062c0d58b3083b301540638103183d02de02a80c702060d141a182cb183e0394613801f016d06860ed8c8482fb0aec01c895c8207427c02a40738ea201cc02a801f00f501ce0b4805500e60c341898c4f020649a461881891859040e02a805700e649cc2e7893281af07c460440b785762b2a03dc0f108e213ea039d04700e631fc87b8c1e802703d410290d700261d143b387ad016e05ac143407380e601240278c1e80e701cc503909f183d01ce2208345068e035c9ab807304f601ea06bc441068a0d1c06b909f00e5035e7bf8c1e80ab30e4110810300aa11bc974405599ea035c66a81a119f209d40ec80550b9e33c422a807d196600fc21987f90ec642340be4103834233e402b863f2276035c66a8047003e1a541a28343059218346a481031339088661c849b034233e402b863f01ae335400f830f008e44ec6a4822104562a440818cc1178a0df400d827503b201542e7886b0b5d08ae24d80d719aa011c6a48cf5092a26d402c848b19fa068467c80d719aa09d402a8cf108aa108402b863f2276326c8d091e11982064c6374221834233e402b863f227624220d0cc3901da007c8054157a55a026206bc21101ae30e40d094c702ae46541514157987206840ab94c7044233fc9d087d2844330e40d094c701ae084490e415798720684a6380d70422055c67c41a199ea30e41108767045633c40d0828c84570a4431f82210ece33d461c828d003e1e3c115900a852308843b38cf51872015c67f8cf927420a368868c9a844344d464d8cf50fe630e40d08cf1051a33e426b906d237e0884637428da6fa015a110cc39003e26b20abd21d00ad035e0ab820501ae30e431f805719f212b450c8cf508420d141a18697068e12049d092cd19360b0408184bd2556135402f90ef21a22dec2d18cfc81af08840ab863f00ae33e461c80d7232a1f4a110c1570c7e015c67c84ed1871055e0ab822118de06ac2dc422199fe007c186803901321d844948641044208545c7422182ae084400f834506722afc4bc8b5304fe01d4a48415782ae33fc10886950d120d141a185ff19e21754040828c82af33fc10886950d12055c63782210bfe33c42ea829101a62aea148ccf10baa0d141a1828d85820a32110c4ed095e007c1a2834708e640cc9ab80d300e6134c279415784420a440ab85cf1eba30e20abc205193611cc2548039003e2cac4a68cfd196645345368cc102ae006a148c345068608841608cff04221a5434485ff19e21754146c10316fd09b600f9368844312ac67f801f044233c43a384531eb508862398f5b003f007c339801f044219bc6a34221803e427c1368291208e088461a828d1ba231fa110c01f044203641368291208e427c18683130842307c61a803907a630f420b94dd07a20b749d8926906c90f4e630863f0d221a241c894650e32314461643d1861e0c34a6c4365983e30d46168c57290e30c2188c4dd03a628ea148c26d003e19cc110909f051a0a44620909f062211546274311818e18fc3488689061e504c6758c6d035228544c9871919b232fc65881ab0e0a0df40c58b32852334c46918cdf2976504a146c01f0442036431f909f011e1a54348830f061a109426d920505ce0b7431e828d07a20f3c2c39004851b18fc3488689061e0c3438c8b89187909b600f94ad15b2427c21a8c408443007c33982210622007c3488689061e0c34653826d190a45dc6a3828d05ba0bc414880b10576352c38c870506c90a3600f8221062209b464291771a8e0a3467080e1194e1a543448345068640cc2828d270baa0b2c15d8b7e84db0c446538221003e0aec1368ce1050b3eac852426da98209b4a3d8d4703b20a2c2e780b10c822114810828506fa05a46664221862208846274365979e2f041c98bc88623007c34a868906220f4c1b294ad0a0a0394a5689930352015c31f86910d120c3438c85270e5234bc65a8cdb0e0a4b8a293c0570a4e175461a452780ae18fc34486910e320c3461a8c3d18c230b4382831917dd0d9600f831107a6015c1b285270c82213c3b191bf183d149e18883d300ae007c187830d06ca175463b8d2f0072270c380870521fe) (q (ReplayFast.packedGroup 6 0x32a14bc215052d0c7e1ac831e87d7028c1e083c30c12447c37b83ea88ff1aac234c21518d50fae17c940d09de19d4329915905890f7e33a84f10c65028e49786ef0df20be40f880a30b1d0ec6903874d02810d3e02092208147028c32982a485a31a8c084834f240d051e0a3803285670f7c120835d2289084e6f08d3b1a6e095413a8f6b042604b402e81430ee61f1c15982d101750dde255890c8617101c3fa43078d524fcc2e285d910520c2a171c2ad05073314001800105063fd480942458bb619dc2ef4129881e20aa041c47f01da13ec234866d08fe03b427d815b0112206c0fe82f70fee0ddc00f8807213248d40418047054613f423c82e30c2e0914094887f0a8241da122c47f02b603b427d881b03fa02241bb88e08253056c04481fd03ee007ca3387f707620ef41e2887f0e561bfc30f862720ee17345d681290a7a1a6434d8835157a0fac1838b73170e2e4458a824506ce322a1f5c3ed07d62e12183ca85060e0d640a187730efa1f1c43982450db22e0a41acb431696198c5a3481b88fe03b427d815b011221fc09b847f01da13ec0ad80890c4e158c28192ab1375201e23c84fb069607f41fa887f100e140c409c6270ac5201e2a392ab0b6d1fde36991ee88f3125c24784f480a711940c38d8308f2014c6d046599f064c3a204c2990cb1014e6198c31095610246ce852d00a62b743fb8d9f1b46369421084c723d110268ad84091b2e148c62687010cda3694323c5d528ae191a3fbc8670a5a34142fb89d5216e15cc77444098812518c2558523253d1fa63828da6881319b46188c33081236749b581db1add10264338d050bfa10223e9c2af2159124e38b84928a5f0a64a4a4493a46214bc24947b983a607e228cc0390947131495a447988ca360c23c91c11b4e367401d84b7072a11ec6d1447988ca360c0c38da508f2366406391931b3911e62708c331862024c16691931b3a00ec04094b1197635bc6cf911708a6054c82985190a4607dc997855c88cb061c0828189006e119423c90511b42128c6cc809920da20443dc8da50cfe4d7c6b780811b391ee69d28da30cce369a251c4a30e021c5c4e18da48947128c6d280c70d3a3672383cc15182e1cec600469d8a3e5112251c41705261c1a23cc465031200dc0c78187009202c484f87511e5a107c78b8ccf199a120c23c84b70e2e4e947fd844d0b1e3cf49db8f350aca131c14c8c711e1511e63a88f2d02b63c5c79f809901021d843ac875d1cf624a47fe903b064e3c2c02382750b0e21d479a4049a13e11940c4818f094611e40248081006e1a7404c875d20761d8449494b102b61ee43938f3b064e019c6808f0e8f73056c04c906d10221d8449494b10f7219fc73c43278baa467419386468f73120c033918b1a021ee427484c520851ee62de91671e191a7601b8f451cfa131404c906d10224f1c2748f390b7a462c7a1404988f2062401b818f030e012228dc8dd237d01263a88f33013241b4408851b0092462c79786678b7a29fa28dc4bf256a16f479791410cfe39da024cf2b1e423324665804888f713047a84479831200dc0398187031e006c23c8f13013241b44088f1d0312041423284a30d3a39d426293c709d23c542de918b0ccd11e666180498962012423d84790872178c2f9851b20f61c3c2c7408582b6120c69a81ff07e6021234ec8fb0d391c3603c81cd839a4d62251c189031e061c251870d0ea23c7a386c187031e062425187170e1a1d443dc8cc70c7e015c25b858f1ff64eda3dcc189006e0a6404c91e71e0d1c360c48187031e128c34ec7511e25128e31f80570946006c386845308aa1f4c78a422b8a1608aa251c4a302b6120c34e8f2100ce34049708f048d3b1154925810b820a142c08583d10ac5128e20f863f00ae12dc38b93a509061c342c78455092e128c24e84a10aca1ee43e98ccb0d3a0a6478484c118e11f4e25b87170893163c24b844908991ee6668844d1e6d11960c48037030e1ee43e9846501b602646b789210eb1119625584651b3e11f498191371add1f4e07684ab02b611fc69a8cf7188e02240ff84fb07e64cb443f47b98fa612ac0c4818f030e01cc3dc80ed0fd2006c661815b08fe1454044946709fa13ec30b861f0b991fa606387511c563c7a3dccd9901e2031c3dc8d9c8faf3ff43e5800b230d1f4e3e984ab0312061c3eb848101da4a3c27a84fb092e19b433989fd1e8a3d0c78d8a3f05c61c7415b8acc8faf12ac0c48105030e30c48288c331b4a1c5c28a866d1ff618e432b47d383121f4a3eac49713f91f4e3e9936b19ee19b46d247d39ade39f424080ed0cda13ea3dcca4f092e29a238ad113029a347228ad3ef0e2a145438747b181e229a23c7d07b27ed112636986d108911d1606387808d3b12dc253869d21391ca67ff91868a57130c3008526886f42c49394023896215cc2ba90b1086e14ac01147138c022e72011c497094241ec30380230b99113625b87171ff64fbc2c78607092e319c011c02308991c3638b92bb28891c1e9f38b930cde0a4c9ca93970c764c7c99346dba8de047a34ec5730946125c2f0416782ce1f2a34bc3a113651a56091831504311a268c7904c8ccb127c24e86ff13f62d9439686b513e503e614d9155164e03e44f945018e1a1c4c5b2430b8f560abc33288030cd6140437488070616) (ReplayFast.packedGroup 6 0x2136264805f057643bc4c6816311f920d61f8905c8e9b100c98782af1191187e24f848d0cba187c06241078dce0dc434b842300620074083841b078a0efc1e1910b12fa007c3268501047233cc66e936118f50d2624f848d0c4e188c32d41078d2e10a40128495084a0d241f883f507e6032c41a860d12fa19543a6810704ea215431591f510992156316847d109b03cc465474d86860d34280869706e20d241fa83f1004a20d44be827f0e9a0a7a41ac6510c2e25dc4c4866312b51e8e02b8d268dcf1b9c4a787098ca224ea373c04912aa1b9c4a98739128d1b9e34b894f12aa18fc24f848d0c26186c1ba894b0cbe25242e286a50bae20a443d86e72286223c3d146e787220ebc49f86e70e11206e39d873d1499201e0128495205a07ac06547f5934a26a439689a28f870ffc82e47a3927a198c4ab433d867a40e23bec6cf0dde2d92391c1f107ad1b8e46888cf0e7622c2190c321132108c631182308d2f127c33793950cde012434b86cd0d9e1a8e53c8a6f0e66292234bc6e30cde127c24691010092108c39182951c7a1a8c34b82ef11951a5e53986f913de455434b47238cde25f2371c6e30846427c6e346e3859a01cc337849f091a440437185af0cba195c21187231b591dce84f8dac8b5f127c24685ae8e47012424e848d003a009413d87230df2188404385590b111c8e13d801d004a0bbc45b46f994e629bc39d89ee8db71b6c52446e38cde127c24686a30cae427c2e7803908460074017820514da2c5c6c546db94e61ce453746c5893a1822351c495091a0b340398429093e00ac835469594f21cd45374689935e1cdc4de45af885200ac24a906a8b0319b42a0c49526d114f626482e28a530adc92143799cb23f140ed8eb886cf1aec11b424795d2270448386770732091c4d54213893a00bc48383a50d1227da0c8d16113b504b64b3839312bd041e24f848d0be234f2024c6f90092033c08380df1b01012637c8049020e380c06a8d6a820f134408380b500920de437c86db0ee621d47fe880f278e37a406f8e5e820f01241bc86f90db6109407280eb01b2397c72c856903ea380a024c3790df21b6c21286a3015e012407585692571012635180b50092041c0c39094820f1a8c02480b5212a1b6c0838d4b1a9a1234214812d0a2a02c2096c1070db60074017818f0ef9041e02486a306f21274246900d10aa1154925404981261a8c05786f90db603cc0ad804901261a8c05786f90db603cc0128d0080931a8c36d8093015e1be407980b5003a0094371845302b6021c12a8049030e409a024c42503223bf404986a3015e1be436d80f3003a1b8c22980251fae0de40ad8087098a350469f803b093a00bc0838b650d361b74096818f00921c9c13292d920ed04b646b891506ce1b144388753028604ac0968f7c820f10940c88efd01261a8c05786f90db603cc7eb80b506f213147b6801d0dc6114c012815b010e09f48df875d207641943ac8ffd0ec2265c20e8683065e14a446b88ff021a0d64083919d0cfa16bc1094529893e123424a818f00921604393421791b623e4084895e8323024c35180af0df21b6c079842506f23db400e86e308a600940ad808704aa46fc3b087990eb2350469f803b0d2a14f42948b65042e1be424e8495084a061c0f181911e762bb47ed85410b65085e00e802f023a0c5410b4541884a350469f86f9093a12540c381e303223cec5768fdb0a8216dc39190768a7b0074017896b0a7a158a34ac01d005e142c21686948dc7109436d8fd706f24784351c3790076109435186e3295e3ae2371c379007602648368811084a1b6c1bc86f901aa15a494646a38df21b6c75f80d51bd10de637c842306f23ac406a8dda86f31b6c2118fcb0f4639443518379016a10947e284bf0df20094057805f01e6404c3b3906d23561b8c77b47a388461e8c37c46a388461be43518e510f47037c6ed46a388463d9c1bc80b5084a3f1437c91bf1bb61d6406a8ffd0d450de621186f901d6376a0a6c14d06f11df658b8f028b5f12742d7474d82b6120c91a46f98e9a1df46b586f929a91df600e8f288ee7109472c908d1bc51be636d8423084a1be43be474d8db6108c212874d0ee61df62b48dda8ee71d343b9849d091a108c2128ddb1bc6405440892488ee71d3436d8de88e9b535437cc01d004a441a36dc48d092a223404180e71ad6020c36d80db01e202d4212803b1bc644dc6c046db8106108c6ed46a390ea3ac2343c03b23bd19de48389c1073a27da329c2bb24ad17e60c790748bbf12c428f92908bb71a1c5c645d9832a072c90a45af896e1c2c2c743138b12046c2c74101862604042fc444b802a006429d8509092e112a2afc18f1de1156e366855a8a7b048c36d9154844f089c15b8001205113c66ad80c71b690d1e20f880c866b1bbc8394321934a1cec4d1413d86b21aac10a8321068e1f0c19a875302790b961ac81090d4e0e9417244ef8792091a247c35d0b8a090c10a86ab063a1ef43e0883d10521e8c30285d90b5e132433593f10c8511ce28f858c8147028c277847307820f0c247905489df13bc2af83ea89df0be405183c1078607ac29e841509e213bc4fe80f289df0fd4367801f25ea13ba29ec29d09fb039c33a44f181be028c17c81f307ea0f0c20a86cf003e42641e08d010b1e194c15144efa2ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e405f861b093e123432f8697093a108c0128247075e1bfc051940d23760b140c988a481f318fc24f848d0846125407c8657048a188416991f50f450b4e24f848d01f2195c2f68245017e1b3432e869708522d9412383c127dd091e1ba849f093a223c44f841a848b03e40b3c6db009103e64be80bf0d2e108c1e180f906ea450c4038193133d03e634b80bf07860cf405482550caa10a4212860d0c5d02fe05f89ef017e03e44f98049048a19440b340f981f209141c880bf015218fc02484250d9a091c00f86510c9e189430989f713ce275c4f582430b8a0b4c35285d7135620cc1da83c70cca20f43e889c1120e4b441bf8443124604c44ef42d386ae1a9c2344247817e27ba122c0bf12cd03e605f80f912cd05ee018801d220503e634b80f902f60a7a117c36d13e505ee108863f017e05ec11789e7048a20e440f82470d6a0f447d48105028a276a123c247017e0b4a123c0bf0c3d05ee0548255020e03e434b829e81f302fc4f780bf01521a5c02480f9048e26aa07cc64f13ce19444fb829b0846125410a8f5301f20e6c1d282c51382241ca0780a102f601aa123c0bf0ca20a6c8aa82d2830b1a5c05482550846061205fc0a904aa108c05f8697030b091c6dd40bf830a012405f8405880a2a0c39b8a50880b1cf43988a54817f061402480bf069329cc13fc73d149102fe38d80a90092101c16781850806095434b84230492184c30d80c504fe1cf44d288d114ce297488f848f0d0626e41b782471b8e0a641e380bf11860cba13fc18514a202a40c282490c36184c0248405059e0d7434b863f00620074012802f133243a45228a41223e1b2412186a50b8a1b8437d85d7138a20cc184883d0f8e1d5c9688533145602fc2a9892b02562392124c38b009106160548185049209541234249884631046218500830b02a412a86970092108c13f81851b8e091e00e80251041061634b8049093e123421484230056125420386e6820f00c400e85f1046d02a634b80490152091c08381850d9a1b7c35784230992189c1a4824904fe2d9437782c194f21cdc524427f99e2101c6844249849218fc211850105320d0c3d1827f27420b02264c9470e6e480c4ab4185848e02a490184c9020e091c054863f009212742468429005612542128185003e3f9432d895314ca18a45048649084610943698d25088628d232dc3610e6a297c535869f0b8a20942eb4185893e123432d818514dd132608382470092193434a8247015218fc21184270d9e0ffc37791f70992116a083c10712ce041c123861f8ca227ba264d3a70f45091e08380490992091c30f826282cf059c4fb461f80921324123861f0dc60614540873114f91b8e34b80a90f86132608380490dc6250a054c107009202a44a184c90dc7255439e8946899302a44a780a90e110c864a9873f128d061639d87351506194453c40a9820e012405481851322132412383208993012426489a90d9e140436ac3431001132639a899f0c4e268a0c2c0a9020e1a5c024842309921b540c286cd0a020abc67846d58d2e108c01284950d9e19dc28080cb19e20ab464f41858daa06144f746d58daa1cd4537865113011b5653c8651131119de20088008993041c024824705a60e2e1c5841d94fa1cfc528438b90360122169c04904c727dc109c9f302cf1ce44f140a9820e1a5c024842302ce098c05482470642084c0c94247893e123431386230cad084e0128495019e40b207cc423004a12544fb8991032640b40508677042603e44d5419385760abc74840a980921a5c083816704c6123405487e3209a064c376418593f6185c33189ea8153059c0248697020e098c246801d030a091c05481e30159091e34b8049093e123421484230056125432882d30e9a091a169c4231ef2108c4cf82ad1196033c74e41859f6212742118025092a00bc0c280cb05a619441c58f791d3a3c7c156898d123e058c47e80a111490e2e017849d030a091c21184071e260df44e442d38846256c4b1812d1ef20ab474e4263853e0d244b389810e7e25c20b3c1070d2e012424f849d091a108c21285f104ea09cc169838b02ce19b432b87e3209a1b8c4f783f91b8e101c8638f851c623a4476b84c928bd059e2f882730716098c13a8049093e12742468025092a00bc20e86570c4e059c065817b10a20e1a20ec30f093e1234214802b092a1f8c1a6906a8717127c2468031003a0a6c056936704720e2c36a42d384e617c40838697009200c400e82d3083a0a6c11c86bb1f7a0cb220ec2d3083a27bc24f848d04ea10a4211802b092a371c3a6c40719e21b9e679906a8dc7009424a9308883b09cc1318275003e19b4328841d01e6228220ec423004a12540658c4312810b4e139826304ea17c424f848d08464d9c32b801f0cda189c6e38167004a125406584232242250433b840719e5059e07986e2820f1a5c24f849d091a108c21386e706e2041c30f81670836450c1a6834307ea0fbc40386ff08b6195c336862905a609d49b3822501e6371c46888ad073622a2169c48d004a0a7c3768e4103de48d20b3c6e7020e187c2018697093a108c20e802f084a0a641e083af03061d347a48f5f1e0e20d415784c905a6263447e81670f691d3601786e7020e187c1d7849d0782060c34b8423084a1d347c28f13040a20d442688071d21) (ReplayFast.packedGroup 6 0x49a0a2c0a50d5e049c06285cf014202a40248423028a1a4466d8719079a2e9a0a2c6af0d9a10a421184270e1e2d9419a86f50d1208547a98393138a1cdc4e940a5818a028402480a513720d54355835112aa0854539861314ce090c2e285dd10761d543d3831d080e0962052c0a10092051413f80490152108c0528705018a049c117895f06ce22a2117c423042a06b47a941458142012439e8a490142012439e8627128d031605080a9009205142148423018a1c84114ca410e7e296a062c429084e1b341238a410e6e29640628a5e828b0284024814514ba1cf45204145824e02140548049048e1be40a2821393020d9c4674145809202a40508247024e1cec1d68984814302a424e848d0852108c0a280a10bfe1adc35e85888143051404280a9009210a421389e7076a007c10989f713c602844a1862713e61ccc4fd86cf0e1e259c1768801147e19d4154933f0dd9028604289e7042627dc21183b5003e05140938429084e02841e683570e1e2e9c66e40a1810a049c10989f70b0a276c35489e3028a08a44d58215014208bc4f940a188460514042821313ee049c4f18229135608547a980a90d5e1c6437a89c1025a108c00e82a71b8a02848c04229810a02a402486bb22aa1c644f986ef0e6627ea109c0850092084c04280a908460ed405280490e0a051409382290c4e250a114c1ad08463d4c8aa8215135505161da8127045205141c8808513ce0d5c4d586ab075e08d44f94357878e259a0a2c085009205144fb835704250ebe4f38211006200744d58237264a185c3e089eb105217142ee4357828a0ed4114849d091a00c400e85890d663ea41d741458452049c042858513c6276c0a289ee845f082c9034145810a279c3548211015201240a289f30e6627ec10586ef240e1c6435d89aa828b279c3548211006200743138613046e27ac1e885c5020a177440e8144845302140548049045208bc35b871913c61bbc4fd873313de186c4f9422f810a27bc04289f70092186c10942298422049c042839107620f341e3822913ee26ac4a186a706ae0c744f48869076a08d411743b5810a27ba1d8c08512cd08d6018801d0c36189c11a43af8c4e08da1d6c049010a1be405488d106cf028451942478852108c12342d385a6186c53942d380620074169823706a3189c53942d384220f1c11283d11206255408288ef06ba29cc3098a67027e1de490b42478d6217fa093c085120e012409389150e7e242a093c085120e1b1405480490852109c366890b0e6e244448c80c5803e1c3c19a4085824e012404282d3048e03145248a790b0a1cbc53940c5810a079424e849505a6091c2db81ef018a049c21181a707a2292449888e9143e26cc53c810d0b3e3bca169c127010a07bc0f280490db6069c2c28a37126223a45378a1f136604ac1ad810d0761091e2468495010a079406280a9093a0cd4a0685b302c7152c2c44085824e232c04280c5024e02a4024849d0846007401781eb03e6431c08f811d228e0c3442f8a491222272449881631e62331c78f8b650e0a29cc3778fa914f21ccc5374085818a049c054849d091a1b1451b858b0d721c6437086ef0dea02140f581f30383292448889b314f2272449888e90732058c095859f0381021624e86c5018a02a4246858b0d721c6437a812708461a443458a37003a021448889b313920e646e340c5824e03144be42458062007435b8366830b11f4595417b891a007405382ef0159052e21484270e1d049e054848d092a05ec312812705e2052c27a86748297052c09382f1015213f20a5c127015205ec17882a50062186c00e86271175049e0bd86270c361894366801f006200743308245024e091c209814b12762e9c0c2424782f61b34122837508460b4a122c01f091a10a445081f10a2905ee00f817b048a01242148427130225c4399873913122614367870e848b05ec0248245100e0fc44c0824712e109160bd824505f22282123c7330e7226244008984848b0cf49c1817b0846091a0bdc0a9003a0bc4062817b054a039c794417b85e202a433a40f98dde1efa062c3c1093a0f0c30440bf974e24ea054c69701520b14054817b048a1a5c0248423076902a6054817b048a02fc0248429084e03e41d780c50bda14d41f540f986a202a40bd824501f202fc02483ad07d70fac22d8a550e5a294222dc7330e722a0a1f5ca7d15021cbc52643ad900e12740158025281a46ec1f5872286a302a40bd824501f2007c05f86970092127c24e848d084e0eec1d683bd018a11a4247880705860d4422d86ff20aa5032247c423058a0ed60c989a513461ce44cc40a982f6091405f86970092108c05483690836450c1fa880703261fd2054c0bf02f603e400f80a9076a11a624f849d084e0d341fa83ef0dfe116a1dac3b501f202a43278697017e0cf421182c9048d0ed634b80bf067a11a20c2c4231b5902a60548255020e03e421484250d2e02fc19e860d02f609143368185009218cc22983b508d350fc40343b58846109416281931336262c4d289a3042a1ce47af8f611d06017c275417b81f2007c05f80a904aa1274246842300561254328864d02f64c8c5d38cdd0c910db64a28814848b03e400f80bf0d2e108c3668375048a194428082d3a286201c123c19312b5091607c86cd003e091436e8b64848b)) (q (ReplayFast.packedGroup 6 0x4ee08d88d08263231445a842d117102a60548a1682371274246858f014a04ec09889ef0c36279c0428163023605ea0b1c0a50276058c4d5417b93b610b431289d682c7029409d813113de186c4f386a5024a27ec30989eb093a12342c481ad032e15647f588df0c4e27041ac894307360a5a09dc131024a12742138495084a04ec1a5834307ea0fcc1f7820b082229544e989370b6e1ad42a389bd147a0e6c6e6413b827604c41ba841b093a12340d6858e827704ec0d5817a8277049409d8a79010a0b3405b8417082604c41ba86cd0ef61cac341821504ce25cc0b1823506ea12742468031003a009416d82a704a618441098236846b127c2468031004a197432b82db0c22094a10ac49d092a073e0e7933884270c4c19641638262049424e849513121b140f281630a9616cca064163893a12342c4413b810a0b3405b841302620dd4366849d091a00c4012802f05ce0bdc10a86c503ca184c129835302c604ea098c04902621ce405289e3009204c439c8031003a009401783eb0db643a405189708263049405289f315020fd409883690426106c1de86c4842702944f9804904261b6a098c9b7014a27cc09883a5047104c605289f3136e04c411a88ed063e042411cc91503e2233a11ac0a513e6085624e848d143904c605289f3024a2a041fa849d005e1ef43e8813111da07a40f7893502fe24541bf8a1b139904c60928a81084a0854095812f126a04c451a4215814a27cc4db88cf03e20b9448a412580921c6c09283ea84270be4467420b893e12741a683ef0a6d0496024812514e61cbc52441258c4a186c0928a5d0e36021424e801d004a12542128a0d085a289430986270ab2152c5288a67010e28e42d8859b0886377a092c61b00921cbc520862500921cbc38d86c7093a00740128495084a04945008a170ab2152c4728627145616c43098947010e04bc52283630886090c9688c451bbe210c38f87ce824b01243978085085a2802052c0490806049438d80a4824b01241c58049024a186c1a4412580920d240928a830c26299c52e80850852109c313862512aa28342168a250d6614d44e782430d920f74184855911de0d7c2a58a39025e27641e9411b8d66046a092c0490852109439e82130492082c485840506923f9c88f861b148a1a0c37d8a410c4e27144a3839706ba090c3128a01024a11fc4d7811b86de046c1968235065d082e1248215041508be5088a5f085a289a10ac0490e7a10942028349133204c4515862700920d244a3835d04820b3c309861b0c4a29145208a0108864b3c42187a704b9082e12480490e7a0d244cc892b0c4e251c16780490692101421484270c2618945228a010d9204942ac86b311ca14d409589c506120aca0c1c975085a25aa0a2c92d085a24920a1c7770285049604280490692285c30d80a9885a2902050ca59085a287a042c0a1030e021436240a5880a27ec4fb872f13c502160928215028a029436680a1030e02140548049093a1234214842300620074213802f0d5e082c5b2870f0dea060c11780ad014e08c4313861b05e64a5a118c2c113dd082e00f82c1041508be11784651c7a062c70a422f9dc63b1c0c68e06824b085405280a1030e00740178124842b085405286b5061a1b340508187093a123421484270e1e3ea42c54125a65204920a2c215014a02840c3849d091a108c00e86af0efa0c3400f89ff196a162c2ac8144842b0284109c1870d8905164d9810911d103160a29066814b021402480a504c601241c580a5814a0312093c6cf0dde007c5b240a5824e012404280a1041602944fd873313c5082e00f89ee814b1bbc3678187093a12340524127809210a439f8127028a292436786ef003e0f6a093c0a1030e284a062c0a1010a01244f98187093a12340a28a4d0d9e1bbc10a801f014b2d9435c858a814302a4024849d085200c400e8427024e028405280c504260e2c2c281450d9e1bbc1058a4d042a007c3878b650f7e091411c826f045d082e024812701420294062838b028a1bbc3678585042210a421383610e7e292450b801f0d421c3c3df822904161b62117d20b0549084e0548049018a049c05082130715031601880a504620074062822f024e186c1238236818b08bc05080a90092031419a82c0818b08c405282110142049c018801d04fe031411b82d30c2229844d9894f04860d541d086be84ff08bc24e848d06260f42118c22f024e08c4123c1a707a108c602486270142091c0528127018a09fc16940c5806200741188238814b049c05280c522aa06cc1b240c5814a028409380a90092031439d841d042701241e5831c818b029405081270152012410980c5063b1aec4c1814484270f1c4c040c5809202a404286f90426049a052c0a1009202941c580a50142012406282599492085639f8a6e818b012405080a5024e05143678585018a02a42148427003e1c3c12c873f136e0c7410a832113020bb40d582a8863b051424684231ea60e4c4e691db1fd5096600f8049028a1b3c3778b650d36480c4d78a4d133209644a38215059e254212cc0a904b2480c4cc8423004a200451f81dd0ce6064a12cc97105da19d20a2c14514aa1cd452641458e7e1cdc54040a5814202a402480a5028a08bc19a82470c4e251c39b8956848f02a4117833501420b04024422f835a) (ReplayFast.packedGroup 6 0x189c4a380a91482156413f858511ca26bc4858109027902860128495105d00ae2c08025804a028401580c5009102de18786f5016d00ae01581f1014d046e108811d264602fa056d03d086100ae01280a70056123400e80ad01ca0284509855500921a8c314861d024900ae509811b005504b61a0834d083500ae0508025014e127c24e848d085200c400e802b092a00bc58b85550a9216c409681eb146e059c02486a3003e18a430e82f9046e32ec328906b017e339a096c0a105810316118862501890496328861507bd02de36686af16c9028605080b712f9047621484230e4102de05086cf0dde04ec01280a7093a123400f86290c3a0ccc9d780bf023a2c9c2c581f1016e048e0968962816f061c2128f550162082c0d58e208143028436786ef027600940538031003a02dc314861d05e608dc150811d8d9e041e00f814a816f028401280b7066a0f342aa8a12816f234c11440a18d9e127c24684290056125405082cd016e41aa050c025014e028403f81070d9e16ba083c63f020d028601280a1090618fc199810780ae313a050c025093a12540508551147e19dc2d940a18c7e1b3c377813b003a00bc09180a10692195402b8cb912d6257c08688da81431b3c31f849f091a10a401584950142015c83540a18d9e1bbc09d80a1017e1944017801d0246127c214802b092a444438b8339068602dc65c80490162106c18c84071355028636786ef0276041c31f849f091a10a40158495014241aa08dc4830049028602b8ce0804b064405186af0d9a046c5b286f5084a0bbc01280a10ad2029c092833f023a08c40f581670a96284a08ec2ef084a0cfc2b480a10146029c313861b0c2604740f581670a960514117859f0151047608e81f90aa6059a08ec0a703ce0b6c08e88e514562714522894714aa0d8c365812f07a60c241f4824313b1047621285bd023a1cdc51e831f14d5049605182ef014e127424a84330b6e152c0f582310c360492012c0a3003a00940ad80870c4e029c35786cd02362d9437a86e1014209d4024823103d64c8c0e0411b85de029c21280b702360354166801f068a0d0c16482af133d064605180a50d5e1b543be40a18146029435782ef014e0074012842503e207b402480a10c46186c043823102361df2050c049014e078c0f681f10146029435782ef093a00740128495084a0284043811b0efa16dc19f81670a96049605481250321028602480a30d5e0bbc24e84950c4e08c43be834323ee16cc2a580a0814b029424e80a703e2182219fcde508aa377a092c737045d028e05182c1014e07cc3fb8561024a028c02486a3061b029c24e8429084e1254212801f05f21c3c0f585b70a8e0cfc1a5841a85830314024416782ce2954160893682cf059c495859b124d059e2cf85a7145504960518124823713fc62740a38146046c0b342e79bc211546f342d1a0ee18da0c1c7f3233904ee21484270619046e08d80a305de04ec19980a0827702dc16683430672028c024813b08360f0c4be411b81461b3c053811b0dde0d241738339068602dc166818313660d6c1a889ef083607cc1e2839111d20b4448843518146100c114c13b0091060e0518a6e8237059c051c2290306007c1a480a70146046c4c241838452046c05380a3130a029c11480a3003e0bbc1998182864350b48ce4229803e08a41a480a4845308a4177801f13ce10b419089da8453007c177804907161df419986b7045210b450b873f14450d2635b877c86430ccc05242f7803e0d22177ca05003e0bbc19082f706930d4405242f785de275c50082f714110c864eb8a0114221cdc02442ef814e0c8417781f3140a007c3be86b90d5e158a177c2ef064228045088a0500921ccc50483750c260d241e189688693280c508914306910bbe17780a68693198c4ca432182362832177c2ef12d10c7e2218ddc861b0c3435d869885ef1cfc024425993ce1cdc52f40a7814e0122093c37d1e2d029e053812711620bdc460413b84b227ba093c13b0d5e049c4604313807626c2093c0a7116204ec39b88cb024e235217bc73f119d04c60408e4a823b277c2cd89fa814f0bdc09d8321023a123400e80a7093e10a4018802b004a125401790e902620d341a1906b054a2282098c2f7027604c445c86b9023a012420d833906ea1df4467873311a90bde18f813a823b0b3409d8085016e0d2435c877d11aa230424a88cb05ee0bc41668085016e04ec1a486b90efa012400e8321085200c4213802f0e66233c366861b0ab2152c330869908664c8c05f811d11220c4c454889502123b4a1a8c6af0ef90d2609888b886671ae43be4321827604c42c288b8826304ec4698130863f0f0c45041318a162354460808500921ccc46788cb0c3618940984313862616542cd82db11790c7622a8dbe8627167c44c42e78852109c18694b285cb02047e442e1855e0aec74a42db884e109409b854685a73e1c2ea8f98814b029408d89f6824b046c0928a828583167451e42358ae608d215ac03d14d90a5e25091e4844310841104179a13e05e213fc6c11f51099e2f2912e84c717d4199425d8956417a129c2e10ee90926073933c82371c0408d424784fa4ea2122c49709f1090601b82b484731334a1242358d1e528210ac03728c9084e2488e42841712fc844417b896e4d920b1c1692169))) (q (q (ReplayFast.packedGroup 6 0x137c136819f0aee12e49c3858f0c96009c8c743cb86ce00f450a83ca87bf211c27343d3809635b21e5c3ad06c635fa1e3c19f0aee12e482a8741274a072c385818107f6092c1e2c5b50a9a07e21e0c5bd1f110ef694a876a875b42341b3910f07790d9e01e819f217d08e62f78dc28353427c6c9403d807a08e40fa81a9009a27d45038e74835300f411c836703ea06a431f84e11cea02046728f128353423477390471b2e366c0d48d9c86cf00f411c8349a11a06ac6cc8b211b4908e611c804b075a0d240fa84b903562d4482380e51dce42342108367254a05e40cc836583160c64546929b06520da40ff4349a2d20d2484682390c7e00f42708364869306ac02f908d007a08e425c8421251a468440883491b810ef60e08dba875b0eb40d5908d047218fc01e84b9009613841de8e6719ca020476b43ad8356423411c84b900960eb41decee7208e2d446c48d8b035236121d6c05f035608e401e84b90096108494691a110223b741a4c8891342415211cd169047206ac846803d09722d446898dc2847300f4270823903ae006c1a483ad0232423401e83e71ae50eb6846803d1b86017c07a81ab211a00f42108717196e4e9414e8035075a3e247a782050e96516a1d6c05f1a2a3ff440783c0869300f40eb801b00960d2476f83ad07ce399a0ebcee703ad0eb601e804b1dbe006c9d2830f09ca3b7211cc3ad0471046608c8e98875b0eb40c5839103560f141e380e506fa0ef21e3c03d211a37049528d72878b062c2b580f5097e108482743c19b760dac90743ad83160e440d5908d007a0df41d680e5077b2a3c1c391fd20950eb602f84a91b5108e6025803d04710d2677a91d31dad08e68468d8723a6364a01ed169047200f431f908d059a13846ce8081221e35ba11cc4bf007a06ac84684b90096108427388110fe622244078ba10c864f442b287010b2241546c8850b249e375a01ec03d075a10ac1a481ab04720eb601e82cd09c20eb47988081138e39f21dac2af27450eb60d58d13007a42346ce82211b2d08e62dc90eb0caa11ca0b3c18b1f5d00f68b481ab007a01349898d13140e1e040b38eaf10ea3fd41d64167835600f4689804d140e423411c403da11a0b342708167007a02046ec435b83162a5a11cc9c71afd059e0b3908d059a00f41f38239067f0cfc6d6423987ce4a9484684210442066607a8db31b56062c11c403da11a00f41ad8d70807b059c07a908d0842017c43a89c70ece00f46d641678356012c0b3804d1a26281c0cc4167859a012c27083b502ce020477a4167876a423402584bf07ce0ef47678ecd02ce50ba1dec2211b150ed6846804b10f235b21d8c0cf207d0ebe0bc8d74807b00f48bf41b181be40fa0ccc8791cdd012e220819908a606c425c804b072a148c0a98b170aba03f490943339f7a12e45078c5107920e6a0ccc199009642344fa8a071ae6070419943a3a11a281c6bb419983320e8a1d6d42f1e610e8e21084bf0746443c025908d140e35bc6bb8add09ce4ffc6be43a3a11a12e40d883a31fd21d6c25f8421138e35fc9e188111112200c8e78642874706c40258d13196e029c25c8a0707370e541c5ca571202077a1bfc1bf1a050dae2de80b486cf35dc6b881a91ae90d966b980811b750d8e6bb94ab1ae10d762bd826c86b708846bb435988aa35da1a8c4dd06a10d5e3a88d6a82bb05743924355a6a638c21a8c57113c212dc1368235896e0c7411a4309861236b2070c0e125250d163d58344869345a47984345a61e0cca19fcddb1b8e36ec19cc20506150cd63988b0c866745a46dd432b807a525a18fd2ed21590c76388902e846b08d489e430f8e2e0a7465b81b5006a516a186c4b90e2e06d482a4309a13e3d2217fce7311f63c1a17cce8b11f63d9217bc5d527250bce00c91a485df505c27442db84e21d9a164d2ef05ad0b0649490f0803b00743c7423f803a08fa09cc01d02710a8600e85e0853f0074899427f803a1bc2136c01d094d096614c92b684632044117d06d0f560bfa116c2ab012908a600491a68443505c9e14217a14a272c32141f38f060d1a0e0c45503e906f62de816d13da13a208bc33122aa045c2908562833b0adca17874920421eac3b587cd0f6a214c8739187229615bc16b93150cd606f498e84071105064602f84a882cf205c9e3414b8f365322034c28f00d105163c18220827b0fd48fb413b8a9216d2092c4c70842048e157811d9c1e42b208dc267053d041e06a86ea818b1b041b5832e817f3e240408e96816f0c746de40a9879249ba053c19d0aee03ec8c79348814b1c742de8b9d14fe180472240a38aee4db2050cadf152e0e6456a408586d608b41954049806e119404e4031878e0f42017c3e30c8100ae369855a803b00740424025874610d200ec0a5004a007423e80a2803b00ac01280a7093a10a4018801d084e125436686af00920dd405080a9003e0be4313861b0e1e0c340f8841b005e16c41bb83f301ce07cc152823702ce085c08d8ed28153150401240a1892a09b43be4049804a125402482f726d10126024823101421b3408340a1805601240508335016e009438080a7046211f4313861b05de02a412c842f005e039c15280bf0246270c3c0402f803a00bc58b83d0817f00c400e8237054a02fc0918e20815300940158335009211f417782310c36) (ReplayFast.packedGroup 6 0x4c1e58453174632847348c9f08ca063c1ab8e9c8797004c13a8027097e4f4c01b84871cd10f1e232818f06ae006a1dac15b06460e8e0d6841103f10d96157809b0ec21d64836899710b21d243e5881105aa4c5416b93f30cd6468c53f92170e6e0d662cb840f0f39082ea588026812f009c009820b06b200dc04b87610eb241b44cb88591ffa20441b2910d1d222e8c229928c86cb004c25f8875251a29fc2298ba3032619ac16b87371d610d661058027002612fc76b9095212e39a42298ba28417082c0134357a8d60c8e13a80470906056c680923d00ca1054191814c8337053c0cd43558e2e10220fac299213903fe84f8d66804f1104009802709c203fc166807306aa07d4229907f213e0b1a0fad09f004e07d46aa435586aa009c84f83a3251a203c21082bf213e308c6b3816306b103fe07f802706ae0d541b283b51bea070471843b586aa0ed422a83ca876b009c25f84e7101e3ff43fd88751bf2004c13a8047004e12fc0ad84831a020bcc02c8b17088a37c4298924d0a162dd21b2c02706ca0e8e2708441058d0d960138d5510f235721abc4e10102004c0138355288235821aad49d002503fe1b28013004e12fc270844101fe4e3c1ab8d5524ca443207fc027002652742f884bf076a017c1d1804704ea07d422984551c62461c0ad876b06aa2e5417988591c9a2c5c9f993a507a203fa1dac0270026527425f8d551bf237d422a93c7058a2054157885927e619ac30082750be2056c2418bd11c063404318872f0e0619445e943a3804e35844e38d5c86ff0064944435590b20d543e98e5086bb18ec1ae436b8c7250da1b2c0132882023c31f8057004e0d941a88d6686cb009c00993d71aba52746b08d6b076a4f0a1acd43d1ab10d5e22985fb058d0d3e6fc91411c9909a625b85231a1a0e6a11ccf131dae3ed46dd41a981b246e2012c72509ee15d413640138352009401380130323427c6ad416781ea059a009c01303520094013826904720cfc0c88d54867f0b3403982be8473010422a80271ace52ac6b482391aaa1394218850b004e12dc6b591db0b7a0dfc6ac4239804e03643378d67047235aa009c01303520094013909f06ae3582009c0250352009c009909f1ac20b3403982bf015e0d9493985cf1ad60bfe2de8ff6802706a40128027002611dc84f8d60802700940d48027097e108484f8d611aaa25349aa805f1aae004c6ac41a983523a840d4845526b5088600c918e835306a41ac8220858306b428a4269a13e0092110c0250ee606a62d080250352088406c909f0cde0b340399353057e376c6eb82398b7a2bea110d09f26a635da0d4c025097e108411080d919a60b3403982bf213e08e41668073057e427c13481a91b16364493985bd21c109a61668073057e427c01c82691bae37ac9399355067d09a606c871d0b7a2c049d986cf02c6119211ccddb1bda36549aa82411b4d08861668073213e35dc6bf8c2b096249cc28f91bf0b9e17cc2f1876120f60b02012c025044208e413480271bea009c70f8455097e4f0c1a7880f0a161fec942853116ea3572134c025044208e40138e1f08aa12fc1a7850b1aba11541344221804a08e411080271ab6009c4e38df32282035471480271c5a11542de848315dd0886110802484d303540ad848300f2204c5784239897e009422a93d4804b00941348239004e1d446ae423985fe09a40129273074608e217fc75104d300946dd80251e9209a47c4914103223a42134cf49004e38c401c84bf013241b4408836b09d1009613492e104d20f1c01380251eca36b424183d305fe0f7e7da84b728e24ef41cd43d3897e1d648368ffd102221d42748e8322823d8c2de8f6685ff51fc04c402589c2108431f80251b5a120c7418d2122824ef400c8f631d9e2e2c12082fe878f09a41acc3590ea24d4c6da4359a32649cc3a893551b0a0cfe2e784651265009625f805f10ea0adc68d87670ed634b4a6b906d1112467c4cb84e90136190c37482d7262a1cbc352802484d30d6419f802718f631dc6b0815b078e035403c827d04d225040838d3503fa40dc0d6841a878f009c1e343cb804e12fc2208df9203621d415b876b1ffa34b44cb880f05ae13a439b8e50867f0d643a8833f004e0d5e9a98d68867f1d442588027183e308c8a9851f24e6355c2e785f30bc6190483d884b149e16243ee8187035a1c041ab833f1abd0f1ea698df886b3009c711875106b10b462e782d08747015423b84b10a3e10e401a92730bc617cc2e7802b20f6293c2c481870e0242121b2cdff220a359a1b1c4b70e2e06b47fd865686b3009c6ad43458b7a128a19fc407280d03861548abe809721dc8df403d897e0b8a013c0271d4606ac01384b901c20cfc02584e101ca3b9c41b803d0f4a11546e38d9d06ca362a19fd047004f009c22a833f078e42346dd433fa11a0f1c0138455187e0cfc02683a30356344c1e58dd8867f009c1e3845509c21e941b18dd9068a0d641f3833e868b21d41a2876686c70f1c01381ab09c21e9422a8c3f097e10841e58363254a28546eb8d0b1b390f2e25c83e310ea190c3b387011756467a1e3d2af004d0eb6445864286cf142c9264027a11a12e401e819f004e344c1b383ad0aee12fc50a83d30b16163c285870107be49347574027807a0f2c2bb84b9011a13842208a15078e)) (q (ReplayFast.packedGroup 6 0x130411840a18b7a3d2470f80a11d0103fe0d6844c814300ec251408ba3a6427c0458d650116028407f82cd00e6014484f820d04d21c742de820d1abe355c18c8c1902ba2faa050c08b059a01cc028819081170834166807300a2028411e808b213e379410680b1096e0b34039805104de1c741348e6d0632063c9d68e7b271228fc12d426f841a0b34039805104d2363c05894bd0bf1096e0cb857704b5022e95c84531ede3a1c6d880eb04f6022c8388ed1229a0f34785425b84ca2cba11ed09f1baa0286050823d213e076c6be423d80760834166807300a216f438e84a3213e09a460c872b122e1004a2c83bc84670b2c60c40a1859a01cc0288233059a01cc02880a10b7a130c28d8dac84673ab41428f6281431c74050420d896e1c5c0d6829302a34f942c7413585764294096d2ed0cd502860758b0d281a0c6c862407fa48e13a2028cf25014201440238275232a07bc009845b06f101d65948b8f07322e5a028c0a12212028413a8051034e448c050405182a21c5c38580a100a228fc106823300fe01d4107921b03e207ac09682f527f219ec1a58047092204d4a2a4233841a054438b80a1008e014451f85f111d618bc237820f067a28dc247860c841f10d4107873f0e6e306a107c43518161ccc603420d82a21c5c05083d104ea1b34050804702a217c40c082370c9600a4106911108b6137a0c0c2750906121a050c05101e6054438b80a10237069c5078153064a03ea050cd110be2054438887170e16014407980a103de004c6f18233146e04b455f864b0236083c388870b0d3241ec2f8818107b614ec1bf42338e2e1c9c05a85f1058a12fc139860f157e192c08d926b0e2e41343f1834d04b5083e235862d0da251720c0c7110e161b34315861906d641ec34c83db0a761424010844e814317c40a8871700a208cc1078a37025a486c32587110e2e1c2c25b80f3047a060426f84c904da160c0504181823611ac34c83db222214ec0c090b6841f08cc0a8871700a20b140798a3f08860f441078151147e014407984430d9a192c2f887170036141c08d8357209a49aa119c05101e62afa107c4bf161a2b2c30c8663160d07be7e58ea71cbd06060f7855c828f06540c04051851e05442f8826f0466471c107829b146e069c028814701f90a6e14785f10e2e12dc13791dd04660bf4a05860f034e14742c54259807e4882112cb3d0e662d020a8c5f1256e3bac12c829b096e195c31d8225232a449443385fd0a4a03cc1a0834d0d9a04b4196838902a1089695b829b1dd60cd405a84a71dd60cd405a82590e4e17c425b86570c7218ec25092b7058a0a6c24f84bd01e613f425f822507424e241c643358be212dc32b84f70c7218ec25092b71dd60a6c24f8259066a09d425e84c90a0e143444b80788a1b101c6048c0b0e5e3002283c501002613d2280cf851c6613fe0ed8e92866b0cd427ec12d280113e65858b0d0e5e2bea19ac0f3066913d67c384eb9c6a13960ed8e94894f129c1bc44c98162004c7d18e3f03b63a7a25fcab115ce0b3c56544bd88de011c13a921911d5129e0098e5f1d7e453c7e5449f891624e2249c539131d06ce9e581b28273006409c431d896e0c721b5c5e906d51136235844c85670b3c15941b38366124a011c46100451276268917487d30fa47e984cf1d650dfe1bf8508892b38fc0588e9f1f4610f401d84048923056c1ed8562891b056c246448f841a08da246ca7b03f9121e023870320c111fe1e8836f029e48f2239cf8f0b7a3e4209cc507027111a672a85bd1ca504e609c854688b7019c2369060807f00fc01d8d5681df2b940778c690e7e2c3a222ce1d08ca3b2a19acae7066a2c2a0a8c3a102a1110e5738b090e6a2c320a8c72716162c2439d8ae681f707dc89681fe80e3014404880fb00e205421e0c3c101690e86568850d072e0e8456744359832305439a8c00885f109c1c78429884e0cec1f7889b07b1109e1eb83d506d2226a212c5bd11e1108e20091f6883b01b488a417782ee001c05e44138a6216a2207cd9d055602546e344098b7a4eca202c34507e73cec8a68efc87e313142de8aed24c50fae44082d6823f047c514825505e50fa626084c51d690f3625b83cc87a7065c2bb826516590f360cb90f4878f3d3476d832b1e2d0ef66aa8d6f1ae235d4828820500724f721cecd55257235da1abc1f504b712dc0cb857704b6195a198c4b70729099625b83310d821c442c8425b8e221c2c5da918e845711940c68ec8841700dc93a41c1896e195c1158588807b0ef48094027879a4302009c013293a0704105803d004e35dc1328dd904b6371ca53835684b7004c01e820b1aee096c06c8c4105160afc6eb8ab906cb16f46ed425b841600f41328dd91aee009c0098211097e10846dd825b1b8e0d5c3b089290e92190c1b2839d2345096e105803d1b760e440138013042212fc11782af0f6e2044429866b289a0b5498a82d714fe180c12d87370f4247fa1abd1ab14a6362c3f78d9c84cb00f41058d7700264f5c105803d011e310401384bf1b760d446eb8ddb046316f411884e8807b427c01e41c18b42009a01ec01304ea00f40d39122812f09d40ad832305e6099201ec03d097a004a01ec0270026025c0e0803d00aa3b5c67983c6807b0d5c01e802687970bcc91541c183820d5e1058097004e) (q (ReplayFast.packedGroup 6 0x48c7cb8151032e28543f793e11cb63bfc1fd8125087a101c0c78b3507de106c1ba8225167505460a88e5b211a37920a8cf3d1f2e00ec092843d024f063404e87610e9250ba092cd451a860572091c10100d23f1c25b807f041a474c431843d1cb63cf49d693d71edd01a625b810100fe01a450a87ef024a130c7268e0d02460d9c8ed412580fe01a43f793e117164e1c083810100320494093803b26de05442298d20824b0fec9c3843d032e12dc76e818f16824e2459d870b0e6e092c59a4107896e218a034c10100fe01a4083819901aa42340924199887a359c06783050356368c1ad8d90824b10f470d837d00262b7c1048e54820f0f9c1068d6701aa004c1198e5480d3040403f8125087a01a4203812700763a843b0899705b20b5c12a82ab26de114c0a880d5020e2b9c0f4808880d310f431f8057033200ec034909f1e3205be0c6837d012a027415587610eb2041c3a48ff9036e05ba034c03b1b82368c62d80d9275a0df404a8db305560a3c0348301172e4cc49cc41999f12427c6eb4125820201fc38b8125024e054406a823109f10546261803b0026377c38993f4824f004c2618fc105d608bc03684db08a6214ca1a4125835a1c5c10684b7020201fc78c8dc101aa163c2b294711a6a465c76e4123838e285422a8e5522f2359a080c101024e054438e93870245040609381510e3a0404091c0b1080e0b34157825b06360682080c101083e12dc0938151099a1c741578123025a088c2b582991e1504060938151099a1c7403f8d29024a065c50a8b8b0fde4f847258ef107f62d040c780b1070607440808354824b049c0a884cd0e3a01fc0928e4b019e40fc0e8412582a23cb42b581270e3a01fc13980b1080e06340cc81251f7d09ce2b584cd0e3a074414c897b024507467b081cd855e04b20d0cc0b067a0b34157943f17c106660e88b41181607940f880b2824713340914139845e214a093c1510272049c0d08e34824f04e40a8807f0e3a3e1c0cc803b083e073409380b0839b33ec039815c833309cc25b8717035a06649e08f16833313340a2c56b23d904e60a8813900fe054410680b10e3a427c03984b710c605149eb819904f64eb46d0414581b201b442e920527b6106418d8144833305440cc4145981602c48258bfd041e0e4c1b78bf28273427c8e98d64826b035403c815b04fa073409a81fc824f3e3c266808f024e065c5c581c70fde4f8401681391db60fec0c7809d16722c943f68758824f3c5c093856b028909ee7b48f0b0ad60df40a2c18d028909ce26d84b7083e13340478ea10eb21f2c9e785651e2e09b49f0863b07120fdc20e41d18e560c6c0e885ea843703541194199a13e37520a8c5bd02a251dc18d82af17a9054603f81510436010425b819928ee1cac27b8a3f063608c40e886570bd6173c05b8424833316f438e807f01b23064a068a3f0636066418186230e0d08ce2368dca843701fc10d82711b75086e0a885bd0e3a01fc84f80d9041a474c6b080390466374c60c8917281a0c6c0cc93e10606173c6ce825504362d543c9423381b2427c7d3840f240908261c380b282a3054410482331b52423470f4233a13e474c6ad420982a21c7403f83b127ae357411882091ab908c606a82728413035458641998e5628fc18d81d1093e03220a8c5bd0e3a01fc0a88233041206646d480d504e630620ccc41f213e036461b8cd302c636140cc8d96841301fc104823104e3035413994768463006c25b871d0b7a306411889171b320df45fc42098e3a01fc1478208846701fc38e8151096e0c241198dbb0036035413882738e560c6c0e886ea84e309c476b87ef034e3c4c0c68b4084e329dc0c782411682065c7894233851e088e1658bb284130364586940d06360c020a8c63f00ae05441068cd702b905462de871d053212dc11941358446106a045c70d016501fe045807f026a05447cb8d4300a23dbc19c843c82a301fc09a81511cb602ac06f8de482a301fc09a8ebb03b63f1a09ac07f011604d438e820902a202c420382c505c2096e5f0940d1799082609a807f011606868468dbe826b01fc045871d099a082409a825b034109be8df902502d9096e170812c84331c7415b812d825a4c3a0d0c1a1194e014474341a18342076c71341a18342014209ac4cd0e3a01fc31f87a31d56014409a8f608413022c27a807f811618fc02b805100fe08248468151087a37046be82b704b636ca104c07f0b7a13048468151043208246ba840706da13a210cc07f211a022c6b9808b0c7e015c028807f211a080e07b8da882a306ac25d8717053a054207bc2bb063e429203fc63f00ae0144045807f01ee080c6ff8e29056e086421e825b82da09c43db4219991a18fc02b815c8407022c31f805700a201fc07b820325c23a22101c4c3056e080c8df851b0ec2265c0b682d715e61cf438b82c517bd080e0ed8f628223343c75040f79f123a5c0ed8e3681430c640c791bf0eba41943ac8ff91ffa1d843cc804101ea044408a80f7085a086415a8203118d01fe2de84c101420bbc03f423d8b7a1304177407f811612dc03f8df50e3a13042de84e9101e20242d58e130463306451f938880ff028404584c10b7a146403f8e9082bb06b438b84b727720d8a050c08b0c7e015c02884c10b7a02840ae8df303230adc9d184e882bb) (ReplayFast.packedGroup 6 0x3bc43238ed085030a8c1e740d781ae2cfa005d08d001509ae8a0918b00260de2043c2b7237e40ac3ac82551ffa021c02c91868017002c05a4253882a10441a9400b84a6002c00991412316396475c8265898a0b8a129d08d016a397c005914100fe3afa105c5d923960dec1aa415d9df239b48a78ef080174234005407f856e1344141400b803a46540ad801d0502019c23680b51a020f7c3fb800b1cc632447168e1102ba1c9c09a83191c060adc03f92451c3901fe236815b0fee05740338d0107be02441358577032e09947fd8ad5177a01fc12982228017056c3fb801d07be02d431f8f270416015c0ae813501321d843ac906d132e3ff440884c314fe0a6c7e78eb1230e002c15a429b9ffa0f7c9c682cf1aa23b0c2e082b7230e439c4168111262a017402d829a859f107c15a8e8d0e4e39c40c7841f06320f4c1208e7e856b3ff49ba90e684173c9c00e84b7016a3f846a58f731e0605743938135031e082c18c8ebf0eb21d748a68ffd20ca3d048c391db000e2a4a045d3e301aa022a14dc3e10e850a0600e863f0502015c0098d4102ba0a0400e80131a8218fc02b813506f10a0600e80b51fae3f2c6a68e5f1a96057409a914f1d7d09361709010803b007405a4225802638ca106c5732161081e368844e83bf0934750417386f60e9a00ec01d03be05cc6ed419b9f46063c777401da11a00720c9d403150d007615a8013044a077c0b9801d01aa081c7e2401d841a089400e82b503be05cc0cd80130982064c6fc8e150ad606fc1a04193808e0b3ca24845b04aa064c3db87b520da1eac7fe804901363b1c1408e688327064c16a419b841a089415a801d03be05cc2608e5103360a6c8d582e31cd10a6e00982cf008e1d844cb819305360b52167c2e31d5108360b981df041a035453a420d854a064c1064225859e507411282cfa11a0ad40ef81731d6239441678f66866b15ac104c1bf04110b3e01c867e856b077c0b98fca84c34a8c3ac8a5283bf077c6f781df01023b140ef82b5066a098213ec2cf1801098615a81df003a004c8468e651fba3ddc8df87591ffa11bc0ad82b71dda439c8a58255036e0f2c7a241df84c2077c0408d8084cf099c83d41df84c2077c25c82b5003a13040d5827d25ee1c9c20f8c5f18c606741f186430602369a13ec2b504c236dc62f802e84c342340efc1df010236040ef82b501020984023801304fa3ae2194c0131bf50c96023835684c33a34a258e0283bf0ad40ef836d1ad5077e0ef82b5003a098402380130982056ca24832500764f4c229832906ae0fca194c15b0fee05a404b426183be0ad400e826102b60c943938047002600ec04c875925460d5c79d426183be0ad400e84c104c10bce0cb922b03f219c4179426182b60c9413090c2864b011c00983571cb109860ad81970aee4b640b4804700764f4c22987f7044606dc0e4868704c20164043422382b6065c9159459081634ac17941df856a007404081df1976088a0efc35b03be06b41c884c102b60ca41518abf16522c645a481eb17360c941b18444864b0d7c0828c51027e108c3a9832517650dae59d8b370b362d02054cc510a4602a2194c1b7037e0dac52b84451675077e1548727157e2ea41b58b491202078c0f581df06522ca45cd839f171d0dae26081bf0b32434c787435b89820dac1ad8e2d06db00ec33f436b854606dca2c89171766167c5d44115822a1f6c1d443679e7e06fc267809924461d643a48ffd05022bb21b1c56b06810d6e2ea82ad25ce239a1abc2750b0d0d568118ef8869b423c8ce42b5856a37a21a5c823108a0024a1342b58102007484682b4866b0a1419a4341a1b60ab43b380ba867b004c72441d983b221d2103c047040d0bf617e87d68673098422d433580263f720b9c75102e637ba192c7eb23fd05ce8b48172863f4a84848858c85fb12142d290e6800b4ad44088005100505ce3a88d6b063e0bf400981731ba23db20b9c31f1b6e46fc3b0892902e6177a18fc2fd00264d8c6f14309854a2ea20a3c1c90702051a17ac2f51c150c06380938885fb1d446f442f5852a39b2177d4d31c4d0b661f482e2856b397c75f8295899e0b8a00ec01d016909ce0098f9128960a147a7401d9fc600748468dec803b3f8400e82b51bda0a5413942cb8596089c74442cba896089c75642b5856a00767f191691fc2004c2158751003a03cc23b8afb15e2170441687ff08ad00767f084b1011e5274939851f08ee00ac2f185f3087209cc26d9299150e112c2a18611088e130c16581ad1a9e0072165c2a9157e25ec0f691e8856b02047e7429b84aa116a14ac46f00ce3b0c0ad8d01044e3224726802f1c51089e1138255056e118c2e786310c025134429885b20da1db48244285808e09f613a845a84f739340408dfe84e7004c7ed402f8baa00ba12dc2b7289908ce3b08759132e21647fe82b709a2118c1139187090a21d487393150cd2090c968805b07da4462112c0d504470a8c55f420d858a2e02104d0e703b31db40ec41e98c860ab4a1489c28343008c9a784db195d06660098e3329063d2a0a8d35300d10496157822f1495048e14a8fbd0e2e4e549cb9313036a109c21494a88203136c036871d098216f440793a31c8a202415586010bd616b4228407f8c6218dc30386dd053e1a64385849e80d301fc08080691f8e))))) (q (q (q (ReplayFast.packedGroup 6 0xc8c1da81d507fa11a45ea827d16e101de03a802711f6004c6fd94d11c4901d60058027007611ec47d815b090601d4033918b1a020b2a03ac00b004e00ec23d8ea10eba40ec3b08929002623ec01880751d6a328c65283271d0a0ed40ea832280eb09940134031804e002c01880751c7a31d463b80131c92022c6fc83e310c101d601380130062056c03a8fa31a12019c8c5808b1a022bcc74e85191ea501d60ad8027002600c40058075008e34041ab8021162e0854777407580161c142038027002600c415480e100ea2e6c0f880851f6a066c5944031804e00c403b800b11f637dc3828407002637ec142808500e901de0ad801300ee38fc033918b1a022bcc1548ba880ef056c00584070e0a01dc03380851a0201d203bc00b0e0a101c262848302b601dc08280751a02016401e4075855203845d88b9b26464cc40f8807480ef002c0098469061100c647d800b00263a84836881106da0bec74f918b15e629fa013d08d004e38d40188edb00ee120c0d6815b1f0e23ec74a8f9919f6015475081df0eb20b4c7fe8ff91e9a0ed404b8d01036e119478b8059212500c60138077034a053c7c38e351f3251240188f4c80ef002c0138f9901621c1471a93e91f0d009e846802680633a843ae903b0ec21e640228747233a114c285811e804f009c01882e51d7900c6013807d001600c40d680770112056c04080d52282027c7788f2d1f8e522469a408980ee06b46538ca91d564fa438094450a1602241db8b3b04021cf47438b3508220c8a044d4450a1632a4653946b1fde0c8c7434077835a056c6288a0f0dfa01dc1df81490f723aac74385d503bd01f60988dfc8063002c0588407004e00c48c5807d010a022404080d501663bc479694891f8d022610a8e6c810b11b40ad87f702d2065c04f808880fb1ab46288a0f010a3ec427781808063002c0588705080e009c018807d04560c4c7558ef11e5a00dc0b7407d82b615dc0cb92d9013e01f42418104813f03548e4407d81623aec736818f167e2cd42ed813d0a8e0daa018c0b10292069c7da91411cf6063480440278062462c0138e5d1f923f7c03e8f01013e3cfc23293852271027e8c58fdf099e11b40ad91ab0ec21d644cb8ffd20820bca03ece5d0076462c7ef816106cd009e018918b001601f404f80271c96396c20f84cf015238642b582b7023902a60d680271c96321c642857728d64b6415690cf1c4e011c19c4027a316056c0d680a9004e0bbc77f8ef11d92133c0a24027804e035a054c46d02b61fdc0d6918b00ce15dc0b4946b25b207a438094452712122c2c980a9052a3f1a054c2d103bd027e0058031231602bc05884070e0a02a46428c871c96396c20f84cf01121a0470c408988da056c0cb809f01f6416c044409f8aee065c96c846d044607240f58b9b013e0ce415440d7864a0a0a03ec03100fa01de0d2807702b61ab4022846d162e3144291944701fa1fdc016870f043e188c30c85cc80fb0584022918b015e056c1ab838a80630a6c03e80d7021200c4729810d0e0251142858e531c96321c6428113036e07548cd83230ece060c71341138906511429081ad20aa122c2b8815b07464ce42d983b520ee152ca1d410d835a382c0ad82d903f206dc1d6919a81af00c403e800b021206b40f4870120aa511424580d705de02bc0ae40d782b6072c1059227235615243b0899705e500c603e800b0212056c0588113080e1c140548c85190e392c705841f0906041470c818b0062022406b810d03ca0b7c5859331056e298c5a6816b178904365cd848d0551035e59a837101f500c60c5859501ae04fc0f88585163a2e6c5ff8563021a00c45f2413f83162cd45898b3b03d628dc2df8b23165a20b40dc8317028504160ad81cb032e088c0fb40a9801602c438281e880fb04242ca815b020a01f40548b19175220c409f407d808a002c058840700fa0e546288a0f0916279435d87190dde10cc51d81d513f2083c5cd8f810a9e11fa084c14902123974780803702cf44dc7ea41098292002c130810902ce0b3c1468e191cb6394c2b584cf037e0ab486d876724a50a36232828c82cf02c43828166821309840a4815b056a0424167424782b6091c03c4109832a2a2455f8a9702122b541dd81fe85b30b641e18a3716322ca40848b8e85b32c7c5d88b3f02120eec5f842b584c2056c0cb81ff01f60dc403c42618292056c00582b504c21c1405881ad05c60bbc70c8e4b1cb60b6472942efa35611943b08b3b132e1cf453842e39dfe3bc477c8ec905b3107c8c2426182ce06b416780271c32396c0df856b099e0d02013c46516762cfc59483c3004e2cd421187371681059e058826103d2386472d81671ca5098677f8e0b04c23b2215ac00b02920ad4380870501620b64725853d1f7d0b660b482cf05c6065c2c6850b015e056c8d5924b0ec21d6422989971ffa0bcc0db919b05b10ad615a816903d20b8e6438e530906025c17742cf815e0bd477f42b58016052415a80b1059e157c72542cf8162002c203811302920ad4167818f1ca6017c01e42cf9c163be402f8687036e120c11142b5832e2cec15a8b3f0e7a1cbc59a8b4103d6245c9fc42b5832e0ad4058946b23ee2d0439b8b3503d60ecc9fc42b5832e101c59a81eb24364fe20a4c04502b6052214dce5d1f92453c7ea42839c16) (ReplayFast.packedGroup 6 0x485c1ac91a2808b001c84682c503b60b8404484b70be207bc04280b105321c5c9d2895927563aec012871d1709009e13a85f1090d001e846800b003e001c01380451c46022c8468c7518f2392c2208df9098a0ab4237930f0a4e04b489884a9227e1eb4810860104860fb402d825504ae1e5c3da92e90f8e1f2435682d709b21f944208e071c9a4b4411e94c923fd0116003800b003e022c013807f25c23a0a013c007211a086c0228027009637cc716918b00f9012e846821b004e11bc261804b055e4c3c29387ab0c02214c9748e03215a13646ff404b84364234013846f0986107c156930f0a4e04b46389189226240843008a7f0b321ed497482d709b21cdc73140279c4e37f426885270c0211bc97484d9004d0116022803b25c202643b0906d10b220440ed8e8d0986049427687e0808b001c10d92e11a65001e8468007012e001c005804b008a3c9c03c80130cb23d7a03cc007009645047df8fc7098e3f2c38e81d08097012c009807580fe3aa2025ceab1f7e012c7b040078062001a013ce271cb6021c72f4007804e423403a8079096e130c00393a5002637ec7128e5904323952003d08d0986001a03cc0131bf63894a688e5680eb009c8468dfd1c4e394c02f84cb0499009e013803181aa01e4005801f00e9009e84680270062004c970807f1d0900c601d809f00624e940f7903105c2076c096871d1d75027e74391371ed100c601d944b02ce3af2013c00b004e00c433a4027a11a02c401382e104de07ba04bc33d1c9501d60ad813509061fda003c329211a004c72c8e3f056e001c0de8e548063004c01d826900623a147b68f55056e01d2018c013013241b4408875d20ca1d843ef84b7090609a40188eb91d3e39ac53f84070632063c2de83ab1d6a1c040828517263639e2018c26902b6004c04c87591ffa12dc84682b70062439c00c81b72456101404b800704de125203cc15b0016007c0d68d3503fe104403c8483048e04dc43f409784d63f6a044c6750015011603080d5008a053c98840878e3a073201cc5f104ea056c24184871a020a6402c803d080e02c2013cf69229e3a1a005c00b232a009a005c039004e002c8c580688087343c04d4039804e465401c8027001601a40218087036245040098500810f009c021800b00d200e47c38f8f004e45041708e9500be132c0d88e350172426c3b34043804e002c03491410072010c0098f851d263d2c262908d096e4e94719801b0332114c08283951e2a028476c4043804e002c034914100723e1c7c78e95083e017c0218e3522821392021c0270086037c25d90011c8e068c1e3801a80ef00dc0c78ff08073009c8ca8027001601a401c908d274a450400980771bf63a7c042c407024901de00984b7211a4e94262807f1c92107c03b81cb23b6516403183fb0276088a03bcc8118fa38fc0ce8e1680eb101c08882d723b23bba003c2b7098a004c84680751c7e3924712804102da1edc3da89970ede1e547fe8815230e139c004800708a60e540828e091c2e0c64a40818b197901d615b84c529ae13a41ca8f2701321d844cb88590591018e0cb81cb28b207ec1b98385049500e6005802700d24e940588407211a450401c81251bf900e6005802700d24e940588407211a0adc2948fbf0222394a018caa908a6021a013c751211a009c01880391f1604640098f931c7200ec005918b068a3e7201cc03100c600e4013807528823a4203ace31098a004c7c2918b1f120f042748811101e41b47fe80992356000468a823880c700c401c8063008e009c0ad806586ae0892031c02700c623ec023815b06ae004c74940638076002c24182750c6a128c0ad8d0100b2008402383570026131402a8473192a2c5c78a8ed90eca11943b08f7d125206dc1da8861003500e601880631c623d2401c8027001601947489141017e08c438e82a31765019625180130782462c7c24063804e002c01880631c3e17540098e3323160bfc71b406391f6009c005803100c6512c74040638076128c00985bd04e6462c7a585d51fe6077c38281ad003500c601880270016018c023806500263f0c8c5846d08b63f345d18255098216f475784e9102a265c940406580c6011c0ad8031004e004c03283571cad019601888fb00c6011c0ad802700160d5c01d8013008e056c75b8d010042016425185bd1fb22c5c64a8efb1e721ca43b240638062009c00580651c9e3d940098fc32316018c7e640658062009c00588fb002601947008e57098a462c03b8e6080cb00c447d8027001600ec042918b00ca0be40318ec080cb462c262808900ca146c27480751ee901962de8f75035a46fc15b87610eb2265c7fe806481131e0420382b702210216009867f1d6d01961f590e6806300c40328027001602146fc834f228209c2042c4c5002639248c580771c9901d615b93a280cb009c00980310016056c0428065008e0d5c03a40658112462c10d80648113004c7548f5f228200e423d8fc0810b120c11340759d5203548a08fc104624e7a032ce831d5a018e01c847a806301d401880270016056c03180671a02462c47d80651be609ec2ea82fe80cb462c032807d898638a403bc5bd0321019626180650b7a13a440888890fe60c9a032cc89005d018e241815b00ea00c4013800b00ee340413a806500c618d40098c7f04a6)) (q (ReplayFast.packedGroup 6 0x41542858d931b6a1c040c580f506320df408a40418066008c03980411b4a35a401d80950556021415d8d7e80830cc415f8089009e4ed40204089857e042415f8331020e107c1de804f098a0414044900d00be0cac6ac4109975e356a083d0511ab2062c6ab41059aae35b48068d8c820336446d980fd8baa052a077c0c7257215f417340e18e8a357a06bc22d240903562b5837d03e502de33780b6807b19bc01e40b780d235aa020c013008102d695c8d5880834ae46b14033806601046cc8a151ae6131425c8c3b00e6004c6de806f1b824e2438080b51b860aec321884512523ff440588150ca619ac2cf8a7e816b30ec0208d99006601cc0378dc1142a35cc0cf8d13040602d2020c4e100e6008c0208033016e30ec0378dc101c215ac26080d5262636a40af80cf01fe35cc6e181bf066620146c3404181aa035c02040e18ad6130401980d5262636a401184e11fd202ac6c380811b8635cc06fc1bf100901066e084c1004600cc9898da90082037c17b8dc281bf00cc011830f20761e3206bc03301aa4c4c6d4802301be0354186803281ab006c01980d51fd2361c25c81ab093636a4794803501ad037ea098dc281af0c640c580f500664b7c9c58dc10f5a1d048328a9281ab00cc0d5801b02be12e461d8073019e004c6de80d518a2283c291839b0d76087c133858a81ab361c0c580131b7a00cc0678d73187601cc05a83f100de3702022c0cf270100ce0118d5d0076138401980811ae603540228dc081ab004c6de8c3b01a900ce6ae80230066076c6b94033802636f425b8c3b00e6023c26d80c91b82035c2298a872532181c2a1853b053e0a8434187110a421b74361872527de111c01980b503da03ba06bc0131b7a02d4080928c8193032418840d580e601ba064c4dd192e0ffc16182512865030e25c8577033e4604110858e817f19bc034409781b219bc9eb80691cc638b46498097020e1c9c05f8e1c817706b426d93e30e29021606c93b0809f15c426c89e100dd008e0118dbb010a013c009916b1b79022e1d2821c810b008c0098dbd1b764d8c0118085002636f40478dbb187601cc6d4808b0342370a045c0231aba37446dd40858046004c6de8dbb26c6008c6b984c51aba05f46d4407f8a8a084a022c345016900c60d6905e8047008c018804501a248b425c81591b5a4a946eb8fe91b16371c96f88371b3901160118d77006212e48e98ee701ca06ac8228dd91b8e1b5c6c588371b5a36740c580f5214a085c3d787010f0a41540b28dd68063008c01880398026374a018c0230056136c0368fa726a203646ed8d9d1bae15ac2de8038805700c46b04023a2d2008c039807f0026312c6b180851b1a00aca4e8dae805703640158dc90116105c0d68ddf26aa31246228d9f08ca012419b82410ec206ec47b8905121e1d2417690e5056623ca015c02b031e367c0e380448113358c6bc817d1b5d01fe0098d630b4235e203cc0131bc100ae044948a804752fc03980bb00c201e485e916b002a12c428f85df08be00ac0118d6d1afe35d410a8d8080f3308c6aa808f09b601e403f8d68817716842898d6705764d8c6ad90a50f56214c8568d6a80130aec262928d23f2204440780090f563ff4a5a828902d602ea05cd0ed017102fe9c5856b219502ce33781228153147c258843b1f4a10da04fc4b709b6027a050d2e503f5027e0478488812f19bc20b8293035a514c38b93d907b206cc44d408b835a105c0d44089a00e4e2a023c04700dd021643385e30be6428a03fd16b08be177c28f844b0bee3ba203ec4c3276501e631f802388c22a1c303860b09b6023c9f18023241a42f49b184b100da21749ed841904f218f413f869d0b1e045c0a6407583965162033c3011385018628f916b08be177c225806080cb1b4c103402b835a00ac28a90b70b8d01862f385f70a3e12cc01591eb22e5011683a90070089012e0098d62808f1b447e84045a1ca470c155837b01860324010948c807b13840a8872680731c7441340318b4235da013d1671116439a005c751000f00c4003800b004e3e1474d800b000e009c7c28f871d2238c4033815b231634041e085191e91009e005800700263e1a005d08d000e00e40448045001602d400f815b0906009c9d287f7002603fc7498f4b08e638cc02084a2804f120c14c80268073001c0448047008a012c261815b007a120c6fa84b71c3e09a40208e0502b64884285810b23b6061c01c8e12809701149bf8047800e02d40228455008e37d4719815b00ce462c6808e3701ee387a023c045000e022422a815b0096011c1ab84fe809700ec05a801b04d2012c8c581db1cce3a5c261818f0811012e01d845508a602d400d8f4b1d263b6425180a108e6041478a4045800e13aa01ec04700c900e600984e71c66203c8c58aed1c6d001e0258039000e423401e8013050a01d4724403da11a00e4725807f1d5500e60039441008a001c023803904ea116c01e81ad211a002c00f8013190619d4252829903ea4754791403d850a4234194908d0986004c71f8e59080e0c2c004803c8073001c023827508b601148468dfd000e394c26580890072397a02dc56b037e05da022c0450097018406a90fb000d011601d841f000e084402284c3024a08bc9fa8099055e1edc40888530cd61d843ac82d5262a29fc39b87490f96) (q (ReplayFast.packedGroup 6 0x143c7e880590c02461c8b6825a808b00b40228deb00b6138416680811afe0adc6f7804789c216f438e86751b9d0116004802d00b613841668081002637846bf8c5d0e82142c02580418986533c0009220807b03449164009805a138400482cd010232ec01e80411aaa0adc1628675159501060ed803b032e004c01684e1059a0204261841f1afe35e46128c2901324ad44e187610eb2216491c81df0afa1b942e985d11afa159c92c85970f2219ac41f82b10c0900f6016800909c20b34040841f007a307c6b48c21183a35646aa8041010a0cd46b34041856e004c261841f299e093ca36800100ba15b42b79393259e174c864403d83b600ec009802d09c20b3404084c3083e309c6bc8d6f27a602642298759287a011c6be403387c6190a016c033270e00b40098033007a4c4c6cf805b274a0f9c03f8dde807b004c0168d63007600cc9d294711b1a4fac232807c806712dc009802d098600f46e480330082067c0538d131b1a36bc18c8de3080e067c2bb8a151af2163c15b91a90e020b5c0db87b727f61f640b94041806600b40098d631d4241b44088a7f012200f4166863f00ae13849f5835101e6018a019c03d005a004c6e48c49188a130c20f8d9f008a358c01980131b924a9418283b100810116009802d1b3e00f46e4803b024d00ce0ce8d78805b01149c3802d098601140329313083e00cc036809500ff0abc261841f0ad631c41a38d710eda452a036c63f00ae00b4022807118b603fa019c0b30065019601683e7008b00b40d58d13007a130c20f804500da019403f80971ae9019601e80650cce36da04bc2af0986107c0de807f1b0102566b78d9700ff0abc638812d0b4a44c2036c045005a06ac689863f00ae01c401e843d1afa36cc15b8ded02da44d43db4045805a00f416684c30c7e107c5038045006a2a1c22984e700da4e4a03bcc55087a31640ce8da280e7114c8954065a31235c2016c63f00ae00b40d6806518461132032c02d035a1c5c25b863f00ae4dfc2298448805b12dc02d82cd0c7e015c270802d00ca03cc6aa82b700e602146b3809500ee4e2451f82c51ad61c7456640779aae357c6ac8107248101ce02d802d00ca443c6aa4065805a016c16680c91ace02946b5402d896e016c166863f00ae13849bf845300e603cc03f809500ee476c1e693890a160084016870b0cfa01941ed85cf21c501de01d84c309c2414490f93b30eb22bcc04b8d7d1b2237b415b840700ed025e2de8da72546360204ac11b04d101fe229863f00ae011a039c05b26fe114c01d84c3032501c625b808d09b215c4136863906ba06ac14b89e100fd01b69108811102a21643d5930f060d016e01e80331dce0026004803d0066008c04b80131ac6031c6f0403f898a00fa004c03d00663b9c004403f898235f2004c03d0066008c03980091f4e4e1c01f946b00e23554042805b0e5601b46b54071a8d6138406380ef1afe016c3958def00db0aec2de871d17b2373c1748b00807f4e1c7d38195083e4ae404a8c23098613c4127828b0aca4b640a3807104be00fc12c93930a16173c0904009807a00cc0118073083e025c004806d010a356402d856b173e4632036c00908a601b404b80c71afe3694023805b0ad606fc19b8d930a46054c6f784130ab9002603692b9016a00246aa4097835a12dc38b82930b1e19bc9f2406d81b2136c036920517320af405d4095a572504c6b4408ba14a4de4028c5d5299101066ef8daf25be363201ec033004601cc020803d106e022402880e100b6022c6aa8d69057635ac43093f12159022e06381db1afd022606c884880a310ac25b8863032e13840518523007e02dc270842b011601442618089013241b4408908702fa36da045c0bf1b0102262618d7d02fa36ca02dcd67018e37aa01ec0410066008c01e80e5035643f47f4805b1b3610f40eb83af1b5636242b584c101bd016e019803d13ea00d40728fe9035643f48e980410046022402d808b1b2e360c2ea87e90295022e260841f0ad60df496587cb03161e4c6c285d5040a022c322405b806603947f481ab21fa474c02d8348811337ac08087051bd9016e6f58db525be364a01ec0410066008c02d803d01c1016e0208033004601cc0448d591ace0df404a8d550ad6130415d83470eda1e2402d409581b235646b3856b09820df420f80971ad24b2c04a8106812f359c260842b083e138404b40898076031c02980d5011202746d28deb02ae35fa04ec0d50112138404e80518cde014204ec0530076041404e87610e924eb48528d6e8113031c01d84e101b202246d280d705cd0226270808927ae041206ad2b900a6031c27080fd020a4f5c6d280d51bd504160298db31b2e035626080d481fb031c04493ad1b49014e0c68052811310ac3378069275a369a020c0890082065c0e58075164e2a7c2da91db2712153490d81f8811300cc04480e503ae12e40d583af0dae41546d58701042d0226019802300e6357c15f80131b924ae4025c453008d010601980230082012c07284b913ea06ac3a08fe90dae415400a80350a161c04056845308aa143c6d780fd1b19012e01180330082031c0398089009502566288a0f20a61c0418a84030efe0e9a044c0c7184601ba042c42b09c2114c02382c6808300cc02091d301ca12e44fa81ab0e820d247f486d7006a) (ReplayFast.packedGroup 6 0x409e803e80270adc13b801280e700fc914803f095a01cc0d687170b1e125c22c4073800200fc041815524be01cc15b91870ed6265c6af816d1ad501ce01f80830002357201fc013000200fc06f8073008a047c16d813080e700040688073016e19bc0854073820206dc25b8073032e4e248ed807507f6486c1e24073800204040db90bb00e610841088a5701364e94058812d06560352080c11f020204b6000805f0259047e00080b701ee034201fc013028e06ac25d8211007e02c438b81af053a4e1c2c78575085e4eda01fd1d301ea423407f4013823e004c000803f01be051e84680be827304e4160403f9e4a000401f80e18016035a01fcf25000200fc07080d11a2212dc880866f046a01a208fc013022a047c000813d810635a208fc0830cda047a09cc6930d0a17a4297411f800202bc08f82c51aba0adc6b593a70272359c51f813c823f0a3c08f40578ae212bc26a80e7251e06ac3a090550a92008a009c0010026015c846805a8027004c00080831ab5004e09f80e70025051614b85b1028715ec37b826c827f039c4f8413d8e3a2f8209dc4d50b621c6c3d4411f88fa047a09cc47d0cda17c424f91f4826b0aec8b7910c826300040228875025b035c8c58072817b134497880bc825313544174125835a1c5c3ea91f4824719cc0c240a989aa15c44f084710151048618e913c823f12b48fa866d0be2446a08ec8d30cee07e2054ca21003e12ac26a851f20de145c00b827f0151013e00f804e8237069c25b84dd03a615c418890550b7620041a184b7011e13742b88b68808706340ba8171072e06dc85080428233020c00540c98252032208bc0b500c6082403f411583560712008c837002201fa089c4af1621004625c908d1dce46cc0588011013903d600580628173002c05a401186fa15ac26780f503160594965878700224b72023c7cb0219000e40580468003134415d94610006000405c4111801602ca086c7f1258503ee48080fa820b1354082404789a2011a085c59502a104262bc849281fb10840ec856501f9041e05f80c70165041612e823f20a90406102849c81ff081418580648047008c2d940fd856e017c43a8d2d0ed21c6c3fe92870b610016002877081e700142df40ef800a313a075c00518a502c600280b081c3001464240df800a397206bc0051ac903560028e1881a3001472f40c9800a170a05fc0051bcd02ee0028cfa816f001472d40b5800a3792059c0051ba9029e0028fbe814b00147e340a3800a3aaa04fc0051dfd02760028d8e813700147054099800a3c0a04bc0051db502560028f96810b0014785407f800a368203ec0051e2d01e60028ddc80ef00147b44073800a394a038c0051f1d01b60028fd680cb00146f44063800a36fa030c0051edd01760028f4c80b700146d84059800a3b4202bc0051c4d012e0028e4a808b001471a403f800a321a01cc0051d0d00ce0028d7a805b00146fe402b800a3af2013c4d90ae209b2011c6770b61004e8468f29009a36d2004d09f0015001e1ff8a9e800b001400484e1000e03ac002800909c2420c00340098ea2001600480050072002400280230986004c6eb80271aee012c1b28a7e804f002400280131bae02946ed40138012008c002917b005a35da002c0050012008c01980130056009c6228c491af208cc8df91ab1b5e47146c64027806600ac8b585df006a134a002c4c3000a004c013803f27d6061c954403f806600ac84b893308a6173c91b40278012008c0138032800b130c01984e9000a20442b2906d25f2026a002c033000a13a2019c0330026358c0098c45005600240118ce5035635e41f1851f063d00ce0158009004600cc289803f297e355402285de809720544078859008f3ff417e40458b9e0106156834b0c8100ce22f8a870c020024011916909864d8c2938d5a805f152c319402da21e114c025402b805601e4009802b0012374c894802b0012374c26180231ac600b46d785fb08a60baa016c02b1ac600249708022805700240158dd9297e00240158dd91ad24d8c004802d005635fc6ec8db5237e1d647fc802f1bd642f49aa8d9322723692017c02b0012144c6ec402b805a015c0158f25297e00246bb8dad00e2375c0048023056e1314017402b80ae00b40308009005500b601980091bb200b425a8263006636d400480331bb2008c230852b150d00ce0169057005a0ec40048023055e027c6eb84c31b5a00be096871d1bb500b602b8009004600b40138d68805b018400480231ac2009e09c84c300e60baa00ec56b1b2d0026022805b001200cc25c801d27121c04010c6431242211200ec05b00660084004841f003a009c9898d9b066a10f2013c02700b6008420f8db3066a365a00ec03300b60adc010802d09c20b34261841f072201dc02386750039009e02d8021008a00bc0138c2f037e3152019c02d09c2016c1668081004235f402280090986107c25c80331ade4e243808a630c862114494880b102a1f842cb8a7e80670b34040841f0ad6434c4068d710f664c4ca178d748043011402d8009097206ac3a090550a161c0402c80410026114c02e8c950042143c622803280bb016c02c80090e82142c02084530026011419084c3083e012c6228c491b3e36bc989819d1b91016602d802d09c20b340408c271856004c0378d788097)))) (q (q (ReplayFast.packedGroup 6 0x24402284ab012615c444e88bf054a0a8c1c881ad006208444fe88930aaa0ee41e483c308ca233445588a7115e0d8496a83dd0e7e103201dc01501da03c403580450ae2024c01d82a5035a27f438080a9003e270a01dc015000e13542b8803b03ce07b445985b2807725bc078859511b203cc416882b0eee1e2c01d87c510fa25844ac83e500ca246c0f5805706be2592032c12b00e1015e048879f03c625b447a812f08ca050201dc0910ae2165498581d503c607ac4fe907d12de261c4b089650e6e032200fc03b007d001e00a84d5095611f4279801f0ae2015c13680750d1a050c003806480eb005425584d50ae2015c02281cf156a11f4279801f00ea03b4091826d13c2024c31e85cb0b9202149858007039607540f5825d020a0e3c2a58633047603141404085808a18f434280150ae2000c1fd877b06760fd404289fd04ba153408e4085812606b41528719065a2e240274075821e0052035c045002a000c035857f090201ca035c00301da01ca032c57109aa278412e8503042501169d38015800600b2003d30b03c6043a001c33f002a036c9d881d300ca001c001401586221b3c26e808f008a15c490686f70ef6077400a84b10ae21374047920d00d6042428f8517024210fc0189080808b01148a081d309ba28b406b4045808a01ac15f80f4808b0c441fd9141059a02cc9f0808100fe4e9408d80b1008a0272035c3430d221dec188406583a6137403580cc80c300bc38e803880bb0024032405980ea01dc0394045806e049a020c4d7206900fe059911d007d008603b8044802300443d880c70081007600480b4803301dc18280770762008400e8019010e02141be818b00ee4a948e9806100ba15ac83191a2803b008400c808700ee4a9484691d301fe0072010c05923a6025c03b92a5013e008404c4087942a01da00cc0190d1a1a0c348868f0d1601dc046829f09ae0f9c058401980ee12ec046813f01620a740d7926d01564c4c0da87170032022c24b84992756021c217408b827e02c414e926d002a01dc0da9313035e4e1c058871701164af404a83d707aa1b041b4832e812b1f9c1c783f90195022e0588717085d021e13680c102fd01f6046808f005501de09f802d801200b203ac075211a0454025407580ea423499d803e80eb12bc23e92fd092e482c2858320805700ac041804480870084032400f9ff215aca1e800f00850006000839c80e700046bf40718002070a037c0011ae501b600080a280bf00046b74055800235e2027c0011ae9012e0008d70808b00046aa404180023ac201fc0011aed00e60008d7c806b00046b64033800200e2017c0011b0100b60008032805700040164027800200aa010c4cd010d007603e92df0129004e3c387850e921d7c148828680230004762400b8932125c0e0400389ae074c94793b100d63ecc161943f0aa24892000c0010006011401a4001805e00440008d6300220004017925f00160adc00980030ae200d426a89e100420074696918701fa1c6c3b38453261616c44448c1f026e459c6ad81d50476009a01ac02f0022000406b402f806a002a013c0030026002c49088450c861c0444384d10082173c2b8805f026a04ec300802e8007002c1668119000600040088d668043004400180010ea2359c3a88011000202a406b401d8002004402580831ac1004600884b90356415438080130042002a008c01d2676002c1668003002204646eb4011803a134425c8003211a06ac08a80111b65007600582cd000602e2005c00b0006009c04a847d007e4cec7c48013009e0454073801d1e9d013e0d5803e804f00fc072800b000600fc8b480e9014a004c7f494a3245a027c030808b0879002e02780270016018c013c03f1d46015402d9171004d0156846803e804f00fc02a802701d201b402a8027007e03a48b480a70ae2004c037803f002643e403b90af00f101be25c87010e0a163c0da80b080af05141364027807e12e404684d90a7e138c0138143052d015602a804f017601bc038404f80ae00fa022c04f103100fe000803f1aba00fc0008083008900fe000809b0252000c00086732822359a01ac2cd023100762ea8034802300fc009400380e6000c07381ab022a42348458011003a376c07b8dac803b00749148da8803b004c2ea801d08a600d64dd90b70a160d3200ed413002500460398003211a044c07392711e5200640d581152116004c31f803508a626ec23c90b713fa142c2908701122647442678013056e004420f8321003a298a01ac00300e6039c845908d1e5200d493880190356004c31f8d1f08fa26ec23c90b713fa142c29087011226474415b80ad0023376c6ce8dd30e3a06fc02f80bc800701cc001908d0022018a001c00300e645a416681190b2a01fc088856b083e045a001c07300ea03d425c93890e02000a03ac83700e5000e009864300062112039c073000201d404dd09f01ad01d600080e080e748a408c80011aba000415b8d6b0e3a42b4696822910a500fe20f845d0641004e0098073007e02bc07391d30156015c0d59271018601d404d855709f611e432889fc8137039c93881ab24161634328824480eb03ec0fb401380e600fc089803f00ea004c0418dc28027004c039803f1bc20adc07190a7267e460c7f481871fb23ce49208efa80eb00fc074807380e6) (ReplayFast.packedGroup 5 0x12ac2968035006e46ac4e187610eb21c043a4938900be1eeca1e40158022035c88e802a8017000c0028dc1099a142c28f803f083e00440028d5d00de000c6e0806321aa3a946cc8453279e0432003c005000200b4040851f007d00160008005017e144403940058006001c002831b05ba0ba433980b515820172002c007000a03642d192050ce601fc03c8003016a131c210856b00ba001406c8475101a21143c48861016206b420b800b036e07ea005c56b0022035c4e890530139001e003805d0022035c00081070962001406c8003016a023c266871d001601e426d92051f4e0094155807f14ee41e4856400b800e017400180b5099a001406c80ef01d610840b1807f0ad650f43e6884510b2218485680b1055606b420b813301420c0a003c679000b00b433980110056000403d80068003000402e80010006007438e84cd001602c40168005002a1f8442987ab285e468ca49807e800b0004001801d099a005c02d800b1a22004406b80b100060074016803f0112107c03f8053000a15ac964400b8032005c00593730095002e00c801b059a002a00dc01501e2105c8de4019896e03ac07780170272016a00bc017002a000400180430039005e0008003003a00b43378017007e47042f79499013a02c496f807f27c2168c1fb817a802f00043378003085601a402e400180160374005866d26a6004400084532565002e008800b0cda11f458d802a80170054256866d08fa3d6c01791f3092e4e9c03089f126a600fc092800b009e28fc2038c0b03e20ddc5a0818f00690056031806f01b601bc28280628023004400a80170032034c26b802126ee370a00cc017003202fa00bc01719ca005200bc03f0022005c00a863f0eb626fc0314017802a18fc01f875b00223fa4a52803d002e006c010c6731556005200dc03f083e005404e805b00a2000c50a8793003a50f403f401782f2006a008c015019e12e493c801100b626fc02540118022005602c802c8023004410882cd02060044166803f137e0202008c0930042141400c400780e6031c01f4003800615c4003807d005601dc90584b90356142c2c78011002a0924073810507863042008c1ab00ee4d342dc8fb9004e01b402683210065001e00a8045000e00ec0188057002a15fc26a9209000e0114049857105da00440328023116600a400b81ad03c247ec153930b01f208da032c4ab0ae2507a008c01509aa4824178857f00ca001c022800303fa01ac15c801080d719dc3a7801080af15fc03284d50006015c4bf4065895613542b885550a9e008c2c4405792de004439f8733141625944698986806300ec00a857f000e)) (q (ReplayFast.packedGroup 3 0x2c04e824103120124210875900f222143809445001e02c2005c001000a00b4040803f096203bc0758007189a3edc68286f30419001e00380150a16147c01f924b002a005c28f801f0956002c2108003003200e429180350482019c02f401988a63a9200bc0150a3e00fc000801f0956142c03980170862114c98140178002148c6c980730ff21d8c00a90d50091002e00580031bbe133400a807900aa142c86a8ea51b3e114c2b58017007e107c0234017801601e402080548017001c23384ab002a000c0008ea500e600e4005803f003e107c75089c30eb21c04a1e938900bd002e00a800b00023a9403980030072) (q (ReplayFast.packedGroup 2 0xba001c0050956003c00a804f002200ac0018039000e277402f80530ad60df4005801302ea007c0069340802b00040078073002200ac00280070956476ca2287010c86213c3b18049006a002c750803e801f4474002400ba68a00160028001005a020401f84b10022035c03180bf000602d400391db00fe) (ReplayFast.packedGroup 0 0xc00480008007020c000c00f002a013c0008073002200ac0018035042a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32363 : (runProg 6 (evenMask 217) (s32363,get4 s32363 0) p32363).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3895 := (m.poolC true [7] [4, 32] 1 0 (by decide))
  have Z3899 := (m.poolC true [11] [4, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [4, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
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
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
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
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6687 := (m.poolC false [46, 63] [58] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h4 h8 h21 h22 h38 h46 h52 h55 h56 h80 h85 h108 h110 h116 h119 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u112 := (R u110 (R u108 (R u80 Z2474 80) 108) 110)
  have u53 := (R u55 (R u37 (R u21 Z2716 21) 37) 55)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s32363 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3658,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z830,(R Z4564 u112 112),Z830,Z830⟩,⟨(R u91 Z1598 91),(R (R Z5734 u56 56) u112 112),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2594,Z6898,Z2594,Z2594⟩⟩,⟨⟨Z188,Z3881,Z188,Z188⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z4728,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u116 Z1863 116),Z6067,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u57 Z2929 57),Z7083,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4142,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1251,(R (R Z4888 u8 8) u112 112),Z1251,Z1251⟩,⟨(R u57 Z2070 57),(R Z6489 u128 128),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z3158,Z7269,Z3158,Z3158⟩⟩,⟨⟨Z668,(R Z4360 u22 22),Z668,Z668⟩,⟨Z1476,(R (R Z5427 u22 22) u56 56),Z1476,Z1476⟩,⟨(R u101 Z2322 101),(R (R Z6747 u4 4) u128 128),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3443,Z7640,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z910,Z4610,Z910,Z910⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5955 u4 4),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2687 116),Z6948,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨Z287,(R (R Z3992 u8 8) u22 22),Z287,Z287⟩,⟨(R Z1143 u85 85),(R (R Z4777 u8 8) u112 112),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1901 101),Z6132,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2949 57),Z7120,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z508,Z4210,Z508,Z508⟩,⟨Z1331,(R Z5058 u22 22),Z1331,Z1331⟩,⟨(R u110 (R u108 Z2155 108) 110),(R Z6532 u128 128),(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,⟨Z3234,Z7344,Z3234,Z3234⟩⟩,⟨⟨(R u110 Z707 110),Z4410,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1513,(R (R Z5469 u22 22) u56 56),Z1513,Z1513⟩,⟨Z2394,(R Z6771 u4 4),Z2394,Z2394⟩,⟨Z3510,(R Z7686 u128 128),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3789,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z941 27),(R Z4652 u112 112),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1765,(R Z5990 u4 4),Z1765,Z1765⟩,⟨(R (R (R (R Z2776 u22 22) u38 38) u53 53) u56 56),Z6984,(R (R (R (R Z2776 u22 22) u38 38) u53 53) u56 56),(R (R (R (R Z2776 u22 22) u38 38) u53 53) u56 56)⟩⟩,⟨⟨Z335,(R (R Z4024 u8 8) u112 112),Z335,Z335⟩,⟨(R Z1195 u85 85),(R (R Z4812 u8 8) u22 22),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1960 37),Z6246,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2982 121),Z7164,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4270,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1382 91),(R Z5189 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2203 108),(R Z6600 u128 128),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3317,(R Z7376 u128 128),Z3317,Z3317⟩⟩,⟨⟨(R Z747 u16 16),Z4472,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1540,Z5519,Z1540,Z1540⟩,⟨(R (R (R Z2458 u16 16) u44 44) u46 46),(R Z6824 u4 4),(R (R (R Z2458 u16 16) u44 44) u46 46),(R (R (R Z2458 u16 16) u44 44) u46 46)⟩,⟨Z3568,Z7736,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3835,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1018,(R Z4696 u56 56),Z1018,Z1018⟩,⟨(R u116 Z1847 116),(R (R Z6026 u4 4) u128 128),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2805,Z7028,Z2805,Z2805⟩⟩,⟨⟨Z391,Z4082,Z391,Z391⟩,⟨Z1233,(R Z4846 u8 8),Z1233,Z1233⟩,⟨Z2011,Z6370,Z2011,Z2011⟩,⟨Z3105,(R Z7237 u128 128),Z3105,Z3105⟩⟩,⟨⟨Z619,(R Z4322 u22 22),Z619,Z619⟩,⟨(R u27 Z1401 27),Z5340,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R u108 Z2274 108) u112 112),(R Z6721 u4 4),(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨Z3378,Z7523,Z3378,Z3378⟩⟩,⟨⟨(R u80 Z804 80),(R Z4526 u112 112),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u27 Z1559 27),(R Z5583 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2568 116),(R Z6853 u4 4),(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3604,(R Z7811 u128 128),Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3666,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4580,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1624,(R Z5748 u56 56),Z1624,Z1624⟩,⟨(R u116 Z2624 116),Z6908,(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨Z192,Z3903,Z192,Z192⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u53 53),(R (R Z4747 u8 8) u56 56),(R (R u21 (R Z1068 u5 5) 21) u53 53),(R (R u21 (R Z1068 u5 5) 21) u53 53)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),Z6081,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53)⟩,⟨(R u121 Z2934 121),Z7090,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z471,(R Z4162 u112 112),Z471,Z471⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4898 u8 8) u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2112,Z6494,Z2112,Z2112⟩,⟨(R Z3183 u46 46),Z7311,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z676,(R Z4368 u22 22),Z676,Z676⟩,⟨(R Z1495 u85 85),(R Z5432 u22 22),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R u110 Z2376 110) u112 112),(R Z6753 u4 4),(R (R u110 Z2376 110) u112 112),(R (R u110 Z2376 110) u112 112)⟩,⟨Z3449,Z7647,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z922,(R Z4622 u112 112),Z922,Z922⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5959 u4 4),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2692 116),Z6954,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z296,(R Z4000 u8 8),Z296,Z296⟩,⟨Z1147,(R (R Z4784 u8 8) u22 22),Z1147,Z1147⟩,⟨(R u101 Z1932 101),Z6140,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u57 Z2954 57),Z7128,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z512,(R Z4226 u112 112),Z512,Z512⟩,⟨Z1354,(R (R Z5098 u22 22) u56 56),Z1354,Z1354⟩,⟨(R u108 Z2159 108),Z6540,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R Z3260 u128 128),(R Z7352 u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u80 Z711 80),Z4420,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R Z1525 u22 22),(R (R (R Z5490 u22 22) u56 56) u112 112),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2404,(R Z6794 u4 4),Z2404,Z2404⟩,⟨Z3517,Z7694,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z967 91),(R (R Z4660 u56 56) u112 112),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1812,(R Z5995 u4 4),Z1812,Z1812⟩,⟨Z2781,Z6992,Z2781,Z2781⟩⟩,⟨⟨Z350,(R (R Z4034 u8 8) u56 56),Z350,Z350⟩,⟨(R Z1199 u119 119),(R Z4821 u8 8),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u55 (R u37 Z1970 37) 55),Z6258,(R u55 (R u37 Z1970 37) 55),(R u55 (R u37 Z1970 37) 55)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7180,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z593,Z4292,Z593,Z593⟩,⟨(R u91 Z1387 91),(R (R Z5218 u22 22) u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2251 108),Z6620,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3326,Z7502,Z3326,Z3326⟩⟩,⟨⟨(R u80 Z753 80),(R Z4500 u56 56),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1544,Z5530,Z1544,Z1544⟩,⟨(R u121 Z2519 121),(R Z6830 u4 4),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3575,Z7745,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3859,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u116 Z1025 116),Z4706,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1851,Z6038,Z1851,Z1851⟩,⟨(R (R u55 (R Z2829 u53 53) 55) u56 56),Z7043,(R (R u55 (R Z2829 u53 53) 55) u56 56),(R (R u55 (R Z2829 u53 53) 55) u56 56)⟩⟩,⟨⟨Z395,(R Z4108 u56 56),Z395,Z395⟩,⟨Z1237,(R Z4856 u8 8),Z1237,Z1237⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6390,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z3117 57),Z7243,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z630,(R Z4332 u22 22),Z630,Z630⟩,⟨(R u91 Z1421 91),Z5361,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2290 37),(R Z6728 u4 4),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3385,Z7531,Z3385,Z3385⟩⟩,⟨⟨(R u80 Z809 80),Z4534,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u27 Z1566 27),Z5607,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2574,(R (R Z6862 u4 4) u128 128),Z2574,Z2574⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3690,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z883,Z4588,Z883,Z883⟩,⟨(R u80 Z1635 80),(R Z5768 u112 112),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u116 Z2675 116),(R Z6916 u128 128),(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z3976 u8 8),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1135,(R Z4757 u8 8),Z1135,Z1135⟩,⟨(R u101 Z1892 101),(R Z6098 u128 128),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2941 121),Z7108,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z480,(R Z4176 u56 56),Z480,Z480⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4911,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2140 u44 44) u46 46),Z6501,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u110 Z3201 110),Z7332,(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨(R u80 Z698 80),Z4380,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1500,(R Z5440 u22 22),Z1500,Z1500⟩,⟨(R u110 Z2380 110),(R Z6759 u4 4),(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨Z3465,Z7655,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3764,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z930,(R Z4634 u56 56),Z930,Z930⟩,⟨(R Z1734 u38 38),(R Z5966 u4 4),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2696 116),Z6972,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z318,(R Z4008 u8 8),Z318,Z318⟩,⟨(R u55 Z1155 55),(R (R Z4795 u8 8) u56 56),(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u110 (R u101 Z1936 101) 110),Z6178,(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨(R u121 Z2974 121),(R Z7136 u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4240 u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1358,(R Z5134 u56 56),Z1358,Z1358⟩,⟨Z2170,Z6570,Z2170,Z2170⟩,⟨Z3268,Z7359,Z3268,Z3268⟩⟩,⟨⟨(R u110 Z715 110),(R Z4454 u56 56),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1529,(R (R Z5504 u22 22) u56 56),Z1529,Z1529⟩,⟨(R Z2429 u112 112),(R Z6798 u4 4),(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3524,Z7702,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3818,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z980 91),(R Z4668 u112 112),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1817,(R Z5999 u4 4),Z1817,Z1817⟩,⟨Z2794,(R Z7000 u128 128),Z2794,Z2794⟩⟩,⟨⟨Z382,(R Z4044 u8 8),Z382,Z382⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z4827 u8 8),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u55 (R u37 Z1974 37) 55),Z6276,(R u55 (R u37 Z1974 37) 55),(R u55 (R u37 Z1974 37) 55)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7207,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u80 Z603 80),Z4302,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u91 Z1391 91),(R (R Z5320 u22 22) u112 112),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2258 108),(R Z6687 u128 128),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3335,(R Z7511 u128 128),Z3335,Z3335⟩⟩,⟨⟨(R u80 Z758 80),Z4510,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1548,(R Z5544 u112 112),Z1548,Z1548⟩,⟨Z2547,(R (R Z6838 u4 4) u128 128),Z2547,Z2547⟩,⟨Z3589,(R Z7767 u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3863,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1029,(R Z4714 u56 56),Z1029,Z1029⟩,⟨(R u108 Z1855 108),Z6056,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2901,(R Z7052 u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u80 Z399 80),Z4118,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1242,(R (R Z4864 u8 8) u56 56),Z1242,Z1242⟩,⟨Z2056,Z6454,Z2056,Z2056⟩,⟨(R u121 Z3136 121),Z7249,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z4344 u22 22) u112 112),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1425 91),(R (R Z5399 u56 56) u112 112),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u110 (R u101 Z2304 101) 110),(R Z6734 u4 4),(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨Z3415,Z7543,Z3415,Z3415⟩⟩,⟨⟨(R u80 Z817 80),Z4542,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u91 Z1584 91),(R Z5648 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2580 116),Z6884,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z905 u22 22),Z4598,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u80 Z1649 80),(R (R Z5849 u56 56) u112 112),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 Z2682 116),Z6924,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R Z3984 u8 8),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1139,(R Z4765 u8 8),Z1139,Z1139⟩,⟨(R u101 Z1896 101),Z6114,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2945 121),Z7115,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z501,Z4188,Z501,Z501⟩,⟨Z1324,(R (R Z4962 u22 22) u56 56),Z1324,Z1324⟩,⟨(R u108 Z2147 108),Z6514,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R Z3206 u128 128),Z7338,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z702,(R Z4396 u112 112),Z702,Z702⟩,⟨Z1506,(R Z5452 u22 22),Z1506,Z1506⟩,⟨Z2386,(R Z6767 u4 4),Z2386,Z2386⟩,⟨Z3495,Z7664,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3782,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z934,Z4644,Z934,Z934⟩,⟨Z1760,(R Z5982 u4 4),Z1760,Z1760⟩,⟨(R u101 Z2732 101),Z6979,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z4016 u8 8),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u21 Z1160 21),(R (R (R Z4806 u8 8) u22 22) u112 112),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u110 (R u101 Z1940 101) 110),Z6202,(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,⟨(R u121 Z2978 121),(R Z7144 u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4254 u22 22),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1378 91),Z5171,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2197 108),Z6590,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3276,Z7367,Z3276,Z3276⟩⟩,⟨⟨Z735,Z4464,Z735,Z735⟩,⟨Z1535,Z5510,Z1535,Z1535⟩,⟨(R Z2433 u112 112),(R Z6818 u4 4),(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3550,(R Z7711 u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z88,Z3824,Z88,Z88⟩,⟨(R Z1011 u52 52),(R Z4680 u56 56),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R (R (R Z1843 u4 4) u44 44) u52 52),(R Z6011 u4 4),(R (R (R Z1843 u4 4) u44 44) u52 52),(R (R (R Z1843 u4 4) u44 44) u52 52)⟩,⟨Z2801,(R Z7008 u128 128),Z2801,Z2801⟩⟩,⟨⟨(R u80 Z387 80),(R Z4062 u22 22),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),(R Z4838 u8 8),(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨(R u101 Z1995 101),Z6358,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7229,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u80 Z608 80),(R Z4314 u22 22),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u27 Z1397 27),Z5329,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2265 108),(R Z6715 u4 4),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3372,Z7517,Z3372,Z3372⟩⟩,⟨⟨Z765,Z4518,Z765,Z765⟩,⟨Z1552,(R Z5571 u112 112),Z1552,Z1552⟩,⟨(R Z2563 u52 52),(R Z6845 u4 4),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3599,Z7788,Z3599,Z3599⟩⟩⟩,⟨⟨⟨Z175,Z3875,Z175,Z175⟩,⟨(R u116 Z1033 116),(R Z4720 u56 56),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u108 Z1859 108),Z6063,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2917 57),Z7059,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4132 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1247,(R Z4882 u8 8),Z1247,Z1247⟩,⟨(R Z2061 u112 112),Z6462,(R Z2061 u112 112),(R Z2061 u112 112)⟩,⟨(R u121 Z3143 121),Z7257,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z645,(R (R Z4354 u22 22) u56 56),Z645,Z645⟩,⟨Z1446,(R Z5422 u22 22),Z1446,Z1446⟩,⟨(R u101 Z2313 101),(R Z6739 u4 4),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3436,Z7633,Z3436,Z3436⟩⟩,⟨⟨(R (R u80 Z826 80) u112 112),Z4550,(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨(R u91 Z1591 91),(R (R Z5689 u56 56) u112 112),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2585,Z6891,Z2585,Z2585⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z833 1),Z4572,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1606,Z5745,Z1606,Z1606⟩,⟨(R u55 Z2613 55),(R Z6900 u128 128),(R u55 Z2613 55),(R u55 Z2613 55)⟩⟩,⟨⟨Z189,Z3883,Z189,Z189⟩,⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),Z4732,(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6068,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u121 Z2931 121),Z7085,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z455,Z4146,Z455,Z455⟩,⟨Z1252,(R Z4889 u8 8),Z1252,Z1252⟩,⟨(R u121 Z2093 121),(R Z6490 u128 128),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3169,(R Z7271 u128 128),Z3169,Z3169⟩⟩,⟨⟨Z669,(R Z4362 u22 22),Z669,Z669⟩,⟨Z1483,(R Z5428 u22 22),Z1483,Z1483⟩,⟨(R u110 Z2365 110),(R Z6748 u4 4),(R u110 Z2365 110),(R u110 Z2365 110)⟩,⟨Z3445,(R Z7642 u128 128),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z911,Z4612,Z911,Z911⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5956 u4 4),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2688 116),Z6949,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z289,(R Z3994 u8 8),Z289,Z289⟩,⟨(R Z1144 u85 85),(R Z4781 u8 8),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1902 101),Z6134,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2950 57),Z7123,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z509,Z4212,Z509,Z509⟩,⟨Z1344,(R Z5069 u56 56),Z1344,Z1344⟩,⟨(R u110 (R u108 Z2156 108) 110),Z6534,(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,⟨Z3253,Z7345,Z3253,Z3253⟩⟩,⟨⟨(R u80 Z708 80),Z4412,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1516,(R Z5470 u22 22),Z1516,Z1516⟩,⟨Z2395,(R Z6774 u4 4),Z2395,Z2395⟩,⟨Z3512,Z7688,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3792,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u27 Z945 27),(R Z4654 u112 112),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1773,(R Z5992 u4 4),Z1773,Z1773⟩,⟨(R (R (R (R Z2777 u22 22) u38 38) u53 53) u56 56),Z6987,(R (R (R (R Z2777 u22 22) u38 38) u53 53) u56 56),(R (R (R (R Z2777 u22 22) u38 38) u53 53) u56 56)⟩⟩,⟨⟨Z347,(R Z4026 u8 8),Z347,Z347⟩,⟨(R (R Z1196 u85 85) u119 119),(R Z4816 u8 8),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u55 (R u37 Z1961 37) 55),Z6248,(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,⟨Z2998,(R Z7166 u128 128),Z2998,Z2998⟩⟩,⟨⟨(R (R (R Z590 u4 4) u16 16) u44 44),Z4272,(R (R (R Z590 u4 4) u16 16) u44 44),(R (R (R Z590 u4 4) u16 16) u44 44)⟩,⟨(R u91 Z1383 91),(R Z5208 u22 22),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2205 108),Z6610,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3319,Z7389,Z3319,Z3319⟩⟩,⟨⟨(R Z749 u16 16),(R Z4486 u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1541,Z5521,Z1541,Z1541⟩,⟨(R (R Z2460 u16 16) u44 44),(R Z6826 u4 4),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3569,Z7738,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3839,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u116 Z1019 116),Z4698,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1848,(R (R Z6027 u4 4) u128 128),Z1848,Z1848⟩,⟨(R u55 Z2824 55),(R Z7030 u128 128),(R u55 Z2824 55),(R u55 Z2824 55)⟩⟩,⟨⟨Z392,(R Z4094 u112 112),Z392,Z392⟩,⟨Z1234,(R Z4847 u8 8),Z1234,Z1234⟩,⟨(R (R Z2032 u38 38) u56 56),Z6372,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u57 Z3106 57),Z7238,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z621,(R Z4324 u22 22),Z621,Z621⟩,⟨(R u27 Z1402 27),Z5341,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R u108 Z2275 108) u112 112),(R Z6722 u4 4),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨Z3380,Z7526,Z3380,Z3380⟩⟩,⟨⟨(R u80 Z805 80),(R Z4528 u112 112),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u27 Z1560 27),Z5584,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2570 116),(R (R Z6855 u4 4) u128 128),(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3613,(R Z7847 u128 128),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3668,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z859 65),Z4582,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1627 u16 16),(R Z5749 u56 56),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u116 Z2630 116),Z6909,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z193,Z3927,Z193,Z193⟩,⟨Z1132,(R (R Z4753 u8 8) u22 22),Z1132,Z1132⟩,⟨(R u101 Z1889 101),Z6082,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2935 121),Z7092,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z472,(R Z4164 u112 112),Z472,Z472⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4899 u8 8) u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2117,Z6497,Z2117,Z2117⟩,⟨(R u110 Z3192 110),Z7312,(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨Z677,Z4372,Z677,Z677⟩,⟨Z1496,(R Z5433 u22 22),Z1496,Z1496⟩,⟨(R (R u110 Z2377 110) u112 112),(R Z6754 u4 4),(R (R u110 Z2377 110) u112 112),(R (R u110 Z2377 110) u112 112)⟩,⟨Z3460,Z7649,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z923,(R Z4624 u112 112),Z923,Z923⟩,⟨Z1712,(R Z5960 u4 4),Z1712,Z1712⟩,⟨(R u116 Z2693 116),Z6956,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z297,(R Z4002 u8 8),Z297,Z297⟩,⟨Z1148,(R Z4787 u8 8),Z1148,Z1148⟩,⟨(R u110 (R u101 Z1933 101) 110),Z6158,(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,⟨(R u57 Z2955 57),Z7129,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4228 u112 112),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1355,Z5117,Z1355,Z1355⟩,⟨(R u110 Z2160 110),Z6558,(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨(R (R Z3262 u119 119) u128 128),Z7353,(R (R Z3262 u119 119) u128 128),(R (R Z3262 u119 119) u128 128)⟩⟩,⟨⟨(R u110 (R u80 Z712 80) 110),Z4428,(R u110 (R u80 Z712 80) 110),(R u110 (R u80 Z712 80) 110)⟩,⟨(R Z1526 u22 22),(R (R Z5493 u22 22) u112 112),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2406,(R Z6795 u4 4),Z2406,Z2406⟩,⟨Z3519,(R Z7696 u128 128),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3814,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z970 91),(R Z4662 u112 112),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1813,(R Z5996 u4 4),Z1813,Z1813⟩,⟨Z2788,Z6993,Z2788,Z2788⟩⟩,⟨⟨Z352,(R (R Z4036 u8 8) u56 56),Z352,Z352⟩,⟨(R (R Z1200 u85 85) u119 119),(R (R Z4822 u8 8) u56 56),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u37 Z1971 37),Z6260,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7187 u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u80 Z596 80),Z4296,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1388 91),(R Z5221 u22 22),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2252 108),(R Z6626 u128 128),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3327,Z7503,Z3327,Z3327⟩⟩,⟨⟨(R u80 Z754 80),Z4502,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1545,Z5537,Z1545,Z1545⟩,⟨(R u121 Z2525 121),(R Z6831 u4 4),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3577,(R Z7747 u128 128),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1026,Z4708,Z1026,Z1026⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6040,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R (R u55 (R Z2830 u53 53) 55) u56 56),Z7044,(R (R u55 (R Z2830 u53 53) 55) u56 56),(R (R u55 (R Z2830 u53 53) 55) u56 56)⟩⟩,⟨⟨(R u80 Z396 80),Z4110,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1238,(R Z4857 u8 8),Z1238,Z1238⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z6398 u128 128),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z3118 57),Z7245,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z634,(R Z4336 u22 22),Z634,Z634⟩,⟨(R u91 Z1422 91),Z5370,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2291 37),(R (R Z6730 u4 4) u128 128),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3388,Z7536,Z3388,Z3388⟩⟩,⟨⟨(R u80 Z811 80),Z4536,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u27 Z1570 27),(R (R Z5634 u56 56) u112 112),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2577,(R Z6875 u4 4),Z2577,Z2577⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3691,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z892,Z4590,Z892,Z892⟩,⟨(R u80 Z1640 80),(R Z5773 u112 112),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u116 Z2678 116),Z6920,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨Z247,(R Z3978 u8 8),Z247,Z247⟩,⟨Z1136,(R Z4758 u8 8),Z1136,Z1136⟩,⟨(R u101 Z1893 101),(R Z6100 u128 128),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 Z2942 121),Z7109,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z481,Z4178,Z481,Z481⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4917 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2143 u44 44) u46 46),Z6502,(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨Z3202,Z7333,Z3202,Z3202⟩⟩,⟨⟨(R u80 Z699 80),Z4382,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1501,(R Z5441 u22 22),Z1501,Z1501⟩,⟨(R (R u110 Z2381 110) u112 112),(R Z6761 u4 4),(R (R u110 Z2381 110) u112 112),(R (R u110 Z2381 110) u112 112)⟩,⟨Z3488,Z7657,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3775,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z931,Z4638,Z931,Z931⟩,⟨(R Z1735 u38 38),(R Z5968 u4 4),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2697 116),Z6973,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z320,(R Z4010 u8 8),Z320,Z320⟩,⟨Z1156,(R (R Z4799 u8 8) u22 22),Z1156,Z1156⟩,⟨(R u101 Z1937 101),Z6186,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2975 121),Z7137,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4242,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1365 27),Z5136,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2185,Z6572,Z2185,Z2185⟩,⟨Z3270,(R Z7361 u128 128),Z3270,Z3270⟩⟩,⟨⟨(R u110 Z716 110),(R Z4456 u56 56),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1530,(R (R Z5505 u22 22) u56 56),Z1530,Z1530⟩,⟨(R Z2430 u112 112),(R Z6801 u4 4),(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3525,(R Z7704 u128 128),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3820,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z985,(R Z4670 u112 112),Z985,Z985⟩,⟨Z1818,(R Z6000 u4 4),Z1818,Z1818⟩,⟨Z2795,Z7001,Z2795,Z2795⟩⟩,⟨⟨Z383,(R Z4046 u8 8),Z383,Z383⟩,⟨(R (R Z1223 u22 22) u56 56),(R Z4828 u8 8),(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨(R u101 Z1985 101),Z6282,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7210,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4304,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u91 Z1393 91),(R (R Z5323 u22 22) u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2259 108),(R Z6688 u128 128),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3337,Z7512,Z3337,Z3337⟩⟩,⟨⟨(R u80 Z759 80),Z4512,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1549,Z5549,Z1549,Z1549⟩,⟨Z2558,(R Z6839 u4 4),Z2558,Z2558⟩,⟨Z3591,Z7771,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z139,Z3864,Z139,Z139⟩,⟨(R u116 Z1030 116),(R Z4716 u56 56),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u116 Z1856 116),Z6058,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2904 116),Z7054,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z402,Z4127,Z402,Z402⟩,⟨Z1243,(R (R Z4876 u8 8) u112 112),Z1243,Z1243⟩,⟨(R Z2058 u112 112),Z6456,(R Z2058 u112 112),(R Z2058 u112 112)⟩,⟨(R u121 Z3137 121),Z7252,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4346 u22 22),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1426 91),(R Z5418 u22 22),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u110 (R u101 Z2307 101) 110),(R Z6736 u4 4),(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨Z3432,(R Z7545 u128 128),Z3432,Z3432⟩⟩,⟨⟨(R u80 Z820 80),Z4544,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R u91 Z1585 91),(R Z5649 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2581 116),Z6887,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z906 u22 22),Z4602,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R Z1654 u128 128),(R Z5870 u56 56),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2684 116),Z6927,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R Z3986 u8 8),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1140,(R Z4766 u8 8),Z1140,Z1140⟩,⟨(R u101 Z1897 101),Z6122,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2946,(R Z7117 u128 128),Z2946,Z2946⟩⟩,⟨⟨Z504,(R Z4194 u22 22),Z504,Z504⟩,⟨Z1328,Z4981,Z1328,Z1328⟩,⟨(R u110 Z2148 110),Z6516,(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨Z3211,Z7340,Z3211,Z3211⟩⟩,⟨⟨Z703,Z4400,Z703,Z703⟩,⟨Z1507,(R (R Z5460 u22 22) u56 56),Z1507,Z1507⟩,⟨Z2388,(R Z6768 u4 4),Z2388,Z2388⟩,⟨Z3496,(R Z7666 u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3783,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z935,Z4646,Z935,Z935⟩,⟨Z1761,(R Z5984 u4 4),Z1761,Z1761⟩,⟨(R u101 Z2734 101),(R Z6981 u128 128),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4018 u8 8),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u55 (R u21 Z1164 21) 55),(R (R Z4807 u8 8) u22 22),(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R u101 Z1941 101),Z6222,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2979 121),Z7147,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z560,(R Z4256 u22 22),Z560,Z560⟩,⟨(R u91 Z1379 91),(R (R Z5174 u56 56) u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2198 108),Z6591,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3277,(R Z7369 u128 128),Z3277,Z3277⟩⟩,⟨⟨Z737,Z4466,Z737,Z737⟩,⟨Z1537,(R Z5514 u112 112),Z1537,Z1537⟩,⟨Z2434,(R Z6819 u4 4),Z2434,Z2434⟩,⟨Z3551,Z7724,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3825,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1013 u4 4) u52 52),Z4684,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R (R (R Z1844 u4 4) u44 44) u52 52),(R Z6012 u4 4),(R (R (R Z1844 u4 4) u44 44) u52 52),(R (R (R Z1844 u4 4) u44 44) u52 52)⟩,⟨Z2802,Z7011,Z2802,Z2802⟩⟩,⟨⟨(R u80 Z388 80),(R Z4064 u22 22),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1229,(R (R Z4842 u8 8) u112 112),Z1229,Z1229⟩,⟨(R u101 Z1997 101),Z6362,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7230,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),(R Z4316 u22 22),(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R u27 Z1398 27),Z5337,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R u108 Z2270 108) u112 112),(R Z6717 u4 4),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨Z3373,Z7519,Z3373,Z3373⟩⟩,⟨⟨Z768,Z4520,Z768,Z768⟩,⟨Z1553,Z5578,Z1553,Z1553⟩,⟨(R Z2564 u52 52),(R (R Z6847 u4 4) u128 128),(R Z2564 u52 52),(R Z2564 u52 52)⟩,⟨Z3601,(R Z7790 u128 128),Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z177,Z3877,Z177,Z177⟩,⟨(R u116 Z1034 116),Z4722,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u116 Z1860 116),Z6064,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z2918 57),Z7060,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z437 65),Z4134,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1248,(R (R (R Z4885 u8 8) u56 56) u112 112),Z1248,Z1248⟩,⟨(R Z2062 u112 112),Z6464,(R Z2062 u112 112),(R Z2062 u112 112)⟩,⟨(R u121 Z3144 121),Z7262,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z647,(R (R Z4355 u22 22) u56 56),Z647,Z647⟩,⟨Z1447,(R Z5423 u22 22),Z1447,Z1447⟩,⟨(R u101 Z2316 101),(R Z6740 u4 4),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3437,Z7634,Z3437,Z3437⟩⟩,⟨⟨(R (R u80 Z827 80) u112 112),Z4552,(R (R u80 Z827 80) u112 112),(R (R u80 Z827 80) u112 112)⟩,⟨(R u91 Z1592 91),(R Z5694 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2586,Z6892,Z2586,Z2586⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3663,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z4576 u56 56),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1615,Z5746,Z1615,Z1615⟩,⟨(R Z2618 u52 52),Z6905,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z190,(R Z3895 u8 8),Z190,Z190⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R Z4736 u8 8) u22 22),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,⟨(R u37 Z1878 37),Z6070,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u121 Z2932 121),Z7086,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z459,Z4147,Z459,Z459⟩,⟨Z1253,(R Z4893 u8 8),Z1253,Z1253⟩,⟨(R u121 Z2100 121),(R Z6491 u128 128),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z3173,Z7309,Z3173,Z3173⟩⟩,⟨⟨Z670,(R Z4364 u22 22),Z670,Z670⟩,⟨Z1489,(R Z5430 u22 22),Z1489,Z1489⟩,⟨(R u110 Z2374 110),(R Z6750 u4 4),(R u110 Z2374 110),(R u110 Z2374 110)⟩,⟨Z3446,Z7643,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3750,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z920,Z4616,Z920,Z920⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5957 u4 4),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2690 116),Z6950,(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨Z294,(R Z3996 u8 8),Z294,Z294⟩,⟨(R Z1145 u85 85),(R Z4782 u8 8),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1903 101),Z6136,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2951 57),Z7125,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z510,Z4220,Z510,Z510⟩,⟨Z1347,Z5072,Z1347,Z1347⟩,⟨(R u108 Z2157 108),Z6536,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R (R Z3258 u119 119) u128 128),Z7348,(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨(R u80 Z709 80),Z4416,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1519,(R Z5472 u22 22),Z1519,Z1519⟩,⟨Z2398,(R Z6776 u4 4),Z2398,Z2398⟩,⟨Z3514,Z7689,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3810,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u27 Z954 27),(R Z4656 u112 112),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1787,(R Z5993 u4 4),Z1787,Z1787⟩,⟨(R (R (R Z2778 u22 22) u38 38) u53 53),Z6989,(R (R (R Z2778 u22 22) u38 38) u53 53),(R (R (R Z2778 u22 22) u38 38) u53 53)⟩⟩,⟨⟨Z348,(R Z4028 u8 8),Z348,Z348⟩,⟨(R (R Z1197 u85 85) u119 119),(R Z4818 u8 8),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u37 Z1962 37),Z6254,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7171 u128 128),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R (R Z591 u4 4) u16 16) u44 44),(R Z4286 u112 112),(R (R (R Z591 u4 4) u16 16) u44 44),(R (R (R Z591 u4 4) u16 16) u44 44)⟩,⟨(R u91 Z1384 91),(R Z5212 u22 22),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2207,Z6612,Z2207,Z2207⟩,⟨Z3321,(R Z7396 u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u80 Z751 80),(R Z4488 u112 112),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1542,(R Z5528 u56 56),Z1542,Z1542⟩,⟨(R u57 Z2490 57),(R (R Z6828 u4 4) u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3570,(R Z7740 u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3841,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1021,Z4700,Z1021,Z1021⟩,⟨(R u108 Z1849 108),Z6030,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R u55 (R Z2827 u53 53) 55) u56 56),(R Z7035 u128 128),(R (R u55 (R Z2827 u53 53) 55) u56 56),(R (R u55 (R Z2827 u53 53) 55) u56 56)⟩⟩,⟨⟨(R u80 Z393 80),(R Z4096 u112 112),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1235,(R (R Z4852 u8 8) u112 112),Z1235,Z1235⟩,⟨(R (R Z2033 u8 8) u38 38),Z6382,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z3111 57),Z7239,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z622,(R Z4326 u22 22),Z622,Z622⟩,⟨(R u27 Z1403 27),Z5350,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2276,(R Z6723 u4 4),Z2276,Z2276⟩,⟨Z3382,Z7528,Z3382,Z3382⟩⟩,⟨⟨(R u80 Z806 80),Z4530,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u27 Z1564 27),(R Z5604 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2571 116),(R Z6858 u4 4),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3670,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z866 65),Z4584,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1629 u16 16),Z5751,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2646 u119 119),Z6912,(R Z2646 u119 119),(R Z2646 u119 119)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3931,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1133,(R Z4755 u8 8),Z1133,Z1133⟩,⟨(R u101 Z1890 101),Z6084,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2939 121),(R Z7094 u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z475,(R Z4174 u56 56),Z475,Z475⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4900 u8 8) u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2138 u44 44) u46 46),Z6498,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨Z3193,Z7315,Z3193,Z3193⟩⟩,⟨⟨Z679,Z4376,Z679,Z679⟩,⟨(R Z1498 u85 85),(R (R Z5436 u22 22) u112 112),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R (R u110 Z2378 110) u112 112),(R Z6755 u4 4),(R (R u110 Z2378 110) u112 112),(R (R u110 Z2378 110) u112 112)⟩,⟨Z3462,(R Z7651 u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z924,Z4626,Z924,Z924⟩,⟨Z1726,(R Z5962 u4 4),Z1726,Z1726⟩,⟨(R u116 Z2694 116),(R Z6958 u128 128),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z298,(R Z4004 u8 8),Z298,Z298⟩,⟨(R u21 Z1151 21),(R Z4791 u8 8),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1934 101),(R Z6166 u128 128),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u57 Z2956 57),Z7132,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u27 Z520 27),Z4232,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1356,(R Z5123 u56 56),Z1356,Z1356⟩,⟨(R u110 Z2161 110),Z6560,(R u110 Z2161 110),(R u110 Z2161 110)⟩,⟨Z3265,Z7354,Z3265,Z3265⟩⟩,⟨⟨(R u110 (R u80 Z713 80) 110),(R Z4442 u112 112),(R u110 (R u80 Z713 80) 110),(R u110 (R u80 Z713 80) 110)⟩,⟨Z1527,(R Z5500 u22 22),Z1527,Z1527⟩,⟨Z2407,(R Z6796 u4 4),Z2407,Z2407⟩,⟨Z3521,Z7697,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3816,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z971 91),(R Z4664 u112 112),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1814,(R Z5997 u4 4),Z1814,Z1814⟩,⟨Z2790,Z6996,Z2790,Z2790⟩⟩,⟨⟨Z380,(R Z4038 u8 8),Z380,Z380⟩,⟨Z1201,(R Z4825 u8 8),Z1201,Z1201⟩,⟨(R u55 (R u37 Z1972 37) 55),Z6262,(R u55 (R u37 Z1972 37) 55),(R u55 (R u37 Z1972 37) 55)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7204,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R Z4298 u56 56),(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u91 Z1389 91),(R Z5231 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2253 108),(R Z6628 u128 128),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3331,Z7504,Z3331,Z3331⟩⟩,⟨⟨(R u80 Z755 80),Z4504,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1546,(R Z5538 u56 56),Z1546,Z1546⟩,⟨Z2537,(R Z6834 u4 4),Z2537,Z2537⟩,⟨Z3578,Z7760,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1027,(R Z4710 u56 56),Z1027,Z1027⟩,⟨(R u108 Z1853 108),Z6046,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u116 Z2897 116),Z7045,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u80 Z397 80),Z4112,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1240,(R Z4858 u8 8),Z1240,Z1240⟩,⟨Z2043,Z6450,Z2043,Z2043⟩,⟨(R u57 Z3124 57),(R Z7247 u128 128),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z637,(R Z4338 u22 22),Z637,Z637⟩,⟨(R u91 Z1423 91),Z5371,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2294 37),(R Z6731 u4 4),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3390,(R Z7538 u128 128),Z3390,Z3390⟩⟩,⟨⟨(R u80 Z814 80),(R Z4538 u56 56),(R u80 Z814 80),(R u80 Z814 80)⟩,⟨(R u27 Z1572 27),(R Z5639 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2578 116),(R (R Z6877 u4 4) u128 128),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3694,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z898,(R Z4594 u112 112),Z898,Z898⟩,⟨(R u80 Z1644 80),(R (R Z5847 u56 56) u112 112),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u116 Z2679 116),Z6922,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R (R (R Z268 u5 5) u8 8) u22 22),(R Z3980 u8 8),(R (R (R Z268 u5 5) u8 8) u22 22),(R (R (R Z268 u5 5) u8 8) u22 22)⟩,⟨Z1137,(R (R Z4761 u8 8) u112 112),Z1137,Z1137⟩,⟨(R u101 Z1894 101),Z6102,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2943 121),Z7110,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z484,Z4180,Z484,Z484⟩,⟨Z1307,(R Z4953 u22 22),Z1307,Z1307⟩,⟨(R u110 (R u108 Z2144 108) 110),Z6503,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,⟨(R u110 Z3203 110),Z7334,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨(R u80 Z700 80),Z4384,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1503,(R Z5443 u22 22),Z1503,Z1503⟩,⟨Z2382,(R (R Z6763 u4 4) u128 128),Z2382,Z2382⟩,⟨Z3489,(R Z7659 u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3776,Z35,Z35⟩,⟨Z932,Z4640,Z932,Z932⟩,⟨(R Z1737 u38 38),(R Z5974 u4 4),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2698 116),Z6974,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R Z4012 u8 8),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u55 Z1157 55),(R (R Z4800 u8 8) u22 22),(R u55 Z1157 55),(R u55 Z1157 55)⟩,⟨(R u101 Z1938 101),Z6194,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2976 121),Z7140,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4244,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1374 27),(R Z5144 u56 56),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2191 u44 44),Z6582,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨Z3271,Z7362,Z3271,Z3271⟩⟩,⟨⟨(R u110 Z717 110),Z4458,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1531,(R Z5507 u22 22),Z1531,Z1531⟩,⟨(R Z2431 u112 112),(R Z6803 u4 4),(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3545,Z7707,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3822,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z989,(R Z4672 u112 112),Z989,Z989⟩,⟨Z1819,(R Z6009 u4 4),Z1819,Z1819⟩,⟨Z2797,Z7004,Z2797,Z2797⟩⟩,⟨⟨(R u80 Z384 80),(R Z4048 u8 8),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R Z4834 u8 8) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨(R u101 Z1986 101),Z6354,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z3052,Z7227,Z3052,Z3052⟩⟩,⟨⟨Z605,Z4308,Z605,Z605⟩,⟨(R u27 Z1395 27),(R Z5326 u22 22),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2263 108),(R Z6713 u4 4),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3339,Z7513,Z3339,Z3339⟩⟩,⟨⟨(R u80 Z760 80),Z4514,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1550,(R (R Z5568 u56 56) u112 112),Z1550,Z1550⟩,⟨Z2560,(R Z6840 u4 4),Z2560,Z2560⟩,⟨Z3593,Z7773,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z173,Z3866,Z173,Z173⟩,⟨(R u116 Z1031 116),(R Z4718 u56 56),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1857,Z6061,Z1857,Z1857⟩,⟨(R (R Z2909 u119 119) u128 128),Z7056,(R (R Z2909 u119 119) u128 128),(R (R Z2909 u119 119) u128 128)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4130 u22 22),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1244,(R Z4880 u8 8),Z1244,Z1244⟩,⟨(R Z2059 u112 112),Z6458,(R Z2059 u112 112),(R Z2059 u112 112)⟩,⟨(R u121 Z3138 121),Z7254,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4348 u22 22),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1427 91),(R Z5419 u22 22),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u110 (R u101 Z2310 101) 110),(R Z6737 u4 4),(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨Z3433,Z7558,Z3433,Z3433⟩⟩,⟨⟨(R u80 Z824 80),Z4546,(R u80 Z824 80),(R u80 Z824 80)⟩,⟨(R u91 Z1586 91),Z5660,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2583 116),Z6889,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3712,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z908 u22 22),(R Z4606 u56 56),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1659,(R Z5953 u4 4),Z1659,Z1659⟩,⟨(R u116 Z2685 116),(R Z6931 u128 128),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R (R Z3990 u8 8) u22 22),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1141,(R (R Z4769 u8 8) u22 22),Z1141,Z1141⟩,⟨(R u101 Z1898 101),Z6126,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2947 57),Z7118,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z506,Z4198,Z506,Z506⟩,⟨Z1329,(R Z5008 u56 56),Z1329,Z1329⟩,⟨(R u110 Z2150 110),Z6522,(R u110 Z2150 110),(R u110 Z2150 110)⟩,⟨(R u55 Z3219 55),(R Z7342 u128 128),(R u55 Z3219 55),(R u55 Z3219 55)⟩⟩,⟨⟨(R u110 Z704 110),(R Z4406 u56 56),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1510,(R Z5462 u22 22),Z1510,Z1510⟩,⟨Z2389,(R Z6769 u4 4),Z2389,Z2389⟩,⟨Z3508,Z7679,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3784,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z936,Z4648,Z936,Z936⟩,⟨Z1762,(R Z5986 u4 4),Z1762,Z1762⟩,⟨(R (R Z2748 u85 85) u119 119),Z6982,(R (R Z2748 u85 85) u119 119),(R (R Z2748 u85 85) u119 119)⟩⟩,⟨⟨(R Z326 u5 5),(R Z4020 u8 8),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1180,(R (R Z4808 u8 8) u22 22),Z1180,Z1180⟩,⟨Z1958,Z6224,Z1958,Z1958⟩,⟨(R u121 Z2980 121),Z7149,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z586 u4 4) u16 16),Z4260,(R (R Z586 u4 4) u16 16),(R (R Z586 u4 4) u16 16)⟩,⟨(R u91 Z1380 91),(R Z5187 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2200 108),Z6592,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨Z3280,Z7372,Z3280,Z3280⟩⟩,⟨⟨Z738,Z4468,Z738,Z738⟩,⟨Z1538,(R Z5517 u56 56),Z1538,Z1538⟩,⟨Z2443,(R Z6820 u4 4),Z2443,Z2443⟩,⟨Z3563,(R Z7726 u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1014 u4 4) u52 52),Z4688,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨Z1845,(R Z6018 u4 4),Z1845,Z1845⟩,⟨Z2803,Z7013,Z2803,Z2803⟩⟩,⟨⟨Z389,Z4074,Z389,Z389⟩,⟨Z1231,(R Z4843 u8 8),Z1231,Z1231⟩,⟨(R u101 Z1999 101),Z6364,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7233,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R Z4318 u22 22),(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u27 Z1399 27),Z5338,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R u108 Z2271 108) u112 112),(R Z6719 u4 4),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨Z3375,(R Z7521 u128 128),Z3375,Z3375⟩⟩,⟨⟨Z770,Z4522,Z770,Z770⟩,⟨(R u27 Z1554 27),Z5579,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2565 u52 52),(R Z6848 u4 4),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3602,(R Z7795 u128 128),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z180,Z3879,Z180,Z180⟩,⟨(R u116 Z1035 116),Z4724,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6065,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u57 Z2924 57),Z7065,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u65 Z441 65),Z4136,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1249,(R (R Z4886 u8 8) u112 112),Z1249,Z1249⟩,⟨(R Z2063 u112 112),Z6474,(R Z2063 u112 112),(R Z2063 u112 112)⟩,⟨(R u121 Z3149 121),(R Z7264 u128 128),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z665,(R (R Z4356 u22 22) u56 56),Z665,Z665⟩,⟨(R u21 Z1455 21),(R (R Z5424 u22 22) u112 112),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u101 Z2317 101),(R Z6743 u4 4),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3439,Z7635,Z3439,Z3439⟩⟩,⟨⟨(R (R u80 Z828 80) u112 112),Z4558,(R (R u80 Z828 80) u112 112),(R (R u80 Z828 80) u112 112)⟩,⟨(R u91 Z1596 91),(R Z5704 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2587,Z6893,Z2587,Z2587⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3665,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4578,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1621,(R Z5747 u56 56),Z1621,Z1621⟩,⟨(R u116 Z2623 116),Z6907,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z191,Z3899,Z191,Z191⟩,⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R Z4741 u8 8),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53)⟩,⟨(R u37 Z1879 37),Z6072,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2933 121),Z7087,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z462,Z4148,Z462,Z462⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4894 u8 8) u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2106 121),(R Z6492 u128 128),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z3181 u46 46),Z7310,(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z671,(R Z4366 u22 22),Z671,Z671⟩,⟨(R Z1494 u85 85),(R Z5431 u22 22),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u110 Z2375 110),(R Z6752 u4 4),(R u110 Z2375 110),(R u110 Z2375 110)⟩,⟨Z3447,Z7644,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3754,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z921,Z4620,Z921,Z921⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5958 u4 4),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2691 116),Z6951,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨Z295,(R Z3998 u8 8),Z295,Z295⟩,⟨(R Z1146 u85 85),(R Z4783 u8 8),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1904 101),Z6138,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u57 Z2953 57),(R Z7127 u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z511,Z4224,Z511,Z511⟩,⟨Z1350,(R Z5090 u22 22),Z1350,Z1350⟩,⟨(R u108 Z2158 108),Z6538,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R (R Z3259 u119 119) u128 128),Z7350,(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨(R u110 (R u80 Z710 80) 110),Z4418,(R u110 (R u80 Z710 80) 110),(R u110 (R u80 Z710 80) 110)⟩,⟨(R Z1522 u22 22),(R (R Z5488 u22 22) u112 112),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2401,(R (R Z6778 u4 4) u128 128),Z2401,Z2401⟩,⟨Z3515,Z7692,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3811,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z964 91),(R (R Z4658 u56 56) u112 112),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1799,(R Z5994 u4 4),Z1799,Z1799⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z6991 u128 128),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩⟩,⟨⟨Z349,(R Z4030 u8 8),Z349,Z349⟩,⟨(R (R Z1198 u85 85) u119 119),(R Z4820 u8 8),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u37 Z1969 37),Z6256,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7178,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u80 Z592 80),(R Z4288 u112 112),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u91 Z1385 91),(R Z5217 u22 22),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2222,Z6618,Z2222,Z2222⟩,⟨Z3322,Z7501,Z3322,Z3322⟩⟩,⟨⟨(R u80 Z752 80),(R Z4498 u56 56),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1543,Z5529,Z1543,Z1543⟩,⟨(R u121 Z2516 121),(R Z6829 u4 4),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3572,Z7743,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u116 Z1022 116),Z4704,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 Z1850 116),Z6034,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R u55 (R Z2828 u53 53) 55) u56 56),Z7041,(R (R u55 (R Z2828 u53 53) 55) u56 56),(R (R u55 (R Z2828 u53 53) 55) u56 56)⟩⟩,⟨⟨(R u80 Z394 80),(R Z4106 u56 56),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1236,(R (R Z4855 u8 8) u56 56),Z1236,Z1236⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6384,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z3112 57),Z7240,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z628,(R Z4328 u22 22),Z628,Z628⟩,⟨(R u27 Z1404 27),Z5352,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2287 37),(R Z6726 u4 4),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3384,(R Z7530 u128 128),Z3384,Z3384⟩⟩,⟨⟨(R u80 Z808 80),Z4532,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u27 Z1565 27),Z5605,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2573,(R Z6860 u4 4),Z2573,Z2573⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3689,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z878 u85 85),Z4586,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1631 u16 16),Z5752,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u116 Z2674 116),Z6914,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z3974 u8 8),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1134,(R Z4756 u8 8),Z1134,Z1134⟩,⟨(R u101 Z1891 101),Z6090,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2940 121),Z7107,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z478,(R Z4175 u56 56),Z478,Z478⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4902 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2139 u44 44) u46 46),Z6499,(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,⟨(R u110 Z3194 110),(R Z7319 u128 128),(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩,⟨⟨Z688,Z4378,Z688,Z688⟩,⟨(R Z1499 u85 85),(R (R Z5439 u22 22) u56 56),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R u110 Z2379 110) u112 112),(R Z6756 u4 4),(R (R u110 Z2379 110) u112 112),(R (R u110 Z2379 110) u112 112)⟩,⟨Z3463,Z7652,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z927,Z4630,Z927,Z927⟩,⟨Z1728,(R Z5965 u4 4),Z1728,Z1728⟩,⟨(R u116 Z2695 116),Z6971,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z300,(R Z4006 u8 8),Z300,Z300⟩,⟨(R u55 (R u21 Z1152 21) 55),(R (R Z4792 u8 8) u112 112),(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R u101 Z1935 101),Z6170,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u121 Z2973 121),Z7134,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4238 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1357,Z5126,Z1357,Z1357⟩,⟨(R u110 Z2162 110),(R Z6566 u128 128),(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨Z3267,Z7357,Z3267,Z3267⟩⟩,⟨⟨Z714,(R Z4444 u112 112),Z714,Z714⟩,⟨Z1528,(R Z5502 u22 22),Z1528,Z1528⟩,⟨Z2427,(R Z6797 u4 4),Z2427,Z2427⟩,⟨Z3522,Z7700,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3817,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z979 91),(R Z4666 u112 112),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1815,(R Z5998 u4 4),Z1815,Z1815⟩,⟨Z2792,Z6998,Z2792,Z2792⟩⟩,⟨⟨(R u80 Z381 80),(R Z4040 u8 8),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1206,(R Z4826 u8 8),Z1206,Z1206⟩,⟨(R u37 Z1973 37),Z6264,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7205,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u80 Z602 80),(R Z4300 u56 56),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u91 Z1390 91),(R Z5313 u22 22),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2257 108),(R Z6686 u128 128),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3333,Z7507,Z3333,Z3333⟩⟩,⟨⟨(R u80 Z757 80),Z4508,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1547,Z5540,Z1547,Z1547⟩,⟨Z2541,(R Z6836 u4 4),Z2541,Z2541⟩,⟨Z3579,(R Z7762 u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3862,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u116 Z1028 116),(R Z4712 u56 56),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u116 Z1854 116),Z6054,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2898 116),Z7050,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z398,Z4116,Z398,Z398⟩,⟨Z1241,(R (R Z4861 u8 8) u112 112),Z1241,Z1241⟩,⟨Z2053,Z6452,Z2053,Z2053⟩,⟨(R u121 Z3132 121),Z7248,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4342 u22 22) u112 112),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1424 91),Z5372,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2296 37),(R Z6732 u4 4),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3413,Z7541,Z3413,Z3413⟩⟩,⟨⟨(R u80 Z815 80),(R Z4540 u56 56),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u91 Z1580 91),Z5641,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2579 116),(R (R Z6882 u4 4) u128 128),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z904 u22 22),(R Z4596 u112 112),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u80 Z1646 80),(R (R Z5848 u56 56) u112 112),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u116 Z2680 116),Z6923,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z3982 u8 8),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1138,(R (R Z4764 u8 8) u56 56),Z1138,Z1138⟩,⟨(R u101 Z1895 101),Z6106,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2944 121),Z7113,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z497,Z4186,Z497,Z497⟩,⟨Z1319,(R Z4956 u22 22),Z1319,Z1319⟩,⟨(R u108 Z2145 108),Z6504,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u110 Z3204 110),Z7335,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R u110 (R u80 Z701 80) 110),(R Z4394 u112 112),(R u110 (R u80 Z701 80) 110),(R u110 (R u80 Z701 80) 110)⟩,⟨Z1504,(R (R Z5450 u22 22) u56 56),Z1504,Z1504⟩,⟨Z2385,(R Z6765 u4 4),Z2385,Z2385⟩,⟨Z3491,Z7662,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3780,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z933,Z4642,Z933,Z933⟩,⟨Z1759,(R Z5976 u4 4),Z1759,Z1759⟩,⟨(R u116 Z2699 116),Z6977,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z4014 u8 8),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u55 Z1158 55),(R (R Z4801 u8 8) u22 22),(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R u110 (R u101 Z1939 101) 110),Z6198,(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨(R u121 Z2977 121),Z7142,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4252,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1377 27),(R Z5168 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2193 u44 44),Z6589,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3274,Z7365,Z3274,Z3274⟩⟩,⟨⟨Z724,Z4460,Z724,Z724⟩,⟨Z1533,Z5509,Z1533,Z1533⟩,⟨(R Z2432 u112 112),(R (R Z6805 u4 4) u128 128),(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3546,Z7709,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z87,Z3823,Z87,Z87⟩,⟨Z1000,Z4674,Z1000,Z1000⟩,⟨(R (R (R Z1842 u4 4) u44 44) u52 52),(R Z6010 u4 4),(R (R (R Z1842 u4 4) u44 44) u52 52),(R (R (R Z1842 u4 4) u44 44) u52 52)⟩,⟨Z2800,Z7006,Z2800,Z2800⟩⟩,⟨⟨Z386,Z4052,Z386,Z386⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),(R Z4836 u8 8),(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨(R u101 Z1988 101),Z6356,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R Z3074 u52 52),Z7228,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u108 Z606 108),Z4312,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u27 Z1396 27),Z5327,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2264 108),(R Z6714 u4 4),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3341,Z7514,Z3341,Z3341⟩⟩,⟨⟨Z764,Z4516,Z764,Z764⟩,⟨Z1551,(R Z5569 u112 112),Z1551,Z1551⟩,⟨(R Z2562 u52 52),(R Z6843 u4 4),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3595,(R Z7775 u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z174,Z3868,Z174,Z174⟩,⟨Z1032,(R Z4719 u56 56),Z1032,Z1032⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6062,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u57 Z2916 57),Z7058,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z417 1),(R Z4131 u22 22),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1245,(R Z4881 u8 8),Z1245,Z1245⟩,⟨Z2060,Z6460,Z2060,Z2060⟩,⟨(R u121 Z3142 121),(R Z7256 u128 128),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4352 u22 22),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1428 91),(R Z5421 u22 22),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u110 (R u101 Z2311 101) 110),(R Z6738 u4 4),(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨Z3434,(R Z7565 u128 128),Z3434,Z3434⟩⟩,⟨⟨(R (R u80 Z825 80) u112 112),Z4548,(R (R u80 Z825 80) u112 112),(R (R u80 Z825 80) u112 112)⟩,⟨(R u91 Z1590 91),Z5662,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2584,Z6890,Z2584,Z2584⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3713,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z909 u22 22),(R Z4608 u56 56),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5954 u4 4),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2686 116),Z6947,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z285,(R (R Z3991 u8 8) u22 22),Z285,Z285⟩,⟨(R Z1142 u85 85),(R Z4776 u8 8),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1899 101),Z6130,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2948 57),Z7119,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z507,Z4200,Z507,Z507⟩,⟨Z1330,(R Z5052 u56 56),Z1330,Z1330⟩,⟨(R u110 (R u108 Z2154 108) 110),(R Z6530 u128 128),(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,⟨Z3221,Z7343,Z3221,Z3221⟩⟩,⟨⟨(R u110 Z706 110),(R Z4408 u56 56),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1512,(R Z5467 u22 22),Z1512,Z1512⟩,⟨Z2392,(R Z6770 u4 4),Z2392,Z2392⟩,⟨Z3509,(R Z7681 u128 128),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3786,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u27 Z938 27),(R Z4650 u112 112),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1763,(R Z5989 u4 4),Z1763,Z1763⟩,⟨Z2753,Z6983,Z2753,Z2753⟩⟩,⟨⟨Z334,(R (R Z4022 u8 8) u112 112),Z334,Z334⟩,⟨Z1182,(R (R (R Z4809 u8 8) u22 22) u56 56),Z1182,Z1182⟩,⟨(R u37 Z1959 37),Z6238,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2981 121),(R Z7151 u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R (R Z587 u4 4) u16 16) u44 44),Z4268,(R (R (R Z587 u4 4) u16 16) u44 44),(R (R (R Z587 u4 4) u16 16) u44 44)⟩,⟨(R u91 Z1381 91),(R Z5188 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2201 108),(R Z6598 u128 128),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3283,Z7374,Z3283,Z3283⟩⟩,⟨⟨Z739,Z4470,Z739,Z739⟩,⟨Z1539,Z5518,Z1539,Z1539⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),(R Z6821 u4 4),(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3564,Z7733,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3833,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1016,Z4692,Z1016,Z1016⟩,⟨(R u108 Z1846 108),(R (R Z6025 u4 4) u128 128),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2804,(R Z7015 u128 128),Z2804,Z2804⟩⟩,⟨⟨(R u80 Z390 80),Z4080,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1232,(R (R Z4845 u8 8) u56 56),Z1232,Z1232⟩,⟨(R Z2009 u119 119),Z6366,(R Z2009 u119 119),(R Z2009 u119 119)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7235,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z618,(R Z4320 u22 22),Z618,Z618⟩,⟨(R u27 Z1400 27),Z5339,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R u108 Z2272 108) u112 112),(R Z6720 u4 4),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨Z3376,Z7522,Z3376,Z3376⟩⟩,⟨⟨Z776,Z4524,Z776,Z776⟩,⟨(R u27 Z1558 27),(R Z5582 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2567 u52 52),(R Z6851 u4 4),(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3603,Z7809,Z3603,Z3603⟩⟩⟩,⟨⟨⟨Z186,Z3880,Z186,Z186⟩,⟨Z1036,Z4726,Z1036,Z1036⟩,⟨(R u108 Z1862 108),Z6066,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u57 Z2926 57),(R Z7067 u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4140,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1250,(R (R Z4887 u8 8) u112 112),Z1250,Z1250⟩,⟨(R u57 Z2067 57),Z6482,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z3155,Z7267,Z3155,Z3155⟩⟩,⟨⟨Z666,(R Z4358 u22 22),Z666,Z666⟩,⟨Z1470,(R Z5425 u22 22),Z1470,Z1470⟩,⟨(R u101 Z2320 101),(R Z6745 u4 4),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3441,Z7638,Z3441,Z3441⟩⟩,⟨⟨(R (R u80 Z829 80) u112 112),(R Z4562 u112 112),(R (R u80 Z829 80) u112 112),(R (R u80 Z829 80) u112 112)⟩,⟨(R u91 Z1597 91),(R Z5721 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2592,Z6896,Z2592,Z2592⟩,Z3654⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32363 ok32363)
