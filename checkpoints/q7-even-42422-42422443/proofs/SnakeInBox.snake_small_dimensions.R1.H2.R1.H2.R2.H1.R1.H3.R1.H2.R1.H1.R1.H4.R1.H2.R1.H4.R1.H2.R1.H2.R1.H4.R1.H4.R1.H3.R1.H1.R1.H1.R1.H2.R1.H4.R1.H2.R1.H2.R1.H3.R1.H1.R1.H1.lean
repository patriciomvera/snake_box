import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s36398 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 8781641067768174051376) (lf 57349)) (node (lf 15503515811) (lf 1035945575126450262) (lf 15503515811) (lf 15503515811)) (node (lf 876611) (lf 98415417606152) (lf 876611) (lf 876611)) (node (lf 110621361574202983892762670) (lf 76971182768140) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 92919001325701) (lf 3539325) (lf 9445732873716808532038) (lf 92919001325701)) (node (lf 7449485359) (lf 837764098355052588) (lf 7449485359) (lf 7449485359)) (node (lf 12618104422856248573974) (lf 140754065293326) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16443547829) (lf 8707863078881247084556) (lf 16443547829) (lf 16443547829))) (node (node (lf 5838659603) (lf 774704907143184412) (lf 5838659603) (lf 5838659603)) (node (lf 1466519) (lf 8486258964412544385052) (lf 1466519) (lf 1466519)) (node (lf 139103322218653) (lf 135805658841156) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304358756543) (lf 1071977664975962126) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 122606218076311) (lf 1135014320159031342) (lf 122606218076311) (lf 122606218076311)) (node (lf 95509714830349899516968988) (lf 1008916278968844328) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 134155788370084) (lf 8117261021547782684680) (lf 134155788370084) (lf 134155788370084)) (node (lf 3211535) (lf 9445525689442251440164) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1138823) (lf 3342673) (lf 990900775847247932) (lf 1138823)) (node (lf 101716705222821) (lf 1135032459752079460) (lf 101716705222821) (lf 101716705222821)) (node (lf 1925259) (lf 76969236611084) (lf 1925259) (lf 1925259)) (node (lf 8657952849) (lf 9445426597056309575692) (lf 8657952849) (lf 8657952849))) (node (node (lf 147337511141389) (lf 107213659177000) (lf 8781713149551467921500) (lf 147337511141389)) (node (lf 35737416622125) (lf 1008908580776837178) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711868617) (lf 98417297195044) (lf 16711868617) (lf 16711868617)) (node (lf 2056315) (lf 1153006175592333326) (lf 2056315) (lf 2056315))) (node (node (lf 1261038683667218440) (lf 1135014318951071772) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 3825541145) (lf 900822190524940316) (lf 3825541145) (lf 3825541145)) (node (lf 105785658223678075989245982) (lf 135804450734160) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 8658083937) (lf 792718200839471130) (lf 8658083937) (lf 8658083937))) (node (node (lf 6510092317) (lf 1026922978950807610) (lf 6510092317) (lf 6510092317)) (node (lf 12819226783) (lf 8264952087519248678956) (lf 12819226783) (lf 12819226783)) (node (lf 843877) (lf 7305703361494888349704) (lf 843877) (lf 843877)) (node (lf 3178785) (lf 891802891542118436) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630618117) (lf 3211615) (lf 1153051255569743932) (lf 4630618117)) (node (lf 1342130966965370924) (lf 864776900026302492) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 7449731087) (lf 990890333708189708) (lf 7449731087) (lf 7449731087)) (node (lf 2007267) (lf 8781442889593360089100) (lf 2007267) (lf 2007267))) (node (node (lf 97316510998665) (lf 123154967126112) (lf 97316510998665) (lf 97316510998665)) (node (lf 106114751766673) (lf 1135023663994601556) (lf 106114751766673) (lf 106114751766673)) (node (lf 1117015867253129368) (lf 1153018270220443696) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2072701) (lf 999895880608120846) (lf 2072701) (lf 2072701))) (node (node (lf 10404369013426501148690) (lf 878297596123529256) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4228341787) (lf 9371909845535072895004) (lf 4228341787) (lf 4228341787)) (node (lf 6510338129) (lf 1071978764487606323) (lf 6510338129) (lf 6510338129)) (node (lf 141304358969537) (lf 1153006175592611866) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 55528894341157) (lf 1035935129564659776) (lf 55528894341157) (lf 55528894341157)) (node (lf 1153027620231119024) (lf 8264979113515059462196) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 876643) (lf 74772159954952) (lf 876643) (lf 876643)) (node (lf 3440943) (lf 9445732855025110859812) (lf 3440943) (lf 3440943)))) (node (node (node (lf 11208302727) (lf 3424627) (lf 1153042459476590660) (lf 11208302727)) (node (lf 33538393350157) (lf 1026907586123563038) (lf 33538393350157) (lf 33538393350157)) (node (lf 12544308438262509879364) (lf 12013043726) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8121131093) (lf 1152998479011282956) (lf 8121131093) (lf 8121131093))) (node (node (lf 14161240211) (lf 864774700667502616) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025198314593337380) (lf 9150395792063801491480) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967070875) (lf 140746078781491) (lf 14967070875) (lf 14967070875)) (node (lf 139104664527069) (lf 129749620391950) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 4093878285) (lf 878300894926897196) (lf 4093878285) (lf 4093878285)) (node (lf 33539064438813) (lf 900822190659158046) (lf 33539064438813) (lf 33539064438813)) (node (lf 15772475619) (lf 738665108095483912) (lf 15772475619) (lf 15772475619)) (node (lf 3318163) (lf 1153006175592775706) (lf 3318163) (lf 3318163))) (node (node (lf 125906229502117) (lf 136352865214584) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027664488512300269574) (lf 9372062987713613070400) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139104127590605) (lf 1152996279988125704) (lf 139104127590605) (lf 139104127590605)) (node (lf 3178813) (lf 1062946276330995760) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 155655) (lf 3342663) (lf 9445732861622180626480) (lf 155655)) (node (lf 8486285992611741450374) (lf 1135024766928781398) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679555) (lf 98415418048520) (lf 1679555) (lf 1679555)) (node (lf 1144045712696983726) (lf 1071933684510212108) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 110512261243017) (lf 3441023) (lf 1062970465587003472) (lf 110512261243017)) (node (lf 7449468943) (lf 1116987275252531244) (lf 7449468943) (lf 7449468943)) (node (lf 14967038103) (lf 98416626008090) (lf 14967038103) (lf 14967038103)) (node (lf 974951) (lf 9445795892225754628108) (lf 974951) (lf 974951))) (node (node (lf 10671562903) (lf 837755301926486044) (lf 10671562903) (lf 10671562903)) (node (lf 1368215) (lf 6862963500321660567580) (lf 1368215) (lf 1368215)) (node (lf 9298167940976811344028) (lf 135802974240838) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9445881521099734106334) (lf 1071986461069115406) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 999903581552459926) (lf 864790093830291508) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228341807) (lf 8265096200508301541416) (lf 4228341807) (lf 4228341807)) (node (lf 7449927779) (lf 9445426594857286320136) (lf 7449927779) (lf 7449927779)) (node (lf 3326223) (lf 990882084149493796) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204363) (lf 3490133) (lf 120952453726268) (lf 1204363)) (node (lf 6789194545579406164104) (lf 1135033563021803622) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15906480269) (lf 806229005090111500) (lf 15906480269) (lf 15906480269)) (node (lf 892977) (lf 738667310071709708) (lf 892977) (lf 892977))) (node (node (lf 112711552868493) (lf 107214061830190) (lf 9445804952201567518828) (lf 112711552868493)) (node (lf 4362477615) (lf 1008911879311720512) (lf 4362477615) (lf 4362477615)) (node (lf 16711950549) (lf 96761050193968) (lf 16711950549) (lf 16711950549)) (node (lf 8523833403) (lf 891802890870751246) (lf 8523833403) (lf 8523833403))) (node (node (lf 1253513) (lf 783713205909569566) (lf 1253513) (lf 1253513)) (node (lf 12416622745) (lf 9298023790048298139676) (lf 12416622745) (lf 12416622745)) (node (lf 140202699579551) (lf 129750358917200) (lf 140202699579551) (lf 140202699579551)) (node (lf 8658067553) (lf 8117360110635189665818) (lf 8658067553) (lf 8658067553))) (node (node (lf 1297089473536049180) (lf 1135014320964337722) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 35738356260913) (lf 8264979109117012951084) (lf 35738356260913) (lf 35738356260913)) (node (lf 843817) (lf 8707655911099364409352) (lf 843817) (lf 843817)) (node (lf 3326241) (lf 8781541981979301953572) (lf 3326241) (lf 3326241)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 999907975236206660) (lf 11074084997)) (node (lf 3288703013) (lf 1035913685866692636) (lf 3288703013) (lf 3288703013)) (node (lf 184724396580942) (lf 1062947927746248716) (lf 184724396580942) (lf 184724396580942)) (node (lf 2023651) (lf 76971183144972) (lf 2023651) (lf 2023651))) (node (node (lf 11812348044) (lf 126456924602470) (lf 11812348044) (lf 11812348044)) (node (lf 864788446912544912) (lf 1035951069262037088) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6241869907) (lf 12013043772) (lf 6241869907) (lf 6241869907)) (node (lf 70926889361469) (lf 4563894286) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 120409073901723) (lf 109962438205480) (lf 120409073901723) (lf 120409073901723)) (node (lf 104466155454618) (lf 9150611967044938924060) (lf 104466155454618) (lf 104466155454618)) (node (lf 8657838173) (lf 5682227753418909384712) (lf 8657838173) (lf 8657838173)) (node (lf 141304224555201) (lf 999883785980379162) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 88255274414894044026257412) (lf 1135014321366990912) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140750441873584) (lf 1035937877538422836) (lf 140750441873584) (lf 140750441873584)) (node (lf 16846266603) (lf 1071931485487398920) (lf 16846266603) (lf 16846266603)) (node (lf 3309873) (lf 96761587138608) (lf 3309873) (lf 3309873)))) (node (node (node (lf 891803995751907463) (lf 3375481) (lf 1071986461069115460) (lf 891803995751907463)) (node (lf 59926403915789) (lf 774711504548495400) (lf 59926403915789) (lf 59926403915789)) (node (lf 1745107) (lf 5369126926) (lf 1745107) (lf 1745107)) (node (lf 8389566517) (lf 8707754992490189996044) (lf 8389566517) (lf 8389566517))) (node (node (lf 14295474329) (lf 1008889888743620632) (lf 14295474329) (lf 14295474329)) (node (lf 16443154597) (lf 6862900449926877265948) (lf 16443154597) (lf 16443154597)) (node (lf 1810525) (lf 108856349327411) (lf 1810525) (lf 1810525)) (node (lf 1139548161054703836) (lf 990900775847247886) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10537361549) (lf 1026915282369413164) (lf 10537361549) (lf 10537361549)) (node (lf 35738221977629) (lf 9371954882630858309662) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876069) (lf 74772159512584) (lf 1876069) (lf 1876069)) (node (lf 3383707) (lf 8707863086577828479002) (lf 3383707) (lf 3383707))) (node (node (lf 8412490009117514285188) (lf 139651400097918) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127007486189767) (lf 1035953272043389028) (lf 127007486189767) (lf 127007486189767)) (node (lf 1135037413930598604) (lf 9445723832432693313544) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3350935) (lf 8117459201921619902512) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548883) (lf 3260747) (lf 108856349327420) (lf 548883)) (node (lf 3288670245) (lf 1117015865977405536) (lf 3288670245) (lf 3288670245)) (node (lf 1695939) (lf 74774777298952) (lf 1695939) (lf 1695939)) (node (lf 9372022478413690945710) (lf 693631312455745548) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7379454317793297612932) (lf 83572548526104) (lf 1071978764487606352) (lf 7379454317793297612932)) (node (lf 104465417232550) (lf 1135002773273673774) (lf 104465417232550) (lf 104465417232550)) (node (lf 9076798001593970114710) (lf 990890334647713818) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023655) (lf 84666422083598) (lf 2023655) (lf 2023655))) (node (node (lf 14429642899) (lf 109961632899100) (lf 14429642899) (lf 14429642899)) (node (lf 1515577) (lf 7084333436405832597532) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 1112511167039520838) (lf 1826911) (lf 1826911)) (node (lf 2105473) (lf 738675005310926874) (lf 2105473) (lf 2105473))) (node (node (lf 2080612377) (lf 1008905281906409524) (lf 2080612377) (lf 2080612377)) (node (lf 8523341855) (lf 9298167911833444024360) (lf 8523341855) (lf 8523341855)) (node (lf 6912794663) (lf 7305649318299359805448) (lf 6912794663) (lf 6912794663)) (node (lf 3408153) (lf 1153011673150750756) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597587) (lf 3490135) (lf 140746078945340) (lf 1597587)) (node (lf 828759099802173576) (lf 1144050654123114616) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 6376005711) (lf 135799081762828) (lf 6376005711) (lf 6376005711)) (node (lf 1056849) (lf 8781388846397831544844) (lf 1056849) (lf 1056849))) (node (node (lf 7527046280383705464964) (lf 107214867136570) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215908654132681343016) (lf 116561655496788) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16711852185) (lf 1112497971423395888) (lf 16711852185) (lf 16711852185)) (node (lf 16980599003) (lf 1062939679260966926) (lf 16980599003) (lf 16980599003))) (node (node (lf 32437673631771) (lf 109964250300446) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711688377) (lf 1026930676673052700) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918371161129118) (lf 130849870561360) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 8658034753) (lf 9445525683944693301274) (lf 8658034753) (lf 8658034753))) (node (node (lf 11208532131) (lf 109964250579008) (lf 11208532131) (lf 11208532131)) (node (lf 4362575921) (lf 9298023798844391161900) (lf 4362575921) (lf 4362575921)) (node (lf 8120999977) (lf 891787497708158984) (lf 8120999977) (lf 8120999977)) (node (lf 3309861) (lf 1062939679261327396) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3309933) (lf 120952453726276) (lf 1105927)) (node (lf 4094009381) (lf 756691608480841758) (lf 4094009381) (lf 4094009381)) (node (lf 14295916691) (lf 1112519959240359948) (lf 14295916691) (lf 14295916691)) (node (lf 2056371) (lf 1071933684510588940) (lf 2056371) (lf 2056371))) (node (node (lf 1812127763) (lf 138551552508028) (lf 1812127763) (lf 1812127763)) (node (lf 483379) (lf 1035953268285292644) (lf 483379) (lf 483379)) (node (lf 6107586587) (lf 12013142076) (lf 6107586587) (lf 6107586587)) (node (lf 114852675792889672121417788) (lf 122052099407886) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8043618172539877081226) (lf 1026913083346157608) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1126004372998078618) (lf 9150341752166807830558) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 17248821471) (lf 7305541231908302716936) (lf 17248821471) (lf 17248821471)) (node (lf 9482770506747171569856) (lf 891797393983979546) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 99517413499043) (lf 117661167542358) (lf 99517413499043) (lf 99517413499043)) (node (lf 1728707) (lf 1035937877941076026) (lf 1728707) (lf 1728707)) (node (lf 8389501035) (lf 8191246156226359771144) (lf 8389501035) (lf 8389501035)) (node (lf 3522869) (lf 999895880608219184) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1188972292462395396) (lf 3506553) (lf 999907975236288582) (lf 1188972292462395396)) (node (lf 130304007577741) (lf 864783497096069160) (lf 130304007577741) (lf 130304007577741)) (node (lf 2007253) (lf 120958292295694) (lf 2007253) (lf 2007253)) (node (lf 16980582645) (lf 999876089399083020) (lf 16980582645) (lf 16980582645))) (node (node (lf 810733705035399300) (lf 1116976279800709144) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 93696104730989123072213014) (lf 9150296715071022415900) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725987057693) (lf 7986610244) (lf 68725987057693) (lf 68725987057693)) (node (lf 115457138711704186634747966) (lf 1153030364848504846) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 120956816408716) (lf 1135014320024813612) (lf 120956816408716) (lf 120956816408716)) (node (lf 68723839311901) (lf 900814494748737576) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693605) (lf 1071931485486956552) (lf 7315693605) (lf 7315693605)) (node (lf 3326217) (lf 792723698397610020) (lf 3326217) (lf 3326217))) (node (node (lf 3154452519) (lf 1026937276360065108) (lf 3154452519) (lf 3154452519)) (node (lf 7896134315035445444742) (lf 9150621011627589025888) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9298226494919463764140) (lf 8781713103371979554824) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3473729) (lf 9445624775231123537968) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 129749620391996) (lf 1138821)) (node (lf 89462576903014139050622984) (lf 1144037463741677664) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1794243) (lf 1062947927477813256) (lf 1794243) (lf 1794243)) (node (lf 7449976881) (lf 8117261023746805940236) (lf 7449976881) (lf 7449976881))) (node (node (lf 1269899) (lf 107212853870620) (lf 1153052355081388112) (lf 1269899)) (node (lf 1071961176731410598) (lf 1008905282241953844) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14430150809) (lf 1071941381091909658) (lf 14430150809) (lf 14430150809)) (node (lf 17249018101) (lf 990876586591076366) (lf 17249018101) (lf 17249018101))) (node (node (lf 7895918115861830975622) (lf 1026906486276390940) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639541) (lf 7084360458003596869660) (lf 8120639541) (lf 8120639541)) (node (lf 69825364451415) (lf 1071965570347876403) (lf 69825364451415) (lf 69825364451415)) (node (lf 70927023841345) (lf 8191093043734633545754) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 6509813785) (lf 1135006071473012788) (lf 6509813785) (lf 6509813785)) (node (lf 17114341567) (lf 7084333445201925619756) (lf 17114341567) (lf 17114341567)) (node (lf 1108016365720846502) (lf 8707601867903835865096) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3244315) (lf 999889283538518052) (lf 3244315) (lf 3244315)))) (node (node (node (lf 872488965) (lf 3244381) (lf 1153042459476590652) (lf 872488965)) (node (lf 7181131821) (lf 756690508969213980) (lf 7181131821) (lf 7181131821)) (node (lf 7449731143) (lf 76971183071244) (lf 7449731143) (lf 7449731143)) (node (lf 1007733) (lf 792710505600253964) (lf 1007733) (lf 1007733))) (node (node (lf 1216014782356905990) (lf 13423370384) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 97318524493969) (lf 136352864796792) (lf 97318524493969) (lf 97318524493969)) (node (lf 16711753881) (lf 990890336124108848) (lf 16711753881) (lf 16711753881)) (node (lf 17114816699) (lf 96761587040270) (lf 17114816699) (lf 17114816699))) (node (node (lf 10404224882845128286226) (lf 1116979578335592478) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 9150449853405299277976) (lf 8412670146501176623132) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332690051153) (lf 999920075568562268) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304359002361) (lf 990876586591354906) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1351717) (lf 1008911878976176192) (lf 1351717) (lf 1351717)) (node (lf 96718788228421268288241712) (lf 9371954890327439704108) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7315742819) (lf 1062924286098374664) (lf 7315742819) (lf 7315742819)) (node (lf 3244331) (lf 8707854084876131860516) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2617368583) (lf 3457393) (lf 140746078945348) (lf 2617368583)) (node (lf 7315365933) (lf 864777999537930270) (lf 7315365933) (lf 7315365933)) (node (lf 8043744303020015894674) (lf 98417296834574) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9224480056518695862450) (lf 990868890010025996) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1269907) (lf 711652313336627224) (lf 1269907) (lf 1269907)) (node (lf 1532083) (lf 1144050654458658936) (lf 1532083) (lf 1532083)) (node (lf 16846135515) (lf 135804450734140) (lf 16846135515) (lf 16846135515)) (node (lf 139105067180253) (lf 108856349327374) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6241361947) (lf 1116999921246863400) (lf 6241361947) (lf 6241361947)) (node (lf 68723839311931) (lf 8264916051025648255006) (lf 68723839311931) (lf 68723839311931)) (node (lf 7181475939) (lf 8707493781512778776584) (lf 7181475939) (lf 7181475939)) (node (lf 3162371) (lf 990876586591518746) (lf 3162371) (lf 3162371))) (node (node (lf 125905692598437) (lf 125357748936804) (lf 125905692598437) (lf 125905692598437)) (node (lf 1459221259480481796) (lf 9298167925027583557696) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8389500973) (lf 990866690986868744) (lf 8389500973) (lf 8389500973)) (node (lf 3506487) (lf 891809487940780080) (lf 3506487) (lf 3506487)))) (node (node (node (lf 92919001325703) (lf 3375485) (lf 8191345269503022563398) (lf 92919001325703)) (node (lf 129753983254668) (lf 1116985076229275688) (lf 129753983254668) (lf 129753983254668)) (node (lf 52232641372183) (lf 129750358917134) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980549861) (lf 8191345237617185357836) (lf 16980549861) (lf 16980549861))) (node (node (lf 954862087519223940) (lf 711654512359882780) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1515671) (lf 7822176177757792567324) (lf 1515671) (lf 1515671)) (node (lf 12839492374438441861148) (lf 122057803939908) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304358985967) (lf 130849266335758) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 2080563215) (lf 109964250431534) (lf 2080563215) (lf 2080563215)) (node (lf 68723570745373) (lf 8412499016312405999656) (lf 68723570745373) (lf 68723570745373)) (node (lf 130307497681061) (lf 693629113432489992) (lf 130307497681061) (lf 130307497681061)) (node (lf 3260685) (lf 8117360116132747804708) (lf 3260685) (lf 3260685))) (node (node (lf 11745435815) (lf 1135023667417153620) (lf 11745435815) (lf 11745435815)) (node (lf 13490503816) (lf 9150621013826612281444) (lf 13490503816) (lf 13490503816)) (node (lf 7449960495) (lf 792710503452491788) (lf 7449960495) (lf 7449960495)) (node (lf 3195205) (lf 1071953475720052784) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 9445723854422925869104) (lf 155653)) (node (lf 11745419399) (lf 1117010364661170262) (lf 11745419399) (lf 11745419399)) (node (lf 876635) (lf 806229004821676040) (lf 876635) (lf 876635)) (node (lf 140203773485287) (lf 990868890009583628) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 92919001391241) (lf 3359103) (lf 9445795924111591833670) (lf 92919001391241)) (node (lf 61026184060943) (lf 864785696119324716) (lf 61026184060943) (lf 61026184060943)) (node (lf 14967038163) (lf 806234503587856410) (lf 14967038163) (lf 14967038163)) (node (lf 16443416757) (lf 8781650055176219508748) (lf 16443416757) (lf 16443416757))) (node (node (lf 5838725143) (lf 878296495806578716) (lf 5838725143) (lf 5838725143)) (node (lf 1564839) (lf 9150341751067296202780) (lf 1564839) (lf 1564839)) (node (lf 139103053717661) (lf 140749501890628) (lf 139103053717661) (lf 139103053717661)) (node (lf 140204578824415) (lf 1153042459476590606) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 122608365592731) (lf 1144009972192886830) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362592315) (lf 1026930677478359080) (lf 4362592315) (lf 4362592315)) (node (lf 1099008066820260004) (lf 8191047997842755108872) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3244303) (lf 90164517371940) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204359) (lf 3375445) (lf 1062958370958917692) (lf 1204359)) (node (lf 97318121808009) (lf 1135032463510175844) (lf 97318121808009) (lf 97318121808009)) (node (lf 8634058124478226382986) (lf 98415686041612) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8657952817) (lf 738667308729532428) (lf 8657952817) (lf 8657952817))) (node (node (lf 1206988891270258692) (lf 107213927612460) (lf 9445795936206219739228) (lf 1206988891270258692)) (node (lf 3288719405) (lf 1116994971833925690) (lf 3288719405) (lf 3288719405)) (node (lf 14430052505) (lf 990890335318802468) (lf 14430052505) (lf 14430052505)) (node (lf 8523849851) (lf 792723697592205326) (lf 8523849851) (lf 8523849851))) (node (node (lf 10268893321) (lf 1144021518205829148) (lf 10268893321) (lf 10268893321)) (node (lf 8120639513) (lf 8264979100320919928860) (lf 8120639513) (lf 8120639513)) (node (lf 123710025162911) (lf 122057803939920) (lf 123710025162911) (lf 123710025162911)) (node (lf 8658083905) (lf 792718201376342042) (lf 8658083905) (lf 8658083905))) (node (node (lf 6510092313) (lf 1026927929907249210) (lf 6510092313) (lf 6510092313)) (node (lf 17114325167) (lf 9297969755648862617644) (lf 17114325167) (lf 17114325167)) (node (lf 8121016421) (lf 792708306576998408) (lf 8121016421) (lf 8121016421)) (node (lf 3211553) (lf 8117459195324550135844) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630814725) (lf 3277151) (lf 1153052355081388092) (lf 4630814725)) (node (lf 1342130966965354530) (lf 963856091828633628) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14966972615) (lf 1112510063635562508) (lf 14966972615) (lf 14966972615)) (node (lf 2007251) (lf 9445525676248111906828) (lf 2007251) (lf 2007251))) (node (node (lf 96766755176584) (lf 123158389719136) (lf 96766755176584) (lf 96766755176584)) (node (lf 106114751733905) (lf 1008923973939626070) (lf 106114751733905) (lf 106114751733905)) (node (lf 1117015867118911640) (lf 1153019922709741616) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 68727731888189) (lf 1062946276330831886) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 102815008792731) (lf 878300894658461736) (lf 102815008792731) (lf 102815008792731)) (node (lf 8254873627) (lf 8412724189696705167388) (lf 8254873627) (lf 8254873627)) (node (lf 8657838175) (lf 1112519964743286878) (lf 8657838175) (lf 8657838175)) (node (lf 141304358772929) (lf 891797393312874522) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 88253503491431971867082756) (lf 1116998270033264704) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140750441922744) (lf 9297996781644673400884) (lf 140750441922744) (lf 140750441922744)) (node (lf 1007723) (lf 990866690986770440) (lf 1007723) (lf 1007723)) (node (lf 3178801) (lf 8781713118765142343716) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13355786375) (lf 3506547) (lf 1062971565098647620) (lf 13355786375)) (node (lf 59927477755949) (lf 1116979578671136798) (lf 59927477755949) (lf 59927477755949)) (node (lf 1531287651155091538) (lf 16576446478) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 8121131061) (lf 891789697402585100) (lf 8121131061) (lf 8121131061))) (node (node (lf 12147957907) (lf 878307490654584856) (lf 12147957907) (lf 12147957907)) (node (lf 11363716799950966136882) (lf 6198817663272125448220) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14698569883) (lf 140749501890620) (lf 14698569883) (lf 14698569883)) (node (lf 1153060609606975724) (lf 130849266237454) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6241361933) (lf 878304193461829676) (lf 6241361933) (lf 6241361933)) (node (lf 68723570860077) (lf 8412553054010376405022) (lf 68723570860077) (lf 68723570860077)) (node (lf 15504007331) (lf 74770817335304) (lf 15504007331) (lf 15504007331)) (node (lf 3416479) (lf 8191345245313766752282) (lf 3416479) (lf 3416479))) (node (node (lf 125906229436549) (lf 138551888011388) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736546106338197510) (lf 9372081002112122585152) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104127590573) (lf 8191345235418162102280) (lf 139104127590573) (lf 139104127590573)) (node (lf 3195197) (lf 1071953475719954480) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 286727) (lf 3162443) (lf 8781713125362212110384) (lf 286727)) (node (lf 1384489) (lf 1026943869671735392) (lf 1384489) (lf 1384489)) (node (lf 1794253) (lf 891811141637423112) (lf 1794253) (lf 1794253)) (node (lf 1076488969238724782) (lf 1152998479010840588) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 6198790635083801870468) (lf 3539327) (lf 1071977664975962192) (lf 6198790635083801870468)) (node (lf 91277957943850287122137102) (lf 1135001673762045996) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14430036119) (lf 891811142845382682) (lf 14430036119) (lf 14430036119)) (node (lf 974935) (lf 9445804899425009385484) (lf 974935) (lf 974935))) (node (node (lf 10268893319) (lf 878304192388087836) (lf 10268893319) (lf 10268893319)) (node (lf 2023591) (lf 7084324429206577840156) (lf 2023591) (lf 2023591)) (node (lf 9298167940976811278492) (lf 990900781685899334) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 9445881521099734106302) (lf 1153051255569743886) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 122058542669978) (lf 878307492533633076) (lf 122058542669978) (lf 122058542669978)) (node (lf 8523341883) (lf 9298113868637915480104) (lf 8523341883) (lf 8523341883)) (node (lf 6913024071) (lf 6493992579054663139336) (lf 6913024071) (lf 6913024071)) (node (lf 3391763) (lf 999889283538452516) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1335435) (lf 3359063) (lf 122052099571772) (lf 1335435)) (node (lf 828759099802173604) (lf 1144040762276560998) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 129757137707148) (lf 1112473779751305228) (lf 129757137707148) (lf 129757137707148)) (node (lf 8657936465) (lf 8117306059743079727116) (lf 8657936465) (lf 8657936465))) (node (node (lf 112711552966797) (lf 98965711314996) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288703017) (lf 1116998270368809024) (lf 3288703017) (lf 3288703017)) (node (lf 15101239449) (lf 98418102337584) (lf 15101239449) (lf 15101239449)) (node (lf 8255266875) (lf 90165322481678) (lf 8255266875) (lf 8255266875))) (node (node (lf 1515673) (lf 837756401438113822) (lf 1515673) (lf 1515673)) (node (lf 16711622837) (lf 954873082634993692) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918371161194702) (lf 135805524607056) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 8658067521) (lf 8191147086930162090010) (lf 8658067521) (lf 8658067521))) (node (node (lf 1297089473536032792) (lf 1144016569262653498) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 8657575999) (lf 9297996777246626889772) (lf 8657575999) (lf 8657575999)) (node (lf 8121016361) (lf 8781442887394336833544) (lf 8121016361) (lf 8121016361)) (node (lf 3178789) (lf 9445624768634053771300) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1155205) (lf 3178861) (lf 1062958370958917700) (lf 1155205)) (node (lf 4094042157) (lf 1116978479159509020) (lf 4094042157) (lf 4094042157)) (node (lf 5839167571) (lf 1112518859728715788) (lf 5839167571) (lf 5839167571)) (node (lf 2023603) (lf 990868890009960460) (lf 2023603) (lf 2023603))) (node (node (lf 11812348040) (lf 136349106659448) (lf 11812348040) (lf 11812348040)) (node (lf 864788446912512144) (lf 1117015862554853472) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 8255152219) (lf 16576446524) (lf 8255152219) (lf 8255152219)) (node (lf 68726792364093) (lf 108856349261838) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6862900449933387776138) (lf 109964250382376) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 137451705688242) (lf 9298185919634883772444) (lf 137451705688242) (lf 137451705688242)) (node (lf 8657838161) (lf 6051162634893771505672) (lf 8657838161) (lf 8657838161)) (node (lf 141303956119745) (lf 1062934181703090202) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 95119098552483) (lf 1144019867797536832) (lf 95119098552483) (lf 95119098552483)) (node (lf 565315) (lf 9298167918430513791028) (lf 565315) (lf 565315)) (node (lf 16040943843) (lf 1152996279988027400) (lf 16040943843) (lf 16040943843)) (node (lf 3375413) (lf 891809487940714544) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1122313) (lf 3408249) (lf 1153051255569743940) (lf 1122313)) (node (lf 59927477723149) (lf 783718703803252776) (lf 59927477723149) (lf 59927477723149)) (node (lf 14832804051) (lf 12013142030) (lf 14832804051) (lf 14832804051)) (node (lf 7852564565) (lf 8781541968785162420236) (lf 7852564565) (lf 7852564565))) (node (node (lf 12147957893) (lf 1008913529116033048) (lf 12147957893) (lf 12147957893)) (node (lf 1098979476296319140) (lf 7895918118056491204636) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 51133398294557) (lf 108863664209988) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060609204256988) (lf 999907975236206606) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 14832345243) (lf 1026927928967725100) (lf 14832345243) (lf 14832345243)) (node (lf 68723839311925) (lf 9298185920734395400222) (lf 68723839311925) (lf 68723839311925)) (node (lf 6778806341) (lf 990866690986328072) (lf 6778806341) (lf 6778806341)) (node (lf 3178761) (lf 8781650062872800903194) (lf 3178761) (lf 3178761))) (node (node (lf 8412526037914533249156) (lf 963886881576763476) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 1117018065336205412) (lf 127008023060679) (lf 127008023060679)) (node (lf 1135037413930598572) (lf 8707863076682223829000) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3375425) (lf 8191246178216592326704) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548899) (lf 3293515) (lf 5369266236) (lf 548899)) (node (lf 31338833158153) (lf 1135030260728823904) (lf 31338833158153) (lf 31338833158153)) (node (lf 1794255) (lf 135798813491208) (lf 1794255) (lf 1794255)) (node (lf 909421) (lf 693631312992616460) (lf 909421) (lf 909421))) (node (node (lf 7379454317793767399558) (lf 107212585435160) (lf 1153043558988234832) (lf 7379454317793767399558)) (node (lf 1071961176731410598) (lf 837768496401563700) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 15101255893) (lf 1062934181702950938) (lf 15101255893) (lf 15101255893)) (node (lf 2023639) (lf 84666958954510) (lf 2023639) (lf 2023639))) (node (node (lf 10671546503) (lf 109964250284060) (lf 10671546503) (lf 10671546503)) (node (lf 4362543157) (lf 900815593455075356) (lf 4362543157) (lf 4362543157)) (node (lf 69825498701911) (lf 1062958370958917683) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023841401) (lf 738675005847797786) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 4362330141) (lf 1008913530995081268) (lf 4362330141) (lf 4362330141)) (node (lf 12953575611) (lf 8486529186987256873000) (lf 12953575611) (lf 12953575611)) (node (lf 131407143526599) (lf 738665111048454152) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490073) (lf 891802890871013412) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597603) (lf 3539287) (lf 999920069864292412) (lf 1597603)) (node (lf 828759099802157192) (lf 1144050657881211000) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 7449747535) (lf 98415686483980) (lf 7449747535) (lf 7449747535)) (node (lf 1056817) (lf 9445471633052583362572) (lf 1056817) (lf 1056817))) (node (node (lf 7527046286980976582794) (lf 105562781081664) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106114751783085) (lf 123158725263456) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711950537) (lf 96762392371248) (lf 16711950537) (lf 16711950537)) (node (lf 16980598971) (lf 1071946878649925646) (lf 16980598971) (lf 16980598971))) (node (node (lf 50029859676187) (lf 1008893187278503966) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416524441) (lf 1035937875927810076) (lf 12416524441) (lf 12416524441)) (node (lf 9371954918370892693662) (lf 135805658841168) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926620958785) (lf 84666959233050) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 15235063971) (lf 954870336271843392) (lf 15235063971) (lf 15235063971)) (node (lf 70922862567473) (lf 1035937877001551916) (lf 70922862567473) (lf 70922862567473)) (node (lf 991273) (lf 74772159889416) (lf 991273) (lf 991273)) (node (lf 3424553) (lf 1071946878650286116) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1006706695) (lf 3342701) (lf 122052099571780) (lf 1006706695)) (node (lf 3020201997) (lf 783713206245113886) (lf 3020201997) (lf 3020201997)) (node (lf 14698602707) (lf 1153019920293822476) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 1152998479011217420) (lf 1859795) (lf 1859795))) (node (node (lf 5570256915) (lf 139647641542782) (lf 5570256915) (lf 5570256915)) (node (lf 417827) (lf 1117018061578109028) (lf 417827) (lf 417827)) (node (lf 8255135771) (lf 7986610236) (lf 8255135771) (lf 8255135771)) (node (lf 114852675792886373586534460) (lf 129749620326414) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1286173) (lf 1026927928699289640) (lf 1286173) (lf 1286173)) (node (lf 35738222026805) (lf 6420241643651337650206) (lf 35738222026805) (lf 35738222026805)) (node (lf 17248821469) (lf 630578719991365640) (lf 17248821469) (lf 17248821469)) (node (lf 1157564759124213952) (lf 8707755000186771390490) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 125906229436579) (lf 123158725222496) (lf 125906229436579) (lf 125906229436579)) (node (lf 1859779) (lf 8486511182484352008250) (lf 1859779) (lf 1859779)) (node (lf 68726792478821) (lf 8707754990291166740488) (lf 68726792478821) (lf 68726792478821)) (node (lf 3359031) (lf 1062946276330930224) (lf 3359031) (lf 3359031)))) (node (node (node (lf 84122371432583) (lf 3539321) (lf 1062958370958999622) (lf 84122371432583)) (node (lf 130303739076749) (lf 109962438246440) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443482325) (lf 122057803939854) (lf 16443482325) (lf 16443482325)) (node (lf 16712114405) (lf 1062926485121794060) (lf 16712114405) (lf 16712114405))) (node (node (lf 954848893111255172) (lf 1116999920173121560) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1515699) (lf 9371657643955939688476) (lf 1515699) (lf 1515699)) (node (lf 68725718556701) (lf 16576544836) (lf 68725718556701) (lf 68725718556701)) (node (lf 115457138711704186634616894) (lf 120952453726222) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1302559) (lf 1144008872681259052) (lf 1302559) (lf 1302559)) (node (lf 33538661785629) (lf 8412490009113151242280) (lf 33538661785629) (lf 33538661785629)) (node (lf 7852564549) (lf 1152996279987585032) (lf 7852564549) (lf 7852564549)) (node (lf 3178765) (lf 792723698934480932) (lf 3178765) (lf 3178765))) (node (node (lf 6912548903) (lf 1035944475614822484) (lf 6912548903) (lf 6912548903)) (node (lf 8486430125394151096454) (lf 9298194964217533874272) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1135037413527748780) (lf 9445795890026731372552) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3522881) (lf 990888681219424304) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 130849266237500) (lf 1204357)) (node (lf 97318121824421) (lf 1035953271707844708) (lf 97318121824421) (lf 97318121824421)) (node (lf 1925315) (lf 1112518859460280328) (lf 1925315) (lf 1925315)) (node (lf 1056879) (lf 8191048000041778364428) (lf 1056879) (lf 1056879))) (node (node (lf 1155085) (lf 86871083409438) (lf 8707863122861712195676) (lf 1155085)) (node (lf 130854635823270) (lf 1135006071808557108) (lf 130854635823270) (lf 130854635823270)) (node (lf 15101255881) (lf 1112519960179884058) (lf 15101255881) (lf 15101255881)) (node (lf 16712114361) (lf 999883785980035086) (lf 16712114361) (lf 16712114361))) (node (node (lf 1253401) (lf 1026927927893983260) (lf 1253401) (lf 1253401)) (node (lf 4362543145) (lf 8264952078723155656732) (lf 4362543145) (lf 4362543145)) (node (lf 69825364418591) (lf 1153030368271532102) (lf 69825364418591) (lf 69825364418591)) (node (lf 8658083961) (lf 8707601877799440515098) (lf 8658083961) (lf 8658083961))) (node (node (lf 6510092319) (lf 878307492936286266) (lf 6510092319) (lf 6510092319)) (node (lf 12819325103) (lf 6862999537914772619308) (lf 12819325103) (lf 12819325103)) (node (lf 1108012517094375590) (lf 9445471630853560107016) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3277083) (lf 1062939679261229092) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483101701) (lf 3277149) (lf 1062971565098647612) (lf 2483101701)) (node (lf 7181131823) (lf 774704907478728732) (lf 7181131823) (lf 7181131823)) (node (lf 5302181903) (lf 98415686582284) (lf 5302181903) (lf 5302181903)) (node (lf 111830139851395718072385586) (lf 8117360102938608271372) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1216014783430647814) (lf 116561319952468) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 106114751783057) (lf 138551888052348) (lf 106114751783057) (lf 106114751783057)) (node (lf 1008923978503880856) (lf 999897535378866224) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16846250171) (lf 891809487940616206) (lf 16846250171) (lf 16846250171))) (node (node (lf 10404368998033204142098) (lf 1134993976845107230) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1531963) (lf 9150539909450900865052) (lf 1531963) (lf 1531963)) (node (lf 70925010329693) (lf 1062970470351863900) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304359002337) (lf 999883785980313626) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 29140078370853) (lf 1008913531800387648) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197744817) (lf 9298185928430976794668) (lf 141300197744817) (lf 141300197744817)) (node (lf 8255283307) (lf 1071931485487333384) (lf 8255283307) (lf 8255283307)) (node (lf 3260715) (lf 8781641061171104284708) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4764852231) (lf 3482023) (lf 999920069864292420) (lf 4764852231)) (node (lf 7315234829) (lf 109961767157790) (lf 7315234829) (lf 7315234829)) (node (lf 1744981) (lf 135800692178958) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 999876089398984716) (lf 2007157) (lf 2007157))) (node (node (lf 1728659) (lf 878288798956634136) (lf 1728659) (lf 1728659)) (node (lf 1466531) (lf 900812294651707416) (lf 1466531) (lf 1466531)) (node (lf 14832853147) (lf 122057803939900) (lf 14832853147) (lf 14832853147)) (node (lf 141304224719085) (lf 5369266190) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 33537051025421) (lf 1134999474403246120) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064504365) (lf 8412490003615593103390) (lf 33539064504365) (lf 33539064504365)) (node (lf 7181492323) (lf 8781280757807751200776) (lf 7181492323) (lf 7181492323)) (node (lf 3195139) (lf 999883785980477466) (lf 3195139) (lf 3195139))) (node (node (lf 125906229469349) (lf 126457260105830) (lf 125906229469349) (lf 125906229469349)) (node (lf 11953940565910645915652) (lf 9371954901322555981888) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429788191944845590572) (lf 999873890375827464) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3522871) (lf 96762392510512) (lf 3522871) (lf 3522871)))) (node (node (node (lf 110511187370119) (lf 3391869) (lf 8707854103567829532742) (lf 110511187370119)) (node (lf 1062946280693858444) (lf 1134999474738790440) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12618104422856248672326) (lf 135805524606990) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16980549845) (lf 8707854071681992327180) (lf 16980549845) (lf 16980549845))) (node (node (lf 954862087519273092) (lf 878288799225069596) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 2023609) (lf 7895963154052764991516) (lf 2023609) (lf 2023609)) (node (lf 12839492372788973043740) (lf 129754385449028) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304358985951) (lf 140746078945294) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 4228112399) (lf 1026916381881040942) (lf 4228112399) (lf 4228112399)) (node (lf 95507501207548606221221916) (lf 900818892795314216) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 134706081079461) (lf 693629113969360904) (lf 134706081079461) (lf 134706081079461)) (node (lf 3293453) (lf 8191147092427720228900) (lf 3293453) (lf 3293453))) (node (node (lf 11342766215) (lf 1008923973604081750) (lf 11342766215) (lf 11342766215)) (node (lf 745551) (lf 9372081032898448162936) (lf 745551) (lf 745551)) (node (lf 8523735143) (lf 76969840590860) (lf 8523735143) (lf 8523735143)) (node (lf 3227973) (lf 1153018270220681264) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 8707863098672456384560) (lf 286725)) (node (lf 15503581351) (lf 1117010368419266646) (lf 15503581351) (lf 15503581351)) (node (lf 1486246157188972610) (lf 806241099449761800) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 140203773452463) (lf 999876089398542348) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 110511187435657) (lf 3383707) (lf 9445804931310846591046) (lf 110511187435657)) (node (lf 3154436111) (lf 109962706681900) (lf 3154436111) (lf 3154436111)) (node (lf 14430134471) (lf 806241100657721370) (lf 14430134471) (lf 14430134471)) (node (lf 991351) (lf 9445732841830971326476) (lf 991351) (lf 991351))) (node (node (lf 5838659591) (lf 878297595318222876) (lf 5838659591) (lf 5838659591)) (node (lf 1564823) (lf 9297915703657241051164) (lf 1564823) (lf 1564823)) (node (lf 9298167940976811344076) (lf 140754065293380) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 140204578824383) (lf 1062971565098647566) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 104464276209814) (lf 1144021519413788718) (lf 104464276209814) (lf 104464276209814)) (node (lf 4362592303) (lf 1035937876733116456) (lf 4362592303) (lf 4362592303)) (node (lf 134156258156708) (lf 8707556831907562078216) (lf 134156258156708) (lf 134156258156708)) (node (lf 3260687) (lf 891802890870947876) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335431) (lf 3391829) (lf 1071965570347876412) (lf 1335431)) (node (lf 101716168319113) (lf 1144039659006836836) (lf 101716168319113) (lf 101716168319113)) (node (lf 15906611405) (lf 76973800013836) (lf 15906611405) (lf 15906611405)) (node (lf 1056877) (lf 738667309266403340) (lf 1056877) (lf 1056877))) (node (node (lf 95118293082253) (lf 95667176431662) (lf 9445804943405474496604) (lf 95118293082253)) (node (lf 35737416622121) (lf 1135009370343440442) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711868569) (lf 1062947929356861476) (lf 16711868569) (lf 16711868569)) (node (lf 8389615675) (lf 90163980304398) (lf 8389615675) (lf 8389615675))) (node (node (lf 1253527) (lf 774706006654812190) (lf 1253527) (lf 1253527)) (node (lf 12953526453) (lf 9297996768450533867548) (lf 12953526453) (lf 12953526453)) (node (lf 123710025097375) (lf 129749620490291) (lf 123710025097375) (lf 123710025097375)) (node (lf 70927023611969) (lf 7305703371390492999706) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1297071879068287000) (lf 1035935129162006586) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 17114325151) (lf 7084387488397454164012) (lf 17114325151) (lf 17114325151)) (node (lf 6913040425) (lf 8117360100739585015816) (lf 6913040425) (lf 6913040425)) (node (lf 3277089) (lf 8191246171619522560036) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 108857020432452) (lf 9463472261)) (node (lf 1342130966965370914) (lf 1008892088102420508) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 16040714439) (lf 999876089398845452) (lf 16040714439) (lf 16040714439)) (node (lf 2007219) (lf 76970377838604) (lf 2007219) (lf 2007219))) (node (node (lf 9731932296) (lf 125353990381668) (lf 9731932296) (lf 9731932296)) (node (lf 864788446912544936) (lf 1144031962760986710) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1794139) (lf 1153018270221000752) (lf 1794139) (lf 1794139)) (node (lf 70926889492573) (lf 1071953475719790606) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 120407194837147) (lf 864783496760524840) (lf 120407194837147) (lf 120407194837147)) (node (lf 94905178124558541550665754) (lf 9150593952646429409308) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 70925010313297) (lf 1071986461069115443) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224751841) (lf 84667764604954) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 88255274378863047984037892) (lf 1116999922857476160) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140750441922736) (lf 8265006135112823734324) (lf 140750441922736) (lf 140750441922736)) (node (lf 16040960235) (lf 999873890375729160) (lf 16040960235) (lf 16040960235)) (node (lf 3211569) (lf 9445795905419894161444) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13355901063) (lf 3539315) (lf 1071978764487606340) (lf 13355901063)) (node (lf 59926672416781) (lf 1134993977180651550) (lf 59926672416781) (lf 59926672416781)) (node (lf 1531287650685304900) (lf 108863664209934) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 8389566565) (lf 8117459182130410602508) (lf 8389566565) (lf 8389566565))) (node (node (lf 12147990675) (lf 109964250251288) (lf 12147990675) (lf 12147990675)) (node (lf 11363716797751741530148) (lf 6346391615862070296604) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16846119067) (lf 140746079264828) (lf 16846119067) (lf 16846119067)) (node (lf 1153060609606975708) (lf 140746078846990) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6241624093) (lf 878307491996762156) (lf 6241624093) (lf 6241624093)) (node (lf 68723570860061) (lf 1008916278297755678) (lf 68723570860061) (lf 68723570860061)) (node (lf 15772442787) (lf 74771354206216) (lf 15772442787) (lf 15772442787)) (node (lf 3514795) (lf 8707854079378573721626) (lf 3514795) (lf 3514795))) (node (node (lf 6641602578041397330052) (lf 138551888470140) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027736550504384708614) (lf 1035951073020133472) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 130307497500845) (lf 8707854069482969071624) (lf 130307497500845) (lf 130307497500845)) (node (lf 3277117) (lf 1153018270220582960) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 548871) (lf 3195211) (lf 9445795912016963928112) (lf 548871)) (node (lf 2751782921) (lf 1035951072684589152) (lf 2751782921) (lf 2751782921)) (node (lf 1925325) (lf 74772159815688) (lf 1925325) (lf 1925325)) (node (lf 1144045712696787118) (lf 6051225687487578062860) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 7379382255801213173892) (lf 3178881) (lf 1153042459476590672) (lf 7379382255801213173892)) (node (lf 131403519221927) (lf 864786795630952494) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609976631495) (lf 98416626106394) (lf 122609976631495) (lf 122609976631495)) (node (lf 2040055) (lf 738675003700232206) (lf 2040055) (lf 2040055))) (node (node (lf 14429659287) (lf 864776899690758172) (lf 14429659287) (lf 14429659287)) (node (lf 2023575) (lf 900814493943431196) (lf 2023575) (lf 2023575)) (node (lf 9298154428528259072156) (lf 1112510067527876678) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 9445881521099733975230) (lf 1153052355081388046) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 122058542669974) (lf 109963243511860) (lf 122058542669974) (lf 122058542669974)) (node (lf 4228243487) (lf 8486511172588747358248) (lf 4228243487) (lf 4228243487)) (node (lf 7449927751) (lf 738665109706276872) (lf 7449927751) (lf 7449927751)) (node (lf 3490067) (lf 1062939679261163556) (lf 3490067) (lf 3490067)))) (node (node (node (lf 1597579) (lf 3408215) (lf 129749620490300) (lf 1597579)) (node (lf 792726454291169416) (lf 1135043454868357240) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1695823) (lf 806241099718197260) (lf 1695823) (lf 1695823)) (node (lf 8657936433) (lf 8191093036038052151308) (lf 8657936433) (lf 8657936433))) (node (node (lf 6346382602072256233604) (lf 107214464483380) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362477613) (lf 1135012668878323776) (lf 4362477613) (lf 4362477613)) (node (lf 16711852233) (lf 96765009690672) (lf 16711852233) (lf 16711852233)) (node (lf 17114833147) (lf 990882084149297166) (lf 17114833147) (lf 17114833147))) (node (node (lf 12416393353) (lf 864777999202385950) (lf 12416393353) (lf 12416393353)) (node (lf 12953526441) (lf 963880281889751068) (lf 12953526441) (lf 12953526441)) (node (lf 8265145767599913156766) (lf 130849266335795) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70926889394241) (lf 8707655920994969059354) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1335331) (lf 1144021520219095098) (lf 1335331) (lf 1335331)) (node (lf 35738222010417) (lf 900825490133614636) (lf 35738222010417) (lf 35738222010417)) (node (lf 991333) (lf 9445525674049088651272) (lf 991333) (lf 991333)) (node (lf 3195173) (lf 990882084149657636) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074117765) (lf 3195245) (lf 1071965570347876420) (lf 11074117765)) (node (lf 3288702989) (lf 1134992877669023772) (lf 3288702989) (lf 3288702989)) (node (lf 5704933395) (lf 1071933684510515212) (lf 5704933395) (lf 5704933395)) (node (lf 2056419) (lf 999876089398919180) (lf 2056419) (lf 2056419))) (node (node (lf 96766755176584) (lf 136352529252472) (lf 96766755176584) (lf 96766755176584)) (node (lf 864788446778294416) (lf 1135030261064368224) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 6241869851) (lf 108863664209980) (lf 6241869851) (lf 6241869851)) (node (lf 114852675792889672658419772) (lf 5369200654) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8043492070650799079562) (lf 963877533915988008) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1126004372998078618) (lf 9150620974244193681436) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101321437) (lf 630578718649188360) (lf 15101321437) (lf 15101321437)) (node (lf 1157564759124410592) (lf 1071941381092048922) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 99517145063587) (lf 1144021520621748288) (lf 99517145063587) (lf 99517145063587)) (node (lf 581699) (lf 8265006138411358617658) (lf 581699) (lf 581699)) (node (lf 16846282987) (lf 891787498379329544) (lf 16846282987) (lf 16846282987)) (node (lf 3391797) (lf 96762392444976) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740061028098481635332) (lf 3424633) (lf 1153052355081388100) (lf 9740061028098481635332)) (node (lf 97318390243469) (lf 810740301567524904) (lf 97318390243469) (lf 97318390243469)) (node (lf 16443482325) (lf 7986610190) (lf 16443482325) (lf 16443482325)) (node (lf 7852564533) (lf 9445624755439914237964) (lf 7852564533) (lf 7852564533))) (node (node (lf 14295670937) (lf 1026904287253135384) (lf 14295670937) (lf 14295670937)) (node (lf 516153) (lf 8264852999531353325596) (lf 516153) (lf 516153)) (node (lf 68725987057749) (lf 135802974158916) (lf 68725987057749) (lf 68725987057749)) (node (lf 2089087) (lf 1062958370958917646) (lf 2089087) (lf 2089087))) (node (node (lf 121506572230797) (lf 1035935128222482476) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738221912093) (lf 9150620975343705309214) (lf 35738221912093) (lf 35738221912093)) (node (lf 7852630117) (lf 999873890375286792) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 8781713113267584204826) (lf 3211529) (lf 3211529))) (node (node (lf 8412526040113556504708) (lf 1008922877850550356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127007083520135) (lf 1117019164847833190) (lf 127007083520135) (lf 127007083520135)) (node (lf 1067481769849749676) (lf 8781650052977196253192) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3408193) (lf 8707755012281399296048) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 9518817198302440767492) (lf 3342667) (lf 120952453627964) (lf 9518817198302440767492)) (node (lf 2751766537) (lf 1135030264486920288) (lf 2751766537) (lf 2751766537)) (node (lf 1925327) (lf 990890333439754248) (lf 1925327) (lf 1925327)) (node (lf 8657952877) (lf 7305604284502109274124) (lf 8657952877) (lf 8657952877))) (node (node (lf 7379454317793767399556) (lf 85771571781660) (lf 1071986461069115472) (lf 7379454317793767399556)) (node (lf 130853696299174) (lf 864790094165835828) (lf 130853696299174) (lf 130853696299174)) (node (lf 14430150857) (lf 1062947928685772826) (lf 14430150857) (lf 14430150857)) (node (lf 2039929) (lf 891797393312530446) (lf 2039929) (lf 2039929))) (node (node (lf 14429708439) (lf 963877533110681628) (lf 14429708439) (lf 14429708439)) (node (lf 3825639465) (lf 8412499009715336232988) (lf 3825639465) (lf 3825639465)) (node (lf 53332690001951) (lf 1062958375723958342) (lf 53332690001951) (lf 53332690001951)) (node (lf 8658083965) (lf 7305649328194964455450) (lf 8658083965) (lf 8658083965))) (node (node (lf 6509813789) (lf 1026919680415924276) (lf 6509813789) (lf 6509813789)) (node (lf 12953575599) (lf 9150611973642008690728) (lf 12953575599) (lf 12953575599)) (node (lf 131407143297191) (lf 8117306057544056471560) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162395) (lf 90165322743844) (lf 3162395) (lf 3162395)))) (node (node (node (lf 7158066364012550996100) (lf 3178845) (lf 1062970465587003452) (lf 7158066364012550996100)) (node (lf 3959808045) (lf 1144052856904466556) (lf 3959808045) (lf 3959808045)) (node (lf 5436465167) (lf 891811141905858572) (lf 5436465167) (lf 5436465167)) (node (lf 663601) (lf 792710504258076684) (lf 663601) (lf 663601))) (node (node (lf 7527046286980775231620) (lf 107215269789760) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318524526737) (lf 125357748519012) (lf 97318524526737) (lf 97318524526737)) (node (lf 15101141145) (lf 98418102501424) (lf 15101141145) (lf 15101141145)) (node (lf 17114816747) (lf 1153011673150554126) (lf 17114816747) (lf 17114816747))) (node (node (lf 32437539397651) (lf 1008893184392585246) (lf 32437539397651) (lf 32437539397651)) (node (lf 16711622825) (lf 1117002669220626460) (lf 16711622825) (lf 16711622825)) (node (lf 9371950412022486253726) (lf 140749501890640) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 8657838145) (lf 891797393312808986) (lf 8657838145) (lf 8657838145))) (node (node (lf 15235080355) (lf 963875882702389312) (lf 15235080355) (lf 15235080355)) (node (lf 8657575997) (lf 8265105209906579554348) (lf 8657575997) (lf 8657575997)) (node (lf 1925227) (lf 990866690986704904) (lf 1925227) (lf 1925227)) (node (lf 3162411) (lf 1153011673150914596) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4764803079) (lf 3211631) (lf 129749620490308) (lf 4764803079)) (node (lf 7315234853) (lf 810734804009386014) (lf 7315234853) (lf 7315234853)) (node (lf 14430134419) (lf 1153057303689166860) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 891789696731480076) (lf 1859763) (lf 1859763))) (node (node (lf 10109185075051814371347) (lf 139651064135806) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 417811) (lf 1117019161089736806) (lf 417811) (lf 417811)) (node (lf 14967087323) (lf 16576544828) (lf 14967087323) (lf 14967087323)) (node (lf 141304224768237) (lf 130849266171918) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1946378253) (lf 1035935127954047016) (lf 1946378253) (lf 1946378253)) (node (lf 35738222026797) (lf 6862963501421172195358) (lf 35738222026797) (lf 35738222026797)) (node (lf 140752589668572) (lf 8117197971152999383048) (lf 140752589668572) (lf 140752589668572)) (node (lf 1157564758855778496) (lf 8781541976481743814682) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 99517413531813) (lf 123158725681248) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459221260487139394) (lf 9298167921729048674362) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 8389501029) (lf 8781541966586139164680) (lf 8389501029) (lf 8389501029)) (node (lf 3408183) (lf 1071953475719888944) (lf 3408183) (lf 3408183)))) (node (node (node (lf 92918464454791) (lf 3187075) (lf 1071965570347958342) (lf 92918464454791)) (node (lf 129754184655012) (lf 1026913083681701928) (lf 129754184655012) (lf 129754184655012)) (node (lf 1761367) (lf 129749620252686) (lf 1761367) (lf 1761367)) (node (lf 16712114389) (lf 1071933684510752780) (lf 16712114389) (lf 16712114389))) (node (node (lf 954862087519273106) (lf 1134990678310223896) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1564857) (lf 6862945485923151052828) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441861204) (lf 120952453627955) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 115457138711701987074490430) (lf 122052099571726) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 2080595983) (lf 1144021519279570988) (lf 2080595983) (lf 2080595983)) (node (lf 68723570810925) (lf 8486276985408123666472) (lf 68723570810925) (lf 68723570810925)) (node (lf 6778560549) (lf 6051225685288554807304) (lf 6778560549) (lf 6778560549)) (node (lf 3195149) (lf 7305703376888051138596) (lf 3195149) (lf 3195149))) (node (node (lf 6912598055) (lf 1117009265149542484) (lf 6912598055) (lf 6912598055)) (node (lf 8486466157489704943750) (lf 9298276029010826690656) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 9445804897225986129928) (lf 1957999) (lf 1957999)) (node (lf 3547567) (lf 999895880608383024) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3260753) (lf 140746078847036) (lf 1335429)) (node (lf 92919941079177) (lf 1117018061242564708) (lf 92919941079177) (lf 92919941079177)) (node (lf 1925339) (lf 1071931485487259656) (lf 1925339) (lf 1925339)) (node (lf 909393) (lf 8707556834106585333772) (lf 909393) (lf 909393))) (node (node (lf 147336437276676) (lf 107212988088350) (lf 8781650099156684619868) (lf 147336437276676)) (node (lf 1450033) (lf 864793392700719162) (lf 1450033) (lf 1450033)) (node (lf 16711950551) (lf 98417297031204) (lf 16711950551) (lf 16711950551)) (node (lf 17249018041) (lf 1062934181702746126) (lf 17249018041) (lf 17249018041))) (node (node (lf 1677910025) (lf 1035935127148740636) (lf 1677910025) (lf 1677910025)) (node (lf 4362543129) (lf 9297969746852769595420) (lf 4362543129) (lf 4362543129)) (node (lf 105784551419033653416149022) (lf 1153057307581481030) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023808609) (lf 8781388854094412939290) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 4362313753) (lf 109964250529850) (lf 4362313753) (lf 4362313753)) (node (lf 12819325087) (lf 7084360466799689891884) (lf 12819325087) (lf 12819325087)) (node (lf 1108016365720617126) (lf 792708305234821128) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3293467) (lf 1071946878650187812) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630585349) (lf 3342685) (lf 1071978764487606332) (lf 4630585349)) (node (lf 1342104577880981538) (lf 810733704497758236) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 7449862223) (lf 76973800554508) (lf 7449862223) (lf 7449862223)) (node (lf 2023669) (lf 8191147079233580695564) (lf 2023669) (lf 2023669))) (node (node (lf 1216014783430770703) (lf 117657408987222) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 106114751766697) (lf 139651399680126) (lf 106114751766697) (lf 106114751766697)) (node (lf 1117015867253227672) (lf 1062947930162167856) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16846119099) (lf 96762392346638) (lf 16846119099) (lf 16846119099))) (node (node (lf 10404369013426501156891) (lf 1144001176099864606) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4094124059) (lf 8265105201110486532124) (lf 4094124059) (lf 4094124059)) (node (lf 6510338141) (lf 1071977664975962163) (lf 6510338141) (lf 6510338141)) (node (lf 141304359002305) (lf 1062934181703024666) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 55528357437477) (lf 1026926277485690944) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197695665) (lf 9371954891426951331886) (lf 141300197695665) (lf 141300197695665)) (node (lf 893035) (lf 1152996279987961864) (lf 893035) (lf 893035)) (node (lf 3309867) (lf 9445723847825856102436) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764917767) (lf 3359091) (lf 1062970465587003460) (lf 4764917767)) (node (lf 33538393350181) (lf 963857191340261406) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132995625029) (lf 98418102239246) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389599349) (lf 1062926485121695756) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403111059) (lf 878294296514854936) (lf 10403111059) (lf 10403111059)) (node (lf 1466515) (lf 8264898033328603856920) (lf 1466515) (lf 1466515)) (node (lf 14967070931) (lf 129754385449020) (lf 14967070931) (lf 14967070931)) (node (lf 141304224719069) (lf 120952453627918) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 51129237069837) (lf 1135014319756378152) (lf 51129237069837) (lf 51129237069837)) (node (lf 33539064504349) (lf 9371720695450234617886) (lf 33539064504349) (lf 33539064504349)) (node (lf 15504023779) (lf 9445363544462503018504) (lf 15504023779) (lf 15504023779)) (node (lf 3227907) (lf 1062934181703188506) (lf 3227907) (lf 3227907))) (node (node (lf 125905424130181) (lf 126457260564582) (lf 125905424130181) (lf 125905424130181)) (node (lf 1630279) (lf 9298185939426093072448) (lf 1630279) (lf 1630279)) (node (lf 139104127639781) (lf 1062924286098538504) (lf 139104127639781) (lf 139104127639781)) (node (lf 3359035) (lf 990888681219326000) (lf 3359035) (lf 3359035)))) (node (node (node (lf 110512261111943) (lf 3416479) (lf 8781641079862801956934) (lf 110512261111943)) (node (lf 1433647) (lf 783720902826508332) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248672278) (lf 130853897093134) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549813) (lf 8781641047976964751372) (lf 16980549813) (lf 16980549813))) (node (node (lf 2080579607) (lf 756690508633669660) (lf 2080579607) (lf 2080579607)) (node (lf 1564851) (lf 8264898035527627112476) (lf 1564851) (lf 1564851)) (node (lf 12839492374438441811996) (lf 130849266237491) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304358887647) (lf 999920069864292366) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 6375596047) (lf 1035935128356700206) (lf 6375596047) (lf 6375596047)) (node (lf 95509714830349899919622172) (lf 8412553059507934543912) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 134156258156770) (lf 7305604282303086018568) (lf 134156258156770) (lf 134156258156770)) (node (lf 3326221) (lf 8707655926492527198244) (lf 3326221) (lf 3326221))) (node (node (lf 15503532199) (lf 1008923977362178134) (lf 15503532199) (lf 15503532199)) (node (lf 876623) (lf 806221308240166920) (lf 876623) (lf 876623)) (node (lf 7449927727) (lf 76970377461772) (lf 7449927727) (lf 7449927727)) (node (lf 3260741) (lf 8191345257408394657840) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 548869) (lf 3227975) (lf 8781650074967428808752) (lf 548869)) (node (lf 15503515783) (lf 1135024763170685014) (lf 15503515783) (lf 15503515783)) (node (lf 1695949) (lf 98415417982984) (lf 1695949) (lf 1695949)) (node (lf 1144045712696983758) (lf 1062926485121253388) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 110512261177481) (lf 3408255) (lf 999920069864292432) (lf 110512261177481)) (node (lf 4228243471) (lf 1008900884195442732) (lf 4228243471) (lf 4228243471)) (node (lf 14967038151) (lf 98416625942554) (lf 14967038151) (lf 14967038151)) (node (lf 1040503) (lf 8781713105571002810380) (lf 1040503) (lf 1040503))) (node (node (lf 10268893331) (lf 878300893853155356) (lf 10268893331) (lf 10268893331)) (node (lf 2023615) (lf 6641602571436743295004) (lf 2023615) (lf 2023615)) (node (lf 8265136760400524181660) (lf 108863664291910) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 140203773386943) (lf 1071978764487606286) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 122056462254230) (lf 878304193998700596) (lf 122056462254230) (lf 122056462254230)) (node (lf 8523358271) (lf 1117002670025932840) (lf 8523358271) (lf 8523358271)) (node (lf 1892455) (lf 8781343808202534502408) (lf 1892455) (lf 1892455)) (node (lf 3293455) (lf 90165322678308) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597575) (lf 3424597) (lf 1153030364848504892) (lf 1597575)) (node (lf 101716705222793) (lf 1117019164512288870) (lf 101716705222793) (lf 101716705222793)) (node (lf 14832738445) (lf 135799081385996) (lf 14832738445) (lf 14832738445)) (node (lf 893009) (lf 7305649320498383061004) (lf 893009) (lf 893009))) (node (node (lf 112710479126669) (lf 95667175841838) (lf 9445804944504986124382) (lf 112710479126669)) (node (lf 3288719401) (lf 109964048859200) (lf 3288719401) (lf 3288719401)) (node (lf 15101239497) (lf 1071946878650048548) (lf 15101239497) (lf 15101239497)) (node (lf 8523833451) (lf 90164517175310) (lf 8523833451) (lf 8523833451))) (node (node (lf 12416393353) (lf 878296495940796446) (lf 12416393353) (lf 12416393353)) (node (lf 12416622761) (lf 8265006121918684200988) (lf 12416622761) (lf 12416622761)) (node (lf 140202833862815) (lf 129754385449040) (lf 140202833862815) (lf 140202833862815)) (node (lf 8658067577) (lf 792718202181648410) (lf 8658067577) (lf 8658067577))) (node (node (lf 1297089471254331416) (lf 1116999922454822970) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1581121) (lf 900822191598682156) (lf 1581121) (lf 1581121)) (node (lf 991335) (lf 8191147077034557440008) (lf 991335) (lf 991335)) (node (lf 3293473) (lf 8707755005684329529380) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1122437) (lf 3342687) (lf 990900775847247940) (lf 1122437)) (node (lf 1417261) (lf 1026906486611935260) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 999897532962947084) (lf 16040845519) (lf 16040845519)) (node (lf 2056439) (lf 891789696731414540) (lf 2056439) (lf 2056439))) (node (node (lf 96766755176584) (lf 125357412974692) (lf 96766755176584) (lf 96766755176584)) (node (lf 797232803100295312) (lf 1026943870007279712) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6376104027) (lf 1153057306105086000) (lf 6376104027) (lf 6376104027)) (node (lf 70926889492541) (lf 1153018270220419086) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 102815008776339) (lf 878307491728326696) (lf 102815008776339) (lf 102815008776339)) (node (lf 138001528610971) (lf 9371954881531346681884) (lf 138001528610971) (lf 138001528610971)) (node (lf 6510321745) (lf 630578715562180616) (lf 6510321745) (lf 6510321745)) (node (lf 141304224751809) (lf 990876586591420442) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 88255274414891845003001860) (lf 1135012668542779456) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1153027620231119024) (lf 9298023803242437673012) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906726115) (lf 1062924286098440200) (lf 15906726115) (lf 15906726115)) (node (lf 3244337) (lf 9445804912619148918820) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13356032135) (lf 3252619) (lf 1153043558988234820) (lf 13356032135)) (node (lf 33538124849165) (lf 1144001176435408926) (lf 33538124849165) (lf 33538124849165)) (node (lf 14832804051) (lf 135802974158862) (lf 14832804051) (lf 14832804051)) (node (lf 8389566549) (lf 8191246158425383026700) (lf 8389566549) (lf 8389566549))) (node (node (lf 12147990681) (lf 963853892469833752) (lf 12147990681) (lf 12147990681)) (node (lf 12416622757) (lf 6420178592157042720796) (lf 12416622757) (lf 12416622757)) (node (lf 9224371956933029675162) (lf 140754065293372) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606910172) (lf 108857020432398) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 51131384569869) (lf 109964250415148) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221977645) (lf 1026930676807270430) (lf 35738221977645) (lf 35738221977645)) (node (lf 8634112179769926238370) (lf 891787497707782152) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3547567) (lf 8781641055673546145818) (lf 3547567) (lf 3547567))) (node (node (lf 8412526040113757855906) (lf 139651399639166) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217821735768159698950) (lf 1117015866312949856) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104127393965) (lf 8781641045777941495816) (lf 139104127393965) (lf 139104127393965)) (node (lf 3309885) (lf 891809488611885104) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 286739) (lf 3244363) (lf 9445804919216218685488) (lf 286739)) (node (lf 26940786647049) (lf 1117015862219309152) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679499) (lf 98415418146824) (lf 1679499) (lf 1679499)) (node (lf 1144045712428351662) (lf 6493947545257412608012) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 7379454313395251101828) (lf 125353654517827) (lf 1062971565098647632) (lf 7379454313395251101828)) (node (lf 131404458762415) (lf 1116988374764159022) (lf 131404458762415) (lf 131404458762415)) (node (lf 122609976533143) (lf 135800021450778) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089207) (lf 792718200033984526) (lf 2089207) (lf 2089207))) (node (node (lf 10671546515) (lf 878307490923020316) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361316282518) (lf 9297933718055750565916) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298167940976408625308) (lf 999907980940656710) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9408965512754617893054) (lf 6493992588950267789338) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 999903581552459926) (lf 109964250480692) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523341871) (lf 9150593959243499175976) (lf 8523341871) (lf 8523341871)) (node (lf 7449927719) (lf 738665110243147784) (lf 7449927719) (lf 7449927719)) (node (lf 3375385) (lf 1071946878650122276) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1335443) (lf 3424599) (lf 130849266335804) (lf 1335443)) (node (lf 828755251310133384) (lf 1135043458626453624) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5436465223) (lf 98415686418444) (lf 5436465223) (lf 5436465223)) (node (lf 7315529777) (lf 8707601870102859120652) (lf 7315529777) (lf 7315529777))) (node (node (lf 7526974222789667537028) (lf 102264246198330) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4362477609) (lf 1144019868133081152) (lf 4362477609) (lf 4362477609)) (node (lf 14295834777) (lf 891811144321777712) (lf 14295834777) (lf 14295834777)) (node (lf 16980599019) (lf 999889283538255886) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269787) (lf 878307491057238046) (lf 1269787) (lf 1269787)) (node (lf 12953526425) (lf 1008916278163537948) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161194654) (lf 130853897093200) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 8658034785) (lf 8781442897289941483546) (lf 8658034785) (lf 8658034785))) (node (node (lf 303139) (lf 109964048818240) (lf 303139) (lf 303139)) (node (lf 4362575929) (lf 8265006130714777223212) (lf 4362575929) (lf 4362575929)) (node (lf 827433) (lf 74771354583048) (lf 827433) (lf 827433)) (node (lf 3227941) (lf 999889283538616356) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1351813) (lf 3244397) (lf 1153030364848504900) (lf 1351813)) (node (lf 7315267629) (lf 1144000076923781148) (lf 7315267629) (lf 7315267629)) (node (lf 14698586323) (lf 1071933685114978316) (lf 14698586323) (lf 14698586323)) (node (lf 2056403) (lf 1062926485121630220) (lf 2056403) (lf 2056403))) (node (node (lf 1204243) (lf 138548129915004) (lf 1204243) (lf 1204243)) (node (lf 434227) (lf 1144037460319125600) (lf 434227) (lf 434227)) (node (lf 6376087579) (lf 5369200691) (lf 6376087579) (lf 6376087579)) (node (lf 114852675792889672658288700) (lf 120952453562382) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8043618171440365453450) (lf 1008898684836642856) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 137451504287898) (lf 9298275991627431346204) (lf 137451504287898) (lf 137451504287898)) (node (lf 141302345490653) (lf 630578719186059272) (lf 141302345490653) (lf 141302345490653)) (node (lf 1157564759124410560) (lf 1153006175592677402) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 125905424130211) (lf 116561655914580) (lf 125905424130211) (lf 125905424130211)) (node (lf 1630403) (lf 9298023806540972556346) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 8117459179931387346952) (lf 1941613) (lf 1941613)) (node (lf 3424565) (lf 990888681219260464) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1188963496369373188) (lf 3449251) (lf 990900775847329862) (lf 1188963496369373188)) (node (lf 130304007577765) (lf 837761899331797032) (lf 130304007577765) (lf 130304007577765)) (node (lf 1810645) (lf 16576544782) (lf 1810645) (lf 1810645)) (node (lf 7852433461) (lf 990868890010124300) (lf 7852433461) (lf 7852433461))) (node (node (lf 14295670941) (lf 1035935126880305176) (lf 14295670941) (lf 14295670941)) (node (lf 466967) (lf 8412426952121298173980) (lf 466967) (lf 466967)) (node (lf 53332555767837) (lf 12013142084) (lf 53332555767837) (lf 53332555767837)) (node (lf 70927023726687) (lf 1071965570347876366) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 14832345229) (lf 1116999921515298860) (lf 14832345229) (lf 14832345229)) (node (lf 68723839311917) (lf 6862963506918730334248) (lf 68723839311917) (lf 68723839311917)) (node (lf 7315693637) (lf 1062924286097997832) (lf 7315693637) (lf 7315693637)) (node (lf 3227913) (lf 9445795899922336022554) (lf 3227913) (lf 3227913))) (node (node (lf 8412526040113757855876) (lf 1026937272601968724) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486466157489772093634) (lf 9298185957018279116896) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1135037413930401964) (lf 9445732839631948070920) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3440961) (lf 8781541988576371720240) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3178833) (lf 122052099473468) (lf 1106053)) (node (lf 3288670217) (lf 1144037459983581280) (lf 3288670217) (lf 3288670217)) (node (lf 1695883) (lf 999897532694511624) (lf 1695883) (lf 1695883)) (node (lf 7449976913) (lf 693631313797922828) (lf 7449976913) (lf 7449976913))) (node (node (lf 1155211) (lf 85771571191836) (lf 1153051255569743952) (lf 1155211)) (node (lf 130854635831471) (lf 109963243552820) (lf 130854635831471) (lf 130854635831471)) (node (lf 16711868629) (lf 1062934182441615386) (lf 16711868629) (lf 16711868629)) (node (lf 13872528070710259515448) (lf 84667764260878) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14429642887) (lf 1008913529384468508) (lf 14429642887) (lf 14429642887)) (node (lf 3825639449) (lf 6862999529118679597084) (lf 3825639449) (lf 3825639449)) (node (lf 69825498701855) (lf 1062958371697426502) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023841377) (lf 738675006653104154) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 4362330137) (lf 1026927929504596020) (lf 4362330137) (lf 4362330137)) (node (lf 12953575583) (lf 9150620980841263448104) (lf 12953575583) (lf 12953575583)) (node (lf 1108016365720846534) (lf 8191093033839028895752) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3195163) (lf 990882084149559332) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1089541) (lf 3195229) (lf 1071977664975962172) (lf 1089541)) (node (lf 7181033517) (lf 711654512695427100) (lf 7181033517) (lf 7181033517)) (node (lf 6375989319) (lf 1112497969007476748) (lf 6375989319) (lf 6375989319)) (node (lf 13577380159482921353264) (lf 7305703363693911605260) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 1215997190170861574) (lf 13422952587) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 106114751783081) (lf 126457260146790) (lf 106114751783081) (lf 106114751783081)) (node (lf 16711950489) (lf 96765009854512) (lf 16711950489) (lf 16711950489)) (node (lf 17114816731) (lf 96761050169358) (lf 17114816731) (lf 17114816731))) (node (node (lf 50031738724379) (lf 1026907585788018718) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622809) (lf 1135017067730141212) (lf 16711622809) (lf 16711622809)) (node (lf 1843297) (lf 140754065293392) (lf 1843297) (lf 1843297)) (node (lf 116061638510497148659564608) (lf 84667764539418) (lf 116061638510497148659564608) (lf 116061638510497148659564608))) (node (node (lf 1017911383462019235) (lf 963877535526600768) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8657575985) (lf 9371909854331165917228) (lf 8657575985) (lf 8657575985)) (node (lf 7449976939) (lf 999873890375663624) (lf 7449976939) (lf 7449976939)) (node (lf 3195179) (lf 8191345250811324891172) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1543626759) (lf 3285391) (lf 130849266335812) (lf 1543626759)) (node (lf 4094009357) (lf 837756401773658142) (lf 4094009357) (lf 4094009357)) (node (lf 14698569875) (lf 98416625664014) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 76971183210508) (lf 1728691) (lf 1728691))) (node (node (lf 1237139) (lf 878287699444989976) (lf 1237139) (lf 1237139)) (node (lf 1482931) (lf 1135043455203901560) (lf 1482931) (lf 1482931)) (node (lf 14832853203) (lf 120958292295740) (lf 14832853203) (lf 14832853203)) (node (lf 141304224768221) (lf 140746078781454) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 4093878299) (lf 1116985075893731368) (lf 4093878299) (lf 4093878299)) (node (lf 35738222026781) (lf 7895981169550786134046) (lf 35738222026781) (lf 35738222026781)) (node (lf 6913040483) (lf 8190984947447971807240) (lf 6913040483) (lf 6913040483)) (node (lf 1157563659344150720) (lf 9445624763136495632410) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 95119098552453) (lf 125357748478052) (lf 95119098552453) (lf 95119098552453)) (node (lf 1459212463387459588) (lf 9150593972437638709312) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7315693613) (lf 9445624753240890982408) (lf 7315693613) (lf 7315693613)) (node (lf 3424567) (lf 1153018270220517424) (lf 3424567) (lf 3424567)))) (node (node (node (lf 110510650499207) (lf 3219847) (lf 1153030364848586822) (lf 110510650499207)) (node (lf 129754184654988) (lf 1035920282936459304) (lf 129754184654988) (lf 129754184654988)) (node (lf 52232641470535) (lf 129754385448974) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712114357) (lf 1152998479011381260) (lf 16712114357) (lf 16712114357))) (node (node (lf 954862087250788484) (lf 1135014318682636312) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1515687) (lf 900812294920142876) (lf 1515687) (lf 1515687)) (node (lf 12839366271999406669852) (lf 120958292295748) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 115457101795695841518534718) (lf 129749620490254) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6375596059) (lf 878307492130979886) (lf 6375596059) (lf 6375596059)) (node (lf 68723570810909) (lf 8264925063722461151272) (lf 68723570810909) (lf 68723570810909)) (node (lf 59930162274341) (lf 6493947543058389352456) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244301) (lf 792723699739787300) (lf 3244301) (lf 3244301))) (node (node (lf 11342766243) (lf 1117009268907638868) (lf 11342766243) (lf 11342766243)) (node (lf 13490512009) (lf 9372063005305799114848) (lf 13490512009) (lf 13490512009)) (node (lf 8523735147) (lf 738667307118739468) (lf 8523735147) (lf 8523735147)) (node (lf 3178821) (lf 1062946276331094064) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597573) (lf 3293521) (lf 108857020432444) (lf 1597573)) (node (lf 97318121824393) (lf 1117018065000661092) (lf 97318121824393) (lf 97318121824393)) (node (lf 1794187) (lf 1071931486091722760) (lf 1794187) (lf 1794187)) (node (lf 909361) (lf 8781343810401557757964) (lf 909361) (lf 909361))) (node (node (lf 147337511018500) (lf 92368641548328) (lf 9445732885811436437596) (lf 147337511018500)) (node (lf 26941189365801) (lf 109963646206010) (lf 26941189365801) (lf 26941189365801)) (node (lf 15101255833) (lf 891811143516471332) (lf 15101255833) (lf 15101255833)) (node (lf 1153058410315284664) (lf 1071941381091704846) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3825410057) (lf 1116978478823964700) (lf 3825410057) (lf 3825410057)) (node (lf 8120705081) (lf 7084387479601361141788) (lf 8120705081) (lf 8120705081)) (node (lf 105785658228184424664121374) (lf 120958292295760) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023808577) (lf 9445471640749164757018) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 6509797401) (lf 1008913531397734458) (lf 6509797401) (lf 6509797401)) (node (lf 17114325179) (lf 900818893063749676) (lf 17114325179) (lf 17114325179)) (node (lf 9076870067985174806694) (lf 792708305771692040) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326235) (lf 1153011673150816292) (lf 3326235) (lf 3326235)))) (node (node (node (lf 2483134469) (lf 3162463) (lf 1153043558988234812) (lf 2483134469)) (node (lf 1342130966160048162) (lf 837755302262030364) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 6375989263) (lf 135799081926668) (lf 6375989263) (lf 6375989263)) (node (lf 2056437) (lf 8707655913298387664908) (lf 2056437) (lf 2056437))) (node (node (lf 9961593105864873598982) (lf 117660831580246) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 97318390276241) (lf 1008922874427998292) (lf 97318390276241) (lf 97318390276241)) (node (lf 1117010369560772760) (lf 1071953475719815216) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 9372081034554964132026) (lf 990888681219162126) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10404369013426366930962) (lf 878296496611885096) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8254890043) (lf 9150548916650155622428) (lf 8254890043) (lf 8254890043)) (node (lf 70925010329681) (lf 1062971569863491678) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304358969569) (lf 1071941381091983386) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 55528894308389) (lf 1026927930309902400) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115624272048) (lf 7084387492795500675124) (lf 106115624272048) (lf 106115624272048)) (node (lf 909419) (lf 891787497708224520) (lf 909419) (lf 909419)) (node (lf 3326251) (lf 8707863092075386617892) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10134560903) (lf 3391859) (lf 1071977664975962180) (lf 10134560903)) (node (lf 26941055082509) (lf 1008893187614048286) (lf 26941055082509) (lf 26941055082509)) (node (lf 64327672045637) (lf 12012978190) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121131109) (lf 1071933684510654476) (lf 8121131109) (lf 8121131109))) (node (node (lf 14161207443) (lf 878296495538143256) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 9150341748868272947224) (lf 1482805) (lf 1482805)) (node (lf 16846151899) (lf 130849266171955) (lf 16846151899) (lf 16846151899)) (node (lf 141304224653533) (lf 122052099473422) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51131384569883) (lf 1144006673658003496) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860085) (lf 8412526032412612132894) (lf 68723570860085) (lf 68723570860085)) (node (lf 15772459235) (lf 693629111150690312) (lf 15772459235) (lf 15772459235)) (node (lf 3252619) (lf 1071941381092147226) (lf 3252619) (lf 3252619))) (node (node (lf 99517413499013) (lf 136352864755832) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736550504854511682) (lf 9298276011418640646208) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 130307900350637) (lf 1071931485487497224) (lf 130307900350637) (lf 130307900350637)) (node (lf 3391803) (lf 999895880608284720) (lf 3391803) (lf 3391803)))) (node (node (node (lf 110510650499205) (lf 3441021) (lf 9445723866517553774662) (lf 110510650499205)) (node (lf 3288719375) (lf 810742500590780460) (lf 3288719375) (lf 3288719375)) (node (lf 12618104419007622332438) (lf 135805658841102) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16443547861) (lf 9445723834631716569100) (lf 16443547861) (lf 16443547861))) (node (node (lf 5838675991) (lf 878294296783290396) (lf 5838675991) (lf 5838675991)) (node (lf 1466535) (lf 8412471988117571960860) (lf 1466535) (lf 1466535)) (node (lf 139103322218709) (lf 130853897093188) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304358887615) (lf 1062970465587003406) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 52228882915343) (lf 1116999921649516590) (lf 52228882915343) (lf 52228882915343)) (node (lf 95509714816837451367415836) (lf 900825489865179176) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 129757741858980) (lf 693629114774667272) (lf 129757741858980) (lf 129757741858980)) (node (lf 3162383) (lf 8781442902787499622436) (lf 3162383) (lf 3162383))) (node (node (lf 11745419427) (lf 1026938372113596502) (lf 11745419427) (lf 11745419427)) (node (lf 745539) (lf 1112466082901360648) (lf 745539) (lf 745539)) (node (lf 8523735087) (lf 891789696731037708) (lf 8523735087) (lf 8523735087)) (node (lf 3293509) (lf 8707854091473201627184) (lf 3293509) (lf 3293509)))))))
set_option maxRecDepth 524288 in
private def p36398 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a3c4e989de94631c8c39883ab13f628c28a1c1f9056e0a4242dc68d10b54506243852ca267119c32c4a1783f20a42507c12909811e4e1d5879313f71a344e9c33510b526361d1860a8f270eac4c68a0f0e421e4c518498d8756285c398872f13720cb44adc3990785253e18182f504611e4e3c9832d07320f0416188ca8d3f1a3419a869e90d31a3434f482b81ce03b428347d190d220aa1d5c3ab0e5e256c3e8894f075644cc4fd898d0946274a899c3ab22661f464a787d107550d461cf83508fa312d42d989488ecf1d9c3e842e3859e0b8a89fc68f0d5a1c2289ac1931165266643e882490e321c4090495f8a0226624a7d135129e0eac38d895ea2631a44898513d8132025c0148019223f05c4079510b8132061c48688e1032224b24a7c94f07561a3c4ad86ad223e15342809139221644f4398890d0322238288fd11f12b544f6398892c90d32214434513b8896118a89cc0990a4e061a1a8c09905b21ae41a8495b875644d4393895aa26b16cc1d551338e6226e2895c7ef10db21bc436494f87561cbc4a7511f8052006435686e50cf619f407b4a2d8cf21b924a7c5b3129d285e39789fb8e36285a4c1c199125921c63b2887092af026416c89828ec744a443543ab8ec6255c1d5846f13f50eae1d580970252447a501c10913eb0e940c249ab88de03e20c5c3970309061e0c383050315255e1d5895713bd263634789aa92af255c3b18099012e00a400c84af02e203c24abc7630132025c0b889458052006407c48f58eea1e4643b87a28ec70eac4c6891f13be23d44fa8945012e039c4788321225613a44ab849b0a02280c516844b01fe199c23188250ec61e44090806b223d255e50789570346270a4abca0f064a0f0c1cb8956a2570eac4c68999123d284e33e86e493cf19f44f1c6ad0dc9266604c809702e124e60cb893893231d9c3f9498d8756277c47a89f5083e103c04c8097005200640a980f3096a283c28384ef131a38640b08f38931b05540ab8e4a931315742be498387260d2247ac8f50756129c4ef4957833224e247ac3ab141e1a0c3948721145a28c4356846f0dc90eae1d588f50f9a264434689570d3e0cc439a898892af19c4394899891eb1f34259898c91cf1a34339913105ee1a7a3e6c68d0cee0cac34f43ab8d1a00a400c82df22561a7c33a8957128a239c346912b0d3e196c33986710cea1f341d5863f08ea1a3447a84b913c61c5c4f38399130523d616f89fa8f9b006416f80292266274a1d5c315059e1a2c89a91391416284c0df836b05c21f343b1879113a612e447a80ff02420eac3e55139a26a1cb40d188f50972278a89bc87d0f2144d600c82df005226bc899c4b901ed44ae16f802900320cdc895885d895a03da3b4c76910ba18ea897d1290f2144b60d18a0aa2570cdc198912b095244bc89651318aba166a897c9af0346274a896c8e10e6a23a2895c019066e0b7c01480f6a25321f43e6512385f20bd404c8184940f1ae438647cb862a0b3c10a820d0f960b924dac4a901ed239e34689b511ce1a7a3d9c86f0f6527ee014801901ed26d633b80190cea00a44da84a501ed26d63388a07136a1ca44fd49b58cea19dc00c802912af12dc07b48e786620cdc4ab8497095226d447381a313f5255e014801906560cdc07b4945928a255a869d0d3217125160108019128a253c25b84b3113e024489149458d1a1cd4394894512b60cc442dc6710d3d216642d885893570e643568983a2421c324b9c98312e608d44d551278ca20c3a892c6ad0cb1448e04b80c4a243107c20b8099005a00ac01080190a5a43ec0c2511f818a232a3c9c9c30e6a283a3b2c7650f25447616c868f0d72196288dc2d705d5446604b802b0032445e13b81e891eb23a447a872d11c144560948090a227025c064470b910a20aa14bc6ad0e150a5614a8303052d444626d814c8dd70b641a58647061d1b9e375863f0dcd443e16c86b3069d161616c83488aff1a4410085630b310f262bf86410b090f161e482f50789443633f857ca2171d0c1cc870c86670ccc1185109812e012c0575107877a0eec1875105890e0fc2881c09704e610a402680b0909f213c3fdc8670ff5440618183c089031a2c24050ff884e012c0b780ae87e70f3c1f950fd84da02c2119c2dd021e42ca116c22d05ee08ca87dc109020e14b420f8034a1f308142ae8598a1ef21d43da50f5879615bc01e83d88ebf027c3bb875f0ff60f62879c325078543c63bc90ef90ae20ea876c3cb0aee0f62875c3cb0aee010c1ec50e9840207fc30547bd8076085403847618ec21ef2873c04307960f640e490e58ffe1ec642287b0a1c7137432c47b790ee1eda870c2830175437e05d90c1a1821eda86ec4e1084542fe01f90bf013d436e02a8070a1b316fc140823ea1af010c10885750389435623e90d38c7620b4868c87d10bd200e43a88028fa71eb443b876c8f970bc43e588850fa5433e111808ea19b1ed443a8772a197016c05d50b7874a1ab485b50c981760ff411f50c78ee6431643a877e8f2b21d43ca50c38f2e430643b8780a17f071485ec7770f5f219c3d750bb89da199c36750b9889611f285bc68f0a4e1cec38650b5888e183a859c69103fa0c3a858c1cf03ba00d25cbc5a10b5e2e5a857c1fd0b3142b61898353077142ae0e581d700692b86189831d15c1) (ReplayFast.packedGroup 6 0x281a38ec9bb139a1c744e2483b9076215c3fe46b78d6e0d223dad1710f69464e8ac850aa31b0e5c8c6818c869b0b641ce834c9c3305840ab81651c3146462a484f8a31f0b641a6518d85f20efa8c5c6c70d963c0a8c4c6590b960f4c211518785be03da8a3c54d228d461610b90da90bf217c31d517787f645da8c1c13f001e090a8c0c04b02d2036407c517f82ae05947ac517d867a35fa8bdc02503d145e60ab8e16a2ef0df409e87950fc145d6020856f0ebd45ce8898818a2e321d43fb482f90de20ba149c1f905250d2e16c834aa2df154c28547a98fd21ea22e5c5cd0b9619628b6c3b1035145ae3dd879b0279445e00b8025222d45a619283bea2cf11bc282513784ee2a0a412d1371049459613f80b6a2c702642115161823603ca8afc6410c9a1ba28aec6fd0c19456e33886e8a2b31acc1a55157884645461e986588fc721dc3f1514f865e0efa8a2c7b510ea1f8289cc53b09f1212e87b884aa26b085c6a847e590ae1f923bec7e90ef9448e0ad80a0a243151c27c47a590ae1e92889c877106d43ee26a8530a13f135437e854f0a61331604c80d9222133060b080a0940f0364270814c93a700e404f49cb8d261a3c29a49c78d261a3c29549c38812101c1fb91049373152c84f4983807201c23cdc8570f3525ce19e813c92bf121c295493d85ba0b6c01a493b8d3219623e4c8450f9124e637e874c926701048a248518052006c21480b48a672114428452f8a66104c297470d8d1e0e7c50343498d1e1c32175c2d905d60d2402781d101b200d2496c335046124ae35186870e2a17fc37849258132224616c889091e306bc85f477f8efe21d43b54815902a1012474c7f91031238602088cf813e112445ec77d0fd22082448c39d06911dbe1cc83c0893f127c494472d813e1ddc038834590ce1dba143c291040a181a098c1312226233c14383c5068a0a1c39e818b0e590d168898131119e0d1488982870e9244e444d449f924a08d44954345a2263314448849f032a0d142a688c0912333148898287026222440c588cf0e7a0f12448d1130262257c467449fa2262252143c287222622ca143d1130132127c0c3841f050e105c470852b11d222f444848e983462302426c877109913fe38884fe91c3025c0648099093e061c09888cf0aa213fc291449f850e04c4474852311e223842918131083e105c4968cc50a6a025c064849f138524b627f893a91e323a42918287083e105c2988cc5126624b4392893c91d30a1c20f841711d214c439648e98132025c064872d1272153c0b842878262025c14380c9119e1cec4788522850f025c064828691c313fc4e348d981320e5c08a8184910b22144dc897311d1221644288d911c122160d18982850f274c459418b883e026420b85310a5612240c541318262025c06488c1050e2214448819921f6448c469c397077d221639682870262025c0648885117b128c45b4885883e105c89083990a551cb604c818722690a1e098809701922304360841f0132105c459872d13a6272c0d182870ea2061c44884a50a5504c604b88bd229e04c41e24391893e14d2098c8bd012e04c48a743458132025c4428e0f02c63ca2098c7430e22454404c8097019243ec4698cc1198a1a1c1c886a30a9e1bcc443887d0fbe05c44ab8895115e0d941688131068945561688344a2a302640c38551117a025c89c914f819222ca8a6c2f905ea061289cc099229d22f604b914d0a461c6445e91390192234a45ec8bd21f5453645e809921f615440c3488582aa056471d4883910a220a45ec8bd074e026404b8173019205c449c48bd8a9a22f489accc521f7025c8a84cc58132330479581751d81330604c817702fa3a3a45ec099012e44e40c3854f0192148c38c88d29157133c0bf813a914b450c04f4523812e0324143cec7198a330404c90fb1136453489a88a5050e0a141449155112a44e40c388d30a22148c37a88bd11062224442886f0fd61f5c8ab889101fe0bc4191831711961f34455515781320424073818511560e741cb88af215a22ca8aac0991e62025c0aa8e42a2a71e043fcc8770ff144d687d889b013244d287dc09921f54546064889aa29b0264889914d1166453e1cb83c705f206128a6d1130132061c798841f082e274c2958115030a0e74457833d1fad452e3b9809ca2931e543b95145a28a02728a3c46f0a0d45161eb91438efa1fa4400513587420a441848184a217201c4338782a1f73cc40ba8ec6946310ec02d80a113c7431c05c47f38fe61fd444049d3813200b401580190042105c4e581870a520e940c290fb1182068c44849cb9136066c46049c39136065c44849af825202323e7c86f0f9d1f7644287dc91b3066c46c4973832e068c499494587420a4249cc895226a226a3c9c1fd0b3513fe3c983ab0842103c014801911e2257c4a2867b095613fc37286e70ca224e4078495b872a450a49cc32d12720bac0ea85ec928b0eac478832d12b60eac478832d0f26257c04c8029003227ec4a282d70cfa443c17580f303aa12d41e282b712e61c6c4ef494592be251249cc679065a0b5c0ed82ea91e323c43c983ab13f6270c38d89cb127219e42d689bc927326bc25384b5228e12d44f18501221523c63c983ab0e6228c434786ad13a6451425384b511e2451c38683a51271451e2a6913ca28b)) (q (ReplayFast.packedGroup 6 0x5d40be902f1e6e40ac2e2844722c54ab69549012a557014c03752a9808215bc953d28b0139218e12d886320254a9602d843b2493499c05c817302ea4922951c15300b610ec12d80a10ee6431405c8175254305ac79b526fa4de1e02864c27f035e43221a0c341068607ba94fc42904e6013405a529d8b8a46ea94dc445088640bc815828325314a2694490caa53310fc0bf80bca52f026406c80f1039a00d2341c0f10d0603ca94ac6b306994a4e193911aa52310e42c683dea51f010412f928d8aea027c945d14307b14a263c09287a32e027a942c5c92507171c32c5281808249fe13f9259219549f606c927b81e203cc341911aa4f30f8c13e85870c15478e2df81af23c549de3be8814a4eb15a41ec52738fb22102938c5751f0d49be2df87d8a42b10e490a526da262182a935c48508b149a61058070a44f00e43c087830ff20d144039226a4cf135426d902b1e6e490621f9240a4cb1214931c0db08b1498601781e8a2eb11048ba525f88761634144925d87c6442c86540fb81f6006c07a525b93a6260e8cc8982a4b31e048cb9257849a027a92ac00b217d46f601c8215243246f44c1525389c61962928c4250bd2493e37091858db246948c28658a49b0e6c424524ba48a45c2924d1d51e6d491e2e2826f0bd949168cc89d2a487444479b524182fe02e291fc4df0cb148f64558f36a477109491cc6df0bd121d63bd87730ec2431443a5237801602ea91ac86f24671e048cb80a08e1f1dcc051439f873e1ae438752318e721b928c9c4412325476621c91d8a45f101c20a85eca19b433411f522d8b8a17b28f3c44123cd48ae3cd8404a453133409f522787c646ac2d283d8a44b131c27b5223891e0462910c801243f1df404e52158aea485290ec8030fed486e2458118a43315d41ec5217837a0f6290ac3d90b1a1fdc40183e2812b025440252138cf61b92908c04b01f1483e026826d0159483637e852aa4171af41a65209821e044c01a5207a18a02e2902c79b0f0a02e28f4c24704aa47a40565203817e430411f5201835e08fa86ec44721b947fe13e80baa3fb018c01a51fb89320fc28fcc24f23ef09fc8fa8781017547d63db85bd04fe1f64009823ea3e716f43ec51f1a37a0f628f7c27f21be42b28f5d1eb047d47b68d8808aa3d71efc40a51e9809a3e1a8f3c05321c147962d78070a3c70a2411f51e1898e20528efc1b100694776266813ca3b7116c07951bfa37e0c3a3c5c78b111147662c683e2a3af0124111808aa3ab03640a651d39b66474601c809ca39f43d46d951cd8b7a1e328e5d0b91f99472602980b8a38f11141f8519380a645d614480baa2b3014c05d51059e6e43f606c80f2a17309fc05e50ad8b7a427e13f824093871ae41cf834a90fb0a0c865487b82fe22ac43bc0090171087e10f8227061d21d605d800b047d21be13f90ca90cf09fc05d486585b2464a3afc0410ebd218e1e5917490c3110c88246f3812e43f21ebc3cb07ad0f6e1e583da87ab0f2c1ea43d987960f6223dc68b08f511f6345847c8d2f1a2c85c46858d0a1a5a23fc68b08fd1a1e34386f28deb1a1c37a46f78d0e1bda378c6870de10f9e1e683e687bf0f341ef43e5879a0f921f1c3cd07c50b8616782e085cb0b3c17243e1879a0f8242fc3832159212616c9158908b018c4e14827888e427a406c86f10191e2e437878a8fd321bc41347bf8fd21efa3cfc7e90f3d1e263f487888fb321dc3ec401590ee00523d6c8770f59035642480d4906321244184829909220a241fc87d10bd1d6e43e875a902721f443d47df90fa1f7a3f3c8450fcd1d76433875c900f219c403478d90ea1e323acc8750eb1204643a883e8c77219431d480f90c618ea406c8610c75101640884049017203c20247d9901a10123ebc81308091e36405840485e31f64178478b8fae0bc206ac78d01a91d6e3c580d4802b1d6c00a475d8eba00523acc7590029471604c8186a19710ec865492b871e24aa3c9c6910f250a5e3478296a223026488850f98d2243e20a5c0990295053e04c814e82a302640a843f5879e0fd21f7c3cf07dd1c26347870895c30c7c570434f85b20d3a387c68f0e1d053604c814c88b30f4422c40b3812e02ca05ac097016902b604b80ac8b371a442cd459f8d22167a2cbc6910b2d42be34890ae8b331a442cc459d8d2216721f8c3cf07e1159e1e98566836f0b6c0db40b1812e02c2057c097015d1246349849087571c441d550ff812e43fa42bc45b0a0d210e42b8842a387165410451c187ee02328dfc2e701e146f63fc876ca377111421151a589b246928dac3cb23691dd63ba8780a283110c8a051b9880e104c283477590ee1dd28dbc04f03d146d612d91748eeb1dd48d951b180be46c28d9c25b013d46c6030830e8ee31fa43b851af903202568cb809c8127024c00b8094a35b1b2c27c51ab80aa260a868c62920591f562a8875483df0bc431d90d10fa9079e0f7801d03cd46a61df91a7864a0cbc07851a589ae19628d1c629211d46863d081a8a33f05c451d517982c245e28cec7610f391fd654485b314d11f6e17887f50fb5466e19e8aa0a2b71d4c8ad87548f2f21dc3cb4f39805e03da41bc32d077d1e463c888369c233ce470881591c953ce60aa81631e7146663b6919790ee1dd28cac1d9045946161e88422a2e300e48c24a078132) (q (ReplayFast.packedGroup 6 0xd0622d84cd007a129c25683d70ffa0d04877844109ee13ec81785490d8224e48184343a05e110493791c8841b3b348098db3264e40a4266817500a600f41a08441041a085c038876d0ed61fe486292b1016d0836817817500a600f47e6820d016e1e043fc90f507b248648168569248e3e1a106cfcd205e434c80f848702ea1444029803d011a012c6678cd325621fdc40087950ee204ec09e806f00e2033c06883890236047c10a820d0fb603dc7c3888b106609b4240823506862d5c37b8bb70a4e1bf43e684bca56300f487a92b107b10d06266817500a600f46678cd323924b3c3c0878301a2034c3cb87f9068a04f41eb83d900de01c422f856b023e08341a05327a28e0232869c1750a22014c01e83cb011a333c669843b23921e043c187970ff20d14403806f07c20f8c08e91472052133496787d907ae04f406986ab0ab6117c869514789aa05bc8a3532583c2446a991c51d08ea0fc2990d1cd10694ac6958902ca63f0a0c05e531d84fe08f298dc5bd047d4c660a7924302994c4698883d6a62f018c1e783f710c14c560468097253a4342870c44121c14c4e213816d015d4c4641d9224a5e34bc40d4530f8fee4c36862930b8512432a984c56107e94c1e243859907e94c1628585070cf61abc32c460389aa121c2a683f50c0614aa981c39d029d4c0606092ff84e202c297ed22525861e2441e52fb82ea472297cc2010ac606da97bc54d0a0904b609691cea2af1b649429156a5eb03640b59226a5e710f43c652f1876e40c2977c4590cb14bb694580a2a5d711e40f752e988d64a12973c45b244b14f491252e582d64b8e06c814ea5c3108c0a786bb06954b7e3b6919723a14b76067800f01f20b7c0e452db84de033296bc7770ff643d2968c1d300694a8687a902ca3a705dc8d9c4cf027544162a98504811b02347664e4983d220a62bf83f48eb716fc11f44d389a2134c231c463097f20a4407447d889611f423189991059023672492a11c9202348148163013a1de487787a50ee6204486291d32366333c6699105097e407c1e792d0897f392404690292366474c8828163013a1dcc8628cd1199e334c66a843b00b64adc05c92c31e6e05e481584e1008e04a406c9013079a02743bb87fb0ee6200c1f083e312660f6423a844b0d2e161c2ab845b08be15a441684bf08b203dc41f875b0cee1a843ac92850cb206b42b3510582c602743bb87fb0ee6200c86283f72026407c21d805b256e432c1f0910501724b0c79b8475080e102c06c817325b640aa8e9ce491b660234814816323a61ddc3fd834525ad4b6e0a892d9938614d296bc0530072404c96ad1e507b113263ed883308fa1a5c26484f6a5a701bc038811f03e21f6a968c06310c240ac21f817d0a7a131c961851d0a3e02f40d381a909ee016402b838f063a112c3ed883308fd4b3e2668175240a04ea956c12723614a860209012a36746cc816527d804a07aa938c289205e499e2e590dc825704ac092830ea3673924046902902c64ab2431c11f0eeb1f6c419422780721dcc3bb8803068a0f8c2d490da81eb430405e408da366109404681531c92055479b84db01b2444495d814f073a11bc283854d031a0be409280f301ea013c88d408d9c92404c020809d0ee61e5486291b30eea407c1e788632542499c028800900a621846d9902b008e04a4455808d01224b1c79b80c9044e05ac93e5267884a0f3c93392c3017240ac938802110c14a761e7929ca59b069c965c7a50f094b2686292c2a54305d49509174a36739244318775203e40b480991b300a636cc964815302aa4b0479b5115808e4452964c775203e0f3c7248863205a404c8d9805110c240ac0048041013a1dcc3ca88ab1e6e1ddc3fd80531b6615bc1ed845b008e04a487ec16b21f94b1e024808d0122088c06451cf82460c3a8d9c041239e46ca962c067061d473e3b990c5258640ac3bb87fb079e218403191cea58710fc0be80b8a583036495fc047244f11bc09480f2a2c70e741a547759c921dd480992bf00824adc79b842500b610ec8b187f7243244141eb8f872196116c06c804f244e03cc0948db2a57f01042128153013a1dcc3bb90c50ff6441486552a587a64942241c48308b1441695883d88eeb3924816901300821dd488292a4a56f016c21d817502aa4a8e05c90c70139441672492a32059218e7249105256e218a95ec28901794aee21286e108e61432958c5690aea4ac47c352b98b8a437604c90dca2eb05cc0ba8cc51e6d218e809804125720f3c431902d084a45d404e81551e6e026426d80d923aa053c0b9839d24e202e43c087f907ae116c424850ca4e310b422084230b8a40ba8bac7730eee43143fd83d90ad245d493852b990c640b40a99013008202743b98777218a1fec1ec856924e245d495bc05307ee36ca958c27f05123f34923902ea2eb0f3c212926722ea40bc2e28445248e108c7e6809904fe3cdc0ba80b6a20b39249589104a56b14340a79243873a2122882d0130082407c431902d07f2458c3b987f7013a0f5c0aa845b008e04a4882516380b610ec8629163017200c40b9817524854ace9318658a563407c02d843b1c92218c81681532026010404e8773218a200c05c926707c205cc0be84752056458c2a684110a594abe10a90daa2c7016c21d8425218a432c05c92670512) (ReplayFast.packedGroup 6 0x13ac80f464f849e10ec8f744eb811a0fbc214902d0b7a01540538153084e40a420581591e6e47540b980d90096404c01e8ecd0876193c8e484eb0f022c563fc83d695cb1714306464f87961f643c6876d0fee0e221f7d013007a0f2c03580a702a602347668053009644241a180b50196091c138826d205a3e1c2bb81af15ca3cdc32791c90f021eb43fc801507de1ae2572c08d014e054c02580b500d644240658271205a16f48098ecd00a60f2c0ac9029228e40ac49cc43f099e4b0c3c48814911700f421d91c922a60f62432c681264920fe0d781c49067035c187482d87b21ffc40087b10ee207140058070901748ac09f47db86961aec21147d38d8217c23c7c7d303891bde87281c48ab700d407281ec841b1dc403840d38aba1962055c6291f99029e046804b1d9a083421390290156029c3c087972226034c2ad902b244a116c09480f3019e036491e455b81a6029c3c087f9015602341068429205a404c20584090ab63cdc06c91d5029e0e740c08129011a012c04b8cd119aa03cc078845b0d723e1c17391b123be0c3a35cc0430aee0f6a2dcc08d0486427c0d78fcd241e3e1a2adc0d3014e1e0488987f90f2e02ac7668343011a083480983cb085240b421390290096133409d80cf000604a442280f3203e116c21d84fb07b6174c3ec40d3814e1e14421878122261e5c0558ecd068602341069013079610a481684272052333c66981691e6e133409d813d01a6156c815843f0a7a489428f87d909f2117c1c586a90b6e16e4362883f110e1bc22adc08d20260f2c214902d108a407c21d91f2814f02341069013079610a481684272052102c766804b014e3cdc0b480d923aa053c1ce855b2056063421f84c7021203cc22d932124490a8602d86f6814f02ac7668343011a08342139029025e029c2ad902b030e14f496192990d72002406080a911563f3457287950542468237bc43b0171029e766808d041a02ac053855b0d7340ac046804b2586014402d901f02524702355c8071015156e355820d01563b341a180b90876156a355c20d01563b3402d855b908a407a055c08d041a10a481690131b6602ac2abc78109031fe487a4389807a0f5c37b806e81573b346d9805306860234106840b2586472405b902b088210ec13e902f203e02ac79b816901b247540a7818103060d060469013007a10a4816840d080e012c6688cd521ea20043b8807100de085408d8f8701e20b9c1a5830f0d72165430840ab9b6602ac7668343239210ec80f83fb00a64b0c81580b7011a0834809803d085240b421390290096333c66990f50fee20043ca8771027604f403780cf01a20e2408d92d3090e03cc419834109022cb2055cecd0686014c05b80ab04fe3f32055c08d041a02ac0538ecd0686014c05b827d202600f4214902d21ea20043b8807108ff082c163434382ea155c79b420d9d9a02340259013041a11fc79b816901b20d0c81485570c9e156c3c0878522261e94355902b0a7a48940d386f788b64582355c47f1e6e193c2ad8781222602340258169015e03047e680b501b213848ea814f03060cec35584030b6a16fc81790dd0252235c07980f108b613dc0d19169121d1aae3db8247213d193e06c808d02d2110421d843f205e407c81583cf09c243748ea814f0b9a060c1a5455b8aae02340258169015e03048e54557811a05a40b9817d23aa13848154343841a02340258ecd202611fc79b8169015e03047e680b5048e036426d9111029e0cec1ce855b0aae1e043c287b70f4a0d0c0c682f9021249ec94f90ad20590d0e8ba834310c9156e23f8f37011a05a426d804b015e03047e68441087640bc98a901e8aaf02340b49175217111fe03583cb199e334c0ba8557205610fc267855b205214f423f87810f0a1e5c88987d90f4a22ac09e9225034e06a406880d30d56117c18e81210f1e17043b4447f82ea155c815855b205214f4267843f0796023402592c300a2002402d91d3203e1e6c3cb840510820fdc23f851d1f9a11d494d83f08ab7155c815808d009605bc2ad87810f2e22ac06792268ab7023487f80c11f9a155c815827f2531155e98b901f0876016c9939029099a14440ba83cb199e334c05c92cf0f021e0c00180d101a61e5c3fc87d9100e04f435583d707b20f841f1845f0aae435223fc08d260216f481643438a6e153c978420da0260f2c766808d009636cc01e8053041a40ac96187810f5a1fe41a18f3702d202bc05a80cb048e09b41388f87205a06bc2bb801507b60fbe22d92dc86873b348098db300a60834815843f02fa4b0c3c08783068a201c3c287a5099e1e5c09e88ab019e0344069834310860f2c6678cd30fb21aac1f790290a7a4bf422f851d08fe20b42e0883e87df3b346d98053041a40ac96187810f2e05f4267813d025e061c046804b02de43fc05a80cb056a08ec5734343807a0f8c037807103e6046c08f87f9079602340258ccf19a61f641eb83d90d56156c22d866b01e618ec0b787db20520e0c29e81a8841b404c766808d0096334466a820d1e6e05a406c84e1015e02d48ea814f019609c415a826d030640b47c3834b0aee193c31f864d0b06246c9388b14841b3b340ba9327205213348098db321a6407c22183cb011a025c6688cd5090e0834238846906820fbc1a18443079e172c2c9923f0845)))) (q (q (ReplayFast.packedGroup 6 0x4d0e9a180a099a7135434bc42519a5040e0818696a7570c6434252c580ca4b128fac16d23e94ea61848230a74f4c5c77653a589aa110c29553a382b621ea9d0c053086a434e869806ea73f0afc13b539d8aea4a9a9cdc02f003a03da79cc04f1e7207b29ccc0a504ed4e5e40e8448a3770f3c8dd539580a610d48e4877f26e94e4e0aa9300a723040c23e538f865e0f0a9c6c045015d49f600b927c8ec71d8c172538b85820f128b1c14f22c605329c4c17502714e1e3bb87fb270b010c90c5383809e03dc9c0c02f03d54dfe1aa8a94a6fb10ec997537b886a11229bcc17f23914d7e13380a28b47168c55b4bb18cc21a12585cb0b1d4e15bc7584b0b8aea15c47704b098c5e18ac7eb437386da0dcc1b08bbe960f2c245ce8b0706a62c2a5cecb0906ae0d745ce4b87a6be2e1c2d38b84975709bc9504ba580a642fc0384b9b9dee3bb42268d6e96c305fc19e8b6093570b5c16e89aa96132c245cd836917492e8e9bc8bb117460d4c5d55379a6f22e941af8b9ca6f30d641b58b9a821700f48f89374820f042c0838034a6ef0f644748448a6eb00f403753738082027a9b8c43501754dbe2d98a74a4230b5c16e921090f71e54862843f10f54db63cd881ca6d715bc1ec53698f5e1e62953c041254d4d9e0888034a6cb164c1fa47678c5218d482a40b780a602da31dc7670c752dae289869696c710d405e4b5f96d62d8c1af8b5ea6c710749b0c40b0bd122063b38880a6bf16cc2d48beca6bb010445283d6a6b7107420993598d221a3c303535780b6014c6d0535580a601c29a9c04f01e11d7e1e5875e91574a6486188aaa6a331dc8658d149067013c07d80f305ae20ca9a7d1b101214d369a685af0b662faa9a6cb870b5a2e0a9a5c5d10f194d2602989e2a68f05cc296534590ee04ea9a1d0f109ed4d0626684f8a67f131c21887d8a67b15445a1533b892e0fc299cc777232e1fec40c83d70892116c29b8508a66f10d48e4450f80b60f8a284c5090816143a99ac4d5090e4342990d197218a4c8404e53338082436a897c045225d4cc6377851ea65f016c1f0532d907613ea995c4f90f3e20f2994c3d7107613da993c42922114c963bd8787013e4c8600080b8a62b16f412145d38ba613e2981c05507c14c06020809ca5e3008c26d816d029e4444921850aa25f10a498046b185ca44bc09045f38f9a07922f5c5eb081a17ca0ffc035127a07fc18746af8d5e1ac421152dd871e1bc2969c017004a07b2958c6a922a944ae330871f22561a121a6c14306994a969528b87170a168c5c152a5a54a16c42d58be8a54b2fb42d28beaa54317142f7529b8d5a0d2289cc4c722714a1e26a844708454a0e01f8269013d49c6000809ca493027c00589829e6f0f3479b50b58dfa42d291fc26d016946be0b191af1f0d334e2a98cd2a47b16d436085ee8de70134379520d8b8a4a942115207868a0e22901d30323a9047602a803d07961db4402881900de0f84224811d0a82067c04e89330eee11f43fd866b07b147de20e85eca3eb136c28351ef883a141a895d12b077147a62a790d0a397012c0b780b4a343119c2369284a2eb13848b0c16923a9454e87288bd1f0d43b623a90d0a1cb00e486dc1630139434e7668448a1a3111c90650bfa40e1daa84fc5f30bda1abc941475d8eba1dda817c547205b05d4815c43520261122814c7891041407e266878d102d404e40b90c523913f360ba80b89f0f151c2244f37a3b216dc3554ecd8ee220826d9c6fd0a5d02ae05583e289d710bc27548f184a623c266ac21504a642fa669c6df0a0933464248150999f1db43b587ad100607142d083e28f871dec3b987b110060f8c2d485a1038911362178039250e11322dcc8071035113602a876d100a1132275c055044e0272226c3e30b5246aa1a0c627002904de26687d88157169486d40a7a18a1f0a046c43f02fa02f200ac3411b66005403183cf011a01140538153012e404c09b840b084e10a4814902d02b23cdc06c8035029e06b419d80ab0b7a0d046d980a702a60234060920f23d23e1c121834380861ed48764137a0260d046d9808d008a029c0a980af01823f34868808d068236cc0538153008a02bc0608fcd016a091c94f8f87026b06bc021857521ae43941ec41018046024200ac015203d0356270818c802b3b3421d805b079a0d046d980a7011a333c6698343026e3e1c0d784eb018202e47e687810f06092413f87b70ff2201c901823d07c217042e19013008600541eb83d9026a113408080d50cd6203a275c08d068236cc02280a702a6442487f80ad081610a48099029048e40b402181590b7a15dc79b83d901b21ffc0a78761067616e209bc3411b66029c0a9808d253e40b409b8f3701b22cb47e6824f09d52cb6060920e89d747bc8fb833b098a053a09bc0a702a6023494f902d068236cc02281592052109c87f80b50182091c9248fcd0f0247bc09b91f487df093c02990ad04fe0e763b08787016d0d0627580a702a602341f784272052102c0ac8f3723aa03640a7839d02e6012c20480971d9a014c66887f7165a43140d691c9016e00d4220827d00ca0d048174cd1811a0fbc809842925412cb6029808d07de10a481685bd014e054c21390290816056479b91d501b2053c1ce833b0ffe1fdc3b090c5048a4b0c13e8289205640bc0c0834089d7) (ReplayFast.packedGroup 6 0x220c3f7886d0132030c510910f13420e0c10c8711284a154c50582a5144a1ce450e831f0d0a198423789ee854b086438886a90a22145c8e289368317030c51082190e921cf45058a2521ee26841c582a311b2062c44389370fbe145c95881751da10a1e04c80c31442443c4d082190e220e0c1dc831f063a287414388ec8547030c51082190e221d2439e88d91416289449b838b2815030e10c871101860a8c4de87410e862874505865d05de0a9443f886d0fd21a1419188ed13ae12bc25189ef13fe13b489d42ef8d82030c10c82a3137a1d0c1a889a106be0d944ca940f12310a960618219054626f43a08a1d0cba1d0c505835113421a943888099012e1b3c27484f102e22462151c2a314160a940d188ec854b0a8c50580c30132066c50189368547030c1a889a107060d6410c87110e7e0bbc1518a1d0fde19744368684850f12e44eb40c3850e26f4061897b054a0d643d942a5850e1b0410c8753018625ec5128287137a0e1c35182190e22154417791c5126e0a8c3f588830de21a1c2fa851b052a27fc14e8493093a27bc8958a1c854708641778711012e0dc2061ca25050e26f41c382190e22025c15182a501860bbc268837187720a7431b42ef863e0c7450e84b711d90a961b7837112d1030e10c82870d821d4450589bd144a1a8c38880c305de0c7447684b1094a27bc4ff90bb16d61c2c43c40c394160a8c14389bd054a0a7446280970346030c04188ec86e30dac9ff8994854b086414386c10ea2282c51289bd070e1c4415289ef0e260ee40cd83708e27289414389bd070e1a8c10c87110fd61fb444188130d0e42ec28b837186b224dc49289a0854b107c20b8497096214ac44242a392a20a9448c86c105460862152c287137a0a9418d8a25070e08643888371077213463f5888312550a8e20f840f0132025c0b8855322cd0a1e14382a312f50a1e1ca828705762312143c421082e0a1c14a42a38d82108420780970bd213443898131054609dc4b44713857a25a44ab942a89a32544153813112ae268411a84d084330064014821909fe28843e78a250e261c5c50e8a0b0f9a12dc4da47cf84320eac3e7832d07320f1c10c83ab0f9e0b0c46247cf843213fc510872b13791ece9fd89a08433086437ac0970c6f03244624219a85225a410c826f118a0afca16939e8433086431b89bd27562654a14896927fe50b231bd42909a313444b44219a85225a410c89bd09a30b04462421984320e0c1c39422843350a404b82191ca63e4401f81af217911ee3bd809e84330a7418983b90fde1fac3e787dd0432505451090f71342455431c82e28433025c7298155053a0c4c1dc87f110b21fac44187ef105e1ecc3e7942912d2231415f82b512a225ec0f885b3143a086423d8ed6843300e401f821888f70a2444780a30ee6200c43d86f5144a0d444d09417047618dc21a85a90f1a143c4eb84d1094211ec4ff542d92a216cc3e68a1ca853091c210840f0bda025ca148e8904ae4102a15c235134150a604b825b04b2394a9d5c3532755509e28094258132025c0b8891906ae3842a11c9a106a22892a10c325283f19f488d53ab86d6268487b8a208cc7198c9d5541d844607a2a0dc5010dcd4fee04c93fa8d0f1c643518686a8330e6c30654178b7a096c04f877b0a66176ca0ac66905c54e7e04b802b003207b49cf81eaa82710d49a4d34923a143de04c910e9253220c378424182fe24a209fd0f70f2a090411e8403001e04fa07ac44101ea478a85ec09f217a0722a08c6d927951d763ae809ea79b13349e691490141236604c8187083e105c46c87490e7a14aaa07c41f081e026404b817101de1412354c6a90d0d4b7e01c805325be01c2a06c569254d502e35485170d0d50262d792a6a80f0e5c1e154058dfa1d3a442d1c51109500e1958677223549e621d92788fcb1f943bc54018842103c13785eea7ff10842078097064e075413c911b0d0219f42f448cb913e16cc46553fd8dbe09da9fdc39b0b0948d612692349183230c46080348edf0cc43a0876e935f011c4d753f98ce61a7a9efd3df0a394fde3c48846a7eb07f41155227808e040491353f382c6028286cc1af21b14fc606880fd02754fbe2458595061d4fb60b49108a6f310fc9bc53eb8cb2172c1e99286a2cb014c8b253db87664f6a9f4c427228d4e9624393a4a7ab13349ea5173a2e613e202bc05702f202e285fd0bf00dd4f9e72e8257203145ee00b917aa55f00ec95753e588724eda9f1c06307e54f862ae8596a7bf211c3c480b8a7bb13340ba813ca7b71b241be43ff87fe004420093d5067a4f663ce93d78ec2090a9eac33d02be04fa9e9c16522d94f4610e81b103c94f3e06b812301ed4f360ae813aa1e343c405053cb8af615e432c411d885e04728fbc40b23ed4f260be8ba4a78f05ec8e453c5807a4f0e40c881710361fe4401834501560f629e0c153254d4cbe21d932ea4f3016c862880324f202ea202c5bd04b20cf420287d70f361d8409f800f26294efe266815902754ef60b2853d098e46b29ddc03d07ad4d1e02083d6a647131c40890c50a7a4b0c0be805126454cbe40190c500b64cbc05c8475268d4ee602991bca76f01541f153b584ca027a42bc15310ad4ece0b192a8a763058c90fc4f9243e20f29d7c4e1091a038422c53ada2920272430c3cf10c1)) (q (ReplayFast.packedGroup 6 0x268630e8014931b1ec486b497b8ec24c524b4c4c70a3924ce3b988110a3d215e2ff851e908b1a042be475d82c64c048cb875c8f3b04a4963475d90321342168c98d0c0d04ce024941c806f157485740079a5a00dc62680070ee633f4980816119bd001e67e80071a7a00dc62682d505a60f2c020875900a6307409982d102aa3262168c153258104ce01b8c4d00820b5416983cb0eb2014c60e8047000e34f409992f5193104ce3ca82d505a24e22003c007006e31340998037189a33f402083cb126632fc16a82d30eba1d643b993328ebb014402d80531a32307411181c387ee4452099c253194d001e01b8c4d000e465c3ce4007903225a401b8c4d086a0b4416981c30b6a107412187610ef64c9404f80a102e6001c0a991d50fae04cc64c41c3806e31340e188570ee625ec01b8c4d05aa0b4c2128cfd1a7a0f2c020875d0eb234640298c1d108a223c6a0497b8eee1fec2f6856919fa254602083d8926700dc62689330ef61d841268950926700dc626824d10af00dc626879d813e010467e4401a68e215c980437f879624ca01bc1c300960dfc6968037197e0dc44bd437f806e32fc16882cf02a605a40b78cdf193234f41d893dd0f3a1f9c125837a806f34b40e18401000200dc1bf80ad19fa030401e8c1c86ff10d41bf4401838610040298c1d225e03040228d45016202b42138d3d02a60b440b48cdf1932151c36584cd26564f724cac54709ed100621a81c305aa0b4c025837f016a109c67e8d3d07961d6440b8f8686ff0b540a9816f02d234f49678c988387070c65f837f183a014c6968401189a09c44b4c6271a89100612389d30072091c16a82d105a61dec3b987610eb21004121447b82d633121bfc1c3197e091c16882d312d231341bf8d3d19be11ec653826f1a8a4c543b08d2d0ef610d405093252246054c0b98cc5193111ee0e18cbf12d23134123803f08f6070c65f8969189a00fc12382d3059e1ec40e4857519f90dfe0e18cbf12d231341bf8ca702c626521bfc24705a20b4c1378cdf1a8a4c548a2837e932b070c65f8969189a091c16882d3007e028c3bd91970ec2206412183fd1f0e34b24b4c24705a20b4c167912f04da351465393150ae21ee43d781c9008633f21bfc2d1059e059c365837e8ebb016c1e682d505a61d720e1c24712a21d843bd89690002070c92b8c4c838734b40e18ca704e625ee3178d4483870b3c123895112d200043dc87af05a608440e14969848e25443b0878710ce10d4696495185a20b4c98e493780aa4dd2495c42f276d246626a92f68d4f1a9c81848878092433a3f4c129244d1d4602092568d4f1d4481c87e90d4e20623f4c75120721fa47c346a78d4e394c8cb933320391d463a888871dae10d44958919089124ae21286a71ca6206480e87f9232e010404f83d9048e15a491649198d4e394c31b903f09aa109429b901d0082246423785692782141a48cc6a71ca618dc81f8919204e24ac7a092b71dad24ae22384d5084a339c67180992419249631a80148d4f40c43538dbd0c6a3f5c897875092331a9c6de8541262e40fa476c443084523160718034911f10c429c8448910b16bc96f46a7a03a00f43538e53002a22141ec92a70fee054c0b18155218a40e47a084db23aa05cc99b8ed6910b005444288878c3a410a442c6a71ca6407400a88850ad200f42b7857520823e448f286350eda3f5c8cb924721ca109481c488580a63b5a31bc4310c6d220e02992c290ff131c27c487982d60e22436c1af0aea3352417c3d122a11fbe01e825b25ae027a3eec5a5276d1f3e10b820d21e91a9e81887ef2072109c3ee87ef2072109c80e87e9089220643fc93bb08b6202c7a086a70f9d202e213816f01b2136c95a91608d4f40743f484490fde20643fc93bb007a0f64335881710220f2c6708ce5099e05dc3ec851d08c7147c2ac844b0d4e118a3f7c5470fd21fbc0a9901d007a112440c87f921ea4864820929f1f211fbe80e803d0fde206440b91130ff20f642b4880b105d21660288388905f407401e83cb21ea48648208f91085209cc94f81691e8213343c687d389f216d43e9480ba03a00f41ec856907f610cc27c90430d8243d490c90411f2210a42e287f184e617c23f7c4490fd310d476b47df8c5e00523eec5410f9f451c81f47c78f5e1f1a3d9c09f25921dca3a8c627208111fe13e847e8e2f00e48b8919927691c4e1e684c7086e1e32385d2c9102d1bde27b843121de4e5a37ac43f26451b3e21a90131f0d1aa621391f48293052490546878dee0f62249c20f0492014c01d849300e118de2a084488c1f05f421f853d098e4f7a304c0d902a1134621a8f86896310fc05c449da4ea17b2249c76b218a1db43db90c8841b0834400438b8c1e10543044371885202d21a8c33d0b7e202a177c0d902950a961e7806723bd0a8e244852c850f199435285d50d99086604c80970317386470840c38132086438880c31442062c88789a1050e25a41aa835b06c226f44ca89190e8e0a8c07780e7143a22244f788ed10da0c8c5d842878186288410c8711050e26f43a38a1d0546222443685b312a24ffc3318994854702640618a21221e0a8c4d04287818628840c58099221e26841a9899506ae246407388ed225a02640618a210316443c4d08357284e24620c5c6f5031626f414e82870fd6) (q (ReplayFast.packedGroup 6 0x90c037872d071a170c2ac832103e207baa5cc181061d319e6328c670cb152de20e850ca96b10cc78342cb87260b2aa29c5bf28a552ce0209476a9631b2427e54af9f7e4c5c7d3540d82a650327c6c2531f1952b69aa856923e152ae0ba93bea95321242f554a7a62e40eaa52c12901e1528e21a804128e21124a50c195033e42faa4fc7f7100243143b8847ea93b094c6c6549b8a6e112223fd35508fe4562a4cc05326aa10d423f80baa92f223c75753318882133c0bf9330a92b05f41505483a18a520aa49c2230387018c0e15491808e4ab604792ad012551ee22286fd0a5618342468421081a51eaa47d485058e0b341ca9107271d4fae2c393eaa91b0c3ca4082cb29170e64306548984f20b1aa43c161002952061469480a8a70104a29548585ae0b6c0f2548388f605cc1505481851e0c3aa3fd0cb0bfa143aa3ec17528e9483623d91552486483243cc0d910f150c616b9430a8f74f7ca2354798aa24342a3bc09f232e20643b990c5086a517c8e4819926f511f6401877280bb017423e5475867a4c540078138a8e715a48bd448989124342a38c4351032205c40d9197218a0d148e891c903224aaaa37c16702b63d62a36c4e7084551ae81f81670e1d1ed63da875aa8d315dc42750bf80a642faa33c68f071513d626384f4a8cb00bc00e80f8a8c74a6c306546185ce4b12a2fc9d323324aaaa2ec68d0d1e1d52a2dc25b13a54fbe22287570ea61a7437f92c507e24fbc1f95459867a4772a2bc8010efa4dcaa2ac25b26e518063768600a8a71104a28c28910eb21d404f544f9f22054291bc09f0ef61dcc3b090c5246e4c6aa26c5bd109d512e22d8b14a8930a3c37f838aa3230cf40ad813f0e1d18062c386008803465c3fc8400a26711b489946c58d8a4642a23c0410a0a142c22d8153219d48360b5920c90b3008c42c487f8a7a21faa22c33d027d510e0fc892c89a713342695441870607baa1fc46f0a1150e61c98848a75b05549d69438a87b0f4c0d980349b6715446d9543b89b60542a1cc15523a550de2e1878ca6974d2c27c54358cf2160a261c12908de130aa19c48707ea18142955431864a0c3aa17c5750d0d476e09491daa85b10f4820542b88e20ba407b542988b64eea80fc5bf203d509e17380faa84b0a042df81af23d5508e365815f09f102ae02a803d015550761e591f2a82f1cf414b54158ff20f52a07c3950781502e10a883ea7ff15bc427c3d9109e176a9e4c15724ae1e8c3cb93c8906320c408150d588be117486a538380de01c408d820b27054f0623493c0a7f7131c8f953eb84fa0e2a9efc6d70dba4faa9eec6bb069d4f5e24b874ca7a3074401a53cf8b2a0fd29e6c15727930cf481c53c5a7d240129e0c0db09054d1e9a3876c8c070f3c30153b5848e28829d5c33d02ae2c7a9cfc15703554e5e0b9813ca7134fa46f5513b9f0e379225fc44b097e44ea9b2c819268f1fe49c253378e061afa07ec1ab070203f435852e3884e05bc28646038c064a1a964c16925c5480622581ee880b133c202434386864802093c127259149ce267927323e904d61248134a6571edc98d531d85ae0b6c0f55307885e10c47f552f785ba0b5c07b52f58a8e3ff2979c4cf23bd1f5637e87d4a017187480552f185ae0b6c32286550afa07aa972c0470246035c07952d7844a087418752d186760912967c109061d4b261739352a56b048c06b8118a4af05dc92b52018b7a095490052b1899a477a94bc7a922d949a63138e3ea4170124112920aa4c300bc0f2525782ae45b2913c4cd244d494e2bb88c6a44f056427b511188de202a06ec10901ba4442911c3b70a8606a290ac713106a4ef2906c4db0a19482e17381e4a3eb05dc267851ca3bf055c20251cb81b205a4079460989c218228e2c16905dd45c60b2853d277a1e448b649ff884e27fa8b3c1610351455626d92e4a2a315248a3c3b50351078e0f192d0a28b006c930514385ae0b6c0f6512d84420b9c0f3512b80a249a48bd4ad195a2169c56951238c1205c245cc3cf07f222e287bc40b083a17ba867c0a322860f5a4ebc04102b60cf44eb80a2a19313342638d82a1871a441fa475b835e1d6a85ec163244942ee21285e9083a141250ec407143942be02a93c4a15b27bc31b504388624106267878ca07f131c2df92f28fbb1ddc1a28773100610dc3ee91aaa073133c0bb813ca06313e41fd8448a04f0b7416c814e821f043c0849352937315044dc501d8ad24942809c53f08911f9605187e506f53f5e112808a9f23139492945f1803e00cc0f24415880e10542f84f418d02446a76bc63f0c9a1602729c693022a0c3a708c325280d36f616382c9065a08ba3dcc6790b011ebe3dc87af0391351640c91972665350638988169a7b0f64474c8e9111d34b636085ea9a33058c953468780861a1a358c3170d61339e0ac92ce99cb013c94b40f5851203d2671c15d2799338621f93c8973b109c978437386e62e7266fc42f1f0d13ae01c84ea8c9f016c3274cd580864852662c443260d180e221860287ff05649ee401380260ffa65fc0652445329e12790ac9933011c9e74b6b80924f42287c43b0a1d28962229364890713742414a21884e472a50ec4150bdd282e2df824294074a64861814093ff136c8dd49ef91d20f624ebc77b0b7e4f5a4dec28902fa03d24dac16b2581) (ReplayFast.packedGroup 6 0x2e861ae8b1b185a2e842a38cb90a8232ec26a83b519860b6463a8cbd04d62ea413b8a80975332f458d8c2d04d60d7416b835304ee29fa5d0c2d905ae2a841a98a9896370d74328864505fa0bcc16c83bf195643fc65c854716361ba4993816923363212593caa115320d4c5544b2389b6409a1aec35d0a8e32e42a08cbb27d2032258dc2d905ae2c6c5918bd506a62f2a591c2d905ae0d641b58bc096370b6416b8bc5179a0d7c5ec435d99560bf417983bf05b20b5c58d8bc5179a0d741ad8b2729b22eba58dc2d905ae2c6c5e0836906ce2c8ca6c8ba896370b5c1a9835706aa2e8458d94d9814a0322a6bc0471279535602082570146275c3b9800f0f2a4f52a69c0f3065203e2a35c25728d550b60aa942ca9a30554799542d8f2a50b400891d289fb059427e54cf8ac21662a66c6810cb1529e846853d2125121624294a6a99704ac9cd53778ad24ddaa63c0d902e1530e209850ca97f2014a2f515789aa109423793c112321b848ab522b899e48ac81c46a988b61aa290ed21d28bd529e07094a6a90b517c23e90e4a177154c36f8425217646842f4547b8ad242eaa3ac6df0bd5517e02a91d8a86f0cec0a852ff88524bfa505c25114153cde2148271009602c2505c33d14151b1626681590d891e2e266805508723cda122c00f048913f636584fc875f0ebc3c553d1a90a09bc97853a7899a004c8ef53978c3a184c82a538382b649229afc4cf02ee055421e93ad013a00443b98811208617dc28f5249807e4d7a0dfc961037e25aa505c1af14153e0e12b82531f05490e12c9474a277467409c4c2b985630a418747b987a6102420d85ef0f7217b2893c049290943b61288e469f1b18747184d998c623a2a6a2c10924f534a634984bc9a4b094c6524d1780821fe4a5f4d138ea612cc3a74c799a8a337a63ac46f0d2d1ed63da93849373151c4dc4c1b8a92421a5cdc647224d25ce12d8f8c90f3058c0b08ece8e5b11bc90644d38f021e0c3fc834525a90e3609c813d001e100c12140d185e203441c68041013e1ddc3fd83d90ad61dcc40190c526ba46d41e584d32492088c0e1872d1a52349483990890876016c9be80572586435426594368e5b01043bb87fb07b21dcc401875d0b42143c83d44d3808e010404f87770ff60f642b9856b0ee6200c3ca935d08b646d492482230e5a04a487e81c310b2408c68b8d131ea605d4269897290b31684287472d8082054ca438389086a306a1c4c15502c23cf2178c09b071a03448da8d990e5a10ac020809f0eee1fec1ec88590ad20d143b988030f2a43149ae845b009e21e4a2980c511722e6c6ee8d271a563494844909500a6517c1c4938325860bc47ae82e9211e41cc9d792669737027c8cb8819086a16bc96f913a90f3010404f87770ff621e41ec4859813e1ddc1a294c71b711cb602091b5013e1ddc3fd83d9068a013c39688791736216421a85af25be36140b58c1ba2aa11ec92193389737514c020809f0ee61e54862877b0ec221ec8c8833d04fa44e45cd92fb1bb92e6e020809f0eee1fec1ec919710321dcc401937b0c6216bc2d0853725be143c60d8c191be237ac6f98dd309aa51ea43cc09f0eee0d14a6394c290b337747ae805310f11cb66dc94b30029034606891b5071a010477b809f232e20643968eff111e3c1498b8cdf1dd91cb68da8041071a034404f87770ff60f648cb88190ee6200c77b86371e0a13549d3861d1e1210bc31885a111c23c2c1ef853721d90e2609793d502e2033c004838881a346d47698161071a010404f919710321de48778d6f18ea31e404d8b9b1dee031430e86371e123c1422288591dfe1cb40688f0b1d3a121c2a886fd09c214aa42cc041013e465c40c8ef70c6e3c145cd8161254e15cc2b58b0b0eee1fec1a287730f2a4d74a658e9d013222e422d8d6f009e4e5c0b580d910b24f4407c54cb89aa010404f861d1e121dcc3ca877b0ec231ec63b9191067a09f489c88e10c6214dca3d8f0aa72f135463a8c79147605ac74e854d09a60cf49cb9140a99320c48a254c780a64792a57c0d5029d4926020928d00823ec404f87730eee465c40187fb103252bc1ec4d99a492010404f8777068a1fec1ec93850b5e4d546cc5249808235bc7588b0b042a49243434f8d84ae3e32a62c05b19a9529e2338458a58318c4353488589aa4502418c22104360c3a1c6c38d236a01044188885254e02743b99197100620649609458a77f28e42d28a48a58316842878257236a408c31b94a6910b095c0a994c502aa4b0479e4831871a2214418487782ea21dc9df4885a36a2214a6154c582c2058c81a54c382c236e2442c38d110a521a418d1b500824a9c04e8777068a16bc9aa8830a95f18dc2d0850f295d530610083f4910b528c44292a6871b46d41c654bf87b215a42f554bd885e11220ffc1ff04060c3aa4ec257293952ee12b86a6a5770bdc95d540d884a17ac87b940d0a15516612b80149063095c6dc438d84ae3b4a190c17528b10bc602093550642014c21d937d276e0a84865868b01fe07cc1c682f1258620c295dc2f505354ace21292bb0a1a1b64959513987f60ff48c15031808e4b9407c82dd061d1cb62a286c920611566364913883e3223c6b640d182ba4d7422e8041013e1ddc3fd83d90cd60d143b987950ef61d848c893d5067a003c00480d123ba))))) (q (q (q (ReplayFast.packedGroup 6 0xb6416e80d502a602843b98779218a43bc05c92c302e6295c0a88bc519552f5627b8247127a096c60c8c851a4924f604d843500d600e4062947108fe1124a5091d08caf13dc32b893d192a300c58dc25b175124f632b84f701aa054c58d8773218a189c49e4bc5898a151c9a54ba9807251da49ecc1900a6504c961817312792c6e0a991d1014230641358c0695d332549418c83190a091c6608c8694af0b6416e943a927b0b6416e8c95178a34fa32bc4f70cae24f452b8c94927b24f46448a5781322ea249ec2db05ae24f452b85771752006404c8c83044607aa52bc0c3175124f632a86450af9195e68a91b519d513de32a864509ee301404b865715d22c6c06080451782300452b805100b624f468a8c9f0b06494c6754a57812e01145e090c5086a0b6416e80b9258605cc52b8c8b178a343a52bc435218a02e40b992c318020f345ea8c9514ae20643fc8c8321d63222600c26d19092f5616c82dd02a21314270878d0b7a34fa58dcae9218a195c27b8435163630540298c7d23912c6e27b8c050cae2f540b484f7163630125eac0d519222c6e6018cbd19112ba632b8c0509ee205c57480d509a23242574c1690c4e3252532c16901a9295e04b80451782324466f8c8a8caf26ac60244f789ee301417e8301025e061432b4a55808a2f0232bc6270cad174621a817523921e0488980530a8e05642668ce709f200442e887d88caf05d469d8657018240bc60c46578ca2191416c82d714ae295466e86e906be299227bc9ab09ed192e06090fe89ef0bf4180812f030a05d416c8c2f14b20cf40628a56893f0d7417e830118be2c6c0978185093e308c3258a5902ea04bc16c8c4102b213dc0b88ae88c97127c611817505fa0c04097818505b2031452b84f7867a30ba24fc2fd060204bc0c284f7093e055452c8c0123a2465c5ea8c7309aa13a432a86510c8a195c2a6914118ce0474630449f82aa0bf4180812f030a10d40ba864b093e091c0508773218a1e5443d82a10172002409c833d19b64c5c666449f990a05d421a815505b230ac3b990c50f2a02f405c827d00a2002424f8139046a249ca6b4c2b813a028401f82571939192e0aa817528260bf4180812f030a0b640628a57067a301a27bc15509ee10d40ba9413185602743258773182a43143ca887698570004001804119ce33da325c43502aa4adc04e8773218a1e5443d88771a724c5c68544f782aa04bc6388547099a13dc22d81710c9513de27b9343107a091c129877d18b243946428c008c970bfc17e82f30c960b5c16e80f92062013c6008cd718c12c6e62f8b1b06b9035617e830105b20b740a580d5204d30a612b945297fb09bc6424b1b85b22c6c8aa8c8905b2455462b82fd05fe0c041798c2b14b2031460194b32946091c23f930096372c6c5fe8c291802315c6388c2301322ea4632842f1f0e20648cb93f3048e094c6428c58985330cc67b843509a2058c40c8817232e431404e8001195e02e25fec2d9197210d46518bfd1852310404c84d11752205c61a90c500b64b0c05c8c4702e61822651c43500821d7460a8c9101322ea4685805b197632146518d0384a606bc3e1809e9977016c21a824704de027c65181af0f8532e632a86510c8a195c6008c5718e2308c023809918f22f046334b1b80d6031465d803d1636091c1378cb91846335e4368c58997332e4a3b8c409977318467b8cb9886a0b64367915319712c6e16d82d7197631c4611816310da4a9c62c8569163532ee01e8cbb1882528c23f809c99770b643ae86cf197330a40b9817d0c12311a62fc35d04e244bc65c8c5f197531f696181731955317e62f804b06e231f45108169192131f662f804b007a0bf416d830105b20b5c0978185144231c466b843502ea0cf45d28b55041609440f28ca298bf317c025837098bf151c01e8429012e054c0b48cbd099a4ca422d902f00964bdc62f811b1a0631f440c881b0f2e0d149ea800926e931f62a386550ca2191432b8cdf0892319c219929d18f9340e20c893d00a2042c2b491f6997b151c01e8c5709a24e84025881902361fe4a1492f69977300421a8a21182a134440c881700961e5c862837110ee05a46014cb9a25e09c46308c09195e1b3c5108cf6995f0b6416e817302ea05f46448bc519f132ae16c82dd19222f1469c447f807210d43b98777218a0d1423f4c858446449a62ec65505fe14dc2a58d03090e43446624c49884a4a72616c6fd0aa21d4a602c62718912f560aa91d1232e206431b4bcd84b24e9a5e0c2db05ba0f3c8fe4b2382da2c8a5d4c3cf05b60b7402391fc86bb2ea465d82d705ba0d74602804714b232e44478baf0252206422d80f12226054c9124a5988de2eba1aecba919760d7432882fd05e60c0416c806b179a32e48aa8c85031205dc2a9846f078e330c1a48bc1019a29643918a66978305bc9084ba9975230145e08cb9179b317421a82d922a61b3c616817302ea47146424bcb82c64e725d4cba9085e2f0465c8c5d1f0e208416c82dd0f121e7c43b82a1190a05cc5e2c4e102a12f062a6835c96532ca41af8b1e9357012c0b789aa975f011c09492f680ff01dc03f893c9743018c4d7435d85fa0bcc1df835d19552c6e02781ec86bb2c6c1ae82d905ae2e8454e8a9515520d6c1af854b0a8e2a0c5568cc327fa32e25d4d317195d) (ReplayFast.packedGroup 6 0x10c426390411fe220d4862881119ba343c05e851f0b6a403c13e86ed088a18325acc17d0a2204bc0ac887b030e1e8441a8a5f15da06a443f80c9014a2d641b786a6a01b10fc0b18db6977f2efc7fd4f8182aa42e25dfcfe5201a3cc431b8819232e4e4c721816f0c6e20641e584cf08622efc31b8819232e1fe49c993851c864a7c7c0500da0823fc4806900f0a46136c6249018a01b3fec2a0900d1e6240ec8118daca077403481d502388f605cc7fd902b1d8d40360bb8ffb0a823f948068e4300824d7a806cffb144205bc1238ec72046403285cc87b0ee64e4a806c617201941067fd8ec7207b016c385503b936a3cc281ac4e1228132e602a8cb8a0674cbc818c41d24f140b603784010ed9408e94f80f51f014066313900ca02f336c04e4fd3a70e4922687d0c50862131c6878ec688db11b448c4fd1a62e3fc25dfd1f320192ee69a393548fe705a494f46d3a01a189c7fd42878e560d641dc87f3050d1b46193941e8c731b4431c86d28c0b181487c4bb7872e06325dac1d528052d761ba8363177d2d5e5ab8bb516b2146c5dc4b57976e2d5c2898b5c976f145428b8bb697870d541b78367178525ce178897304aa388a385c70b0c6d3e2e06591029e7b013ca1549ff813227fa79dc24921b1317e2bc8c5e89c7036490143178cde0c5a242c4e309093cde02f92b49a4f04ec6934ed381324b8208ecc790239156e027855a9da3107498246ab8b7e1aaca2f42f185e20052727c3450ff64b526dcc6b5084523d647a930085e30bc480c4db7a646183c3b992709a1f05f466e85f90179281e8628b1e85e3343c50382f11c9d34ee029828926e1281e5038f3d1a1e36e469d902d1da5281e5038d3b8a82151c23f93e92069281e0b48a0726f63b4a503ced3102e43146878db900a640ac9618173140e11fa687ced31b6e408c02d8d0f08fe10d476890350eba13447278819102e1e5c86288771a753b469f489b51c9e3cf4726c041256d36de6878d3fa62e11fa69dcf3d017234e606c81691a4b13840b9814c9a1f3b4c6878fd31a2b18dc40b90c5086a05f485c4d0f8c6e205c8628ed301a2393c060817d25860a840289023135f0fdc4d74d0b80b61bf42238cf98c1a181c13e858724b9337621f90c50f1a003496149a19386183223fd017002a268481e847f1c9a189c318903b0d4e1714768843519ba40cc36f923b18ae15a4677c2471751337600a847f1c9a1d747684cdb8ee61ddc40187fb19af143c2d083d8997b05a40564c659032319440b447f802a32f423f8015225e335a41dc3d9107613e223fc47f1da133062d4892a98bf06cc492c59318bd11fe23f80c5124a36dc1a0903b04e20054025837102d2288479d902f20652496065847f9b6e11fc7688cc1002a10d44924cd78c6a3f42492c425085240cc8a98e4c88ff405c6db89251fa2330423f8247002a00f4768843500a6134c8c9903d245a527c93a4ccd807a0d143fd921726a911fe66089251b6e333472680150072027c3bb83451fa23b44029847f04de1ef47c54ccd924a3f4479b8cc1802a32f6313903a8f1f00ec3c793549977078407b4cb9885e434a655c2730bd9329616882909947181c16886b6876f0edc3534c9f8b52143a64ec441263d325612d94509923442c9be4c8ba65e1dca643c025003a023a5fdc73117f52f7e38d87230e2a2f7a14cc3a105312fee3958bfa990b0adc196940e9907010491083da98fb15bc2ba8e2e814f09fc053886698ef136c0b5850698e742f40b192fd107a00043be90da98e31b7c8b744638cd6205c40884cf23ea41040bb846298cf099413f923691db138404c83cf11d931963cb90c510ed31863c0880528fd034e26e84df083a111c37e92a10bda181c36d80d2815700f405583d88ac708042b1859a963f05d41504b078492509218bc31705c90dce5838373163e2c5c1aa8b18963f0d9c1ad8b1e97ef31846328bd70e462fda632c7210e6a2f82630c7310e5e1c6c5ed4c5f8b8e159a62ec4ad26753166995878098af109436f92a0927b00e449e824728ed311e21791529883013491f44b180a612c2538ca71055229aa3dfc79f0f7e460a61ac13b19dd1d6e860875a982f0bfc1798231182d30ce21a9158985f11bc07d4c2b84de1602611c8030a1d3066223915c85b70b6c16b804f03d5305e16d82d7009a09cc0f24c15849a514a605c5c5084a4a1a603c33d04793016129925a94ef169c2d98a7694a70bfc17982db14a5300e02980bb0f062f561a287bc978b055491a4ba980824a9c04f81532671029e05382b0952b0ec445a4a57855222a252ac3b1121d294e16b823103c9195e57380a514a5127e54a8a9d06be2ab209dc63502750d761af931482770d7424f813a89ef025c52a413b8276189c63b413b89ee195c0ba8155282604ec5d48a57260230225d4c247190a2ea412d8ca4975309a46924ae990324c8440b413b85fa0c0432b812f030a13dc0aa8175086a02843b99197218a1e5443d881901720a84004813b098a1124068853719d6450467c4a578cae05d427b81550ee61e5421a90c50172002409d84c500a20a848cb881910f6504c6058c17086a11240688c5c8caf13dc32b83cd00b62f545748ba91806295c60c4ae997aa195c02d84f7086a2ba43b990c5178a02e2574cae90142054c06a4bc589ee03446574a57886a)) (q (ReplayFast.packedGroup 6 0x1baa4b9c63d009e18f42b481e9036225cc9c78307291d2d060ab8e1c9347096472249738ad20b5c88386910c7d23f62b4934c8d772bdc2d88b34803315a431e80190056039c35d81e9058209bc31f869101ce108420f840f082e18f4076832905ae0ba410c85070a1a1d249c786e306061934a4685988c7b03b41948f4128065084073863d081e107c061850d11fa03b4a10863d081e039c20f850d0586086444a491f81ce23f610c86bb923e16c447e463d8652446c32094031e8218f44b9832922361904a018f41058608bc35d808913462b065f585a717d1268e2d08ab68d770ca411780790b360f3c35d49738c7e166c1e7934d07da1aee97c81fa8c7b0ca488d863d01ce038c075942128063d040a380ed05ae1aec0fb81490c7d1e2ea57814a829308040a446bb860610442048419083614340a786bb05860adc15e90b3043e17a430591090f16268c4b5891b06c225ca3c5c3cf0f16386444c46bb8c7e081420d84090bd21aec16080b50dd616b44d1896b14460d8c4b946eb92b216bc50f46bba21252220a3c3290726051c560911a8c7f2e4c5cb8b9517f1139619482d7079e4b140fd4149840e07ea0a3c39306520b5c9c783bf01ce13940a4884913860d2c3238b9b106218fc0a391b1040e1aec37543418d960d0255fc4f309e22afa35dc5510e9a129425c852b080e310406282c703c21aa635486bb0b522fa235dcb830d5316842d78b84828f18fc4ab832907260d2c5cd83bf01ce13942c2814701d60a9416b864710621aec32689c30d5207ec10484110c1a165a59ec5510e9918fe194839306962e6c31f82d7077e191c41886bb0c9a212435489570566080c8db81fb08122c262f7857c95e7312c3098c5095db2bb4621816518612bb60b1816119b113961c984e523aa1612272c41308321392575caeb15da2cf428d8b4695db145c28a8b4095d72bb4575851315e52b0631f834a918b293456084ef15991bae1c9818c8d5306c4375446383c63d020fdc0eb118907de0fd81f6853307e414c411d88c61aa47e78ba11d6e3f240208b091f9604743548fcf256e2d92584cfc91a4a36741fb8b089a4b118c3548fcf1faa2e8687f8e349613118c5d04877807251c2354c0151d6e3f2421a84d108c6206440b91970f2e1edc862933310ee38d4790804b02d24fb405693270816091c1789161259205cc19d80b900164c52231c0cb1a4a3f2c1fb80cb1a4a3f2c03183cf0d5238d400a8eb7008a118c7e78fc9161202442688cc310323c843fc8169270a33947b84d258d5238d400a8eb708c63f3c66f805b1986205c3858f21218a11fc0b480d91a4a0a8242bc17d098e10d42a387811082215c05e4cad80021c2a584c12901951aa600a8fc908c63f3c0659333232e206469f8f8688c73f246548e3527d23adc00a847f08c640f47e544639d6e11fc00a86a908c6154c58482f08d53032c00a83f70d51139620584e49953026c0644b65936a3c82354c47f0a823f2475b863702fa1c2c559881916ca000406487f9030e1aa41eb4463886a0f2c21284e9195a32a481e8fcb026205f42a0870b0c6e000440c8817215a1fe486283d7017a118c8204d3f885e10c469f8fca9b6f10fc6db50bd8f12220a85cc05b24bd1ece02087b29fab00547ea8fcf0eba3ada7eac015217a3f2c1e7803d1faa42e48e84fd582621ddc8cb87fb10324dac31b861d05e211fc6058fd4a17b01ac08e47dd8fba4a9a58ac43b26fa342c23a841d21a1047600a842f1b3a00f402a811d1f9e4f0c66f411d9b3a005401e8b151c6a04748cb809d2173528c75b4b1589d2005401e842f079a32b465493e9222211fc7908541215a18dc40c84631629410679084db253a0a247ea503b807a4a2c4e94cf980b610ec67c4c9d82fa3272811c4350fee1fec862880310360a849be8515089140662178d0b25811b460ea86d08e13292c3848a470cbe1a120fbc1f700691c2652587090b6628e2384ca4b0e12198c51e47098d02076c2d38a490aba160235ac6b50e11403e21284d50dbe334c285845b02a60dfa804c3cb207d400e1a082f09ff71b7c2844ff18c4e0bc24fac06513e93f9638083a10a613f4620691ee9f1f3e3c7bc82171b293e3e10882151b493cc619e93cd035e467498a478b85e215c47c48f111f1e36343c58f849d8f194c32684e69c8700eca05484b8b7a06bc2ed884b048536b602194688acb00cc0db86530c9a1594a364b958b522e525c9c5b30b4e16b45c942cb8b0a0e6c16544e58b0a0d2c06c84e51da508a618182f50451343e0bf8ba48f9f014c01e87ce8a47148c7fd4cc78f7e20f23edc4e122c24b240c187da998710d463284d0948b45cc26845239d8e148c522900919864fa48014cc3886a148c52290090a8e134440c88170f2e431443b8f3109c245840b9902b05423f446d645239c863f947fd852320061d7476345239ff6148c21290188a47330c2918ff099873fec721846f1fca010476392b71e6211ec63b81730a6e1b4e15090292979148e2918a452012110c6618cc722ae1b4a04ac039012a143a5dfc60d0c0e08142cd4b598ff2481a522cec7177e400c7fd843102fa2914721816315d23e1a522cbbf200629140b286a6948b2efc8018ffb0a723b1c288855516b23cc40b4804b01b229140658d0f23b64892687cec702fa3fec5df90030a72) (q (ReplayFast.packedGroup 6 0x3ae0758a6315a1128e094833285df03b45a68b51060e0074071807b01ce19f4194941f003205240758a7705ae2c0488c8379222e50f20a4ca7705ae076c58091310aba0bba03dc0e700f6006407683c502921d1c31e414980f6007400c83c51442128c07685530a121b440a444a380f6025c00c80ed065214dc2848b2b21fe288455f941e87d32bfc2d68b0283f716bc5a44149968a16cc57e407b80f619f40738329283e4a7c373874722be007400c814903f6038c00e8b51060e2d3453b80ed05ae2c041bcc59b05df172c2cc41fb8652020c11841498652507c073804d015a219452585ad148d01ee00c83c501da2d44073801d072e29dc00c8129066601eca0184b9096e12942978aeb253e05245b6407b81da07ec2b482ef096a128c03d8aeb07d22cec5788b4f167e19ac1bc43e98cbe16c457c8ae3160a0de457d41fb83f60ba494f83e90b56262417745ab8b562cd21f4c4b50e990de6276939083f703b41948f4116722d2c57f82ef1f1e12d40fd42ef8d762cc213ad3bf148d07ee276807b968a2d0c2d88afc803b2d441cb814702a60bbc00e407387d22b0200ec07b00320f143a48153169a29dc076832906f2025c13a841b081a01cc05a8017003a07ea039c0ed00f600641e2874902a609d4206841b065229dc5a68379012e2d4443288c522122d041e2874b096a01cc114934c84eb0ca4076801914ee2d3403d83c50e920de43a5827514be21945338553158d299e21485e894bf038c52f4275865203b400c8a77169a01ec1e2874906f2038c3a5827514bf0ca40a9809714be013405a80ad0812032c041807308c6299a52fc0970652446c0758641016a02b40db840914bd09d600c8275118b0ca4432801900f60f143a581d5096a4d3213ac5cf04e90de60a9818b06f22e0c30688c52476219421285ee9707101ca61407b82a62d441cb8b4d14ee00640a380ed078a0bbc03d818b0a123f448dc86df0c1a23161c488c502ae2e0c30c81611c1d2e0e0b08e1e918b047430c8f3f02aa39421c4c38905e101ee0a38b51072e006403d812911892b1e5c2816505e123160a982ef01da14241948b6501d6032c4629327015a21945c2856f17062b1a5c2c2f102ae3d925c1c19514c12db67fe90870c5e426a5b2cb6502ca055c7a34b65a02a0564799407b812e054c00c80ed0652507c03d90ff14422cac55fc1d114bf2afc0fd407b80320f143a3807b14be2b1604180ca94bf054c00c83c50e8e01ec194941f253e457c04b80e301d6297c05a840914ce078c55fc0730195299e9a680850195297e00c83c50e8e0ca4a0f832910ca4d340e880eb0c7e166c1f68ad080f7054c194941f012e03ac88480ad0812219436881d1269a07ec03d806907da18fa52ec00b23d523160a98abf118913ce5c484f31721145652f851514ce144c52e45158a2a145c5624b51865200641df4b4d80320ca41ca83be96830ca488d81fb0c8206da59bc2572321080e1ca820328612cce0338445279d2cbe0d881e89657102420c850687130e245a04b2182b23a42545c4410b6e32521bcc40d296d0d961b28aa506c22a2a1b2c37906ca2a0256ad1790029146e28d8102958743fc1608a20843f087ca484a5f959e2b0c28d8a5e8c7b1d2c28444e58d1a1a3c3a6414996562cdc2768b2e8033051c07682d70c7a006434687cd097212dc07383bb220e1d1c28480e3106213949078a8902921e2c0c5414995ee244c2d4814916652a2610c891089cb18f400c867701d61a3416b87cd220e06c41dd8831058207a40a384b9094a12dc07387470e8203b428480e3025213942ae8b4d0af91396160883116ca1e2c29780c5253e400c2728973966e2c841b18b0c89cb45fc4b984e5151125ce8bf84e50b522e02272c16502ae15047b14019970600644b9863d05d22e1404283f901d62db400c897301ce03b431e82c105762e0c1748b85171e2c0410c80e30c7e15f48af864903a6128c25a814705ae0a942728ad514ee441c1cb91c50a5e2d442d39003151226e48bf4b8f85d2038c07582d70d2226240f481b10ac615fc53b85ca970b4d344c48b8696db18f41748b8300320b044b98a21170a2db44c4934c96db00641608a2115a92d465b685a916a206545c74b6d96da06545f84b8595aa2e1a5c1c019169b039c16080eb06e204a40624b01969a16cc2d38b00969b2c0c2d48b4c96cb0e5c5a34ad5810a0312544cbf306ca2f4a2d5caf70b562cca53bc68f073250c200cca770c7a25cc163801903c24dbc5444ad181c650f40fd8a8f879e166a53bca8912e62b4453b4a8992e62a245688a8f0c7d2b461ca8691040a50c2547ca8912e60ca416b8a8f14f22a8e2d48ad4951f1a44a4090f89513051c5518ad1151e2a225a3c78b03092a3e11a8a8e95a325cc00c863d03a207840618a1f269a18fc0a481fb14c701ec1f6806892e70b0c31e822303b6073400c89730186231c55a8b4703f525ce31e82c303b62b4400cc019028e0b0c07180e711fa12d4531878b030a25ca531c39712e716b45258acb032a298a47ec5ad1571172e222860d083a49ac2e543e98b4216b45f640198c7a006447e89730ad20b0415d808522f618fc375869101ce07ec0a485630afe50c41f483990c1a03142068c4092e723f400c85690c7a25cc0e8863f0dd607ec03d8b4787da0fe2375c5690b5a) (ReplayFast.packedGroup 6 0x2ca61448b62964b2ca41a9836b1649336604c84db189133363fd881b297933062a294b081c303848b14cb5a59645b22f9d3f90be5325623784252782504448c40e185ba03849e54c898862404a643c6310a45319e10291310c0d29a63488a68988748741ec4a7d94fa29ca618d3cb185744cc2414c019cc2372c275904e94fb16cc55c4a698d1a2e1a153ca69054e29f22cec3030b360b422b0c59b0b3a158438384470c192ff62c0826f0af9030e06185ad13bd2fe603182070b352fce1478c1897e310fc26391f897db4534a0346e38d5a19c439c86e297d7140c9094bd38e522f4a5f4c6b30dd12996339857c9357482c0178126904b08940248093190e0ca40f2410d865e0e54532830f021a14d2232c44b135620942324be38e8e2a6a5e9c4ed0c712e860a1929497370cb415e83c0972f0cb415e83be972b0e141dc4b93a58a0fd25c8c031003e03c25c7c3250781234e8a688d2840b181c102860c97032e042d48be490af00fc133809e8d2f158c2cd83d3006917de26384350a8e215c99f85f90bee11ce05e93f70a3d11ae23584732311119e36f842504de42ec2f790f70af64a142338696847f099413f8c670b7a0014000823f2182219a5c5c043107d2e260b08d78970b18746c34b838c4e36125bec3f70b264f8a5bcc43508663a7a14dc45b05352dce17c82f5031917762ee85e108452db61fc896696bf1b5436d882e96a316344e04b4f896626c2416c03d105908a61148836815710d440180aa969b10a4025816927da2cd4065483b8bde17b4360856910752d2612980f4968b150c9984b438aea20fa5a0cc5f24ca196259fc435017240a42684b3b90021dc43fb90c529312ce688987d9247a13e259ac27106e12cc6270814c965f00f4595c055198201c237bc539098e1bda591d0ef103a223a589c4470fee40c457d4b0d8b6e10d412d828910ea0014000863d26352c168c987830072014c7274b0382d6136c23d84e303192c0628f827d0dda183257fc4db01b24c623adc28926e22bac3ad4afd81b205a40258b5895f71fdc3fd932f103614dca5e4af990f620d257bc21714d52bc62a7900e95d7014c666878326e12b8e01e91f126a90fce033859507e52b462b4923a8eff014c9aa877f21c1221e03183f7110d2b068bd81e701ce475a55fd1932216517a552ca39055e29023e8c3a30d5a4a6c14b86e518161b8a28dc6610a361f443424a9b866221a253bc04f280529961d092ce85c319a41b582e094c7112c2324a6189be14aa52fc1431121296608b9366935703fc09046b58d6a44fc2f746ab886a10cc7044687845e0b640b1815519ee455464446558d82487a2cccc2b0bd10a6e2b483da845f1a1c6938599027616ac52c8c3b04e231ac117804d135508be3438d270276296461d85ab04e210a42cc807f0caa191417f82fd05e60b646508581045e08542ba922d16fa1aac14d823516f1296609d8c6b0b321a1c09d85ab1a4e4ee4650826f009e26ae01e85ab27a2450c10594ac93130854670459980fe1662489d0c511051a1e09d80150276173c34389130f6a3282489c5ab0caa1914026826d0afa450a3dac25906851a1e03f813b181e1fbc61d4343835e15dc2de90eb1b5a439c3ff835f12f501fe4d5834300fe30d409d8c6b18763284328c28904a61ed21a1cc3500fe16ac600912f1a4e04ec6358ca105120d0a03fcc3500fe16ac328813b1a4e34bc8978bfd0b8a30ec65081af04a64c5c65084470caa191417f82f30b02166c2ba86070d0e1bf410588690c7d19461e5813b18d646d461d865108762994489801480ff04ec03f8d228ca330ec27b8d0680ff194418082fd031a04ec32a8645186a31ac683817d079e26ac6508581131215d4061807f14c126ae2d58bfd0446012497849898caa191465085810aea2d9a328c13b1a460f3418085ab05fa063409d86550ca2191416c82d7086e2624635817d186a30ec600912f0b0632846938577002a2d7c4898b230dd1262609d8c6b05ae0b7402d92c30f02465c0238a59175e04a422d80f118e6054c9808cf692e7431c258495f8aa2257a4b4c05304a649143de491f895a129c3ab4913991a4ac44d58d1e92232f7c5fd8be28d570bfc2f68b730b8a533c2d08b7488730f3421c86aa918b04ec69748a58a7a25a235fc039013e46648d546bb8276341a32fc13b18d518f686093708b9704ec61d45ab827632d22ccc13b181d142613e937089e709fc63544ef95360d4c552410b80a6042a1edc041114a0f6a251c6bf105d0e461cc834886f33ecc1298e7485df016c8ec4079809201e214fc04d015906ce3e6934c82933fdc1248fb0828f189c7ff40eb8c4e36a2040c0eb010213c42768af881d72e2c5c884ef160902062798afc80f7107c20c803480f30874597401d8722155200cc3290032007418183be803b00640a38329169a007403d80e700f21f343a384b9025208c40758865010103ae1188b31019a038e2d78a3880f3007407180e7003201e4075408195ee25cc5898b0d053e047203cc32904560ccc040807901120734076c911122600d2075c0e701c600745a88307169a03b419480eb0d0205247a040eba69a03ac53b8019096a1d341e240eb81da2d345a88307003a038c073867d0652507c00c814909464d345808a7705ae0bbc1bc83c503661b7c075891f0185)))) (q (q (ReplayFast.packedGroup 6 0x3a1462a86a7027600b42088031136a4afc8ab8e2102a63a2458f817513531e043cb87b72485262e19e838c8157262c4c086a7085e02ac8308547089220648cb89a184ae4fca055c9b513163d3c0948d050d4e05844c0813b03260f4c01980311dca02ac95b8b1f02ea148c001803f0f023e7c3cb8f3d026646cc2be8c9520cd262e35381610326106c20492a70ad217b406880ab0a45260600e8e7720b2010420d8419082200c477d92b71ec226049b98773218a0a84865817304fa0544a2989a12131260600e94bb1ced25663c988c8924f0f4c4ac89550b5e16cc50d8927144d25de02d87b292b30f4c2d385a90b422564493895292e3169c4b2c5a912b125862d98954924f19cc5fe49218b422702327c1fd0b3d064e353801d079e064c09d89211cda413c77881610eba4a9c8da85690c9d24860c9801d048e02ac29186a712423984772816101421dcc8cb841b08223182490c01d1242382c49386271d11249e00e8d2f18aa04ec123841b07a600b4208826f1c66010c1ec856924a239fc66f8819102e1edc93c91e31d15248609d841b07a600b4208816118f2034469f92a71e06320480e464f88360f4c0168411079e3474841925120fd0d0e31a85228327091c00e8e7720b20104353816101461ddc3fd80ab0a4603441ec826f0aea3ed2055c6a7003a0a741d883c5019222d200ec41900620f3c00e90770156425c4908efb0326148c1a180a50d4e0f141d8890f02ae3d840a7833b0c9d0d0e0c98523003a02ac84b86a7078a0ec4131896483271a9c00e80ab212e064c1e7892101820d0c12c8b6c8687091c13683429243007405590970326102400f80b1048e248437983439f6a0d0c3534921803a148c1e288fb916a237e1d880148157007c47d92ff11be02ac29148fb8326007447d80c11bc200f477d83cf04e234d469b9077083610241e9802d082217b42f785690cf2461437286ad19f20f64987909891f7007429188fb014a1a9c1e283b1121e055c0b28f612222423247dc5230d4e0f141d88d9c91bf007c97f83c48ba31e045ac87828567254c2d98a1e8327007482c40ab952a1a9a00ec01f0c6a148c00e8b35225e09c40558dcb1dca28840b49061205e3d3a055c6350a460074138912f079e064c7788d73007a02ac3fd881b19be288478141938c6a148c00e912f079e10d40c98dd7007a02ac3fb88010ff643143b8881b23924aac0cc8448832710d431a8523003a44bc138801f166a064c055803d144205a46f48d8918ca337a0c9c05b0e16106420887f710021fec57d90c50ee2206c6f782a1297a066449b40ab8c6a148c00e82710836102424e401d8c6a148c204801d0de6310406080ab02de05a40c940ab8d4e18d42918409003a310437980c1079e174415988df02d2134440d834510321fe440b843518ca3d5c0558d8891bf151c0a98f0b1de2462c66f816910323a8488993408ba318d42918409003a05bc62042b38c4e428a0c9d06b1b963b9483085d11e9d0076353801d04a209647e2401d879e18d4291801d01822db415986a7003a18d4291841b0822091c15a80a5138618340c9890511be248a0c9c2470c6a148c00e82b505820acc4e188fb0d4e03041e7819d0342064c490904f1b963e7c772842f007642fa490c9210686420c3698f0a92433eac3698eb491f7104420d860d0d4e25dc4e688df8bfe41b47e3834321510ace353801d0c6a148c20c80310566237c12380a5029e249c47d890f02ae3dbc7a783431e3d23ee1ab835906a62484483941f229a0ca447d819711ad249e0188419029e0f3c4cd890b02ae06840c98f570da63a8246fc409003e02d446f896313360dbc6d689a891bf102400f80b5125e039c46f8961124e38644c0835506b225c24c0c96506c627224b0c981032e25941b1941b139124be497896506b6262a497c35506a62582493c92706aa24ba46fc8e306aa237a4c0c199032e26ea159c6a70812007c9c582bb058602d44c08dad05652606204801f016a1a9c6d6898112c626a42ec82511f8926063538bed12e208d44c04bed86c624fc4b094030b6625ba159c2b312c60dd44d442b386b60d7c4b8401d8812007c05786a7003a297c71a88b1116a38445f688ad26260d7c37388d0803b18d42918409003e02c435380af0276106c1e98033004e104401883cf113a007445882b3116a0af44508e4f115a0d7c46886e7283623042a0819911264e3c1978305060e0c0c1cc948d0b3e43ec68f88c89c9f500c165c5b311990ace0cb83531c9d007644e86350a46102400f86a7056602bc4e182cb116a065c00e8e4f9126039c45642cb8812007c05889c311aa22a4353841b08220af41c9860d059621242ff931311a2429436590a8803b227420c8033003e009c20880310336065c1b588c111262344280801c8567102400f80b1015e0acc45a8e35113a065c44980e7115a0d4c1b588b1249a234271ac409003e02bc52f88b106b20d4c46888ad1c331b9ca0f816d229936b60b786e69b3b092c4b245a5a4f2205a04ad2df012a16949534d3f8082405a630d27918c241b2697c3cf1cda1064208902315f63a1209fc13f0f551dfe10b877e9a4b19e42be4d1fa102163485349e3808209844f1809e977308545dc4cbd808e030465e4871824632fa0efc1d103be00d2191c0ff064621c43424b63a18a) (ReplayFast.packedGroup 6 0xc41e782050d2e181a4b7c0371b5925663c988a891c7169c4b7458387a6160a468c3d307a20b5ca66432391c6271419189b6806f0f4c1e78037161223342d389588c9f1a34347874e806f00dc0fc88c70c9e168446448a997fa19d62d085a7143d193e1e98a8e806f104420d80370c1a0e1446485a1118e2c242fec5a7119900de46885d9006e1d042fe428185020a2475e45fd919a17f420d83d308220f3c14345fd9c420e161e983cf0c9d00de46885d91bae106c019801f004e104401888b511520aa433a8037127e1cfc30588c9118217f47fc8541200d00de45482a9070a106c1e98411079e233401b82878f26182a01bc31f073e22c414388c7006e38862d388c88ceb375c45a82a90b56176434783d307a21bf437d86590aa222d415485d91bae10642048033003e009c0188757118224fc33a88c90a0a22ec2fe84ed2001386617c93a88ec70c643b186629bd30f441e78115092128d6019801f004e00c445a88c10346224a47bc8f70bb2272218bc5d9062e28d2584c41b08120f4c5ae867303b22c226ebc8b9079e0f4c6eb87931192088c2d385a1119a2d744634dd7945623346d6c8b9003e009c15e4a2b8b66228215ec2bd011d25f62fe8a2a928f17ec4be43b987060d641dc494392860dac4a34d9d8b52286a5aec3d30b31264e2d9899289470e6425149cd8a6e2732438c0d710e11fc621487f086df0dbc5ae4bfb8e462fea5bec44516f922162a688849a5f012c8e5429985720a62685c22f18692f8e3388be287e711141f94c018732505a2ecc6c10bb12d3ea2e93ee952b10ec6854a1584b251f2069c40b01a5275e2068ed0934f056ca6a49a382ca45424c0c25713ad24fe1e983cf0f2518ee25381be8bb30074393863b003a0c5c49f8981073217641e382f7065a264e1e983cf12e2166c51345d9927e233400e893f062e260431d841b08120b044d185ef0bb2270c1788363134d26063938a32927f260431d8331062e0f0c1cc84b313d106ee0dd89531286070449f4981803a300425c84ad003a26043e687291325260616f81be90bb12e442e463b91ee007431d8729137518ee54a88f7169d0c5e00e83170c75128e20d8419060e0e4c251463b8e361c545174317803a0c5c6ce871500390c5e38a872114290b3e16785750ad618ec18b48f7930234bc47b8a151b3b12cc4f248f79a5e279425c81a311ed273669a872113993206338871f99022d4238ec71f0e3934de2de805b12712a5654a801c908b0f4c4224d358e6a1c8c50c47258e6a064a38fc72514321c7c50847258e661c945194d2f8e5600724c0c9810039160e34085829a3f0f4c2be4d1d8836104468dc39529153416204801f015e0b0405a49a38e4e25ba055c0ab003a265e312863120a91bae9f3825b13450ace37582b2837f007c01880f6837b005419e8f44837706fc0dd81bd132d0a5e1d2829698cb0bdc8804bfd944e16b450d496192c2289a055c01d015618cc3188fda96a31a3c356882e85c30c4c170497f87f225d604280f692cb0f3c04383f88d370f3c676858d1a0117ce1e78fe30b1a3f622f8c3cf2022163480d45998ce6160215ec4b9011502ae0558599079e0f4c2cb841b08120af42f685e90be2168449385a713f6287a2f8c41b081202ac2cc82bd0bda17a41e983cf0b2e286c49385ad13f6289a2ccc3cf07a6165c00e82f305fa33246758cff07860ed45a842bd8836102400e80ab057a17bc3dc85f107a24f2c63285988be3186c6804599803a02ac15e87b90b3200cc00f85f28b33106c204801d01560af42f786b3079e0f4c2cb897516da17c42cc85a71465166638d8599134e0adc11a897e8be3289c38d8a2a8b331c6c4b242bd879e0f4c2cb8bfd0bc619cc54a82bd124d02ae055841108364d6420483d3079e1f346408d0505ee0cd434d859b105e17c430386ad0b3117c620483d307a217c42c0909e9a0b106c204885b10d219cc2f44c8185e6191443440ab803a18c40558eda8f8727840aec5b3129502ae1e7801d186a18c4822841108364d6421d805b02ba02ac6328c66815710442048c3507a6106c9ac802d249e0f3c82280150bda491c12382711f2a395c0d7803f01561f0c924415d803a106c20485ef152a0b040ae4c65883610241e9802d0822493c3568a2c98c34d646804c53825a475a621c5490a964142600c9d50e5227924bac9750e3625ba5b6cb6d0e461cc45194b6d939a1c6c4e24a959302272439389c493031cc43958a2e83271cc4508415d919a1c9c46840ab883200c40a980ab263240540ae8f3281571064018815302ce056c98c8f46803b00740c98e6101560f3c3538161180241620c9c0ab003a2db46ae803d152a3a2462a8c53079e26040c9841b08120f4420885ed0bde1ee42b493cb0d5a319c6218e8a97db05843534b6d96da064ca5d896696db0f3c05583f895f705f49514a958156064c1e78b6d04b21a9a4c0c01d079e39b48278981236a420a4c0c3cf209e00744c08e6c81570f3c0558a952106189c83b4a95879e00740558e6d209e260620884091a360f4c20d8d1d005a2604927907f1de21d7483b4981879e064c20492a1210a187483b423f887608fa055c981003a02ac20c84110062382c02d870b1d0a2a5473f8cdf19862cfc40b8e2102e6200c0a8937d08ea4b6254ac01d01562604705805b0e16)) (q (ReplayFast.packedGroup 6 0xc668bf801485f323fc157890e85530c1c17e8b5e82bb2114019801f02b90a66141804125110a4e50885fd146509de13b875500390a1e1e983d1070906861548b9482bb07941e440ed926237a44e840af82ba26c414389d5006e106c20880af01da0abc154894b12f224fc3038299033624c2076c28713aa05744d88735003a02bc3a987550ce227a41c3945d07a60f441178b5f0cb21a84359899d0cc2263c019801f004e00c40d081a301da039c47240af82ba0a1c4ea89b10e6a0074a2e841b08120f4c019801f07a2009c01880af13ca1d5c17c82930632173c2f48b090ce6252c88e865906362674350835907721fb440986cd17a618e433489cf09e2263c07780ec8633057414389d513621cd400e80af0eae0f4c53289d9063216bc4a54319927e16844ee4293815e0be40ae828713aa26c439a801d0eae51741e983d1053a0abc154894b12f20e8c14986f912750be60ae828713aa26c439a801d0eae2794204841b045e0abc4a58b0913b217a42ea8d26815f0be40ae89b1050e275439a801d0e7202bc5a842f9850e27540ae89b10e6a007439c89e1045e0abc28d415d850e27540ae83190a060e6439e82f905e60f1a28dc51b1295140e0ae89e9050e2754390801d0e8e1f0c390801d0e8e191218cc15d006e0aec160897912ce50e411a899c85f31cf45a8801d0ce21cbc4f0415d806e27942ec83190e82278417c82c302b90be628189e50bb20c643a08399077e0bdc196899307a60f441e782f905ee124437e859e8a0727942ec83190e820a1c33185030f85198e4f285d90e821302281c03705862b1218cc5030632252a283c2cb13b9140e4f285d9050e1d3449f8b090a062772143c2870a0e19164f0851b87a60f3c2d3879313b9141e14383350a0e27943a2885a8a0f0a1c49f89dd0d822c24281c5a113b10a1e4a5815d13c20a1c4f285d90e7e0c6616585a913b90a1e0ae89e10e8a007464089e90e462f8c4d8419786aa0472057c3d3079e191433c8959143100de18c801d015e0a1c01b88b50a061cc485b88cd113a12dc0cb88928a070c6400e8287116a1c8c46a43198a06169c18c4503815e00dc3a288cc870b0b5c33e8658863302bc01b873b059623220e0c367023902be14388b5015e00dc019801f004e00c44608e21003a1b7c05780370382140c45d83d307a2007436e86d7063222b4189838506a622c416c8ba1223a196444e88d50d261a3445f851b11990e1601b80af0dae1b741c241c1815e00dc20c84091132141c33d81c1003a1b5c36f8319115a0da41c2c38519920bc43ef822e8c5f0d9c4b14319806e02bc36b86dd07a60f4416b8659063211bc3468d2886331064204882a81d31ab43389230815f03a434a80330062007c01388c1050e22d420480b1015e00dc39a801d28ba0c6445680e70da22ff218cc287116a1cd400e80370632198c33886e8863300dc18c83530c5e0052374c287116a00dc1e983d10b56047432c83530d6622c234ac287116a00dc00f840901d20a7437992ff0d2a500c37386e30ce222b438888d517d21ba41c388b10d421982074c287006e0f4c1e880e9053a22d434a868d0ce2070400e873911aa342c1c3865916be1a8435988b10cc222b4195911b0e660b343928583118d1cce11188b88e4b16bc4504695806600c400f802711820a1c45a829d006e2334399801d0cc622b416b867d16a21d52331c287116a233439980370cc621cc4c8819b10be22744588ba103422262330c35310be005417887eb0c2e24a2317c62f05e204ec5af4319806e22c49268a5685c70cf4793427b870e0e0c4d642778e4a26ec39789c481d303a40e0ce211185064e4e68d35137503a607481c1006e0f4c1e8819305b21acc6008658832709dc0c98e4f04f60ab4451427b823a228c1aa88b084ef0a1c2d5813b11f5064e143801d28ba00dc5af827681d3064c074801c83271a54397819281d338d41438a3501d2039c46188b50e2200dc18f819b117622b45d8889d0cc221ac5d0912911620d4c17141c1806e19c40e088cd118600741438733116907060e080370cfa22b20e0c0370ce2233401b86db0e2219e432d82870cc61d8c18c886b037244a413d82e3038225ac1b389be838307044514ea187a60f446d686589c9f0a1c45a4193850e064c4dd4e35850e00cc00f8027006222d444c81a111813886143873511690e160198031003e009c460803708320f4c1e8841116a2196446a89c7070a11fa6ebc01f0062469a17dc2fb060e0efa6d6c41900621acc36b814f03152846390871b1421300634688cc97fb022c45c4a8f8cf62d4250cc3d307a225841598691059619e489245fd8e361cbc50c42cb87a60f3c50f8596850f00dc2fe839905961ab4347828704160f4c1e88a8f0cb219e433882b2951f02ac179822f053a0f022fec2cb003a00dc46a871b17c62332165c287006e1d1c165438597fa2a3a143c03711420a1c600838511aa23246d687470bf936b601b801d0e3627ec46642879142287c68e8287065a00dc39e83c6850f106c1e98411079e0adc143497d8bfe25f2185c30b05fe2d7a5fec5110a2637a445f458383c2160a515c41b081217a443285ee92df01049764037806e25bc4664037806e28aa4a1c94312b925864b889609327264c4b88954951f145c44e4a1f8836007c01680270822) (q (ReplayFast.packedGroup 6 0x9c0dd80ed096e145c584857d0b0214c4048827325b506ee057801d0156141c1e38b5f16a206ec25440ed93aa141c1e380af105e03b44e7801d0156106420489e5220a13b43174517803a02ac39f84a989522762283c01d01561a6428d44a98b42141a076c01d015603b434c867f13c216b44ec40ed81da12a428d40ed878e02bc417801d13aa198454789e90c76198c82985130a2e03b2331c01d0d2a02aa31dc3c7015e20bc330801d01562d7c4ea863b0a72198c34ac387092e146e4f085b30a35198e00e862720c519864ea83c7015e20bc31d801d0bb2198433185390c3a4192331c3c7015e20bc330863b13aa007429e90528cc3007405583870df64f5a31dc01d08de18be828801d0bb217ee30e905e8bef189c82545d9803a02ac37c8a1e8b7305f42fb43c7803a106c20886910d1e4d644ee89e90bf63402057cc35003b00dc00e83c7010e02ba1e3c639015d0c5e15c9442855310bca5e85b907c5007618b80af003a12cc159401d803a0aa447b864f062e0f4c1e787570ea61a64149859b0b2e0bfc37c882e85270a4c2d085af12a90c5e18b80af07a61604340867f006e007c01883cf12fd0c5e1e380af003a0aa447b8317006e007c0188757096a259465d8531883610242f7815c8947223c8048816878f02bc25c801d055223dc34e86991a3e0c5c204841b003e00c42f7886501ed0c5e00e82a911ee247c05742a9815e128c11a82a9062e02bc01b801d078e1764251874d07320f3c29882c1172e0efc17b9131132514c620d840907a617bc88644a3895a0aa21e3c2a9003a0f1c51784ad015d0f1e00e8531003a24fc25143178552129c05742a98552167c1e38037062e0b0c16085ff82ba08d22cfc39906621d041e145318b662572281c1f90c15128e2d38a28878f007418b83a3806e106c20482c10bdd0c5e057864505521dbc1cc83d3079e25842cd82f7077d0aa600e8037062e0aa43a580af12ca0b2c4b04389803e00c48b480f6855302bc01b83cf05520be604283f885530074154874d062d0aa600e8276852736744a94277866200dc019801f00624bdc07b86771456500c68f84a3077e0b0c16091b6846b0f4c1e788a90f260aca0ddc3d31a49068e0d188ee833b0bc4314811c8327021c1618230803b00dc00f8031079e02bc1d1863b033a064c00e871d095a0fe43e689748327067431d83a3015e09dca2e863903262d7c2568bae832718ec1d1819d04ee02bc31c8671032606ec68f82cb006e021c00f803303d2029401b8927019106ee31d83a3033a09dc13d80af006e18e40438193078e500c14981bb04690a4e1498036846b054c01b823509e20a4e052827884f70b643598502846b00dc1e78f85002a3a9469f86351c46030408e419d833a00dc05780870586032a0cec19d053a0f1417d823505521b345af4235833a0a741e2874707a63494159419d832600dc31d83a3015e00cc00f822f033a0f1417d874716be032406580a50b3e0efc19281e5078e0aca0cec63b0746067400e8be30525067601b822f015e0f3c317819c833f36146f28cc31add06761de83bb08220e8c01b82bb0c7610640198027033a14c42958e53059608220cec747083600dc15d943908220e8c3068193015e10641e98031079e03140ce8151176e0c2417c419d8e8e05c436b86dd0d2a20ba0c9c63b074600dc20d8419082200c40c985ff033a09dc0cf827b1a0a0aec160860d263250e411a8dad03160e2436e91b515e620ba11ac903120a08d4485459f806e021c13b83d3079e167a13dc63b0746067413b80af006e032c04383d3079e09ec2cfc3031a3a0be62cf896084f718ec1d1819d04ee375c1df419f8c760e8c0ce827705fa1b320cec5ff0c7602bc01b841900621d1c13d82d906020bf411790270276323414e80cb010a021c6358b47033a0be40ba819f11b509ee2ff8193083200c428186b30dae053c13d8ac70c4e0c6213dc71f0dd217fc28186b30d421d1c3888193074602bc01b8923121e242c13d86610cc6032a330c29d04da1984a0189068e3f1ba428186b30d421a342ff87470ce21c440c983a3006e0324750829d057e248c487890b11fe09ec33089070b0616bc48d46e98d1a17fc3a386710c7602bc01b8409003e0f3c05a8ea1122e243c1fc81a3010a235a2ffc63b074602bc00f8031003a0a4c25684b901e5067648b88eb033a26ea0c9c63b074617fc374801d17c6064a374c68d08321b7c3a38b5f045e409c09d831914aa00522ffc63b074600dc20d8419082209dc149801d0dbe0aa43668b5f0d26271c9ac82fb1a0a0aec57689051246245c48a85ff0a26350a366c2f3045e0a741df4695806e021c34889608cc700dc04388ff059616a448e464592ca00da31dc0310c7602bc25a801f094e03ca31dc63b0c8a1d1405783cf07f20b5c0578037010e2862322c63b0a0202bc1d18419082200742aa84b3093614d47088b6c8c7702bc25a863a8c730f3c1fc462f81820fe22fec08501e1175601b80870565140e3468671105d13c6497899b0c5e261a1e3c3d328690da61b4890706ae261a1b4c36906a6242a1dcc13b19410e8e34786ad050e02bc01b801f00620f3c1fc8965010a0e8c1dc8a8f01ed0ee600f802d004e00c41e782ff0d2e264a1d1c6710e721c7a1c3c41908221bec29542e18cd20b841c2c8810d99) (ReplayFast.packedGroup 6 0xd3a18ec4c70a7213e218dc7b71e750c5e22b93ca86171a44a33423584a208d217cc03b17710bae40b881b10060d1459542e180aa4314401937127d624aa16cc6fd18cd0b5626a91e885a7148c165c55304010ace5ea881a8527085441642879d9a223a13dc167235909de2de81af109a1eb43db85db06ba072211ac2890c7a478a103c2d305aa1d620fec1fd2261080636f8425281a091ca238ba9083a2b420dfc4cf02fe148442088470f2e1e240a08009248106ee0b78a21012e136c0d041a382ae28520d0c01d01b2012c964814d09c606345b9810902261a0c17580f0833b05bc95f419380b610ec6738003256d057600e816b09b6036498c84e308f6109c0258ed30a1614945b98d45031903b6212920c815f0c9c0ed8f40815700741008207006900de00e86b71b720d22019d34d22622e1a018c155005b48cc58f4027842e08547bd401f86d60b8200ec02d0cb6009c00e80ab006e00c42e78d1f015e00cc3a3801f0596287c0768a1b052618a415f85f281db00c42b6802c806700b432d80ed004e00c42e78d1f095a00ca057c02d0cb603b401380310b9e347c00e80ab0e821ce448f8033805a00cc511866b13f100ce01686670cca27c2018c027003a02ac01880330e72287a019c031005a196c013868d003a106c20480330bd233ec2ec882e8063009c346801d0156106c204803120d233fc5af85e90067009c057802d0cb603b468f8033003a02ac256869d145606fa057c027003a02ac3a380ae806303b401b80270c72021420d840902ba064c2f785e916ba07840184193803a0f1a0aec01d186a009c34680ab16be0f1a016c027003a02ac016815d0e721d1c05789bf059624820aec02701da00cc0ae84ad04ed057601689c9004e1a34076801d0156106420483d307a20f3c25684b30d32128428289b313761d4c4db844b09da44743458461208e33dc67a899b104620bc35287690bb2162c2cb89c08067009c25c80ec805b03b4016831b063a191401380ed09722372016c3a7004e03b400e80ab006e00b439c80af0596287c0ae803319fd057601683a7003e0074055802704f61a3401b8b5f02ba1b4415f819d27320da20aec027003a02ac39c82cb074e02bc149401f803a02ac013841b015e10242f6873901da00dc1658a1f003e41a4019c2930376021c18b401f804e00740558739059602bc07680370066007c0ae81e9010e0c5c11a896d0b4225aa0aec027003a02ac39c8a1f04f6500c2788613203502be013867104f61a3400e80ab1a3e1b5416c85e3050e13c2016c0af005903fe23b92ea815f0b5c013868d0cee20bc35083a701da007405583d307a212cc2508753070e176488e80ed004e12b425984a1015e1a2c1e983cf0b2e10642048505003a03fc82f904d19fa419423b84790a7a28344cf85910b16510207fc0ed004e12b425984a1015e1a2c1e983cf0b2e10642048505097200740ae858d0b12163c6749049208e14f44cf88eb13da0e0c07f920082bb10642048505003a28a450689f3134a13b41ac9014815f0f4c1e7859708321024282801d141227ac4fe8a0109da411c2c6905e806312b40df402d81da009c00f803110b9009e076801d01561c4420d8409079e064c013802d015e057434881a3096a17a43a793e109361be41fc882f11a201ac253865b06462b8415981a111e611944fb41a182ba1a44204841b032600b42f4801d0156009c3a783cf01da4f8437c88d1034612d438883f900d6126c057882f0cb60c8c5708605127e1a1443989910b6625044a181a0856703b40d1849b02ba24fc4a685b31409068e0168027003a1d5c055415d804e05740768037079e27041598a0d07f202140d142b382ba289c01389c1063e00740558711005a28a432e80ed09362804342886b1332298c25389f2805b064c00e80ab186a2d7c2f8861d0a61009e0c9801d01560f3c013830b005a24fc89882b2805b00dc01682c312c100b600e80ab004e106c39e84110c0e064c17d8b5f0b56187c67f4027832603b401b841b08120e8c2f785e9004e18ec4b0402785f2064c00e80ab07321a3c1d183d3003e00b40138031079e165c34b86f905fe20bc317914f07110be60768037079e0be40c983e5064a28aa1f2c1bf01da007405584a70e9908d620d84110c0e00740dd851a8327064c2ff864501d9064e1e780ed07f208d412380370326054c052862702ba00741e7904b1cba02843b988030a1e3b820c9c0ed006e02140c98b90846b03b401b815d048e00742c18e5707ca02141e98031046a15f479e83c88b07064c0768037003e00c405285fd079e0fe407643e5803a37041e7801d208a02ac20c805513a61dcc40193b727ca0f9421b905708ea51e482942358baa03b20c9c583046905760c9815d0cea25c41e481d911c5064e33a80ed006e064c4b882bf0c77021c8ca44af81f212bc078462f8836102433d867f0bd117c600e841b08223182298c01d19e505760ae86748a37096480d42d9803a02ac6648ccb16bd0576123815d03270074055841b08120f4c1e8841112e217bc3dc867903b6064c9ac8a1f16be1cf488e84f11991064e00e80ab061603b401b869b0be22d7c16c82f3032613c20aec24701da00dc4b2815c8a2f00e4283c16315f512a601f92a2878f187482a41bb92fa251c4c240ed8a36141c01b83d3003e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a7c0b48f870e16330c40b81f5040f171493c84471e91064602d861d000610bc8978f870e162cfc661881702e6431443786390b8a3f7c2239278804f012c0138b3502d2330c6bd81910c09009e31a8f730c6a04740d7825100b6187421780271b5600ec3de8215199d009e318852300b610bc2e28383040e223c6d380270076333c3de4207902e206c8629279068a0a8420992af02e645846d3817f1aed000e001820705c20f463138efe85c3081c00182e107ba016c322829d0182342c30e866304da2cb43798407081a1c2c1e7812923ae008c012805f00c23cf490591310afa192418786272142426ca4083d08cc7189c30e90a11f724e148118b132135191610380030c89081e00182e1040e44bc31a8ebe840f0b84897800300b61c2c30e820706d24a7c0b486351ffa4004794838302ea1ac429143698c6a3de2103c61d0c6a4e147fe8b132001000e170842f06d2081c33180c10dba09b45968cbd1f0e0f3c40c85690f2e1fe41ec80030c4e0bc49ea8e9c8dbb2c2c31786271d61198e313820706d218ee31a8ec2840f0b841b4842f0c7603047c38819102e1fe48629385219609f4103826d04460b1a103c627040d18ee02d8369085e3e1c59f8cc30e16205c0b990c510de189c33186e886d30da417045d980060f621b4d12f085e3e1c40c91130ff24e141b48547225e10a404b861d0c6a18ec94f827302d23b142e292a10d82176231dd12f1d450da62178f87102e200c02d8b3f19861c2c17781730c6a18c431c852307063dec3f98f2a85c3189c36e8369085e3794857861d0c6218dc85090a321361bf477f842f215e52f401e80550c760b843b591e48dbb0da4313842f1f0e42bc6b786dd00b61c2c6f546458c6a051a1bdd42710650da621783dd08520da41bd864504e235ac857861d0c6218dc7808f031dfa171491682d9888e0b62322c3dd07f21d2a2ffc6351b490dee1b48429009610bc1e685471f0e2064857837b166a09c40a985ff099a2ce21bdc42f1f0e20643fc938510421ea43f18797222642bc2a3876302d2054c7c58d8d1b1635d41d884cd0c8a489c9f8845f04960cf41bd4763a53e18d46c5436988520f741fc809700b62d34385861d06d21d2c13887631bce3d9c01e84d3163d1d8e950922d0ad219e43ac8de31ec605d4445475987061734372474b8196440c1168f8f14e51d1e0258b3501964c9a1b4c05b0c3a1c2c2148097085e3e1c66190af03ea35e46c185a50b8a111c1c184231b1213141b446958d2a3aba39fcd41111d173622385cc8e6b137c21147338d1e03644e1944e8e5f0e945724725a78213b2390c9c30c111c7e2da81368e3b1b6c9b14203804a017c10181e48df71384a3c46e990de3cb2358c54b0da5173626f85cd08450dee358837a8d1343541ea46399e5e45d480341f580b607d46e48f4d0d9e1c2c0b9917520c907d62a3805b19be0aa4369870b1032205c344817302f205ec3fc90c51006432c9be81f50c72361c8ba8dec8dbb151c6b786d302e645d40cf421384263b8236bc03d21591b360d692d08d6f10a482e430d861a0c1c0c289ca84ef095413b46b38a9a14b2357c47b1c3d1a863cb87b7071911ae22384d5138e109c04b851b0b9a05bc2358fd08d37171491c469981824e3234ac7b508fd1a1636f84e5217519de0b787e8876f0edc29183b5023919d62a986df084e09c487b85ef09ca468428246718a961504853446d8dc211b2335c54b0a823f02333c66708164fb2333c16901b24c645264665879a4fea331c16901b22cc480244c985220e2a109ccc3167e05cc331420780b6151c369870b198605cc332419199be205c86290cb100624ac0fa8689085e4c0c40d83451032444c367817902f6016c3858547079a00ec9aa92ab040e084c0c884c88ccb3c6c8ba8fbe8cc73d2c8ba90628cc31a2434583de8cbb05a4285c0d909c6142a32dc44726b6271a322c3b1273d18f62e187d88c77222c0cc810a8c730f3401e8cb92776081c43181028be7046c2f9410180360402317ccdf008627ba302cea719862d3478945ff969a357a2f8c5c51c0617c438588171cf252f41c1854b1cfd17f622385210bb917ce22d8d2e8be3016c3859279088e39e22cbc59721390ede1d883b68bbb111c9ac90e3084517662ea84f9098a1334211844710fe3a6a2eac165164116960b281591af10ca669791810652507a2cbc17302ea45d47b3441b807e15d420d83d88b1f016c01f842f1a05077e22385a4803b00740ef458d803a17722c4c01d241107fe00e81fe8b07007452c456d803a1f422adc01d0fb507de00e81f6820f00740834463803a118a298c01d2571149600e8c0a83c700740f14521803a1aba28dc01d250d142e00e8ed289e300742ad44ed803a499a25ac01d21b911de00e8ce488cb00748584423803a108a230c01d215500d600e803480330c2400c8b6a889710bc225824726ba23845d4845b0a6e51ea225cd17103252f429b940c883720043be825326e510668fb9318882309448f14409a70a50bc3fb85a918450f960c5919e87a74cb41ea43d18e0e18421e7c223158108f613f8141867a133c0bf92990f021e5c3db823d02810f1e4e1838a8747116c1c4c1291a5d0e1e43d88168707171454a43698d921514522435d96721e0211ec00f04790d2690291dc864744ec98a431f8d7a) (ReplayFast.packedGroup 6 0x1f0a089c5c5084a026426d816b08f6036421184e3031a044c087801d03c64c6420a45c18c4e3a1a090c5c1000621cc2e0812100b6000c21783cd19863e1c59f870b0c3a387c40c881702e605e474184e12226200c9be850f08ea162c265860923aa39444e181530a5e31346278e830aa23a2c72f90d51981170600185f10cca048402d80030be21c2c2178f87102e431440190cb0a1e09f42e086271d0117062c380030b8117c6308812100b6000c2f846118b8a048402d81df000610bc1e68cc31f0e2cfc3858819102e05cc0bc87f9218a200c865937d0a1e198413e84750b0e162c43784cb0c2209bc93c8447245e31142b486891cb518467078e3d0e421842357c5c50c0d0486001842f0242380c66f90af1bf919963138e7a8b8342d423cc6270d5d048600181211a8d0c463138d588243000c09082ed8c3a3822090c00302420a2e3138e0682430484223800303be0f742e286351bf209bc3188e0b0dfa181c6338563026504860018e050c6e000c40c81211c0610bc33241218006380c0018e07079a206499f85c10b6a10bc00181df0996131c40b881110061fe439a854107ba04ec417826f1a8e30946138c211bfa088c43281290c62382c42e90ad07aa000422e83e107c62034407847508f2161c2c885a70b5222243e087650516048456f8add09662b6a145c29d0bea0c44176828b0de2147c0b98f3729020e2c162874316ed217613785690b4216bc099922f0bd6158c303873b10b91cd6001842f0e6a3e1c439c61d1cf91cd640b8003079a1cd470448658ae6117c1ea469b884a1a6a27ac53909e9208e26694228e6b40fc70146d380364e020fac5c90e69077e00181f503be1b4c3138e2e8da707d400181df1046219471685411bee05f4369486583ea000c0ef8df70706218e3188e32909b155425e469781561a5a411c1df03ea000c7c647c38c62382a357c6311d1118f674285251cfd18be00188228997132c31e41df90c61abc3e181f5000610bc31785c510ca21cc426844903be396a439c5470d5d219681e88628c5f18740fa80030c5e397a431c6af03ea000c6fe862f8aea18ba42fc61d1cbd21765f28ac9010e2e32426cccd2709211e3188d5c9067010c3a547698c3a356a357c83300b61f0c0fa80030c3a1abc2f88e7c8d5f18c430e88330f8607d4001884700864e143b487ff0fee1ec486288030542327c0b986af0fa2315c1238b42908f1f0c41986310c3a07d40018e5f00b607d40018e6107061c2c72d48338f8607d40018e031bfa010c2ba86311c1611bc66990ad1c0920be00186351bf1208e31a8e408c23111c29a841d0c211fae41382d502e611d464882a08f8707d400186271cba381c30e93850f863a1a1e3c587078e05422c7d01908fd13ae123826710250bae0b08f8883eb07d4623842f0c3a163c3f5863103ea00e417584490a6e208c275844d048e05844098f8890473e747dd82011f8d1fae0fa84eb0c4e0b4e0b082f083eb20bc63c87eb1046163c31382d303ea3ab402d86311f7a0e0c3858fb6905f1fac411858f1d4e016c31382d30c6220cc7cf47eb83ea163c423882f049a1faa417c8470b1e20ba423c1f50b1e10bc423863511c2151c7bc48478b1e211631a8f7283eb18c42c781f50c4e0b4c422844b0dbe366c3538eb51a7e056c4da8f1e908b163c0fa862705a6208c7538f9f00b620ce1c1870b1f310b4e0688f9a83eb07d431882d2905f09347b942d38b1e10bc31a82d31ee520ae2a98ffa83eb163c0fa48238b1e18742178f9d0082208c8d78fba9047163c30e86271f86112c36f86311f8d204e62b86a6901314e43f6c253119d163e2c787ed085e00fc8d7841b1db91fb6129803f0c4e187421783dd013e233c3bb86310ff64e142c7813b1dc2150476f8c631dc63b9422386fd2176171463347eb98f23de23f4c44720651f7e4e1844715c91f6e2c4818c8fa3000c8118b131d091f0e001902316263a023dcc5c518311dc606086f28edf3ac47708b0b21cd1da658f87810f061fe44038cd68ec71874762474b8aea42b2374c24b07191b76313900a8c8b0e1c447449d8b8a2c4c24e463987f229ca001c0032222189c322863900062884123842f0dba0bc47a58ee125f61e043cb87b707191b7602a806b0c72000c510816f21fe109c1ee80cb007a310415f83f907921aa42c3892b100a20243fc877125a9191631386448d63055c0ba8b1f067a1a843c046458c6a18e400190ff0c8a0304761805b0e164f12322c639000635bc02d870b27110e360ba833d02ae0e3231cc6390c6a000c0b7804b166a047494f815d012e3ae4791861d163e3f8c3c085250f2e4f347ef4639800605bc94f804b166a025c31a86391d46016c385861d1ef614947bf4639a70a1fec40d8631297a148c29b86df287d009e2928fde8007000c01386391dba19143138ee08c8b012c21783cd08522cd4138815302d21914749466384a2390a324c6271d8519162a38f87099a2ce440c4639804e000c177457d8c3a36aa177c6351d71009e31382ef004e000c82e42ef804e000c025857d166a05a480a8f47163e1e043c18797100e0bbc318905f20c20e0c9e6905a8c0b08545d2457d804e000c109c6351fb9009e013800300b61c2c313821285c318d47f041f58c6a189c7be41918c4e3f82013c05b000610bc30e8191004e)) (q (ReplayFast.packedGroup 6 0x18f402e8041002a059c951930106fe4a9c3bd877908be15d43f387a504ae000c00a817d01fa0e0c7fa463d80b610ec00184290c7a3ddc9c287f7218a4b0c58f8ff50a623c9a31ec01502ca4a7c0b48f27067a18460ba8348859f173c0f48003002a059c16786110c77000c76d939d1d55184600180150b9e07a43088edb1ad24a9c12b85af0d7d184613785cf03d2171400183dd04463b6c9538569245e17ac09985630c0e0f8e074863e859f000c0d58ebc81fb148c1db86c91346152407e423b8762029a0d5c1ab000600541d883e28357000c77980030b9e07a476d85c50c22058c999837f0ef61f241268015076218bc0d59409056106ae999877921de1e9422e877302c615cc020800318da09f460c8ef50a7a21fc38981ab0d8608ec16787e48c5f18cc77d46119de6346476d45659dae16421f1c24b07c5115e273856508ae00d22f8c3b7093d164676384e70c8616022c5c0db01b2139a1d9c09902e22a22157c89f055e22ca1d6c09901b200d21d4c73b253503fe108805b0876219c3c087830f5a201c42c883e80bb000c72b8e6f1c72017400a8003187a30e402d843b079a219c1f187810f060ea41d983ad0ff2132c4038e7710ca4df428783830b22162c07f8e7087c7016c21d8867014e1e0c4038c9e80bb000c02e8e38841b329430541e980063bdc2f8820d0852171413885ed0ad244bc0f485f100060f8a2f8c20d00063bcc76d8ebd0be204d475545f1802a31ac21480970b8a4a7c1398169254217b474b86790af217c42fe8ef487c709bc1f145f18a7a4f222e4c5b3154516b601e93108b1f013c07b94c706f515168b483bf066212760f585630c7d120e53a85ad14f10aa61548da30422364a225c35f14dd0f8e2e2804f1c02025c897842906e23bcc76d8c6b1ad2491c5d58b4d02a600f42bd85790bfa3a5c77a84cd0a7a20ea1eac57503bd0aa610b82151eed089e38193c1279507a60018edb1ad23aac02a81e8841b000c70041e9842a077e01e820d07b10486181913105a101761258014804f187478040038242009c02a842f044e000a016c5c92265000e02e80270242000c8e889d30dd601740168121084a05840aa872d1e650176313802700ba04848cb93730906009c09087f912a215a48cb9373048e0154016842523ee100429b85a1055101763b68805165d009e02e8027046e07a402e802d004e077c226826f18ae18c46e541e9804e01740f442d388aa124211bc6271b8d0176090805d01a2009c31386351b510176090805d1a7e054c01680270896109436f82370c3a0b4c6dd815b15fe2e22169c12103be09bc0208027248e12742b4863107aa37ba11bc3e300590176090802700ba46d46b7405d805a048422586df004e18c46b9402d85a600b402e893d024100b61698027024200b46e1804119b64dcc12b8db4805b0b4c013802d046e371c013802d024215145868dc88a8b009c016812102c610bc12d85bd01421cfc3b991970b1e371211bc2d3004e00b411b844d8c3a372211bc027005a10bc2e282370892223c2a28dc50706372a11bc027005a04840b18819102e465c86292790142432c22382370e263712169c2d31dba048462380271aca0b4e09082d3005a113412b8ece85a700b40138d6a840f18d408e41e98c6a367a016cc790241009e313861d02760484013802d05a604ec013802d0242034477082070006170415081e90f0117060b9817508f63d2a2c7c81929361fa2241c25705e1081e09d8027005a04840688ee1000641742a3937b103207a68cb86eb014100b6090802d02a607a4103816102aa406c090844b15fe3cfa103c02d03d20b8409041e983be09bc09081e902c218c440941e98242058443c805b0b8a1c2c2c7402d83be09bc090802d03d21094103805b1a7e340438590650c6241b436f947519a617bc2bd92e8840f0484771844b0c621b7c78641e9805a04840f48d3f20be134440c91970142095c80d41e982423b8c63c8f00805b077c137812103d2109462b92470ad2081c69f805b0e1610541e38f4908fe095c01643c7882a1354223830d1929081e09092a70c623b920f4c12103d234fc02d870b040e416c1c1863120c1081e090819300b61714268870b167e205c0b990c51006081c93c90cb0a1e0364209827d078d07a61ee81df04de088c024812109063b7495394090ad216840f48ecf0ac6095c5ba4483824210bc63c8f871032465c05082571d910b860b18161206d009e24182e10906017431a8fe31d72016c098870b004d120e02e848307c6048431a8041256e26d4796448380ba0f8c31d44158b8a109425a811287c7048422586df07bf18d464343d5a046254202ec121085e18d402e8fdd1f0e058c40c91970142095c08e405d8c6a0484217804118f20f5404e92a706fe1dcc8cb85730b42200c40c83df07c618dc02e43d582c20472145cc2b0cb1048630e828b000617041ea81210516000c628813b03be119c6cc43d58c5e0a2e145805b07aa000c20a862708f31c2c740441585160f5409080030fd611e2145c00305160f5620a805b02421094274813b03be000c31885f104de491c5d58c570ad21b6462a8e6127961f4438583d50c7a3a1422d8029090517c631a8415000617c481e8e3c8be3105400180c902421fac29283b7078a22ca20ac12103be000c417826f18ae) (q (ReplayFast.packedGroup 6 0x136c2a986df02623e4a20fc6b100aa44bc389841f007e027c3bd87730eee1d843ca87fb24323d0c1c690108e7f00fc39dc435235d107e3588055225e391c70a873b02ea055c19e841f0e7e05c463a87208e7f23e444889088d63015489787130132015439d803f013e1ddc8cb87fb1032486404c84d10c6e1ac4823473ba25e0154390873f1cca151c39d473f80aa149434d8e551cce15a402190ac8e7701548978435089220643fc93851ca91cde7f48cc31e491cd639a8f7504963e1239ac25104920472396c77b0ee61d843ca838c8e4318c473647138e26389c12b8f848e27094c876462f802a3b6c0de8fdb20b241447a2827f0c5d115e22b84e708a62cca374c6e925191bc63188eb48dd3099c96046c38eee1fec90c46bf8c6a3f62359c6351c6d1ac629290488d1344c41c54643886210d4775463d844601241018c528c771a6c62b8569048e25ba27ac819222613d2317c24b02be4f6ca2287e08c23171422380d308450f9e0208b36878f46c406f8034822715d44b740fd83ee08aa070c5e70a42284a02ec5eb23ee334202ac05501c209c4510805c81c3000c0898e01000601541f38113187e09bc14e8d0b0b8a01742128c57248e2eac00a8e770af215ec36c84ff234a146c73883b501fa05f42a187a10352054c0708ad48227044c001801500aa0f9c02e8425248e15a476d8161254d044e02a811307ce0a74685805d084a0f1c9234113800600541f3805d0226000c31e91790f02465c3cb93011e8a4f3482943e787ce017220ac0d90252011c8c343e787ce026400185c5084a146c20a8e291ce2380402d92c30f060d1495789b51aa518162a19146882b0f9c0019459290e18ec00180ff29061dca1f3c05d0006005420a8e171e2e099c01f85c522f2028c3b98e971006431421d805b0c7a0a84865844709aa05cc13e860b0b0e0f9c23a86b28bbb10ec02d8610882b000c00a84151c52380412886b0882b000c00a815b28b2000c07f8773140e18ea07fd373014600fc7ca405581fe015402e813d84e6288202ac13d00aa0264292805c80ab01540018e17027a005456a833d00ba1714212851b1c0203240ba8895115e297c44d413d80ba01540018e7101fe105470b84cf02ee005456a833d027a1e6c3c28b1f1c01170e0af8e168a771b5437c874c81ff017402a800301fe14ec2128e010a6206ea29dc0ff000614ec75e4573819643fa29dc0ff084a015400185c50a76025c28d8eab1dea00541258e971db606bc9e6936921ad14ee0018e29026a395a07fc42500aa000c2e280ff1c72025c28d81bb0a7502ce06580b28a77000c07f85c5084a015471c80970a363fd402d8f2724821e043cb93cd002912fe12584be81ff000c1ee80ff136a08b415480cb0c7103fe21280550006171429d851b012e38a472b824901fd14ee001853b1eb618f43c080150f2e1edc374453b800605f415087850f4a14ec1238c57002a097478b8fb502ae488a29dc00302fa0a843c08797002a14ec7a281bd02ae40e229dc00301fe12fe11e8f1681ff010c07f429b9e2e49047d74131884a17a414d850480ab04c402a805d097e000c76d8bc5136a3d1225fc4bf00ba04c4001801504c205844bb92a70ad21a6c31744bf80ba04c40018425002a09849b98773218a12fc0988003002a0ec404d80c900ba14ec31e8ef48a7710942e2851b09aa22cc63a83c4897f14c49408ef48263000c7ed800300ba106c7bb85c5084a04c428d8ff5082a3c9c00a9393086f45249e640558006171421b8da300aa04c47ed805d084a146c7fa91bd1eee1054793939302aa1f7221bc43704be190c0018dc10136033421b81b907ba083c1168638886f14ec02e809b00060f742ee80cd1b820fe400185c5084a22dc28d8ddb086e01046c98c0d18220f3420a846f1afe2ac49c98155275a133c3b992a70012200c3c685730ad60f842e184be8bbb000c9258261002914ee274805c83d317342ee41ab8a7639da02ec00300ba18146ec81e903564144a43809483d301740018ef283570174001860503563fcc2e781e91cde025c2148271002a48b49508b4d0cf21d647ac863d210e1e043cb93cc8c87515c9c24605800601740d58ff31de6016c8978e6f0b8a41443028773218a49e49618447210d1816001945926e50e0e01d8604859f0cf41a4405d87060174167805b0006190c0c98f45002a26843b990c521960a84961827d02e6414c330c7df0c11190e02d85c5000600540b39301254e1dcc2b4857524f2101c223922f248e091c3d98fae88bf05fc1a4438387060b3c02d843b0006117c72b8747169a054c7a28175037a0d2222fc38300ba0b3c2e2845f012e10a41388747169a48b495081530ad21b0433c8759000618f43c091130ff221fc1ec803d1bb518f602d800325862c7c7ad445f80b6000c6a9803d01fa1dac3fb92d4870701741678003225e395c21d85c5079a03f43fb93851c5209bc00a816508be1e043c18785100e210c2878587070639c4263853d02fa2ce428f84070dda1aba1c1c5c501fa22340018447070633e473b86ed0a920ed436485a70e6d117e02d800305424b0c58f81731ce2385c2238609138633e207ec05b0006431493c92c3088e39c202ec2cf0356000c7ed80fd1b4600f45dc8f771f16017404a8167002903f600181ab1fb60b3c02d843b00d6) (ReplayFast.packedGroup 6 0x84602a8ed912d236fa0dfc053037d07166ff8e65038a35420e4c17f0a7240aa0e2c053086a1ef40df876b0e42399c86291ff0f7106fe14387bc81ff0c9c11540af8392084c0e28cd901fe025c8978525002a02bc7558faf097e3dda057c1bf042603fc0e280150392336411c81570392084c0e28cd901fe025c29281bf0472010c00a912f0aea02bc77a8ebd04ba0844160c83f26d24f32057c1bf0aea072410981c519b203fc04b85250472061c0ba816f0252070c57780af185d08e60218015225e3a5c793825d076215d4108827f107e1f1c15841bf8392071466c80ff012e14941098015225e3f6c8298f951db63d1412e823c81ff07240e2821301fe336456a40ff83924c5c07f81c9038a336410981bf1e2e38a47558f811f5d06fe0e481c519b2084c0df80151d2e3bd47008437249106fe0e48213038a03fc00a8cd9088a018c1fb91c708ea06fc98094590ef61ec40218b430416070a0dfce171ce210fc19e8251037e0504376874281ff03fc0e481c519b2084c7a281551cad03fe07f82131db503fe0e481c519b2084c00a8f451cae3e0c39680fe838b072498b82eb039217140e28097085246ec22280630aca0fdc8e3845309ce14849b141c58582084c0e482eb038a3bcc7378f591f024c5c84341c585d60b0410981c9038a2f2c78b8eab1f024c5c7d741c585d60b041e582130392111403185c51c52385c70080430aea070c3b2931707ee082c06482b91ce2471c37a860d087e14f423a87ab0dda49cc30781bf001608e40e241b7836e1eb2175c1c9088a018c2e287ad21d22df40db42c18426072422285c50582025c214912f23763f6c7ca8edb20a2131410883871e8a0054175866b82b205d421f853d05de495a1c3d12f1fb610a42e28531002a414c0b2825d076205f421f853d03521e9c3d087c910222c0415842c184263e540e484450426395c8288edb007e436c16082eba62e414a160c3870ee5084e0e482c104260bac8978635262e19aa39bc6350cd73a8c4198ec085df1e8c3d08797218a4d12175c1c905d6336416080970a4a084c2e28429237613148978635086a04741778f2b1ef605d40ab93850fee43143ca934485df18dc40c88170ff24e14787815710f50bae10981c9058244bc17593170c6a0bbc28eccc309a24d9478743a387ee471a175c213058244bc0e485c50852025c8dd84c50a6218d4175438787ee1bd2175c11d05d60bbe7fe88331ef10bae26881651032444c1d1899484270b04109912f05dd084e0e482c1012e084c66c8525030e18d42e28429012e46ec26c852519b244bc7ef811d0e6e3c8a109c1c9058244bc1758b65262e084c1c38f491986416a1c3c8210f52205c0be854110f606a479983b11e450bae160912f039210a42988213102e20442e280972376131403183f7238e11d4175843502fa150428e421389a2084a175c6351fbd0b060e482eb05820e1c3358cd90f831f0474687c31d211f060aa92a70c7615d4378466b870e0b040e493170f810e1e0e49317070e0b047538edf1d9200fc218854104ce233a1c3cdfd0583072498b8387058207241758cd9086a1ba43ee817502aa2ba431d866b26f51f7621a8f111e3205840be8ae90c6d1ba602084350aea1ba462b86df19dd0e1e0e49317070d1f462a98b4e870f07241758cd905821f447168e0d1c4618dc0ab83868fa3010c2ba9385215a1ffc3fb8e1b08fe18c43b087951d0a1d2e62b824707190b060e4931703920bac66c81870e96336416084351f323c4c0be863702aa2ba2160ccd9027618d43e8919710324dec31b86310a6e3d247ef906707ee05d462b86df14b60b045a747d1807e215ca68809c8e97072498b81c905d633640c3874a8f8b03243b2474b99b21d2c70981571c891d2e66c8e131cb639140ba887b0f421814730869b1dae1cde1a783f716c10bae0e493170e6e0bac3e280410fa23ab43a58efc8fa301049998777232e1fec40c9219292d1f1617587370f8337dc4198e048ecb018c4d746bf80861afa39bc1c9262e0bac6fe8ea71dba3b7c01f8431235d0bae0e493170e6e1d943e082eb103218dc23f8fb70f8705847e942eba32e1fe4980938505d51f0671588331cf11d9639b81c90eba1d923d6c04707591d9622283f709a2206440b87f90dea4e147164759807e150421a87ec8e6f072498b87368e8709f45724737886a1cdc72c901520b63e5c1338541007e233a39bc1c9088a018c39b83f7238e11d471281631b6e3e6239bc4350e6e00fc8d74737839211141fb8e5b0dea1cd640b86368d871b0c42b46bf91d24862358c499238d0f6e5b99406849332b485641c980aa07241ed8fa11dce3f9c108824904fe1ac446f82b08d6306bc12487c50f5a435c82243db839201541ed841f8c6a3dd21edc05503920f6c20ac6351d750f6e02a81c90e6a0f6c359803f013e1ddc3fd92190d7d0f6e04b8429082a14941ed441587b614c435f81350e6d0f6e35f81350aea010c8568fea83930154897841f1dce3e84731803f04a600540b080a30ef61dcc3b08795071a3d447d08e63007e094c00a816101461dec3d881af208a15d41ed81c908b6105220fd12f00aa107c7548dff04a600fc04f87770ff6486476c441fa25e01542e28713083e3e14713816101421dec3b991970ec21e5440c838d0c623c547d584d11f46)))) (q (q (ReplayFast.packedGroup 6 0x29a149c9c328320d2a01bc0af029600dc2ff86351b3e1afc6d340b38c2202ca0dac4450b8a4d6404b8429253a13742e687b90dfa181c1028593052219641ca86db0e9e19cc5334037829600dc2438b3307be019e3dc89451b6500de01b814b032a02bc02580cb012e10a494e84450b8a08b42b28a670a4206d4033820d07da085453941b5888a115a053c0a707bd02ce2f68a2d21ed029e0ca8097085211142e286fd0d5e164c0f486db14ce19cc59e4081809605a41b84037832a052c2e28429053606d42b480370cf217bc123829305d63b742498fdc806f065404b8429253a11142e29359027606d42b4814b0536054c0578f910aba00dc2f180b2806f10a404b929d09c211142e282d10c0e00dc11685ef048e0a4c106821516660fcc24d84a1092a1d5c04083a71dba3f7421a8053014d0bae31a816502390a6e22285c526b2065404b8429253a13840a584c502760c742f690f70ad219e43608f910aba182c13e82eb05360a4c5758ecf04ba3afa18ec4450b8a4d640ca809708524a74270814b027606d42f1831d0b263e44340867f23010c76222809705a2181c106803705ee2ccc1f9849b09420efc3ab41b5832a11142e29359012e10a494e814b0276299c0da831d1f2106d622285930ace06d4106431d8db60f7a0a5c1950276005e00b8097088a17149ac842904e24a7487b85210bda19e4372861102d2164200bc097088a17149ac842904e24a7487b85210bda19e43728611166a214400b85910cf211149ac8f910aba289416888490f1604540a542eb8b8a4d6409d8f910aba182c13e82eb086a300a175cedd1dbe2c8c18e429b8d820f4c22d8328832b0bac0ca80551f42134c66c8f171c5202bc6c9803907723aac00a945900a6056c0518773218a51141c3829a89a70bac0ca8f9505d606540578fad1c5200540b38d93007202743bb8eab068a50249aa441b9f224a721beca7f15020d4c54142eb85d6065472b82eb032a02bc6e08253032a0bac10a803f1db6274c3bb834526a90bae0ca80af0836354c0218bb91c01071636489a3076a05cca1b837c832b01540e281951f2601540e280af032a3644713871329663aa20cac0af038a0bac6a58df700a6065471283e3807a134a0cac0af038a0bac6a5813b032a37dc0298cd91c1a49049b88e2d070f09f41f142eb832a07141c380af1b1e02bc09d8d6119b235d46c6815b26024a9c3b9856910f60bac6cb4387832a07141c38f8313a61dcc8628387027633647538f1318664de413e83e31f310e1e66c8445084a17141c38247254248b437085690b022544953855d0fee182c862827d18663a340ad8ea4870f04ec66c89d329661ddc8cb8e8d1d4a1fec40c815b12a218ec2b48eb505d63224757421382fa058430241c5815e071402a82131aa206546b386e91b7d084e0e280af0426353c0e280af042606546a38cd9008648643ff87f70ec21e5442380af1a9a1d2c6a44213807e065466c81c5027602bc1c38213293a371466c809f0ee635946bd93a31b5d084e66c83e304fa084c6bd4387807e1ba490c8d5f1ac620043be9382838b07141c380551caa08542ba8ae31bfd0e1e1c384e7032a07142188cd9007608546fe8d0f1c25139e0e28195070e04ec6fe8e5b1c8a085417581af04a215a43c74387838a0e1a25fc6351fd5071643681c50076015438989d30eee0d1410a93551db107160ca8cd9038a085425f805324b618c427544bf842a094c25f86310ad21a6c77244bfa4aa496a1f1c525005211142e29359084a2b9430587030b2611b414542eb8a4a00ac01484450b8a4d6421285e90dc21b64492828a8173014c05c81731109071637487c0832b02bc0ca81c51b1e352c6ca875d1ac107160ca81c506d206540e28f97032a071475680531c5600e402a8fa3088a02bc2e283e2838b06540e28df705d610de029870a85d738b46fb8e2500a600f4269937104fa1ee4431428780a6145a0e2c19500aa07147c9875d1d5107160ca81c51d4e10d48a941c5832a071421b82eb050e091c222813b0b8a0f7c37e935901a6257a143d4b318b60a1c37842eb9ef63abc12694b2838b065417581c5086f10c48a942eb832a11142e28039015e0bac02983e389a630cc13e860b0b2a52cc12383e285d71bc422285c526b20a1c12b8ea4850f111437e86af0b2600e409d89d30eee1fec24393c10aa20f648688a610cb215a438e41c58eba3aba0cac0af050e07140ca841b1b850656143803f05d610d402982150f7a4b7c5d28345103606549bd42eb850e07144368edc838b0a1c39f81c484272cdc6d741c5838a0a1c0578bcb1ac907161438215038a084c31a803f21b61ddc3fd93851d710716143803f038a10c440441c5842a0a1c01f81c5088a02bc2e282eb00a64d5492d876b048e4314619827d0c1616541f1c0c51b790bae14381c505d6151c01f90db02c646bc3bb83fb068a487c3de86310d82014476f8ee5090e154437e90d126c628942cc874c85d721b4143c0af050e355470180530f7a1db43fc93851cb10a1e14382eb070f00ec10a8bb90aea20b41288dfa85d737f40df8e5b00a61ef4318876b1cc2431428487b8850f02bc6a38d4f0086134440c87f9243108e60af887a84570f8c35742118c6a36820e2c0af00aa08440e2421380a63012108c21100aa2f2c6e793b91dd1) (ReplayFast.packedGroup 6 0x45e42c292c503c65004484890106aa2434879873d11b208141b8437b802e013c137829d1a1611142e29359082a03c425783f302550c7e00b826f053a342c22285c526b210540278037002a491c18f912d081e45e496283b9054a00d40c28109032a0dec08784ad039a01ea1eac0db08d203da1e9c46927950cbe01581e483f70a3c57286ff13cd01ee1f485b303f500de01b8017088a042c2c28171031617149ac829d1a1609bc1e9841507e201ec1978063044626ac43883b906e2520401591c280f7005c137829d1a1611142e2935902161054027914d168e4b14184848f0212043c0ca911f03a6076c03d83d487e3061c1f84415809e008c01780d710620794173830f2902470a1f8d493065f0a7468580c5112a0ee419482e7059a0cbc9a943d3802e013c222810b006e05c42e29359053a342c1379247225a47dc20792c507a60a9401a83b9061e061c0ca8e530212043c88f81cd07ab4c5c06282cd094e434487943d381ae53221dcc04f054a0dc2085c01704de042c0da822301890dc618792c5091604ac08c436f890e14d201bc017006e0dc404c84450b8a4d6414e8d0b009e036415283690476005c14e8d0b088a17149ac8099006e0dc406c804f054a0da4194826f03ca009498b810c815f02bc5d1836f178e0d6c5e7410d81b2138414e8d0b088a031416682c7021a4e3c07b9433094e2182086c4e1088a1bf4883810d030232fa1c3c09901b2013c15280a706eb04ac078436981b209bc896836886e30a3c0c1866086d352e402e434f97be24445fd872717c10ca611092c508c90c7e20c85ea806f005ca498036836b0a3c0da40af874e2f0c5d14037802e026402780d9054a00dc22285c526b20a74685826f18be031408580af063e0b9c07380ef258a0c3c1d681e3039a17ac02e82cd022a43cc5f1874909790c7e09580f9002e013c07b8f3d094e12b42348659059214ec4dc42c995322a1c1ba835b159a212455040f9950a2a5c1ba835b1576212454f40af81b2013c14e8d0b04de029c07c80f1095e12641f8802500ca20c40f24037802e00dca4980ae836b2b941cc82c4815f358c6a68daf0eba36d201bc445002e09bc03580c5021611fc2a080990b8a4d6414e8d0b18be03640578153036a017401b823ba8c2078a085c28f15ca0e6416440378132013c06c82a50a8210c422285c526b201742b48449006e206408d919723a239140858dfa836b054c21881730892206440b9197218a47442588dfa832b11142e29359027e0a3c397413f9ca64b148e340af81b2013c23f80a701f203c425584af0a822aca053c0d901320ba41738f9109c64c6496281e30bd500de2188449117a013c06c80f10b1e054c22d86f723a2392a00bc03700aa005c0ca8097014e149483880af1b9a3e8401d821519c23b9a053c03700aa005c7d080af1b9a3b9c053813f002e00dc02a8f511dce00547d08251067a341c0ca842904e24a84059910f20e2061c0be8b54814f00dc0578055002e37347d08215014e04fe2498fe6814f00dc02a80170b8a065421484b520e200547d08251015e373401d8271245a15a441f89130f55005e0578195002e05bc3a34017806e005405780a71ad237646c98dc10aea005c1548da304ba0ca46bf917d02be09fc09f8b8a8297310c82c40a7806e005c0538f771f5a005405782a9045a065404b8429253a06d478b815f1e2e005418f824b067a052a0dac037014e065404b8429253a13847d78eab087e014c00b8f77002a02bc154824b047504d65b88b7f06ce2dea053c195006e005c09a8329015e0aa405381b5069d029e0ca809708524a7419480af002e0c7c01b82a9045a029a1a7c62f069e014c1ea40a7814e061c0658a5114de05f41a781bc826b16ac09a8c34869f04d475e4329815e2d340ca4017832a0a746858016842309c404040a780763bd45dc9052806f029c02a8195006e0844160841e8423029c0ca8037015e0154160821100aa029c0ca8097006e149401d82c1042a18d47f58ce11d750b061388a20847b092c11e40a78582065404b85c5006e27fc09d80a70a4a18d408e8f7b1e1e0bae31b936d27990b060ca8037015e0b0404b85250276029c31a8da71066367a168c2150aea094441642c1832a00dc09d80a707be065404b85c5006e27fc01d813b014e149434d8c570ad2091c10a882d0c6a047479182c11fbd029e04b8429253a111429285c504e24a849ac8c57249e164c651403780aa00dc05380af1b2206547548053083e04ec059870b1f490a6e35e834a814f065409d829b0166029a14dc195006e0a6c1b48195015e00dc14d8b4d108a1cdc31a851c8537025c214929d04e248b40408564806f00dc09d8195015e015414d8dcf05a202cc10842d180aa02bc6e886bf1b7d0a6e0ca813b05a202cc21480970b9a14c401b80af00aa081c11683f905d60a6c194820f04ba2dc2194c03b17723f6214dc247069e0a6a175ced91d7615d4107825d105902ce21485c5012e111c21185cd04e24d6405942d1806e015416882ea863b13d444742eb85d63fa42498ee885d712fc0df841485a3015401b82d120f23ba401d898885a306542148271245a015401b82d10ad2190c2a386630f62207c22442d1a0423b2c0df847e853718d47f48f2502be0cf4116821502972bd453780a516dd00de0a580370276)) (q (ReplayFast.packedGroup 6 0xf4c68d83c50df204320e8c0e50035050e4e1810e82330b940c58017006e013c5298143023200dc22282e5002e294c2e293590316317c00e857b03a10466072801705ce11142e29359003a15ec62f92a1081e078c08c92c485930aac539414382860b9401b8017009e294c0c5801718be00742bd84450b8a4d640e8c5e103a1050e172831f015e4a8420790f7006e005c027818b0b8a05c406c814305910c7e01b805c862b005c02784450b8a4d642bd8c5f0bc216342fe85210b160f4c07b42e5831611142e29359002e00742bd856918be091c2f2831f03a30ca40b8401b803649820c5c037002e062c0e8821985ce17142228d1b077d074600b801d03a200dc0278a5305ca086418a910f00ba0cce199833906da0d8454e433995020d5c5414333947e28ec1aa8a40862b007400b81d1006e013c52982e5043211142e2827500ba0d9451f8a4106b229320c5c1d1006e005c0278a53088a17140c581c103ca00bc0129465095e47ec9a941c1929e0cb4085418b802e00740e88037009e294c172821903160f945208a3d055a0702172c4450b8a4d642bd8c5f1f22138c1c341d1806e007400b81d903c2178c62f857b088a17149ac85e50ad2091c18f832904ea086417283c503160742172c2190b8a111400b8c5f003a15ec9ac85e50b9e15a4123831f065209d42f181e103b206e4388818b147a293451c8a3f062a19a4172835f0d4a0e12194c09908350c7e09d8c35187640ec6074145828a1cc43918ad8862729b42258a7a83a32a940e8811c814f029c1be42db91fa2ad2164c445054a05444e182930c1a0d1c1484275938650642c24219806e0332103c20717ea1cc45ec42078e561ca43938bd683a32c9458b8b1d06b22c620d5c041219d065e26f9336832b1a4c861401d803a04263b280370191029e053835b26fd029e5498367153901761038014803b029c22285c5006e005c62f8109003a017417480e5023304640b8414595561c6c557411982964d64a2783470525017600b804f006e00744a781eb005e49f408480a718be111408c80f700ba12e425291c6823305c42e2814b26b20464306839b289e448c33d93608233171437f89c30e0a448c5f5936080bb00dc00e80c7129e048a00ec017006e042405384450b8a4d6462f811900ba0b9c07292c502e20ba404c944f003a52a209fc2f70362042c0f54123890616cc2d78ad2823300dc053805d02e2005c08484450b8a4d6417392c501de0394174804f01320514152801d0bd60a445a086ad15c9042617f8108821f0814086c2910c19038e24f84ef06b20dac549405d802e013c05384450b8a4d6401b817101320364152810900ba038c09580f681c705c406c804f01320a9462f844505222b944e18733224619ec9b1405d802e00dc053817101b2013c04c82a5021211142e29359025611142e280a702e2026400b803701b2013c152810926b2163c071805c82130bcc11882da81c724b493e8c5c80bb111400b80a702e200dc06c804f01320a941488ae50b8a08349ac858f01c638640c687030a4e1bf4294805d08c20fb426040e3802e05c40a18037052202640a2929d088a17149ac81e70bce038c1e287b92319038e0668339027e247c1ef85f10029029e01b87c5014d035e0e681d5006a103c2f640a7806e029c4a785c5088a052c00b810905d24d6462f80cd01c6036406b40e3819a0b5c1b880d78316038c52340a7802e042422285c526b2029c06b81c281cf039c00a40d785ce0b5c962804f039a4b5c0ea81230bda103c06b85892435029e2e28445006e042416b801705ce042c06680a6821738640878230814f005c08482e705ae11142e29359006e317c05380d701b20c3c0c5859504e9029e17383bf05ae4b14027810b005607441dc85eb014e0f9494a818b147e2904552819682170eb401a818b1129042608c8017088a17149ac8109009e042c10e8225021a0c3c16e94a4821b018c086410b809e4c740f5802f036203c409391ce821311142e29359002e042401b883702150426027931d0211046617a8303002e00dc3e2811882970e941d0860c8233013c118927d03d600bca3280f1095e1ac2087d0b30a05043606b848b0246043c08c410b802e013c01b81b9019a042c0c5821901b203c41528332821728f45238a410cda0c4c172912910d616845248595125a292c3988708821307ac01781b106e9039ea3785c31cdd01762f58beb1e7100de22285c526b20a74685801704de317c085831f02e2026406c804f054a00dc07780e705d20b9c7c892c508c617ac02e83691ca6498c32c86d50f9a213201bc017063e05c404c80d9021611142e29359053a342c08483290386005c18f804f04de0a7468584450b8a4d640b880d902160264084832903ca0a94a65801704de0a7468584450b8a4d6418f817101b2042c04c8109065200dc0a9804f03ca0094152810d0ad2116c0a58e5720a23b6c639905282974a9c7378e710b5a354a084c017063e05c404c804f01b20a940a9810b006e005422285c526b20a74685826f18be17ac89681e700ba0da41878223032a04242c780c51e7a11a4253845b0cb20b2436a81ab06fe052a0d5ce6f035639c2085c44502150dee06282cc86e33e440a6431f888a042c00b8037002a11142e29359053a342c1378c5f082a0c7c1bd80a705ce) (q (ReplayFast.packedGroup 6 0x7e01a801704e609bc02e81e1031e06e42e780c901c6270c3a9874f0966007a066c017006a09bc139818f0b8a037c8ca894f03aa17a420381c10216017419a874f1386033407140df802e00d4137827301be0074110c3f9011d037e00b801d006a09bc13980550ad2078402e83f9018e29cc55d8a9704420ddc95391350559023e0638ab50b5e29ca01ac01d002e17142f592a1143a048406f8035011e0efc192828a811f005c0c785eb2542103c2e28a1d26b20074090823b0df24f2c01a832f21ee023c48f83390eae126c9314339865e0c5c250801b08b10a2e5b5828a80330064096432f809208940e783c725ad0ca625c869d23d9023e00b803501be171450e93590bd60074950812108520324024808f104a46c218ace671cc639946ff86451c290ab671b92a71fb100d600e80df031e17ac2e283f9254208ec2148a1d055a1d040e08034855b00741fc80df254210a42f5856900aa03345538a85055a3f9c7ec8feb0dae368206fc017031e171450e93590bd60074950823b0df24f2c090840f01be012418a83bd046246c4305831f81b61a5a18ac017003a063c2f592a10476270c2e28a1d26b2037c37c93cb024210a4207856918ae01540c480af01b60b9c18a43178656036c18ad1b103c50c06096869d269d037e00b818f0b8a28749ac85eb003a4a8411d86f927960484214840f21ee315c4e180df06f61d040eec3f9018a29f206fc01703ba073c41881db0b12037c083912326a50bfe31982fd9fce14fc7f542f38c660aba172c63520dd0abe7f38e371fb24c1c47042a78b8a17a41a784070c0e043c102859b05ea19044344275854e04741268e46831f063c00e8055032e18cc13a42ab80920bdc10e812923d90a2e898828a854f092c12b8e3685171714203820c84eb0f7c7f3424188aa065211dc5c5080e319a110cdbf042e3f6200fcabb152e2af455386a30e32007a010cc3719da342468680211a21081e0638abb15721c9c0cbc34320ed063e00e801700aa17141378bab143a17ac214842526b215a42bd812118ce1c340cb85550316063c10382310442182a118c01704de0a3415d863c844315e42cd82f70785081e10381d1a0ee41fc736904f004242020c7c18f0311065e00b801d1756109421483f9018a065a07cc0f90311065e2aa818b156506562c18490831f1f3454d80ae83130054723902108fe4044010c0411a79007600e93170041007600b80210092007466c823b03120c0417e82ff027601fc5e08d23191a31ac279818f052209020c4c18904760084031801d088a005c2e283c518ae346c13980c90211062611d801d0312025c0ca86df05c9065600e8021054e0fdc3e841898b8a005c2228c5f003a00842128063032a493c8dd84d909ae4f2c2f44021803a062429280970442031c01082f305fa0bfc09d8d0b181e13cc118829115ed008613a801d03121494110844500420654014801718be17140e88957032e0a2c2bd869b078909d600e8189084a11b4110801d0312149400b827503a2111401081950052336462f85c50516065c448888484eb025c06382f305fe342c11882ae83a3111400e81890a4a00840ca8029002e317c37081d08443111400e81890a4a00840ca8029084a005c62f829d248e2eac685857b03a31b641454189803a005c0c481d104420bcc17e83be8443005c00e818903a2317c22285c504421a6c9ac8d1b0382032c2bd91a5077e312419888ca8443005c00e8189078a074621284450b8a09bc92393591a36315c2bd83c3044207420c4c01d19b2005c11d827506020bcc17e82ff182e04ec6858c0f1a4632340c48231019a085c0bb8a5084eb08ec00e8cd9002e317c22285c5054e1a6c62b86df0c9e032c2bd81d903c209d48d280e305563122153c23b003a109400b8c5f088a17141538317062a493a18bc01d0476171418b84250bd10c5e00b82a718be15ec8d28c49062b025c172c0c9076e22ca11dc01d084a005c22285c5248e4d6411d41d198be0bcc19291a503a23122155c2af02390a9e22285c526b108ee00b857b084a317c22285c5053a2eac68586d9249e46949e59133005249aa10ccaa90e622b2a0c5c18b0a96150c60d41fb83f63b7c0ba8f4883f705f40bb8e9283a7074c395873115ad074e555872715590746027832e836b346c087418b9372529a032ca7105560a9a01bc54125e900d60668a7c803b00740328017220613dc214809704e6062c950844500c6065494e8521006a4f2c0e9803708a602148e3418b84e610a4916411980a60f8c9bc4065802e007488180cb002e04642bd801d0852025c62f84450b8a0a745d58d0b26b2148432c8a2d01b6019417381e303f64b12032c017012e01342bd8429088a2eac290829d1a16317c2e293590cb2036c152929d089e09cc07b806508ca06d40954065888a17149ac804d04e6440c012806503ca20c415c86ff15c9046600e8429002e09cc916410d975a2e7c1a98ba6806b1114031819500922f0401a83172539042602483bf229e3f5a01bc04907a900760848037023217142228d1b229e0b9400e8017009e294c0e0810d043207940158314821b005c0c582e50b8a111401b8119009e294c0e081d11a364d6400e92a1081e08ec00b818b05ca171422280370232013c52981c103a24a8420782a51a36453c9ac801d01ee) (ReplayFast.packedGroup 6 0x42494d802f0ad200842f1801702a2012400c80c90556022c8988203071505465f186bb07f2031c55c808f156a16c431c832d1c32253c85985a2811f0fe404781fd14f900be00d80170b8a09bc0178223023248bc0f38d1b21e5046600b8223009209bc00d8055003a1aec00f856902124a6c87981e50ac60e2c09f8230805f005c137801b00aa007435d801f0b8a0fe4017922f0232346c15b9462805f006c02a801d0d76007c084929b005e01960fe82b7071500be00e80550d76007c00d8be303b9006e03281510852111c04b8055003a1aec00f81f50a4a484c00b804d003609cc50981ed005e079c881818b010603da0c5c01702a2006c21492471f150546032801b00aa007435d801f002e05442128525248e13fc0cb415183160544032844700aa007435d801f002e17140c7821d01be08320c7c01700aa007435d801f0036019422381510316012403c8197075603862e280e1031d062e0a8801b00aa007435d801f07f2031c11089fb05b5054600d801d002e09bc0a882230266079c2b187cd0c7d054600e8017003609bc1fc805502321aec00f89fb0243031416d41198366079a032c01b002e1714066801b002e0464212924700aa007435d801f00ca0484123819702a214dc1794151832e27ec17f81508243006c08c8425245904660328055003a1aec00f81190aaa27ec0c58120836348bc2e281ed0ac608320a2c3f9018e0b6a08cc01d00ca005c11183f90036015435d801f13f601cc06fc7930c82193437240658b8a005c00d80cd00ca015400e86bb003e0884064812300921f3442d927d066e022a066c429195501e602485c5245e17b48a2917b081e01e434b820c80cb006c02a801d0d76007c00b85c504de491c162922f228a45ec2078429051e4a6c303837b00921a5a00dc01700aa007435d801f0b8a17842bc857b003607a42238c670e064d649e5802918561b9200dc055003a1aec00f8017009e178c2b4801b019a01944fd81cf03b607f406f809722064a7c03a80870106119408c82410a02130206fc0c901be1c34053805c824305440cb410d84ea043402e4069865e4f2a032c01d00aa1aec00f801b002e178c2bd85c500d206c40a28121082e28842f1857b0ad2032406f856d00ca09d429182fd055d051602a801d0d76007c00b857b0bc6006c03481b10ad24a6c51080df8192051482786a70a46037c73641b18dca15543568bf7032d05460648218826b44c426440df84c21d7a066c01d00aa1aec00f801b019a253c0fe929b142e0e2a066c01d07f2015435d801f003601a40658a7c80d3216c47382f705ea4a6c264401b80aa007435d801f002e013c2f185790ad21714034912f04460b14166828f051a4a6c6338413082e033403b80851092006c06f86d9027e44cc09a849b0a024aca09fcced1a12344461b8041215904d62bc9133279612f422a810b83c603da06fc55517ee074200dc04f0bc615ec2b486bb0d1a1f3442d801b16e61b6489183730311006e3e684ad0942006c06f40cd8bc6088c897804f0d7629a409692c7004a07943e6803280d3015400e86bb003e005c1fc810b13f607f408c86d9043617140668305060e048403493cb082e036c23241198aaa062c5f285a717cd042e00b801d07f2015435d801f0bc61714162828f051a4a6c8988c670826212401987cd10b6006c01a8b7302a211fc6d88ecb2022046479a40cd803a07f494d838b0572023e55c85a7156d00d608681350b522f441ad8bc8803f007400b85c5003e111c04780350dfa346c63380cd021d00d600b803517560f140474035802e007400f8447011e00d4024840f021603342e28d1b0bd62e3c5cd818e8217005c00f801d04761a3c11340cd84de17aa01ac08f003e111c00e8017019a00741fc8017011e007c22385c51a3600d42f5826f07820cc49a640358b8a111c9ac801d006a005a066c5c5038209bc15b821b24da17aa047c01f185a005c06685eb04de17142f4840f003e111c9ac87f1011e007402a81b10e0e042c0cb813f043a021c106859b03a6190434f413f80aa007400b85c5019a1fc42f485eb04de065c00f8447011e103c024818f0f9a04fa085c049021608940e592d72362041c963410b8092042a0d8c0170bd609bc00e8055054e065a09fc0c903a5042e06492ac815f0bdc019408f803a0fe40478017003a007c22380550b8a02bc3f885eb04de075c0ea894f040e04fc49640af803e111c2e2808f002e007402a81d927f2076c0fe8c672542182c21482070572270c05781d30d4d023e00b85c5019a1fc42f5826f011d033600b801f088e00742e29359006b089c633401f803a005c2e2803504de0334024801f0bd2101c0858d1b172e15120c7d27d0da607ac34b81b10419050e2c184c0821700d400b826f031e171400f85e900ba101c066810b02861bfc6894143831e171400f85e9006a0334203801704e609bc02e810b01924d64024814301c6075419481228217005c13782730192171408586ff0ea61d3c30684b70736024c0ea80e28217005c1378273019217149ac80490286038c0ea92ac81bf50f4977401f803a007c06f810986060e641ca868881bf005c01a826f019a07840ec827300ba007c0c785790192037c17d804902120ca40308bf905220e2c4e185c90625037e0498abb152e453c1af8393153d))))) (q (q (q (ReplayFast.packedGroup 6 0xbc04881b1039600a43d680c900a201f455e8ab30a2601a2014c1290d82443c050845b01ee03ec0478029019e09040a980870a2a0c54593817319c614e47a840a1863a398c82280e706fd024e29e8b26812317140ea81cd0bda48bc207810f0b3a052c329819516ad023e25d8c9905a603da045c5c5019a09d2042c01d0046171400d80550d76006400f8017004203340a2894f1c321ce419a892d216607e41c54023802e006c01085c5019a008c03cc0c9024500be1728fe88047005c010802f0092015400e86bb003e006439c85c5019a006c03c85e70046111c29887b9040a09f403384a1094a125c080809100a203cc0a9803384ea017401980850ee602843594085a18a4dc4a228e948067398c82283e71ea1008e02a801d0b8a005c00c8021019a006c35d801f005e012413a87390e8a017401982bd004601440948093095a1284079815300ea14540b980851cc641143d98ee6810b18dc2a08821252e0aba03ac4bf20e100ce2e280170042033400d80c8805f00742e280170042033400d82208043006c02a801d0d76007c00c86d5002e008404b9103005e022c7c5807500661192017c0170042440c04b801d0032015435d801f009e006c36a8f8b005e00ac042807701164f2c06d84690215022e65886351a11019634886970067036c9e5402f802e015400e86bb003e006436a868d279600cc00e85c50032015435d801f0e72319c20980170daa1a349e58745253e025c16c804f0bc61b7c017830322620194077911524c62e04028847500d241bc2a0907880d3151c838860f1dcd01960f28025222900be3468301062e2daa010c01d005e07f400b81db0b8a006416c80550d76007c2f1856900361b5436f802103120194041821d0116105c03486ff07160e6c06480a6811717141064083818e023a032c6d5279607f40ed81cf0b8a0b6402785e30e8a1ce4633838b082e07e449680690736029c0418075010e11941208451097500be2e2801d00320b6402a86bb003e178c00b856900361b5436f8021279600bc019803584ea03243fa40338b8a1ce425684a118ce104c931402f80aa007435d801f00321b7c00b804f0daa00bc1d9802a805f015400e86bb003e006436f80170b8a0b6400d85690daa00849e5802f0bc61ce4633841700660c0c898827516e216a45d940338bc61aec18b8849021900be2e2801d00320b6402a86bb003e178c2b4801b0dbe0fe406380df03122a9c164836d0559006e02a801d0d76007c00c86d5002e171400d8097009a033489783f9006600ac5f1802e8067005c00e801b225e0fe488180550d76007c00c86df01661714066804d012e073c0fe82b928920c2c1c5883101d20ea4057402f80aa007400d912f002e1aec00f80190dbe02cc2e280cd07f2013494f809704de1b54162802b14d20a3c14687450e7244c49e5884918ce2e04209802f006a03bc19580db08b2520408b81e2805f11fc2a080148037005c1378055003a1aec00f80190b8a006c39e802f245e181c5728563056e46da017c0190036015400e86bb003e1cf45f180170daa17142b4804f05b2319c0328417005e04fc00c8055003a1aec00f873d0b8a319c20b8017009e0ef41dd86d5279608c48d8831f0715006e00c85c5002e09bc00d922f26b2491c20791f700aa007435d801f01161ee437e8bf30c0e158c09983f900660ae441882db0e8a1222045c019002e09bc00d922f00aa007435d801f0dbe022c11181330ac608aa045c01704de006c917801d248e103c1fc803301160482057c1070285022e2e28055003a1aec00f8019002e1b54149826f0dbe1d1439c8ae505722a1454f8aa715660d5423f80150a724082019c1e7228a45ec9a68a770d2e1aa200dc019003a171416c801700aa007435d801f0ad209bc00c86d50dbe006c11182c5059a0a3c1468849004206249e58033010a01dc06d84690b1e44f40f14033a2620ecc01983170069006e00b8055003a1aec00f856904de006436f83f90036076c0fe9449018a03e200dc01704de0dea00cc055003a1aec00f801700362f8c00c842922060f14897924705860fe408480af0785006600c84250036005c04580e10a4a00a42238055003a1aec00f86d9002e17142bc93591861022e00c84250036005c04580e1a48e0f1206fc3f9018e2a12045c055003a1aec00f80190db2006c1c881090116319409a408b80aa007435d801f00321b6400d83910b8a319c20b8017009e2f8c0328119005f1aec1fc802b94d200cc5c393cb01b602aa00cc01b00aa007435d801f002e0064017808b02a2037c0a884470092171468d8079171e038401581ea82a3111c2e28c670e0628b2045c055003a00bc00c84470d76007c00d8be3002e17141fc80c7157222dc0458ab50b620704539408b8b8a15e42bd85e103d100be00c84470036015400e86bb002e17141378d1b26b200bc0248223046243cc305856303c900be00c8055003a1aec00f801b17c6005c1fc802f269a0b0c16d402f8b8a15e42bd85e103d2277c2d985a7129207f44ed401980aa007435d801f003600bc00c808b01bf0cb40a88c8517360e6406f838a82a317149178d1b0781022e00c801700aa007435d801f003600bc0a8804917c6319431f849d0b3619345094019803a006c017810900320cb41e0401980aa007435d801f0036) (ReplayFast.packedGroup 6 0x356202cc62b00b104fe001861d1ba904d630b8dd2825b184c6ac4123a57607fa090c1c706b648a2049c26b0125045e74f80171d3904465a68f08821f3bbc00b8eec802713342df8a0b04a21d8400987d680ef01dc7cd40e58c3a0394087410b88164b22084c4c719b9039607281090c4e042c771805305660442085c01702163b840df906281cb0424072862702163e747719069009a09b42a3843500a610a459a8153022e3d342668ce725f600441ae410b802e3b84085902f1e95042e00b84e102163b8208cc823067a0964663411789c23b8c085c6cf02e64582072c62701ca005c770843720c5039683280e51dc50426084810b021b0434226410ba1ca465c40c810b0c3a04462688ee2821f3724086c017046d042e87291971032005c31384d11dc1042642f8107802e189c72e40a597322c440528a8c8203059429e8100820b0e4c1cb8608820305f465a8c9c81ff0f2ca3540f988663b12079c7610f2a44e203ac43100e9039e001904681670f3421d92b08107000c7354075886a52d2010d1d9252206ac0828020808b020c024852300ea039c0228ff7016636a400180e91fd901167ff8ff71d8602cc6d480031fda01146618f2c808b018c0228097038604a40b480d903ee03c423b80fe81cf020c02480750a46039c0798da901673fdc2a080b31d8503ce7fb8541019203ca063c16b018d03ce0018fed0aa60fdc55940e7809201d47fb8e3f010610c47ff80e71b520a1c76140e7809201d47fb800301c31f147f6407581060124291807501c2189c07340ef88ea037a073c0e71fe615cc074c3f70aa605bc09481c31442130c5da8c2e81cf189c7f98fdb1d7a3f9c02d83cb0b7a24e40dd8f2681c3020c024862701c103960be86ce81c33af46598cb700b2005206fc0630745016621f853d098e4ef402c88350b6e337202cc17d098e4ef40b28835107a43144088cdd0f524b0c02b80bd0a3e16ec0d4805925ba0e3c1d740dba3ca176a06bd1cd0fed034e21b8df8816705f48154075809201d43138fda80eb01240418627019238e475e825b02fa25dc03a8fe70eca368a024c0490ecd027e069847a809318d405980830c523bdc024809f1eba15cc13f801502ae22ac067819c813f06ec024cef702fa39cc06480d71f62005413080751bba0124020817d087e09841d889e302c2027c4bb80510ef241cc3d281a50236470206bce7302fa10fc12f87b3264a002c4c640d389b60264027816b09c61f6a063d1d509c64b940c640b38c52020c0598eff1a2a4222059c6350165030e20584e2816718a40418ef7087e14f40be827f017a1e143d293d305e102be9738d2e814f1e0405e40a1800641ea049c16721e209ea048c17d22e1023e3c89224801b10fc2638bf1001600342de824f04fe47aa044c43f0a0d020e04180890117189c80240898c6a020a043c627010502160b480d916b1020e8d18ff480fb095c4c5406780ce18c400b861b212101a60b6929f02b9019e0348711002e019a034c07d0582005c318807d00d2005430d83b50a8639d40b093010ef21e948b3817302ee11ec7af40698c62005c034407d8a8618c438880170aaa00541da807d078a020c0b286c90ab22f6441e913f0f522f6c3778ef902fa1812041d08b0c463fca03ec07d0c6200541da87110aaa150c00b8083085209c435a808521161bbc5ed8ef302fa0f6c5b4408584e21c4400b84290d6a0f2c00a83b50a86131c0b28559106a0214377843d17b61e342fc8bbd05762b3a042c165225e005c6ef8ef902fa220c9658604810701f4318861b002e020c2a1908b1cea131c0b18ef9087e05f449993008107150c3778715211639d42638041276101f6318801720a2131c82b86ef0a8610f476d817d051211ca03cc21302c223d203bc053046901d64b989d280e71afc73e406787be019a034c61b20ad019e30d86331ff101962098ca280bb05642ee4055899a19aa01ac5530d0900ce221895e805f1094638402b884a11b2014c4270d6d008e01c902c80431a2c86a401f8606158200ec2551095006e04c855a803309547984017802e015400e80190d76007c00d802117c61d2401185c5019a0514024873d00520cb40da895b082e111c917838b00ea072c3c98653032a283c043807d0a2a11841cb82328053005c02a801d0036171406686bb003e00845f1807880470074010801b021220dc02a8017003a1aec00f80190daa006c0108be30b8a1cf4633841700460424027802b0052440c03b83bf00ca0bdc264402980aa007435d801f003600845f185e30069008e7c580828043006401487d500aa007435d801f0032171400b8021019a006c13a80290046021401786df01920b6c044807d094e00cc0ea81cd0f5a0f92019d39b01f61eb40b8402f80aa007435d801f00321b7c00d805d005e01d401487551386021400c945d0046005c1128055003a1aec01487550dfe46c496b85c500420874024812d0066021c04981d501ae039419940338186130403981110d2d00a600b8055003a1aec00f80190042021401187390e8a1a3410e85c5019a006c01484470f72019c087827d094a125c7f280d309c22ed407d81530066000402e80690d6618d459b8f2480d3398c59b8f508053015400b801d0d76006400f801b00420214011821d0116171406687390e8a012436f805d00ea)) (q (ReplayFast.packedGroup 6 0xbe430e8f7e806f008c00b80370186004c01480d3059602e2069c0d31c7902e60338522806f004c0118573002e004c0118029006e390457885230a9603e47628877089100de0098023005202e400180368173005c045c4d5084a06544428c7508de02e201bce3715e2188429140138232008c01480130196051c0888037022e112440c80ad007a1fe41ec81170796022c08e8e8e815b012c04b816927da02b420581a0822305140888648828b051421a8648828b00f41e58f8710321fe41ec8151023b444c2a384cd1986056409b85d31d85004e0118145002e04640118029023a03e45a68f8b0026330c79781a91e1d004e7628e8f00263a8a045c08b02a3189c796408b8392022a0a2c017033904660118029023238ec9348023002e39042198f87102e431469d8df8823304640ce80171ffe2c6c75f411982321d740b192a91d85046600b80f922a5045e21a84311d81030e2198431200d00b636f94750aa617bc87b84e50a0a157c0164027a32e2fb49804023804e008c16081170186008c014815104da051408c4151804e2884011414596161b5a08cc6951e09045e01180270582014c0618023004e00a43858a2104da189c17c8fbe8187009c9f48022816b153426a91410c0627d40ca4023804e00a401180b501a2005c06280c3022e187431b8819232e4c040b08ed4822f005c30e8f06818700f402994b3048e2cec1ec856928ea1c2c00b861d02a102d605a8627018502d601180530c4e11e400b861d0e163a0a011c027005202d4068801715e2062c068842509aa10d402983e3239205cc062854d110a008c1fc8199156502d631380b50187381c00b82ec81730a5c48c40b58c4e009c01480030c3a02d4029843507c602e205ace6b002e063a058c5bd023102162bf8588804f009c0a280291a1606940428627002e000c2fa810f18f6025c01e804b01623c1469e888f1616206413687f907ae116c17882eb022e05a406c8d2f016a0a94061812a8163005c02580030bea043c0bc826d090e05ec058840b28f206d20bdc0030bea043c2438445002e05ec0dac6311e1505ee37e85510a56298420e915b057630620bcc01716163ac410a882d04a20bc2042c1a5004e0514014862700a6005c0258179198613443858f691032021440d4179807a014c21a8017079604442a38cc30d9e13440bc817b2742324c64b8819023e0f8c3fc84cb26e20f5c1ec8865050a11742b581ee834b009c00b814500520f440298017034a189c0da41a580a610d400b81110c4e3d941f192fa822310d401e917502e64e548e4811b0f02512c6974027804e0514014803d1a160694088807503823c1c29c8d3d0ad2189c784842904e22d3408b85d5037d070603a81c104e200f45a68f8708520f2c40c88170ff20f642b485ed0e3e402474d41c18c4e128c78241118006025c01e861d18fe3bbc22186271e1210a413881f50a8e044408b8ed50baa13349e082d11d664f2c0e0883510721e541a287fb27aa0f6400491e4838334b427c41bf8796112440c9113099a1f4c09b41a5804e051401481a50c3a014c66184d10e163dac40c8afd103506960148145004e342c313861d034a09c4214803d0006025c0258b4d166a330c2688f551936206c17c8443090e4f041a28f1d03ea4f2c895882909e1069666186cf1a723db2013c027028a00a41e581a51e023bf431b88170c4e3bfc2df9043169a3a620d2c02700a618740d241b58e16426a0d2c70b2139009e0148145034a009c02985110c3a0f8c2cb91c88353014c3ad41a5886a10cc78041458052051400b80d1028a005c0d28627035106960148145002e10ac01e8d0b034a189c6258e0705f2151c6618e2f2742387408d93c101b23cf427641a5834a05120d8c33d04ae44e20a8c631214d0516014803d0c3a051406881510eba2f2c759826f0a8e058c8a992a707f615a432a85ea82a33c04a598257206d051630e80030c4e00a401e86ab1cfa38247358e8700a60be4718826f018a2cec2a38f8719861b3c38583d707b24e8440d8e1f02e63a0c22d85690236013c1a2809901b213849d786090886121c895943d1e7a447429a4029805205140148150833b1874800412d83620672086c25916a9041e12880f4805300a408640e5825a356a03bc0170c4e3792014c077002e041c072862700523b8482e843502de31047cd85c1070506ce62c80ba832f014c073c15702ea26a47e64077820e03940cb80e7084e01dc00186172099065e08380e51a16065c01480770bf5065e2fd81970c2e3b8a0cbc4350c2e065c8e487810c5641b42a981b3036206ea0d9cf4d033a061c8328541099e24d48f941b182da136c24284270886121c2a688ed173a271c98489d6833b109c04b8443090e13541868885032a108c8a683a51726061418494ce80ef012c0b78b3518820bc483480771dc1041e0838003033a005c07285f7002e189c82e8ee100a621dc385863126f6418c83585372669041e083819c8353381c21b8e80834b005c332419d81ca217c30e800320be3b8c82681972826058480d419782e605f44429064832b15349d241918c6242120c7c0031cd1063630e8f08831718740c4c6311e1905de1fe811882cf000c3138fec82330564266811881cb03940a280e502a318747f14145802e064207cc43501f1050e6a68d49179a) (q (ReplayFast.packedGroup 6 0xb1c06e82cc8143000c00780130c4e0384060826d0172221c0508cc301ad0386009800f0446189c0e1818e81af32f47a9400f8026189c007809b0006038400780d101c9003e313800f1efa004c0728ec300063fb498b900500f315d4124400f8026189c17880d70a8e059403c8e0701821d941e48b0b0c623c2c0078e9d015a05a499e400f81ca189c776842f1d624e143188f0b0ffa43bc3fb87950ffe1d8430e8f0902ca0f2c266878d224216d40738f0523a640e4007836306be1dba073cc1904fa06bc1288c0680f3004c08880c10006035c26888190ff201e40728627270a3e9a06bc0130c4e03ac00980e701ae0446313801301ca063c98b8e8118fa0922075ce070c963bfa073c0130c4e0284325818e81cb18d431380131fc2000c82580e529263e6a072c62701ca3974770803f01ce1cec82e40e78c4e0bc431380e51cba004c770800320964c5c83188570ee64e8c4da8f4a81cb18d400986270006412c06b8fe081bb0a3c146863c81af03043b2401f851e007ca2440d3a62e020a05cc0c1084e1bca03cc765002501de31a8fee80b34fcc43a80052199012637e8c19071610741f590d0802718d40094037853a012201ac4db013205ac06c804f09c60a94a6990fd01ba0c3a017c0d707b1008e4bd87fe80270164009802300ee109c0b68c4102b9004e073801280531bf40ca4013802604fc00980b9006a35346dd80d3002611fc02c807709b600a46b1817d16521e048cb93010c42054c01786a6806b342c01480130046016403b80b9006a0394020816126021ddc3fd861d26d637c201ac03517fe356c6a38d5702fa2ca43c087b7082218840884035884a136c30e8d711bda095c03c8df50dbe00d40168553006d02e603b80b900b1034e30982f0817306544e19154816b136c0b5850a80ef004c01480b9002e01dc7f880171706055c05a843501d60cf412c85bd01a503ae00b82eb1bd502d600b83cb1ade35b421892f280ef02e4685801300b201dc2138097000603ac05a8db081d7025c2138017000603ac6be8d85018618ac6c440eb812e109c28d85b5002e000c0ab80eb1ace374c21a825901f30cf406940eb812e109c05a40d382ea1a843c08fcd0016002489d824281871354223830d0a9e0b5441386fd091e12340c293df018502e668580290026008c02c80770006034c0758d7d1ace375405c8db081a7034c6dd8617009605bc59a82f081a7034c6c380f90c42362207cc6751705034e03a8187084e0f2c0ab80f91ae237b40698175099e1e848ef86051be237d4138802c81f3055c213804b21fe05bc5108c41166a0ad407c817505122b9a07ccd6f1ada00646b040eb9a160164096807780ee039e0118013023a00a203bc029002601dc6bc8d4d1ac636ec9c9817516c61dca03bc0771a92356c6a380b982ae0cf40ba814280ef03e498087730f2a1dec3b08b850c3a095c1c68d7080b3004c05c811700b201dc6f38b4d01d5016608b80b9002600a402c80e70c4e005c1788d6f1bd6059421a817d0289039e01480130172045c02c84e1002e000c96489c301ce36c417880330c561a9a073c0d909c205a498c84470cba059407386cb02a22932073c16522ea05cc00b8d6f086a051202cc013005204c409a80e71be236ec60f8c1d1bda01646b840e78796185c07341358262004c05c81170006138409a8df11baa36ec365844302ca03640b4865d2632199c0a8c259028f02a458741358262004c05c811709c24b244e184e1000604d43108617006637ca0a2c5471f0e206441091130ff21ea40d3811b1a5e116c27e83d71ade000459f4131804602e410881178046004c0148117023b005c188801701a1045e0148013022e1da2073c1311add02e600980b91b0236d419e811d1ad610d40ba81431bce005c6f2825901ce002c0048322828716fc1448b2902331e043cb87b701e7091409c40eb8c2e379205cc013005203ac0798017017103ce08e83cb01e6360c6c385b91abd03ce1e580f308fe358c2dc8dba81e701d486483cb01e60cf42df8351245620540048d6d0f123f32075c01301d6005c313819e81d700a4009802301d6050c6bc8d5f16f2361c30b8d85085209c42df80031afa110c1448547012e0f2c9bd8819102e012c3db87f90fb2431459a841102324dc46ba85c700a200041ec8569090e3314a6084f08287004c30e80f3998635c2075c1710026047401480c501e636d46c08d6b02ea0cf40758a3681e704740798017028503ce08e80f28287050c6a491b51b09050e2a381451a9a050c0bb8d58828b010498091b5235e1dec3b982f10ec21e540d840f381e635246c38041086646ba079c547028a356c6dd804126020cf412b91af0ef603cc3b94145879610cc80f84488263185c2dc8dea817304740cf80b90a8e432409886cb09f243bc40e937b03e104c66bc8cc31ac502e66c08de301721cd208ec5a51b6a055c6c04119898a133421184431af9045e30e8de70eba35c2088cd5d08ce352a07cc15b171103ae4488a3e81a735c443d8dec8173378c43d8d6a8047004c01180ea806f177c09840238026005c2be40138046004c06590ff004600dc05c85230c5638fc761843510ee152c22440b9804600dc3888045002602e416a8023006e121c0b340c3872e1d4a05cc0230dba00de01b80230052005c06591030ec6) (ReplayFast.packedGroup 6 0x52061c46f018e061c0d9821d03ba088410c80c305d60382061c221061205440e183f7044631f40614309879634da166c6250425031e0dd80c7043908fe11f81ce85470604151402f8ade00ba131c01504c60b32183c4810f02220a102c6fd088e18341029481220e1a743ea40d78446035a182c62902850c0e17581428603078436582ff8b7a0bf612c884e85f705f491142f7879209841168a7485e740340e542f1827603040f442ed812e109c28d42eb8c5a0112166c2cd0c5a06220f1c6c70d96078a16cc2d903d50b962b7857102590b8e0e581a1087e2f3215cc2b903990b362de827f059904fe09f80b303110b6e31281e285b31b2c9ff42d58ea2014c10b898281b700e436580da84cf099c9d1870e85a708940c881bf1f0206d2082c04b01b204140b491a885a309fc1ce8ca6859b10fc2678a5d12710b2e2de815a85931f3c09d42c7884e0ad40dd4031834200c40e742c58442074494081fc85870cf400a42bd846a06d40738015003206420a5c1d9022200640bd40c387922d9a00fc44705aa209c08a81850296007c210840d01850aeea0e822085731ed408742b784aa06bc2044147867a0172058c01502ca1b2c05882590342138415a816901b2199c98c8146856b111c00d42b38f021edc65342b1849202f214dd235039d0a1e06590ff027506ce0ba8286829b05a406c814d0536471204fc09f0d9a4552002c44105122a2c12d8005000206ca157d2b703410ab60a2949503c10aae0be8a30855307f495b819c854f11f486d429798520052091c2c7059a0e540914293a59a4722148c7bb0f364f320adc1370f023f3203ec15b00f9019620e8064838b05940e2428f887e117a146d0b9039d09761d8825d056103e607c81a0851705d40ab806111a60292143c17d03190a1601e877e832f063c0888197040103e60ab80f8818f136c063428182e605d423d82188233005410c824102ea0cf408c80bc84f70c6c3c042758512437c208400380060b8a130c0030551097e001917c8493000c140424580060c620dec003037909060018ad48477000c1bc41498006052211cc00328b108de0018d30846b000c84a42338006304a118c003191d08ae0018d2a844f000c690401580060052112c0031ce908860018e72843b000c6a942198006385a109c0031ced08360018d32840f000c637420380063772100c0031f6107f6001907283f3000c84741f78006425a0f8c0031fed07be0018fda83db000c7fc41eb80063fca0f4c0031cdd0796001908883c7000c84641e18006421a0eec0031ce1076e001909283b3000c6ed41d7800637020e9c00319e107460019054839f000c82241cd800641420e5c00320a507260019058838f000c76d41c1800633ca0dfc00320ad06d600190908363000c6ef41a98006422a0d3c003213106960018ff48343000c7a2419f80063a5a0cec0031eb906460018f5e831f000c78b418d80063d6a0c5c0031eb106260018f6082f7000c6bf417980063d420bbc0031e4d05c6001907482db000c8384167800637320aec0031f4105460018e62828b000c837414380063f9a09fc00320ed04ee0018dd8826b000c6f041318006368a096c0031f2904760018fae822f000c7bb41118006364a087c0031f5903ae0018e2881cf000c7d940e58006395a070c0031c7103760018c3e81a7000c77c40b580063bd2050c0031d55020e0018ef280ef000c634407580063b9a039c0031ad100b60018e00804f000c77b401380063bea007cebd000700b430e8027001e005c2e780131dc601040018f0118f246bc087931700e9000e013861d001e00b404d85cf0026000c08787c5004e003c00b861d005a173c03b8eb30006043c771804118fe04ec009931707ee119c03a867126ee01ca03bc027001e005c77180410aea42b47838af1031100b630e8027001e005c0098e09225e18d476240278c6a01dc04d8027002600b403cc06307ee1e72016c07700061874013800f0276005c8268fef0eba09bc83e8425005a064203bc6350c3a004c013800f002e01dc897929f04e6054c0018fef262e401c31b881710f6020479740778c3a009c00780170026390411181c3010501ce007826f0026088c00b813303ce15fc3e692a480c3195c5a940278c6a003c0398061004e187400b8f7f00f2401a039c0270c3a000c0099317001e005c03b4061804e187400780170c6a3f8a013c061004e1d7403940278c3a003c00b80730142009c7dd80792139009e00780a100ce01cc030861d086a009c00780170a6e080433840a180c201cc020861d0006003c00b8013262e3ea4361902480e7018430e8003001e005c009904d1f3a4c5c3ac9064804f010400788cf0892091c40c8d170dbe009a030c013001e44bc30e80171cbe38c40308e8300e6004c007912f0c3a005c03080671d163a0c72f8c51027642ec2b4824880c3004c007912f0c3a005c069405f884a00b2007c6350026189c00780031fda1f140098627001e039476180031fda10d498b90050a8211243858819102e00043cb87b70ff2017c1eb82f11ffe116c11c83891e59017e761842714420bc4123838d1e5a06ec22180b4801f0394068800e804b05d4951400f80260284313800f1c0e0304443826d165a31ec09d812923ae0f3c012806100be44c4318920b061e3c2ca24818c81af)))) (q (q (ReplayFast.packedGroup 6 0x35401840ef81a2000206ac09b0dd50336000801502c203440e881cf039609ac15540c781a2265c0e440b784fe4d42058c1d1047e07ba048c09b01920f141db80908157026c16281f08123026c12d9136811f0bac12d93570f66069202ec09b036609049514035859207aa00dc1d902f605fc5014001802e006c000876703dd006e00080e5006a4fa40e6844703a216f400d81a102ea056400a81bd0162096436580f900ba14dc6219177039e07241d384870dfa021e530915a80374fa40e68447186a07040e891750036060420682050392310c058403583a2072c043812d006a075c44187812226023c0d080190029023e0e581bb0092073201ac1d1018243fc05680350399021e0e5826d144216f40e6807b821220d4024d3bd002900d617180148003005c000401fa7960332000c001003e00d4024807b010e0be4100408780f6012403580cb010d01ee024806b01964fa400a807b03e207940b283b1011e06740ba833d07fe1e6c3c29164811f05a40828a4080f7012403580cb002a4fa403d87cf02ee07ac87a87f70f2a000c1ff407b802a00f4029816901b245d4270814f053e05cc19d82470b7a0b4416c4049809201ec10180c7050d01ee02493e9262e0054122807b033a07940fe81750876016c167407ba62e4fa400a862902ee050c0f5800300b9012602483c900f6032c10180878ade0bda03dc4e101b205a40a7804b27d204a434180f1020a00545f494032526501404381e502ca01ea043c56f002a0edc0f18bdc809305a406a8049026218a41014049888e006c20691750302060c06c81690096025c093935925ae0c3c8d881ff015643a41044035803e088431480e0803f000400f93e9006a014c01e8087011e06740f2817505f208041368015067a0ffc02e87990f361e540fe83450ff61e143d0807107b202dc4d1820b0ad209f40fb917b0aa20124430408fa7d2021c04880150d9600f40474091831643d43ff87f70ec21e54048408780960a74117816901b245d40b981830302021c11580bf05f207f41008487166602a609591be810f45d40c0818302e603640b4804b27d20a741178447017e021c2438b330df603bc00a82b50dce0594365840d149a02a4587935902560c3c2eb80f116960b9c1e440ef844e04ac18782f901e20b9c0874087807a051487a856f0fee43148e4801507fa021a05fc0530ba20a8201ac01f00024fa401a80bf040606740f2931703fa051c00a40bf817e4fa409d80c782f60564266856f002a1b2c0bd825f0b7a0964061c7bf10a6176a05fd317002a4fa414e822f017e196c061856f018e05740bc81450d96035e19e801c818f15bc1e4801508760ae40638b15100a1fe49c28bcd031d031e00a86cb0dce04fc2a48bee8187030406b40bf802a154416d8625027d00d6000801f017e00d410140bf89c205a427180d9017e053a01ac03509c205a427180d9029e02fc0b384870df6030a05fc447262e02fa01ac16907ba45d40c084e109c603640a7829d045e111c01a865b017e189409a8205081a006a05fc699081a0d2c4e1864d177d00d68ba818109c205a427180d9029e0a741178551006a02fc061c625026902fe0608389094e087a01ac6470695007e01a801f007a08840f4856f0b7a0054043c6cb05f900d600f8001088e13542a689c708de0a7411782210502021c2b782f90ffe1fdc44580eb0ec21e540a88035043202460d18014803f0004048801f043a08840f48219262e15bc266817502a210ec02d82bb0f02201405f850f04fa161c85a82130d8a20d441c87950ff61764a55401f80020244110829d045e007c1664091853a08bc000809101b24f0410e822101ba10ac98b812909da054479e82b701d502464da821c8003005c000402f8ade5132000c02f0002005406380c303f202440c640c391061e043cb83070185031e00a804b007a06ec0b480d9018e07e42b78300818f014c2e8888281874f340ce40b391061e0421f803d00d6288413681970aee09da048d0f50ffe1fdc3b087950345023e2b782fe810f43d4110406587964782017c001005e014c0ee822103d24b0c21f878107964fec0ee402f83ba088414085570961000600b806501860004017820303b20a1c0068130805f00bc0d9808703f206740f881e5087e133c0ac82ef05f60112043c087005e0054122808f01224ef457c8176811f00540f5823d031500be1c4845b005e07e40f881e502fa14f400a8165011e4f4a017c0870712116c0b48129009603640788097002a00bc0e1806308ee0c9c07e402f805e059404892fd00b6050a017c2ad0f0215bca0a40018166080c09d81d9098e10fc1e593fb0f024b0c000802e816703043b280c1015a09140608015053a08bc059822b03f206749e687990ff64e1406b820081670054063818d02da02cc0f040c7802a0f2c21f8405018d035e13680d6818f05e40c585bd2429030e032821d03d20774263843f04420f2c8f9817d087e1e0442082a1114a03bc0a8406588de031c06190ff02de0c24065804502521c440ea83f704c601143888a21084e05bc032830303f9019607d82df048e2c7c3c087830fc6201c287858700ca14343608015076e055c1c04263879606340ce826302ed07560b7812908de03ec510867703aa0c9c36892e327ea0192184c42701823104101814b8296) (q (ReplayFast.packedGroup 6 0x9c402980bb0f021e5c0408063034206f41ff4063888216fc144805301761e04023827101021edc00a841127821e0c1a287f900c60a746858429079600f40ad818f07b201c42b4820b00fb079c174909e80f3104400a4063a25e09c40e082330796014c0ad808104610176065910304c208b4535405982e2051c0c8404780020014112803504420394023805901d60174a62815080bb001498b82f9043901662a8800501ca01640a89317043a031402e826f0886013c0008005044a110406e85cb051216fc08c809909c2036481a82a3030620c4091405d80020014112828501c10166000800521720892012c001000a089407091e710fa0092023c005007f084c00280010c36089201ac0050002018a012c21d262e0542003c00504de10440754005800a001c22085f5007e00d402380590276022c212854d08de059c63b805b02f600940eb4059808e00fc01a8005000e17d402c808b160a073202cc053007e00d4002800708820164212854d08de31dc02e8179004a073a02ed0b9000d01660238007157e0512023c047000d015e221836e800b001402b81f101a20742012c1550049015e02b8619000d015e01f82030072001c92c91e6800b0014003c057007e00d400080070352023c0d8808b0fde08d202bc03f006a000400381a90a9a11bc04781b1007205c495b819118ee101c21280d100b9001e0478001007e06c40038237006a144499981630ee61ddc8628803068a01640b8843b05424df449b91ab278e015c9db837f0206047c0f9877480b3000401f81b1011e4ccc3bb87fb00b243d411a405982c600fc01a84430002121c04781b100a646f407392df254e013c10582170ad207b403e826f1c9100fe000803f00f201640e1820b0446023c05880e680b3000401f81bf0082000401f817100b610ec95b8191136a03640d4801505c24ccc283825725461dec3b98779036a05cc3f388030f4a138430481c51386069c2a8852f08ea0f8201fc03f008e005461481cc808f110414485bf0472016201fc03f052e01e411181c3136a073c0d08b1f02ea011a01fc08900f2023498b81c3057e026c0969397007e01fa04dc08d262e26d404d818f1f02047204dc9b500f202340e193170082022415f861300fe07e47c0819c80ff01e44da829d00fe026c033805f002a09040c4826703b502364da808d007e194415781ce811b04b40ae8e4d031d02260448765136a023404d801504824c047e98773261a0572046c0890eca26d422081cf034204b402d815502ea12a2044c765025201e44da809b0446475c120828d00fb0344953826f28e50096020802480f301e403e809b01921d94000808d00b60222046c1710c3e050a044c001011202ac94780e6811307b466a811680f3026c03c807d000200540448c2903d902260208001182a49fc0b8407d83de01f40aa8163034226d40e6407d813603243b2829a808f1e043cb87b700fa005201ac0350112011c58281ca806b0224023844102fa00d400a4089808e16fc14481d902fa02345a487810222465c3db81d71f024ccc0bd809f0275011e0478001011206a405b800100a606d4237809b05a61ecc023804f0475022605b80010072014c04481b4816f00040d840b18aea23c2055c24d053100ae0159284812b0a24046409384fe0232048c08d219607e498b81fc811f00040df406d846a067410084cd067a45ac50540638c260892018c43f02be117a014c43f217a0192000c03100c6023c04981d70002026c0e081d3186a02440628029039a01b400a4029802e121c599846f0a9a00a40ca88850e061c1c09584bd0f9a30bc00a859f0dc60d3407140938002023c055809480db43943bc90ef0eee0d143b990c50ef61f9c29981630072014c13586cb01b60ff42019349278e015c04984fb033606641c0806d0cde1f2a055c1cb0122220c3c0919728b5025603181d7011f0004031808f002e080c06882d503e1023e8da800080c7023c0318091802e0742031c08f0062037c23a81c307ee1d940318129262e1114000809103f6061c2e7809b01924b1c09682e5057e0f241348b5a81230fdc98b89b505e60732047c0310002023c06f847507ee4c5c222801703f240347c081e5136a0672047c0010062023c6548764811f173c01883f707e62df403181c30eca4c5c0008223057e0f242b781b7030e06cc12d8b5a80bb02ac26a854d265e1dcca2a4047a1fa04945814031802e00c201ac161269100c60008031008e00d467d8ceb181210ec38b8687195e4d2201ac047006208bc14e8034808f000401882d705ba011c094807f175e03c422d815300ba33ec6758265195e28c202ec07f19064c043b990c50ade02da018c05d006202c4000405d8062017401ac001011e00d406381fc806b00d410181e502c6025201ad3b30069023e00080ab011e0244063c1670f9e050a048c7eb0121017602e80310002026c21580c7060a07f2063c129008210ec02d91b503e2079411582a90a0e4a3c06c81f904023cf4392405d806200040558305013626d4020843b00b6090402e9301088e13542a68c8a8063033407780310002031c0e781d70aa21fac01c8b15054e0732018c0ef019a4f04000809b008e04a40e881c1039e00c421581cd0326068406c84ed01aa0d042388f3d01ee0f2413c82e50cfa2eea018c001136a) (ReplayFast.packedGroup 6 0x1444003800103da185400385cf0089001e0068005000200441128221000e038400d827b0049006e00281dd0002089400380e104f63272003c005000e054402d8001044a110413a8014800f000c00281e901ba172c00a8007003607740be8001020e089200dc485084a00ac4764007802a0014000800303d208640458005000208942e5800303d20774033821300be0a440034011801a006c008800300461e043db800100f206a2011c0030022008c897813b0002464c0d440238006004400081a903d6008c09d80290022000c0f5800104f606a2011c001000600440d48283041e479c3c387c904ba0052008c069058200540b780010022064430f81768023055c00890ff019e4afc065401b8002003400181e5046a006c3c087b7276a478a00dc01b040600048c982348037000c0f2801b03f205f43258001046a00340dc814901e9006e00193e903c90036006801b000a088400181e514420004006801b046a0014110826d00ad006e00d80050046038400280010c3e0892011c01b000a172c00181e904de017c01f401b802a000c09e9103000a006c178802303d500a604a886f03c24c5c0a240238002000c30f81a88037000400181a90512110402980bb0f021edc3cb806b253e054c5a6818b02ea0cf414485bf01e500460ba8001052a0cf409c879b0f0a006c0f683b104fe004200dc44105610046125828a801b0034001800501d64fa4087400d8402000c087811d0002039c00280eb0022045c1418c9d0f0a210c0dd818f168a0032008c003021e001416080ea801b05bc2378a211056091c0a086a680070014001804703ba131c0068441002249bc0028003008e07740be800d08824af2008c00500060f2c0724003802a059400880230036000c000805103f205f4014820301822cb4056806c8053006c02881f90a7a05f4006844111060a4c3c0811b222602bc02881f911061e043cb83210339008e00d8169002200342df8441033a014419081f90f3e010a00dc04b0006173c138912f166a005404081530036014c2e7800d08820a242df80bb0f021e5c19080510045006e006844102f6097c0ba8051099a0a2400d80090691008e0c680290341000e019803100a202b4065800d00060a0c220802303f202442df8789008701940e840238062014405680cb02d2000c006929f002a008c00a816901b2012c0838173029a0bd4094927a806300cc028803100020a540068003050606340d9818702b200541258060806718a4001403180060034080801480070034124801100a2069400a803302ee000c0af8031001222aa019c01100a206940f8800d02d2020494f8247137a045a011c00d0202014408e40118c26003600a8001001a06d40be853d002207b49e987a1218a024a008c001004608d40088191000a084411240238b7a0004006807b03690036011800100220644006843f036a00cc02481ec806700040088191001a10fc0da843b02e24c5c2708051000a089414e827f049e18b414a80cb034e00cc00a86cb07620594548873d014900360008011032200141128043001a06d402681ed04fe13848ba92c902e60cec15980bc809b00040088191001a06d4024c001000a089413684e1009a025c10688c522ea03640b48cbd09c605cc0c081b1037e02fc0b882a5015100360068165002900360218049001a00040088191000a08940b4920e8093010c000801103220014112800d018206c40be853d00a60a4c2f992fc801b000400681ec808700040028225002206443f9823480230b0c0008011087e06d421d8171262e06c40288487085a05d4021812f041a2314002822507fe0fbc3ca81ed106a09b436281a70aa20124296852f09be1c048c7810d002901262a885cf090e013404b84e900920eec1d28086809345342438185010a2e4a008c001099a01240da805100aa06c402992fb0f02339c00891f280ab000402481b500a24c5c0b8805b079a0b2a024c00102b20014112805903620154214823515f2012202ac001008600141128771002a01540f6405982b2014c161828e8087023c0218023025e000415e40438002008c0da80e7000a089400a805503da44bc17c81b08047023c00080e700a216f4011819100c60052011c0510002039c12a81af008615dc02384e100464b248c0833b05be1ebc98a402380a200040738255035e1384023845b259206fc19d80230d71015e30f81f080a3014402b81fd000242e411a40578002014411a85bf0512110402393170406014c05d87810f061fe41a281d1079600f40ad83d7255617cc0ce405180ae016402893170c3e42e40a1405180ba0164144844100020a5402380cb0262440c45381111e762c1c3db84c500a1017602c828900020a54035805d008d01660008295008e06fc0f6827f00b24c5c02e4059800207b413f804702e2432c3c087f900b24e140734059800209cc04080590029015e0008057037e0004023912f0362014c01e820d053a342c138842909d24f040408191002a09140ba833d07fe0d243cc83fd068a1fec031807100de0f64073820b023615a48a28f3d213d018e0d78251067a4f641ff4057808e44bc1388441051216fc03181d7079601fc040817a80a316fc14484410f02215405d930b017a01440b381730886121c1fa860100ad01fe0ba8137014d018e1448441008e))) (q (ReplayFast.packedGroup 5 0xc018854d084a1354014808b080252fc00d4005804a184c0028009004a00c40148013007203fc00a40058022002c0028022801700c40048013290a0092004c0010049001601880290012004c01c80050036110c24390e502c61ddc9ce92a7068a00842b4804f00560034137912b07ea15fc1d6800a8057187c002401f800e0312005c027134e0052004c001000b005c01240018c2617d40038011000a000400680cb220600841078015052a09241d88a6b04522a32000c613002217d401a8007000a00740158b4d004e000400a84cd0012008401483cb0b7e0cf421c801b006e008c04b8429088607d49e093cb04e2002c00f909f0436171c17492d3198900de21e922a80174f0422181f5279601f2004c035000e184c0088b4d004e00540008005005200ec2ba8215270a20b40ef87ff0fee002c00487b10f2a048201ac6130022000c16080338006001c2b940198032009a018c007000900b604e889724ed000600085d48057000410340298002071a013c001033d009600080d28047000405a40218002028200ec0010cbd006e00080748027000401640118002009a007c00100250036000800e800f0004003800f001a18a4013400d8002005c06980070c3e003a003c001001a00b400880a104a60004006802d000e020c0b181c70022044c05040078002071c00880a1001a00b49ce8001001a00b40aa8006802300040e38011001a08e4016401180020034016801b0082028c3bb87fb0ee6200c3bd87610022009c13782230796005c06980770356254422d85690ad604cc00a81ad0b7e2604121819f067e03b4041903f0386008403a401b80020034016816100290046000800d005a46d40e3400d80020034050912f004e00540608011000243fc04186cb01ae00740cf833b02164fb2008c0010aee071a006c001165a054c05c8083018209b48978027002a1b2c0b4819f079e16f412c84cd067a15a40614007936a067a002c00100e5000e0418001800e00040028225001a00040da93e90002000c0d480078c26001a006c023001a0a74008806b0002000c00d85730351008e011801b801a1864003400d800a003400d80e4804700040028224803705f400884b10f021fe487a8006801b00340088003039a0c1c003400d801a11bc405816f084e144400380010b9e310415e846f101600545108247087e001c2db80f908de202c00880070b9e02ca008c0070002000c00886130351004600d8011087e1444003800102de43fc0dd8023018207b40bb81ef0b6e133c1e587d91272210402d8b45028603a42914023884e04c4620814a803700d40034011800e14442e78036801b) (q (ReplayFast.packedGroup 3 0x2b0c16393ab004d002e000801b0011000600a800b004a008c0008013001a009c0b08031007216fca16914a801b002c01280010026058400f80310072008c21e80050006003400885b7160611ec8aa816b022a0e7c0168a430a32293a006c0050006136c00580250002004c0b0801f004645540b5839f149e1bbc63a800e801700340098031002e002a006c00d004200540028003002e004401181bb00310036006800500650036002800304da2882002c029006200f400a8005002e0044365800d005d006e00b91b50021003600b8259002100260028025006200d40098009001700443f780288013009400280350026) (ReplayFast.packedGroup 1 0x5200040058012800300040038009000a000c00e82ed21fe0b1c23593dd002a032c2a7800d076a003a006c001002a0014004800302de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36398 : (runProg 6 (evenMask 217) (s36398,get4 s36398 0) p36398).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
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
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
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
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h52 h56 h71 h74 h80 h85 h94 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s36398 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,Z7676,(R u1 Z3 1)⟩,⟨(R u91 Z977 91),Z4632,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1883 37),(R Z5958 u71 71),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2832,(R (R Z6893 u71 71) u104 104),Z2832,Z2832⟩⟩,⟨⟨Z181,Z3879,Z7790,Z181⟩,⟨(R u21 Z1152 21),(R Z4801 u8 8),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2195 u44 44),(R Z6168 u71 71),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2981 121),Z7028,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u27 Z528 27),Z4130,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1385 91),Z5083,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2371,(R Z6564 u98 98),Z2371,Z2371⟩,⟨Z3247,(R Z7161 u71 71),Z3247,Z3247⟩⟩,⟨⟨Z763,Z4416,Z763,Z763⟩,⟨Z1526,(R Z5375 u36 36),Z1526,Z1526⟩,⟨(R (R Z2591 u98 98) u116 116),Z6773,(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,⟨Z3384,Z7511,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3696,(R Z7699 u94 94),(R u65 Z24 65)⟩,⟨Z1026,Z4686,Z1026,Z1026⟩,⟨(R u101 Z1903 101),(R Z6029 u71 71),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u56 Z2867 56),Z6931,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z3988 u8 8),Z7840,(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1203,(R Z4842 u8 8),Z1203,Z1203⟩,⟨(R u108 Z2257 108),(R Z6370 u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3105,(R Z7067 u71 71),Z3105,Z3105⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4184,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u27 Z1402 27),(R Z5128 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2408,(R Z6608 u104 104),Z2408,Z2408⟩,⟨(R u56 Z3272 56),(R Z7332 u94 94),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨(R u16 Z793 16),Z4490,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u91 Z1596 91),Z5436,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u56 (R u52 Z2648 52) 56),Z6820,(R u56 (R u52 Z2648 52) 56),(R u56 (R u52 Z2648 52) 56)⟩,⟨Z3469,(R Z7531 u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3752,(R Z7731 u94 94),(R u1 Z42 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z4757 u8 8),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1974 37),Z6078,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2932 121),Z6980,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z391,(R Z4022 u8 8),Z391,Z391⟩,⟨Z1241,(R Z4874 u8 8),Z1241,Z1241⟩,⟨(R u108 Z2274 108),Z6489,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3158,(R Z7113 u71 71),Z3158,Z3158⟩⟩,⟨⟨(R Z644 u5 5),Z4260,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u21 Z1461 21),Z5171,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u16 Z2444 16),Z6681,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3297,(R Z7352 u94 94),Z3297,Z3297⟩⟩,⟨⟨Z901,Z4536,Z901,Z901⟩,⟨(R Z1654 u94 94),Z5591,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z6840 u98 98) u104 104),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3539,Z7560,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3837,(R Z7758 u98 98),(R u65 Z117 65)⟩,⟨Z1109,(R Z4778 u8 8),Z1109,Z1109⟩,⟨(R Z2138 u44 44),(R (R Z6130 u71 71) u98 98),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2949 57),(R Z7000 u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4078,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1329,Z4988,Z1329,Z1329⟩,⟨(R u101 Z2317 101),(R Z6529 u94 94),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3201,(R (R Z7134 u71 71) u98 98),Z3201,Z3201⟩⟩,⟨⟨(R u16 Z685 16),Z4320,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1508,(R Z5248 u36 36),Z1508,Z1508⟩,⟨(R u121 Z2525 121),(R Z6734 u71 71),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3326,(R Z7376 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z927,(R Z4580 u36 36),Z927,Z927⟩,⟨(R Z1787 u36 36),Z5751,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2796,(R Z6862 u104 104),Z2796,Z2796⟩,⟨Z3598,(R Z7649 u98 98),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3651,Z7681,(R u1 Z9 1)⟩,⟨Z985,Z4644,Z985,Z985⟩,⟨(R u101 Z1890 101),(R Z5990 u98 98),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2854 u120 120),(R Z6899 u71 71),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z187,Z3883,(R Z7805 u104 104),Z187⟩,⟨(R u21 Z1164 21),(R Z4810 u8 8),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 Z2203 108),(R Z6254 u98 98),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7035,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4142,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1390 91),Z5090,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2378,(R Z6572 u104 104),Z2378,Z2378⟩,⟨Z3258,(R Z7170 u71 71),Z3258,Z3258⟩⟩,⟨⟨(R Z773 u80 80),Z4426,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1564 27),Z5383,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u52 Z2595 52),Z6778,(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3390,(R Z7516 u94 94),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3713,(R (R Z7706 u94 94) u104 104),(R u65 Z28 65)⟩,⟨Z1036,Z4704,Z1036,Z1036⟩,⟨(R u101 Z1941 101),Z6038,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u56 (R u52 Z2872 52) 56),(R Z6951 u104 104),(R u56 (R u52 Z2872 52) 56),(R u56 (R u52 Z2872 52) 56)⟩⟩,⟨⟨Z289,(R Z3996 u8 8),Z7852,Z289⟩,⟨(R u56 Z1210 56),(R Z4852 u8 8),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u108 Z2261 108),(R Z6449 u94 94),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z3118 57),(R Z7086 u71 71),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4198,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u91 Z1423 91),Z5146,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2427,(R Z6619 u104 104),Z2427,Z2427⟩,⟨(R u56 Z3278 56),Z7337,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4508,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1608,Z5447,Z1608,Z1608⟩,⟨(R u56 (R u52 Z2654 52) 56),Z6826,(R u56 (R u52 Z2654 52) 56),(R u56 (R u52 Z2654 52) 56)⟩,⟨Z3475,Z7537,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R Z7736 u98 98),(R u65 Z64 65)⟩,⟨(R u21 Z1096 21),(R Z4763 u8 8),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6090,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2936 121),(R (R Z6984 u94 94) u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R (R Z403 u71 71) u80 80) u104 104),(R Z4032 u8 8),(R (R (R Z403 u71 71) u80 80) u104 104),(R (R (R Z403 u71 71) u80 80) u104 104)⟩,⟨(R Z1251 u120 120),(R Z4884 u8 8),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u37 Z2281 37),(R (R Z6494 u94 94) u98 98),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3174,(R (R (R Z7118 u71 71) u94 94) u98 98),Z3174,Z3174⟩⟩,⟨⟨Z660,(R Z4274 u36 36),Z660,Z660⟩,⟨(R (R Z1494 u85 85) u94 94),Z5180,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u16 Z2451 16),Z6715,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3306,(R Z7357 u98 98),Z3306,Z3306⟩⟩,⟨⟨Z908,Z4548,Z908,Z908⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5612 u36 36),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u101 Z2734 101),(R Z6846 u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3550,(R (R Z7633 u94 94) u98 98),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3858,(R Z7766 u98 98),(R Z139 u71 71)⟩,⟨Z1114,(R Z4784 u8 8),Z1114,Z1114⟩,⟨(R u108 (R u74 Z2147 74) 108),(R (R Z6137 u71 71) u104 104),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u57 Z2953 57),Z7006,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 Z498 74),Z4094,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u74 Z1353 74),Z5061,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2329,(R Z6533 u98 98),Z2329,Z2329⟩,⟨(R Z3209 u94 94),(R Z7139 u71 71),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u74 Z702 74),Z4346,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1512,Z5297,Z1512,Z1512⟩,⟨Z2541,(R (R Z6740 u71 71) u104 104),Z2541,Z2541⟩,⟨Z3341,Z7389,Z3341,Z3341⟩⟩,⟨⟨Z932,(R Z4588 u36 36),Z932,Z932⟩,⟨Z1797,(R Z5774 u36 36),Z1797,Z1797⟩,⟨(R Z2800 u120 120),Z6873,(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3613,Z7654,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3666,(R (R Z7688 u94 94) u98 98),(R u1 Z16 1)⟩,⟨(R u52 Z1002 52),Z4664,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u101 Z1894 101),(R Z5999 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2858,(R Z6921 u94 94),Z2858,Z2858⟩⟩,⟨⟨Z191,(R Z3974 u8 8),(R Z7810 u104 104),Z191⟩,⟨(R (R Z1195 u71 71) u85 85),(R Z4824 u8 8),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨Z2222,Z6270,Z2222,Z2222⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7057 u71 71) u94 94),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4150 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1394,Z5104,Z1394,Z1394⟩,⟨Z2382,Z6584,Z2382,Z2382⟩,⟨Z3264,(R Z7309 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u16 Z778 16),Z4442,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u27 Z1572 27),Z5401,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u52 Z2604 52),Z6797,(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3433,(R Z7521 u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,(R (R Z7711 u94 94) u104 104),(R u65 Z32 65)⟩,⟨(R Z1040 u116 116),Z4726,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1960 37),(R Z6060 u94 94),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 (R u52 Z2876 52) 56),Z6957,(R u56 (R u52 Z2876 52) 56),(R u56 (R u52 Z2876 52) 56)⟩⟩,⟨⟨Z296,(R Z4004 u8 8),Z296,Z296⟩,⟨(R Z1222 u8 8),(R (R Z4859 u8 8) u36 36),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2265 108),Z6460,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3137 121),(R Z7092 u71 71),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z621,(R Z4216 u36 36),Z621,Z621⟩,⟨(R u91 Z1427 91),(R Z5151 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2432,(R Z6623 u104 104),Z2432,Z2432⟩,⟨(R u56 Z3282 56),Z7342,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨(R u65 Z859 65),(R Z4516 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u16 Z1620 16),Z5462,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u52 Z2662 52),(R Z6830 u94 94),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3495,(R Z7543 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3816,(R (R Z7742 u98 98) u104 104),Z88⟩,⟨(R u21 Z1100 21),(R Z4768 u8 8),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u121 Z2100 121),Z6096,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2941 121),(R Z6990 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z417 1),(R Z4044 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4889 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2294 37),(R (R Z6502 u94 94) u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3182,(R (R Z7123 u71 71) u94 94),Z3182,Z3182⟩⟩,⟨⟨Z670,Z4290,Z670,Z670⟩,⟨(R Z1499 u85 85),Z5205,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u108 Z2467 108),Z6722,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3313,(R Z7362 u104 104),Z3313,Z3313⟩⟩,⟨⟨Z914,(R Z4560 u36 36),Z914,Z914⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5667 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u56 Z2755 56),Z6851,(R u56 Z2755 56),(R u56 Z2755 56)⟩,⟨Z3570,(R Z7638 u94 94),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3863,(R Z7771 u104 104),(R (R Z164 u8 8) u36 36)⟩,⟨Z1137,(R Z4788 u8 8),Z1137,Z1137⟩,⟨(R u108 (R u74 Z2159 74) 108),(R Z6146 u71 71),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u121 Z2973 121),(R Z7011 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z506 74),Z4110,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u27 Z1377 27),Z5070,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2345,(R (R Z6539 u98 98) u104 104),Z2345,Z2345⟩,⟨Z3233,(R Z7144 u71 71),Z3233,Z3233⟩⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z4364,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨Z1516,(R Z5317 u36 36),Z1516,Z1516⟩,⟨(R u52 Z2554 52),(R Z6746 u71 71),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3359,(R Z7501 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u27 Z941 27),Z4600,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1813,Z5844,Z1813,Z1813⟩,⟨Z2804,Z6881,Z2804,Z2804⟩,⟨Z3617,Z7659,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,(R (R Z7694 u94 94) u98 98),(R u65 Z20 65)⟩,⟨Z1010,Z4672,Z1010,Z1010⟩,⟨(R u101 Z1898 101),Z6018,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 Z2863 56),Z6926,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z3980 u8 8),(R Z7817 u104 104),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1199 u71 71),(R Z4831 u8 8),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u108 Z2253 108),Z6285,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u108 Z3090 108),(R Z7062 u71 71),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z560,Z4166,Z560,Z560⟩,⟨(R u27 Z1398 27),Z5116,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2394,Z6593,Z2394,Z2394⟩,⟨Z3268,Z7315,Z3268,Z3268⟩⟩,⟨⟨(R u16 Z784 16),Z4462,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u91 Z1586 91),Z5420,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2642 u116 116),Z6803,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3445,(R Z7526 u98 98),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3745,(R Z7722 u94 94),(R u1 Z36 1)⟩,⟨(R u21 Z1051 21),(R Z4752 u8 8),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u37 Z1970 37),(R Z6069 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2915 57),(R Z6974 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z4012 u8 8) u36 36),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1233,(R (R Z4865 u8 8) u36 36),Z1233,Z1233⟩,⟨(R u108 Z2269 108),Z6470,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3144 121),(R (R Z7108 u71 71) u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4242,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1446,Z5159,Z1446,Z1446⟩,⟨Z2437,Z6654,Z2437,Z2437⟩,⟨Z3291,(R Z7347 u94 94),Z3291,Z3291⟩⟩,⟨⟨Z883,Z4526,Z883,Z883⟩,⟨Z1628,Z5493,Z1628,Z1628⟩,⟨(R u37 Z2706 37),(R Z6836 u94 94),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3521,Z7554,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3829,(R (R Z7747 u98 98) u104 104),(R u1 Z100 1)⟩,⟨(R u21 Z1104 21),(R Z4773 u8 8),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2112,(R Z6114 u71 71),Z2112,Z2112⟩,⟨(R u121 Z2945 121),(R Z6995 u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4054,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4902 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2310 101),(R Z6512 u94 94),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3192,(R (R Z7128 u71 71) u98 98),Z3192,Z3192⟩⟩,⟨⟨(R u16 Z675 16),Z4304,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1504,Z5215,Z1504,Z1504⟩,⟨(R u57 Z2493 57),Z6728,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3317,(R Z7371 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z922,(R Z4568 u36 36),Z922,Z922⟩,⟨(R (R Z1735 u36 36) u38 38),Z5736,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u56 Z2768 56),(R Z6857 u104 104),(R u56 Z2768 56),(R u56 Z2768 56)⟩,⟨Z3578,(R Z7643 u98 98),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z175,Z3873,Z7782,Z175⟩,⟨(R (R Z1146 u85 85) u94 94),(R Z4796 u8 8),(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨Z2188,(R Z6159 u71 71),Z2188,Z2188⟩,⟨(R u121 Z2977 121),Z7022,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 Z510 74),Z4122,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1381 91),Z5079,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2353 u38 38),(R Z6550 u98 98),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3239,(R (R Z7150 u71 71) u104 104),Z3239,Z3239⟩⟩,⟨⟨(R u16 Z729 16),(R Z4384 u36 36),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1520,Z5334,Z1520,Z1520⟩,⟨Z2574,(R Z6768 u94 94),Z2574,Z2574⟩,⟨Z3376,Z7506,Z3376,Z3376⟩⟩,⟨⟨(R u91 Z967 91),Z4616,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),Z5854,(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R u56 Z2810 56),(R Z6889 u71 71),(R u56 Z2810 56),(R u56 Z2810 56)⟩,⟨Z3633,(R Z7665 u104 104),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,Z7677,(R u1 Z5 1)⟩,⟨(R u91 Z979 91),Z4638,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1885 37),Z5966,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2843,(R Z6895 u71 71),Z2843,Z2843⟩⟩,⟨⟨Z184,Z3880,Z7795,Z184⟩,⟨Z1158,(R Z4802 u8 8),Z1158,Z1158⟩,⟨(R u108 Z2197 108),Z6238,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2982 121),Z7029,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4132,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1387 91),Z5085,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2374,(R Z6566 u98 98),Z2374,Z2374⟩,⟨Z3251,(R Z7162 u71 71),Z3251,Z3251⟩⟩,⟨⟨Z766,Z4418,Z766,Z766⟩,⟨(R u27 Z1554 27),(R Z5376 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2592 u98 98),Z6774,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3385,(R (R Z7512 u94 94) u98 98),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3707,(R Z7702 u94 94),(R u65 Z25 65)⟩,⟨Z1027,Z4688,Z1027,Z1027⟩,⟨(R u101 Z1904 101),(R Z6030 u71 71),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u56 Z2868 56),(R Z6948 u94 94),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R Z3992 u8 8),Z7841,(R (R Z272 u5 5) u38 38)⟩,⟨(R u56 Z1205 56),(R Z4846 u8 8),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u108 Z2258 108),Z6378,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z3106 57),(R Z7083 u71 71),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u74 Z593 74),Z4188,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1404 27),Z5131,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2415,(R Z6610 u104 104),Z2415,Z2415⟩,⟨(R u56 Z3273 56),(R Z7333 u98 98),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨(R u16 Z796 16),Z4492,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u91 Z1597 91),Z5441,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2649 52),(R Z6821 u104 104),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3470,Z7533,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3754,(R Z7732 u94 94),(R u1 Z45 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z4760 u8 8),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1995 101),Z6080,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2933 121),Z6981,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z400 u71 71) u80 80),(R Z4024 u8 8),(R (R Z400 u71 71) u80 80),(R (R Z400 u71 71) u80 80)⟩,⟨Z1244,(R Z4876 u8 8),Z1244,Z1244⟩,⟨(R u108 Z2275 108),Z6490,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3168,(R Z7115 u71 71),Z3168,Z3168⟩⟩,⟨⟨Z647,Z4264,Z647,Z647⟩,⟨(R u21 Z1467 21),Z5172,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u16 Z2445 16),Z6684,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3300,(R Z7353 u98 98),Z3300,Z3300⟩⟩,⟨⟨Z904,Z4542,Z904,Z904⟩,⟨(R (R Z1655 u80 80) u94 94),Z5596,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z6842 u98 98),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3545,Z7564,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3840,(R Z7760 u98 98),(R u65 Z118 65)⟩,⟨Z1110,(R Z4781 u8 8),Z1110,Z1110⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R Z6132 u71 71) u98 98),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u57 Z2950 57),(R Z7001 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u74 Z488 74),Z4080,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R Z1330 u10 10),Z5057,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2320 101),(R Z6530 u94 94),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3206 u94 94),(R (R Z7135 u71 71) u98 98),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u16 Z686 16),Z4324,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1509,Z5252,Z1509,Z1509⟩,⟨(R u121 Z2529 121),(R (R Z6737 u71 71) u94 94),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3331,Z7383,Z3331,Z3331⟩⟩,⟨⟨Z929,(R Z4582 u36 36),Z929,Z929⟩,⟨(R Z1788 u36 36),Z5752,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2797,Z6869,Z2797,Z2797⟩,⟨Z3599,(R Z7650 u98 98),Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3661,Z7685,(R u1 Z10 1)⟩,⟨Z989,Z4650,Z989,Z989⟩,⟨(R u101 Z1891 101),Z5994,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2855 u120 120),(R Z6900 u71 71),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z188,Z3886,(R Z7806 u104 104),Z188⟩,⟨Z1173,(R Z4811 u8 8),Z1173,Z1173⟩,⟨(R u108 Z2205 108),Z6258,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7036,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4144,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1391 91),Z5091,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2379,Z6578,Z2379,Z2379⟩,⟨Z3259,(R Z7171 u71 71),Z3259,Z3259⟩⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z4428,(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R u27 Z1566 27),Z5388,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2597 52),Z6794,(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3403,(R Z7517 u94 94),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3716,(R (R Z7707 u94 94) u104 104),(R u65 Z29 65)⟩,⟨(R Z1037 u116 116),Z4708,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R Z1957 u98 98) u104 104),Z6040,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R u56 Z2873 56),Z6953,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨Z293,(R Z3998 u8 8),Z293,Z293⟩,⟨(R u56 Z1214 56),(R Z4856 u8 8),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u108 Z2262 108),(R Z6450 u94 94),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z3123 57),(R (R Z7087 u71 71) u104 104),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4206,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u91 Z1424 91),(R Z5148 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2429,(R Z6620 u104 104),Z2429,Z2429⟩,⟨(R u56 Z3279 56),Z7338,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4510,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u16 Z1616 16),Z5452,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u52 Z2656 52),Z6827,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3488,Z7538,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3810,(R Z7738 u98 98),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u21 Z1097 21),(R Z4765 u8 8),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u57 Z2067 57),Z6092,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2938 121),(R Z6986 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R (R Z404 u71 71) u80 80) u104 104),(R Z4038 u8 8),(R (R (R Z404 u71 71) u80 80) u104 104),(R (R (R Z404 u71 71) u80 80) u104 104)⟩,⟨(R Z1252 u120 120),(R Z4886 u8 8),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u37 Z2284 37),(R (R Z6496 u94 94) u98 98),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3178,(R (R Z7119 u71 71) u94 94),Z3178,Z3178⟩⟩,⟨⟨Z665,(R Z4276 u36 36),Z665,Z665⟩,⟨(R (R Z1495 u85 85) u94 94),Z5181,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u16 Z2455 16),Z6717,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3309,(R Z7359 u98 98),Z3309,Z3309⟩⟩,⟨⟨Z910,Z4550,Z910,Z910⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5636,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z2738 101),(R Z6847 u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3563,(R Z7634 u94 94),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z141,Z3859,(R Z7767 u98 98),Z141⟩,⟨Z1115,(R Z4785 u8 8),Z1115,Z1115⟩,⟨(R u74 Z2150 74),(R (R Z6138 u71 71) u104 104),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 Z2954 57),Z7007,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u74 Z499 74),Z4096,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R Z1355 u94 94),Z5065,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2336,(R Z6534 u98 98),Z2336,Z2336⟩,⟨(R Z3210 u94 94),(R Z7140 u71 71),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R u74 Z704 74),Z4348,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1513,Z5301,Z1513,Z1513⟩,⟨(R u52 Z2544 52),(R Z6742 u71 71),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3351,Z7390,Z3351,Z3351⟩⟩,⟨⟨Z933,Z4592,Z933,Z933⟩,⟨Z1799,(R Z5776 u36 36),Z1799,Z1799⟩,⟨(R Z2801 u120 120),Z6875,(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3614,Z7655,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3668,(R (R (R Z7689 u94 94) u98 98) u104 104),(R u1 Z17 1)⟩,⟨Z1003,Z4666,Z1003,Z1003⟩,⟨(R u101 Z1895 101),(R Z6000 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u56 (R u52 Z2860 52) 56),(R Z6922 u98 98),(R u56 (R u52 Z2860 52) 56),(R u56 (R u52 Z2860 52) 56)⟩⟩,⟨⟨Z192,(R Z3976 u8 8),(R Z7811 u104 104),Z192⟩,⟨(R Z1196 u85 85),(R Z4826 u8 8),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2250 108),Z6281,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7058 u71 71) u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4152 u36 36),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1395 27),(R Z5105 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2388,Z6589,Z2388,Z2388⟩,⟨Z3265,(R Z7310 u98 98),Z3265,Z3265⟩⟩,⟨⟨(R u16 Z780 16),Z4444,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u91 Z1580 91),Z5403,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2632,(R Z6798 u104 104),Z2632,Z2632⟩,⟨Z3437,(R Z7522 u98 98),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3724,(R Z7718 u94 94),(R u65 Z33 65)⟩,⟨(R Z1041 u116 116),Z4728,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u37 Z1961 37),(R Z6062 u98 98),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 (R u52 Z2877 52) 56),Z6958,(R u56 (R u52 Z2877 52) 56),(R u56 (R u52 Z2877 52) 56)⟩⟩,⟨⟨Z297,(R Z4006 u8 8),Z297,Z297⟩,⟨Z1229,(R (R Z4861 u8 8) u36 36),Z1229,Z1229⟩,⟨(R u108 Z2266 108),(R Z6461 u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3138 121),(R Z7093 u71 71),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z622,Z4226,Z622,Z622⟩,⟨(R u91 Z1428 91),(R Z5152 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2433,(R Z6624 u104 104),Z2433,Z2433⟩,⟨Z3283,(R (R Z7343 u94 94) u98 98),Z3283,Z3283⟩⟩,⟨⟨(R u65 Z866 65),Z4520,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1621,(R Z5468 u36 36),Z1621,Z1621⟩,⟨(R u56 (R u52 Z2665 52) 56),(R (R Z6831 u94 94) u104 104),(R u56 (R u52 Z2665 52) 56),(R u56 (R u52 Z2665 52) 56)⟩,⟨Z3510,(R Z7544 u104 104),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3817,(R (R Z7743 u98 98) u104 104),(R u1 Z89 1)⟩,⟨(R u21 Z1101 21),(R Z4770 u8 8),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u121 Z2102 121),Z6098,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2942 121),(R Z6991 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4046 u8 8),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4891 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2296 37),(R (R Z6503 u94 94) u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3184,(R (R Z7125 u71 71) u94 94),Z3184,Z3184⟩⟩,⟨⟨Z671,Z4292,Z671,Z671⟩,⟨Z1501,Z5208,Z1501,Z1501⟩,⟨(R u108 Z2473 108),(R Z6723 u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨(R Z3314 u120 120),Z7367,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z918,(R Z4562 u36 36),Z918,Z918⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5688,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2758,Z6853,Z2758,Z2758⟩,⟨Z3572,(R Z7640 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z172,Z3864,(R Z7773 u104 104),Z172⟩,⟨Z1140,(R (R Z4789 u8 8) u36 36),Z1140,Z1140⟩,⟨(R u74 Z2162 74),(R Z6150 u71 71),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2974 121),(R Z7013 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z507 74),Z4112,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1378 91),Z5072,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2348,(R (R Z6540 u98 98) u104 104),Z2348,Z2348⟩,⟨Z3234,(R (R Z7146 u71 71) u104 104),Z3234,Z3234⟩⟩,⟨⟨Z724,Z4366,Z724,Z724⟩,⟨Z1517,Z5321,Z1517,Z1517⟩,⟨(R u52 Z2555 52),(R Z6747 u71 71),(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3372,(R Z7502 u98 98),Z3372,Z3372⟩⟩,⟨⟨(R u27 Z945 27),Z4604,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1814,Z5845,Z1814,Z1814⟩,⟨(R Z2805 u120 120),Z6882,(R Z2805 u120 120),(R Z2805 u120 120)⟩,⟨Z3619,(R Z7661 u104 104),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R (R Z7695 u94 94) u98 98),(R u65 Z21 65)⟩,⟨Z1016,Z4676,Z1016,Z1016⟩,⟨(R u101 Z1899 101),Z6020,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 (R u52 Z2864 52) 56),Z6927,(R u56 (R u52 Z2864 52) 56),(R u56 (R u52 Z2864 52) 56)⟩⟩,⟨⟨Z247,(R Z3982 u8 8),Z7834,Z247⟩,⟨(R (R Z1200 u71 71) u85 85),(R Z4836 u8 8),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u108 Z2254 108),Z6288,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u108 Z3094 108),(R Z7063 u71 71),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z565,Z4168,Z565,Z565⟩,⟨(R u27 Z1399 27),Z5120,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2401,Z6598,Z2401,Z2401⟩,⟨(R u56 Z3269 56),Z7317,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨(R u16 Z787 16),Z4472,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u91 Z1590 91),Z5431,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2644 u116 116),Z6805,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3446,(R Z7528 u98 98),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3746,(R Z7724 u94 94),(R u1 Z38 1)⟩,⟨(R u21 Z1057 21),(R Z4753 u8 8),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u37 Z1971 37),(R Z6070 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2929 57),Z6976,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z4016 u8 8),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1235,(R (R Z4866 u8 8) u36 36),Z1235,Z1235⟩,⟨(R u108 Z2271 108),Z6474,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3149 121),(R Z7109 u71 71),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4246,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1447,Z5162,Z1447,Z1447⟩,⟨Z2438,Z6662,Z2438,Z2438⟩,⟨Z3293,(R Z7348 u94 94),Z3293,Z3293⟩⟩,⟨⟨Z894,Z4528,Z894,Z894⟩,⟨Z1641,Z5497,Z1641,Z1641⟩,⟨(R u37 Z2708 37),(R Z6837 u94 94),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3522,Z7555,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3830,(R Z7754 u98 98),(R u1 Z101 1)⟩,⟨(R u21 Z1105 21),(R (R Z4774 u8 8) u36 36),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2117,(R Z6116 u71 71),Z2117,Z2117⟩,⟨Z2946,(R Z6996 u98 98),Z2946,Z2946⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4056,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4942 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2311 101),(R Z6514 u94 94),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3195,(R (R (R Z7129 u71 71) u98 98) u104 104),Z3195,Z3195⟩⟩,⟨⟨Z679,Z4306,Z679,Z679⟩,⟨Z1505,Z5216,Z1505,Z1505⟩,⟨(R u57 Z2499 57),Z6729,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3319,(R Z7372 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z924,(R Z4570 u36 36),Z924,Z924⟩,⟨(R Z1737 u38 38),Z5737,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2778 u38 38),(R Z6858 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3579,(R (R Z7644 u98 98) u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z176,Z3874,Z7784,Z176⟩,⟨(R Z1147 u94 94),(R Z4797 u8 8),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R Z2191 u44 44),(R Z6160 u71 71),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u121 Z2978 121),Z7024,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 Z511 74),Z4124,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1382 91),Z5080,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2354 u38 38),(R Z6558 u98 98),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3240,(R (R Z7151 u71 71) u104 104),Z3240,Z3240⟩⟩,⟨⟨(R u16 Z732 16),Z4398,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1521,(R Z5342 u36 36),Z1521,Z1521⟩,⟨Z2585,(R Z6769 u98 98),Z2585,Z2585⟩,⟨Z3378,Z7507,Z3378,Z3378⟩⟩,⟨⟨(R u91 Z970 91),Z4622,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1879 37),Z5872,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u56 Z2811 56),(R (R Z6890 u71 71) u94 94),(R u56 Z2811 56),(R u56 Z2811 56)⟩,⟨Z3635,(R Z7666 u104 104),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,Z7679,(R u1 Z6 1)⟩,⟨(R u91 Z980 91),Z4640,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5982,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2850,(R Z6896 u71 71),Z2850,Z2850⟩⟩,⟨⟨Z185,Z3881,Z7796,Z185⟩,⟨(R u21 Z1160 21),(R (R Z4803 u8 8) u36 36),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u108 Z2198 108),Z6246,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7030,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u27 Z532 27),Z4136,(R u27 Z532 27),(R u27 Z532 27)⟩,⟨(R u91 Z1388 91),Z5086,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2376,(R Z6568 u98 98),Z2376,Z2376⟩,⟨Z3252,(R Z7164 u71 71),Z3252,Z3252⟩⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z4420,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R u27 Z1558 27),(R Z5377 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2593 u98 98) u116 116),Z6776,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3386,(R Z7513 u94 94),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3708,(R Z7703 u94 94),(R u65 Z26 65)⟩,⟨Z1029,Z4690,Z1029,Z1029⟩,⟨(R u101 Z1939 101),(R Z6031 u71 71),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u56 (R u52 Z2870 52) 56),(R Z6949 u98 98),(R u56 (R u52 Z2870 52) 56),(R u56 (R u52 Z2870 52) 56)⟩⟩,⟨⟨Z287,(R Z3994 u8 8),Z7842,Z287⟩,⟨Z1206,(R Z4847 u8 8),Z1206,Z1206⟩,⟨(R u108 Z2259 108),Z6390,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z3112 57),(R (R Z7084 u71 71) u94 94),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z4194,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u91 Z1421 91),Z5136,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2417,(R Z6617 u104 104),Z2417,Z2417⟩,⟨Z3274,Z7334,Z3274,Z3274⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4496,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u91 Z1598 91),Z5443,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2651 52),Z6823,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3472,Z7534,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R (R Z7733 u98 98) u104 104),(R u65 Z62 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z4761 u8 8),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1996 101),Z6081,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2934 121),(R (R Z6982 u94 94) u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R (R Z401 u71 71) u80 80) u104 104),(R Z4026 u8 8),(R (R (R Z401 u71 71) u80 80) u104 104),(R (R (R Z401 u71 71) u80 80) u104 104)⟩,⟨(R Z1249 u120 120),(R Z4882 u8 8),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2276,Z6491,Z2276,Z2276⟩,⟨Z3172,(R Z7116 u71 71),Z3172,Z3172⟩⟩,⟨⟨Z648,Z4270,Z648,Z648⟩,⟨Z1470,Z5175,Z1470,Z1470⟩,⟨Z2449,Z6701,Z2449,Z2449⟩,⟨Z3302,(R (R Z7354 u98 98) u104 104),Z3302,Z3302⟩⟩,⟨⟨Z906,Z4544,Z906,Z906⟩,⟨(R (R Z1656 u80 80) u94 94),Z5601,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u101 Z2729 101),(R Z6843 u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3546,Z7565,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3841,(R Z7761 u98 98),(R u65 Z129 65)⟩,⟨Z1111,(R Z4782 u8 8),Z1111,Z1111⟩,⟨(R (R Z2141 u10 10) u44 44),(R Z6134 u71 71),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u57 Z2951 57),Z7003,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u74 Z491 74),(R Z4084 u36 36),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R Z1331 u10 10),Z5058,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u101 Z2322 101),(R Z6531 u94 94),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3207 u94 94),(R (R Z7136 u71 71) u98 98),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u16 Z687 16),Z4328,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1510,(R Z5270 u36 36),Z1510,Z1510⟩,⟨(R u121 Z2532 121),(R (R Z6738 u71 71) u98 98),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3337,Z7385,Z3337,Z3337⟩⟩,⟨⟨Z930,(R Z4584 u36 36),Z930,Z930⟩,⟨(R Z1789 u36 36),(R Z5769 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2798,Z6871,Z2798,Z2798⟩,⟨Z3602,(R Z7651 u98 98),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3663,Z7686,(R u1 Z11 1)⟩,⟨(R u52 Z999 52),Z4656,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u101 Z1892 101),(R Z5997 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2856 u120 120),Z6918,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z189,Z3887,(R Z7807 u104 104),Z189⟩,⟨Z1181,(R Z4815 u8 8),Z1181,Z1181⟩,⟨Z2207,(R Z6262 u104 104),Z2207,Z2207⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7054 u71 71),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4146,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1392 91),(R Z5092 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2380,Z6580,Z2380,Z2380⟩,⟨Z3260,(R Z7172 u71 71),Z3260,Z3260⟩⟩,⟨⟨(R (R Z775 u71 71) u80 80),(R Z4430 u36 36),(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨(R u27 Z1570 27),Z5398,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2600 52),(R Z6795 u94 94),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3408,(R Z7519 u94 94),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3718,(R (R Z7709 u94 94) u104 104),(R u65 Z30 65)⟩,⟨(R Z1038 u116 116),Z4722,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1958,Z6054,Z1958,Z1958⟩,⟨(R u56 Z2874 56),Z6954,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨Z294,(R Z4000 u8 8),Z294,Z294⟩,⟨(R u56 Z1216 56),(R Z4857 u8 8),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u108 Z2263 108),(R Z6451 u94 94),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3132 121),(R Z7089 u71 71),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4210,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1425 91),(R Z5149 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2430,(R Z6621 u104 104),Z2430,Z2430⟩,⟨Z3280,Z7340,Z3280,Z3280⟩⟩,⟨⟨Z830,Z4512,Z830,Z830⟩,⟨Z1617,(R Z5454 u36 36),Z1617,Z1617⟩,⟨(R u56 (R u52 Z2658 52) 56),Z6828,(R u56 (R u52 Z2658 52) 56),(R u56 (R u52 Z2658 52) 56)⟩,⟨Z3489,(R Z7540 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3811,(R Z7739 u98 98),(R u65 Z67 65)⟩,⟨(R u21 Z1098 21),(R Z4766 u8 8),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u57 Z2074 57),Z6093,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2939 121),(R Z6987 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z4040 u8 8),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R Z1253 u120 120),(R Z4887 u8 8),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u37 Z2285 37),(R Z6498 u94 94),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3180,(R (R (R Z7120 u71 71) u94 94) u104 104),Z3180,Z3180⟩⟩,⟨⟨Z666,Z4284,Z666,Z666⟩,⟨(R Z1496 u94 94),Z5184,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u108 Z2462 108),(R Z6720 u94 94),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨(R Z3311 u120 120),(R Z7360 u98 98),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z911,Z4552,Z911,Z911⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5656,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2740 101),(R Z6848 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3564,(R (R Z7635 u94 94) u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3860,(R Z7768 u98 98),(R Z162 u8 8)⟩,⟨Z1133,(R Z4786 u8 8),Z1133,Z1133⟩,⟨(R u108 Z2155 108),(R (R Z6139 u71 71) u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2955 57),Z7008,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u74 Z501 74),Z4098,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1363 27),Z5066,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2341,(R Z6536 u98 98),Z2341,Z2341⟩,⟨Z3211,(R Z7142 u71 71),Z3211,Z3211⟩⟩,⟨⟨Z706,Z4352,Z706,Z706⟩,⟨Z1514,Z5304,Z1514,Z1514⟩,⟨(R u52 Z2552 52),(R Z6743 u71 71),(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3352,Z7395,Z3352,Z3352⟩⟩,⟨⟨Z934,Z4596,Z934,Z934⟩,⟨Z1801,(R Z5780 u36 36),Z1801,Z1801⟩,⟨(R Z2802 u120 120),Z6876,(R Z2802 u120 120),(R Z2802 u120 120)⟩,⟨Z3615,Z7657,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3670,(R (R Z7691 u94 94) u98 98),(R (R u1 Z18 1) u5 5)⟩,⟨(R u52 Z1005 52),Z4668,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u101 Z1896 101),Z6006,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 Z2861 56),Z6923,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z193,(R Z3978 u8 8),(R Z7815 u104 104),Z193⟩,⟨(R (R Z1197 u71 71) u85 85),(R Z4827 u8 8),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u108 Z2251 108),Z6282,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3052,(R Z7059 u71 71),Z3052,Z3052⟩⟩,⟨⟨(R u91 Z557 91),Z4160,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1396 27),Z5109,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2389,Z6590,Z2389,Z2389⟩,⟨(R u56 Z3266 56),Z7311,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨(R u16 Z781 16),Z4446,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u91 Z1584 91),Z5405,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2639,Z6800,Z2639,Z2639⟩,⟨Z3441,(R (R Z7523 u98 98) u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3742,(R Z7720 u94 94),(R u65 Z34 65)⟩,⟨(R u21 Z1044 21),Z4732,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1962 37),Z6066,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u56 (R u52 Z2878 52) 56),(R Z6971 u94 94),(R u56 (R u52 Z2878 52) 56),(R u56 (R u52 Z2878 52) 56)⟩⟩,⟨⟨Z298,(R Z4008 u8 8),Z298,Z298⟩,⟨Z1230,(R (R Z4862 u8 8) u36 36),Z1230,Z1230⟩,⟨(R u108 Z2267 108),(R Z6462 u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3142 121),(R Z7094 u71 71),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z624,Z4227,Z624,Z624⟩,⟨(R u91 Z1429 91),(R Z5154 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2434,(R Z6626 u104 104),Z2434,Z2434⟩,⟨(R u56 Z3284 56),(R Z7344 u94 94),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨(R u65 Z872 65),Z4522,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u16 Z1622 16),Z5481,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2700,(R Z6833 u94 94),Z2700,Z2700⟩,⟨Z3517,(R Z7545 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3820,(R (R Z7745 u98 98) u104 104),(R u1 Z92 1)⟩,⟨(R u21 Z1102 21),(R Z4771 u8 8),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u121 Z2106 121),Z6100,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2943 121),(R Z6992 u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z429 u10 10),(R Z4048 u8 8),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4895 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2304 101),(R (R Z6504 u94 94) u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3186,(R (R Z7126 u71 71) u94 94),Z3186,Z3186⟩⟩,⟨⟨(R u16 Z673 16),Z4296,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1502,Z5210,Z1502,Z1502⟩,⟨(R (R Z2485 u80 80) u104 104),Z6725,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨(R Z3315 u120 120),Z7368,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z920,(R Z4564 u36 36),Z920,Z920⟩,⟨(R (R Z1733 u36 36) u38 38),Z5691,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u56 Z2764 56),Z6854,(R u56 Z2764 56),(R u56 Z2764 56)⟩,⟨Z3574,(R Z7641 u94 94),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z173,Z3866,(R Z7774 u104 104),Z173⟩,⟨(R (R Z1143 u85 85) u94 94),(R Z4793 u8 8),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨Z2170,(R Z6157 u71 71),Z2170,Z2170⟩,⟨(R u121 Z2975 121),(R Z7014 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z508 74),Z4114,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1379 91),Z5076,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2350 u38 38),(R Z6545 u98 98),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3236,(R (R Z7147 u71 71) u104 104),Z3236,Z3236⟩⟩,⟨⟨(R u16 Z726 16),Z4368,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1518,Z5322,Z1518,Z1518⟩,⟨(R u52 Z2557 52),Z6765,(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3373,Z7503,Z3373,Z3373⟩⟩,⟨⟨(R u27 Z954 27),Z4610,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1817,Z5850,Z1817,Z1817⟩,⟨Z2806,Z6883,Z2806,Z2806⟩,⟨Z3620,(R Z7662 u104 104),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3692,(R (R Z7696 u94 94) u98 98),(R u65 Z22 65)⟩,⟨Z1018,Z4682,Z1018,Z1018⟩,⟨(R u101 Z1901 101),Z6021,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 (R u52 Z2865 52) 56),Z6929,(R u56 (R u52 Z2865 52) 56),(R u56 (R u52 Z2865 52) 56)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z3984 u8 8),Z7835,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1201,(R Z4838 u8 8),Z1201,Z1201⟩,⟨(R u108 Z2255 108),(R Z6358 u94 94),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u108 Z3097 108),(R Z7065 u71 71),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u16 Z570 16),Z4172,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u27 Z1400 27),Z5125,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2404,Z6600,Z2404,Z2404⟩,⟨Z3270,Z7318,Z3270,Z3270⟩⟩,⟨⟨(R u16 Z789 16),(R Z4476 u36 36),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u91 Z1591 91),Z5432,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2645 u116 116),(R Z6818 u94 94),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3447,(R Z7529 u98 98),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3749,(R Z7725 u94 94),(R u1 Z39 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z4755 u8 8),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1972 37),(R Z6071 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2930 121),Z6977,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4018 u8 8),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1238,(R (R Z4867 u8 8) u36 36),Z1238,Z1238⟩,⟨(R u108 Z2272 108),Z6482,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3150 121),(R (R Z7110 u71 71) u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4250,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u21 Z1455 21),Z5165,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u16 Z2439 16),Z6665,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3294,(R Z7350 u94 94),Z3294,Z3294⟩⟩,⟨⟨Z896,Z4530,Z896,Z896⟩,⟨Z1650,Z5571,Z1650,Z1650⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6838 u94 94),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3524,Z7556,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3833,(R Z7756 u98 98),(R u1 Z103 1)⟩,⟨Z1106,(R Z4776 u8 8),Z1106,Z1106⟩,⟨Z2122,(R Z6122 u71 71),Z2122,Z2122⟩,⟨(R u57 Z2947 57),(R Z6998 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4060,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4945,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2313 101),(R Z6522 u94 94),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3196,(R (R Z7131 u71 71) u98 98),Z3196,Z3196⟩⟩,⟨⟨Z680,Z4308,Z680,Z680⟩,⟨Z1506,Z5221,Z1506,Z1506⟩,⟨(R u121 Z2516 121),Z6730,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3321,(R Z7374 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z925,(R Z4572 u36 36),Z925,Z925⟩,⟨Z1765,Z5741,Z1765,Z1765⟩,⟨Z2784,(R Z6860 u104 104),Z2784,Z2784⟩,⟨Z3589,(R Z7646 u98 98),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z177,Z3875,Z7785,Z177⟩,⟨Z1148,(R Z4799 u8 8),Z1148,Z1148⟩,⟨(R Z2193 u44 44),(R Z6162 u71 71),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2979 121),Z7025,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4126,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1383 91),Z5081,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2355 u38 38),(R Z6561 u98 98),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3245,(R Z7158 u71 71),Z3245,Z3245⟩⟩,⟨⟨(R u16 Z733 16),Z4404,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1524,Z5357,Z1524,Z1524⟩,⟨(R (R Z2588 u98 98) u116 116),Z6770,(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3380,Z7509,Z3380,Z3380⟩⟩,⟨⟨(R u91 Z971 91),Z4624,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1880 37),Z5954,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u56 Z2813 56),(R (R Z6891 u71 71) u98 98),(R u56 Z2813 56),(R u56 Z2813 56)⟩,⟨Z3637,Z7673,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3645,Z7680,(R u1 Z7 1)⟩,⟨(R u91 Z982 91),Z4642,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1889 101),(R Z5986 u94 94),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2853 u120 120),(R Z6898 u71 71),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z186,Z3882,(R Z7803 u104 104),Z186⟩,⟨(R u21 Z1162 21),(R Z4806 u8 8),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u108 Z2201 108),(R Z6250 u94 94),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7034,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4140,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1389 91),Z5089,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2377,(R Z6570 u104 104),Z2377,Z2377⟩,⟨Z3257,(R Z7165 u71 71),Z3257,Z3257⟩⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z4424,(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R u27 Z1560 27),(R Z5379 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2594,Z6777,Z2594,Z2594⟩,⟨Z3388,(R (R Z7514 u94 94) u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3710,(R Z7704 u94 94),(R u65 Z27 65)⟩,⟨Z1032,Z4700,Z1032,Z1032⟩,⟨(R u101 Z1940 101),(R Z6032 u71 71),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 (R u52 Z2871 52) 56),Z6950,(R u56 (R u52 Z2871 52) 56),(R u56 (R u52 Z2871 52) 56)⟩⟩,⟨⟨Z288,(R Z3995 u8 8),Z7848,Z288⟩,⟨(R u56 Z1208 56),(R (R Z4849 u8 8) u36 36),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u108 Z2260 108),Z6393,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z3116 57),(R (R Z7085 u71 71) u98 98),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u74 Z605 74),Z4196,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1422 91),Z5141,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2418,(R Z6618 u104 104),Z2418,Z2418⟩,⟨(R u56 Z3275 56),(R Z7335 u104 104),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4504,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1606,(R Z5444 u36 36),Z1606,Z1606⟩,⟨(R u56 (R u52 Z2652 52) 56),Z6824,(R u56 (R u52 Z2652 52) 56),(R u56 (R u52 Z2652 52) 56)⟩,⟨Z3473,Z7536,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3757,(R Z7735 u98 98),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1095,(R Z4762 u8 8),Z1095,Z1095⟩,⟨(R u101 Z1998 101),Z6082,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2935 121),(R Z6983 u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),(R Z4028 u8 8),(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R Z1250 u120 120),(R Z4883 u8 8),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u37 Z2278 37),Z6492,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3173,(R Z7117 u71 71),Z3173,Z3173⟩⟩,⟨⟨Z656,Z4272,Z656,Z656⟩,⟨Z1489,Z5177,Z1489,Z1489⟩,⟨(R u16 Z2450 16),(R Z6713 u71 71),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3303,(R Z7356 u98 98),Z3303,Z3303⟩⟩,⟨⟨Z907,Z4546,Z907,Z907⟩,⟨(R Z1657 u80 80),Z5606,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u101 Z2732 101),(R Z6845 u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3547,Z7566,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R Z7762 u98 98),(R u65 Z130 65)⟩,⟨Z1112,(R Z4783 u8 8),Z1112,Z1112⟩,⟨(R u108 Z2144 108),(R Z6136 u71 71),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2952 57),Z7004,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 Z497 74),Z4090,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u74 Z1347 74),Z5059,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2325,(R Z6532 u94 94),Z2325,Z2325⟩,⟨(R Z3208 u94 94),(R (R Z7137 u71 71) u104 104),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z691,(R Z4332 u36 36),Z691,Z691⟩,⟨Z1511,(R Z5271 u36 36),Z1511,Z1511⟩,⟨Z2537,(R Z6739 u71 71),Z2537,Z2537⟩,⟨Z3339,Z7386,Z3339,Z3339⟩⟩,⟨⟨Z931,(R Z4586 u36 36),Z931,Z931⟩,⟨Z1791,(R Z5771 u36 36),Z1791,Z1791⟩,⟨Z2799,Z6872,Z2799,Z2799⟩,⟨Z3603,(R Z7652 u104 104),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3665,Z7687,(R u1 Z15 1)⟩,⟨Z1001,Z4662,Z1001,Z1001⟩,⟨(R u101 Z1893 101),(R Z5998 u104 104),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2857 u120 120),Z6920,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z190,Z3951,(R Z7809 u104 104),Z190⟩,⟨Z1183,(R Z4823 u8 8),Z1183,Z1183⟩,⟨Z2214,(R Z6264 u104 104),Z2214,Z2214⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7056 u71 71),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4148,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1393 91),Z5100,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2381,Z6582,Z2381,Z2381⟩,⟨Z3263,Z7308,Z3263,Z3263⟩⟩,⟨⟨(R Z776 u71 71),(R Z4432 u36 36),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u27 Z1571 27),Z5400,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2601 52),(R Z6796 u98 98),(R u52 Z2601 52),(R u52 Z2601 52)⟩,⟨Z3432,(R Z7520 u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R (R Z7710 u94 94) u104 104),(R u65 Z31 65)⟩,⟨(R Z1039 u116 116),Z4724,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u37 Z1959 37),(R Z6058 u94 94),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2875 56),Z6956,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z295,(R Z4002 u8 8),Z295,Z295⟩,⟨(R u56 Z1219 56),(R Z4858 u8 8),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u108 Z2264 108),Z6458,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3136 121),(R Z7090 u71 71),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z618,Z4212,Z618,Z618⟩,⟨(R u91 Z1426 91),(R Z5150 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2431,(R Z6622 u104 104),Z2431,Z2431⟩,⟨(R u56 Z3281 56),Z7341,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4514 u36 36),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u16 Z1618 16),Z5457,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u56 (R u52 Z2660 52) 56),(R (R Z6829 u94 94) u98 98),(R u56 (R u52 Z2660 52) 56),(R u56 (R u52 Z2660 52) 56)⟩,⟨Z3491,(R Z7541 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3813,(R Z7740 u98 98),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u21 Z1099 21),(R Z4767 u8 8),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u121 Z2096 121),Z6095,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2940 121),(R Z6989 u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z406,(R Z4042 u8 8),Z406,Z406⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4888 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2291 37),(R (R Z6501 u94 94) u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3181,(R (R Z7122 u71 71) u94 94),Z3181,Z3181⟩⟩,⟨⟨Z669,Z4286,Z669,Z669⟩,⟨(R (R Z1498 u85 85) u94 94),Z5190,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2464,(R Z6721 u98 98),Z2464,Z2464⟩,⟨(R Z3312 u120 120),(R Z7361 u98 98),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z913,(R Z4556 u36 36),Z913,Z913⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5661,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2753,Z6850,Z2753,Z2753⟩,⟨Z3566,(R Z7637 u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3861,(R Z7770 u104 104),(R (R Z163 u8 8) u36 36)⟩,⟨Z1134,(R Z4787 u8 8),Z1134,Z1134⟩,⟨(R u108 (R u74 Z2156 74) 108),(R (R Z6140 u71 71) u104 104),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u57 Z2956 57),(R Z7010 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u74 Z504 74),Z4104,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u27 Z1365 27),Z5067,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2342,(R (R Z6538 u98 98) u104 104),Z2342,Z2342⟩,⟨Z3219,(R Z7143 u71 71),Z3219,Z3219⟩⟩,⟨⟨(R u74 Z715 74),Z4360,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1515,Z5315,Z1515,Z1515⟩,⟨(R u52 Z2553 52),(R Z6745 u71 71),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3353,Z7396,Z3353,Z3353⟩⟩,⟨⟨Z935,Z4598,Z935,Z935⟩,⟨Z1812,Z5841,Z1812,Z1812⟩,⟨(R Z2803 u120 120),Z6877,(R Z2803 u120 120),(R Z2803 u120 120)⟩,⟨Z3616,Z7658,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3689,(R (R Z7692 u94 94) u98 98),(R u65 Z19 65)⟩,⟨(R u52 Z1008 52),Z4670,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u101 Z1897 101),Z6010,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u56 Z2862 56),(R Z6924 u104 104),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z3979 u8 8),(R Z7816 u104 104),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R Z1198 u71 71) u85 85),(R (R Z4828 u8 8) u36 36),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u108 Z2252 108),Z6283,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R Z3075 u44 44),(R (R Z7060 u71 71) u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u91 Z558 91),Z4164,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1397 27),Z5115,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2392,Z6591,Z2392,Z2392⟩,⟨Z3267,(R Z7312 u104 104),Z3267,Z3267⟩⟩,⟨⟨(R u16 Z783 16),Z4448,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u91 Z1585 91),Z5409,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2641 u116 116),Z6801,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3443,(R Z7525 u98 98),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z35,Z3743,(R Z7721 u94 94),Z35⟩,⟨(R u21 Z1046 21),(R Z4751 u8 8),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u37 Z1969 37),Z6068,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2883 56),Z6973,(R u56 Z2883 56),(R u56 Z2883 56)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z4010 u8 8) u36 36),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1232,(R (R Z4863 u8 8) u36 36),Z1232,Z1232⟩,⟨(R u108 Z2268 108),(R Z6463 u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3143 121),(R (R Z7107 u71 71) u94 94),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z628,Z4230,Z628,Z628⟩,⟨(R u91 Z1430 91),(R Z5155 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2435,(R Z6628 u104 104),Z2435,Z2435⟩,⟨Z3287,(R (R Z7345 u94 94) u104 104),Z3287,Z3287⟩⟩,⟨⟨(R Z878 u85 85),Z4524,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u16 Z1626 16),Z5487,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u37 Z2703 37),(R Z6834 u94 94),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3519,Z7552,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3823,(R (R Z7746 u98 98) u104 104),(R u1 Z99 1)⟩,⟨(R u21 Z1103 21),(R Z4772 u8 8),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u121 Z2109 121),(R Z6106 u71 71),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2944 121),(R (R Z6993 u98 98) u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4052,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4901 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2307 101),(R Z6510 u94 94),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3187,(R (R Z7127 u71 71) u94 94),Z3187,Z3187⟩⟩,⟨⟨(R u16 Z674 16),Z4302,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1503,Z5214,Z1503,Z1503⟩,⟨(R u57 Z2490 57),Z6726,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3316 u120 120),Z7369,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z921,(R Z4566 u36 36),Z921,Z921⟩,⟨(R (R Z1734 u36 36) u38 38),Z5735,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u56 Z2766 56),Z6855,(R u56 Z2766 56),(R u56 Z2766 56)⟩,⟨Z3575,(R Z7642 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z174,Z3868,(R Z7775 u104 104),Z174⟩,⟨(R (R Z1145 u85 85) u94 94),(R Z4794 u8 8),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨Z2181,(R Z6158 u71 71),Z2181,Z2181⟩,⟨(R u121 Z2976 121),(R Z7015 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z509 74),Z4116,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1380 91),(R Z5078 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2351 u38 38),(R Z6546 u98 98),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3237,(R (R Z7149 u71 71) u104 104),Z3237,Z3237⟩⟩,⟨⟨(R u16 Z728 16),Z4380,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1519,Z5333,Z1519,Z1519⟩,⟨Z2560,Z6767,Z2560,Z2560⟩,⟨Z3375,(R Z7504 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u91 Z964 91),Z4612,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u108 Z1853 108),Z5851,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u56 Z2808 56),(R Z6887 u71 71),(R u56 Z2808 56),(R u56 Z2808 56)⟩,⟨Z3632,(R Z7664 u104 104),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3694,(R (R Z7697 u94 94) u104 104),(R u65 Z23 65)⟩,⟨Z1021,Z4684,Z1021,Z1021⟩,⟨(R u101 Z1902 101),Z6023,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u56 (R u52 Z2866 52) 56),Z6930,(R u56 (R u52 Z2866 52) 56),(R u56 (R u52 Z2866 52) 56)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z3986 u8 8),Z7836,(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1202,(R (R Z4839 u8 8) u36 36),Z1202,Z1202⟩,⟨(R u108 Z2256 108),Z6366,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R Z3100 u116 116),(R Z7066 u71 71),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u16 Z582 16),Z4178,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u27 Z1401 27),Z5127,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2406,(R Z6606 u104 104),Z2406,Z2406⟩,⟨Z3271,Z7319,Z3271,Z3271⟩⟩,⟨⟨(R u16 Z790 16),Z4488,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u91 Z1592 91),(R Z5433 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2646,(R Z6819 u98 98),Z2646,Z2646⟩,⟨Z3449,(R Z7530 u98 98),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3750,(R Z7726 u94 94),(R u1 Z41 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z4756 u8 8),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1973 37),(R Z6072 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2931 121),Z6979,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z326 u5 5),(R Z4020 u8 8),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1239,(R Z4869 u8 8),Z1239,Z1239⟩,⟨(R u108 Z2273 108),Z6485,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3155,(R Z7112 u71 71),Z3155,Z3155⟩⟩,⟨⟨(R Z643 u5 5),Z4256,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u21 Z1456 21),Z5169,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2443,Z6678,Z2443,Z2443⟩,⟨Z3296,(R Z7351 u94 94),Z3296,Z3296⟩⟩,⟨⟨Z898,Z4532,Z898,Z898⟩,⟨(R (R Z1653 u80 80) u94 94),Z5587,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6839 u98 98),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3525,Z7558,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3835,(R Z7757 u98 98),(R u65 Z116 65)⟩,⟨Z1107,(R Z4777 u8 8),Z1107,Z1107⟩,⟨Z2134,(R (R Z6126 u71 71) u94 94),Z2134,Z2134⟩,⟨(R u57 Z2948 57),(R Z6999 u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z447 65),Z4064,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1307,Z4949,Z1307,Z1307⟩,⟨(R u101 Z2316 101),(R Z6525 u94 94),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3198,(R (R Z7132 u71 71) u98 98),Z3198,Z3198⟩⟩,⟨⟨Z681,Z4310,Z681,Z681⟩,⟨Z1507,Z5241,Z1507,Z1507⟩,⟨(R u121 Z2519 121),(R Z6732 u71 71),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3322,(R Z7375 u104 104),Z3322,Z3322⟩⟩,⟨⟨Z926,(R Z4578 u36 36),Z926,Z926⟩,⟨(R Z1786 u36 36),Z5750,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2786,(R Z6861 u104 104),Z2786,Z2786⟩,⟨Z3591,(R Z7647 u98 98),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z180,Z3876,Z7786,Z180⟩,⟨(R u21 Z1151 21),(R Z4800 u8 8),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z2194 u44 44),(R Z6164 u71 71),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2980 121),Z7026,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4128,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1384 91),Z5082,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2367,(R Z6562 u98 98),Z2367,Z2367⟩,⟨Z3246,(R Z7160 u71 71),Z3246,Z3246⟩⟩,⟨⟨Z739,Z4412,Z739,Z739⟩,⟨Z1525,(R Z5363 u36 36),Z1525,Z1525⟩,⟨(R (R Z2590 u98 98) u116 116),(R Z6771 u104 104),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,⟨Z3382,Z7510,Z3382,Z3382⟩⟩,⟨⟨(R u91 Z973 91),Z4626,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1882 37),Z5956,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u56 Z2815 56),(R Z6892 u71 71),(R u56 Z2815 56),(R u56 Z2815 56)⟩,⟨Z3639,Z7675,Z3639,Z3639⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36398 ok36398)
