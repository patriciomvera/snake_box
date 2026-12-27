import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s25374 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342701) (lf 57349) (lf 57349)) (node (lf 11879653543) (lf 1135009370343440442) (lf 11879653543) (lf 11879653543)) (node (lf 1794253) (lf 1466382) (lf 1794253) (lf 1794253)) (lf 2056437)) (node (node (lf 95118293082253) (lf 878294296783290396) (lf 95118293082253) (lf 95118293082253)) (node (lf 132503030849681) (lf 9150359765465805717532) (lf 132503030849681) (lf 132503030849681)) (node (lf 16711852233) (lf 122054918258696) (lf 16711852233) (lf 16711852233)) (lf 70926889558125)) (node (node (lf 120409073885339) (lf 1116999922052169780) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622825) (lf 9371720700947792756776) (lf 16711622825) (lf 16711622825)) (node (lf 8265145767599913156766) (lf 14764703758) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304358969585)) (node (node (lf 35736342749213) (lf 1135043458626453624) (lf 35736342749213) (lf 35736342749213)) (node (lf 4228341807) (lf 1135039059975962682) (lf 4228341807) (lf 4228341807)) (node (lf 15906726115) (lf 999895880608383024) (lf 15906726115) (lf 15906726115)) (lf 3178801))) (node (node (node (lf 9463472261) (lf 3539321) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416781) (lf 1144030863249358932) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449747535) (lf 1112518860668239898) (lf 7449747535) (lf 7449747535)) (lf 8121131093)) (node (node (lf 96767761850508) (lf 878300893987373086) (lf 96767761850508) (lf 96767761850508)) (node (lf 483379) (lf 8412616103305648078876) (lf 483379) (lf 483379)) (node (lf 6376087579) (lf 6936669403027247153164) (lf 6376087579) (lf 6376087579)) (lf 141304224719069)) (node (node (lf 33537051025421) (lf 1008913531800387648) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738222026781) (lf 6862999537914772619308) (lf 35738222026781) (lf 35738222026781)) (node (lf 12987084341976450695200) (lf 8117414153830718210074) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 9482770506747171700960)) (node (node (lf 88521357598865) (lf 1116978479159509020) (lf 88521357598865) (lf 88521357598865)) (node (lf 1581121) (lf 9150620998433449492552) (lf 1581121) (lf 1581121)) (node (lf 139104127639781) (lf 122060555403356) (lf 139104127639781) (lf 139104127639781)) (lf 3440955))) (node (node (node (lf 9740205152082650513412) (lf 107212853870620) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103915728511117) (lf 139654084034686) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107603027) (lf 14899634270) (lf 6107603027) (lf 6107603027)) (lf 16443547829)) (node (node (lf 10182981059645553180676) (lf 1026927928699289640) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1564857) (lf 1117024659453181980) (lf 1564857) (lf 1564857)) (node (lf 12839366271999406669852) (lf 8191201122429109239820) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70927023726687)) (node (node (lf 121506840682651) (lf 1144024269602144328) (lf 121506840682651) (lf 121506840682651)) (node (lf 95507501207548606221221916) (lf 1080980470344876076) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1053968771944571074) (lf 8191147090228696973344) (lf 1053968771944571074) (lf 1053968771944571074)) (lf 3178765)) (node (node (lf 8265006124671624773784) (lf 837761899331797032) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115557105825) (lf 1117024664285020260) (lf 106115557105825) (lf 106115557105825)) (node (lf 13503516619794991923246) (lf 8781650099156684619868) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3195211))) (node (node (node (lf 110512261243017) (lf 138551552508028) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040583343) (lf 6346436651858344083484) (lf 16040583343) (lf 16040583343)) (node (lf 12618104422856248672278) (lf 76974940848136) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8523849851)) (node (node (lf 88520954929289) (lf 900827139535339566) (lf 88520954929289) (lf 88520954929289)) (node (lf 3825639449) (lf 1080962877219045406) (lf 3825639449) (lf 3825639449)) (node (lf 9298167940976811344028) (lf 792718200033984526) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 2105473)) (node (node (lf 52229017165839) (lf 131956429316192) (lf 52229017165839) (lf 52229017165839)) (node (lf 139101174472877) (lf 1080987067548958766) (lf 139101174472877) (lf 139101174472877)) (node (lf 8121016421) (lf 1153009474127659040) (lf 8121016421) (lf 8121016421)) (lf 3490073)) (node (node (lf 125356406538372) (lf 1135001673762045996) (lf 125356406538372) (lf 125356406538372)) (node (lf 1468220762757857286) (lf 806229005090111500) (lf 1468220762757857286) (lf 1468220762757857286)) (lf 9372022478413690945710) (lf 3195229)))) (node (node (node (node (lf 9518673074317735018500) (lf 3482023) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 12416524425) (lf 1135012668878323776) (lf 12416524425) (lf 12416524425)) (node (lf 1925327) (lf 122057803939854) (lf 1925327) (lf 1925327)) (lf 2056439)) (node (node (lf 918828891648401540) (lf 900827138327379996) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 132504104607917) (lf 7895990175650529263644) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101141145) (lf 1062924286098538504) (lf 15101141145) (lf 15101141145)) (lf 68726792364093)) (node (node (lf 981871590655615122) (lf 900827140340645946) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 94905178124558541550665754) (lf 8486403086197690269736) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9371950412022486253726) (lf 120952453726222) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304358904001)) (node (node (lf 53330676293663) (lf 131951597060120) (lf 53330676293663) (lf 53330676293663)) (node (lf 8523341871) (lf 1080987068756918336) (lf 8523341871) (lf 8523341871)) (node (lf 16846282987) (lf 12617121852) (lf 16846282987) (lf 16846282987)) (lf 3375413))) (node (node (node (lf 1006706695) (lf 3391869) (lf 1006706695) (lf 1006706695)) (node (lf 12685025453) (lf 1144031962760986710) (lf 12685025453) (lf 12685025453)) (node (lf 647183) (lf 135800424103968) (lf 647183) (lf 647183)) (lf 8389566517)) (node (node (lf 221203) (lf 1008913529518686238) (lf 221203) (lf 221203)) (node (lf 1532083) (lf 9298059818845317169180) (lf 1532083) (lf 1532083)) (node (lf 14832853147) (lf 8191048000041778364428) (lf 14832853147) (lf 14832853147)) (lf 141304224522429)) (node (node (lf 4093911069) (lf 1116999922857476160) (lf 4093911069) (lf 4093911069)) (node (lf 68723570860085) (lf 7822257251347178405932) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025212065) (lf 129752707727386) (lf 123710025212065) (lf 123710025212065)) (lf 9482770504547611443392)) (node (node (lf 123708011454623) (lf 774706006990356510) (lf 123708011454623) (lf 123708011454623)) (node (lf 70922862469153) (lf 1080989269122383956) (lf 70922862469153) (lf 70922862469153)) (node (lf 132507057627309) (lf 129757271130206) (lf 132507057627309) (lf 132507057627309)) (lf 3195197))) (node (node (node (lf 92918464454791) (lf 107214061830190) (lf 92918464454791) (lf 92918464454791)) (node (lf 15906349229) (lf 1080949682676662296) (lf 15906349229) (lf 15906349229)) (node (lf 14698602707) (lf 15838666860) (lf 14698602707) (lf 14698602707)) (lf 974951)) (node (node (lf 10268893331) (lf 1135014319756378152) (lf 10268893331) (lf 10268893331)) (node (lf 1564851) (lf 9372062967922403770396) (lf 1564851) (lf 1564851)) (node (lf 139103322218715) (lf 122055186694156) (lf 139103322218715) (lf 139103322218715)) (lf 141304358985967)) (node (node (lf 103914654638221) (lf 1035944475614822484) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557187741) (lf 9150548925446248644652) (lf 106115557187741) (lf 106115557187741)) (node (lf 16443613413) (lf 8191201133424225517600) (lf 16443613413) (lf 16443613413)) (lf 3293453)) (node (node (lf 12148121769) (lf 1008898685172187176) (lf 12148121769) (lf 12148121769)) (node (lf 141300197695649) (lf 1144050660901109880) (lf 141300197695649) (lf 141300197695649)) (lf 140203907735783) (lf 3178833))) (node (node (node (lf 7379454317793297612932) (lf 878297595049787416) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 35737416622125) (lf 8412471988117571960860) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101255893) (lf 1062924286097997832) (lf 15101255893) (lf 15101255893)) (lf 8523833403)) (node (node (lf 10805780617) (lf 131954482987054) (lf 10805780617) (lf 10805780617)) (node (lf 8120705081) (lf 1080973872335487006) (lf 8120705081) (lf 8120705081)) (node (lf 1826911) (lf 792721498568917006) (lf 1826911) (lf 1826911)) (lf 70927023808609)) (node (node (lf 105014166282395) (lf 1035953271707844708) (lf 105014166282395) (lf 105014166282395)) (node (lf 139100905971869) (lf 7896071253637961613364) (lf 139100905971869) (lf 139100905971869)) (node (lf 8121016361) (lf 9445723845626832846880) (lf 8121016361) (lf 8121016361)) (lf 3277083)) (node (node (lf 6912598055) (lf 1026916382216585262) (lf 6912598055) (lf 6912598055)) (node (lf 1646665) (lf 12013633548) (lf 1646665) (lf 1646665)) (lf 141303419347121) (lf 3211615)))) (node (node (node (node (lf 1204359) (lf 3195253) (lf 1204359) (lf 1204359)) (node (lf 12483674284) (lf 1117002668415320136) (lf 12483674284) (lf 12483674284)) (node (lf 1053962173398220994) (lf 846775146571595802) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 2056403)) (node (node (lf 9961593097067773902854) (lf 1026927927893983260) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 132503030800529) (lf 7084360458003596869660) (lf 132503030800529) (lf 132503030800529)) (node (lf 1008923978503880856) (lf 792710503452491788) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 114852565098911132447113276)) (node (node (lf 1286173) (lf 1035935129162006586) (lf 1286173) (lf 1286173)) (node (lf 16845873339) (lf 8486529186987256873000) (lf 16845873339) (lf 16845873339)) (node (lf 53332690051105) (lf 6936696432321592819738) (lf 53332690051105) (lf 53332690051105)) (lf 141304224751809)) (node (node (lf 53330676293657) (lf 774704907478728732) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575583) (lf 1144046259633373248) (lf 12953575583) (lf 12953575583)) (node (lf 1941613) (lf 130854501072956) (lf 1941613) (lf 1941613)) (lf 3522869))) (node (node (node (lf 122887) (lf 3359103) (lf 122887) (lf 122887)) (node (lf 1417357) (lf 1144037460319125600) (lf 1417357) (lf 1417357)) (node (lf 16040845519) (lf 98418102501424) (lf 16040845519) (lf 16040845519)) (lf 16980582645)) (node (node (lf 3556974611) (lf 1116999920575774750) (lf 3556974611) (lf 3556974611)) (node (lf 12685090997) (lf 1080981568782778396) (lf 12685090997) (lf 12685090997)) (node (lf 14698569883) (lf 8117288045344570212364) (lf 14698569883) (lf 14698569883)) (lf 139104127525053)) (node (node (lf 51131384602653) (lf 963880284506996808) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738221977629) (lf 1080969475228434476) (lf 35738221977629) (lf 35738221977629)) (node (lf 17248821469) (lf 999883785980477466) (lf 17248821469) (lf 17248821469)) (lf 3514795)) (node (node (lf 123705863938193) (lf 1008893187614048286) (lf 123705863938193) (lf 123705863938193)) (node (lf 96718788228421268288176160) (lf 1144046260975550548) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 9298240007368016167084) (lf 140753327095916) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3440961))) (node (node (node (lf 110512261111943) (lf 109964250185800) (lf 110512261111943) (lf 110512261111943)) (node (lf 34637904994319) (lf 7379508360984463310872) (lf 34637904994319) (lf 34637904994319)) (node (lf 6241820755) (lf 16577839214) (lf 6241820755) (lf 6241820755)) (lf 2023655)) (node (node (lf 14429642899) (lf 878307491996762156) (lf 14429642899) (lf 14429642899)) (node (lf 1564823) (lf 7084324430306089467934) (lf 1564823) (lf 1564823)) (node (lf 139103322218709) (lf 990868890010124300) (lf 139103322218709) (lf 139103322218709)) (lf 141304358887615)) (node (node (lf 846764701413228684) (lf 1144030866671910996) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 139100906021045) (lf 1117024660526923820) (lf 139100906021045) (lf 139100906021045)) (node (lf 909415) (lf 122056528871456) (lf 909415) (lf 909415)) (lf 3244303)) (node (node (lf 15369314437) (lf 1144006673993547816) (lf 15369314437) (lf 15369314437)) (node (lf 9445602264933595545760) (lf 806229004821676040) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 132507191861423) (lf 3293521))) (node (node (node (lf 122891) (lf 900827138058944536) (lf 122891) (lf 122891)) (node (lf 1369121227842879528) (lf 9297915703657241051164) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16711950551) (lf 720650712538939400) (lf 16711950551) (lf 16711950551)) (lf 16980598971)) (node (node (lf 1269787) (lf 878304193998700596) (lf 1269787) (lf 1269787)) (node (lf 12953526453) (lf 1080989265498505246) (lf 12953526453) (lf 12953526453)) (node (lf 69825364451359) (lf 990879885126008846) (lf 69825364451359) (lf 69825364451359)) (lf 70926889590849)) (node (node (lf 855771900802187414) (lf 1144039662764933220) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 9298023808194401632412) (lf 1135039059573309492) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6778593321) (lf 8191201142220318539824) (lf 6778593321) (lf 6778593321)) (lf 3440927)) (node (node (lf 15503581351) (lf 900822189719748666) (lf 15503581351) (lf 15503581351)) (node (lf 5436416009) (lf 999897532962947084) (lf 5436416009) (lf 5436416009)) (lf 1153054011731837104) (lf 3514795)))) (node (node (node (node (lf 1089541) (lf 3424633) (lf 1089541) (lf 1089541)) (node (lf 15704998062) (lf 1026937272937513044) (lf 15704998062) (lf 15704998062)) (node (lf 129757137707148) (lf 98416626106394) (lf 129757137707148) (lf 129757137707148)) (lf 9224480056518695862450)) (node (node (lf 97316510998665) (lf 1135014318951071772) (lf 97316510998665) (lf 97316510998665)) (node (lf 8855234388183685070992) (lf 9150422815860589019164) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1794139) (lf 990868890009583628) (lf 1794139) (lf 1794139)) (lf 139105067180253)) (node (node (lf 51129505521691) (lf 1144021520219095098) (lf 51129505521691) (lf 51129505521691)) (node (lf 9224227824150620029082) (lf 9150620980841263448104) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 70925010313297) (lf 792718202181648410) (lf 70925010313297) (lf 70925010313297)) (lf 141303956250849)) (node (node (lf 88521357631641) (lf 954848892573876252) (lf 88521357631641) (lf 88521357631641)) (node (lf 17114325179) (lf 8486529204579442917448) (lf 17114325179) (lf 17114325179)) (node (lf 1639370194860933164) (lf 14898937936) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3473719))) (node (node (node (lf 91269532549255) (lf 3506559) (lf 91269532549255) (lf 91269532549255)) (node (lf 15906218125) (lf 131956831551590) (lf 15906218125) (lf 15906218125)) (node (lf 184723389923400) (lf 1466448) (lf 184723389923400) (lf 184723389923400)) (lf 16980549861)) (node (node (lf 5704687641) (lf 878300894658461736) (lf 5704687641) (lf 5704687641)) (node (lf 466967) (lf 1080989265364287516) (lf 466967) (lf 466967)) (node (lf 53332555767837) (lf 8117360102938608271372) (lf 53332555767837) (lf 53332555767837)) (lf 9445872513899808129212)) (node (node (lf 51131384569869) (lf 1035937878545055816) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311901) (lf 1080973873275011116) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214564941984) (lf 9445723842328297963546) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3211529)) (node (node (lf 123708011454617) (lf 1134993977180651550) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197744829) (lf 9372063005305799114848) (lf 141300197744829) (lf 141300197744829)) (node (lf 9298240007367613317292) (lf 1153042459476590672) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3211591))) (node (node (node (lf 110511187370117) (lf 125357412974692) (lf 110511187370117) (lf 110511187370117)) (node (lf 12819243183) (lf 7895918118056491204636) (lf 12819243183) (lf 12819243183)) (node (lf 134155184283858) (lf 140749501890640) (lf 134155184283858) (lf 134155184283858)) (lf 17249018101)) (node (node (lf 7895918115861830975622) (lf 131954482970668) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023575) (lf 1080958479172468766) (lf 2023575) (lf 2023575)) (node (lf 139103053717661) (lf 8781641047976964751372) (lf 139103053717661) (lf 139103053717661)) (lf 9445881521099734106302)) (node (node (lf 990895282853224588) (lf 131955758227542) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 106115557138605) (lf 9372062976718496792620) (lf 106115557138605) (lf 106115557138605)) (node (lf 1108016365720846502) (lf 990879885126402080) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3178773)) (node (node (lf 15369412741) (lf 1008900884195442732) (lf 15369412741) (lf 15369412741)) (node (lf 1728707) (lf 990890333439754248) (lf 1728707) (lf 1728707)) (lf 9372026984762366017710) (lf 3359063))) (node (node (node (lf 1206988890263601156) (lf 131954482806808) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 97318524493969) (lf 7084324429206577840156) (lf 97318524493969) (lf 97318524493969)) (node (lf 16711868569) (lf 103363220307976) (lf 16711868569) (lf 16711868569)) (lf 16846119099)) (node (node (lf 85232590957988797898440714) (lf 963877534721294388) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953526441) (lf 6862963506918730334248) (lf 12953526441) (lf 12953526441)) (node (lf 123710025097375) (lf 1062946276330831886) (lf 123710025097375) (lf 123710025097375)) (lf 141304359002361)) (node (node (lf 999903581619609750) (lf 1144040762276560998) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 4362592315) (lf 9150539925943575281722) (lf 4362592315) (lf 4362592315)) (node (lf 1925227) (lf 129754184122416) (lf 1925227) (lf 1925227)) (lf 3326241)) (node (node (lf 2751782921) (lf 1026922979286351930) (lf 2751782921) (lf 2751782921)) (node (lf 876635) (lf 98417028366350) (lf 876635) (lf 876635)) (lf 958547) (lf 3178861))))) (node (node (node (node (node (lf 155653) (lf 3162479) (lf 155653) (lf 155653)) (node (lf 11342766217) (lf 1144016569598197818) (lf 11342766217) (lf 11342766217)) (node (lf 1925325) (lf 974862) (lf 1925325) (lf 1925325)) (lf 2007267)) (node (node (lf 112711552868493) (lf 878300893853155356) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751766697) (lf 9297933718055750565916) (lf 106114751766697) (lf 106114751766697)) (node (lf 14295834777) (lf 129751499767816) (lf 14295834777) (lf 14295834777)) (lf 70926889492573)) (node (node (lf 102815008776339) (lf 1135014320561684532) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711622809) (lf 7822257249148155150376) (lf 16711622809) (lf 16711622809)) (node (lf 9371954918371161194654) (lf 14898937870) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304358969569)) (node (node (lf 53328528793629) (lf 1144050657881211000) (lf 53328528793629) (lf 53328528793629)) (node (lf 4228341791) (lf 8265042170506912530496) (lf 4228341791) (lf 4228341791)) (node (lf 16846266603) (lf 1062946276331094064) (lf 16846266603) (lf 16846266603)) (lf 3211569))) (node (node (node (lf 1122437) (lf 3187075) (lf 1122437) (lf 1122437)) (node (lf 59927477723149) (lf 1008923973939626070) (lf 59927477723149) (lf 59927477723149)) (node (lf 5436465167) (lf 10737836064) (lf 5436465167) (lf 5436465167)) (lf 8121131061)) (node (node (lf 96767761850504) (lf 878307491057238046) (lf 96767761850504) (lf 96767761850504)) (node (lf 417827) (lf 8486403079600620503068) (lf 417827) (lf 417827)) (node (lf 14967087323) (lf 84671790792716) (lf 14967087323) (lf 14967087323)) (lf 141304224719037)) (node (node (lf 51129237069837) (lf 1026927930309902400) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723839311931) (lf 7084360466799689891884) (lf 68723839311931) (lf 68723839311931)) (node (lf 12987084341976450596896) (lf 10335420442) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 9482770506747171700928)) (node (node (lf 106113677910169) (lf 1134992877669023772) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738221944865) (lf 1117024662405972040) (lf 35738221944865) (lf 35738221944865)) (node (lf 139104396091621) (lf 129757136912476) (lf 139104396091621) (lf 139104396091621)) (lf 3473723))) (node (node (node (lf 9740205152083657170950) (lf 107212988088350) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 130304812916909) (lf 1135043455203901560) (lf 130304812916909) (lf 130304812916909)) (node (lf 14430150867) (lf 16577708126) (lf 14430150867) (lf 14430150867)) (lf 16443416757)) (node (node (lf 2080579607) (lf 1035935127954047016) (lf 2080579607) (lf 2080579607)) (node (lf 1515687) (lf 1135039057962696732) (lf 1515687) (lf 1515687)) (node (lf 12839492374438441861148) (lf 8781496932788888633356) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 115457138711704186634747998)) (node (node (lf 103914386186381) (lf 963886881576763476) (lf 103914386186381) (lf 103914386186381)) (node (lf 95509714830349899919687708) (lf 9150539918246993887276) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 1876069) (lf 8781442900588476366880) (lf 1876069) (lf 1876069)) (lf 3195149)) (node (node (lf 8265006124671624773776) (lf 900812294115098664) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 141300197728433) (lf 1117024664419237990) (lf 141300197728433) (lf 141300197728433)) (node (lf 13503584176538449985582) (lf 9445732885811436437596) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3244363))) (node (node (node (lf 6198790635083801870468) (lf 139651064135806) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1071961176731410598) (lf 6420223628153316507676) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14967038163) (lf 693629111150690312) (lf 14967038163) (lf 14967038163)) (lf 8389615723)) (node (node (lf 10805780631) (lf 954870335063883822) (lf 10805780631) (lf 10805780631)) (node (lf 8120639541) (lf 7084387480700872769566) (lf 8120639541) (lf 8120639541)) (node (lf 9298167940976811278492) (lf 10334978062) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70927023841401)) (node (node (lf 52228882915343) (lf 1117015865977405536) (lf 52228882915343) (lf 52228882915343)) (node (lf 139101174472861) (lf 1135039059170656302) (lf 139101174472861) (lf 139101174472861)) (node (lf 6913040457) (lf 8191345248612301635616) (lf 6913040457) (lf 6913040457)) (lf 3522841)) (node (node (lf 125356406571140) (lf 1144008873016803372) (lf 125356406571140) (lf 125356406571140)) (node (lf 1468229558850879494) (lf 1112473779751305228) (lf 1468229558850879494) (lf 1468229558850879494)) (lf 141303419363565) (lf 3277149)))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 1106053) (lf 1106053)) (node (lf 101716705222793) (lf 963880281084444744) (lf 101716705222793) (lf 101716705222793)) (node (lf 1794243) (lf 129754385448974) (lf 1794243) (lf 1794243)) (lf 2023651)) (node (node (lf 918828892453732493) (lf 954870333855924252) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 132503030833297) (lf 1080959578549895196) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711950489) (lf 1071931485487497224) (lf 16711950489) (lf 16711950489)) (lf 114852675792889672658419804)) (node (node (lf 981886983952629915) (lf 954870335869190202) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11585104750433446281242) (lf 1080973873006575656) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1843297) (lf 129749620490254) (lf 1843297) (lf 1843297)) (lf 141304358772929)) (node (node (lf 35736342732825) (lf 1134990678645768216) (lf 35736342732825) (lf 35736342732825)) (node (lf 8523341855) (lf 9371954901322555981888) (lf 8523341855) (lf 8523341855)) (node (lf 1958123) (lf 120958896275516) (lf 1958123) (lf 1958123)) (lf 3391797))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (node (lf 11879686285) (lf 1026943870007279712) (lf 11879686285) (lf 11879686285)) (node (lf 7449862223) (lf 1112511164489383968) (lf 7449862223) (lf 7449862223)) (lf 7852564565)) (node (node (lf 10403111059) (lf 1026927928028200990) (lf 10403111059) (lf 10403111059)) (node (lf 1466515) (lf 9371846795140289593372) (lf 1466515) (lf 1466515)) (node (lf 14967070931) (lf 9445426597056309575692) (lf 14967070931) (lf 14967070931)) (lf 139104664527069)) (node (node (lf 6241394717) (lf 1135014321366990912) (lf 6241394717) (lf 6241394717)) (node (lf 33539064438813) (lf 1080966176693501996) (lf 33539064438813) (lf 33539064438813)) (node (lf 17248821471) (lf 130852219371546) (lf 17248821471) (lf 17248821471)) (lf 9482761497348356702400)) (node (node (lf 88521223381137) (lf 837756401773658142) (lf 88521223381137) (lf 88521223381137)) (node (lf 96716463925156082222497824) (lf 1080990368634028116) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 139104127590605) (lf 130856782774366) (lf 139104127590605) (lf 139104127590605)) (lf 3350935))) (node (node (node (lf 110510650499207) (lf 107214464483380) (lf 110510650499207) (lf 110510650499207)) (node (lf 15906218125) (lf 1080958478769815576) (lf 15906218125) (lf 15906218125)) (node (lf 14430134419) (lf 16577822828) (lf 14430134419) (lf 14430134419)) (lf 974935)) (node (node (lf 10671562903) (lf 1144021519011135528) (lf 10671562903) (lf 10671562903)) (node (lf 1466535) (lf 6346436652957855711262) (lf 1466535) (lf 1466535)) (node (lf 139103053766869) (lf 129751768203276) (lf 139103053766869) (lf 139103053766869)) (lf 141304358985951)) (node (node (lf 121506840682637) (lf 131955624009812) (lf 121506840682637) (lf 121506840682637)) (node (lf 139101174472891) (lf 9371909854331165917228) (lf 139101174472891) (lf 139101174472891)) (node (lf 134156258156770) (lf 8781496943784004911136) (lf 134156258156770) (lf 134156258156770)) (lf 3326221)) (node (node (lf 11611218053) (lf 131952670801960) (lf 11611218053) (lf 11611218053)) (node (lf 141300197630113) (lf 1144052859924365436) (lf 141300197630113) (lf 141300197630113)) (lf 132507192058031) (lf 3211601))) (node (node (node (lf 7379454317793767399558) (lf 878300893584719896) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 35737416622121) (lf 8486258964412544385052) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711868629) (lf 84671522357256) (lf 16711868629) (lf 16711868629)) (lf 17114833147)) (node (node (lf 12416458905) (lf 1116999921649516590) (lf 12416458905) (lf 12416458905)) (node (lf 3825541145) (lf 1080980469405351966) (lf 3825541145) (lf 3825541145)) (node (lf 69825498701911) (lf 846764694902669326) (lf 69825498701911) (lf 69825498701911)) (lf 70927023808577)) (node (node (lf 122606352326811) (lf 131956697751652) (lf 122606352326811) (lf 122606352326811)) (node (lf 139100905906333) (lf 9371810779537410097204) (lf 139100905906333) (lf 139100905906333)) (node (lf 6912811049) (lf 9445732852826087604256) (lf 6912811049) (lf 6912811049)) (lf 3326235)) (node (node (lf 11745435815) (lf 900818891184865332) (lf 11745435815) (lf 11745435815)) (node (lf 663625) (lf 16577036300) (lf 663625) (lf 663625)) (lf 140753663541484) (lf 3318163)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 15704899756) (lf 1135017066924834888) (lf 15704899756) (lf 15704899756)) (node (lf 15906611405) (lf 1112492472388780058) (lf 15906611405) (lf 15906611405)) (lf 2056371)) (node (node (lf 9961593105863866925062) (lf 1035935127148740636) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 132504104607889) (lf 1080962877084827676) (lf 132504104607889) (lf 132504104607889)) (node (lf 1117015867253227672) (lf 846753699786244108) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 141304224768237)) (node (node (lf 2214830107) (lf 131954483085370) (lf 2214830107) (lf 2214830107)) (node (lf 138001394393243) (lf 1080989266169593896) (lf 138001394393243) (lf 138001394393243)) (node (lf 70925010329681) (lf 87971265249306) (lf 70925010329681) (lf 70925010329681)) (lf 141304224686305)) (node (node (lf 10625756950164884652056) (lf 783712106733486108) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17114341567) (lf 1080980472223924296) (lf 17114341567) (lf 17114341567)) (node (lf 68726792478821) (lf 140750105870396) (lf 68726792478821) (lf 68726792478821)) (lf 3359031))) (node (node (node (lf 188423) (lf 3383707) (lf 188423) (lf 188423)) (node (lf 1941677) (lf 131956697333860) (lf 1941677) (lf 1941677)) (node (lf 15973728463) (lf 1112511165563125808) (lf 15973728463) (lf 15973728463)) (lf 16712114405)) (node (node (lf 3557007385) (lf 1144021518340046878) (lf 3557007385) (lf 3557007385)) (node (lf 16443220149) (lf 9371909845535072895004) (lf 16443220149) (lf 16443220149)) (node (lf 16846119067) (lf 9445453618654073847820) (lf 16846119067) (lf 16846119067)) (lf 9445872513900345131228)) (node (node (lf 4093878285) (lf 1008916274136809483) (lf 4093878285) (lf 4093878285)) (node (lf 68723839311925) (lf 9298023798844391161900) (lf 68723839311925) (lf 68723839311925)) (node (lf 15101304993) (lf 1062934181703188506) (lf 15101304993) (lf 15101304993)) (lf 3547567)) (node (node (lf 123708011454621) (lf 1026907586123563038) (lf 123708011454621) (lf 123708011454621)) (node (lf 96718788228421268019740704) (lf 1117024664016584800) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8855504637150434525356) (lf 140753461313646) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3522881))) (node (node (node (lf 84122371432581) (lf 116561319952468) (lf 84122371432581) (lf 84122371432581)) (node (lf 61026184060943) (lf 7822284261949826400280) (lf 61026184060943) (lf 61026184060943)) (node (lf 1531287651155091538) (lf 120958292295760) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 2023639)) (node (node (lf 10671546503) (lf 900827139401121836) (lf 10671546503) (lf 10671546503)) (node (lf 2023615) (lf 7822194193255813709854) (lf 2023615) (lf 2023615)) (node (lf 123709890928797) (lf 999876089399083020) (lf 123709890928797) (lf 123709890928797)) (lf 141304358756543)) (node (node (lf 990879889489084556) (lf 1008923977362178134) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 103916399599773) (lf 1135039059036438572) (lf 103916399599773) (lf 103916399599773)) (node (lf 843815) (lf 129753110380576) (lf 843815) (lf 843815)) (lf 3260687)) (node (node (lf 12148121733) (lf 837764098355052588) (lf 12148121733) (lf 12148121733)) (node (lf 9445602264933595480224) (lf 1112473779482869768) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 140203773452495) (lf 3342673))) (node (node (node (lf 221195) (lf 954870333587488792) (lf 221195) (lf 221195)) (node (lf 1369129474381430828) (lf 9371702679952213475356) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15101255833) (lf 8781370829800298774536) (lf 15101255833) (lf 15101255833)) (lf 17114816747)) (node (node (lf 32437673631771) (lf 878307492533633076) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416622761) (lf 1117024659587399710) (lf 12416622761) (lf 12416622761)) (node (lf 69825364418591) (lf 1062937480237678606) (lf 69825364418591) (lf 69825364418591)) (lf 70926889394241)) (node (node (lf 999887088878043286) (lf 131956831969382) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 9298010295745849426076) (lf 1080973874214535226) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8120770601) (lf 11811815472) (lf 8120770601) (lf 8120770601)) (lf 3178785)) (node (node (lf 15503515783) (lf 954865385248292922) (lf 15503515783) (lf 15503515783)) (node (lf 1646728) (lf 1112511163147206668) (lf 1646728) (lf 1646728)) (lf 140753663541424) (lf 3539297)))) (node (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 131955623592020) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 135800021450778) (lf 1695823) (lf 1695823)) (lf 2007157)) (node (node (lf 97317584773261) (lf 1144021518205829148) (lf 97317584773261) (lf 97317584773261)) (node (lf 8855301943827497320592) (lf 7379562406379015110684) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6376104027) (lf 999876089398542348) (lf 6376104027) (lf 6376104027)) (lf 139105067180221)) (node (node (lf 1946378253) (lf 900827140743299136) (lf 1946378253) (lf 1946378253)) (node (lf 1548349) (lf 1117024660258488360) (lf 1548349) (lf 1548349)) (node (lf 53332555735073) (lf 8117360110635189665818) (lf 53332555735073) (lf 53332555735073)) (lf 141303956250817)) (node (node (lf 88521357631633) (lf 1008892088102420508) (lf 88521357631633) (lf 88521357631633)) (node (lf 12819226783) (lf 1080989268317077576) (lf 12819226783) (lf 12819226783)) (node (lf 1639378441399517228) (lf 15838576720) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3522871))) (node (node (node (lf 1122313) (lf 3539327) (lf 1122313) (lf 1122313)) (node (lf 12685025453) (lf 1135033559599251558) (lf 12685025453) (lf 12685025453)) (node (lf 184724396580942) (lf 2023504) (lf 184724396580942) (lf 184724396580942)) (lf 16980549845)) (node (node (lf 5704687645) (lf 878307491728326696) (lf 5704687645) (lf 5704687645)) (node (lf 516119) (lf 9150611967044938924060) (lf 516119) (lf 516119)) (node (lf 68725987057693) (lf 8191147079233580695564) (lf 68725987057693) (lf 68725987057693)) (lf 9335178535360133824700)) (node (node (lf 85837127663781805736280076) (lf 131954818703432) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33538661785629) (lf 9298059827641410191404) (lf 33538661785629) (lf 33538661785629)) (node (lf 1859683) (lf 96767761055776) (lf 1859683) (lf 1859683)) (lf 3227913)) (node (node (lf 123708011454609) (lf 1144001176435408926) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691323553) (lf 9372081019704308629600) (lf 106115691323553) (lf 106115691323553)) (node (lf 1957999) (lf 1062971565098647632) (lf 1957999) (lf 1957999)) (lf 3227975))) (node (node (node (lf 92919001391241) (lf 126456924602470) (lf 92919001391241) (lf 92919001391241)) (node (lf 16040468655) (lf 8264852999531353325596) (lf 16040468655) (lf 16040468655)) (node (lf 1761367) (lf 999920075568562268) (lf 1761367) (lf 1761367)) (lf 17249018041)) (node (node (lf 1253401) (lf 1116999921515298860) (lf 1253401) (lf 1253401)) (node (lf 9076653869361316282518) (lf 9150359766565317345310) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103053652125) (lf 9445723834631716569100) (lf 139103053652125) (lf 139103053652125)) (lf 9445881521099733975230)) (node (node (lf 1302559) (lf 1135024766928781398) (lf 1302559) (lf 1302559)) (node (lf 106115557138589) (lf 1080966176827719726) (lf 106115557138589) (lf 106115557138589)) (node (lf 135255434215590) (lf 999887084515360800) (lf 135255434215590) (lf 135255434215590)) (lf 3227925)) (node (node (lf 98967590600836) (lf 1026915282704957484) (lf 98967590600836) (lf 98967590600836)) (node (lf 1859779) (lf 999897532694511624) (lf 1859779) (lf 1859779)) (lf 8855513644349823500462) (lf 3424599))) (node (node (node (lf 1206988891270258698) (lf 1116999920173121560) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 132503030849705) (lf 7822194192156302082076) (lf 132503030849705) (lf 132503030849705)) (node (lf 15101239497) (lf 8191201120230085984264) (lf 15101239497) (lf 15101239497)) (lf 9372081034554964132026)) (node (node (lf 85232590957989897410068490) (lf 1026927929504596020) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526425) (lf 7822194198753371848744) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862815) (lf 12616957966) (lf 140202833862815) (lf 140202833862815)) (lf 141304359002353)) (node (node (lf 999903581552459926) (lf 136355549569144) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592303) (lf 1080987068354265146) (lf 4362592303) (lf 4362592303)) (node (lf 7449976939) (lf 130853695766576) (lf 7449976939) (lf 7449976939)) (lf 3457321)) (node (node (lf 3288670217) (lf 1035930178541109306) (lf 3288670217) (lf 3288670217)) (node (lf 1486246157188972554) (lf 98418102239246) (lf 1486246157188972554) (lf 1486246157188972554)) (lf 1007699) (lf 3195245))))) (node (node (node (node (node (lf 90119) (lf 3285391) (lf 90119) (lf 90119)) (node (lf 97318121824393) (lf 900825488254632000) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695939) (lf 2023438) (lf 1695939) (lf 1695939)) (lf 2007251)) (node (node (lf 774704907479523460) (lf 878304192388087836) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 132503030833321) (lf 9371720694350722990108) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711852185) (lf 130851011411976) (lf 16711852185) (lf 16711852185)) (lf 70926889492541)) (node (node (lf 120409073868947) (lf 1144021519816441908) (lf 120409073868947) (lf 120409073868947)) (node (lf 1531963) (lf 1080966176425066536) (lf 1531963) (lf 1531963)) (node (lf 9371954918371161129118) (lf 15838576654) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304358969537)) (node (node (lf 35736342749209) (lf 1144052856904466556) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523341883) (lf 1080973874617188416) (lf 8523341883) (lf 8523341883)) (node (lf 1941739) (lf 9445723854422925869104) (lf 1941739) (lf 1941739)) (lf 3309873))) (node (node (node (lf 1155205) (lf 3219847) (lf 1155205) (lf 1155205)) (node (lf 1351139265865973805) (lf 1117010364996714582) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 778319) (lf 12013797408) (lf 778319) (lf 778319)) (lf 8389566565)) (node (node (lf 792721505079361672) (lf 900827138461597726) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 417811) (lf 1080973872201269276) (lf 417811) (lf 417811)) (node (lf 14832853203) (lf 693631313797922828) (lf 14832853203) (lf 14832853203)) (lf 141304224653533)) (node (node (lf 51131384569883) (lf 1035935129564659776) (lf 51131384569883) (lf 51131384569883)) (node (lf 33539064504365) (lf 1080962878158569516) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101321437) (lf 120956614574106) (lf 15101321437) (lf 15101321437)) (lf 9482770506747171569856)) (node (node (lf 106113677910161) (lf 1144000076923781148) (lf 106113677910161) (lf 106113677910161)) (node (lf 70922862567473) (lf 1135039060915486792) (lf 70922862567473) (lf 70922862567473)) (node (lf 132507057823917) (lf 130856648556636) (lf 132507057823917) (lf 132507057823917)) (lf 3506491))) (node (node (node (lf 9740205152083657170948) (lf 107213659177000) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 130304007577741) (lf 1144050654458658936) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698586323) (lf 15838576691) (lf 14698586323) (lf 14698586323)) (lf 991351)) (node (node (lf 5838675991) (lf 131954482937896) (lf 5838675991) (lf 5838675991)) (node (lf 1515671) (lf 1144046257217454108) (lf 1515671) (lf 1515671)) (node (lf 12839492372788973043740) (lf 9395896332) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 115457138711704186634747966)) (node (node (lf 121506572230797) (lf 1008922877850550356) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557187765) (lf 9371900847131911159852) (lf 106115557187765) (lf 106115557187765)) (node (lf 1603345246266892386) (lf 103364830920736) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3244301)) (node (node (lf 8265006124671624741008) (lf 954855489643642920) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 141300197728417) (lf 1135039062928752742) (lf 141300197728417) (lf 141300197728417)) (node (lf 13503584176538181550126) (lf 9445795936206219739228) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3260747))) (node (node (node (lf 7379382255801213173892) (lf 878287699444989976) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1450033) (lf 6862945485923151052828) (lf 1450033) (lf 1450033)) (node (lf 14967038103) (lf 720650709317566472) (lf 14967038103) (lf 14967038103)) (lf 8389615675)) (node (node (lf 10268893321) (lf 1008913530592428078) (lf 10268893321) (lf 10268893321)) (node (lf 4362543145) (lf 1080966175753977886) (lf 4362543145) (lf 4362543145)) (node (lf 9298154428528259072156) (lf 84667764260878) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70927023841377)) (node (node (lf 86441664369572614550798358) (lf 1135030264486920288) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 103915996946589) (lf 7084387492795500675124) (lf 103915996946589) (lf 103915996946589)) (node (lf 6913040425) (lf 8707854082677108604960) (lf 6913040425) (lf 6913040425)) (lf 3162395)) (node (node (lf 1368103) (lf 837765197866680366) (lf 1368103) (lf 1368103)) (node (lf 1468229559387750406) (lf 1112477078286237708) (lf 1468229559387750406) (lf 1468229559387750406)) (lf 132507192107185) (lf 3342685)))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 1204357) (lf 1204357)) (node (lf 828759099802173576) (lf 1008916277358231624) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1925315) (lf 1112477079225761818) (lf 1925315) (lf 1925315)) (lf 2023603)) (node (node (lf 918828892453707908) (lf 963877533110681628) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 106114751733905) (lf 9150368772665060474908) (lf 106114751733905) (lf 106114751733905)) (node (lf 16711753881) (lf 8191345235418162102280) (lf 16711753881) (lf 16711753881)) (lf 114852675792889672658419772)) (node (node (lf 981886983818403986) (lf 963877535123947578) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819341499) (lf 9150485872852442087464) (lf 12819341499) (lf 12819341499)) (node (lf 53332690051153) (lf 999920069864292366) (lf 53332690051153) (lf 53332690051153)) (lf 141304224751857)) (node (node (lf 53328528777241) (lf 711654512695427100) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575611) (lf 1117024661869101120) (lf 12953575611) (lf 12953575611)) (node (lf 1925347) (lf 122058407919676) (lf 1925347) (lf 1925347)) (lf 3473717))) (node (node (node (lf 1543626759) (lf 3441021) (lf 1543626759) (lf 1543626759)) (node (lf 15906250925) (lf 1117015862554853472) (lf 15906250925) (lf 15906250925)) (node (lf 6375989263) (lf 1062947929088426016) (lf 6375989263) (lf 6375989263)) (lf 7852564533)) (node (node (lf 14161240211) (lf 1035935127282958366) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 1080980469271134236) (lf 1482805) (lf 1482805)) (node (lf 16846151899) (lf 6936696424625011425292) (lf 16846151899) (lf 16846151899)) (lf 139104664527037)) (node (node (lf 33537319477261) (lf 1144021520621748288) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860061) (lf 9150422824656682041388) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101321377) (lf 140747824168986) (lf 15101321377) (lf 15101321377)) (lf 3162371)) (node (node (lf 106113677893785) (lf 900806796556959774) (lf 106113677893785) (lf 106113677893785)) (node (lf 96718788228421268288241712) (lf 1117024663211278420) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 139104127590573) (lf 140752387571806) (lf 139104127590573) (lf 139104127590573)) (lf 3375425))) (node (node (node (lf 92919001325703) (lf 107214867136570) (lf 92919001325703) (lf 92919001325703)) (node (lf 130304812884109) (lf 1080959578281459736) (lf 130304812884109) (lf 130304812884109)) (node (lf 8043744303020015894674) (lf 15972810803) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2040055)) (node (node (lf 14429659287) (lf 878300894926897196) (lf 14429659287) (lf 14429659287)) (node (lf 1466519) (lf 7822176178857304195102) (lf 1466519) (lf 1466519)) (node (lf 121510733455517) (lf 130851279847436) (lf 121510733455517) (lf 121510733455517)) (lf 141304358985919)) (node (node (lf 121508719763613) (lf 1117009268907638868) (lf 121508719763613) (lf 121508719763613)) (node (lf 103916399665325) (lf 9371954890327439704108) (lf 103916399665325) (lf 103916399665325)) (node (lf 1892455) (lf 10738073632) (lf 1892455) (lf 1892455)) (lf 3162383)) (node (node (lf 15369347241) (lf 1116985076229275688) (lf 15369347241) (lf 15369347241)) (node (lf 7121298999747529801888) (lf 806221308240166920) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 140203907735759) (lf 3244369))) (node (node (node (lf 7379454317793767399556) (lf 878304192119652376) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 35737416605737) (lf 1080956280014962716) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430150809) (lf 8781343808202534502408) (lf 14430150809) (lf 14430150809)) (lf 16980599019)) (node (node (lf 12416393353) (lf 1135014320159031342) (lf 12416393353) (lf 12416393353)) (node (lf 8120639529) (lf 9150539910550412492830) (lf 8120639529) (lf 8120639529)) (node (lf 53332690001951) (lf 10737680398) (lf 53332690001951) (lf 53332690001951)) (lf 70927023611969)) (node (node (lf 122606352326807) (lf 1117018065000661092) (lf 122606352326807) (lf 122606352326807)) (node (lf 9298023808194401697964) (lf 8265042163909842763828) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8121000009) (lf 8781713116566119088160) (lf 8121000009) (lf 8121000009)) (lf 3490077)) (node (node (lf 15503532199) (lf 131953476108340) (lf 15503532199) (lf 15503532199)) (node (lf 5436416009) (lf 98415686582284) (lf 5436416009) (lf 5436416009)) (lf 1153054011731837104) (lf 3375457)))) (node (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (node (lf 128655344124076) (lf 1144024266179592264) (lf 128655344124076) (lf 128655344124076)) (node (lf 14832738445) (lf 12013748250) (lf 14832738445) (lf 14832738445)) (lf 1859795)) (node (node (lf 9961593105864873598986) (lf 131954482839580) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 7084346957107568115856) (lf 7084387479601361141788) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1117015867253129368) (lf 9395355660) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 141304224768221)) (node (node (lf 18143888236557) (lf 1116999922454822970) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325083) (lf 9150611973642008690728) (lf 12819325083) (lf 12819325083)) (node (lf 53332689952801) (lf 8117288053041151606810) (lf 53332689952801) (lf 53332689952801)) (lf 141304224686273)) (node (node (lf 10625756967207516225564) (lf 837755302262030364) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12819325103) (lf 9298113886230101524552) (lf 12819325103) (lf 12819325103)) (node (lf 68726792429613) (lf 8781650081564498575420) (lf 68726792429613) (lf 68726792429613)) (lf 3408183))) (node (node (node (lf 10134560903) (lf 3408255) (lf 10134560903) (lf 10134560903)) (node (lf 12684992653) (lf 1117018061578109028) (lf 12684992653) (lf 12684992653)) (node (lf 1513262256791076936) (lf 12617932860) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16712114389)) (node (node (lf 5704491033) (lf 878296496611885096) (lf 5704491033) (lf 5704491033)) (node (lf 1098981675520925874) (lf 1080987066340999196) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1810525) (lf 6936768482219049484300) (lf 1810525) (lf 1810525)) (lf 9445872513900345131196)) (node (node (lf 6241361933) (lf 1008916280780783688) (lf 6241361933) (lf 6241361933)) (node (lf 35738221912093) (lf 7896107278036934131756) (lf 35738221912093) (lf 35738221912093)) (node (lf 141302345474209) (lf 1153006175592775706) (lf 141302345474209) (lf 141302345474209)) (lf 3383707)) (node (node (lf 106113677861009) (lf 131951999713310) (lf 106113677861009) (lf 106113677861009)) (node (lf 96718788228420168508112928) (lf 1135039062526099552) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 9298240007368015970476) (lf 999920069864292432) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3547567))) (node (node (node (lf 110510650499205) (lf 117660831580246) (lf 110510650499205) (lf 110510650499205)) (node (lf 11142328850567662002214) (lf 1080973871932833816) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14832804051) (lf 122057803939920) (lf 14832804051) (lf 14832804051)) (lf 2039929)) (node (node (lf 14429708439) (lf 1026927928967725100) (lf 14429708439) (lf 14429708439)) (node (lf 1368215) (lf 7895981169550786134046) (lf 1368215) (lf 1368215)) (node (lf 139103322218701) (lf 8191345237617185357836) (lf 139103322218701) (lf 139103322218701)) (lf 140203773386943)) (node (node (lf 990895282853224602) (lf 1026938375871692886) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 139100906021037) (lf 1144046258291195948) (lf 139100906021037) (lf 139100906021037)) (node (lf 131407143526567) (lf 130852622024736) (lf 131407143526567) (lf 131407143526567)) (lf 3293455)) (node (node (lf 15369412781) (lf 900814493138354220) (lf 15369412781) (lf 15369412781)) (node (lf 9445602264933327044768) (lf 12013600776) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 140203773452463) (lf 3375445))) (node (node (node (lf 1155085) (lf 1026927927625547800) (lf 1155085) (lf 1155085)) (node (lf 1369129474381414440) (lf 6641602571436743295004) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16711868617) (lf 96766150443016) (lf 16711868617) (lf 16711868617)) (lf 17114816731)) (node (node (lf 85231410240267290920763402) (lf 900827139937992756) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416622745) (lf 1135039058096914462) (lf 12416622745) (lf 12416622745)) (node (lf 105785658228184424664186958) (lf 1071944679626637326) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70926620958785)) (node (node (lf 8191210140627843104918) (lf 1117019164512288870) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9298023808193998979228) (lf 8412670162993851039802) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1621361843396968520) (lf 120958090969136) (lf 1621361843396968520) (lf 1621361843396968520)) (lf 3211553)) (node (node (lf 1035923583082487942) (lf 963872584503050298) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 745551) (lf 1062947927746248716) (lf 745551) (lf 745551)) (lf 140753663525040) (lf 3539301)))) (node (node (node (node (lf 73733) (lf 3473785) (lf 73733) (lf 73733)) (node (lf 33538393350157) (lf 1117009265485086804) (lf 33538393350157) (lf 33538393350157)) (node (lf 663631) (lf 990890334647713818) (lf 663631) (lf 663631)) (lf 8389599349)) (node (node (lf 97317584773257) (lf 878296495940796446) (lf 97317584773257) (lf 97317584773257)) (node (lf 8855301943827363070096) (lf 7822284264148849655836) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 8255152219) (lf 5903651734897633214476) (lf 8255152219) (lf 8255152219)) (lf 139105067049149)) (node (node (lf 4093878299) (lf 954870336271843392) (lf 4093878299) (lf 4093878299)) (node (lf 35738222026805) (lf 1135039058768003112) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010313249) (lf 8707655920994969059354) (lf 70925010313249) (lf 70925010313249)) (lf 141303956119745)) (node (node (lf 106113677910173) (lf 1026906486611935260) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114325167) (lf 9150611991234194735176) (lf 17114325167) (lf 17114325167)) (node (lf 1639378441399468076) (lf 15972810832) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3359035))) (node (node (node (lf 9740061028098481635332) (lf 3309953) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11879686285) (lf 136355549151352) (lf 11879686285) (lf 11879686285)) (node (lf 184724396580936) (lf 14764703795) (lf 184724396580936) (lf 184724396580936)) (lf 16980549813)) (node (node (lf 10182836931263069306884) (lf 900827139132686376) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 93696104730989123072213014) (lf 1080990364875931676) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725718556701) (lf 103363488743436) (lf 68725718556701) (lf 68725718556701)) (lf 9445872510601273245884)) (node (node (lf 88521223397517) (lf 1117002671837872200) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723570810925) (lf 9371846803936382615596) (lf 68723570810925) (lf 68723570810925)) (node (lf 6913040483) (lf 792721500716531744) (lf 6913040483) (lf 6913040483)) (lf 3260681)) (node (node (lf 7084274890716363292816) (lf 774711504548495400) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 141300197744801) (lf 1080990369707769956) (lf 141300197744801) (lf 141300197744801)) (node (lf 69826438291503) (lf 1153043558988234832) (lf 69826438291503) (lf 69826438291503)) (lf 3293511))) (node (node (node (lf 110511187435657) (lf 16107724944) (lf 110511187435657) (lf 110511187435657)) (node (lf 131403519221927) (lf 1080950782456741916) (lf 131403519221927) (lf 131403519221927)) (node (lf 6376054867) (lf 1112511168515915868) (lf 6376054867) (lf 6376054867)) (lf 1153058410315284664)) (node (node (lf 2214797321) (lf 878300895061114926) (lf 2214797321) (lf 2214797321)) (node (lf 4362543157) (lf 9371720695450234617886) (lf 4362543157) (lf 4362543157)) (node (lf 9298167940976811344076) (lf 8707863078881247084556) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 9445881518900173848766)) (node (node (lf 18144022454287) (lf 1026943873429831776) (lf 18144022454287) (lf 18144022454287)) (node (lf 139101174472885) (lf 1080969475362652206) (lf 139101174472885) (lf 139101174472885)) (node (lf 135255904018598) (lf 1062937480238071840) (lf 135255904018598) (lf 135255904018598)) (lf 3277077)) (node (node (lf 125356406571176) (lf 131952939237420) (lf 125356406571176) (lf 125356406571176)) (node (lf 6912925769) (lf 98415686041612) (lf 6912925769) (lf 6912925769)) (lf 9372026984762365821102) (lf 3490135))) (node (node (node (lf 9887652997285959254020) (lf 1135014318682636312) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 106114751783057) (lf 8264916049926136627228) (lf 106114751783057) (lf 106114751783057)) (node (lf 16711950549) (lf 9127460872) (lf 16711950549) (lf 16711950549)) (lf 2072701)) (node (node (lf 102815008792731) (lf 1035935128759353396) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711688377) (lf 1080958479843557416) (lf 16711688377) (lf 16711688377)) (node (lf 140202699579551) (lf 999902477677985806) (lf 140202699579551) (lf 140202699579551)) (lf 141304359002337)) (node (node (lf 1318945) (lf 138554572824700) (lf 1318945) (lf 1318945)) (node (lf 4362592287) (lf 1080990366889197626) (lf 4362592287) (lf 4362592287)) (node (lf 7315742819) (lf 140749300564016) (lf 7315742819) (lf 7315742819)) (lf 3391789)) (node (node (lf 3825541129) (lf 131953878761530) (lf 3825541129) (lf 3825541129)) (node (lf 1695949) (lf 135801497583630) (lf 1695949) (lf 1695949)) (lf 111830139851395718072385586) (lf 3260781))))) (node (node (node (node (node (lf 155655) (lf 3309935) (lf 155655) (lf 155655)) (node (lf 11879653513) (lf 131954281414720) (lf 11879653513) (lf 11879653513)) (node (lf 1794255) (lf 12013142030) (lf 1794255) (lf 1794255)) (lf 2007219)) (node (node (lf 918820095555379332) (lf 878307490923020316) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 106114751766673) (lf 7379481341585722294300) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711950537) (lf 140746616209416) (lf 16711950537) (lf 16711950537)) (lf 70926889361469)) (node (node (lf 837756402579759250) (lf 878307492936286266) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11585104751533025091634) (lf 8412616109902717845544) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9371954918370892693662) (lf 17180917774) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304358904033)) (node (node (lf 53328528793625) (lf 900803498022076440) (lf 53328528793625) (lf 53328528793625)) (node (lf 4228243487) (lf 9298059838636526469184) (lf 4228243487) (lf 4228243487)) (node (lf 16040943843) (lf 8707863098672456384560) (lf 16040943843) (lf 16040943843)) (lf 3326257))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (node (lf 1450157) (lf 1135024763506229334) (lf 1450157) (lf 1450157)) (node (lf 909391) (lf 98417028759584) (lf 909391) (lf 909391)) (lf 8389566549)) (node (node (lf 1204243) (lf 954870333990141982) (lf 1204243) (lf 1204243)) (node (lf 1482931) (lf 9150485866255372320796) (lf 1482931) (lf 1482931)) (node (lf 16846135515) (lf 8117261023746805940236) (lf 16846135515) (lf 16846135515)) (lf 141304224653501)) (node (node (lf 2214830093) (lf 131954483134528) (lf 2214830093) (lf 2214830093)) (node (lf 33539064504349) (lf 7084387488397454164012) (lf 33539064504349) (lf 33539064504349)) (node (lf 141302345490653) (lf 122056126218266) (lf 141302345490653) (lf 141302345490653)) (lf 9482770506746634698944)) (node (node (lf 123705863954577) (lf 756691608480841758) (lf 123705863954577) (lf 123705863954577)) (node (lf 70922862567457) (lf 1144046260170244168) (lf 70922862567457) (lf 70922862567457)) (node (lf 139104396091565) (lf 140752253354076) (lf 139104396091565) (lf 139104396091565)) (lf 3522875))) (node (node (node (lf 84122371432583) (lf 107213927612460) (lf 84122371432583) (lf 84122371432583)) (node (lf 12684992653) (lf 7084252369413516525592) (lf 12684992653) (lf 12684992653)) (node (lf 14295916691) (lf 15839158380) (lf 14295916691) (lf 14295916691)) (lf 1040503)) (node (node (lf 5838725143) (lf 1116999921246863400) (lf 5838725143) (lf 5838725143)) (node (lf 2023609) (lf 9298275991627431346204) (lf 2023609) (lf 2023609)) (node (lf 12839492374438441811996) (lf 120955675049996) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 115457138711704186634616894)) (node (node (lf 121508719730843) (lf 1026937276360065108) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557187757) (lf 8265105209906579554348) (lf 106115557187757) (lf 106115557187757)) (node (lf 15906676963) (lf 8117414157129253093408) (lf 15906676963) (lf 15906676963)) (lf 3260685)) (node (node (lf 8265006124671490523280) (lf 963862688898400296) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115288670369) (lf 1135043461646352504) (lf 106115288670369) (lf 106115288670369)) (lf 140203907735787) (lf 3342667))) (node (node (node (lf 7379454313395251101828) (lf 878294296514854936) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26941189365801) (lf 7379454319987958022172) (lf 26941189365801) (lf 26941189365801)) (node (lf 1108007568553951382) (lf 9126920200) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8523833435)) (node (node (lf 101715631349897) (lf 1035935128356700206) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543129) (lf 1080969474288910366) (lf 4362543129) (lf 4362543129)) (node (lf 9298167940976408625308) (lf 1062934181702746126) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70927023841345)) (node (node (lf 88521357615255) (lf 1144037463741677664) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100905971885) (lf 7822284277342989189172) (lf 139100905971885) (lf 139100905971885)) (node (lf 8121016393) (lf 8781641058972081029152) (lf 8121016393) (lf 8121016393)) (lf 3195163)) (node (node (lf 3154452519) (lf 900815592649981998) (lf 3154452519) (lf 3154452519)) (node (lf 1468229559387799558) (lf 1112485874379390988) (lf 1468229559387799558) (lf 1468229559387799558)) (lf 141303419363505) (lf 3162463)))) (node (node (node (node (lf 1597573) (lf 3539315) (lf 1597573) (lf 1597573)) (node (lf 12550791341) (lf 131954818285640) (lf 12550791341) (lf 12550791341)) (node (lf 1925339) (lf 1112485875318915098) (lf 1925339) (lf 1925339)) (lf 2056419)) (node (node (lf 9961448981879698046982) (lf 1008913529384468508) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 132504104607913) (lf 6862999529118679597084) (lf 132504104607913) (lf 132504104607913)) (node (lf 1117015867253227720) (lf 8781641045777941495816) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 114852675792889672658288700)) (node (node (lf 981886983952621714) (lf 1008913531397734458) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12685107355) (lf 1080980470076440616) (lf 12685107355) (lf 12685107355)) (node (lf 70925010329693) (lf 1062970465587003406) (lf 70925010329693) (lf 70925010329693)) (lf 141304224751841)) (node (node (lf 53330676293661) (lf 756690508969213980) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575599) (lf 1135039060378615872) (lf 12953575599) (lf 12953575599)) (node (lf 2056427) (lf 129754989428796) (lf 2056427) (lf 2056427)) (lf 3506485))) (node (node (node (lf 2617368583) (lf 3539325) (lf 2617368583) (lf 2617368583)) (node (lf 1548461) (lf 1135030261064368224) (lf 1548461) (lf 1548461)) (node (lf 7449731087) (lf 12013928496) (lf 7449731087) (lf 7449731087)) (lf 112434676557187076642734132)) (node (node (lf 945853788618670227) (lf 131954482855966) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11363716799950966136882) (lf 8265105201110486532124) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14967070875) (lf 87970325725196) (lf 14967070875) (lf 14967070875)) (lf 139104664395965)) (node (node (lf 51129505521677) (lf 954873085252239432) (lf 51129505521677) (lf 51129505521677)) (node (lf 35738221977645) (lf 9371783753541599313964) (lf 35738221977645) (lf 35738221977645)) (node (lf 141302345490593) (lf 990876586591518746) (lf 141302345490593) (lf 141302345490593)) (lf 3318163)) (node (node (lf 106113677893777) (lf 963857191340261406) (lf 106113677893777) (lf 106113677893777)) (node (lf 96718788228421268288241696) (lf 1135039061720793172) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9298240007368016167116) (lf 130857722298476) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3408193))) (node (node (node (lf 110511187370119) (lf 107215269789760) (lf 110511187370119) (lf 110511187370119)) (node (lf 1433647) (lf 7084360455804573614104) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 15973376110) (lf 1744981) (lf 1744981)) (lf 2089207)) (node (node (lf 10671546515) (lf 878304193461829676) (lf 10671546515) (lf 10671546515)) (node (lf 1564839) (lf 1080956280149180446) (lf 1564839) (lf 1564839)) (node (lf 139103053766813) (lf 140746884644876) (lf 139103053766813) (lf 139103053766813)) (lf 141304358887647)) (node (node (lf 121508719730829) (lf 1135023667417153620) (lf 121508719730829) (lf 121508719730829)) (node (lf 103916399665309) (lf 1080990365949673516) (lf 103916399665309) (lf 103916399665309)) (node (lf 843875) (lf 120957017227296) (lf 843875) (lf 843875)) (lf 3211535)) (node (node (lf 15369412777) (lf 1134999474738790440) (lf 15369412777) (lf 15369412777)) (node (lf 9445602264933595545776) (lf 98415417606152) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 140203907735727) (lf 3260753))) (node (node (node (lf 106507) (lf 878307490654584856) (lf 106507) (lf 106507)) (node (lf 11215908654132681343016) (lf 9150341751067296202780) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15101255881) (lf 87970057289736) (lf 15101255881) (lf 15101255881)) (lf 16980599003)) (node (node (lf 828750302635278472) (lf 1144021519413788718) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8120639513) (lf 1080987066475216926) (lf 8120639513) (lf 8120639513)) (node (lf 69825498701855) (lf 87966299193358) (lf 69825498701855) (lf 69825498701855)) (lf 70926889590881)) (node (node (lf 122608365609119) (lf 1135032463510175844) (lf 122608365609119) (lf 122608365609119)) (node (lf 9298023808194401697948) (lf 1080973873811882036) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8120999977) (lf 103365904662576) (lf 8120999977) (lf 8120999977)) (lf 3408159)) (node (node (lf 11745419399) (lf 1135006071808557108) (lf 11745419399) (lf 11745419399)) (node (lf 598025) (lf 1112510063635562508) (lf 598025) (lf 598025)) (lf 132507124990128) (lf 3490145)))) (node (node (node (node (lf 106662426886276) (lf 3408249) (lf 106662426886276) (lf 106662426886276)) (node (lf 15704998060) (lf 1008922874427998292) (lf 15704998060) (lf 15704998060)) (node (lf 15906480269) (lf 16577151002) (lf 15906480269) (lf 15906480269)) (lf 1859763)) (node (node (lf 88520417976457) (lf 1116999920441557020) (lf 88520417976457) (lf 88520417976457)) (node (lf 8855301943827497320616) (lf 1080966175619760156) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1117015867118911640) (lf 76971182768140) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 141304224768189)) (node (node (lf 33537319477275) (lf 1135014320964337722) (lf 33537319477275) (lf 33537319477275)) (node (lf 16845856923) (lf 1080990365681238056) (lf 16845856923) (lf 16845856923)) (node (lf 70925010329633) (lf 96767358402586) (lf 70925010329633) (lf 70925010329633)) (lf 141304224555201)) (node (node (lf 10625756967207516209176) (lf 900805697045331996) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12819325087) (lf 1080987069293789256) (lf 12819325087) (lf 12819325087)) (node (lf 1639378441399517284) (lf 14764703824) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3424567))) (node (node (node (lf 11208302727) (lf 3441023) (lf 11208302727) (lf 11208302727)) (node (lf 15906349229) (lf 1135032460087623780) (lf 15906349229) (lf 15906349229)) (node (lf 1513262256791076936) (lf 16577429564) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16712114357)) (node (node (lf 5704458245) (lf 878297596123529256) (lf 5704458245) (lf 5704458245)) (node (lf 516153) (lf 9371954881531346681884) (lf 516153) (lf 516153)) (node (lf 68725987057749) (lf 96766418878476) (lf 68725987057749) (lf 68725987057749)) (lf 9445872513900345000124)) (node (node (lf 6241624093) (lf 1026930679290298440) (lf 6241624093) (lf 6241624093)) (node (lf 68723839311917) (lf 8265042159511796252716) (lf 68723839311917) (lf 68723839311917)) (node (lf 17248821409) (lf 8707854079378573721626) (lf 17248821409) (lf 17248821409)) (lf 3178761)) (node (node (lf 123705863905425) (lf 1116979578671136798) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691421873) (lf 1144046261780856928) (lf 106115691421873) (lf 106115691421873)) (node (lf 9298226494919463764140) (lf 1062970465587003472) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3162439))) (node (node (node (lf 92919001325701) (lf 123158389719136) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879702695) (lf 1135039057694261272) (lf 11879702695) (lf 11879702695)) (node (lf 16443482325) (lf 135804584968272) (lf 16443482325) (lf 16443482325)) (lf 13872528070710259515448)) (node (node (lf 14429642887) (lf 1035935128222482476) (lf 14429642887) (lf 14429642887)) (node (lf 2023591) (lf 8264916051025648255006) (lf 2023591) (lf 2023591)) (node (lf 139103322218653) (lf 8707854071681992327180) (lf 139103322218653) (lf 139103322218653)) (lf 9445881521099734106334)) (node (node (lf 990895282651873420) (lf 1035945575126450262) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139100906021021) (lf 9298276000423524368428) (lf 139100906021021) (lf 139100906021021)) (node (lf 135255904018658) (lf 140748226822176) (lf 135255904018658) (lf 135255904018658)) (lf 3326223)) (node (node (lf 15369347205) (lf 954857688666898476) (lf 15369347205) (lf 15369347205)) (node (lf 9445602263833815416992) (lf 98415418146824) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 9372026984762366017742) (lf 3490133))) (node (node (node (lf 1206980094170578948) (lf 1035935126880305176) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 106114751783081) (lf 6862963500321660567580) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430052505) (lf 792708306576998408) (lf 14430052505) (lf 14430052505)) (lf 17114816699)) (node (node (lf 85232590831888008332066826) (lf 954870335466537012) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622837) (lf 1144046257351671838) (lf 16711622837) (lf 16711622837)) (node (lf 105785658228184424664121374) (lf 11811553294) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 14167680482238421270592)) (node (node (lf 999903581619609754) (lf 1135033563021803622) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1564735) (lf 1080980471284400186) (lf 1564735) (lf 1564735)) (node (lf 1621361843396739112) (lf 122057602613296) (lf 1621361843396739112) (lf 1621361843396739112)) (lf 3277089)) (node (node (lf 1384489) (lf 1008908580776837178) (lf 1384489) (lf 1384489)) (node (lf 647179) (lf 135800021008398) (lf 647179) (lf 647179)) (lf 1007733) (lf 3309929)))) (node (node (node (node (lf 106501) (lf 3506553) (lf 106501) (lf 106501)) (node (lf 59927477755949) (lf 1135023663994601556) (lf 59927477755949) (lf 59927477755949)) (node (lf 6376005711) (lf 1112511164086730778) (lf 6376005711) (lf 6376005711)) (lf 8121131109)) (node (node (lf 96766755176584) (lf 878297595452440606) (lf 96766755176584) (lf 96766755176584)) (node (lf 434227) (lf 1080969474154692636) (lf 434227) (lf 434227)) (node (lf 6241869851) (lf 6493947545257412608012) (lf 6241869851) (lf 6241869851)) (lf 141304224719085)) (node (node (lf 6241361947) (lf 963877535526600768) (lf 6241361947) (lf 6241361947)) (node (lf 35738222026797) (lf 1144046258022760488) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010214945) (lf 103364428267546) (lf 70925010214945) (lf 70925010214945)) (lf 141303419248833)) (node (node (lf 123705863954589) (lf 131951865495580) (lf 123705863954589) (lf 123705863954589)) (node (lf 17114325151) (lf 1080990367828721736) (lf 17114325151) (lf 17114325151)) (node (lf 132507057873125) (lf 17180917840) (lf 132507057873125) (lf 132507057873125)) (lf 3391803))) (node (node (node (lf 9740205143286557491204) (lf 107212585435160) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15906250925) (lf 138554572406908) (lf 15906250925) (lf 15906250925)) (node (lf 5839167571) (lf 14765416540) (lf 5839167571) (lf 5839167571)) (lf 16443547861)) (node (node (lf 10182981059645284696068) (lf 954870334661230632) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 1515699) (lf 9150620974244193681436) (lf 1515699) (lf 1515699)) (node (lf 12839492374438441861204) (lf 8117414146134136815628) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 2089087)) (node (node (lf 103914654638235) (lf 1135017070347386952) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723570745373) (lf 7896161321232462676012) (lf 68723570745373) (lf 68723570745373)) (node (lf 15504023779) (lf 8117360113933724549152) (lf 15504023779) (lf 15504023779)) (lf 3326217)) (node (node (lf 8264866511433774596240) (lf 783718703803252776) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115557171377) (lf 9150621013826612281444) (lf 106115557171377) (lf 106115557171377)) (node (lf 13503584176538450182222) (lf 1153052355081388112) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3162443))) (node (node (node (lf 110512261177481) (lf 136352529252472) (lf 110512261177481) (lf 110512261177481)) (node (lf 16040452263) (lf 9371657643955939688476) (lf 16040452263) (lf 16040452263)) (node (lf 6376054807) (lf 1153057309192093790) (lf 6376054807) (lf 6376054807)) (lf 2056315)) (node (node (lf 10330428900450345598984) (lf 878307492130979886) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3825639465) (lf 7084360459103108497438) (lf 3825639465) (lf 3825639465)) (node (lf 8265136760400524181660) (lf 9445795892225754628108) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 9408965512754617893054)) (node (node (lf 52229017165851) (lf 1035951072684589152) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557073053) (lf 1080980470479093806) (lf 106115557073053) (lf 106115557073053)) (node (lf 1108016365720846502) (lf 1071944679627030560) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3424537)) (node (node (lf 125355869667460) (lf 1116987275252531244) (lf 125355869667460) (lf 125355869667460)) (node (lf 1468229559387799624) (lf 135799081385996) (lf 1468229559387799624) (lf 1468229559387799624)) (lf 9372026984762097385646) (lf 3178845))) (node (node (node (lf 95117487743109) (lf 878288799225069596) (lf 95117487743109) (lf 95117487743109)) (node (lf 132504104607919) (lf 1080958479038251036) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101239449) (lf 120955406614536) (lf 15101239449) (lf 15101239449)) (lf 70926889607277)) (node (node (lf 102814874558611) (lf 131954483036212) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416524441) (lf 9297933724652820332584) (lf 12416524441) (lf 12416524441)) (node (lf 9371954918371161194702) (lf 655374) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304359002305)) (node (node (lf 18144022470681) (lf 139654084452478) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523358271) (lf 1117024661466447930) (lf 8523358271) (lf 8523358271)) (node (lf 16040960235) (lf 990888681219424304) (lf 16040960235) (lf 16040960235)) (lf 3457327)) (node (node (lf 10920724719606218145800) (lf 1116994971833925690) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1679555) (lf 103366105989134) (lf 1679555) (lf 1679555)) (lf 2023669) (lf 3309933))))))
set_option maxRecDepth 524288 in
private def p25374 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a32796c70d1c813cae1198e0c8ecb01bc3b24f29844e084a793c22703bd3bf62538efc9e4b008c00b48078fd6201a791c22703b93c2604e83e91e113c861e38f109e3f19c410b4f1d80e21ce43a7803f01223c6e06d815b037d3c4601a8f109e3310540a5822b01153c5e011820703bd3c5604e8f089e2715441f14f0580de3c12785c0971e153c4601b82da9d2f026c20a8e969e1f10c425185290a013c3674085ea9e1710540a58021010d3c26074820700d53c1600d8f048e7f1eac39f4f059e0a01b2783c1410d793c163e5874300ed3c0e1f5843880db0fb421c406b80d6002c0364f018c721ad2740c58b1d013bfe34484c2901b0af42fe880d0f293bf625286188f370af43da879a96672a0c0d78b329d831c9c76087288ecf20943b34e298b1a08623f0ce290fc134466888cad1942046465f4d119a2204540978d209a23351c0918d109df71ce43a1c8250e853be61ec84109def362c3418d929bdb006c6f64ef5843237461548dd09de7248449686e912513bc62e78e9a9ddf1a242cd4dfb803607ec03c8dfb04e93bb66fd827286330aa41cb8318993b327409681170262329a64eceed0272049464e4eed9962048468a4eeb85520c62774c3a304e53b9e1278e9a9dcb093c75e4ee38462085a770c58b04293b7e099813719a11e1e3d587869dbb070c0df82fb079d37b60fd8dec9db702044da47fb8852107467f40458ff620943e54043808a0004021475b90261d6a3edc81b0fb53b662c686189d4f1b3c7534e65894639923bcc7ab0ef116262c485870c313b5e1d181949dab0c1410c4ed382d63a62768c01508213b3e18282169d9b12bc0854e858a5e3a12765c6d50a093b26301860f0d753b1e33882189d8b1b3c2ee4ec390fe06944434ec18c621aea402c02510093afe1ed86189d7b162c75dc23104251ea641287a89d730bec1e64eb78a1e130a75ac2f9079d3ace006810c9d63103c10c4ea9804a3aa2757c4af021d394611882108e971eac3a543f787ee0fd47284805846202323bbc8050eed3ab641287e09d57162c2084ea98462076a753c52b0a093a9625186cf0a4e1412751c58b04253a8631d86b49d3f04c42614e9d87e210f274dc58b04313a6625781089d2f052c0434e95803601e2749c7850fa13a46329864f0a113a3e329864f09fd3a3616586170ab13a2e0a681c68ecb01e43a088230eca046c7284e8980360102743c30f02151da640287689d0b1b3c28246978d2e1a8c30c4e83845e077a740c25b042539fe73b80789cfb08ec14a4ddb8d12088c09c859b1bb601ea73dc3bd07920b6a73cc2ab002d39de6ed859a9bff006c0fd8dfe9ceb1cac2e787248f0b1fac3c24e73801a39c620b808c9beb104c6fa4e6f80de007c09380768fff146c21e45cd803e01f46ed85988a0f1fac3ff45038a0e101c28145c78b9a171c2084e1d8c9e0e6470e46db8c9e1b6a736c3550ce21ad2735c301041939a615382f50569399e01f874d8e9a208c39b4e658a52138a3e3c7c707f5398e21b8e618e961eac3e9483187260f3a39dc8130e75202640488309cbf1d3c72ec8250ff5396e1c9870907a90c2615080f3061139661508308906720cc4184e578f5e0eb232ec64d0602197272ac4a102c603da729c1af07a5394605480f69c9f1eec40987509c9b1f9c41187c88f671ecc3da882e8f3b20cc3ce41ed83da156a725c64d0cb9392607480649c33193470c4e4781d20702722c4550c31390e31c85a30d65390632683011c3138fe17c8393051e0f3a3ecc8090fb11e4609b8ca68e671ccc3c84e3d8c9e19ac36b4e3b823e344a71cc2a706ba0bc431e82b49c3f194470f4809906620523bdc8090ef538de2d386b89c6b1ec440cc81b103138ce31c86b69c63037c398881e9c5f19ac35a481d8ef6202440e4177854e0bc415a417382e60b440bb4e2d851617d2715c11f193938a641287749c4f18f435b4e258e661eca711c53f0a95386e70d80de8ebf206c3af4e218c9a18cc70f82c30cb9202e326863705ee197239ac735101617f270fc53f0ab51ebe3d7878b90561e2a70ec6770db51e4e39a8793057915760f885cb0ab9386e3af881b0f613866318865c8ec3036416d47318e621d8270bc2a90c9e19dc30c4e159af21a0c6ba43818702384e332830785420c1a708c8330fb1383e33586d89c1b1614109475d900a1d7235ec4a902111ae635e86010d7137a631d86ba87af0dec1d982bd1bd21eb21e9c3d705820f4a705cb8d178e1b9c5e44e098c7e152a3fbc2ff04191cbe39787f69c0f092c20b80250111381616783ce9c0708f4044477f90121dfa064c2ff055603246e94e0183da15726ffc0791bfb09c46fdc743104a1e0a6f6c3ef1bd937e612d85da9bef1d1c3f1c8050fc537d62c284109be712ac30c4df184a6024a6f7c4af082101e603780789bdb00ac020409380e2024a6f5c2fb07a92036415880c8f6f208c3db4de990661e4a6f3c031012537561cf866b1ba937963a08de390461d326f0c0e105b5377e41187649bbb1d9c412874e9bb71ffc3f5874885730ae415d83ae9bb312dc313868e8fdf1fc43f74dd7887e11826eac64f09f61bf436d4dd38ca207b416d4dd1873219dc18c4dcf86fa06241d9455f83e2157a6e6cbc30aca2c6a6e5c467019a125a6e4c081035605626e3c2dd063a0eb20e5c1cb002d) (q (ReplayFast.packedGroup 6 0x39a218cc0fd063113d627a8b0d1612158458344f589ea15bc2b48b9889eb2e842b28b9c886b107c21a8e4d09e941561be90538de20ba432b90519c6a0eba827c42308724084049504d8afe16d2825c66b0db53ade24d8eb69ea701c40b184a11ea60242824c4a3208f10c42085045a03e1f3439d902aa087108421c5041902240fe8108de6a07b143421a5039805640e4789503b8a66050426e8dd1080e178281cc7b70f92204281bc227081e12a42538213042e09647755035873e1b7a819c5790cfa16d2813c13d204d40c63cb87f90b35380e0128e02a05f050425484dea05b149c7c0502b803a3f327dfc45508ae3efa814c73f086d409e0b581be9f0310c47c050259eee1cda811c3cb053940863ab87d2a03f146c21b47bf9e2615ec3df473f8e7e1f4a7d0c02b00363e8280ec7bb0f99406e7308076a033011440950178fa210e280ace6100f1404e24f87989f9f007401588131f9e1f32808cde30f01403e6f19004a01b0044034500b895e05e2804c0991ea1401e3388eea9f3b105c7ce4ff783ee0a62256c4ad1fed1e6e3cd88208b27164c3cc5005806210a404847bf8f761efa801c25301293fc60108ff09be310bc6f84ffd8b0e14947fe500184a6379c3a887bb1e253dbe0108f6e9fff00847014ffd89c6137c31d866d0c313f9e0548fe69ff719dc1cc86d8848b026412280889fc305842888fe09ff300ac00e83ef1f9a1cdc3db8f129fef163c2084ff5803a00a47e687390e6e1d9c6f183f69fe708ac0464ff18132380a7f7c4130b6516662bd8598893b127472c4fed81da039416d4feb8e8639ba05ec0a703c20ab405e4fe9917a15bc49e45fd8f4e17f27f3c15f094203da7f2c53109b93e860938fa11f993dd624f815d1eea03da7f1c77f04a93f867ee81931fbf1ddc3a94fdd885a3f721fbc15d07ee02427eec16101213e367c68e6e9fb7118c2264fd9806210a40ae81151faf02446f280769fab15fc6f74fd3805200fa7e8c58b1bdd3f3e39d8fcd81ba00fa7e5c213042e07ac1ca82629f93008404b80869e9b105c1258f4c8ebb1d743a3476582c61d927e3c42d02c602527e2c533037d3f0e29a84e2969f15445a74fc18e9e1d0c03c4fbf8b06160430c4fb188263ec27dec0a902361fc27ddc1db03be152415a43c781d214cc0e383bb078e3c447994fb987c6093c2a685da9f6f3bf430c858308213ed62b68a6e9f6704d403b4fb18b6616dc35285f29f5f12cc18b810c9f3f10b47cf4fad9f0e024a727c3e31c9e379a7d5c23303bd3ea625384a91dd53e9e2c2822d042503ae07581c69f47104c2a485471f453e9677e8df49df312c430c46ab8d561a6477e8ef90c313e8e77e84e309be1a647224fa19df601da7cfc16301213e7611c80889f3737946f34f998e8601f27cbc74f0e8601ea7cac3990cee1b7a789c4271e253d2e2178f4a9f2703a40314f9185e60ad27c7c49f01f13e363a08f8b9bc63cac6f0c24f1bcd039e0738de09f131d2c03b4f87849e3caa7c2c3951dd53e0e3dc874300ed3d460128f509f031b3c27f43fb87f61da47bfc0a9023e03da7bec67906313dee16d8f79819e034c00b4f779bc602427bac7690ea602427b9c41510093dc60748537037d3d5601080971ea93dbe11880889edb08ac7404def886237ba7b5c0931ed31d543c282709ecf084c12780930e9e1d9c7678f369ecb3b8c109824f060a024c6ee80f89ec7036c0e283a104e93d8620a8f5f829620127aec0a901ed3d6e074806a9eb300947aa4f579e22018a7aac23101093d4e3cc874e9ea308ac0424f4f804a02127a6c02501193d2e0148df09e931784281854d1e8f116c1f34f4589361f1a7a1c24f1e513d063d3883a9e7f166c1fc84c29e7b12bc4074f3b8d9e1c9a79cc49f0f2d3cde24f80a901f13cd640387bc9e67008c10380629e430eec7904f31803601da797c4a10ec93c1601480909d97088474a4ea58052024a746c74f1d0b1d0c72ac01f00f1375e03c80010125372e55a84ed1561371e1298de6907b058c3f8882b800e02422e1c57b04a6170a414c20504160b6a412c0290e82378c04945cd80de1732411c6531b951d9600f8764903710747824813883a3c0a408c41d00d9203e2188e84900710c476547f180e63952230c64b08c11fae3258dd68caf191432b46c78c8e1b1a361c6470d851b1632386c486170a8418540fb80e603ea07ac07301e903e603980f881ef01cc07b409580e20252157c29f055d023e038808e812301c404847b586f2371a03bc06f00ed01ee037807a80fb01bc03e47ab88623a923d3c7b50f4d1d8e3da87628f2b206c3ca476b8f561daa3abc7ab0ead18be412862e8f3320943cc47dd8fe21f723ebc7f10fad1db63f8876c8fcf20ac414479f90561e7a3bec82b0ef91f163f5883c8f77204c3dd479790461e5a004c82300111f0e41188028f83208c3f3462f902218ba2fec80f0bf90fee3e283fa8f7f1f0c1fd47998f820fea3cbc7bf07f50af63cc82bc8f2b1e5c15e472d8f2a0af2004c72d0011379e21480711bcd07b632881ec9c1f193c707455d8ca2157271fc7091c7d38063288e008daf193c36b46df8c9e1b7a36cc64f0db111361ec844c8dbb193c36e40af855602ba15ac2a70569156e328855a8abf19442af45578ca2155a2acc6510ab115061ed854088cf194c233460d8c1a) (ReplayFast.packedGroup 6 0x19342494051992e3a6c12d80550296103c10b8051039a075c10d8261049e102c26784cd02221294251826f035e027c73a85d50cb6102c5cd8f1107d2005c0538ae10ff63e6c03d47fb80f61fec3a187cb087233fa570c4a9094632545b9907715c232925b9ccd315c300c482745d5859a39e4233804b092109be2078055192e085c74d805103ae342c0e281cd04c2133425284a30792152c30b853f19ce3d5c137454181a2005a137c3f310461252028cc971d36096c02a814d081e085c10d84cf04de09840288b730a8217542e58727035e06741f984a909462b845074b73849e052c0a684a909463bf4166817b0952128c04f81c507422dcc617457797c22fc45728bdc80a3325c74d8055029a133c13780510997008c0f0426f82ee0ad417b8e7480a308240fb840b081e12a402a814d0296008c64b82170436133474d826104b6097c12784cf0222128c02886170a820b6c788854d0baa172c26580170e4e195406883a109220fa42bb826f181d15de00f807d0e921cbc2bb4051894a128c2058efd059a39e423380510921325e203840f0952129c02a814d0296133c26684a509460aa418c8dd11dd6415c39382d105a60b0413081c50bce3bf415a85e1013e14fc2338c9709211d1e3b4874700f9342e25484a3081641e47bc817a81a700a4047407f88ae3bf202ac4a309520154207840b1a16138435486a11efa41d483c817b01a6033c74d825b002e085c249871100fe071a83dc4eb0fd535de41987ec80ff01fc6bb507987363a6a685c0550952128c685817b07360e5c74d4d0b80aa342c0e3840b01a6033c00b8dcb0046027c80bc2271d01372e20088049aef008c04f4d1d8f96204a685c45700aa12a4251840b078a0ef483a817b01a6033c00b81a500460fcc24a871b141e164e1f583ef18f9015602a84e108ae164a64fcd9902c633fa64dc42308710f9664d83e4992f008c02f81e08b27015420085931923178c119904c98671ccc4174c218ad22af25bec56916f9306e3ce8826981f327c64880a91b952f7e20e843895c30fac6c48d231b322b8467f4bd3881e101c549c6510c9e175a2c9c1c1078a0f2c1de83c9081e101c2c98ce715261c242f0824f038212a42539057074206fc2008d0b17a62f7c5fbc805013d2fce014804097cf103c10b4bdf88023f2425484a30932103c5fb8bdf1dfa3c442a082170046073403483e91a3a09cc6bb87830f0236243a18de317fa379c64b4bdf97ce09cc3c187810e86378c72a8bdf1f8e2fca5fec12100f52f9e6198bfd0eca2f9a5fbc40f0436085a5e9c4a90946103c2008bd31dfa150410b88050436027c7888023039a01a41f48d1d1aee348a5e9cc0f182630845e9821f1f9209cc5f18e850f052f4e5e98bf72082306a776c029209d342e0df84a5094610042058805059a027c0118e7908ce012c24a4a938382164c67380550952129c1e290570946126420787210c9e342c10b821b1dc62a4c2a08efd188230045f4876518292dce5b98c1495270704673840f080e176c127821b03aa070425484a7078a415c1e583a1094612541f48d1d1aee36245498d2296e702a47768cbd192a2dcc6644eed9dda395268eccf71a2e02a46e5811b1a39372e65d8b73196935de13987fb0f0a405a68ecd7720ee33da685cce70e42193c25484a7078a415c25284a3081e102c23382cd01ae034477e82170a82075c00b4ce7881e101c382871b0bad164e02a84e1038212a425383c520ae3a6c265846b03820e841e283c9079612a4253905700aa103c74d82170436164c12f855a95cb02a483b45939d36132c2e5824f09c212a429f8481056a164c6738ae51a161d543c2827307d6360a685c3eb1bce342a673cd1d15e2339a5b9c11d20ed2bc613990111bcd2b860b18ae095cb2dcc55280f315d1164e25484a3081e2b942c98cff19f604741f58aa495cb347c5708d271dc6372c0998ca28b272a4c2c94ae195ea2b841948ae48b2701c425184991b12108c6c68fc702c61d3c57a859315e12a4e08e8ac315260ca454b50779f8e1fc66ee87f0899717542e5872080ab070425484a7078a415c1e583a1037e103c20384cb0e221bfc38a85d70bba093c02a84929937326c58d85711781326e2b9856d16252e6e788806887cb2c2c5cd856f174509be13787810f0a378c3e88de71026325a06cc00d0016036202ac54d094a128c207840b08b6119c06b80d1042e005c411821b003201fc02a83e907ca326c3c090771bce10a43a887bb07bd41de1398c909937378c3db8de707be109464d43e5a0ee1edc6f183e51bce00ac63350778e8201e283ac6530952128c06a817b1efa0b241cd8e291df941ce2bd84210f2d3dde0148f770e8141c60ad8500a0df20ac07b44e780620f8a270c4e10802139a7fac1131fe941b618a83170db1091601082449cef39dc03e43e180620f827bfc49f1efd41ae2c28216a0d3100c833c30f042d3ece00f8fb2a0cb00ac1f05063861e0432122c417048916e640581da8b6316c420185b88abf172c2af476381be148c3b187f28cdf030c0c380de8cdb19b43378410a0c306840bc505f87121b1282ec4150296137a82dc58b1e511bf633586fd0d6541663348e58a0af0e347754e4d8c4e12f43474ba18cc21b125cec6fb073a173c7074b998dce2c361bf83ae96130df41d74b0786d2))) (q (ReplayFast.packedGroup 6 0x1054701477d8c6e39a2267c1f91b3629e4665809b1a0a108c3be8da3099e3c2c74b814b0512320c00c81c7038600a406d815b170f409401f477d9b3607e453c8ccb210a026c5068d050846146421c8db10f920f2c6f18b870052024c127877c95373c646d14a7983f2366c8428a791a0a108c21c87cb0f921f343a18de30e762a6c5c3cf5b19052a6e211802900363cc4048803f02223c6a53ccd9b052602746828c83084600a400d84390f961f243e687431bc61cec7988091007e04440ad80db0381089604c83ab190507f62998da283f334146cd82251996142c21e87cb0e8607e464181fd013a42420fec1f9190642140fe802714f107f66cd8423210a270c0fc8c8300d6142c6cd843d0f921edc0fe42258a16366c21e87c90f6e07e4641908500420264033806b1386009c682842303fb0f8c2b4848b142107e62858d9b210a34142118029087a1f2c3e487cd0e86378c39d8093049e07e408881fd1e62332c1d582250efb08f414a43ab805240aa0fecd9b1a0a00a4211850b087a1f246f18093049e1c7c82d85ea83f334140148d9b0846142c21e87c91bc602443e6873b2126030c06d815b01260e1c84282651892311454d8d53044a270c0de81f903fa0f2c15e85eb0efe16ec12a42259aa634140148d9b0846142c21e87c91bc602443e6873b2126030c04983870f961d0c1328c49188a026c1498ccb003601e4744807703f207f439687930efa1eb41128335075508961278265044a416c19f85eb0e262e1a54dc18502fe2a6c1498996a12700a400e803ea12339bc6a9508f9996354c846cfeb0f950c0e1818e18a117002c0ef4f2780463c9a844ca2d0ae6272229fc53f0aad42166cd9085040e320a843c0f70f95421668281f7003a0fc439fc423005210e4020c73f00813a2e1f884390e7e3a221fac74f01ef1d0c7d9408f87823a2a003c15d032a1dd43b987671bc6025404783f5000e03da0b3c0ab02ce04227b2c2311ec9420e11a8149010941fe83f90818436084a83fc07b0272075c6c74ea788623a9a83ec20303b537de6fb807aa0f3081c04e829ca0eb09242c29066a0e315242a38618a077143420f843aa053108420f8daa9f8f1a242bd8e769f730d8435c4f9b884210ea54ec4b306262a721f0c42907c13e661ca826e9f1320dc3634f7d8062378c3db8fb901253c9620b824d01153b461d182749d6b127c08c80f69ccf04c4288849b1dfd0f863db8de300620f84048845b20e1398e11080789c53130c7c487e48fd7031c3f546c38cc21b0a6e5c2e30cad2fde00f8bf69a17016c17f8c9119cf0b541064c9180b6315617f80ee983320f43a04c09884634125fbc07717b710745f84b73851a3ad25b3c12110792d96814803e949f208c2474a4784fa084a4f3c9e7148e02d45274b279cc601da527c0b316cd291e5278a4694a7003435e4a4f949e02ec5294b239b1e04a46a942fb85f60f42590c27904212b864d0899d0ade263a54eced1021929e6011806694eb0a1c1e949e988520f824f3ca47152202e454e4747884610da2aac1631e09133e20a814b0115133635886af0a95124e310865688f3134431d86b2867713ec1cf86dc865710540a7808c864f102c0118037002d066619a833b06562d92068c0d101f229d418e8a7881f3034419083271645038e11f904c81c302a400f874701f1034653b8b2106622c9a02ac14d06e1014607186a90d421334068819900a2103c20380e10dfe1c545e985d70bba3bf42aa853f00aa1fdc1f983e481c3014407186a908f2133424984cf094a12a40e180e1013d11e625484a31efa41e423c40e181c2011c0578ce6899b12a4207840704b6179c265ce9b1ba2177224cc46707e6123a249c0e3099e372a23cc0cb02f5038e0cc840f01c60f1473a81d7845e084a071c4011922066425484a716e62b8474d825f00a2075c24980d101d2038c24187f71cf6182c7048e9b0b2611e2249c4cd0332014425384a909c22dcc0d681d79cea3a6a068c6070552103c10b861701a20aa474d825b059601440eb80e90fed075e20782a9042e086c74d824f054e014406d84a909461264771822f0996078400c81d707ae30e20ebc49313ce36246038c5518322fb409081d693cf26fc5ee8c0900f2107c5f849bf88461d960148e670125124e5e68bdb179e1d945e8447989ea172c1f243d787e22f520ccc64d0cb2014418184a9081e101c071848d08f212142498efd099a0ad42bb8e291ba21774386805101d2133425484a71c523bac167840f080e37442ee85e70fee10040be86e109c206ac0cc81ad207614fc4df8593135a270c50289eb14160b940f3826b053e192c06383d6937f279c4df857113d115de12f826105b513360a686a909c1124e20782a9042e014407484850946038c25482c91d3605ec12d824f0802124c270871117ee070a249c21b0952128c088814b0aee01ec3a08de31bce3002068c2330a95015612f826101cd014602884a9094e01540a684cf099a181c2ff86590926125c5b98e9b04be39d473d80d701a20fcc673c40b1e49325e3e48438981f34146d48d29107b377c6f1842d10792fc63a187cb08712dce6e890570e492b861e585e70e551fee05c8a1a8bab178c82640a78632415c0e24051881e01542668c97014e0144137c233042d075e7e390770e9e000c7cc40a78ca6) (q (ReplayFast.packedGroup 6 0x1eca7bac2231f8d3d4e2168f5287ef044c1fb4f3982323dd270dc0731e71375e2118dd68333061470d40f9833203e2070c11b01c1415630e9054a0730fc481c4ddb80de376a5fec22317f9014629a8050a0c30e6c830430d846e0c32311c2e30c4541f6011907c9e070dfc78144e78852139a418c3851061419e1179066a0b30e1482c4fdb89563f6a79ec16b1e793cde08f8f369eb710547ad426f8b0a09ba583c63d160d42be20485b4a15b377407d422588260892855c4a90282138a854c1691d0d429e1c78262a13f1ac484f50a58b0a16d23e0c7c109ed3e3e320854a9d0b0a941508f8e9a3b3a1468e509b8e86426a851c2211ca942862018ebaa13f12a40a384e4a13b05ac257813f02110c362c2830d042940063f2874b1f653e6601890009e8f16147cc8f2a8a0315347a38500a1371f2c64d50999e56093c81250978aa228e278ec0291e3942562648410a07b107c81e4fef8b0a3fba849c0291fb91a3e39a88270d1d3afe1ec8ebe9fcf044c7f34ff7849e3fda848c01b1bda3bec7314797893610943cb47bf87de1efa847c51508794236211901ea10b10b4048507f87d63c4a82dc3ef1e253d0621885568bbf0e1433483071e821b122ecc5df08121762829c09b1c0d1ece33087b3173140fe332868e9a23046c08f8cd6993b3274688503b89da1faa815c6431cd13ff617784929efb03540bd4e1b81860b9c70d8b088f671ecc34646238c460aba7bbc11b1a5d372e3118dca9ee30e7436e4f038dce398633086c6992f3ddc79840078232001a625c7e7102d303e0f28794981318748294b238a52070244ec6a909c520c633486c681c71794071402f97be398403d402d805a00bc3ca43d187220f42293c2f705690d062148f7c844b1ac42da411790ae005a07ac2fd0e0a20c2069c6330cb902c62b68a2c804f009c665902b01621d0472a40b19b36009c6658d05181240ac1128de3020601ec6eb824f0b16084c1178c9680db204c1f087c8804f34146cd8c09004e08940368c83188e312c78584151aa602c4254814501a6056c0b086bd1b5200540568ffd1bdd034e6cd8c09004e01b46418f0b1aa63414815822501a635e407a8d8f07463b9478140f59b363024013841500da320c01080b1028a1ffa058c06d1906366c6048027004202c47b48d8e816302c40368c831b3630240138f0b1aa63414694815d082a40ac11280d31af2045c2c580f5209236a460785150ee63b5a07ac87f1086020444e40b180da320c6cd8c09004e3c2c6a98d051a52057420a902b044a034c6bc81730862128c2938f03049e162c7558e9b060a0e5c1098171006208d416280cb0122363c1e6886f16461d3c3b387a9068202c407a4f03812a40441394527894610541d483a31b62363c3548527029e138a081c7431a39009e6cd8da3044a009c6658d051e0640943e5824f0e86162c83f40279b46034c01385f51a5240fc6a9806d1906025c8158d9b01a635e46238c4b1e061f2c3e887670f0a14dc0748103038a056c7bf4103812e00841d083c9077a09d40fb8f56804f368c81f8d5300da320c04b80d3027a009c7b885f4804f01b46418225207e354c682813d1f920ffc0108d9b02b605ac6d4903b0f92378c04a8091049e009c00b81031d3540fe6cd902b14f21f2c3a1812f207e332a097c12f00f540fe1128d9b14f234143e48de31dca379a815cd0504360894815824f1d450ac601182b10412076a815cd9b204b40fc4094fff84e20b941394fcd9b1e08746654f69846a0caa7adc14f15353c6e0a2808c80db34140368ccb1b36034c6bc8e8b884600a40fd8e8a9e331abc30c4e878952051c7434c978266363a624cf4b04a63da2622cde3192d1556216855480db34140698d7900da3d2c6d780291b36108c772809280db34146f187c91b36108c0364a9b804a1ffa53cc51b0875294e20685e08fff091c046425d87da40aa020c02b07da0104408422581a617ba0fcc09d1eb506f610d8e5481a7034c1f58d9a81cf00c478940d39b36302421c80d301ce320c3e6873b1aa60eac68240e781ce332c04c81bd1b4610547ff41bd81ce332c0698d531b361ffc3e487b71a0a108c7b68daf0aa2139a069c0d301ce332c6cd809b037a04f40a58d2903f2368a0fec403042d07e6701840317be1f2c3b38f3703870c1477141bd81ce332c04d8f5081a7039c66581f91b36421408881bd02b607f412081c30032008464180d31aa6341421180291e0a1d347e640d3822209040e180211906056c04d83c1052a2f7c12787c91bc6034c68241fd9b1e2c8c09b809b1535070e042809b17be08946a941bd822206f46c78b23026e04746d18d2914a63a5a0dec1110482070c6a983c10379070e0888113025634a46d186bd082a003404641bd813606f424481c281cf366c682842308721f2c3e487cd0e86378c39d8e6f1aa6039c641801b1e6200a40888091007e056c06d81331b1e0f040e08fb303f9039e7378d531b36108c8428c471896027400f8fb31caa01dc6d1821b0222046c0998d291b1e12a41e08295049e02540ad81bd0386042c29a83950bd6097407344cf881a005a0fccd9b099e354c0fc8a791a0a108c21c82259a0a1f3439d822494f3133c6cd8d050846423c21c41f9899e354c0fc8d9b141a146c28f8da31b62179c6d7842114f2332c846843894f3) (ReplayFast.packedGroup 6 0x1d243a187850f9609cc0c4843a98831d3c3aa8de30e861e143e4807b04e6063c21d4c258f9e2fa260ec2a904dd304611b8bd9855241aa5e8c08913df100c77142c985960b241548211042e162c13147df803a01060fd80408f9f060c263c26505920b2c15484c70b16098c7284747a0223ba2263c2a91dc50b366f181938f92204a0c1cc2f184a3abc60081931cde060c0ae8c5a8307064c0188183059a131c00d83ed0e8d131e2638bd0859b060c018819308460b343a08de318820242166c7cf00f6044416644c788460b34088807b0e821d0c6f187cb01223f740ad84c714f230720c1c1930306086c3f48bd48307108c00d83ed1fa6426c21b81831e611f3e3f4823b04363044096807a898f0aa4155911884bb089c108419397d2064c11e87e88327064c211825d0062378c15482ab0122024c0ad824f1d62043a12ec7cf17d23f3c12e81931bc6108c1548bd10052024c12781550482084212ec2cd1829064e7e787370f92064c8058bd9005209720c9cfcf17d21f3c309860701323054166811102861aec61f8c470a361f7c3b982a7188230d40c98689098e02e44f74fcf97d21f3c8c08b2117a23ad61f68fce964310547f847cf9642057421180a9187e3ad43b487cf14f1402e2118a7896432fa420a8e03055208f40128b2122a53e061548f809d5f461461742cd85920b3415482ab020e402c85d4c5ba01e1d02620c2a90556056c0ae8161182a3abc6204c1d85520aac60e8eaf18b54616154822d20d5460e11387e9840e1fa2593c01f164d46060a29176a08b10741f6802b208945fe314903ea2fb0adc183517b849a39c28bcc0a91e7145de25490baa2eb0204050507381020562002c00520e5131e09884c69b7b190430c4db99b7214446de51738256331a893c01b224d1bde34383a70ded3806700853f03bd16fe2df87bca2030bd4880505b826a2f8a78cc4131e313f9e015905a89ef057c7f384a109ed453e114914e9f430fb47d047bf8056109c3df44c78d12131a5efcbdf203a3c4a5f1c3eb17ed2f865f18be105b51fa6011915289ef1d9c3f484f69a43046c69051298a621a9439345bf900e16fa78cc6b122511a7634e8f188a2b146c28a51718a3a36d28b7c229042545b65d18b9f0ad22c2a8b5d00b021937e62a68df8a2d342e40ed482b82ba20ac75a5167802e07bc16d4ed9895205341878055021a1a7435780ad1db2085a41ec12310793c7e78f90b69d6f1a1c75b516582be33928b1c40f09c94586142827b0425457e1378585060a16d40ed867d055a0d0a5c3c15d1d69096612c830c8307060c0c68b86a2bb1ac420985b69fef2fcc7fb8ea4a2b7093c14c5159849e07dc14b51578a863c9a8aac1612009454e15381daa2a3056c8024df98b1637e28a7c30f0421444615391109f03096c74d4efb8a563e023a3c0790e861f2c3a08de308463bec78281870e8d453641986c69fa7108c3e587c90f9a1d0c6f1873b1e623c140bf8fd28ecb10bc3b2514b8a6611622f5c295079617aa8a4c139024234ba73ec3c11cf9451e40581e0a0d3093c83451458c221aca8a1c351042d3c9e1038f26811f14cc074809d011d45060998d88970f00a45c3513f82b6441a88ac533222944f63428a3ea277008c7415139844e085a89bc46502da140a89ac13300f93bee74a8efb1fa544b61e0912ca26719343278728a263108c80a4ef99df2043a897c16b220d44b611d829c9eeb04e47ba5035a06a0702722c4571c8944ae08a815f21a9191e32386490b7d44a6254814709c5449e21090149cd707ac73551258a6e1c9a406c3791019448e117814d0426100c271512186c2070288fc3a9032d44761ed8016a23715bc55c51198952043a06cc46501b135de3638d770a4137f66fe8e62a22f0c8c1395115829a1382889c58f0425444617882daa21f2fc472a443d8a3e10f2886c2a91d35442e0129082a21305040e041c383863cda883d067061e04fc207810aa20b194c3278502a1f3087c87c51038aa225ca880d02b056a18f427050ff871e0f3a87ec34906be085a87dc64d092943e6344859ca1ef0e946b041c38af2070a87ac3930db943ce2a190f29da3087c768446388c63e02875c07321d5166e10f86890af6166a879c1f721e3009411881dea1df15e475d4f3f843e1a240988f3ea1db0d940f050eb893e41ca874c39106be0f32055c0ab002d439e51e8a398ad228e2872c20904060b6a871c0cb05b53ba610f8ee8a1c316347c750df89fa1c9286ec39d071e1c92777c21f1ddd3d760898f5c8983127c26050db8a1211cc28250318af640c286cc41521af051440244c18232130278dc4151e3543561d48517032941a6187822f04213ace11a830f028641a45f38eb301191cb63cf872ca1a712a408550d18a6201fa733c54b0c82076a3f0c1310a22399c3f08ed6a19f01fc26f86af1df901fe271807f09c143361d381949a2b046c09381351a29432e0ec8016a19300340ef50c7893e048c26150c587e62142861c3c106e94306200840f0b69351e09a81331a8d405680a84389ad7143428c8d6aa17f090c1124fb788263eda857c3fd215d42f624f849b1a6142ee15582a90219145628a851f1b8542e63208e689df312cc77c50b7842e3e1410950b58802103c2db50b3801e076a858c65301aa0b6a7e3c4130d62053473247b38dce)))) (q (q (ReplayFast.packedGroup 6 0x25ea05ec1f305ea0ad4301854314b60a243ad8a5901de156c16782fb0aae122471c87210d9e05e402781d3047a086c1f480db002e29ec52f8543017929ee24483e92202044452f8a7b1a06366400f913094f729ec5f18d4c94f729ec5f18cfe94f705844da4a5f999232bc6628c952302408252dc1f3211d29662a183e50526296c52c4791826604743c841f3836a150c0f982891e2e296c1f98a5894b715c42b689cc94b328442b789c2928b299c2b78aa689eb251427a43bb856a181405741f3836a150c3ad83bb0ca244440f8829903a607cc1f28f9307e525164a285630ae215b458c4945928a159c2b58b14928b2c442b98bbe8f0745ac08347658ade23123adcb131b9a2f0224cc4bd09762512193c4bd0976285a020c2f5071a01041e68227211d08061008327155e13cc55b432789de13b4559420194b629642758a5e820b03244cd84b7133103264d18a1f097228ba05ec01f1caa1d143ad80bd026a04cc6c54041a0560bd415a86010bfe18141c68041044e083c0e49057222218dc30180e9071a06e40da81a3035a3b7406485571e7a1262064c1f5002204242578498808306d40d6838d05ea0ad43008f590bfe444482b86410c6e18140dc81a320560a9c1008edd064e005486480c9020a42140f582131e56162c3c18403081206d40d181b90eca01042828709169e3f3410f8a7c8ecb13a4233848f07d229ec6b78d8f0442324c6618cb51e690c9e0d181ad05ea0ad4320838d0bfe44443009057040206d47ac86370c0a38e40dc91012056036c0848401081e0c9c25785b70426423412781eb04be077c00c8467091e0fa43b28ad594f635bc6c78a7d844232f253dca7b1996087c65b4a7b843a088c6bc4041808229ec10e82231b0d29ee65d821f19b91d9656a80410eca04dc53e8a83096e29ea3b2cdc1191a1d9468642018402095c8648213081e0422847c2f5056a03bc3208f16a11b0bc4153864f1f2a15dc751507f83d6463a83bc135103541861f58813203a27a282ec58b223d3f06018907e9c2700c41f58e1320fd326e6f28fdc97a33f047ee4bbd8b0a08cc13785b30b6a15242a38f1f0ce23afc30c84b1082120a60b090028daf36241f58cfb0062326c3e487b720fe405c6c8467384622f42105c6730dad08160f5826281b303a40fc820b040a03640b7816d216243ec41440d983f203a404e9105038a3c841dd806501b220a25a7cd6f1af232dc6bd8223169d19e633c90b696272ef45898561162d2ef62b7856917793f16211882b21193e0e00d8f8309cd3a7628d8e9c870b1e741c24e13a03a326a6eecfbd1bba15525b2c02b16c90d061f0840f06812dae0748fc496d301ac03380371fd92d36223844502192d2e60d8e58968f07ac8c441a9872206a40bc4adf8706384a1dac6f91c790ec61da82b707612b5e5b58b6909e62b7a56acad5168e2b5c2798b4c95ab2d2c56a84eb15b92d2e27684ef1695382e82e8e0b23162e42810d08f20423f72075c53701d5417635f918c9f87104c7e14ff7865245fa07cc2e701f13f4e0ce90e89ad7146c6b545c3885e170a6b8c5291ae12a3e17e8a8e870b0e1484d4c27819641820c1c183184d3d9e08f8f669e9310c47a440bd801a02f2727c0a9023e41da6cac55502c61d3c3b38f7e9ae3128c82e4d49813604f47a84cfd80621b3c21885dd0bae093c2a68e4e81d70f2407543cb87964492660cee5204920ae3e5882b0f9131ee2f486a521823f0a622cee5209d17ae28d801d01ba2d92020cc7b008246746c48cfd084600a46228fac808336240208d7118f6466c6ca8421233a410c3e487cd1bc61cec7018cc10036449c10d8cfd0e7e41047e98ff703ee093c2f58d48a33b0fc46c4519b8082405c6b8404198f600740208d8896cb10741f68b649cbf397c6e351998752364a8cbc30504dd400e2179002a32b08bc10b4f3581ce3cd42a8857b084e1702876d0ed03bd464e2e7839d0db14646006801100cd4636705918b2319463e1cd8262a3171bac8c5518d8dc62e3a8c5c6f1179546261cd90b0a30f09dc17c90fea30300c464a4fc9882e3f227f0c12b1fc1454e0b18f7f1bba40127f5cfeb0e9d3f0e3528fc29f9304f47e445cd844604cc2e6511f886217842ed86cf0be94466126832a90571d9c6f1882aa21b05ac7834f3b8a5e3cea53cc51b14f21f2c7568e5d1e7d2a560a18a9a952305748024a8f8e36392a07cc1851611034606880f9152a2a3c18f8a90952b0cbc1928a94994332fc08f8ca0996b32d464982531985426e3348306a10b008c0ef82f321ca3c44055501188261a942ea4ae9972e2ba42778ba6a01f048c03b500b8242087403e4ff38a3a447a7e7c0251fe53c96298889c9d8b00a48424eaf830630e25eac3eb0fd3300464d87c91bc6108c1138eaf0fd2093c7528bd49d5f0aa412e4e5185960afc1068c469baf05247a64bf5895e0aa41558bf4989f10c47624c47854e009412581da988305247924c2d828245da612c57f08264122605cc1d188d2fe610d82c897eb05ac08747cf849e44323c1c5ef13b9060e6008783049e060c15482531d36313a3c1cc1d0f9e060c13282c904361e0c5fa8c2d1882302a3c1c783204a2fe25ffc7cb0f921d0c6f18dd68f07060c13282c904363094620878304ca0b24774822f17fd1e0e7f587829883108c6208dd7012a) (q (ReplayFast.packedGroup 6 0x2884005835b068a0d7418d8da3134a27e44ce49a58b2a26924fcca2b146a28644fc8a370dde18743328215105a209c40c879d22fa124a589caa11442049c6b249b386b20d6c1a2831b136616545898be702152c4e03a8aec936728d44fc89b30dde1874588c6650612306c10a4ae180160bd457080ef16070f144054aed9a2234da570c0590016008c570805b1d052b86326800b06b20a9c50b880b0772439217dc1b505f5016602c80e907e5016602c800b05ea03bc0308e8280b30bd402c80ee959b0d6c1ae80c8959327844e989df0c3a40fa55fc40b002d2aee010832a9543002c5508ab786ba0d6c23f8a7d15670d641a282169547444432884f49543002c1ad835d068a29a42718a6b88064652534c40f2329296610181de94a7008c0268016948b00847384a218016287e1a2826e942f008c8458066935f193432989af183e317c501c9cb0eb9041613f8fa68193032408249fd823e046c66d49cb9396276c07989f393361bbc4d149db94021bbc4fb49cb93621bbc4dc475d934227fc07989b68777266c37789a082a320b441388190f3a054482c8a4513a22514510415193fe27044a289f2818304ac65740bd87fe10342db4057826a3ecc3ae80c0808306e438f83d480170104005805703d6272a02bce3905ea296417a80bd00160b3c1e681b5008205441dd8a0105ea02f400582cf079a06d402089ff00ae0bd405e800b059e0f340da804113b627024f7c66109de0e2c6bb49db85ea02f400582cf079a06d40dc804113ee010405e82f500160b3c1e783cd02fa06d40d184bd13561b844a2881f0fde148427782f5017a002c16783cf079a06d40208a030e1227f21ddc15105ea02f400582cf079a015c1e786e1034606d41dd84bd0c4e0cb43328215105a209c40c879d0612276c05e82f500160b3c1e681a3036a26da184c3830611276e4a28493056e396407989a687770bd405e800b059e0f340da89cf017a0bd400582cf079a06d415a8641146e15bc521415185ea02f400582cf079a06d48158a1f05ea02f400582cf079a06e481581b5142e015c17a80bd00160b3c1e786e1079a068c020902b097605445768b79070603cc19686651cb21e9c41782b50c3608520a8c05709760bd405e800b059e0f3c37083cd03460104815861d02a20bb42b783bb042a181641688190cad0eee81582f513b62dd2147c4ef0716398210ac32d207d05465668b03070603cc1968665169640fa02bc2f514b242e417a80bd00160b3c1e681ad036a2b82005c2f514b2002c10a83bb051e054405e86050fee015c0268061039e2634448856d112e005a448c891002d263644480168c0b08541478151001602f485c898d0c0a2b8402e89ee9453101452949ef836a02924edc641056920264cc86211341180e3108627158d05460d68150851f202420a8603035a39a414786410046276a301c8090c0606e4880494585da124a404c809160e3d3435c87150e223b2400580bd128a27bc005855b146527be17a805b04192516583899e9013002c55b839103e602f44a283d3035a06d4815899907a606b40da81b905ea0ad40128637010e26ec4cd89a3096e202437786e5159120264048dc293970724108476593961d924c6c98d0ae23ed24c6cabb0ae629a24a2c215054e2adc1698e7b02aa180e02089ef05ea03bc15a86410c6e180c012898d010e01744a24215956e0e4405e804120560854201840f0216043c0d68b071cd200341e986411fca05644edc98d21e127564ea89df0ada276a4d2ca37148615b4509498d8392324404449458ab613d2404c99b131a13bc4d24673901220c2302c9451541085655f80410431002e55b8391157e01040888a290c0a02f40dc83d30e2e044455f804120560eec3398215081a100c535808d00162aca10ac041157e0854535c1d5017a18140dc83d30e3e1c740e4848907c919ce0888c9d14fa0862302c0bd0ce62adc1c88abf03e601043028c9101420bd415a864121e1181617a80ef0046044488086051d9a26ec04387908c0b0bd4077802302220ad431b8605205629ac04383ff0802042c1dd8ab3009e293a535c11114522a8a339c111156e0e4455f8041036a19cc514ceb1021519ce08891010f220c9e01286728193044419380c893770ff42008504935f29ac51489bb09d626ba514c4ed09de28a255bc2f5156d2afe17a838f156f44442ff82b495670bd400b802301dd2abe0d1839102e907be1c781ef22210eee17a83ba9557068c3ad4aa795861b8c562428f85ea0a3a551c11122021e463c88aa3026a3482551c791194129f620191628fd713cc3f54a7b95561b8c5534a6b9462288c27989b094cf1934327872094b7296c77b8d8e94b71a1c3428da2817b0bd405e8a598c6e0ad205ec041017a09f414382109473296c8b685670ae62c5a519cac1184229b23adc39114b102f6020875b017a0a2410849cb9396159c2b98a6a9397299c2b48aa28533168c2a541f38c9e0e4c88840bd8eb607cc14c80bd03aa28ca40ec2ed03fe207432b475b8eb607cc13f8a5f1472272a52fc38f0ca207c48884a5ba2da2f0c2b58b1a94b31e0c0b84765954e29bc2b58abe8eb702f4734864114690a3e0d680ee83e7073c146828f146602f602080bd04ee0a0c10840bd83e6296405e82f505f7017407740bd94b60a2405e81d38eca) (ReplayFast.packedGroup 6 0x3934413879d106618523b7c1b91cb60a4c4de41a98cca0a843228627097a002c1ac831b05da06a41c183090f421e9c41782150dc615cc3b781f308e607943ca80c709122cd23b7c00b06b2122459e41a9810a11fc005835906ba0c6c17a81a90ede1dc20d4c0850372002c1ac82f5072606a41ea8ad9052626a23b8c1b916aa2b741c883d50526278a3b7c6650dc61cb63b78e4c8cd311fc0b2800b06b20d141ae831b15f62d0c59482ed0cca1cb45a286e30ee219a408f90588cd319a43d0472d88fe002c1a2835916520a840b28b430c8a0c6c0f984730352079459f8ad307060c24063872c8ee311fc005834506b22ca40b28b430c3a0d7410a876f905a19a640c87588c0b2be45888aca835313ec0d440858c0a0214385871f0dc211fc0b2800b068a0d7418d879f0ede20543ce88330cd212f45e58771170119a65d88b770cd24164418830901e213a45578aea8f3f2f1c25e8bac8edf1814042870b0e3e002c1dc86e108fe0d141ae831b05ea0a9c3b7879f14be267425e8bab0912159c5c9499d8e3e2f14244856717491e7e4ce84bd163a2d8c5e58b811ba61e7c5e2499d961e2d7c5d88b771ba62eac3cfc5bd0bbd1dbe005835d08fe1b843acc2ed0912195c310861d0ae62e52302c70b0e3e002c1dc86e102ca0d6c1a2835d06360bd41538a9715822b0c562861d070a20543028a8b0bbe16f455e8dd30eb229b2302c00b06b61c7c0b28ac10082297c61081cf14d902160058359068a2c6404286750e3e0594005835b146502be52f8a32810b002c370831b015e18143b78627010a199481f882d104e20643ce883306121c2c38f86e102ca002c18d879f15e618545e4479f8dc21d62042c6050ede189c05780850e3e002c1dc86e1037205941a282f50f3e194452f911103ca03bc01d899d103a2dfa4cec26716b51e7e5be8b7e8edf1c7c005834506ba2e0438f86e10ede1e74419877100160d74385871f17951dc6005835d063619a41849059106203c42748aaf15e91dbe30280af0e3e002c370816506ba20544a28bc68eb30bb432b46058e3e002c23f835d175e1c7c23f800b068a2ddc057871f08fe05945d6800b0dc20c6c176861d0c0a40fa057c6750e3e11fc0578b0e8ceb073c02040af80160d141ae831b015d185682c883101e213a455740af8e161c7c370852b160a02bc07880f3155e2b3a057cb1f20b219a43d3882f1c9a2c72042c70b0e3e002c37081b908fe0d641ad834506ba0c6c298808514fe2d0428480f116562d4c5aa80af18364162057c6271629021617a81b90a56002c1ac804103b203bc320835b068a3d34042808d008e0ffc20081a92196042c05786150a950596020800b06b20d6c1a281d902ca29ac04641ef955a2ad425b8ac282cb002c02082f5091a059407781ef01420f0c40545fb962645cc65745099a2a2dd46538113196107be0ec81cf0c9a0d641a2806703de08420b2cb03001502fe33a8df280af328c08f8cc6809b368409a8cc880830104242804100160d6417a804d07820edc0778509040e120c551404d8082113c510800b06b20d6c1a2835d06360bd406d8ae11e9e02fc02680ef08fe120c236817d03460f1402b40b1818e13b40b24057855a015c0588a2f140226e4513844789da03cc1c180c702cb05943b8876f0fb61e7c23085fb061102c625d8a2b0162283202bc99d1322268c4d0899b0b2a1bbc02b8cde809b02fc005835b06b20104570864315420d7423f8483142e01342238458809b01340118a53022e210425d88608a13008c52c40bf80160d641a28a350a1202fc005835b06b201045708f4f0c862a84510834506ba0bd401180ef08b211fc0d183c5169a26943ac82211b0a272c68d49a586b60d744d08a43136628b23accaed13e63712284cae10a1102fe005835b06b22b847a78aa119722a845f780410c86113c005835906b60d1417a80db055a0a9c1089195071e15dc2c6858f2222326466c861903d62d347418ca7003202a405f8dc71bc61d62284c0410906002c1ac89d483fb1bbc4ec40c1825638ea02cc40107fa0e441c9850880832694550800b06b20d6c17a8ae103fa03bc5a58cc715c2002c1ad835906ba275c17a81fd15c203bc005835b06b22d2c5a789a506ba2b3402c8265008203044d140418b2a1a0c51b8041175212f455c4a37877232cc095899c80b3002c1ad835915c20bd40fe80ef1696269402c8a37196d2dd60958e2a83fb2b84005835b06ba06e4064800b15c22694550835906b60d140fe8cc6969f2b844d28aa11442002c5a781b906b20d6c1a2835d16ea07f60fe808a96eb032466b4b4f95c22694510800b06b20d6c17a80ef19962d2e010808496371c7c2fa4b1994be084258bcc4b207d2c5610a8e4d0cc22cba589c135024e353a4d2cae11349015e00f805695c3002c17a81b5192203bc0298e82934b002c1ad89a515c2016409a8997133a15b44d049d793c2264425e89d6946f0d644fc49a5934a06e457080591542002c1ac835b05ea275451b899d1626088407781271e4e34fa51bc00b06ba0d6402c8ae113aa2a845108a37148616546d14a3780160d6402c8ae1134a27540dc856d00160d6c1ae8a13132e165458949a595c20164005835913aa002c1ad835d0192269251ace83232a08442c58a19871e08124fcc207142d269657080591542))) (q (q (ReplayFast.packedGroup 6 0xba40c7905109250e061cd8f7a86b70e6c871430b8c520ccc15742f5818a037a150c365036241ca12ac4f307161fac73087dd1071085631b852681af035c2a0421186ae401a0fec20b1c7a16d202cc1a31872016461741e58af610bc3e341a3a30630ba0b2c49b0a1a38a20a8c6cf1d81041e0d78b8e8193120423d872a80a72ffc409402d80a62fe40164053a30a00b410d86170c0e0aa4153854b00a6077204ac8251d29014e13d8210805b30e45ea8052800b10842bd87f90f86191c40087871bc6094c2e18df1012a09cc7ff837f000a13c401686671f11014e0298c1d0bdd02c601880af8852094c7b5405380a6131c05880af1a3a301a057c053015e02c413280c90f9e0b2415380310852379c7b5874f0eaa07dc3a18e5d0f0a302c1398023045e078403d8d890a860ce42ce40c98162204c1548ee717fd02c65f680b117b902be15480af17da2f345ee8ee7208102be02980af0f9e37fc5eb40af80a602bc5e780b18f9e4092057ce8b180101661eb87e880a73e041548c3117f63b9c812404f8ace25b2022c0450875011e1c380c30f25010628c851d1a99002e17a8047001606d4077400b808e0bd4077800b2216002c0d18aa100a60594020804f08da11dc0e783c506b60d141ae831b015e0164501835d06b20d141ad83c1078a073c18d80af00b202c40648107220e329a083c0c90636041c8838d1a820f08840838a43142615cc4e74107820e1bbc4e485731419041e4ff8a1d0cca0c2c3138c1b0d2102c64f081fd13bd016606480b0809f01040e7800b078a068c0be8aa100a605941ad834506ba0c6c02c80c9015e013c058c9fd220e34e2027c0b1145e290c5138a011372272c02740b1816228b44e489f71362288c32282ed0dc6272c15083830cca031c5188e5903e6303c3d040b18dde27fc512875d009e26da057c3810776268a02cc041039e002c1e281a302fa2a84029816506b60d141ae831b0906016405789a10ae6263a057c0af13ee27fc50089f51356276c25d84ed13fa34e47668dc2815f02bc4d38573136d02be0798383015e02c484440af938e15cc512405993e2282c50689ad088e265a027c3830161011e074805302ca0104005835b068a0d740578107008e013c0e786e10c820c6c00a83ff08163c942ef810d0a12133c4458897113222144408603128a12dc58b404f801601043208359068a013c305906b0a95013e17a800b06360d741a2835b06b201040b28053015e0ee4083804703b2005c0e786e100761904153911103ca0954241805d08ee03241c0805901e205443228215139e27144e389c10c3a10fc1508665207e013c347415181e21b841c080c9148627fc50e8a2505421994313864b087e1a3c726804f8a76013c0a8421581921b843208569042a28fc51d853f0bc6388a10ac2ed0c3a207432b88170fce2b2410a826713f6297c4f24381819226644c789a3101226844ca903f1896251212ac00b015e0104083804703b2073c03383c30141013e056861909661b2c0bc810a808f0bd4005804103b2073c08380af0772014c0b2835b068a0d741538011009e011c78887830ca201643b2410780160d641ad8021011a100c55940af8702002c1ac83450be20bd4005835b06b23d3c057804103b219d4029834506ba0a9c02c87832322120c27085fa80b31424270848300ce2da401b805904a902be17a800b0082076433a805306b20d6c1a2835d054e02bc23684830702019c8c88aab006e041c0f985030c0a0edc4d78b688c0b0f542f8c38f04210e0617a83810015177e1ec83ff09c61162267c88f21950e061a283590bbd02be17a800b06b20d142ef80ae8373076432082a72196133c55f8084815f0bd4005867502ca0d6c057800b0cea00ec029816506b20d6c1ae8993131e268c40489a11336264413381e70dde2072042c67b1d7d014e02081cf00a5016608d81271819014e1c0800b068a29a417a800b06b60d640dc808508e601040ec80ef00b2014c2848345091204348c885df8c2a08421c0cab700150dde37189d084ab2f840898be480b32d2c04c832b011a0f5402c8538835329f4112405382ca002c1ad82f50372021402980af8c0a02ba029c00b06b6014c53181a909122a1a0d4c00b06b605942b98a8c80a706a4042816500160d641ad834506ba0bd4029898f134215cc244899680a706e418d84890eb20f541bb83930ede014c1338a6f14ca29cc39685df0b7617ca029c76f1afa1cb45638a9914de0e040f387a30efe09542dd80a3014217c40298e708e5b1cb453886e314e51cb6396857314f51dbe5608a6d154e099c6be475989120a4c334472d8ae62aa2334cac114da15cc55241a9810a11fc0b2800b06b20d6c1a2835d06360bd40d489910cd20a4c53f46698372298453b8a8315020f541c98a850dc60e1440a87588c2b0e3c13e83d48c0b0e3c13f83d483530594005835906ba06a457f8b570ae6122459d41a982ca002c1ac866903522d443028473169118160b2800b06b20bd40428345165a199430a81b906361cb41c8860507a91cb65ac8adb06121e843ed87ea8c2b06e472d86058526277a0d4c6690372002c1ac834505ea06a45958af90c0a2cbc72d829313a51816005847f06ba0c6c37186610e5906a63348627097a002c1ac834506360bd433281a915fa1dbc58086e30c0a) (ReplayFast.packedGroup 6 0x10602080ef1b2d06ae21885d6808303bc0118025001e16842d58639008211642228411035606b46cc8cc518fa10c409a8cff1b3a15447c141ad8356010401285a30936113c33e8b970a1e367c3538d89026e331480084c48357008c2c940d196de2ce45858ba7170a0b7c13686ed065e0dfc72b82ae808303bc01181d1004a18e42d18cc5026a03442c9804081a3034441284970cd206b40ac40d18d4e0d8c1cd86688083008c63e8025198a30ec61c800f0b4216ac0208d890d4e1a6c83881ab09220c0c2474041804631f461d8c3901de0764012800f001a151c2d085ab0b5a18e42d1831b0c0a0ee483886930ce2367c06880410a1e055c6cc816b1df10ee618d8cc5187630e40d5844d080e2ef20d5c45b0892104420d906501ef03dc3dc41798ca2003c2a385a10b563d04208866d095641c2077c0230b26168c1da817903a20ee451c86510d32008c2a385ad17b239147d18497091e03342ad82c301de06ac50744c98266364a1dcc3b50d321a940118025001e00342a385a10b5616b431c85a30c9a386415f8efd20e239142088fdb0b2610cc5078e81013d05e626b800f0b420ee4358800d0b5a05e427c86bd1e3d05e635885a10b5a3c7c00685330b5a168426484d7042604341ca810909a21b440bc80d508991b4626b84c90d3216842d69177021a04248388213072a0b640bc460d8c9a123a2e9c64d147115666cc881b190102fe05f83b580460fca05fc5ad17b216ac05f866b0c9e07442a385a10c72168c1da9070817f19ac2a385a10b5616b431c80bf0daa1b3c5ec86d0817f16842d581d10a8e18e42d180bf14721be470c82c11c1d02fe327800f0c1a3d0405f8410876b19ac2e983b51c7a1b7c2ac8a388ba7009400789970d4e1a9437c8a390ba6104425881570f2219a24cbc66b0da20b3c160855b1c3228e2368d04b001e193c36c80bf208d17de2fb86c68ab30b3c3688558815f08840578253000237f24cacc9b1cdd0d6e2d3870d0d710bfe17f835a932719ac31886f90d69264627588331c22398415d907a931f1b8c3308e4c8f5f0d7438a82f104fe43fa1bdc7af06f50e3e1c7827d036a3ae24a2c22f056122766a38793026e32c241cc6710d7520be319854a905b23b437888ea8f271e4c093812b197d1e4e6a38cac815700d4055437d81860df43c9482b8c3a1bbc32b4827871e09dc1ea48258e220e6a185cc33055d067e16e830a8143067c050481d89b237a21cbc0fd072e08423edc3cf045a39b2230c1ad1d710a0e17c828307990dee1bd83ac83030bc41ac83cc818f031c27686f503020ba43d888190fb61182404c0d30b611fa63198a8e8bf32fc403d446188c217e432b413b80aa04ea3eec86511061f6605c888a8f9f02ec05a886a822701540898cae8f87240443d80b3112d044e0898ca2808f192402345a985261c243e185a8808f07a402347c7836a37aa3e1c2490be9171e40c8dca8b530a4c1c987091ca629d40d285a91de217ca2d4c6771c3a374436c8e99095e00542e385a90be917762eb81f10bb910ee88e855a8847108c415843a8f4f032c55747a3839a084a3cfc65321f5096e12d916e86b707ac1ad4795888e41c21e3cbb3176a1bc45c4405580aa046c1e38c6a8f0714d444e43c78236348c2df826500b2049c08d8d13045204cc088809d011e304c1e345bf8f0e1e0c08d801f0b7e34a23c3c11b1a2d1e0e08d81331a3e044408d81271a2608a42c88c0b08261ac460b82370f0634ac2bf904d22ba084c2a48547088e174475f8fa48f0716ec60b859118161614223915d044a41c42f984a51f8516fe0818e6288ab15442df8fe680ab015408d8d2280ff01fc86784550d391dfe1178ea28e7f161411b82248be304d47bb805580aa08a609a811b1a490156099811b1a3e0fc4093811b1a26007c08880550b221ac47e38c0b1a4e14cc20f90150826138c60b821b1f4642d202ac1270236344c29980550236007c0938d13022208a468b811b044234a2114c03b00ea027c03c87430be2338a02ac1270236344c00f811104ca0164114877f00aa1aa478683c107e2338c014904f22b21cfa02ac3f1202e015429984a32246338c1278eec80ab0f0402a8c171a5640a488a845708aa410c3e48de3062218642c68213049e3a94671477f8782104c12186b11f8e31ec86180551c3a1dfc4058d2b1a4e34b429985130d822ee45dd86f117151dfe2f2904c8ee30b1416081788edf1bbc25b8ff683531ac40d443c384620f0c878475d871a0e3c74d475985e20be40f04755881a0e341c782188e5b199c2da4691869e085a347c20f0cf519d6349869f1d7d199e34d86ad1d7d165e1fc85968c8f19b4750460b819a119a302cb3716da0cbc5c1460386f630222f8c4231e39170e75687992066130a06cc52d01b1150610389f922d201aa29dc1090f21140e11085990ff220046f1874b1be2000473144f1893638a2270c3eb17bd135678f85b4859b0b3480244cf8b0a105c20844c782c6155425090ac8967094c8124421844210846a944478b1e0c448ca4421843616146a68213049e409467643d78c7a0ad21e1cf9103c50eee0fd8c48800b094c3fc88010a0e00143e187870fa2170c13986ed1f35061e25b81870dca27ba1dcc4d521290606174818116110ede31087eb0fb2195a1c1c6f507050e6e17e8e4a8707)) (q (ReplayFast.packedGroup 6 0x82607182090be5179605c887a8b7302e443345a18ad215ac49e420984123caa227c4b7111d082610485a5216616e42d180e300ee173c22782f1143e43fa227c44d0ad2260422789828413168406985a30a9a01dc20684050bca1784104886310c21b8c42f420980ee174c2e185930ace08244c089830dce1b9449489630376209a2f2c5cf1e5512fe25f88d28ba7017c1f945c3927a24fc37189408b43038c2f941f18aa23142082c5511af5038e2d085d30bca16842e185a30b4a0f6c071855703e201dc2dc8105089a12c42f885690c0d113622688c88c0f260419b892887e30fc442246058aa233322f8c5511b2117962d085c30b4616941ed80e30aae17947d345b9801e16e22f2c077001e09ec13f85b90891170e2d083db01c6155c0f88077081a170c4b485e5017a3c7c109821720da09ec13f89791186249437686eb0ae2257c4ba84871271179614482850b4e2494461844912ee15c43798939090e257a2e9c27b1f4d170e20683ff0b8608b42db45c38b4201dc20685a704260a0413d827f173a170c460892312e215a42b586ed12da24dc243895c8b87003c00985630ac2159445e88c707e616fe24680628b57158449e45a184ca01641ff80e30aba07c42028bbc8abb0f6c2ab910318a102fe00780be8ab3034c0ed44f992f625cc264c5691189038e07185e510161314180823f2165131620683ff1c32392c31985ae86c70afc3038e4a81c710142f28df903e2099402c8405081a179454983ff07b625cc0f6855b03a617744b580e3081a0ffc1ed84050d5619ac71941f180ee103420281f106c631442f28a9286c7193c32682d90ca2102c20280150aa225d44bc86e30dd61b044bb892518860f041a583630eb63a42224c44912ed12fe46d856711ad12c646d88d70ad222d2255c8bd127a11be2b4893883e3090c20683ff03e200b433385b707b21e52227c6e71251113645d86f1118d11264ba86f1124911164bb856b1191108e1f98593123624f4378893e83e3099402c81f0883f25f44bd86f1124d101e2038960883721840d88964880f25f4377897a818b25fc373897c80ef03146678d9f07d6367c03b8bf687e315a442f43b98816101486d4077818a333c03b81271aad0ed60f688ba87570d5c10b432d8d22076a194c0a9085200c479c42ab91e60ca448340c59b3e0aac6be83ff018a380c7e78099190e341c1f6832d028a3fd4696432d990e0fb46838da71d3a1f3439d83aa863f057416643038606234419288f286070c7c18e88cc85bf00c462242ab80ee355c155826500ee0c0c1968d9307a60e8c42783b505be0fac48d43b59b260204094888685bf099403b840d001e3aec051805f117616e42ae82df12510cb6007911922f6050c6d38d2d0a36108c683430384ca17d415542df8ad22492155c0c50556341c16f814f0286369c696851b08450b7e1ff800f0ffd0aae13280771b260f4c1d18926818b355c03bc2ab018a333c6cf840d00ee16fc83384c880ef0aac667801f1b3e333c08180768557341c0188d9f083a10341ff8805046204f40a58d2d1ece369a062cd9f018a02746439039202e36ca0f8c40d07fe090c39641d187da321a062c00f002607440ec8e49001e004c7c9803b02fa0184243846f08f620fc42f885510a63ff417780c51c6107662c990c483a3102c0078013080a00546cf83eb1026045c3e48de31a0e41841f0900509da36b20d5c6390a9505e62a8889282cb221c483832d125503be652811f19a10246212803102c20244068cfdf1dad02fe06985b8815b0aac056907080830b0c15a907c80330ed407781d1004a168c0208019017e034415f82cb1c32055e70f8a3881a3034434d85a303a2010400c83b9001a41c40bc8a3908fa3f6a068c5a3004a07440778041003202fc1dc8023001e00342a385ab0c721adc309866d0ce213e477c85930f22055c55240bf8d4e14bc38781590cd2013644e81290f25006605f8025198a02fc020850b01de006433e8d97009a366205fc04101de02fc0ec8023004a00642d1867d01a206ac16f83f1141e05942d185ad03a2010400c80250046034416f83f1141e1c5c3878a3903e20a5c29b80a483e307c470f41658a7206ec0db816516de2e9c5c28a5506061bac5d1430388fa02e45c9416582ca36b216fc67d060506ae011802518c20344020850b01de0764012867d07e2332424d903d0f963ab425f84c3017602d42fd89eb036e2942068c0ef004a331c077802318fe164460585a303a20ee4020850b01de009400683f11b42107c59381110bf617c40998d8b0d3641c42588a0f034e0422026c49b026a38a2020c0410046164460582df0356034401280190cfa0c0c2c8804118160b7c0d580d101de07640118025003216ac2d685a307e20134664849b0a1a107c81e8b6512662db43e580b30b8501361f8804d0a1a2e5a026c04d0ab10ee632885d2835702fc2d085a302f206aa16fc04101a2009416f903920ee333216fc0230b260b7a181cc611902059609a816485bf01040688023004a3214821908718c1034602080ef0b4603441f5853f173e06b62a88da481a3010407780bf03b2008c0e880250032151c2d085ad0c72168c2a180d10ab607c479540d18cfa28e42eb85d90caa209420d824f07d62e5c0688cc718fe34044df881b1d4a02cc05a862f0e9d) (ReplayFast.packedGroup 6 0x25f414283d4817f003c05f880b03c50dce0db80bd081a1ae431886b30ce20dac10b428987b6152a0dbc0e3017a01dc44381b70512225c1b986f30dda226444d86310cd61aca1b9c37311060a2444b82150c9a0a9c31b84471d7d0dce4478289112e06dc1ec837310ca0fc444c863108b21f621f8c2ad0512225c0db80e3110e02f403b83db07b219f43738a5b11360dbc70b86350fb10dce144848b112d0a260db80e3110e02f403b800f0026005437886f50dd62264447889b112a1bf43358e430c7618f4448888b110602e443284890ada22220dbc0e3110e01dc20583db07b200541448373112e1bd4375888f11362254268864f1baa19ac016888b021221fc34e8ebf1ba218f44428883063a347c67d80b902ba219442081b71a890dce0718887051202f403b83db07b219341b9888f0dda225444d802d0d3a264a1b9c0e3110e0a2432683db07b21344245888b10ca14cc757869d042a02e4441428980ee102c1ff84e311321394378847d112d09fe27d8e1c8227015c299811281c7038c1b98289081a09fc10943bf87b617221b9c0bd0bea038a114c3f110b5038e42e83db04520dcc14385b90ab602f41df8973081a16a48c380e316e516a629e84c912d618cc1cd43bf850e17d21b9c0bd06e60a4c2fa4373881a291c11480bd07fe003c72988d9011a2b52114c40d21fa08a2159c8d912d616544be4229845202f420583ff001e16a404685ed06e60a4c1df828d0566074c1cd8e190c6a13942fd41d383a625aa159c3db001e152c15981da86e716a4114840d06e60f54355861504251aae1ed82c305f2156c27c43d5817a17d21b9c80b05fa38641b9838d07a917b62f68293112917b605e85f5112916a605e85a91c5a22522d4c229002a102c1a3810d046a044a114c0bd00ee102c1ff8015078206bc0d281bb021208a41b084e30b52015c04b85f507e6164c49d45a9912a223c44c85a90dca226a114c0bd00ee08a444a888f0bda103410982170b9e0d2c44d86e5113108a61ff800f011a005420581090d56015e11480568d570ffc205840d09c60d2c10b469b9f26076234cc63b08b1157e1ed855e8cdb03cc68f46698cd2261437689648cd31bcc37389668ccf1bcc37a898081eb03d44c086f512c918be20683ff049216d2309c3672285181e70b82168b97260c37389808b470d746b783a91a890d761d283a71a750826377892081eb1bc4379896281c70e3410c40bd817a03d4104835d0b4e168c07184c48b8724e40f688bc898b0f6c007897503da077a071c0f506ba168c2d3802d017a038c20683ff07b6003c20284c50ade170c327866b0d56199c71381e28b9317242ab45c38b46169c01680770aba1bac1da85c30b9628a42f945cb801e1ebc0f145c387b619442ad86670b730b0c702455d87b625e40f688ca876b0f6c1da8924898b168c016807707b625a432885570ab6172433382c3059e25c41e786eb12450d7610480f5017a038c03b83db06ba07dc26285570ab617242ae856b0b860fcc2dc856f12de1b8c4b845b9859e0b0c03b800f002626044c186e70dca24a44b183d503763e4a2b5c5710ae625b22aec40d07b6038c05e80f504120d7426285570b96169410944c583ee01dc007801312ea11244bb85730dc61bbc49c897912be0e4c24483f308f621dc031894903760f5405c82f111f90d7610480f5017a038c03b835d12ea11244bb88c30dc61bbc17c897912be396c0dd885a86bb0f6c1ae8556880f0f6c4b481ed11810d761ed81ed0b92231c46486e3119508261ed800f101608240f68e2103c10c064a880bb1209082607a800f0412169c2d18e4103bd082640580bd11fa01dc4bb830112f21b941044301817a25dc07a840d07fe0c0449287e90b6e16a442d4301901623f403b86f30413257c245847d10ee02e44a440f580ee157405e80e307b625cc0f6855b05960b0c16784c503a603d449383d5079e199c20381bb10b902f605e820906ba0c0405e855d04120d74264859112d616e4605856a8b7310341ff81cd0b6915762068405152615722b5c3ff080a199c5de44c9899225ea1aec4c505fa249a104c0bd00ee0d744058209216614f44b588c50b5a15ac4be893b0de6121c4b0453d8aca23121aec0bd01ea0c062b0897a81eb03d44bd42098602131207ac3a10b2201dc1ec86550dd6107c4b5897f0c9e19ac6059070817b01dc007802d041216e407a80bd03c6390431e835d0a8a14f42b086eb12e216ae327866b1d7d14f610485b901ea02f4720853c8a8b24a42b0892286bb082407a85b9017a003c0f1854d01c60d7430385f281eb16e4104854d01c601dc2d3824901ea15844b786f10be6181c49140f58b72082407a853d809e174c42f40f581ea16e40e482490b4e082403b853d12de23ec379833312ba362424383eb126d14f62dc865d0c3603d40e485a70412164403b800f002600542b1853d0a8a1fd439985ab0ba6121c43086f3022d16ae2d5819f11e903d62a685b90492038c2f986070392082449489230ac603d2303d1871c7e28a207ac0e3081a101432e86350c0e03d48c385e08c0f23cc48d891d0172123443745ab92de158c49f404f8b56013c49b45ab8ac616aa2dcc2090b7215942b4856b12da24dc405848111f6251c24680b910e916e646085630ac222f44638481101622e445f848d0b71))))) (q (q (q (ReplayFast.packedGroup 6 0x15a0f4c0770ab2038c10480bf02fe07fc08d81e9018b0f6434c80c48237046c05f41ff817e02f435c811b82361344062417f817e038c05e807702fe082412d85590ce207fc23c82850189096e03b80e302fe082405f80bd125224b4371892b0ce207fc23c844111e508262d48ef282ff038c03b83db07b2385c70e817f04b603d449482091255096e05f8111017a102c1ff800f002a18ec26f86b906aa023402b909d0bf505fe1ec83db1c2e02fc08883ff001e09fc6e8817f0d5e0d54046805682ff02fc088827f1ba2103433b83990db2096c07180bd00ee17d420f413b920e044420583ff01e60c2469287a509ca1db409d817f08fe21ba13fc40b002a043413f81088ab3172c37886eb13090d9e153863d0b5604441ff800f011a021c1b3828b06ca168c0d388b28a4f038c03b82a70c7a16ac49686e91242005405f8111081602f40ff84d7821a044a269c64f0cd600b475f444780ee038c05f844d088e24b4374892109a21102226c02d124d111e335864f1d7e18ec220c0bb12390a1603b83db07b21bd437582850c76116426885a912c2193c335802d1c890a16142841a884702fc088840b002a108c086909d1c39106e05e86b9017e04441ff800f083602f435c80bf0222102c00a9062884704441ff800f08371ffc02b4285817e044420583ff09be0a14088840b002a0c046ea81091ba20cb41b288f10176242a1b2c3210cd90cb645080bb114d0a1620583ff0222137c1ed83d9002a1abc180864f1baa385c34e8109005a305445780f31225046e03b80bf01c624a40db84d1129a044405e840b002a07fc086811b016a21ea08dc63d054e04441ff83db07b239a434e8a9b182e046c5f541ff8c7a19c41a886b483d310341b38216836f16a44b1864f0cd6199c0168ebf0c7618f4062c94d0176240205fc365018a0cb407180bd00ee10341ed80bf0a96180431c841f036e24044c085cb05ba067c1df91930f1a1124416877b03d21e8c22641e983d209ac0ff85a100760fca0dbc0bd00ee031407180bf07b6152c31c841f065a1bc42f68e2d10c102fe1b280c5065a02fc0db80e300ee0f6c00781e103da0a1437886150dea0f6c0f684d70c46108a142c365001e078c0f080c5065a02fc0db8077081a0ffc20d84d709b20dac2d489630cd6199c8c982850b4640bc77a441b801e0d940f080c503c6038c05e80770836107a1b2c0c5065a02fc0db80e3017a01dc33e841f088211341b286f10b960efc22483d50aca25b21eac3db1f1d0d9603b80c501c602f40db80bf065a19f422080f5083e17241b283d510c1110605e8077018a038c0db80bf065a19f420f8027039e07242f686f112da165446d43d583620a2c2d140c5817a003c062914704770f6c41740c5865a01dc20683db07b207dc11d8527018a0f540e486370c0d0f5603b823b065a07dc29380d3017e12d40db855907aa1bcc269423b84760cb405f807708160ffc796880b0cba156431a828509ba14cc2d1423b847606dc05e83db001e20bc876423b888e156411d80bd0bea034c1968077036e1104223855907aa1bcc05f84b509a723fc4b0896b0c5a067c26984710f1e252c4ac87d7087e114a2acc00f0ab2078a223c1b7081a111a33ec07709ae0da431e8e2f0b51199e37a897a8c4715844af45a98b52259c37589628b531bd437689828a4f3904462449d92fe1bb44b044418c9a02fc1ed83d9086b0d8c34e442392ba1bd44b6439d873a173c102432d865a06dc211800f086a038c49180bd004e11040f1823b0be911061b4836512561654468443581c6108c49180bd088224ac19680270b2a234424e8929086a07242b788ba886b248c1ed800f03c207b421a449d8882108c05f840b07fe003c24e84dd0c6a149c32e81e0893b038c05f81b709a62474405848b11e602e44374441884602fc0db80e309ae248449380e31246003c22089291c82451a220c0e300ee1ba449683bf086b15844924423817e02f41ed84230356038c05e807707b610d4417841e886b038c05e80771256009c3408685096a102c1ff83db0a9638243208633123a137447989290a161b8c311892d0f1e0efc3eb8525124a114c6c68d890ace110421f8434884702f4211823b0bea0cb2211c1b701c610341b98423088f0d3c8ca4423925601dc206800f03b6034c494841f0dc624b422387a286e710341ae40bf836e02fc20680e308460dcc4954423893a01dc05e867d01c6107c49486e3125a0efc4928569089a108c2fa449d817a0f6c4178077017a0cb452d880b001e43b40f1841b850a17d2196c0e3124d02fe0db8077017a02fc52d822f06590eae1ee8972865b01dc05e8a5b081a003c1968077017a296c206800f0756034c34881e2875701dc378867d01c6103420f85a90b9502fe20680bf036e0dce05e86b906bb0dac1d540bf817e06dc07180bd00ee199c20f8981004e17b4355841b06e6086c007835d0b460d941a9824721da240c48b85430c460de42ce87890ffa20043ce87e30e961acc6ba8cb70986431c24e46b3875201ec65746ab93020f6c0e681ed0c2b25bc2b084488bdb01dc4c086eb130a038c20f840d0b51108e10384228b9302f41ed800f1cce077a2d4c213088f10348c98677042d106e333841a86e70a2c43040bf86e60f5405f43f18c6a11621eac0bd07b620bc007880b03c2) (q (ReplayFast.packedGroup 6 0x11342ab42298c62217a0ecc0bd00c21c5442e40ed893a11e2033c97f0b7a25ca032c2d7059619d2031c5e512010186030884510ba01840ec800f0026018c0338489091a02f40328725077e08a2032c061001e004c0ec806300ce11dc07280ed01d212342448861017a1b8442e83990e12002c032848306fa102c20284ff05da195c40a88170f3a1f9c12a834911f20cb448242558816101427f895312ce095445483910f4e0f34078831b20b2263c48780fd111d0d2605d876f09ca2434446838d06921182272ce1120760cb44598919113603f43d3448380c2003c00981d900c6019c241885289af25b42b4896889a31c6c11d892286ab22ec46488c705de0ba42b086571182205c1ea878b11720d5415744cd91da157c4bb44bd918e1584460449d89d213ac06a885488ff10341ff85af03aa16d21bec37d10bd0d561aa88c888f313bc421444d881a003c0098405002a177421d85d686fb01841be436787b60f641538dbc85570d9c15544498c9a193c39141b790f206dc47f443592f625cc2b0896a88470f6c2ad406190ba018443043b9858a339a06ac3d901aa119a177c3db0c361874312854b12d9096e177865680cb18a430e890080c302f4370800f0026005412d86bf086a0194030817d0a6e1c942408475022e214c42a84eb096e0cb43f6852080c30194030843504b61afc05e840b07fe003c0098405002a0ee43928117083e120423a84dd10a6215427f84b709d6358a1dcc25b086a213c1bf806500c220fc05e86e1073210341ff871908f6217c4298ffd102a02e4419884b174207240e785bb0b6e17ba032c25b07b607b4016806485ff0e5413740658d7e10340078013080a216c42881d900ca108c1dc82ff0bc221242de844187d636721dcc85b0d7e0f641dc860b07ba2152211c64d084510d605e83db03da1c6c2208434888f013c20389390ada25d2220c0bd0e3e1c6c17c825b0cc21b841ed81ed005a0e640078013002a0fcc030803b10b6217c08b883f05de20ac40a881f10661cc4147841b108621241c88b4710aa13ac17a883102fa063442683cd0692210220dc5bd20bd096e05e841b017a0f6c0f6825b10c61c04383841f00c210d220fc00f0026005420f406180c20fca12dc863017a1c0412d885f109e212430183370666211c0e4884a886b216c42884238ace217a20fc84f022e064441f441b8e12218a1f8c66506f20c8c18343cf817a0f6406a84670a56437a1cec40d07fe0f6c31981cd0b6a152a1ccc39910ba10348b043998732217c1bec1d9001e004c1be4399817a217432a83db0bce155c114437d8b7e019a1b3c333064623c21b2c32312210d8e1bc832307590d5645c833311750d1665e8689198d02161c98084865b1b944c84309829a1e0a147c6e5051d0a1613c907e84ff18c4412425b84f60e720ffc23322bd07a62148cfc837730b476c41b987b607b20dbc0b9129506ce2068287042505fe0b18d12817f02fc4358883016a23da05fc0bf111602e4432416587b20fc209dc13b036606ec420413b801e004c00a888f035e045a08dc38d05e20d141e74113868a06e2042c40d08160b4c1c6808481eb0a9c326840d081618dc75f867b068a0852079c5a50475011e17383db06fa011c0f3885b03da2112071c3db0b8503162069080817f1f3c47b80b310e502f603b80e3017e031407a80f3017a044c08d847d0601046e03b80bd023602fc07986e7120604ec059887c8277031403b80f5017a038c2458112823702fc06280f301c623cc05980bb10de121448e41138cd224b449586e5124102f607980f5018a038c05e8077001e044c08d8f2d0476078208dc49d124d044e20d80c50c9a0f6c1ec84350236106c26880c5091618c407980bf0222038c05e840b002a1ad4338810d022614940b9411b8a66106a089c111002a102c08489e7065a0d9447880b310d903d6062880b01c6044c07a88f31256031405f8111017a01dc1ed83d90236296c1b78e170c6a1102089c0c50c620d8c2d540f5818a02fc08880bd08160ffc07a848509ca04ec08980271b4612f44a5413b817e03cc06280f5090a240c05d894e81eb03d405f8111018a03cc08d80bd0226009c47f80b310f1046e20583ff09c611f4272411380ee1a0c05f833901e6044407180bd1dee108c1ba85fb1a9e09041d48e1481eb02fc079887d0166240a079c80b018b02fc071807702fe04ec062841f03fe03d400a81110816135a062c13b017e05fc089891503d20054088840b021a01dc0db8dd5116203cc60a85ab023618f40624113827607a40898285054e18f42d54113827601dc00a80bf0222102c0bf810d01c6107c07a81ff022504ee0f48015017e0444205817f021a038c05e807707b624a412d841f1256059401383bf0cfe1a0c3778449124204ec451839f09f61b6c300854b0a89096e071892903d211342d58639124615bc2b083b483d3005405f8111081605fc08680e303d2249c0ff805701c607a412d88f3125201dc49686e3088e24aa12dc07701c607a449381ff125224b43718527125507fe05f8111017a0ffc007808d1c5a021a0f4c07701c6082400a80bf0222102c0bf810d0ab207a4375891912fe00b40ff825b06ca22cc292853302e5096e1ed83d90d3a133432889710ac225e20ffc28500ee1bac00a80bf0222102c0bf810d06ce) (ReplayFast.packedGroup 6 0x22f4136826b11a6238410783f112110a6649e893f12360ba449a86f5125e12dc249881f0fde0a640c488a5079e123a14cc93507b214842748a4e8413125c48d8935127a1bd403b86fb127e0f6c1ec820906660c8c47a89090c86385a104c935127a246c37a80770df624fc30e887104b62084712819105d2011c1ed83d920aa180c1d788a511c20de473a8909050a385c31f8228818f00b448d893507b62504376837f00ee082449e872505d20a640638871092e064431d83af0f621e7c40c867504b6187c2a58936818f24d44a086ed00ee011c20583db001e0f640098405002a0a7c497834908da263427f8931031e13ac0638d8d114a1a5c0d08c2a853f0ba41bf86ed001e004c00a849307062054410898d1c4a2c340c488a5072e0e144844299926a2504104893d05d21bb4016840b07b210140ac827f125e124c40a8e1105322c1c47a831d12120e5c28288a510461fac49842998636102c1ff800f002600544c684df06620cd419088f511a6242431e85a7107109fe18d800f002600541a4902b131a0cc447a415987b6003c1ec8013002a125c31d879f0c3219c4484832102b1082637680770e1a24fc0ec833706660c8c46988f51212072445e826b041e23820ecc6ed00ee1c3449f81b31076389441a87e70cc237644978209173206440ec420985ce0766242887083673c0c14784e909d6229406a8930819b06443be88708017045c023800b019a06cc1c986ff0f8e24ec01685ab0c7618c424b41b38016045c49a894112761c5403b86e904fe24f2066c04704fa0332005c0bd00161c2449d40cd8366011a005c0bd022e002c45e80e3019a24e2071c0e3017a07644a08935126213ac49f8661017a1b8449e872105da157c41588e1102a0e248a640e3927e250433080bd0dc224d4071893903b224f439082ed0abe20ac4708815071220cc363828f09d2035445241d98e360952071c0bd019b168438d893a801724fc4a08661017a1b8408b893503ee0be449d802d0e36038c49e861d03b2002c40a883308360a3c4708b471149002e6e5825b11ea21c4066800a83b324f405e86e1126213ac0ec88371032372c02781cf11e9076633080bd0dc2011c20d81d90d86238445285bb0509045e08b893a83b30e2c2798e6082b30cb44c6411783b222f4104893d05da02f4370871f0e261c1c48d893f12820dfc30e8657104238947f4893702b2045a114c93d117a15bc49b41d983b224f4104c7190179076605e80f983ee038c02386e10e3e1c4c383891b127e2504174861d0cc20dfc32b8815104220cc7128f030d8a106c2dd88e1050a2294279893108e611a4438892f01f202e419b88f50392234a0acc0bd0e3e246c13588e10abe11ba08bc3ad066e0ccc46981d511e904362c88e08808f011c05e40ed92521514491856f076901861ed8298808f011c030871310b90136153863d0c31011e0ec884f001e004c00a8117008e018427286f50451011e0238061021a136442983db07b201dc3508695009a212c16e80ed063a213415483971c2e186442188630ca6193442a83b710bd03b603080470d2a1a8435480ec821b011c030840b07fe210426f863b02b201dc3548695009a212c19880ed89061272043c32f119d013603080470d2a1a8435483db07b20a9c30c82c707ad011e030800f07fe0134044808706d6076420583d90026101400a884f022e21742d3835b0412217c37086fb0c8a043442580ed053e372c3388397041e205440e88430a0a212470888532076011c42a883f08ee208a086c04d10ba01841ff800f010e022410486fb10c60764427836b06b6217c37085a7002a004c08b863d160e0cb435d883f10a6197c1b98ffc809b21741808077021a013403083db0e1a1bec269837d03da11e420f44ef8692372c32b862111ed107e0ec806108160f6420280ed072e071428283490c16217c431884310a6107c42a40ed801e004c00a811710be218c42680ed109619cc6e54479839e217c42c856110b5107e17483b686fb043400780130d350dce1bf8815106603b4363430183b20c04427847910ad0c06030863102b108261b58e3682b3139442b410d809a01841b981588177087c6a9404d83b2018405d81c70412043431d86a30c7a01343ee410d8412076405d841f038e060c030840b080a16ac42b884110c604340768e8f185504361ed83d90d2e043430c420990ae01dc0ec80bb038e107c03084d30dea13bc11486ed03b20df40c18061041216ac27d8301113513ee20683ff07b60f6420282a7042a16ac30c8a9d0a12226a277c07700c218ec27244d383b2213a104c1d900c2199c269820886fb19343278208817702ec1be8483805a21721bec015001e004c08b848309ca01dc0ec884f10820c6c03083db07b21a5c2d5864d10c6217c1bf838306fa214a272c1d9109e0184376885d09a6218a241c1d9109e0184351863100ee11e637a885e81770764030840b002a11e485d8faf109e2104241884b0662127431d80bb10a5127600a800f0026045c030840b07b60f6420285ab0c32218c74780ed1b19120e00a800f0026045c030840b07b60f64202902b0c7a214c2d586190972218c74780ed18b911e63c8884088c3247c275892c87331e44445437d87b21162086c40b002a19c434a810d19390d2631d832d87b2136422c425587b6))) (q (ReplayFast.packedGroup 6 0x24941b1895f00b621dc17381910f660c6c199821511f902360878d73001602f41ed808d004e178c6ce85570aa224e446b80d5118615cc13689750e36249206ac3db017a002c04680270bc6155c6ce855112720fbc2c98c3b005a19d44bb88d707fe10342db86e1008e016c06a89750e360a644928979039e0cdc330822881ab02f4005808d004e178c6ce855107b6155c02389390b26016c43b8c3b005a19d44bb88d707fe10342db86e10c3a096c40b87e7017a19d44bb86e107b241c40e7865f11fa0cf4346408d821e35cc1ff83db001e164406a8189047607b425f8221043e33146c4808d1eb62a540a48d971a4633fc1948d4c81ab043c6b9800b0b2217bc61d802d017a011c206840b07b6003c20281df03c607dc0f682f3088e1c3438d82990e3218dc06385e11d7e164c1f781eb0cf6016c1ca82db01aa158c46b859512ed035605e800b0e321c6c14c80c70b221b8420388d510ea13441ee821f03322554455846501a9043e00580bd008e003c14581a10369033632c8ebe810b231c475807784d624a2033ceb31a25002e49d80cd05a2002c49d80bd008e1034205800f0026005432686590cb6122c23887030e1e3afc2c98255089a19ec034844100ce07ac14283950ec1002e03b80bd05660b44141800b0cb23afc08786cd010a1c9a087c3db00ee0acc16880bd0016196475f81650aae24ec220840d07b2043c1ad8066821f0f6c03b82b307fe0b4414180bd0016196475f81650aae196c49d859308163f94023810f0e4e054c0e4838e82a7011c13e840d081619ec08483110799043e03b82b305a202f400586591d7e059449d8593008e003c009810f1fda01a413c8204821f0ffc1688077056602f400586591d7e1b2c1ed83d91c2e1c1414181650aae24ec2c9840b1fca011c0078013002a07ac034844501d2309c0878153042a0726317854b0391054e02382ab02a60dbc1858d8a82a705540a9808106d90b4649d83eb18710ace329860c850724ec1418ebf05ba18e4027428387b202f41ed8675080a24ec03b80470816003c00986010cd6164c2a5844d04aa072424880690882019c0f5828504f2141423382d104c5019e03388e88393164c023805b06e501de49d804707b601dc242859300b607240b28557147107261c280770b2603a4757848507323afa03bc59307d601da0b2c397017901de1ff8405075630e4007801300d207dc1c28047081a07240b28097013a33146b98cff003e01dc2d78d9b1cc602bc3a08d9d1bc6379c12781b90bb501de05e804700ee0e740d7872a82cb30e40e480bd008e10341ed83d902ca0e7431f80770e56116404282f9051a0f341af82251c11059661c81c9081a0ffc2d781651b35072605e83d90c76116434a8ebe82cb353461c80bd07fe0f6c15981651b2e115c86881c905061cac23581b907050a0e042828282cb0acc05e8047096a04ac0b2872b069222521d5c0bd07b211f42988459073318fc02743978d9211321c2c93b07d630ea1c1c3ab12b10df613c8e6a86f340741f1437392d614f44b9436392e2158c4bc406380c62532141c047035e003c1af828303c10d6e70b821886930d7c839430b8616253c44c84b912c90c2e24c844f11150a4e1858046850f011c20683ff05260a1c2da418780ba0fca09dc5b50476078a084c0bd0742011c2058015012e0f140d781a502121e441cc813b1d86219444d818711310cd61ed843503da074a0d5c3db0355083602f828d04190cc6154867105b90cb609e8f1e8643135c2b7856512e90c2e04b83f28607174c02343018ade25c2170c92904da231a16ec64d0c623afa043c303120e021c478429f91e622e413588dc84ff102c20286cb09fd08a60238229033e241447e886b0b7a066446e82851141067e314819f18661a32114c8f310de18a4170830b0d19076600781de836b0a440ef41b3801e07820d0c04705160a442f48188831f050c8bd40cb808e14dc39281b5035e032a0c4c3d5216505c645f891d04d6238a005c00b019b03344bd41138026005408990b280c318e40304117835e0f32027c3db0ad6013c223840703da15b4463404d87b60f6402640cd87b615cc2b388c503da25ca065c49700ef102c31f85de8017045c49a800b123624ec0d080cd127a1bd4174807702b2082437d893f019605c43d88819105505c60078013002a0d8c1d88dcf12120c6c19c88a50cee0c644c640cb927e246c49e82e90dea003c009801502fa063c0c4898d114a0e7c065882b104238941b1890901fa05c20acc91b126a033449e86f500ee0ba40078013002a1c940ac818f031206444c688a510e22c1c1cb88f509de242471a87b482b325041bf8935127a1bd403b82e9005a011c1ed83d907661ec440c8493125e18ec0ac81b30ca619d434b8d6f0522152c11441b38f5a20cc3d88819127a24c427585f70cad056613f8158819b246c14c89410dda0dfc0ec807706361c3449f81b3066e0ccc41d88d311ea38940e480cd117a0b941d941a19276002c08b80c703420a6638080bc8343045c005893b018e246c49a893d0dea0ba403b86fb127e082414c882b102a20843ce8e2505ba06844528b0906360ccc81588f48343045c49a800b123624ec063893d0dea01dc37d893f04120ba441588150f3a032c02381a1053d0b76023817d03122294065829f9922) (q (ReplayFast.packedGroup 6 0xbe00580bd008e102c1ff83db00c600bc1f983bf00ba013c034806103aa38247f280330e3e042407280be8067018c005802f00d20f6c704804f03aa018402d804706060fcc05e85570bce00cc02e85bb077e157c3708077053e05c46e58815017220cc43e808110d101a600583030366018c017865100d2157c2068ec7009901a602d806300160c0c01780bd07b6155c2f3803300d2021407184cc810b01dc02d806300160c0c01780bd07b6155c2f380330b760efc2af86e105de021441b88190cae0ba40764085817a1b8404088ef11be0dfc5d04081817a1b8406a866120bd01de02d806300160c0c01780bd07b6155c2f380330abe0212034c04f0016011c031802f07e6017401d800f002a004c21d82cf058602f41ed85570bce16ec1df855f06061b8438f8069118e260443d8963130623ac175866120be20dc3af866f116206947e981810f8501a6005830300d225bc2b788c880d3002c02383f300ba02f418186e10c3a01a432b825b05da219a034c063017a1c7c027802f0abe003c00a8013001610ec02d804707e60f6c2ab85e700ba00ec16182d50b760efc03483010ab901a640f8731102a20cc05e86e107b219845d086c320be0adc15d838b09d2239443480df113e119c275818d1fa62a22027c063005e157c005805b0606031402784c5116a15bc46a403380160fa4019402f80c6002c023805b07d201a446b828b005e00ce6b9841d08721f243db84e719ed00be02d897500ee25dc30e806300d2002c18188c305da19141f480bd0dc2102c1ff802f07421c7c384895f12f2020444984e30976365c61e841d08721f443e487850f6e09cc1f1865703ce0e24019879a810302f438489790e3e257c4bb861d008e01a446b828b00160c0c46182ed0dc20f6c00781af0cae2054419828f115a3f4c0728e090eb100be02d8077008e018c03488d70516002c18188c3124a09ac473802f0b9e17ba017c05b124a25dc4ba800b017a25e4392837f091221dc017818b06723022017c00b091221dc02388d705160fa444980810362028445681851a9a00bc657407780c6016c005830311860184190406980160c0c007821b009e077a031c06300d206240e940698606002a031c00b07e6018c005804700ba017c1ed81d31c1206da031c1d50669016e02d8063004e041202dc07700b61534005806906061694258406980ee03e4034410d881a0ffc31d863f0b5d018e2a6805b020a01dc0058061017a06842c8804f07b638241ea804707e6017408683030dc20d542b48062821b02f420583ff0016011c7f283f300ba16442f7840d080a0e8438f87090bc204241278349061635d46cb82731d26204a082c07700b6236407cc1cd09910396023840b07fe13741a440e3919209ac49540d5919609ac49640cb80160fa46668d9d00aa2fda02dc05b00ef15340058321060612f202dc21b017a10341ff807703ee016c06580d50b6a17540d0810505c2099c38f88eb21ba10341ff821b0b6a02f4384800b0baa068408290b305e207c408983cd0be20a4c10e860481ab01dc0fb80610991032e2b48076818f02f43538c35186e19d203bc21b001602f4370804700b601a4016830300c206842f183f31192231c0f8805d0c3a219c12d88170fce164410d80bd0dc2011c1ec90b320e2197c346831b066e0cfc45d88810eaa0bc408b4069817a10341ff83db07b2101426485b50c721a9c0e780691526113433a86ff1c2e021c61a4069817a1a9c032800b008e07c42f8867505520afc106808680b7086c027c00b008e174c0c4400b801602f4034805b009e1c6c38c8076809f002c1ed804f03da07dc2238061009e002c034893d017a03e4034893d009e07dc00583db03da111c0e681cf11ea0b8c469893f067a187402d89410cc2011c14880bd0dc2032c32b88170fce342c346810d092d016e034800b07b6013c0f68047052207dc05e86e10e121c0438386fb1236111c49e8209127e0ba40e6805b0fee187446981cf03d60cdc47a88e1055e09a41bd408d869a0852027c04f011a0fac00580bd0dc222f449e85a10ade24e449b855f077e14fc47089410b76178c1c481ab07aa24fc47a8ba10b8e20da046c00b017a1c6c14c871900d201de063815880d30fac027c00b005a02f4023840d08160ffc00780131876043c6b9808d02a603941df804f0e1a1c6c38c80c70b2601a432c84851d7e3f9433d8d9706160d4c6e4404f801603941df855f02a6043c06a85910bde16ec0468d73017a1b8420583ff07b6003c00980e30b26013c03481ab07aa38240748fe51a9a365c0958077118e22e446588c9116e372c33088151066417a03bc0470ae6225c475834900ed038e00580e5077e157c0a980d50b22043c6b988bd127a23842b7826b126e246c0d58b1b01c503960a980e5095603542c883db02a6039427a8e090356023408780bd008e102c1ff800f0026164c0348fe501d2365c6a6812b22ea1d92072c153021e002c06a85910bde35cc61d802d017a10340078013080a1c6c14c8719018e17842c980690cb603942bb4153821e002c06a85910bde023461d802d017a103420583db080a07dc0f681cd088e1c3414c85e10cb21a3c75f40d5811a30ec005802d017a011c1ed80270bc6169433a8d9d0aae154449c896912ee164c02785710c4a1c6c14c87191186) (ReplayFast.packedGroup 6 0x2c8b340cd8016035a065c00b099d031e0058fd4818b002c7db40bf80163aaa05ec00b1fa102ee0058e788173002c82440b1801612b2050c00b1bdd02360058df480ef002c208404f8016072a00bc00b002d00160278077000a32ba042cd6b1ad101de1f5841d1a76108488740658016309202bc2411696081c193834f1d5100160328415000a3dbc02b40678fe23e7a032c065009f405c6768031009d0196042805700ce019403b406780ce023403b406780ae00840028f9c80af015c6374005800a026402b8c651c26405c6394005801600146748067082a028c0108e131a86162c8248d411d7a08c4402824f1e3604445728d12800b019c05180211ed20012043c253209d01163428513008a1672002c00b00ce1054051800519da162c82490d71aa2344c0b182cc80d33e2c3e440059a8a33b403480bb1aa6308c6aa80b1000a43cc2cc406984721614795826f1f620e542a480418082098a033c0b90142028c0328cc119e2019c20e83eb046a162c21c87cb0ece3b3c79b4065810e019c03280bd083a127c038881300d2409205eccf519e6019c8758192810f00848bd81431a2609340438d4f19da0fac20e84390f961f243b38de31bce093c79b83051dc1028605080b999d200c427083eb05be350a050c0a1010a023605c8065011a0fac20e84390f961f2472e8de31bce371c1278d6d21de3bba046c031011902e66788ceb19ea33cc80c859a81434264676408d89c2352a043cced10261f246f18dc71aa902062bf8080810b330467640818bc607a203bcd431c2633a2034c7cb049e43bc3cc406599e212cc6b340638cf2085a030c49b0a1a130a02fc58509a90176276906480af015c01584e1202e355202dc4a32059015e3ef8d3a809f13846aa404d82723bfa004c2a3054a0022023c71105fa18c41c687da806710741bc8812805f055c1f24015822a3e5c5484013861e0862007c333033d002e00783ff0816103405e800b005e193400a861b002600b418184870e1a1c0475f867b09021374023823b01e6178c700805703b5004e00a861b006616441448012808f0054023896f0c56253a023c0150c4e18944a34033802a186c017864d001602f46058ebf006625ac1448693090225f4313894a80670054017800b0c5612044a54015805e02f400a80330e221c344934033802a00bc00580bd008e103420583ff001e00cc026804f0e3a1c1424084dd01ea02fc0d783490275013e00a892b009a00bc326800b017a102c1ff83db07b21204243865908ea137448e89210e4e247c21f84b71c2e192c2298c3f187a241c3ea8ebf0cca1cd40b2854f0aae2492026c02f001602f420583ff080a121c38d8701124224ac240847509ba247423084ff096e3682019c02f091a002a00ac00b002a0b941738303005e002c2468866802b005401783310016011c206804d00be00ca026c02f017a1be4386825507420dcc01786310662193405e82890d26031c2d6804d010d0056017864d001602f4206840b07fe0f6c00a82a70c6e3afc02784870e0219ec24084dd00b6009c2f1855700af01741a78a9b0626032c02b817880bb0854017405b805e002c1818591047602340ec404f802a0a9c017864d0c6e3afc32f83a1001602f41ed83d9090e11d4393827f02ca385c005802f0902121c23a804f0c960f6c2ab840b07fe137402d8da5189a36ac22e845f00ba14346ce405d92be243c2a9854f1019016e1ed85572205013e1ed855708160ffc26e895b1286254c4ab84b70359004e00580470ba6004c1b9403386fa086200ac01500160c0c859800b005e0c0c00780f303c10056017800b090212340db4013805e193405e83db001e004c00a82550876155c16586c9019900be005805d009e00cc05e80610e46016c1ff840d005e16bc23d86510a7e1b242448367036d018602d802f017a0f6c2f1855680bb016c0278033017a1cac1df872480b7013c019805b001602f4370804712ea25dc492861d05d201844af83f30cae00ec02e881f10ee1cc40c8866f05ea22b41e7895680c3016c4ba8033124a0ba402789770c3a00bc2c8800b017a1b84023848910ee0184383847b0a6225e432b89490cc2205c05a87e7112602e434688fd066e0a8446b406180b625d4019892505d2013c4bb861d005e164405e86e1081a0ffc2d784490e46195c40b87e700c20d9c32f867706ca1a32030c05b0016122443b88fd017211ec4a4404f806600bc02d80c7009e249403082a7055223f418e891080c3016c027806112be00bc05e869f0816101433a85ab0ca63a3c4bc895709d6310a030c05b009e02f43898972809f00bc05e8065084500ce01780bd00661c54032804f0372387c0e9404f817a00cc38a805b12e500ce01780bd081a0ffc01987090b6a16bc02781cd09f1013e01983ff081a00bc05e870908fe16d4385864f0016011c1ed800f002600542ab843b0d920b5416582c31d7e043402782fb017d013e02381af01c900ce0058047030e00bc05e83db0066155c2f18254806700cc017859100b602f4370804712ea25dc4bc887711fa1874330825b0166205c44987e7035e1a34345831b067a12d483988d6806700bc143859100b602f4370804707b60bc423f85e30e3e155c4ba897712f221dc4af861d0cc2096c40a881710661f9c147868d115a0c6c1c881a50799)))) (q (q (ReplayFast.packedGroup 6 0x1edc6f18de7049e139c3e58e5d1d5a00c428d8fc5006a011481080e519ba32a479f858b20ce3632022c1890062010c1f58035008a408466a808119b601a421e40458312010c1f5841d02c9010e0219017033d010e01a8cb7031200c4030819f000a00d4299804500760fb4408809f209e1f443e487cd049e1e146f1873b0b16084c802821b02b607ec021404587d6001401a8061031206840cf8c6101d214cc5f48beb006210748278439049e1f443e4858b1d36084c0eb87851bc61edc10d8cbd200a27a4273815b08b615347878cc902523e7c1d0875d194609d47d4814102ce3c1c0fb8565002207d40228e7b199d010e7b1804280c300d4663803507d606840c48031033e10748278439049e1f2c3e48ead0f6e139c2a685910b16075c88f8345197a018466441a1831200d41f58ccb083a01a421c419f806a33340c7c035230213820c6c09f07e6283a0c4c0351929061e1e081ba82f3049c0024171a10e40f20acc22d1d01055e6b785331af23c643c3415188620d02094d0051f3e056c8848ca280bb378c3db805d2009019e054806680ff053403f411da25e015208ac5010bb503d683a80548183007c06040f1883a0fb400d80c081c31d047d940c7893e3b5407040ab8062378c3db809301564012060c221202900d61f5803521b203d2043cf2b04de03fc18a8017006e098a017c025031e3d34703824b1d7a09bc12f80ff0202005c065804b009217440178ea905ee3eea01ac3eb0182340404380c71a92204c3e487b701ce378c0029155047a030401280f1201202640888e031b4236941fe840108060f84285803481e3021c0638d4910261f243db80e7000a030480b8eb5191d031e0608d01031a030620e80c701e208f48048099048a081c1f580c1022a04f4002901f0f92378c68280270062456c0494115818e03c480480c1022e04f4002841d203e1f2c72e8ead0a3604540ac8cfa822b081c122803102a2413a078c3eb018203c40638c0b022a001420e901f0f961ea43e48de3023a0094759800b19f6341467b8c0502520e8c7a684171e5609bc1ca80ff0202439400b80cb03fe00dc2e88262823b10740188fad031104567e481891a0903c6078800507d6030420e81151d6633ec53c8cf6822b204c3e487b707d6107481280e7049e3acc75e815681e316440638f55027a025c88580250462022420181ae818f03c408a811d000a0fac06081ab07d6107428d84370f921edc6f187d10f8a4554018809309ce039c127854d02e24114063411da0a6026c7a8813d02f2021a08ac0f1022a043c0d58004822b204c3e487b71bc60fac0878005083a00c404980e7049e3af40b8410f8b22026c7a8813d036503c6078811d022a047407880a31c0e0622078c41d023a00141f580c101e24114087411d87d6030409e811d19ee1f7c633411d8062413c1278186822b028c7038cf90fbe31a2063c115082e031c1228c80822b146c0138c831b52176408b86bf0d9e363c37b8db080c304dc03040f5810e105407a8115023a00940d08005033e380c04c8eb518c5068674b8ce0823b04740188115010e10540cf8e030132405c2708c6c833f045407a8d16822b045408eceb5023904560cf8115010e1054701809918cd067e08a80f519ed062e2c3807e823b021c20a8f5f000903d6043841d023a10e43e48de301ea00140d0841d1eb610e43e88785063e33ec2c88ed11dd207dc0a8c24f046243c475490e10425047608e8d292132338a08ec1151a0a021c7ad80f504ca1054703824b014609bc02f85851e56018c1ca90b7011a17443008040822b03d418f800480cf047403340f59ec2021a076c585044a017a058c0b102a1021e0608d25010e001440987c91bc62a446804087818203d408a818b0182349407a8115012e008405490831b160474680841d1aea10e43e487b70b223494018808700ce413c2738da501da368208ac09700423e746d140f5818231fc08a80f5031716440d940f5818203d463f41158182368c82980c101eb1f7c6ba40c1835a10740cf80050182407c3e48de30f6e03d46718de71f82062a07ac41d203e1f2c3b38ead0a36127c7e2807309823a1426186630c4e34146018f7f1e6e114408a857d01e9067e0cf81ad0367026c7018403221608f401281afa16e1804307854b078506b60cf81ad048a31ac8229053000906b60cf824520a600147e281aba08a319a0cfc1ab033e345a0d5c8130f92378c0cf81a199c63e640c58de6833f204c3e5841d033d062e127818a833f1d9c0e18072832f05248bd40678062019a0c9c23900bd064609e8ed2831b00c46ba904f1f32093c75e8da483173af46954189806213846608dae830f42844024035840e1f243e98de30ef2379c12782950742065c06d8f33006a00dc84581db1c3e07cc2f04181895e3bea0bcc3ed190505668ab815882e300c42f58c8482cb01a480f41598d12165c08a41579af629e46c84153846e457209dc4150b1602e207cc0f91afa0e9c6b74117813209040a18b4a822b1a2474f41138c92192c1ef410f98ea31ac53c8eb318f104362188bd31d1d04266e382530e8d0416006900c81f30e8c8cc40f58bfa2b7a039c073202502c621880b081e70c4410b40ed849e03962a6905c8157056c1278f488017002c05540e38016191a06fc00b1ef1035e005838081ab) (q (ReplayFast.packedGroup 6 0x1b7472582f706ea044c0d88b9701e22ba46cc41b784c63caa0dac52b08c506ce1c9904a80bf08cc02f40ed882603b20c6c42708a90036006818c8093310402440578132015a029c58f00a5011e1a38046835f09dc50c41ad804615020d5c0071f61068601283c282f701c40f240df81be05ea0cfcfed0cb62e6a0cbc26f0046046e08d81da831b112c066400f942627ac50a8a050cc21b9c00741298252284a0c4c5930319061e1cd80d3053903360668466810b02140c3818922e2356a0c9c05d22ca33ba0c7c18f1a0635440ae8d26831f0174676815f19c502160428db91ac1062628b850f1ab1061e28f8d6b0a26358a0bfcd231c9e33fa0bccd970a1e36620bac80b0cba0772077c05501dd05c64fe8055195503ce0798d9e82df00340ed4165865e27b20acc7fb13d9054e0a98a0682af3b7c6c44153947a1bac520412f83a2367a096c9cf06ee2732094ca110dc62852092d0b11efa13f42ee40bf817e3622089c19b033a0a7205fd149017e3342081c6cf0a5e1ca207ccbb717661bac5c440f594da446c56040f3999e36b40b88da681e303c4289850d1b4d03c66d085191b59021628a808481cb00a42168bf30e9a024a062c0dd00523f82061c39f209503066918cff1ae636640908c19201502ee0b0812d005502463ba87730ece378c837408b8ee20f42029c23701e5012620b8239009204f40454049882e064a003c159000d00ae28b90cc800f00242bf80531e9a105c12580250222001c78d832b029602e48088d89005634646988d131a6a145c0488ce48057014c0248f4d000e052c012824b065640441e98009005615fc20b80b91e36030c0604049804a381c6238e51009202ea061cd890ca60b6416382d30bfe18243278c2918ae05d415a8eeb02be2b5c568832515c503060298007004a092c1958f1b082e15fc75d805f216e174430886010c1e0312029c053006502fe0928ca480cb0934112405d82c205fa029c00919fe001c0298533082600242bf805d095230b40a08077018215fc1198f2b0ba216ca02ec0310852017400380530a66008c01780090afe02fc10e80651b1200b40a68153018330ec7d140bf882608cc79582c901da093c2e88f6b017e07dc25284a703be30ec83840a5803e44d203acd99193e3cba032c21b043a01d2029c007005e00246a68cff00ca366401881611fba1d4c3bb812700a6435410d90111b3d01d61128d8880bb00246b9800918fa01d402e80a5001235342c983f303f603744e189870772315202ec0070a66001c2098075001215fc2c983f31bda1cdc04f8cff141a10a402e80b91b3101b60978d4c80c735347ee8d9880c305bc4014053803e2f42003c007007f405c017c0091ae5001e0048d970022001c0198f2b049e0fd46f34007800e092c7038f4d004a105c132802f0146065c09e805e805f092c20b904d1e9a15fc75e8ee304c200bc10840078012365c1258e071e9a009420b82650afe001c0518197027a3af42e8806300ed001e2f18e070022002404b8d4d1b3e0ea428e8ebd049e00bc0038d22806b0dac890403380123312015cd8901f243dc69e401199fe00260088103001200cc01580111d2a088c67d8061006600440158f311d2a00d410d806d078230140dd8054806b03c467b402b802200d400483ed17b500261f6841d087200cc74a801b00560fb4037841d0f921f346f187b700121cec6f3900502263a2401f826703ce030c1c382eb057a40e47f1403580220fb420e8bf1006901162c18e44806b00440198f31006a01140194035802200cc798806d1a0a3e8402a81290009004601a80c10022405c07a40358182004407a801118ea055c63c85930022014c6418033083a04cc01a405381ca03040198f8700a5055e0088c7501ca0304019822f0b16084c1278e8d1bcd039606080110066088484c8c8281830044633406d818203940368e131b4901b680b80e500da03040198e8b1ae903d67098c8481cb3404060c03320ee01b6008806d18fd01a610380f4802300cc00880c100d2018407281330dad0396008809d0062081c73e824f1e12413a060c0330022107460283eb003e2f8c80a813500aa04cc093821b1a021b5c0c380048103103c0554011806601a4040801100aa04cc0938d6f000a44fc1664081802233da030c06902f200ca008c011006610741f580c0806b08842fc4011802200d47098d048003004401a80330002384c0304011806a0394008808081eb027473e40118b76081c01180330002049c02a8005095202747c98011221a10cc046408181ca00cc0408133024e01540028157006a0fac07a41298a663c6207ad0430f92378c6e3907519f503960408033026a015409990751b15020601a800180660fac27090430002406a036d05b006501a65f1803280c304d46874035806600d46d788130f961d0c6829025049e162c0de8212806b0fac84c803500662fdc022c13319f500d601980f517ed00ce0c7803500663332021c413213d00ce0c4803107d6010c01a803320423322019c18907d600cc25184310a4a01b2019c189006200d401984e1199900ce80b8189006200d4022804307d60184019854d209e093c810905d19a9018680b804307d6062420e901f0f921edc273854d1bc6379c1278031006a0114810806120ba32ea030c18900860fac20e901f0f92) (ReplayFast.packedGroup 6 0xf1409f86a70e4e3e54124837080a3055c6c480071ae63674662821d003e01f43a08de3006f35cc6e38cfe8037316c03d400b8012360a001c02f009e014400580030036028c86c803680a3000c7b0801b8012006a025c80700c9006e005802b0006367c63e8cc504423a543a08de30e86006c67f809f01aa10b42aa85351a4605042c98f1c80170024005403782e6063c4da400b99fe000c015800b004635340b090050e9e1d0c01b808b012100de6a68e6f1989002e01580031b3e3c2c66282210096008c61c8c3b1f32367407480851e16331429a8d8900a2348c0a08063028236242c580311e1633142168c391876002c01b800d003e04cc55884ed1fad018e0998ab480a32d9c3a08bfc80970fa47858cc5187230ec02580751a45012e07480bb011a00dc035400b80a2008c0a08167001603ac07640379e0e05a40748533185a008c0d29133011a005c01b804b033e018a05dc0e90a6630b43cf808d020902b60598b2481233dcc0a2817303263b6c056408d840614d40a084a902ce439473d81691c8d000e001804f8012366a005c0e90a6e03ac0df81c7077a3c447ab804f019e4392001c0090056002c046800280c7125c0318494800733fc6cb849b18fa07ec11880710b260fcc3df8b391b3a087c75e858b1b12093c7718eb301ca0c146918003098d0236005802b1b2e023467f8d971a9a144424d842d02c202ec6c482471d66348c0b981190122065456c826902fd023667f8097093610b4038806da2163624344821f206236742c5910b04623d641968b5280c7110c066400b8012002a021c0431b8d002e0c4802b1b2e367c662822119fe00c400580631bca01b2005ccc519fe088424d800b009a3624070806f80de378c41e87971bce348c2bc808c801703840748023006210940378c391876378c3db883d0f2e379c8028d230af2093c276800b043227a41f3831507d215348728b9b0cb628e2076c5770425035663e8cff21263532069c2c304c5013609c8df7009902ee0b087e0815b3c6c0c9817315b1023612780128117086c10f8abb1b11021601d831b045e0ac41e2877f14962cc412f80d703322b62032c57b04a610bc28180af0aca1702021c75702f5006600c802b80123662002c0051ab5006600c802b0826021400480450dc2001c2c88c0b1b3a30ec6b986c10752010c03280ac808735cc1d48d9d0dc210ac3608cc50086348c093808d17222b140a383d28087145c89584a102be1f043b94019810a002437080450a2e00ac0038d9d0d82010c6c483a7003233fc0b0808a8033002404286e10a2e00ac0038d9d0d82010c6c483a70031010e0038d9d085630ec1328059217e160c2c084f71a463914021402b810a00240698d89008a1b8429c80071b2e035409880bb048a31f467f816121263f7c01540bb9b2e04c46628eb70fca1de405d8cfe81a7002404280450dc214e4069800701ab145c3708d731b3a0ea4360801881a701143708539010a145c00480070486034c3608d9c81a71b8400c8bb7074238f47b883c710120a5a042c0450012021439f84131852060c0038433177902163708539010a001c6af86c100322edc36e8f951c7a3dc45bd8bb506460c346c440ad87a62e4411c81fc80cb01940a7824d1f7e06a2045c08b21ea0cec573408b95ee022c5c8408d9f2a082c7b88218808b1b842c88c0b000100665db90f51711000600084171e9a375c09e805e8003000400380450032008c13782331e560e54102826303b63eac161864106a20ad203bc0f900ee1bd43768bc880ef03e45c886e9171900660228007000238f404f826f04663cac3388395040a098c16a82d7058601dc70c8153011a3fbc0768019015a0352046c26f0ce208cc0468e3307ae0772046c26f20ea0d5c0464077869616e200dc01b18f9011600080450d62104c0038585206e10cc03b4045847e000402280d31b2609bc79586711c4e38cc0ee918704f227740b28a0681a7011411f83c120f204bc079408d82e2267a022c23f000e000471e826f1e5619c402283c1035e389c71981dc808b09bc3388f2b008a389c35b8e330c623c8c13c8152808b3cac2c2823f0c2601140a9827903b600640ee40458b0a184c3568e4102ea00640ed400f95821ba456240018002104c2c282330b690006000800f008a16e400390a71e550116003800f21ea08fc2d885490a7e0e6c0228007047e16c429f808d0012425c6df408d800e08fc2d8853f011a081c873812c811b164c1f98128808b0a3404e83f31471003e0228233001d010617f8204801f00040078189000e16c42a4826f1e560e54020400f8b62001c2c890790b260fcc046829d0536073c7b8800e811b16c483c83f3011a001c29f8a3904f23caa046c5b10a92430440580d301e202340c340f1800e16c42a48e4b05820b0c0db408d82de41e42c983f301e602340d881a70a762a92046cb97170a1bcc5d24045882e092c8524001849242bc8608001011a0b5c169800701e206da000c2490b62151c0008225029a011453e4001800e000408d81af1e55046e00082491bae03c40cb81888227046c13740019e8e375c0788189000e164436e81131c1600046cf41138492375c07881890b6215244a28e4a81e309242d880070a7e375c2a483c120f2164c1f982590dba03c432e8e0b01e503c651c83c1225a))) (q (q (ReplayFast.packedGroup 6 0x1040ed405f8bd2408a02ac099047a06b2028c149153501360698fba80973cac140805e809310540a58e651ae218ec29484a3086202e4747807d01c5011e35385e90795011603987b88007088c001402d9c361d02006c1310a220032013cf4d0046021c0aa400d82c2034441440039bb60fe40264001805e00240018001001e008c0228cff00063c2c66285350002001c0138221005a3624035801f02663664060801b0282056c7238f070e120034100402d804600b43bf89450b9e097c0a685350d520f14392864d01ae391a022c02d001e17bc209858504663cac0d58fcb05fe098c2a4854705ae0b0c77e83091f75000e0048002806f088402580788007000c04b80211f3a000c01080972106000400780e90a6e0c9c7ac813d014e00d6300860f0a960682007c5f5000e17ca001c003000e367461d80e9000200b467f85851e5608cc0118fcb05fe098c1618f9907d22e6a001c0010bde000400185f51e7a348c6cd8d97198a33fc091822100c9000e00085f5198a14dc6cd8d9719fe3664110800f1b120f1403787810005003e24d84290062088409c804d00f6006c3a4874109da141c3db83e721f2158c4f440038046162c11790670efe4654127826104e2037c0fb8e47069e076a000c003000201140018007004600043708f2b04de08cc29680411ff6076c089880b00ed000e0048d730006008404b908300063c2c0078db700021b846c486871e161ae401a400f8006025c0078021210500d604b8a3e801f000c04b80011e161b846c486b92279000e67f8d9b198a00d4000800f0a5a03a401d8037029a011c89780550006267a023c2212146018c3a081c11bc6454201bc0350002003c89780370d06365a01bc2212146007c3a08e7f1bc615e46cb80751a4500d66628001001e36241d2821f0d0a14b401a805500f61d243a085070f0a378c2ce82750ae2054401b403580023624342800f0dc20e9401a84a30a5a03a45fa816b0282059c0859105164606fc1c685b916e60b6c17e8133062e03d47808ac2806b1ae40ab8049147d003e6cd805101d2003c01a804700ce3344299814d16d6071c1c8802301bd019e85180550e82267c6ef814d1b6a3ef46974035801e03a401a8cc5027e08844c489dd133e02d40598a1b13da190c1a68359169a452c0e3406380c60d8471c8a4b015a29fa031ca5716a62b0c059835916e100d600780010dc236241d2821f0d0a33140998a0713ba28fc4cf81411f71003e02880e9000200ec6cb8533001e00d43428d89029a3314001c67f0d0a088485180550e92292455a8a7f0f0a1bcc54f827304ea06941a3825105d6297454b8003060d00d62998047029a00d46528cd30152058c2508031200a3d4c3a785790ece03ec1829194806b1b841108055156a2b0c53f8361006a2a7c06186ed1589011e6c48047003e0302023cca500ce334a007c0511b2e003c66290a30e82378c8a88e86801f00040288d970a66003c6c481331989003e0a086e1156a003c56186f30dca2a7c56281a51c3a434a007c1410dc2003c6c490a920962b143768a9f034a0d2c869400f82821b841d2821f153e29fc0d281b321a6011c00740519b3603a4000805102220202028c0010d06014425a80e90dc2262451f806d0d720da4031815880a312d407480011b361a0c02880ef00da06c40cd81791a46327c577405180a204fc00080e90103366c341806d026a3312036c4b50dc229245618063155a02dc0bc8d9909e23312031c6990c764512028c4b500021b846c486b90d0e0e9476f8049820e2b0a001c7a10ebe19ba000c0091ae6000c04b80491b3e000c78580011b2e025c29780e9204e025c6cd8cff1a4601c4214849f00d9000e6b98cc50006000402880631f8e4502031c051000204740ab4051800600040288d9f1f8e104c352852921563624691801f2016001c04040519b3e000404280030d4e14bc1e287270da613a40be80e91b2e33fc0038d9d0d4e1cac32d8a67063600ec12980230492018c1028c1100a22e6c0ed80c9069e07ba042c0031b12087400380a501031d046f18037806e3672035c2211e7a348c09080658d9e14bc214801b00f6056c3a08081101d000e6b98cc5000601946ce8d9b19fe140c057854303ee44ea032cd9b1b12367467f821d00ca044403d804b80961d22032c2530af60874099801f014a2a2c53f8e770e92083c3c29117152d018e5b08b5d149a148c17387f30ec6389415c405b9cbe166a001c003000214b42c58d9f0d9e016c0318db719a235fc684842901561d0485140638f5602e40ce84db1e75016e2c584310d9e3cf462780650bba098403187ab00b6056c0358c0b0346301c5f6822100aa006a031cf3d0d9e14b46db8cd11afe314c68480bf00c608844dd815b003501f60da858880eb3784063406b82da14b40868431024a39ec32d8102800700042c580031b3e0f14032835d1e7501962c5852d021a10c43678c4f078a175c2ee8e470206156c0b6865b0c2e15da001c431096a10642c580a10006097c1308c391b3e018e296810d0d9e02c41e4913705b5000e2c584ca8003000c00080970091014611b906a80030024001805118b20002028c0e9000e014403184130a6e0c241e2814d094e40d489440638a6e014420986a52156017a028c0511b32365c691915319fd014629b800700a2) (ReplayFast.packedGroup 6 0x21a001cf5b004a000c0028b21009900167ad824b004a3c6c7a6814b1c0e105c02580a28003007400080050012414c02740098002043c002c0810016001400d842f004615ec035806e800b002c02e8009003610bc0028d131efe1da43b58753001a3c14032400d8002006c122817b011900160058001096a0014804805702a9002e75980a501020004005800d048a013a006ceb3014a020400580231d660294040800b001a000c7a6826f020210cc065400d812e0314048400b800212d42c886890016003c002c0050115002e000800b00423fc404c84030019003e8048099040e00c2006c01b004e0fa47a18f348017006c7fc808a800b03140154001802a00140528001005e002c3fc8de3003d002e00d80030b36003c00680230121000600280a50036000c000800b005e005404b8f4b0e9e39740094015800a000c01a400b800a0294017805b0035001600a801b0016094c00b8eb30032344c0118e4f0009006675980150036002c1298dd700da00647278090802f3acc00a802302fa006c005805d20061d3c3b38015004605f402e80091eba01ba00ac0151d6601ba00ac00b093e010c00d400b8036002c0a1814900ce01cc24f80a9170e1dac00a400b803610bc0388f4d001615ec00b80730032018c03a80291e8a3d4c3ab802d0125005e00d8f4d001615ec217806b0161005600a817b00150056033801700ea393c1278014804f0074013802280633acc19390f11d5203f432090b902ee20e44c58a09030a26e2013c22b0112100c0138ebb049e164c79a4027822e0152011c04f002f007400180170496381c7a680250b0a3aec1378041069e09e47544017803a006400184b51e9a05541258e07004a161475d826f0046010412b827901fe3eec00b82c50071008e11c8a4500420914013401d800e00ca00cc52d000e0064019807d0036105c217804f0af60074057808b013603a406c902707d200c4789804500dd007600d8019000e00cc20b804f0af610041fe852d0046056c0b5801d00dd008e28286bf0319007624f801b02f61dac7bf40198006001c0198019005e02bc011874f1cba1d9c00e8239006e01bc8cb8f36806f04f47398190806b0094026401d800e00cc009801c8033001c019809b1c05001e00380811fd6006400fcdc70035006600180790032001c04040199f1a006400f808b005e013c2bd8e6f0e82378c7ec8de700de093c8a78034805b41a4033402380363d2c0174019800e02047fc801a800f001c7c38018800f00640018079049e001c00f825300b200bc027842f0af6089c12e8f2922261024201840f0b1a008c0438f75005a0294187806e804701ec2998e4509be01fc8178111063201bc6e88c970a0a029a00cc007003610bc75287510f763f9a00ac2371c19001e0458015000e01e400c80a5002a04cc03d8001014a03a4217826500b2027411f80231f0e081c78a8f3300be0fa48458f210aa2039c04281db0a8641e43dc87bd055a167c3d488070e5e44e42e28575060a1bac3718342803300040478015010e00641f480f701cd0066000825904ca016400380d903f2014c7d386df04f6011c00c40158036013c00f85bb002a022c00f8037010e3dd40528f1500d20fa41278f34806f15ec0478035814a455c2e6401b800601e200ac001006e01da009c04f0b3601e2007c0a10b360232001c007009e003c0019017212200ba001c0130066000c296800f00f601f400a9017005e07ec01484290036012400ec0510149006e01480870b1610a400d806f0152127c08f8f6480371004030802f010e3cf40b5813d225e021476e80a50d721a0c00d4013a02e003c0018033003a00a401d8081005e037409d8087025607ec01e87390e6e1cf43b38de30f6e1ddc1fb8ff300de02140c0845b0b2627a2001c02b085a00fc007801d005200ec01a80331bba01bc80b802f013e3b2c11081fb1bf61d043a280950742162c6f1873b049e3b1401e815b01b6004c0e280a50a1614cc0018086806b10b401f800f00523db401781fb1ec2021c02480a51d6600d2024c21f1dca3daa01fc00f003a00a4015808101ba424c3a8873b007a07ec01f40359b2a01ba00dc083026e087c1d28b32801f003c04540158a5a10540a58049031602d2007c04f0062405c000802f010200d4019801f0442398c0938995003600543a0802b02b602f425784191d4e003c05b4035a02e00bc0008081006210a40278021006a021c8bc806f1d66029410f83a31dca2bc205bc40308020ff429280310852378c3db90051bce056c127811480d701c424f815d07f500d67ad858b04623af47718f1b006a3e1202ec06b00b902d620a80b880c700040314015802a01ba059cf5b014901061378f2b00820132058ceb300cd01ae0ae806a815f0004045404d8b0a08cc1378f2b1f960e5402640ad843e0eea016c02d201d00de0318037012d006600c808480bb0174002406b82c201aa055c06f1fea022a004c0092179029e0048c9e814b00246c440a18012357a04bc009191102460048dba811b00246ae408b801231f2043c0091b2d02160048d9e810300246a6407d801230e203dc009187501e60048d9c80ef0024645407580123602039c0091a7901be0048d2280db0024699406b801234c2033c0091a3101960048c7080c7002463b402784de3cac0138041869e)) (q (ReplayFast.packedGroup 1 0x99400380af0036001400181090101001e002801b015a000a002c02f00020074012823d16423a5c78d859301560202001c04f000e00cc00180018002) (ReplayFast.packedGroup 0 0x22000400e80b3000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25374 : (runProg 6 (evenMask 217) (s25374,get4 s25374 0) p25374).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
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
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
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
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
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
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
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
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h34 h35 h38 h52 h56 h71 h74 h82 h85 h98 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s25374 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3817,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z1016 82),(R Z4847 u8 8),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u101 Z1891 101),(R (R (R Z6130 u34 34) u71 71) u98 98),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2931 121)⟩,⟨⟨Z287,Z4128,Z287,Z287⟩,⟨Z1237,Z5099,Z1237,Z1237⟩,⟨(R u108 Z2263 108),(R (R Z6843 u34 34) u98 98),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3169⟩,⟨⟨Z654,Z4460,Z654,Z654⟩,⟨(R u91 Z1429 91),Z5326,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2430,(R (R (R Z7131 u34 34) u71 71) u98 98),Z2430,Z2430⟩,Z3295⟩,⟨⟨Z780,Z4724,Z780,Z780⟩,⟨(R u27 Z1564 27),(R Z5703 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u101 Z2732 101),(R Z7662 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1111,(R Z4875 u8 8),Z1111,Z1111⟩,⟨(R u37 Z1961 37),Z6284,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2949 57)⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z4204,(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5151,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2291 37),Z6921,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3196⟩,⟨⟨Z679,Z4528,Z679,Z679⟩,⟨Z1503,Z5431,Z1503,Z1503⟩,⟨(R Z2458 u44 44),Z7347,(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3311⟩,⟨⟨Z808,(R Z4765 u8 8),Z808,Z808⟩,⟨Z1606,Z5780,Z1606,Z1606⟩,⟨Z2784,(R (R Z7754 u34 34) u98 98),Z2784,Z2784⟩,Z3593⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z3980 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1135,(R (R Z4900 u8 8) u56 56),Z1135,Z1135⟩,⟨(R u57 Z2070 57),(R (R Z6550 u34 34) u98 98),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u10 Z485 10),Z4292,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u91 Z1379 91),(R Z5187 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2351 u38 38),Z6987,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3219⟩,⟨⟨Z701,Z4588,Z701,Z701⟩,⟨Z1521,(R Z5477 u56 56),Z1521,Z1521⟩,⟨(R Z2537 u81 81),Z7429,(R Z2537 u81 81),(R Z2537 u81 81)⟩,Z3372⟩,⟨⟨Z826,(R Z4787 u8 8),Z826,Z826⟩,⟨Z1646,(R Z5857 u56 56),Z1646,Z1646⟩,⟨(R Z2829 u56 56),Z7835,(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3663⟩⟩,⟨⟨⟨Z187,(R Z4044 u8 8),Z187,Z187⟩,⟨(R u85 Z1189 85),Z5073,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z2193 u44 44),(R (R Z6721 u34 34) u98 98),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u57 Z3106 57)⟩,⟨⟨Z596,Z4384,Z596,Z596⟩,⟨(R u27 Z1397 27),(R Z5243 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2378,(R Z7056 u71 71),Z2378,Z2378⟩,Z3264⟩,⟨⟨Z733,(R Z4660 u56 56),Z733,Z733⟩,⟨Z1541,(R Z5568 u56 56),Z1541,Z1541⟩,⟨(R u52 Z2649 52),(R Z7467 u104 104),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3437⟩,⟨⟨(R u82 (R Z933 u81 81) 82),(R Z4811 u8 8),(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨(R u35 (R Z1787 u33 33) 35),Z6038,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,Z2858,Z3743⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3830,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u82 Z1029 82),(R Z4857 u8 8),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u101 Z1896 101),(R Z6150 u71 71),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2935 121)⟩,⟨⟨(R Z296 u69 69),Z4152,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1242,Z5107,Z1242,Z1242⟩,⟨(R u108 Z2267 108),(R Z6860 u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3178⟩,⟨⟨(R Z666 u69 69),Z4476,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1470,Z5377,Z1470,Z1470⟩,⟨Z2434,(R (R Z7146 u71 71) u104 104),Z2434,Z2434⟩,Z3299⟩,⟨⟨Z787,(R (R Z4747 u8 8) u56 56),Z787,Z787⟩,⟨(R u27 Z1571 27),(R Z5734 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u101 Z2740 101),(R (R (R Z7689 u34 34) u98 98) u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3874,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1123 85),(R Z4882 u8 8),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 (R u35 Z1971 35) 37),(R Z6320 u104 104),(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4228,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5155,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2311 101),Z6927,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3200⟩,⟨⟨(R u10 Z683 10),Z4544,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1507,Z5445,Z1507,Z1507⟩,⟨Z2465,(R (R Z7359 u34 34) u98 98),Z2465,Z2465⟩,Z3315⟩,⟨⟨Z813,(R Z4769 u8 8),Z813,Z813⟩,⟨Z1626,(R Z5803 u56 56),Z1626,Z1626⟩,⟨Z2795,(R (R Z7760 u34 34) u98 98),Z2795,Z2795⟩,Z3599⟩⟩,⟨⟨⟨Z173,(R Z3996 u8 8),Z173,Z173⟩,⟨(R u82 Z1139 82),(R Z4917 u56 56),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u121 Z2102 121),(R (R Z6559 u34 34) u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u91 Z541 91),Z4308,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1383 91),Z5191,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2358,(R (R Z6996 u34 34) u98 98),Z2358,Z2358⟩,Z3239⟩,⟨⟨Z711,Z4604,Z711,Z711⟩,⟨Z1529,Z5485,Z1529,Z1529⟩,⟨(R u82 Z2585 82),Z7439,(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3378⟩,⟨⟨(R u82 Z920 82),(R Z4792 u8 8),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1651,(R Z5870 u56 56),Z1651,Z1651⟩,Z2837,Z3689⟩⟩,⟨⟨⟨Z191,Z4068,Z191,Z191⟩,⟨Z1203,Z5082,Z1203,Z1203⟩,⟨(R u108 Z2250 108),(R Z6745 u71 71),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u108 Z609 108),(R Z4408 u56 56),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1401 27),(R Z5273 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2382,(R Z7070 u71 71),Z2382,Z2382⟩,Z3270⟩,⟨⟨Z753,Z4676,Z753,Z753⟩,⟨Z1545,Z5600,Z1545,Z1545⟩,⟨(R u52 Z2656 52),Z7478,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3446⟩,⟨⟨(R u27 Z954 27),(R Z4820 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1818,(R (R Z6062 u34 34) u98 98),Z1818,Z1818⟩,Z2900,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3843,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z4865 u8 8),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6250,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z322 u8 8),Z4168,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1246,Z5116,Z1246,Z1246⟩,⟨(R u108 Z2271 108),(R Z6889 u71 71),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3183⟩,⟨⟨Z671,Z4496,Z671,Z671⟩,⟨(R u85 Z1482 85),Z5403,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2439,Z7296,Z2439,Z2439⟩,Z3303⟩,⟨⟨Z796,(R Z4753 u8 8),Z796,Z796⟩,⟨(R u91 Z1585 91),(R Z5749 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2753,(R (R Z7695 u34 34) u98 98),Z2753,Z2753⟩,Z3570⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3880,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u85 (R u82 Z1127 82) 85),(R Z4888 u8 8),(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,⟨(R u101 Z1998 101),(R Z6462 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u10 Z462 10),Z4244,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R u82 Z1344 82),(R Z5168 u56 56),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u101 Z2320 101),Z6940,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3204⟩,⟨⟨Z687,Z4560,Z687,Z687⟩,⟨Z1512,(R Z5460 u56 56),Z1512,Z1512⟩,⟨(R u108 Z2473 108),(R Z7372 u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3337⟩,⟨⟨Z818,(R Z4777 u8 8),Z818,Z818⟩,⟨Z1630,(R Z5813 u56 56),Z1630,Z1630⟩,⟨Z2801,(R (R Z7767 u34 34) u98 98),Z2801,Z2801⟩,Z3616⟩⟩,⟨⟨⟨Z177,(R Z4012 u8 8),Z177,Z177⟩,⟨Z1156,Z4981,Z1156,Z1156⟩,⟨(R u10 Z2124 10),(R (R Z6564 u34 34) u98 98),(R u10 Z2124 10),(R u10 Z2124 10)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u91 Z554 91),Z4328,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1388 91),Z5211,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2367,(R Z7010 u104 104),Z2367,Z2367⟩,Z3246⟩,⟨⟨(R Z718 u74 74),Z4620,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1533,(R Z5503 u56 56),Z1533,Z1533⟩,⟨(R u52 (R u35 Z2600 35) 52),(R (R Z7448 u34 34) u98 98),(R u52 (R u35 Z2600 35) 52),(R u52 (R u35 Z2600 35) 52)⟩,Z3385⟩,⟨⟨(R u82 Z925 82),(R Z4798 u8 8),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1655,Z5966,Z1655,Z1655⟩,Z2842,Z3694⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4084,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5086,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2255 108),(R Z6785 u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z618,Z4424,Z618,Z618⟩,⟨(R u91 Z1421 91),(R Z5299 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2398,(R Z7076 u71 71),Z2398,Z2398⟩,Z3277⟩,⟨⟨(R Z771 u71 71),Z4692,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1550,(R Z5648 u56 56),Z1550,Z1550⟩,⟨(R u52 Z2663 52),Z7638,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3463⟩,⟨⟨(R u91 Z980 91),(R Z4839 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u52 Z1837 52),Z6082,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R Z2909 u104 104),Z3763⟩⟩⟩,⟨⟨⟨⟨Z35,Z3860,Z35,Z35⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R Z4870 u8 8),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R (R Z1957 u98 98) u104 104),(R Z6262 u104 104),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,(R u121 Z2945 121)⟩,⟨⟨Z391,Z4184,Z391,Z391⟩,⟨Z1250,Z5135,Z1250,Z1250⟩,⟨Z2276,(R Z6895 u71 71),Z2276,Z2276⟩,Z3192⟩,⟨⟨Z675,Z4512,Z675,Z675⟩,⟨Z1496,Z5409,Z1496,Z1496⟩,⟨Z2449,(R Z7335 u104 104),Z2449,Z2449⟩,Z3307⟩,⟨⟨Z804,(R Z4759 u8 8),Z804,Z804⟩,⟨(R u91 Z1592 91),Z5774,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R (R Z7743 u34 34) u98 98) u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3577⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),Z3885,(R (R Z139 u71 71) u99 99),(R (R Z139 u71 71) u99 99)⟩,⟨(R u85 Z1131 85),(R (R Z4894 u8 8) u56 56),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z6538 u34 34) u98 98) u104 104),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u10 Z475 10),Z4264,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u27 Z1365 27),(R Z5179 u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2342,Z6976,Z2342,Z2342⟩,Z3208⟩,⟨⟨Z691,Z4572,Z691,Z691⟩,⟨Z1516,(R Z5469 u56 56),Z1516,Z1516⟩,⟨(R Z2485 u104 104),Z7387,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3352⟩,⟨⟨Z822,(R Z4782 u8 8),Z822,Z822⟩,⟨Z1636,Z5851,Z1636,Z1636⟩,⟨Z2805,(R Z7807 u104 104),Z2805,Z2805⟩,Z3644⟩⟩,⟨⟨⟨Z182,(R Z4028 u8 8),Z182,Z182⟩,⟨(R u85 Z1176 85),Z5065,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R Z2168 u74 74) u98 98),(R Z6626 u104 104),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,(R u108 Z3090 108)⟩,⟨⟨Z560,(R Z4356 u56 56),Z560,Z560⟩,⟨(R u91 Z1392 91),(R Z5218 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2374,Z7025,Z2374,Z2374⟩,Z3259⟩,⟨⟨(R Z723 u74 74),(R Z4636 u56 56),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1537,Z5507,Z1537,Z1537⟩,⟨(R Z2642 u116 116),(R Z7462 u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3412⟩,⟨⟨(R u82 Z929 82),(R Z4806 u8 8),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6006,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2854,Z3716⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z4108 u56 56),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1233,Z5091,Z1233,Z1233⟩,⟨(R u108 Z2259 108),(R (R Z6829 u34 34) u98 98),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u121 Z3150 121)⟩,⟨⟨Z643,Z4440,Z643,Z643⟩,⟨(R u91 Z1425 91),Z5315,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2417,(R Z7115 u71 71),Z2417,Z2417⟩,Z3291⟩,⟨⟨(R Z775 u71 71),Z4708,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u27 Z1554 27),Z5677,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2700,(R (R Z7649 u34 34) u98 98),Z2700,Z2700⟩,Z3475⟩,⟨⟨(R u52 Z999 52),(R Z4843 u8 8),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u37 Z1885 37),(R Z6110 u71 71),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2917 57),Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3818,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z1018 82),(R Z4848 u8 8),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u101 Z1892 101),(R (R (R Z6131 u34 34) u71 71) u98 98),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2932 121)⟩,⟨⟨Z289,Z4140,Z289,Z289⟩,⟨Z1238,Z5100,Z1238,Z1238⟩,⟨(R u108 Z2264 108),(R (R Z6845 u34 34) u98 98),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3172⟩,⟨⟨Z656,Z4464,Z656,Z656⟩,⟨(R u91 Z1430 91),Z5354,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2431,(R (R (R Z7132 u34 34) u71 71) u98 98),Z2431,Z2431⟩,Z3296⟩,⟨⟨Z781,Z4728,Z781,Z781⟩,⟨(R u27 Z1565 27),Z5710,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u101 Z2734 101),(R Z7664 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3546⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3866,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1115,(R Z4876 u8 8),Z1115,Z1115⟩,⟨(R u37 Z1962 37),(R (R Z6309 u34 34) u98 98),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2950 57)⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z4212,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5152,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2304 101),(R (R Z6922 u34 34) u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3197⟩,⟨⟨Z680,Z4532,Z680,Z680⟩,⟨Z1504,Z5432,Z1504,Z1504⟩,⟨(R Z2460 u44 44),(R (R (R Z7354 u34 34) u98 98) u104 104),(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3312⟩,⟨⟨Z809,(R Z4766 u8 8),Z809,Z809⟩,⟨Z1620,(R Z5783 u56 56),Z1620,Z1620⟩,⟨Z2790,(R (R Z7756 u34 34) u98 98),Z2790,Z2790⟩,Z3594⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z3984 u8 8),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1136,(R Z4901 u8 8),Z1136,Z1136⟩,⟨(R u121 Z2093 121),(R (R Z6552 u34 34) u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u27 Z518 27),Z4296,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1380 91),(R Z5188 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2353 u38 38),Z6990,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3232⟩,⟨⟨Z705,Z4592,Z705,Z705⟩,⟨Z1523,Z5478,Z1523,Z1523⟩,⟨Z2541,Z7432,Z2541,Z2541⟩,Z3373⟩,⟨⟨Z827,(R Z4789 u8 8),Z827,Z827⟩,⟨Z1647,(R Z5863 u56 56),Z1647,Z1647⟩,⟨(R Z2830 u56 56),Z7836,(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3665⟩⟩,⟨⟨⟨Z188,(R Z4048 u8 8),Z188,Z188⟩,⟨(R Z1199 u71 71),Z5074,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u108 Z2197 108),(R Z6732 u71 71),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u108 Z598 108),Z4388,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1398 27),Z5247,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2379,(R (R (R Z7058 u34 34) u71 71) u98 98),Z2379,Z2379⟩,Z3265⟩,⟨⟨Z739,Z4664,Z739,Z739⟩,⟨Z1542,(R Z5582 u56 56),Z1542,Z1542⟩,⟨(R u52 Z2650 52),Z7474,(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3439⟩,⟨⟨(R u82 (R Z934 u81 81) 82),(R Z4812 u8 8),(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨(R u35 (R Z1788 u33 33) 35),Z6040,(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,Z2887,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1032,(R Z4860 u8 8),Z1032,Z1032⟩,⟨(R u101 Z1898 101),(R Z6158 u71 71),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2936 121)⟩,⟨⟨(R Z297 u69 69),Z4156,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1243,(R Z5111 u56 56),Z1243,Z1243⟩,⟨(R u108 Z2268 108),(R Z6861 u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3179⟩,⟨⟨(R Z668 u69 69),Z4480,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1472 u21 21),(R Z5378 u56 56),(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨Z2435,(R (R Z7149 u71 71) u104 104),Z2435,Z2435⟩,Z3300⟩,⟨⟨Z789,(R Z4749 u8 8),Z789,Z789⟩,⟨(R u27 Z1572 27),Z5737,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7691 u34 34) u98 98),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3564⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3875,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R u85 Z1124 85),(R Z4883 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1972 37),Z6332,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u65 Z443 65),Z4232,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5156,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2313 101),Z6931,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3201⟩,⟨⟨(R u10 Z684 10),Z4548,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1508,(R Z5450 u56 56),Z1508,Z1508⟩,⟨(R u108 Z2467 108),(R (R Z7360 u34 34) u98 98),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3316⟩,⟨⟨Z814,(R Z4772 u8 8),Z814,Z814⟩,⟨Z1627,(R Z5807 u56 56),Z1627,Z1627⟩,⟨Z2796,(R (R Z7761 u34 34) u98 98),Z2796,Z2796⟩,Z3613⟩⟩,⟨⟨⟨Z174,(R Z4000 u8 8),Z174,Z174⟩,⟨(R u82 Z1140 82),(R Z4962 u56 56),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u121 Z2106 121),(R (R Z6560 u34 34) u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u91 Z544 91),Z4312,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1384 91),Z5193,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2361,(R (R Z6998 u34 34) u98 98),Z2361,Z2361⟩,Z3240⟩,⟨⟨Z712,(R Z4608 u56 56),Z712,Z712⟩,⟨Z1530,Z5487,Z1530,Z1530⟩,⟨(R (R Z2588 u98 98) u116 116),Z7442,(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,Z3380⟩,⟨⟨(R u82 Z921 82),(R (R Z4795 u8 8) u56 56),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1652,(R Z5871 u56 56),Z1652,Z1652⟩,Z2839,Z3690⟩⟩,⟨⟨⟨Z192,Z4072,Z192,Z192⟩,⟨Z1206,Z5083,Z1206,Z1206⟩,⟨(R u108 Z2252 108),(R (R Z6769 u34 34) u98 98),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u108 Z610 108),Z4412,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1402 27),(R Z5281 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2388,(R Z7071 u71 71),Z2388,Z2388⟩,Z3271⟩,⟨⟨Z754,(R Z4680 u56 56),Z754,Z754⟩,⟨Z1546,Z5607,Z1546,Z1546⟩,⟨(R u52 Z2657 52),Z7482,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3449⟩,⟨⟨(R u91 Z967 91),(R Z4828 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u52 (R u35 Z1824 35) 52),(R (R Z6064 u34 34) u98 98),(R u52 (R u35 Z1824 35) 52),(R u52 (R u35 Z1824 35) 52)⟩,(R (R Z2906 u104 104) u116 116),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R Z4866 u8 8),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R u101 Z1939 101),Z6252,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z323 u8 8),Z4172,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1247,(R Z5123 u56 56),Z1247,Z1247⟩,⟨(R u108 Z2272 108),(R Z6890 u71 71),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3186⟩,⟨⟨(R u10 Z672 10),(R Z4500 u56 56),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1483,(R Z5404 u56 56),Z1483,Z1483⟩,⟨Z2443,(R (R Z7297 u34 34) u98 98),Z2443,Z2443⟩,Z3304⟩,⟨⟨(R Z799 u8 8),(R Z4754 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1586 91),(R Z5757 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2758,(R (R Z7696 u34 34) u98 98),Z2758,Z2758⟩,Z3572⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3881,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨(R u85 (R u82 Z1128 82) 85),(R (R Z4890 u8 8) u56 56),(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨(R (R (R Z2009 u71 71) u99 99) u104 104),Z6476,(R (R (R Z2009 u71 71) u99 99) u104 104),(R (R (R Z2009 u71 71) u99 99) u104 104)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u10 Z471 10),Z4252,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u82 Z1351 82),Z5171,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u101 Z2322 101),Z6945,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3205⟩,⟨⟨(R u10 Z688 10),Z4561,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1513,Z5462,Z1513,Z1513⟩,⟨(R u108 Z2474 108),(R Z7374 u104 104),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3339⟩,⟨⟨Z819,(R Z4778 u8 8),Z819,Z819⟩,⟨Z1631,(R Z5847 u56 56),Z1631,Z1631⟩,⟨Z2802,(R (R Z7768 u34 34) u98 98),Z2802,Z2802⟩,Z3619⟩⟩,⟨⟨⟨Z178,(R Z4016 u8 8),Z178,Z178⟩,⟨Z1158,Z5003,Z1158,Z1158⟩,⟨(R (R Z2138 u34 34) u44 44),(R Z6606 u104 104),(R (R Z2138 u34 34) u44 44),(R (R Z2138 u34 34) u44 44)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z555 91),Z4332,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1389 91),Z5213,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2368,(R Z7011 u104 104),Z2368,Z2368⟩,Z3247⟩,⟨⟨(R Z719 u74 74),Z4624,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1534,(R Z5504 u56 56),Z1534,Z1534⟩,⟨(R u52 (R u35 Z2604 35) 52),(R (R Z7450 u34 34) u98 98),(R u52 (R u35 Z2604 35) 52),(R u52 (R u35 Z2604 35) 52)⟩,Z3386⟩,⟨⟨(R u82 Z926 82),(R Z4801 u8 8),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1656,Z5968,Z1656,Z1656⟩,Z2849,Z3696⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4088,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5087,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2256 108),Z6791,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z3142 121)⟩,⟨⟨Z621,Z4428,Z621,Z621⟩,⟨(R u91 Z1422 91),(R Z5307 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2401,(R Z7079 u71 71),Z2401,Z2401⟩,Z3280⟩,⟨⟨(R Z772 u71 71),(R Z4696 u56 56),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1551,(R Z5668 u56 56),Z1551,Z1551⟩,⟨(R u52 Z2667 52),(R (R (R Z7644 u34 34) u98 98) u104 104),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3469⟩,⟨⟨(R u91 Z982 91),(R Z4840 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),Z6084,(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116)⟩,(R (R Z2910 u104 104) u116 116),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,(R (R Z4872 u8 8) u56 56),Z1095,Z1095⟩,⟨Z1958,(R Z6264 u104 104),Z1958,Z1958⟩,Z2946⟩,⟨⟨Z393,Z4188,Z393,Z393⟩,⟨Z1251,Z5138,Z1251,Z1251⟩,⟨(R u37 Z2278 37),(R Z6896 u71 71),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3193⟩,⟨⟨(R u10 Z676 10),Z4516,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1500,(R Z5412 u56 56),Z1500,Z1500⟩,⟨Z2450,Z7337,Z2450,Z2450⟩,Z3308⟩,⟨⟨Z805,(R Z4761 u8 8),Z805,Z805⟩,⟨(R u91 Z1596 91),(R Z5775 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R (R Z7745 u34 34) u98 98) u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3579⟩⟩,⟨⟨⟨Z141,Z3886,Z141,Z141⟩,⟨(R u82 Z1132 82),(R Z4896 u8 8),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z6540 u34 34) u98 98) u104 104),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u10 Z478 10),Z4272,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u27 Z1372 27),Z5180,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2345,Z6977,Z2345,Z2345⟩,Z3209⟩,⟨⟨Z695,(R Z4576 u56 56),Z695,Z695⟩,⟨Z1517,Z5471,Z1517,Z1517⟩,⟨Z2488,(R (R Z7424 u34 34) u98 98),Z2488,Z2488⟩,Z3353⟩,⟨⟨Z823,(R Z4783 u8 8),Z823,Z823⟩,⟨Z1640,Z5852,Z1640,Z1640⟩,⟨Z2806,(R Z7809 u104 104),Z2806,Z2806⟩,Z3645⟩⟩,⟨⟨⟨Z184,(R Z4032 u8 8),Z184,Z184⟩,⟨(R u85 Z1178 85),Z5066,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2170,Z6654,Z2170,Z2170⟩,(R u108 Z3097 108)⟩,⟨⟨Z565,Z4360,Z565,Z565⟩,⟨(R u91 Z1393 91),Z5219,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2375,Z7026,Z2375,Z2375⟩,Z3260⟩,⟨⟨Z724,Z4644,Z724,Z724⟩,⟨Z1538,(R Z5528 u56 56),Z1538,Z1538⟩,⟨(R (R Z2644 u99 99) u116 116),(R Z7463 u104 104),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,Z3415⟩,⟨⟨(R u82 (R Z930 u81 81) 82),(R Z4807 u8 8),(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6010,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2855,Z3719⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z4112,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1234,Z5093,Z1234,Z1234⟩,⟨(R u108 Z2260 108),Z6834,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3155⟩,⟨⟨Z644,Z4448,Z644,Z644⟩,⟨(R u91 Z1426 91),Z5318,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2418,(R (R (R Z7118 u34 34) u71 71) u98 98),Z2418,Z2418⟩,Z3292⟩,⟨⟨(R Z776 u71 71),(R Z4712 u56 56),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u27 Z1558 27),(R Z5689 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u37 Z2703 37),(R (R Z7650 u34 34) u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3512⟩,⟨⟨(R u52 Z1008 52),(R Z4844 u8 8),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R Z6122 u71 71),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,(R u57 Z2924 57),Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3823,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1021,(R Z4849 u8 8),Z1021,Z1021⟩,⟨(R u101 Z1894 101),(R (R (R Z6132 u34 34) u71 71) u98 98),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z294 u69 69),Z4144,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1240,Z5101,Z1240,Z1240⟩,⟨(R u108 Z2265 108),(R (R Z6846 u34 34) u98 98),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3173⟩,⟨⟨Z663,Z4468,Z663,Z663⟩,⟨Z1447,(R Z5359 u56 56),Z1447,Z1447⟩,⟨Z2432,(R (R (R Z7134 u34 34) u71 71) u98 98),Z2432,Z2432⟩,Z3297⟩,⟨⟨Z783,Z4732,Z783,Z783⟩,⟨(R u27 Z1566 27),(R Z5713 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7677,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3550⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3868,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z1117 u18 18) u21 21),(R Z4880 u8 8),(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨(R u37 (R u35 Z1969 35) 37),(R (R Z6310 u34 34) u98 98),(R u37 (R u35 Z1969 35) 37),(R u37 (R u35 Z1969 35) 37)⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z405 u104 104),Z4216,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5153 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2307 101),(R Z6924 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3198⟩,⟨⟨Z681,Z4536,Z681,Z681⟩,⟨Z1505,(R Z5439 u56 56),Z1505,Z1505⟩,⟨(R u108 Z2462 108),(R (R Z7356 u34 34) u98 98),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3313⟩,⟨⟨Z811,(R Z4767 u8 8),Z811,Z811⟩,⟨Z1621,(R Z5784 u56 56),Z1621,Z1621⟩,⟨Z2792,(R (R Z7757 u34 34) u98 98),Z2792,Z2792⟩,Z3595⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z3988 u8 8),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1137,(R Z4902 u8 8),Z1137,Z1137⟩,⟨(R u121 Z2096 121),(R (R Z6557 u34 34) u98 98),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u27 Z522 27),(R Z4300 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1381 91),(R Z5189 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2354 u38 38),(R (R (R Z6993 u34 34) u98 98) u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3233⟩,⟨⟨Z706,Z4596,Z706,Z706⟩,⟨Z1527,Z5480,Z1527,Z1527⟩,⟨(R (R Z2566 u18 18) u34 34),(R (R Z7434 u34 34) u98 98),(R (R Z2566 u18 18) u34 34),(R (R Z2566 u18 18) u34 34)⟩,Z3375⟩,⟨⟨Z828,(R Z4790 u8 8),Z828,Z828⟩,⟨Z1648,(R Z5864 u56 56),Z1648,Z1648⟩,⟨(R Z2831 u56 56),Z7841,(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3666⟩⟩,⟨⟨⟨Z189,Z4052,Z189,Z189⟩,⟨Z1201,Z5076,Z1201,Z1201⟩,⟨(R u108 Z2203 108),(R Z6733 u71 71),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u108 Z600 108),Z4396,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1399 27),(R Z5254 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2380,(R (R Z7060 u71 71) u104 104),Z2380,Z2380⟩,Z3267⟩,⟨⟨Z747,Z4668,Z747,Z747⟩,⟨Z1543,Z5587,Z1543,Z1543⟩,⟨(R u52 Z2651 52),Z7476,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3441⟩,⟨⟨Z936,(R Z4814 u8 8),Z936,Z936⟩,⟨(R u35 (R Z1789 u33 33) 35),Z6044,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,Z2889,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1040 u116 116),(R Z4861 u8 8),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1899 101),Z6236,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2938 121)⟩,⟨⟨(R Z298 u69 69),Z4160,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1244,Z5112,Z1244,Z1244⟩,⟨(R u108 Z2269 108),Z6869,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3180⟩,⟨⟨(R Z669 u69 69),Z4484,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u85 Z1475 85),Z5379,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2437,(R Z7158 u71 71),Z2437,Z2437⟩,Z3301⟩,⟨⟨Z790,(R Z4751 u8 8),Z790,Z790⟩,⟨(R u91 Z1580 91),(R Z5747 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7692 u34 34) u98 98),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3876,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1125 85),(R Z4886 u8 8),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z1973 37),Z6338,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u65 Z450 65),Z4236,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1307,(R Z5161 u56 56),Z1307,Z1307⟩,⟨(R u101 Z2316 101),Z6935,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3202⟩,⟨⟨Z685,Z4552,Z685,Z685⟩,⟨Z1510,Z5451,Z1510,Z1510⟩,⟨(R u108 Z2468 108),(R (R Z7361 u34 34) u98 98),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3317⟩,⟨⟨Z815,(R Z4774 u8 8),Z815,Z815⟩,⟨Z1628,(R Z5811 u56 56),Z1628,Z1628⟩,⟨Z2797,(R (R Z7762 u34 34) u98 98),Z2797,Z2797⟩,Z3614⟩⟩,⟨⟨⟨Z175,(R Z4004 u8 8),Z175,Z175⟩,⟨Z1141,(R Z4975 u56 56),Z1141,Z1141⟩,⟨Z2112,(R (R Z6561 u34 34) u98 98),Z2112,Z2112⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u91 Z548 91),Z4320,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1385 91),Z5199,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2362,(R (R Z6999 u34 34) u98 98),Z2362,Z2362⟩,Z3241⟩,⟨⟨Z713,Z4612,Z713,Z713⟩,⟨Z1531,Z5493,Z1531,Z1531⟩,⟨Z2594,(R (R (R Z7445 u34 34) u98 98) u104 104),Z2594,Z2594⟩,Z3382⟩,⟨⟨(R u82 Z922 82),(R Z4796 u8 8),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1653,Z5954,Z1653,Z1653⟩,Z2840,Z3691⟩⟩,⟨⟨⟨Z193,Z4076,Z193,Z193⟩,⟨Z1212,(R Z5084 u56 56),Z1212,Z1212⟩,⟨(R u108 Z2253 108),Z6777,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u108 Z611 108),Z4416,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1403 27),Z5282,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2389,(R (R (R Z7072 u34 34) u71 71) u98 98),Z2389,Z2389⟩,Z3274⟩,⟨⟨Z757,Z4684,Z757,Z757⟩,⟨Z1548,Z5610,Z1548,Z1548⟩,⟨(R u52 Z2661 52),Z7486,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3456⟩,⟨⟨(R u91 Z971 91),(R (R Z4834 u8 8) u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u35 Z1825 35),(R Z6070 u104 104),(R u35 Z1825 35),(R u35 Z1825 35)⟩,(R Z2907 u116 116),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4867 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1940 101),(R (R Z6254 u34 34) u98 98),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z324 u8 8),(R Z4176 u56 56),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1248,Z5127,Z1248,Z1248⟩,⟨(R u108 Z2274 108),(R (R (R Z6891 u34 34) u71 71) u98 98),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3187⟩,⟨⟨Z673,Z4504,Z673,Z673⟩,⟨(R u85 Z1487 85),Z5405,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2444,Z7301,Z2444,Z2444⟩,Z3305⟩,⟨⟨(R Z801 u8 8),(R Z4756 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1590 91),Z5759,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2771,Z7725,Z2771,Z2771⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1129 85),(R Z4891 u8 8),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R Z2032 u38 38) u56 56),(R (R Z6494 u34 34) u98 98),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u10 Z472 10),Z4256,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R Z1356 u74 74),(R Z5174 u56 56),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2329,Z6971,Z2329,Z2329⟩,Z3206⟩,⟨⟨(R u10 Z689 10),Z4564,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1514,Z5465,Z1514,Z1514⟩,⟨Z2477,(R Z7376 u104 104),Z2477,Z2477⟩,Z3341⟩,⟨⟨Z820,(R (R Z4780 u8 8) u56 56),Z820,Z820⟩,⟨Z1632,(R Z5848 u56 56),Z1632,Z1632⟩,⟨Z2803,(R Z7803 u104 104),Z2803,Z2803⟩,Z3620⟩⟩,⟨⟨⟨Z180,(R Z4020 u8 8),Z180,Z180⟩,⟨(R Z1170 u21 21),(R Z5017 u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 Z2144 108),(R Z6610 u104 104),(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3052⟩,⟨⟨(R u91 Z557 91),Z4348,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1390 91),Z5214,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2369,Z7022,Z2369,Z2369⟩,Z3257⟩,⟨⟨(R Z720 u74 74),Z4628,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1535,(R Z5505 u56 56),Z1535,Z1535⟩,⟨Z2633,(R (R Z7451 u34 34) u98 98),Z2633,Z2633⟩,Z3388⟩,⟨⟨(R u82 Z927 82),(R Z4803 u8 8),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1657,(R (R Z5990 u34 34) u98 98),Z1657,Z1657⟩,Z2850,Z3707⟩⟩,⟨⟨⟨Z247,Z4100,Z247,Z247⟩,⟨(R (R Z1227 u8 8) u56 56),Z5089,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2257 108),(R (R Z6819 u34 34) u98 98),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u121 Z3143 121)⟩,⟨⟨Z639,Z4432,Z639,Z639⟩,⟨(R u91 Z1423 91),(R Z5308 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2403,(R Z7080 u71 71),Z2403,Z2403⟩,Z3283⟩,⟨⟨Z773,Z4700,Z773,Z773⟩,⟨Z1552,Z5674,Z1552,Z1552⟩,⟨(R (R u52 Z2668 52) u56 56),(R (R Z7646 u34 34) u98 98),(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩,Z3470⟩,⟨⟨(R Z985 u81 81),(R Z4841 u8 8),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u37 Z1879 37),Z6090,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R (R Z2911 u104 104) u116 116),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3862,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1109,(R Z4873 u8 8),Z1109,Z1109⟩,⟨(R u37 (R u35 Z1959 35) 37),Z6270,(R u37 (R u35 Z1959 35) 37),(R u37 (R u35 Z1959 35) 37)⟩,(R u57 Z2947 57)⟩,⟨⟨Z396,Z4196,Z396,Z396⟩,⟨Z1253,Z5139,Z1253,Z1253⟩,⟨(R u37 Z2284 37),Z6917,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3194⟩,⟨⟨(R u10 Z677 10),Z4520,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1501,(R Z5413 u56 56),Z1501,Z1501⟩,⟨Z2451,Z7340,Z2451,Z2451⟩,Z3309⟩,⟨⟨Z806,(R Z4762 u8 8),Z806,Z806⟩,⟨(R u91 Z1597 91),Z5776,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R (R Z7746 u34 34) u98 98) u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3589⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3891,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u82 Z1133 82),(R (R Z4898 u8 8) u56 56),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R Z6545 u34 34) u98 98),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u10 Z480 10),Z4276,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u27 Z1377 27),(R Z5183 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2348,(R (R Z6982 u34 34) u98 98),Z2348,Z2348⟩,Z3210⟩,⟨⟨Z699,Z4580,Z699,Z699⟩,⟨Z1518,Z5472,Z1518,Z1518⟩,⟨(R u57 Z2490 57),(R Z7426 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3355⟩,⟨⟨Z824,(R Z4784 u8 8),Z824,Z824⟩,⟨Z1642,(R Z5853 u56 56),Z1642,Z1642⟩,⟨Z2824,(R Z7811 u104 104),Z2824,Z2824⟩,Z3649⟩⟩,⟨⟨⟨Z185,(R (R Z4036 u8 8) u56 56),Z185,Z185⟩,⟨Z1181,(R Z5069 u56 56),Z1181,Z1181⟩,⟨(R u35 Z2181 35),Z6656,(R u35 Z2181 35),(R u35 Z2181 35)⟩,(R Z3100 u116 116)⟩,⟨⟨(R u10 Z576 10),Z4372,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u27 Z1395 27),Z5221,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2376,Z7028,Z2376,Z2376⟩,Z3262⟩,⟨⟨Z726,Z4652,Z726,Z726⟩,⟨Z1539,(R Z5538 u56 56),Z1539,Z1539⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z7465 u104 104),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3417⟩,⟨⟨(R u82 (R Z931 u81 81) 82),(R (R Z4809 u8 8) u56 56),(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨(R u35 Z1773 35),(R Z6030 u71 71),(R u35 Z1773 35),(R u35 Z1773 35)⟩,Z2856,Z3722⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4116,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1235,Z5095,Z1235,Z1235⟩,⟨(R u108 Z2261 108),(R (R (R Z6840 u34 34) u98 98) u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3158⟩,⟨⟨Z647,Z4452,Z647,Z647⟩,⟨(R u91 Z1427 91),(R Z5323 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2427,(R Z7123 u71 71),Z2427,Z2427⟩,Z3293⟩,⟨⟨Z777,(R Z4716 u56 56),Z777,Z777⟩,⟨(R u27 Z1559 27),(R Z5698 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u37 Z2706 37),(R (R Z7651 u34 34) u98 98),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3528⟩,⟨⟨(R u52 Z1009 52),(R (R Z4845 u8 8) u56 56),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u101 Z1889 101),(R Z6124 u71 71),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 Z2929 57),Z3814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3824,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u82 Z1027 82),(R (R Z4855 u8 8) u56 56),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u101 Z1895 101),(R (R Z6138 u71 71) u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z295 u69 69),Z4148,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1241,Z5105,Z1241,Z1241⟩,⟨(R u108 Z2266 108),(R (R Z6847 u34 34) u98 98),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3174⟩,⟨⟨(R Z665 u69 69),Z4472,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1469 u21 21),Z5376,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2433,(R (R (R Z7136 u34 34) u71 71) u98 98),Z2433,Z2433⟩,Z3298⟩,⟨⟨Z784,(R Z4741 u8 8),Z784,Z784⟩,⟨(R u27 Z1570 27),Z5715,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u101 Z2738 101),Z7679,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3551⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,⟨(R u85 (R u82 Z1122 82) 85),(R Z4881 u8 8),(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨(R u37 (R u35 Z1970 35) 37),(R Z6318 u104 104),(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,(R u57 Z2952 57)⟩,⟨⟨Z406,Z4220,Z406,Z406⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5154,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2310 101),Z6926,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3199⟩,⟨⟨(R u10 Z682 10),(R Z4540 u56 56),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1506,Z5443,Z1506,Z1506⟩,⟨Z2464,(R (R Z7357 u34 34) u98 98),Z2464,Z2464⟩,Z3314⟩,⟨⟨Z812,(R Z4768 u8 8),Z812,Z812⟩,⟨Z1622,(R Z5785 u56 56),Z1622,Z1622⟩,⟨Z2794,(R (R Z7758 u34 34) u98 98),Z2794,Z2794⟩,Z3596⟩⟩,⟨⟨⟨Z172,(R Z3992 u8 8),Z172,Z172⟩,⟨(R u82 Z1138 82),Z4910,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u121 Z2100 121),(R (R Z6558 u34 34) u98 98),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u27 Z531 27),Z4304,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1382 91),Z5190,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2355 u38 38),(R (R Z6995 u34 34) u98 98),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3234⟩,⟨⟨Z707,Z4600,Z707,Z707⟩,⟨Z1528,Z5481,Z1528,Z1528⟩,⟨(R u82 Z2574 82),Z7438,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3376⟩,⟨⟨Z829,(R Z4791 u8 8),Z829,Z829⟩,⟨Z1649,(R Z5869 u56 56),Z1649,Z1649⟩,Z2834,Z3670⟩⟩,⟨⟨⟨Z190,Z4060,Z190,Z190⟩,⟨Z1202,Z5078,Z1202,Z1202⟩,⟨(R Z2222 u99 99),(R (R (R Z6738 u34 34) u71 71) u98 98),(R Z2222 u99 99),(R Z2222 u99 99)⟩,(R u57 Z3117 57)⟩,⟨⟨Z608,Z4404,Z608,Z608⟩,⟨(R u27 Z1400 27),(R Z5264 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2381,(R Z7065 u71 71),Z2381,Z2381⟩,Z3268⟩,⟨⟨Z751,Z4672,Z751,Z751⟩,⟨Z1544,Z5599,Z1544,Z1544⟩,⟨(R u52 Z2655 52),Z7477,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3443⟩,⟨⟨(R u27 Z941 27),(R Z4816 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u35 (R Z1791 u33 33) 35),Z6056,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,Z2894,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3841,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1070 85),(R (R Z4864 u8 8) u56 56),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1901 101),Z6248,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z321 u8 8),Z4164,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1245,Z5115,Z1245,Z1245⟩,⟨(R u108 Z2270 108),Z6872,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3181⟩,⟨⟨(R Z670 u69 69),Z4488,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u85 Z1481 85),(R Z5386 u56 56),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2438,(R Z7160 u71 71),Z2438,Z2438⟩,Z3302⟩,⟨⟨Z793,(R Z4752 u8 8),Z793,Z793⟩,⟨(R u91 Z1584 91),(R Z5748 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7694 u34 34) u98 98),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3879,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 (R u82 Z1126 82) 85),(R Z4887 u8 8),(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,⟨(R u37 Z1974 37),(R (R Z6454 u34 34) u98 98),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2972⟩,⟨⟨(R Z455 u74 74),(R Z4240 u56 56),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1329 u18 18),Z5165,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u101 Z2317 101),(R (R Z6936 u34 34) u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3203⟩,⟨⟨Z686,Z4556,Z686,Z686⟩,⟨Z1511,Z5453,Z1511,Z1511⟩,⟨Z2471,(R Z7371 u104 104),Z2471,Z2471⟩,Z3326⟩,⟨⟨Z817,(R Z4776 u8 8),Z817,Z817⟩,⟨Z1629,(R Z5812 u56 56),Z1629,Z1629⟩,⟨Z2800,(R (R Z7766 u34 34) u98 98),Z2800,Z2800⟩,Z3615⟩⟩,⟨⟨⟨Z176,(R Z4008 u8 8),Z176,Z176⟩,⟨Z1148,Z4980,Z1148,Z1148⟩,⟨Z2117,(R (R Z6562 u34 34) u98 98),Z2117,Z2117⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u91 Z550 91),Z4324,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1387 91),(R Z5204 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2365,(R (R Z7000 u34 34) u98 98),Z2365,Z2365⟩,Z3245⟩,⟨⟨Z717,Z4616,Z717,Z717⟩,⟨Z1532,(R Z5499 u56 56),Z1532,Z1532⟩,⟨(R u52 (R u35 Z2597 35) 52),(R (R Z7447 u34 34) u98 98),(R u52 (R u35 Z2597 35) 52),(R u52 (R u35 Z2597 35) 52)⟩,Z3384⟩,⟨⟨(R u82 Z924 82),(R Z4797 u8 8),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1654,(R Z5958 u71 71),Z1654,Z1654⟩,Z2841,Z3692⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4080,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1222 u8 8),Z5085,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2254 108),(R (R Z6783 u34 34) u98 98),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z612 u74 74),Z4420,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u27 Z1404 27),(R Z5294 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2392,(R (R Z7074 u71 71) u104 104),Z2392,Z2392⟩,Z3276⟩,⟨⟨Z760,Z4688,Z760,Z760⟩,⟨Z1549,(R Z5613 u56 56),Z1549,Z1549⟩,⟨(R u52 Z2662 52),(R (R Z7633 u34 34) u98 98),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3462⟩,⟨⟨(R u91 Z979 91),(R Z4836 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u52 (R u35 Z1828 35) 52),Z6080,(R u52 (R u35 Z1828 35) 52),(R u52 (R u35 Z1828 35) 52)⟩,(R (R Z2908 u104 104) u116 116),Z3762⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3859,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R Z4869 u8 8),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R u101 Z1941 101),(R (R Z6256 u34 34) u98 98),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2943 121)⟩,⟨⟨Z390,Z4180,Z390,Z390⟩,⟨Z1249,(R Z5134 u56 56),Z1249,Z1249⟩,⟨(R u108 Z2275 108),(R (R Z6893 u71 71) u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3188⟩,⟨⟨Z674,Z4508,Z674,Z674⟩,⟨(R u85 Z1493 85),(R Z5408 u56 56),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2445,(R (R Z7333 u34 34) u98 98),Z2445,Z2445⟩,Z3306⟩,⟨⟨(R Z803 u8 8),(R Z4758 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1591 91),(R Z5770 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R (R Z7742 u34 34) u98 98) u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1130 85),(R Z4892 u8 8),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6496 u34 34) u98 98),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u10 Z474 10),Z4260,(R u10 Z474 10),(R u10 Z474 10)⟩,⟨(R u27 Z1363 27),Z5177,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2341,(R (R Z6972 u34 34) u98 98),Z2341,Z2341⟩,Z3207⟩,⟨⟨(R u10 Z690 10),Z4568,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1515,Z5466,Z1515,Z1515⟩,⟨(R u108 Z2480 108),Z7385,(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3351⟩,⟨⟨Z821,(R Z4781 u8 8),Z821,Z821⟩,⟨Z1634,(R Z5849 u56 56),Z1634,Z1634⟩,⟨Z2804,(R Z7805 u104 104),Z2804,Z2804⟩,Z3642⟩⟩,⟨⟨⟨Z181,(R Z4024 u8 8),Z181,Z181⟩,⟨(R u85 Z1175 85),(R Z5052 u56 56),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u108 Z2155 108),(R Z6612 u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R Z3075 u44 44)⟩,⟨⟨(R u91 Z558 91),Z4352,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1391 91),Z5215,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2371,Z7024,Z2371,Z2371⟩,Z3258⟩,⟨⟨(R Z722 u74 74),Z4632,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1536,Z5506,Z1536,Z1536⟩,⟨(R (R Z2641 u99 99) u116 116),(R (R Z7452 u34 34) u98 98),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,Z3390⟩,⟨⟨(R u82 Z928 82),(R Z4804 u8 8),(R u82 Z928 82),(R u82 Z928 82)⟩,⟨Z1658,(R Z5998 u104 104),Z1658,Z1658⟩,Z2853,Z3713⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z4104,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1232,Z5090,Z1232,Z1232⟩,⟨(R u108 Z2258 108),(R Z6821 u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u121 Z3144 121)⟩,⟨⟨Z640,Z4436,Z640,Z640⟩,⟨(R u91 Z1424 91),(R Z5309 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2406,(R (R (R Z7108 u34 34) u71 71) u98 98),Z2406,Z2406⟩,(R Z3288 u56 56)⟩,⟨⟨(R Z774 u71 71),Z4704,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1553,(R Z5676 u56 56),Z1553,Z1553⟩,⟨(R (R u52 Z2672 52) u56 56),(R (R Z7647 u34 34) u98 98),(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,Z3472⟩,⟨⟨Z989,(R Z4842 u8 8),Z989,Z989⟩,⟨(R u37 Z1881 37),(R Z6108 u71 71),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u57 Z2915 57),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3863,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1110,(R Z4874 u8 8),Z1110,Z1110⟩,⟨(R u37 Z1960 37),Z6276,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z4200,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5144 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2285 37),Z6920,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3195⟩,⟨⟨(R u10 Z678 10),Z4524,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1502,(R Z5414 u56 56),Z1502,Z1502⟩,⟨Z2455,(R (R Z7343 u34 34) u98 98),Z2455,Z2455⟩,Z3310⟩,⟨⟨Z807,(R (R Z4764 u8 8) u56 56),Z807,Z807⟩,⟨(R u91 Z1598 91),(R Z5779 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2780,(R (R (R Z7747 u34 34) u98 98) u104 104),Z2780,Z2780⟩,Z3591⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z3976 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u82 Z1134 82),(R (R Z4899 u8 8) u56 56),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u57 Z2067 57),(R (R Z6546 u34 34) u98 98),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u10 Z483 10),Z4280,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u91 Z1378 91),Z5184,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2350 u38 38),Z6986,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3211⟩,⟨⟨Z700,Z4584,Z700,Z700⟩,⟨Z1520,Z5473,Z1520,Z1520⟩,⟨(R u121 Z2516 121),Z7428,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3359⟩,⟨⟨Z825,(R Z4785 u8 8),Z825,Z825⟩,⟨Z1643,Z5854,Z1643,Z1643⟩,⟨(R Z2827 u56 56),(R Z7817 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3661⟩⟩,⟨⟨⟨Z186,(R Z4040 u8 8),Z186,Z186⟩,⟨(R u85 Z1187 85),Z5072,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u35 Z2188 35),Z6688,(R u35 Z2188 35),(R u35 Z2188 35)⟩,Z3105⟩,⟨⟨(R Z590 u44 44),Z4380,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1396 27),Z5236,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2377,Z7035,Z2377,Z2377⟩,Z3263⟩,⟨⟨Z728,Z4656,Z728,Z728⟩,⟨Z1540,(R Z5555 u56 56),Z1540,Z1540⟩,⟨(R Z2646 u99 99),(R Z7466 u104 104),(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3434⟩,⟨⟨(R u82 (R Z932 u81 81) 82),(R Z4810 u8 8),(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨(R u35 (R Z1786 u33 33) 35),(R Z6032 u71 71),(R u35 (R Z1786 u33 33) 35),(R u35 (R Z1786 u33 33) 35)⟩,Z2857,Z3742⟩⟩,⟨⟨⟨Z285,Z4124,Z285,Z285⟩,⟨Z1236,(R Z5098 u56 56),Z1236,Z1236⟩,⟨(R u108 Z2262 108),(R (R Z6842 u34 34) u98 98),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3160⟩,⟨⟨Z650,(R Z4456 u56 56),Z650,Z650⟩,⟨(R u91 Z1428 91),Z5325,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2429,(R (R (R (R Z7129 u34 34) u71 71) u98 98) u104 104),Z2429,Z2429⟩,Z3294⟩,⟨⟨Z778,(R Z4720 u56 56),Z778,Z778⟩,⟨(R u27 Z1560 27),(R Z5702 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u101 Z2729 101),(R Z7661 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3540⟩,⟨⟨(R Z1010 u18 18),(R Z4846 u8 8),(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u101 Z1890 101),(R Z6126 u71 71),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2930 121),Z3816⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25374 ok25374)
