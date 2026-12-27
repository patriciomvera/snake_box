import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s31511 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 1008889888743620632) (lf 286727) (lf 286727)) (node (lf 9002839869819446395028) (lf 9371954890327439704108) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295834777) (lf 1062958371697426502) (lf 14295834777) (lf 14295834777)) (node (lf 13872528070710259515448) (lf 8117459189826991996954) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 117110136283269) (lf 1116987274916986924) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362575925) (lf 1135039060915486832) (lf 4362575925) (lf 4362575925)) (node (lf 9371954918371161194702) (lf 999883785980035080) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445881521099734106334) (lf 8781541995173441486908) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 15100797081) (lf 1080971125838446656) (lf 15100797081) (lf 15100797081)) (node (lf 1630403) (lf 135800021008398) (lf 1630403) (lf 1630403)) (node (lf 8121098343) (lf 84667764260878) (lf 8121098343) (lf 8121098343)) (node (lf 3227913) (lf 9445804944504986124382) (lf 3227913) (lf 3227913))) (node (node (lf 1342130966965370924) (lf 1135032463510175844) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 16040845519) (lf 1153057304628690970) (lf 16040845519) (lf 16040845519)) (node (lf 1974385) (lf 8707601874500905631764) (lf 1974385) (lf 1974385)) (lf 3342667))) (node (node (node (lf 1335443) (lf 109964250300446) (lf 1335443) (lf 1335443)) (node (lf 9076653869361316282518) (lf 1135017069340753972) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8255168603) (lf 130849870561360) (lf 8255168603) (lf 8255168603)) (node (lf 17114816699) (lf 9445795899922336022554) (lf 17114816699) (lf 17114816699))) (node (node (lf 14429642899) (lf 837768496066019380) (lf 14429642899) (lf 14429642899)) (node (lf 864795044787683500) (lf 9150666050922397696102) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1843423) (lf 990895278289027080) (lf 1843423) (lf 1843423)) (node (lf 70926889590897) (lf 8117459212916736180292) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 55528894341157) (lf 126457260564582) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027664488512300269574) (lf 129754385448974) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906726115) (lf 103359462211598) (lf 15906726115) (lf 15906726115)) (lf 3424531)) (node (node (lf 130304812884133) (lf 1144050657881211000) (lf 130304812884133) (lf 130304812884133)) (node (lf 8043744303020015894674) (lf 1062939679999754276) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1007733) (lf 8781532965983954173972) (lf 1007733) (lf 1007733)) (lf 3277151))) (node (node (node (lf 1188972293469052934) (lf 837761898996252712) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 12953526441) (lf 1035937878343729216) (lf 12953526441) (lf 12953526441)) (node (lf 68725987057749) (lf 1071986461673111660) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224768221) (lf 9445615761434799013924) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 2080595987) (lf 1135014320561684532) (lf 2080595987) (lf 2080595987)) (node (lf 12953575611) (lf 84665818103816) (lf 12953575611) (lf 12953575611)) (node (lf 7315693605) (lf 1071965570347876360) (lf 7315693605) (lf 7315693605)) (node (lf 141304358969569) (lf 9445795923012080205892) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 6641602578041397330052) (lf 1117009268907638868) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1486246157188972610) (lf 81369229582356) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 139104396091597) (lf 1062958370958917646) (lf 139104396091597) (lf 139104396091597)) (lf 3375413)) (node (node (lf 12953428137) (lf 954873083440300072) (lf 12953428137) (lf 12953428137)) (node (lf 16443416725) (lf 990895284127760444) (lf 16443416725) (lf 16443416725)) (node (lf 2007157) (lf 9445723839029763080212) (lf 2007157) (lf 2007157)) (lf 3391859))) (node (node (node (lf 10403094675) (lf 1134999474403246120) (lf 10403094675) (lf 10403094675)) (node (lf 1126004373065261234) (lf 1144030867007455316) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332690034719) (lf 738671705165299720) (lf 53332690034719) (lf 53332690034719)) (node (lf 9445872513900345131196) (lf 8707863092075386617892) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 761917) (lf 1144016569262653498) (lf 761917) (lf 761917)) (node (lf 1441222253865304120) (lf 120958292295688) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 1892455) (lf 1153052355081388040) (lf 1892455) (lf 1892455)) (node (lf 9482770504547611443392) (lf 1062970465587003472) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 15503515783) (lf 1026943873429831776) (lf 15503515783) (lf 15503515783)) (node (lf 14832738501) (lf 1112519959777230868) (lf 14832738501) (lf 14832738501)) (node (lf 110621361578709332567834702) (lf 1153052355081388046) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3440961)) (node (node (lf 1466531) (lf 6862999537914772619308) (lf 1466531) (lf 1466531)) (node (lf 118211661586583) (lf 990899682174271556) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549861) (lf 7231970438291049119770) (lf 16980549861) (lf 16980549861)) (lf 3408255)))) (node (node (node (node (lf 1106053) (lf 1080947482781679640) (lf 1106053) (lf 1106053)) (node (lf 516119) (lf 9372062976718496792620) (lf 516119) (lf 516119)) (node (lf 16711950489) (lf 1112519963132674118) (lf 16711950489) (lf 16711950489)) (node (lf 1153058410315284664) (lf 990876586591518746) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7822230218758660702340) (lf 1144021519279570988) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8389140541) (lf 9372026969911710318676) (lf 8389140541) (lf 8389140541)) (node (lf 9371954918370892693662) (lf 846766893925957640) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9408965512754617893054) (lf 1062952873400860732) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1843353) (lf 1135014321366990912) (lf 1843353) (lf 1843353)) (node (lf 1459221260487139394) (lf 103366105989134) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7584129065) (lf 1071941381091704846) (lf 7584129065) (lf 7584129065)) (lf 3195149)) (node (node (lf 4094009381) (lf 1135033559263707238) (lf 4094009381) (lf 4094009381)) (node (lf 184725470322766) (lf 891802890870874148) (lf 184725470322766) (lf 184725470322766)) (node (lf 8657969263) (lf 7305757411287486660628) (lf 8657969263) (lf 8657969263)) (lf 3293521))) (node (node (node (lf 11074183301) (lf 1080950781316562974) (lf 11074183301) (lf 11074183301)) (node (lf 3825639449) (lf 9372026952319524274228) (lf 3825639449) (lf 3825639449)) (node (lf 14967087323) (lf 1062970470351863900) (lf 14967087323) (lf 14967087323)) (node (lf 2072701) (lf 846766895268331556) (lf 2072701) (lf 2072701))) (node (node (lf 7895918115861830975622) (lf 109963243511860) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1135011022429913260) (lf 9372081032898448162936) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 17248821469) (lf 1153024867290284040) (lf 17248821469) (lf 17248821469)) (node (lf 70926889525313) (lf 990899676335702084) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 10773348927599370608674) (lf 136352865214584) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 127007083520135) (lf 140754065293326) (lf 127007083520135) (lf 127007083520135)) (node (lf 62129722712165) (lf 1071960072789655566) (lf 62129722712165) (lf 62129722712165)) (lf 3490073)) (node (node (lf 7449468943) (lf 1080973871933161496) (lf 7449468943) (lf 7449468943)) (node (lf 12544308438262509879316) (lf 1112519960850972708) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 111830139851395718072385586) (lf 8191246162823429537812) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3514795))) (node (node (node (lf 1269899) (lf 109964250382376) (lf 1269899) (lf 1269899)) (node (lf 16711622825) (lf 8855446067257749012544) (lf 16711622825) (lf 16711622825)) (node (lf 12839492374438441861204) (lf 84664140283912) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139105067049149) (lf 8707755005684329529380) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 102815008776339) (lf 878307492936286266) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819325087) (lf 98417296834568) (lf 12819325087) (lf 12819325087)) (node (lf 130307497681061) (lf 129749620490248) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304224751857) (lf 1071965570347958342) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 8412526040113556504708) (lf 1144030866671910996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925325) (lf 990873288056397844) (lf 1925325) (lf 1925325)) (node (lf 9298240007368016167116) (lf 122052099571726) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3359031)) (node (node (lf 1581225) (lf 1080973873006903336) (lf 1581225) (lf 1581225)) (node (lf 134704470204565) (lf 1062952873400696883) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121131061) (lf 8781713109969049321492) (lf 8121131061) (lf 8121131061)) (lf 3252619))) (node (node (node (lf 14161240211) (lf 837764098019508268) (lf 14161240211) (lf 14161240211)) (node (lf 1548349) (lf 1080987069293920352) (lf 1548349) (lf 1548349)) (node (lf 52232909938719) (lf 81369229328392) (lf 52232909938719) (lf 52232909938719)) (node (lf 9445872510601273245884) (lf 9445795905419894161444) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 52228882915343) (lf 954868683447631936) (lf 52228882915343) (lf 52228882915343)) (node (lf 1581245) (lf 129754385448968) (lf 1581245) (lf 1581245)) (node (lf 131407143526599) (lf 882786895388639246) (lf 131407143526599) (lf 131407143526599)) (node (lf 3195139) (lf 1071978764487606352) (lf 3195139) (lf 3195139))) (node (node (lf 2751782921) (lf 1117015862219309152) (lf 2751782921) (lf 2751782921)) (node (lf 5436465223) (lf 846775146571595802) (lf 5436465223) (lf 5436465223)) (node (lf 132507192058031) (lf 693635711844433940) (lf 132507192058031) (lf 132507192058031)) (lf 3195205)) (node (node (lf 93089501971846011145191444) (lf 7084387488397454164012) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430150857) (lf 1062957276212330564) (lf 14430150857) (lf 14430150857)) (node (lf 16443547829) (lf 8191201130125690634266) (lf 16443547829) (lf 16443547829)) (lf 131950724382787)))) (node (node (node (node (lf 1597573) (lf 1135014318682636312) (lf 1597573) (lf 1597573)) (node (lf 1515687) (lf 7084387492795500675124) (lf 1515687) (lf 1515687)) (node (lf 1117015867253227672) (lf 135804450734160) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8389615675) (lf 1153006175592775706) (lf 8389615675) (lf 8389615675))) (node (node (lf 2080579607) (lf 963865987097739310) (lf 2080579607) (lf 2080579607)) (node (lf 8389107757) (lf 9298240000213807661152) (lf 8389107757) (lf 8389107757)) (node (lf 70925010329693) (lf 990882084149297160) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023841377) (lf 8707854098070271393852) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1335331) (lf 116561655914580) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 108856349188110) (lf 125908377247941) (lf 125908377247941)) (node (lf 1621361843396968488) (lf 90165322481678) (lf 1621361843396968488) (lf 1621361843396968488)) (lf 3326221)) (node (node (lf 7315365933) (lf 1117024662070427760) (lf 7315365933) (lf 7315365933)) (node (lf 5839167571) (lf 98417297195044) (lf 5839167571) (lf 5839167571)) (node (lf 7584194641) (lf 8707709960891962720276) (lf 7584194641) (lf 7584194641)) (lf 3490133))) (node (node (node (lf 1006706695) (lf 1116999920575774750) (lf 1006706695) (lf 1006706695)) (node (lf 8120705081) (lf 1080973874214862906) (lf 8120705081) (lf 8120705081)) (node (lf 14967070931) (lf 1112519964609069148) (lf 14967070931) (lf 14967070931)) (node (lf 70926889492573) (lf 8781496945983028166692) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10330428896601853558792) (lf 1008905281906409524) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362592303) (lf 135805658841139) (lf 4362592303) (lf 4362592303)) (node (lf 15504023779) (lf 999906875724562440) (lf 15504023779) (lf 15504023779)) (node (lf 70926620958785) (lf 1153029265336959044) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 125906229436579) (lf 139651400097918) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486430125394151096454) (lf 738671710735466516) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429788193594314407980) (lf 990899676335603726) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3440927)) (node (node (lf 12953444525) (lf 1080973872335814686) (lf 12953444525) (lf 12953444525)) (node (lf 121510330785989) (lf 882808889044140092) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056439) (lf 990873288056635412) (lf 2056439) (lf 2056439)) (lf 3195245))) (node (node (node (lf 1215997190170861574) (lf 1026913083346157608) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 4094124059) (lf 9150666030031676768320) (lf 4094124059) (lf 4094124059)) (node (lf 9298167940976811344076) (lf 108856348885000) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304224653533) (lf 999889283538616356) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 981886983751221386) (lf 954870335869190202) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 17114325151) (lf 135802302988296) (lf 17114325151) (lf 17114325151)) (node (lf 130307497435301) (lf 1062970465587003400) (lf 130307497435301) (lf 130307497435301)) (node (lf 141304224686273) (lf 8781641079862801956934) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 6912548903) (lf 1035945571368353878) (lf 6912548903) (lf 6912548903)) (node (lf 1925327) (lf 1112511163684077588) (lf 1925327) (lf 1925327)) (node (lf 9298226494919463764140) (lf 999920069864292366) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3522871)) (node (node (lf 1080969475363537064) (lf 9371954888128416448552) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 12618104419007622332438) (lf 1153024870713393212) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7852564565) (lf 7231862351899992031258) (lf 7852564565) (lf 7852564565)) (lf 3506553))) (node (node (node (lf 5704425491) (lf 954857688331354156) (lf 5704425491) (lf 5704425491)) (node (lf 68723839311931) (lf 1035953272043389028) (lf 68723839311931) (lf 68723839311931)) (node (lf 105784551419033653416149022) (lf 1071938082556772360) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 115457138711704186634616894) (lf 8117450201319434911804) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10671579287) (lf 1008911878976176192) (lf 10671579287) (lf 10671579287)) (node (lf 17248559289) (lf 135805658841096) (lf 17248559289) (lf 17248559289)) (node (lf 1108016365720846534) (lf 999880487445102606) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3326211) (lf 8707863122861712195676) (lf 3326211) (lf 3326211))) (node (node (lf 12416524453) (lf 1144037459983581280) (lf 12416524453) (lf 12416524453)) (node (lf 6375989319) (lf 84667764465690) (lf 6375989319) (lf 6375989319)) (node (lf 140203773452463) (lf 8781343814799604269076) (lf 140203773452463) (lf 140203773452463)) (lf 3162439)) (node (node (lf 103916265447589) (lf 900825490133614636) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711950551) (lf 1112519962998456388) (lf 16711950551) (lf 16711950551)) (node (lf 974951) (lf 7305793443383040573466) (lf 974951) (lf 974951)) (lf 878300893584719896)))) (node (node (node (node (lf 1597575) (lf 878300893987373086) (lf 1597575) (lf 1597575)) (node (lf 1466535) (lf 8855301945472603127860) (lf 1466535) (lf 1466535)) (node (lf 1794139) (lf 129754385449040) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 9445723842328297963546) (lf 16980599003) (lf 16980599003))) (node (node (lf 10671562903) (lf 1116988374428614702) (lf 10671562903) (lf 10671562903)) (node (lf 139100906021037) (lf 9372081019704308629600) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101321437) (lf 1153011673150554120) (lf 15101321437) (lf 15101321437)) (node (lf 70927023808577) (lf 9445732868219250393148) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 1351717) (lf 123158725681248) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 120952453488654) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 893035) (lf 1071946878649925646) (lf 893035) (lf 893035)) (lf 3260687)) (node (node (lf 7315365933) (lf 1144046259834699888) (lf 7315365933) (lf 7315365933)) (node (lf 14295916691) (lf 990882085961695268) (lf 14295916691) (lf 14295916691)) (node (lf 16175194349) (lf 882786896194338836) (lf 16175194349) (lf 16175194349)) (lf 3490135))) (node (node (node (lf 4764852231) (lf 774711504212951080) (lf 4764852231) (lf 4764852231)) (node (lf 12953526453) (lf 9150666026733141884986) (lf 12953526453) (lf 12953526453)) (node (lf 16846119067) (lf 1062971565836959838) (lf 16846119067) (lf 16846119067)) (node (lf 114852675792889672658288700) (lf 8117450188125295378468) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12416393365) (lf 1080962875944468532) (lf 12416393365) (lf 12416393365)) (node (lf 8523341883) (lf 81367283171336) (lf 8523341883) (lf 8523341883)) (node (lf 8634112179769926238370) (lf 108857020432392) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304359002353) (lf 9445723865418042146884) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 125906229469349) (lf 1026937272601968724) (lf 125906229469349) (lf 125906229469349)) (node (lf 13490503876) (lf 1112492471986126868) (lf 13490503876) (lf 13490503876)) (node (lf 139104127639781) (lf 1153029265336860686) (lf 139104127639781) (lf 139104127639781)) (lf 3195179)) (node (node (lf 16174669993) (lf 900818892795314216) (lf 16174669993) (lf 16174669993)) (node (lf 16443482325) (lf 103366106153020) (lf 16443482325) (lf 16443482325)) (node (lf 2056371) (lf 1153002877057892372) (lf 2056371) (lf 2056371)) (lf 3285391))) (node (node (node (lf 1204243) (lf 1080956278874701864) (lf 1204243) (lf 1204243)) (node (lf 138001528627387) (lf 9372062987713613070400) (lf 138001528627387) (lf 138001528627387)) (node (lf 1135028616763703500) (lf 129749619949576) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 139104664527037) (lf 8191345250811324891172) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 761883) (lf 1080971125435793466) (lf 761883) (lf 761883)) (node (lf 11806492703664705601592) (lf 5369126920) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1062975421309026468) (lf 1071978764487606280) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 9482770506747171700960) (lf 8781713137456840015942) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 11342766215) (lf 1135024763170685014) (lf 11342766215) (lf 11342766215)) (node (lf 1925339) (lf 1112518860265586708) (lf 1925339) (lf 1925339)) (node (lf 62129856929839) (lf 1062971565098647566) (lf 62129856929839) (lf 62129856929839)) (lf 3522875)) (node (node (lf 417827) (lf 8855473075661373751336) (lf 417827) (lf 417827)) (node (lf 14967038151) (lf 107757508788275) (lf 14967038151) (lf 14967038151)) (node (lf 16980582645) (lf 8191093043734633545754) (lf 16980582645) (lf 16980582645)) (lf 3391869))) (node (node (node (lf 5704687637) (lf 1035935128222482476) (lf 5704687637) (lf 5704687637)) (node (lf 4094124077) (lf 1080990367828803686) (lf 4094124077) (lf 4094124077)) (node (lf 140202833862815) (lf 882790193923571720) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358887615) (lf 9445615774628938547260) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14966841503) (lf 1035933476740448320) (lf 14966841503) (lf 14966841503)) (node (lf 581699) (lf 98416222961678) (lf 581699) (lf 581699)) (node (lf 9076870067985174806694) (lf 738675003700232206) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3547567) (lf 9445795936206219739228) (lf 3547567) (lf 3547567))) (node (node (lf 7181033517) (lf 1080989267981631588) (lf 7181033517) (lf 7181033517)) (node (lf 6375989263) (lf 1062947928685772826) (lf 6375989263) (lf 6375989263)) (node (lf 8855513644349823500462) (lf 7305649324896429572116) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3162443)) (node (node (lf 134702859460757) (lf 1080973873275338796) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101239497) (lf 135802974240838) (lf 15101239497) (lf 15101239497)) (node (lf 2023655) (lf 8707745992987516633114) (lf 2023655) (lf 2023655)) (lf 109964250251288))))) (node (node (node (node (node (lf 548871) (lf 1008913529116033048) (lf 548871) (lf 548871)) (node (lf 516153) (lf 9150666019036560490540) (lf 516153) (lf 516153)) (node (lf 16711852185) (lf 1112518863621029958) (lf 16711852185) (lf 16711852185)) (node (lf 17249018101) (lf 8191246166121964421146) (lf 17249018101) (lf 17249018101))) (node (node (lf 810731505810817156) (lf 1116999921515298860) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 68723839311925) (lf 1144046260170244208) (lf 68723839311925) (lf 68723839311925)) (node (lf 8265145767599913156766) (lf 1062934181702746120) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445881521099734106302) (lf 9445624781828193304636) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1581215) (lf 1116998270033264704) (lf 1581215) (lf 1581215)) (node (lf 1728707) (lf 90163376324622) (lf 1728707) (lf 1728707)) (node (lf 7584145449) (lf 990876586591076366) (lf 7584145449) (lf 7584145449)) (node (lf 3293449) (lf 9445804952201567518828) (lf 3293449) (lf 3293449))) (node (node (lf 1342130966965354530) (lf 1144039659006836836) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 130856783569094) (lf 846766893926080548) (lf 130856783569094) (lf 130856783569094)) (node (lf 7584211053) (lf 8781388850795878055956) (lf 7584211053) (lf 7584211053)) (lf 3178833))) (node (node (node (lf 1597587) (lf 954870333990141982) (lf 1597587) (lf 1597587)) (node (lf 1515577) (lf 1144024268595511348) (lf 1515577) (lf 1515577)) (node (lf 6376087579) (lf 135805658841168) (lf 6376087579) (lf 6376087579)) (node (lf 16846250171) (lf 9445804907121590779930) (lf 16846250171) (lf 16846250171))) (node (node (lf 10671546503) (lf 878304193998700596) (lf 10671546503) (lf 10671546503)) (node (lf 9298023808194401697964) (lf 9298276037806919712880) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 17248821471) (lf 999902477677985800) (lf 17248821471) (lf 17248821471)) (node (lf 70926889590881) (lf 8707755023276515573828) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 10773132750418941878306) (lf 131954818244720) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 12027736546106338197510) (lf 135805524606990) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846266603) (lf 990895278289027086) (lf 16846266603) (lf 16846266603)) (lf 3375385)) (node (node (lf 129754989961380) (lf 1144052853146370172) (lf 129754989961380) (lf 129754989961380)) (node (lf 1744981) (lf 1071946878650048548) (lf 1744981) (lf 1744981)) (node (lf 958563) (lf 9445615752638705991700) (lf 958563) (lf 958563)) (lf 3318163))) (node (node (node (lf 145137145552902) (lf 864783496760524840) (lf 145137145552902) (lf 145137145552902)) (node (lf 12953526425) (lf 1080973874617516096) (lf 12953526425) (lf 12953526425)) (node (lf 6510321749) (lf 1153052355081388083) (lf 6510321749) (lf 6510321749)) (node (lf 141304224768189) (lf 891802891542118436) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 3959676955) (lf 1144013270727770164) (lf 3959676955) (lf 3959676955)) (node (lf 12953575599) (lf 98416625664008) (lf 12953575599) (lf 12953575599)) (node (lf 7852564549) (lf 1153030364848504840) (lf 7852564549) (lf 7852564549)) (node (lf 141304358969537) (lf 9445804930211334963268) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 8412526040113757855906) (lf 1135023663659057236) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1695949) (lf 98416223453204) (lf 1695949) (lf 1695949)) (node (lf 139104396091565) (lf 1071965570347876366) (lf 139104396091565) (lf 139104396091565)) (lf 3391797)) (node (node (lf 1581229) (lf 1008916278968844328) (lf 1581229) (lf 1581229)) (node (lf 134705007206597) (lf 1112510066856788028) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389599349) (lf 8707863083279293595668) (lf 8389599349) (lf 8389599349)) (lf 3506547))) (node (node (node (lf 14161191059) (lf 1135014319756378152) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150620029082) (lf 1080981571735781462) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701911) (lf 846758097832804360) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445872513900345000124) (lf 8781650068370359042084) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1279072875734843412) (lf 1144021520219095098) (lf 1279072875734843412) (lf 1279072875734843412)) (node (lf 12953575613) (lf 135804450734088) (lf 12953575613) (lf 12953575613)) (node (lf 6913024071) (lf 693635708220506126) (lf 6913024071) (lf 6913024071)) (node (lf 9482761497348356702400) (lf 1071977664975962192) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 8486285992611741450374) (lf 1035951068926492768) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906480325) (lf 1153057304226037780) (lf 15906480325) (lf 15906480325)) (node (lf 110620845065368920025317422) (lf 6051225691885624573972) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3522881)) (node (node (lf 1466515) (lf 7084360466799689891884) (lf 1466515) (lf 1466515)) (node (lf 122609976533143) (lf 1112510067393658948) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549845) (lf 7305757414586021543962) (lf 16980549845) (lf 16980549845)) (lf 3441023)))) (node (node (node (node (lf 1138821) (lf 1116976279800709144) (lf 1138821) (lf 1138821)) (node (lf 93696104730989123072213014) (lf 1035937877135769646) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711753881) (lf 1153057307581481030) (lf 16711753881) (lf 16711753881)) (node (lf 2056315) (lf 999883785980477466) (lf 2056315) (lf 2056315))) (node (node (lf 954862087049461892) (lf 878307492130979886) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4094074925) (lf 9150621006130030886998) (lf 4094074925) (lf 4094074925)) (node (lf 9371950412022486253726) (lf 882795691481792520) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 2105473) (lf 1071960072789819452) (lf 2105473) (lf 2105473))) (node (node (lf 15101075609) (lf 1144019867797536832) (lf 15101075609) (lf 15101075609)) (node (lf 178126521409602) (lf 135802302988302) (lf 178126521409602) (lf 178126521409602)) (node (lf 8120999977) (lf 846766893925957646) (lf 8120999977) (lf 8120999977)) (lf 3244301)) (node (node (lf 368677) (lf 1135033563021803622) (lf 368677) (lf 368677)) (node (lf 1513271053890756686) (lf 891802894159364132) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7584211025) (lf 846758099175309332) (lf 7584211025) (lf 7584211025)) (lf 3342673))) (node (node (node (lf 13221666949) (lf 1080950779504255006) (lf 13221666949) (lf 13221666949)) (node (lf 8120639541) (lf 8855301948771138011194) (lf 8120639541) (lf 8120639541)) (node (lf 14832853203) (lf 1062970466325332060) (lf 14832853203) (lf 14832853203)) (node (lf 70926889607277) (lf 8117414159328276348964) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 1253401) (lf 109964250480692) (lf 1253401) (lf 1253401)) (node (lf 1135012671898681516) (lf 16576307214) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 2105569) (lf 891820483057057800) (lf 2105569) (lf 2105569)) (node (lf 70926889394241) (lf 999906875724660804) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 10773348927599370633253) (lf 138551888011388) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 127008023044231) (lf 1112473780288176148) (lf 127008023044231) (lf 127008023044231)) (node (lf 62129722662957) (lf 1153024867290284046) (lf 62129722662957) (lf 62129722662957)) (lf 3277083)) (node (node (lf 16040452263) (lf 1144024266716463128) (lf 16040452263) (lf 16040452263)) (node (lf 14832804051) (lf 1153019921904435236) (lf 14832804051) (lf 14832804051)) (node (lf 2056437) (lf 8707754996888236507156) (lf 2056437) (lf 2056437)) (lf 3359079))) (node (node (node (lf 2195500) (lf 954855489308098600) (lf 2195500) (lf 2195500)) (node (lf 16711622809) (lf 9150593972437638709312) (lf 16711622809) (lf 16711622809)) (node (lf 139103053766869) (lf 90162369511432) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224719085) (lf 8781541981979301953572) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 837756402512576650) (lf 109963646165050) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 17114325179) (lf 135800692178952) (lf 17114325179) (lf 17114325179)) (node (lf 125909316706469) (lf 130849266335752) (lf 125909316706469) (lf 125909316706469)) (node (lf 141304224751841) (lf 1153030364848586822) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 8412526040113757855876) (lf 1008923973604081750) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1679499) (lf 990890334245060628) (lf 1679499) (lf 1679499)) (node (lf 9298240007368016167084) (lf 129749620490254) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3408183)) (node (node (lf 16174817449) (lf 1117002670025932840) (lf 16174817449) (lf 16174817449)) (node (lf 9003002017000365523092) (lf 1062952874139287612) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566565) (lf 9445795896623801139220) (lf 8389566565) (lf 8389566565)) (lf 3375481))) (node (node (node (lf 7748434236364146507923) (lf 864785695783780396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738222026805) (lf 1117015866312949856) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825364451359) (lf 990873288056143880) (lf 69825364451359) (lf 69825364451359)) (node (lf 2089087) (lf 9445804912619148918820) (lf 2089087) (lf 2089087))) (node (node (lf 52228882882575) (lf 954870336271843392) (lf 52228882882575) (lf 52228882882575)) (node (lf 17248559293) (lf 135805524606984) (lf 17248559293) (lf 17248559293)) (node (lf 131407143526567) (lf 891794094777597966) (lf 131407143526567) (lf 131407143526567)) (node (lf 3227907) (lf 1153043558988234832) (lf 3227907) (lf 3227907))) (node (node (lf 2751766537) (lf 1117015865977405536) (lf 2751766537) (lf 2751766537)) (node (lf 6376005711) (lf 1112492472388780058) (lf 6376005711) (lf 6376005711)) (node (lf 140203907735727) (lf 8117261028144852451348) (lf 140203907735727) (lf 140203907735727)) (lf 3227973)) (node (node (lf 93091568025198314593337380) (lf 900822191598682156) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711868629) (lf 1062957272185798724) (lf 16711868629) (lf 16711868629)) (node (lf 16443416757) (lf 8707709964190497603610) (lf 16443416757) (lf 16443416757)) (lf 711652313336627224)))) (node (node (node (node (lf 1138823) (lf 1143997877564981272) (lf 1138823) (lf 1138823)) (node (lf 1515671) (lf 900822192135553076) (lf 1515671) (lf 1515671)) (node (lf 1117010369560772760) (lf 122057803939920) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 8255266875) (lf 8191345245313766752282) (lf 8255266875) (lf 8255266875))) (node (node (lf 5838675991) (lf 1008901983371526190) (lf 5838675991) (lf 5838675991)) (node (lf 106115557187765) (lf 9372026976508780085344) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010329681) (lf 999889283538255880) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023841345) (lf 8781641074365243818044) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 303139) (lf 117661167083606) (lf 303139) (lf 303139)) (node (lf 8412670172896167502018) (lf 5369126926) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1621361844068073512) (lf 990882084149297166) (lf 1621361844068073512) (lf 1621361844068073512)) (lf 3162383)) (node (node (lf 892973) (lf 1135039056821846128) (lf 892973) (lf 892973)) (node (lf 6107619411) (lf 135800692539428) (lf 6107619411) (lf 6107619411)) (node (lf 70926084186193) (lf 8781496937186935144468) (lf 70926084186193) (lf 70926084186193)) (lf 3359063))) (node (node (node (lf 1543577607) (lf 1134993976845107230) (lf 1543577607) (lf 1543577607)) (node (lf 3825541145) (lf 1135017069743407162) (lf 3825541145) (lf 3825541145)) (node (lf 16846151899) (lf 1153042459476590643) (lf 16846151899) (lf 16846151899)) (node (lf 70926889492541) (lf 9445579732637779984420) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1261038683667218440) (lf 1008913530995081268) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 4362592287) (lf 3422666760) (lf 4362592287) (lf 4362592287)) (node (lf 15772459235) (lf 1062957271447273480) (lf 15772459235) (lf 15772459235)) (node (lf 70926084087873) (lf 8191345268403510935620) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 99517413531813) (lf 963886877818667092) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466154191170060422) (lf 846758097833058324) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429788191944845590572) (lf 999906875724562446) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3227941)) (node (node (lf 1433773) (lf 9150666011339979096094) (lf 1433773) (lf 1433773)) (node (lf 121510330785941) (lf 891816085010481203) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023603) (lf 999880487445594132) (lf 2023603) (lf 2023603)) (lf 3244397))) (node (node (node (lf 1216014782356905990) (lf 1026927928699289640) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 4228341787) (lf 9298239982621621616704) (lf 4228341787) (lf 4228341787)) (node (lf 1008927827197329612) (lf 5368823816) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 141304224653501) (lf 1062939679261327396) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8043618172539877081226) (lf 963872584167505978) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9371810785588751483038) (lf 107764152565768) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 134705543946405) (lf 1071977664975962120) (lf 134705543946405) (lf 134705543946405)) (node (lf 141303956250849) (lf 9445723866517553774662) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 6912598055) (lf 1080981567642140758) (lf 6912598055) (lf 6912598055)) (node (lf 1695883) (lf 1062930883168067604) (lf 1695883) (lf 1695883)) (node (lf 9298240007367613317292) (lf 1062970465587003406) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3359035)) (node (node (lf 1466419) (lf 8486529186987256873000) (lf 1466419) (lf 1466419)) (node (lf 14967038163) (lf 1153024867290767420) (lf 14967038163) (lf 14967038163)) (node (lf 7852564533) (lf 7305649328194964455450) (lf 7852564533) (lf 7852564533)) (lf 3539321))) (node (node (node (lf 3556974613) (lf 1008900883859898412) (lf 3556974613) (lf 3556974613)) (node (lf 33539064504365) (lf 1080989268317175908) (lf 33539064504365) (lf 33539064504365)) (node (lf 105785658228184424664121374) (lf 1153002877057400840) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358985967) (lf 8191237177614407335996) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 12819095707) (lf 1008913531800387648) (lf 12819095707) (lf 12819095707)) (node (lf 2105537) (lf 140749501890568) (lf 2105537) (lf 2105537)) (node (lf 1108016365720846502) (lf 1062930883167813646) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3416479) (lf 8781650099156684619868) (lf 3416479) (lf 3416479))) (node (node (lf 101166412513444) (lf 1144037463741677664) (lf 101166412513444) (lf 101166412513444)) (node (lf 7449731143) (lf 98416626106394) (lf 7449731143) (lf 7449731143)) (node (lf 140203773255855) (lf 9445426601454356086804) (lf 140203773255855) (lf 140203773255855)) (lf 3211591)) (node (node (lf 101716973625493) (lf 8855301941074556616748) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711868617) (lf 1153029268759904324) (lf 16711868617) (lf 16711868617)) (node (lf 974935) (lf 882790194729222170) (lf 974935) (lf 974935)) (lf 864774700667502616)))) (node (node (node (node (lf 1204363) (lf 864777999202385950) (lf 1204363) (lf 1204363)) (node (lf 1466519) (lf 9298023803242437673012) (lf 1466519) (lf 1466519)) (node (lf 6376104027) (lf 135805524607056) (lf 6376104027) (lf 6376104027)) (node (lf 16980598971) (lf 8707863086577828479002) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268893319) (lf 1116999921649516590) (lf 10268893319) (lf 10268893319)) (node (lf 139101174472885) (lf 8855473108646722584676) (lf 139101174472885) (lf 139101174472885)) (node (lf 141302345490653) (lf 882808885621522440) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023743073) (lf 9445795918614033694780) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 29140078370853) (lf 125357748478052) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172895966150788) (lf 120958292295694) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 909419) (lf 1153011673150554126) (lf 909419) (lf 909419)) (lf 3293455)) (node (node (lf 12684992677) (lf 1135043454868357240) (lf 12684992677) (lf 12684992677)) (node (lf 14698602707) (lf 1112510065246175268) (lf 14698602707) (lf 14698602707)) (node (lf 17248952559) (lf 8117450179329202356244) (lf 17248952559) (lf 17248952559)) (lf 3539287))) (node (node (node (lf 13355901063) (lf 878296496611885096) (lf 13355901063) (lf 13355901063)) (node (lf 12416622761) (lf 9298239979323086733370) (lf 12416622761) (lf 12416622761)) (node (lf 1810525) (lf 1071978764487606323) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672121417788) (lf 8191237164420267802660) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1253525) (lf 1116991672963498036) (lf 1253525) (lf 1253525)) (node (lf 4228243487) (lf 98416222961672) (lf 4228243487) (lf 4228243487)) (node (lf 1876069) (lf 990900775847247880) (lf 1876069) (lf 1876069)) (node (lf 141304359002337) (lf 8707863109667572662340) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 125905424130181) (lf 1035944471856726100) (lf 125905424130181) (lf 125905424130181)) (node (lf 647235) (lf 882803943187972116) (lf 647235) (lf 647235)) (node (lf 139104396091621) (lf 108857020432398) (lf 139104396091621) (lf 139104396091621)) (lf 3244331)) (node (node (lf 1581231) (lf 900825489865179176) (lf 1581231) (lf 1581231)) (node (lf 14832803989) (lf 103362079621180) (lf 14832803989) (lf 14832803989)) (node (lf 1859795) (lf 8191345242015231868948) (lf 1859795) (lf 1859795)) (lf 3309935))) (node (node (node (lf 1812111379) (lf 1080971124227833896) (lf 1812111379) (lf 1812111379)) (node (lf 138001394393243) (lf 9372081002112122585152) (lf 138001394393243) (lf 138001394393243)) (node (lf 1135030266232471756) (lf 130849265795080) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 139104664395965) (lf 8707854084876131860516) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6241624091) (lf 1116994971498381370) (lf 6241624091) (lf 6241624091)) (node (lf 11806492703664705601592) (lf 12013142024) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1099004218327990436) (lf 1153043558988234760) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 9482770506747171700928) (lf 9445795924111591833670) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 15503532199) (lf 1135024766928781398) (lf 15503532199) (lf 15503532199)) (node (lf 1794187) (lf 1071938082557026324) (lf 1794187) (lf 1794187)) (node (lf 69826572574823) (lf 1071978764487606286) (lf 69826572574823) (lf 69826572574823)) (lf 3350935)) (node (node (lf 417811) (lf 9150620980841263448104) (lf 417811) (lf 417811)) (node (lf 14967038103) (lf 107764152664132) (lf 14967038103) (lf 14967038103)) (node (lf 16712114405) (lf 8707601877799440515098) (lf 16712114405) (lf 16712114405)) (lf 3416479))) (node (node (node (lf 99516071190675) (lf 1080958477897957420) (lf 99516071190675) (lf 99516071190675)) (node (lf 68723570860077) (lf 1117019164847833190) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699612319) (lf 891797393312530440) (lf 140202699612319) (lf 140202699612319)) (node (lf 140204578824415) (lf 891816085681651772) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 999903581552459926) (lf 1035935129564659776) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 680003) (lf 135799618306062) (lf 680003) (lf 680003)) (node (lf 7584145509) (lf 846761396367736846) (lf 7584145509) (lf 7584145509)) (node (lf 3383707) (lf 9445804943405474496604) (lf 3383707) (lf 3383707))) (node (node (lf 7181017123) (lf 1117018061242564708) (lf 7181017123) (lf 7181017123)) (node (lf 7449731087) (lf 1112518860668239898) (lf 7449731087) (lf 7449731087)) (node (lf 9372026984762365821102) (lf 738671708118220820) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3195211)) (node (node (lf 134702322458773) (lf 1144024268058640428) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711950549) (lf 1112510067527876678) (lf 16711950549) (lf 16711950549)) (node (lf 2023639) (lf 8781532969282489057306) (lf 2023639) (lf 2023639)) (lf 954846693215076376))))) (node (node (node (node (node (lf 548899) (lf 1026904287253135384) (lf 548899) (lf 548899)) (node (lf 466967) (lf 9298239971626505338924) (lf 466967) (lf 466967)) (node (lf 16711950537) (lf 1071965570347876403) (lf 16711950537) (lf 16711950537)) (node (lf 16712114361) (lf 8707755000186771390490) (lf 16712114361) (lf 16712114361))) (node (node (lf 954846693886673028) (lf 1135001673426501676) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362575917) (lf 1144050658216755320) (lf 4362575917) (lf 4362575917)) (node (lf 9371954918371161194654) (lf 1071941381091704840) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445881521099733975230) (lf 990895278289190972) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1843359) (lf 1116999922857476160) (lf 1843359) (lf 1843359)) (node (lf 1859779) (lf 98417296834574) (lf 1859779) (lf 1859779)) (node (lf 8121016361) (lf 999883785980035086) (lf 8121016361) (lf 8121016361)) (lf 3326217)) (node (node (lf 1342130966965370914) (lf 1080990367493259366) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1513271053890756686) (lf 846775147242684452) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926084202605) (lf 9445471637450629873684) (lf 70926084202605) (lf 70926084202605)) (lf 3211601))) (node (node (node (lf 1597603) (lf 963857191004717086) (lf 1597603) (lf 1597603)) (node (lf 4362543157) (lf 8855446060660679245876) (lf 4362543157) (lf 4362543157)) (node (lf 6107586587) (lf 140749501890640) (lf 6107586587) (lf 6107586587)) (node (lf 16846119099) (lf 7231970443788607258660) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429708439) (lf 864790093830291508) (lf 14429708439) (lf 14429708439)) (node (lf 1135012671898730676) (lf 9372063014101892137072) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 17248821469) (lf 1062952873400696840) (lf 17248821469) (lf 17248821469)) (node (lf 70926889590849) (lf 8781541999571487998020) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 10773348923201055662114) (lf 131954818703472) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 127007486189767) (lf 130849266098190) (lf 127007486189767) (lf 127007486189767)) (node (lf 16846282987) (lf 999902477677985806) (lf 16846282987) (lf 16846282987)) (lf 3408153)) (node (node (lf 1433647) (lf 1144052856904466556) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 1071955128611618852) (lf 46734814781461) (lf 46734814781461)) (node (lf 958547) (lf 891794095449096212) (lf 958547) (lf 958547)) (lf 3440993))) (node (node (node (lf 145138219294726) (lf 878307491728326696) (lf 145138219294726) (lf 145138219294726)) (node (lf 16711688377) (lf 1117002671636545600) (lf 16711688377) (lf 16711688377)) (node (lf 8389402717) (lf 1153057310265835630) (lf 8389402717) (lf 8389402717)) (node (lf 139105067180253) (lf 8117459195324550135844) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6107160603) (lf 1144021519816441908) (lf 6107160603) (lf 6107160603)) (node (lf 17114341567) (lf 135800021008392) (lf 17114341567) (lf 17114341567)) (node (lf 6778560549) (lf 120952453726216) (lf 6778560549) (lf 6778560549)) (node (lf 141304358904033) (lf 990900775847329862) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 8412490009117514285188) (lf 1135023667417153620) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1679555) (lf 81371847065620) (lf 1679555) (lf 1679555)) (node (lf 139104127590605) (lf 1153030364848504846) (lf 139104127590605) (lf 139104127590605)) (lf 3506485)) (node (node (lf 16174817453) (lf 1026930677478359080) (lf 16174817453) (lf 16174817453)) (node (lf 121510330671253) (lf 999902477677985843) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121131109) (lf 8781650059574266019860) (lf 8121131109) (lf 8121131109)) (lf 3539315))) (node (node (node (lf 10403111059) (lf 1144006673658003496) (lf 10403111059) (lf 10403111059)) (node (lf 1126003273486450842) (lf 1144031966519083094) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332690001951) (lf 882786895388639240) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445872513899808129212) (lf 9445732855025110859812) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1302559) (lf 109964048818240) (lf 1302559) (lf 1302559)) (node (lf 1581247) (lf 122052099334152) (lf 1581247) (lf 1581247)) (node (lf 7449927751) (lf 738671705165299726) (lf 7449927751) (lf 7449927751)) (node (lf 3162371) (lf 1153042459476590672) (lf 3162371) (lf 3162371))) (node (node (lf 1384489) (lf 1080987065200279648) (lf 1384489) (lf 1384489)) (node (lf 15906611405) (lf 806234503587856410) (lf 15906611405) (lf 15906611405)) (node (lf 110621361578709332567638062) (lf 6936669407425293664276) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3547567)) (node (node (lf 1482805) (lf 900818893063749676) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 999906881429028932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549813) (lf 846761397710192666) (lf 16980549813) (lf 16980549813)) (lf 3539327)))) (node (node (node (node (lf 1204357) (lf 1116999920173121560) (lf 1204357) (lf 1204357)) (node (lf 1515699) (lf 1144024268192858158) (lf 1515699) (lf 1515699)) (node (lf 1117015867253227720) (lf 120952453726259) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 8523849851) (lf 1062934181703188506) (lf 8523849851) (lf 8523849851))) (node (node (lf 954862087250813060) (lf 109964250431534) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 68723570810925) (lf 9298194964217533874272) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843297) (lf 891802890870751240) (lf 1843297) (lf 1843297)) (node (lf 70927023841401) (lf 1153024867290447932) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1843393) (lf 1144021520621748288) (lf 1843393) (lf 1843393)) (node (lf 178127595151426) (lf 107764152565774) (lf 178127595151426) (lf 178127595151426)) (node (lf 8121098281) (lf 882795691481792526) (lf 8121098281) (lf 8121098281)) (lf 3260685)) (node (node (lf 7315234853) (lf 1144040762276560998) (lf 7315234853) (lf 7315234853)) (node (lf 184725470445649) (lf 1112497970618089508) (lf 184725470445649) (lf 184725470445649)) (node (lf 70926084202577) (lf 8117414150532183326740) (lf 70926084202577) (lf 70926084202577)) (lf 3391829))) (node (node (node (lf 13221798021) (lf 1080971123556745246) (lf 13221798021) (lf 13221798021)) (node (lf 4362543145) (lf 9298023806540972556346) (lf 4362543145) (lf 4362543145)) (node (lf 16846135515) (lf 1071977664975962163) (lf 16846135515) (lf 16846135515)) (node (lf 70926889607261) (lf 8191201135623248773156) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 13745439023113) (lf 954870335466537012) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564735) (lf 98416223772692) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 107757508788232) (lf 6913040483) (lf 6913040483)) (node (lf 70926621089889) (lf 1062957271447371844) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 99517145063587) (lf 138551888470140) (lf 99517145063587) (lf 99517145063587)) (node (lf 8486466157489772093634) (lf 738671706172063764) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68726792429613) (lf 891820483057057806) (lf 68726792429613) (lf 68726792429613)) (lf 3375389)) (node (node (lf 16040583343) (lf 9150666008041444212760) (lf 16040583343) (lf 16040583343)) (node (lf 14295916741) (lf 882808885621522483) (lf 14295916741) (lf 14295916741)) (node (lf 2007267) (lf 8781541973183208931348) (lf 2007267) (lf 2007267)) (lf 3309929))) (node (node (node (lf 25840603750407) (lf 963862688562855976) (lf 25840603750407) (lf 25840603750407)) (node (lf 9150449853405299277976) (lf 9298167925027583557696) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103322218709) (lf 103358119657480) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224719069) (lf 9445624768634053771300) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 981871590588432522) (lf 109964250529850) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12819226783) (lf 103358119960584) (lf 12819226783) (lf 12819226783)) (node (lf 134706081079493) (lf 140746078945288) (lf 134706081079493) (lf 134706081079493)) (node (lf 141304224751809) (lf 8191345269503022563398) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1368103) (lf 1008923977362178134) (lf 1368103) (lf 1368103)) (node (lf 1695939) (lf 990873289868673044) (lf 1695939) (lf 1695939)) (node (lf 8855504637150434525356) (lf 130849266335758) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3424567)) (node (node (lf 1974441) (lf 1144024267790204968) (lf 1974441) (lf 1974441)) (node (lf 1761367) (lf 1071960072789655603) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 9445804903823055896596) (lf 8389566549) (lf 8389566549)) (lf 3424633))) (node (node (node (lf 1220629) (lf 878307491996762156) (lf 1220629) (lf 1220629)) (node (lf 35738222026797) (lf 1135030264822464608) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825364418591) (lf 999880487445102600) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023726687) (lf 7305793462074738245692) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 52231030431759) (lf 963875882702389312) (lf 52231030431759) (lf 52231030431759)) (node (lf 17248559293) (lf 130849266098184) (lf 17248559293) (lf 17248559293)) (node (lf 127008828350631) (lf 81369229328398) (lf 127008828350631) (lf 127008828350631)) (node (lf 3252619) (lf 1071986461069115472) (lf 3252619) (lf 3252619))) (node (node (lf 3825541129) (lf 1135030260728823904) (lf 3825541129) (lf 3825541129)) (node (lf 7449747535) (lf 882803943590625306) (lf 7449747535) (lf 7449747535)) (node (lf 140203773485231) (lf 8191048004439824875540) (lf 140203773485231) (lf 140203773485231)) (lf 3293509)) (node (node (lf 93091568025198314593337364) (lf 8855274919476792344620) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150809) (lf 1071964470836232243) (lf 14430150809) (lf 14430150809)) (node (lf 991351) (lf 8781496940485470027802) (lf 991351) (lf 991351)) (lf 756688309610414104)))) (node (node (node (node (lf 1204359) (lf 756691608145297438) (lf 1204359) (lf 1204359)) (node (lf 2023609) (lf 8855274923874838855732) (lf 2023609) (lf 2023609)) (node (lf 1117015867253129368) (lf 122053777408080) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 17114833147) (lf 8707854079378573721626) (lf 17114833147) (lf 17114833147))) (node (node (lf 5838725143) (lf 1080959577409585198) (lf 5838725143) (lf 5838725143)) (node (lf 139101174472891) (lf 9298276029010826690656) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010313297) (lf 1062939679260966920) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023808625) (lf 9445723861019995635772) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 11208532131) (lf 117661167542358) (lf 11208532131) (lf 11208532131)) (node (lf 7822338331541218279556) (lf 12013142030) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925227) (lf 999889283538255886) (lf 1925227) (lf 1925227)) (lf 3211535)) (node (node (lf 4094009381) (lf 1135039060579942512) (lf 4094009381) (lf 4094009381)) (node (lf 14430150867) (lf 990882084149420068) (lf 14430150867) (lf 14430150867)) (node (lf 8657969233) (lf 9445579723841686962196) (lf 8657969233) (lf 8657969233)) (lf 3408215))) (node (node (node (lf 2617319431) (lf 1144001176099864606) (lf 2617319431) (lf 2617319431)) (node (lf 8120639529) (lf 1144024268998164538) (lf 8120639529) (lf 8120639529)) (node (lf 14967070875) (lf 1153057309057876060) (lf 14967070875) (lf 14967070875)) (node (lf 68727329366109) (lf 7305793448880598712356) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10268893333) (lf 1026919680415924276) (lf 10268893333) (lf 10268893333)) (node (lf 8523358271) (lf 12012601352) (lf 8523358271) (lf 8523358271)) (node (lf 15772475619) (lf 1071964470836232200) (lf 15772475619) (lf 15772475619)) (node (lf 116061638510497148122693696) (lf 8707854102468317904964) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 125905692598437) (lf 1008922874092453972) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486466157489704943750) (lf 846775146168942612) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314358828) (lf 1062957271447273486) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3309861)) (node (node (lf 12953444521) (lf 9372026940224896368670) (lf 12953444521) (lf 12953444521)) (node (lf 117112149942421) (lf 891816088298897468) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056419) (lf 1062930883168305172) (lf 2056419) (lf 2056419)) (lf 3309933))) (node (node (node (lf 1216014783430647814) (lf 1035920282600914984) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 94905178124558541550665754) (lf 9372026958916594040896) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232520916) (lf 120952453185544) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141304224522429) (lf 1071946878650286116) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 221205) (lf 1008908580441292858) (lf 221205) (lf 221205)) (node (lf 1581121) (lf 108856349188104) (lf 1581121) (lf 1581121)) (node (lf 1099008066820260036) (lf 1153042459476590600) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 141303956250817) (lf 8707863110767084290118) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 11342766243) (lf 1117010364661170262) (lf 11342766243) (lf 11342766243)) (node (lf 1794243) (lf 1062947928283119636) (lf 1794243) (lf 1794243)) (node (lf 1957999) (lf 1071977664975962126) (lf 1957999) (lf 1957999)) (lf 3440955)) (node (node (lf 434227) (lf 8855464068462118993960) (lf 434227) (lf 434227)) (node (lf 14430134471) (lf 1153057306910392380) (lf 14430134471) (lf 14430134471)) (node (lf 7852433461) (lf 738675006653104154) (lf 7852433461) (lf 7852433461)) (lf 3187075))) (node (node (node (lf 5704458261) (lf 1026915282369413164) (lf 5704458261) (lf 5704458261)) (node (lf 4094124085) (lf 1117018065336205412) (lf 4094124085) (lf 4094124085)) (node (lf 123710025195735) (lf 738675003700232200) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304358985951) (lf 8707746011679214305340) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 14966579355) (lf 1026926277485690944) (lf 14966579355) (lf 14966579355)) (node (lf 1597507) (lf 140754065293320) (lf 1597507) (lf 1597507)) (node (lf 1108012517094375590) (lf 1071938082556772366) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3449251) (lf 9445732885811436437596) (lf 3449251) (lf 3449251))) (node (node (lf 3154485283) (lf 1035953271707844708) (lf 3154485283) (lf 3154485283)) (node (lf 5302181903) (lf 84670381948954) (lf 5302181903) (lf 5302181903)) (node (lf 9372026984762366017742) (lf 6936714443421567451156) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3227975)) (node (node (lf 103915996881045) (lf 9298023798844391161900) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430052505) (lf 1153057307447263300) (lf 14430052505) (lf 14430052505)) (node (lf 2040055) (lf 8117450182627737239578) (lf 2040055) (lf 2040055)) (lf 878307490654584856)))) (node (node (node (node (lf 1335435) (lf 878307491057238046) (lf 1335435) (lf 1335435)) (node (lf 1564839) (lf 1035937877538422836) (lf 1564839) (lf 1564839)) (node (lf 8255152219) (lf 130849266335795) (lf 8255152219) (lf 8255152219)) (node (lf 17114816747) (lf 8781650062872800903194) (lf 17114816747) (lf 17114816747))) (node (node (lf 14429659287) (lf 1135002772938129454) (lf 14429659287) (lf 14429659287)) (node (lf 139101174472877) (lf 9150621013826612281444) (lf 139101174472877) (lf 139101174472877)) (node (lf 15101321437) (lf 891816085010481160) (lf 15101321437) (lf 15101321437)) (node (lf 70927023743041) (lf 9445804925813288452156) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 55528357437477) (lf 125357748936804) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630279) (lf 135804450734094) (lf 1630279) (lf 1630279)) (node (lf 1007723) (lf 882808885621522446) (lf 1007723) (lf 1007723)) (lf 3326223)) (node (node (lf 15906218149) (lf 1135043458626453624) (lf 15906218149) (lf 15906218149)) (node (lf 14430134419) (lf 1062939679261089828) (lf 14430134419) (lf 14430134419)) (node (lf 17248952557) (lf 8191237155624174780436) (lf 17248952557) (lf 17248952557)) (lf 3195229))) (node (node (node (lf 13356032135) (lf 783718703467708456) (lf 13356032135) (lf 13356032135)) (node (lf 12416622745) (lf 9372026955618059157562) (lf 12416622745) (lf 12416622745)) (node (lf 6510321755) (lf 1112519964743286878) (lf 6510321755) (lf 6510321755)) (node (lf 114852675792886373586534460) (lf 8707745998485074772004) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1515673) (lf 1116999922052169780) (lf 1515673) (lf 1515673)) (node (lf 8523341871) (lf 81371846574088) (lf 8523341871) (lf 8523341871)) (node (lf 6778806341) (lf 999907975236206600) (lf 6778806341) (lf 6778806341)) (node (lf 141304359002305) (lf 8781650085962545086532) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 125906229502117) (lf 1080980468130512980) (lf 125906229502117) (lf 125906229502117)) (node (lf 876623) (lf 1112496870032703508) (lf 876623) (lf 876623)) (node (lf 132507057823949) (lf 990900775847247886) (lf 132507057823949) (lf 132507057823949)) (lf 3309867)) (node (node (lf 16174817455) (lf 8265006128515753967656) (lf 16174817455) (lf 16174817455)) (node (lf 16443416773) (lf 135802303152188) (lf 16443416773) (lf 16443416773)) (node (lf 1859763) (lf 8707854076080038838292) (lf 1859763) (lf 1859763)) (lf 3342703))) (node (node (node (lf 82814444134824463330082835) (lf 1116985075893731368) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 138001528610971) (lf 1035944475950366804) (lf 138001528610971) (lf 138001528610971)) (node (lf 1826911) (lf 140746078404616) (lf 1826911) (lf 1826911)) (node (lf 139104127525053) (lf 8781641061171104284708) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 499733) (lf 1116999922454822970) (lf 499733) (lf 499733)) (node (lf 1441222253865320508) (lf 16576544776) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 9003074083391570215076) (lf 1071986461069115400) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 9482770506747171569856) (lf 9445804931310846591046) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 15503515811) (lf 1144031962425442390) (lf 15503515811) (lf 15503515811)) (node (lf 1925259) (lf 1071955127537877012) (lf 1925259) (lf 1925259)) (node (lf 62129856897071) (lf 1071986461069115406) (lf 62129856897071) (lf 62129856897071)) (lf 3375425)) (node (node (lf 1482931) (lf 9150666016837537234984) (lf 1482931) (lf 1482931)) (node (lf 14430036119) (lf 107760126132292) (lf 14430036119) (lf 14430036119)) (node (lf 16712114389) (lf 8781388854094412939290) (lf 16712114389) (lf 16712114389)) (lf 3359103))) (node (node (node (lf 117110136283283) (lf 1080958476085649452) (lf 117110136283283) (lf 117110136283283)) (node (lf 8389107771) (lf 1144040762612105318) (lf 8389107771) (lf 8389107771)) (node (lf 140202699579551) (lf 84667764260872) (lf 140202699579551) (lf 140202699579551)) (node (lf 140204578824383) (lf 8117459208518689669180) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1302681) (lf 1080969473014235200) (lf 1302681) (lf 1302681)) (node (lf 811075) (lf 84665818103822) (lf 811075) (lf 811075)) (node (lf 8121016421) (lf 882790193923571726) (lf 8121016421) (lf 8121016421)) (node (lf 3178761) (lf 8781713150650979549278) (lf 3178761) (lf 3178761))) (node (node (lf 7181033507) (lf 1117018065000661092) (lf 7181033507) (lf 7181033507)) (node (lf 14966972615) (lf 1071941381091909658) (lf 14966972615) (lf 14966972615)) (node (lf 9372026984762097385646) (lf 8117306064141126238228) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3260747)) (node (node (lf 9002857885867424759972) (lf 8855446056262632734764) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101239449) (lf 1062958370958917683) (lf 15101239449) (lf 15101239449)) (node (lf 2039929) (lf 9445615755937240875034) (lf 2039929) (lf 2039929)) (lf 954870333587488792))))) (node (node (node (node (node (lf 1161964990027153414) (lf 1035911486507892760) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 417815) (lf 9372026947921477763116) (lf 417815) (lf 417815)) (node (lf 15101141145) (lf 1071965570952183878) (lf 15101141145) (lf 15101141145)) (node (lf 17249018041) (lf 8781541976481743814682) (lf 17249018041) (lf 17249018041))) (node (node (lf 954862087250813074) (lf 1144008872681259052) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 68723839311917) (lf 1144052857240010876) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918371161129118) (lf 1153006175592333320) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9445881518900173848766) (lf 999902477678149692) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1581209) (lf 1135012668542779456) (lf 1581209) (lf 1581209)) (node (lf 1613893) (lf 103358119960590) (lf 1613893) (lf 1613893)) (node (lf 8121098341) (lf 1062934181702746126) (lf 8121098341) (lf 8121098341)) (lf 3178765)) (node (node (lf 1417261) (lf 1117019164512288870) (lf 1417261) (lf 1417261)) (node (lf 184724396580942) (lf 882803944261713956) (lf 184724396580942) (lf 184724396580942)) (node (lf 62129856946257) (lf 7231970434992514236436) (lf 62129856946257) (lf 62129856946257)) (lf 3244369))) (node (node (node (lf 7158066364012550996100) (lf 1008893187278503966) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825639465) (lf 9150666023434607001652) (lf 3825639465) (lf 3825639465)) (node (lf 8255135771) (lf 1062970465587003443) (lf 8255135771) (lf 8255135771)) (node (lf 9372081034554964132026) (lf 7305757420083579682852) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14429642887) (lf 878307492533633076) (lf 14429642887) (lf 14429642887)) (node (lf 1135012671898730668) (lf 9372081028500401651824) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1843421) (lf 1071960072789655560) (lf 1843421) (lf 1843421)) (node (lf 70926889525345) (lf 9445624786226239815748) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 10773348927599102173218) (lf 136352864755832) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 127008023060679) (lf 140746078707726) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941613) (lf 1062952873400696846) (lf 1941613) (lf 1941613)) (lf 3424537)) (node (node (lf 4228243471) (lf 900818891721572376) (lf 4228243471) (lf 4228243471)) (node (lf 51132995510293) (lf 1071946879254511652) (lf 51132995510293) (lf 51132995510293)) (node (lf 958515) (lf 8117459186528457113620) (lf 958515) (lf 958515)) (lf 3490145))) (node (node (node (lf 145138219417609) (lf 109962438205480) (lf 145138219417609) (lf 145138219417609)) (node (lf 12416524441) (lf 1144024269400817728) (lf 12416524441) (lf 12416524441)) (node (lf 8389369941) (lf 81365202747400) (lf 8389369941) (lf 8389369941)) (node (lf 139105067180221) (lf 8191246171619522560036) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10404369013426501148690) (lf 864793392365174842) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12819325103) (lf 90163376324616) (lf 12819325103) (lf 12819325103)) (node (lf 130307497681093) (lf 122052099571720) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304358772929) (lf 999907975236288582) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 8412526037914533249156) (lf 1144030862913814612) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1794253) (lf 135799618797588) (lf 1794253) (lf 1794253)) (node (lf 139104127590573) (lf 120952453726222) (lf 139104127590573) (lf 139104127590573)) (lf 3522869)) (node (node (lf 1974445) (lf 1035937876733116456) (lf 1974445) (lf 1974445)) (node (lf 134705007206549) (lf 999902479355985980) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121131093) (lf 9445732846229017837588) (lf 8121131093) (lf 8121131093)) (lf 3195253))) (node (node (node (lf 14161207443) (lf 810742500255236140) (lf 14161207443) (lf 14161207443)) (node (lf 1126004372998078618) (lf 1035951073020133472) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825498701855) (lf 891794094777597960) (lf 69825498701855) (lf 69825498701855)) (node (lf 9335178535360133824700) (lf 8781713118765142343716) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 17044242358287) (lf 109964250579008) (lf 17044242358287) (lf 17044242358287)) (node (lf 17248559295) (lf 135804584968200) (lf 17248559295) (lf 17248559295)) (node (lf 108203214782563297027211302) (lf 846758097832804366) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3187075) (lf 1062971565098647632) (lf 3187075) (lf 3187075))) (node (node (lf 2751782949) (lf 1080987068958376032) (lf 2751782949) (lf 2751782949)) (node (lf 1695823) (lf 846761396367941658) (lf 1695823) (lf 1695823)) (node (lf 140203907735783) (lf 7231817312605183361044) (lf 140203907735783) (lf 140203907735783)) (lf 3178821)) (node (node (lf 33538661720085) (lf 9297969755648862617644) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101255893) (lf 1062957271447273523) (lf 15101255893) (lf 15101255893)) (node (lf 16443547861) (lf 8117414153830718210074) (lf 16443547861) (lf 16443547861)) (lf 3309953)))) (node (node (node (node (lf 1335429) (lf 1134990678310223896) (lf 1335429) (lf 1335429)) (node (lf 1564857) (lf 8855446057362144362542) (lf 1564857) (lf 1564857)) (node (lf 1008923978503880856) (lf 120958292295760) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 8389615723) (lf 1071941381092147226) (lf 8389615723) (lf 8389615723))) (node (node (lf 1237015) (lf 954858787842981934) (lf 1237015) (lf 1237015)) (node (lf 8389107765) (lf 9150666047623862812768) (lf 8389107765) (lf 8389107765)) (node (lf 53332690051153) (lf 90165322481672) (lf 53332690051153) (lf 53332690051153)) (node (lf 70927023841393) (lf 8191345264005464424508) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 123158188507288) (lf 116561655455828) (lf 123158188507288) (lf 123158188507288)) (node (lf 125908377215173) (lf 135802839924750) (lf 125908377215173) (lf 125908377215173)) (node (lf 1621357445350457384) (lf 891802890870751246) (lf 1621357445350457384) (lf 1621357445350457384)) (lf 3293453)) (node (node (lf 499757) (lf 1117024658312331376) (lf 499757) (lf 499757)) (node (lf 1728595) (lf 90165322604580) (lf 1728595) (lf 1728595)) (node (lf 8657969261) (lf 8191201126827155750932) (lf 8657969261) (lf 8657969261)) (lf 3424597))) (node (node (node (lf 1105927) (lf 1116979578335592478) (lf 1105927) (lf 1105927)) (node (lf 4362543129) (lf 1035937877941076026) (lf 4362543129) (lf 4362543129)) (node (lf 14832853147) (lf 1071977665580089436) (lf 14832853147) (lf 14832853147)) (node (lf 68727732019293) (lf 8707709969688055742500) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1261038683667218452) (lf 963869285632622644) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4362592315) (lf 98417297514532) (lf 4362592315) (lf 4362592315)) (node (lf 6778806307) (lf 990899676335603720) (lf 6778806307) (lf 6778806307)) (node (lf 70926621089857) (lf 1071964470836330564) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 125905424130211) (lf 139651399639166) (lf 125905424130211) (lf 125905424130211)) (node (lf 7896134315035445444742) (lf 806234503185203220) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13429734148749317144620) (lf 107757508788238) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3490077)) (node (node (lf 130854635823270) (lf 9372026936926361485336) (lf 130854635823270) (lf 130854635823270)) (node (lf 14295916693) (lf 882808893070671932) (lf 14295916693) (lf 14295916693)) (node (lf 2007219) (lf 9445624759837960749076) (lf 2007219) (lf 2007219)) (lf 3178861))) (node (node (node (lf 43433863667727) (lf 1008898684836642856) (lf 43433863667727) (lf 43433863667727)) (node (lf 1531963) (lf 9371954901322555981888) (lf 1531963) (lf 1531963)) (node (lf 139103053717709) (lf 107756703039496) (lf 139103053717709) (lf 139103053717709)) (node (lf 141304224719037) (lf 990882084149657636) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 981886983952621706) (lf 954865384912748602) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 17114325167) (lf 103366105989128) (lf 17114325167) (lf 17114325167)) (node (lf 134706081079461) (lf 999920069864292360) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304224686305) (lf 8707854103567829532742) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 3154452519) (lf 1026938372113596502) (lf 3154452519) (lf 3154452519)) (node (lf 1794255) (lf 1112510064172433428) (lf 1794255) (lf 1794255)) (node (lf 9298240007368015970476) (lf 140746078945294) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3506487)) (node (node (lf 1974465) (lf 8855446054063609479208) (lf 1974465) (lf 1974465)) (node (lf 12618104422856248672278) (lf 1153024867290284083) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389566517) (lf 6936714446720102334490) (lf 8389566517) (lf 8389566517)) (lf 3449251))) (node (node (node (lf 1677893651) (lf 109964250415148) (lf 1677893651) (lf 1677893651)) (node (lf 4362575931) (lf 1144037464077221984) (lf 4362575931) (lf 4362575931)) (node (lf 105785658228184424664186958) (lf 1062930883167813640) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 115457138711704186634747966) (lf 882808886426894396) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10551960982613777399830) (lf 963877535526600768) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581241) (lf 130853897093128) (lf 1581241) (lf 1581241)) (node (lf 131407143297191) (lf 990873288056143886) (lf 131407143297191) (lf 131407143297191)) (node (lf 3318163) (lf 1153052355081388112) (lf 3318163) (lf 3318163))) (node (node (lf 11342766245) (lf 1135030264486920288) (lf 11342766245) (lf 11342766245)) (node (lf 5436465167) (lf 1112496870435356698) (lf 5436465167) (lf 5436465167)) (node (lf 140203773452495) (lf 8707556838504631844884) (lf 140203773452495) (lf 140203773452495)) (lf 3342661)) (node (node (lf 93091568007182266614972436) (lf 9297996777246626889772) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15101255881) (lf 1071964475467087940) (lf 15101255881) (lf 15101255881)) (node (lf 1040503) (lf 9445579727140221845530) (lf 1040503) (lf 1040503)) (lf 774702708119928856)))) (node (node (node (node (lf 1335431) (lf 774706006654812190) (lf 1335431) (lf 1335431)) (node (lf 1564851) (lf 9297996781644673400884) (lf 1564851) (lf 1564851)) (node (lf 1117015867118911640) (lf 135804584968272) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16980599019) (lf 8781641055673546145818) (lf 16980599019) (lf 16980599019))) (node (node (lf 10268893331) (lf 1080971124630487086) (lf 10268893331) (lf 10268893331)) (node (lf 139100906021045) (lf 9372063005305799114848) (lf 139100906021045) (lf 139100906021045)) (node (lf 1585337444088922204) (lf 1071946878649925640) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 70927023808609) (lf 8707863105269526151228) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 15235063971) (lf 123158725222496) (lf 15235063971) (lf 15235063971)) (node (lf 8412634141899923931268) (lf 16576544782) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449976939) (lf 1062939679260966926) (lf 7449976939) (lf 7449976939)) (lf 3244303)) (node (node (lf 7315234853) (lf 1144046256076603504) (lf 7315234853) (lf 7315234853)) (node (lf 14698586323) (lf 990890335318802468) (lf 14698586323) (lf 14698586323)) (node (lf 141303419363565) (lf 7305793440084505690132) (lf 141303419363565) (lf 141303419363565)) (lf 3424599))) (node (node (node (lf 4764803079) (lf 1144021518340046878) (lf 4764803079) (lf 4764803079)) (node (lf 8120639513) (lf 8855446063959214129210) (lf 8120639513) (lf 8120639513)) (node (lf 14698569883) (lf 1062971565098647603) (lf 14698569883) (lf 14698569883)) (node (lf 68726792364093) (lf 882795692287361060) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1253527) (lf 1035926879670681652) (lf 1253527) (lf 1253527)) (node (lf 4228341791) (lf 16576004104) (lf 4228341791) (lf 4228341791)) (node (lf 15504007331) (lf 1153029265336860680) (lf 15504007331) (lf 15504007331)) (node (lf 141304359002361) (lf 8781641078763290329156) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 99517145063557) (lf 1008922877850550356) (lf 99517145063557) (lf 99517145063557)) (node (lf 13490512069) (lf 846758101792555028) (lf 13490512069) (lf 13490512069)) (node (lf 139104396091627) (lf 1071964470836232206) (lf 139104396091627) (lf 139104396091627)) (lf 3326245)) (node (node (lf 1433769) (lf 900814494748737576) (lf 1433769) (lf 1433769)) (node (lf 14832804037) (lf 103359462211635) (lf 14832804037) (lf 14832804037)) (node (lf 2056403) (lf 1071938082557263892) (lf 2056403) (lf 2056403)) (lf 3342701))) (node (node (node (lf 1216014783430770703) (lf 1035935127954047016) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 105016045559963) (lf 9298276011418640646208) (lf 105016045559963) (lf 105016045559963)) (node (lf 1135030266232520908) (lf 122052099031048) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 139104664527069) (lf 1153011673150914596) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 499739) (lf 1080966174479351866) (lf 499739) (lf 499739)) (node (lf 1441187619047702584) (lf 135802974158856) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1099008066820260004) (lf 1062971565098647560) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141303419248833) (lf 9445732873716808532038) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 11745435815) (lf 1117010368419266646) (lf 11745435815) (lf 11745435815)) (node (lf 1925315) (lf 1062930883906732052) (lf 1925315) (lf 1925315)) (node (lf 62129856929895) (lf 1153042459476590606) (lf 62129856929895) (lf 62129856929895)) (lf 3506491)) (node (node (lf 483379) (lf 9150611973642008690728) (lf 483379) (lf 483379)) (node (lf 14430134423) (lf 1112497972765573188) (lf 14430134423) (lf 14430134423)) (node (lf 112434676557187076642734132) (lf 8117306067439661121562) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 3219847))) (node (node (node (lf 46732801155093) (lf 1035922481624170540) (lf 46732801155093) (lf 46732801155093)) (node (lf 68723570860085) (lf 1144039663100477540) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025097375) (lf 846761396367736840) (lf 123710025097375) (lf 123710025097375)) (node (lf 141304358887647) (lf 8781532987974186729532) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14966579351) (lf 1026927930309902400) (lf 14966579351) (lf 14966579351)) (node (lf 565315) (lf 81367283171342) (lf 565315) (lf 565315)) (node (lf 1108016365720617126) (lf 1153002877057400846) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3514795) (lf 8781713149551467921500) (lf 3514795) (lf 3514795))) (node (node (lf 3959808045) (lf 1080989264223535204) (lf 3959808045) (lf 3959808045)) (node (lf 7449862223) (lf 135800021450778) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762366017710) (lf 7231862348601457147924) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3293511)) (node (node (lf 134702859460773) (lf 1035937877001551916) (lf 134702859460773) (lf 134702859460773)) (node (lf 16711868569) (lf 108863664291910) (lf 16711868569) (lf 16711868569)) (node (lf 2089207) (lf 8191237158922709663770) (lf 2089207) (lf 2089207)) (lf 109961364463640)))) (node (node (node (node (lf 1597579) (lf 109961767116830) (lf 1597579) (lf 1597579)) (node (lf 2023615) (lf 1080973873812209716) (lf 2023615) (lf 2023615)) (node (lf 6241869851) (lf 130853897093200) (lf 6241869851) (lf 6241869851)) (node (lf 17114816731) (lf 8781713113267584204826) (lf 17114816731) (lf 17114816731))) (node (node (lf 10671546515) (lf 1135014320159031342) (lf 10671546515) (lf 10671546515)) (node (lf 139100905971885) (lf 9150666049822886068324) (lf 139100905971885) (lf 139100905971885)) (node (lf 17248821471) (lf 103359462211592) (lf 17248821471) (lf 17248821471)) (node (lf 70927023611969) (lf 891820483728162884) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 55528894308389) (lf 126457260105830) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736550504854511682) (lf 122052099334158) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040960235) (lf 891816085010481166) (lf 16040960235) (lf 16040960235)) (lf 3391763)) (node (node (lf 15906349229) (lf 1144050654123114616) (lf 15906349229) (lf 15906349229)) (node (lf 14698569875) (lf 1062947929356861476) (lf 14698569875) (lf 14698569875)) (node (lf 140753663541484) (lf 8707745989688981749780) (lf 140753663541484) (lf 140753663541484)) (lf 3162463))) (node (node (node (lf 108862792450183) (lf 810740301231980584) (lf 108862792450183) (lf 108862792450183)) (node (lf 16711622837) (lf 1008916280579457088) (lf 16711622837) (lf 16711622837)) (node (lf 6241869909) (lf 1071986461069115443) (lf 6241869909) (lf 6241869909)) (node (lf 141304224768237) (lf 8781532974780047196196) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1269787) (lf 1135006071473012788) (lf 1269787) (lf 1269787)) (node (lf 8523341855) (lf 135799618306056) (lf 8523341855) (lf 8523341855)) (node (lf 7315693637) (lf 1062958370958917640) (lf 7315693637) (lf 7315693637)) (node (lf 141304358969585) (lf 8781713136357328388164) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 125906229436549) (lf 1117009265149542484) (lf 125906229436549) (lf 125906229436549)) (node (lf 876611) (lf 891794094777851924) (lf 876611) (lf 876611)) (node (lf 132507057823917) (lf 999907975236206606) (lf 132507057823917) (lf 132507057823917)) (lf 3326251)) (node (node (lf 1974447) (lf 8855301938875533361192) (lf 1974447) (lf 1974447)) (node (lf 14295802005) (lf 990895278289027123) (lf 14295802005) (lf 14295802005)) (node (lf 9224480056518695862450) (lf 8781641052375011262484) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3359091))) (node (node (node (lf 10134659219) (lf 1116999921246863400) (lf 10134659219) (lf 10134659219)) (node (lf 855787295844221082) (lf 1080980472224153684) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690034775) (lf 693635708220506120) (lf 53332690034775) (lf 53332690034775)) (node (lf 9445872513900345131228) (lf 9445723847825856102436) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 761877) (lf 1135009370007896122) (lf 761877) (lf 761877)) (node (lf 1441222253865320504) (lf 120952453488648) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1099008066820014244) (lf 1153051255569743880) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 9482770506746634698944) (lf 999920069864292432) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 15503581351) (lf 1026943869671735392) (lf 15503581351) (lf 15503581351)) (node (lf 8634058124478226382986) (lf 1071938083161489428) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 69826438291503) (lf 1153051255569743886) (lf 69826438291503) (lf 69826438291503)) (lf 3408193)) (node (node (lf 1532083) (lf 9372026945722454507560) (lf 1532083) (lf 1532083)) (node (lf 122609976631495) (lf 135802840023108) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712114357) (lf 9445471640749164757018) (lf 16712114357) (lf 16712114357)) (lf 3383707))) (node (node (node (lf 117110136316053) (lf 1080971124496269356) (lf 117110136316053) (lf 117110136316053)) (node (lf 35738221977645) (lf 1117024662405972080) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202699514015) (lf 990876586591076360) (lf 140202699514015) (lf 140202699514015)) (node (lf 140203773386943) (lf 8707755018878469062716) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12953313433) (lf 1080969471201927232) (lf 12953313433) (lf 12953313433)) (node (lf 1614019) (lf 98416625664014) (lf 1614019) (lf 1614019)) (node (lf 6913040425) (lf 891797393312530446) (lf 6913040425) (lf 6913040425)) (node (lf 3211529) (lf 9445795937305731367006) (lf 3211529) (lf 3211529))) (node (node (lf 1342130966160048162) (lf 1135032459752079460) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 16040714439) (lf 1071955127940530202) (lf 16040714439) (lf 16040714439)) (node (lf 9372022478413690945710) (lf 8191093040436098662420) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3293515)) (node (node (lf 9002857885867424759956) (lf 9150593961442522431532) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711852233) (lf 1062958375723958342) (lf 16711852233) (lf 16711852233)) (node (lf 8658034745) (lf 891797393983979546) (lf 8658034745) (lf 8658034745)) (lf 963853892469833752))))))
set_option maxRecDepth 524288 in
private def p31511 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x188434244ad82a2053c49d888f09ee3e4c2b8893d0d3a251a104c0930426083c11385f30092175403b88e50412128407d881f05660fde11381d502d605a479181ee84471bec3a4820a8413024c109820f0be601240588c4718be1c8c37d87931e1e117407480fb103d081e10383f1107d081e2fa83f70c1212b41048207047e092c1228223102a0ffc1f98933115e23b43ff85d500ee201413588d383da224e3a186f30ebe0b5a40ac5f507ee18242568815122e17d4304824b081e0914109820f112617d4304824511ca17d4304820f0d3e234c12587f68f571f7c3d548d3812224bc30a868508fa207a449c0491ebe0244449890710661a7c07d847d1345224e35588e490bb250c35588e88fdf22fc35588a487ef177c3f7801d0bbe002c2ed81470bba1764047835b0696006c42e83f307e20fdc2288089122e243c449811f1235224e3fb80771afa1104495489190261a444074865803a004c34186850ad6159c1ed8f7290bb176c2ec85ab0bea023c4a78959107e252c35586a70d2223b44a9895d058a13fc341856712a120fe2028912895b12b41ff881587d6244a256c815095a24cc1f9890e902b08fc3f7c8af07e622a2256c01b001608fc1258089048a023c00e85d5095a17c440a80770fde0fcc1f88abd02d6239448b8b310d6605040e389228fdf075411188ed107e201226fc7430de61c9405744ad848a0844107808f0fde137c4768805095a053c44881af0ad215c44a9869d12b9137e12283f309be239241ec4db09aa14fc0a044df87e60fc404787ef09be205403b85d5044608442fa883d0b6a13cc48b86b30d56213430a856713252136355869f1096186c4d147ef89be1fba41ec20f041a012413383f1011e137c40a80770baa088c108883d109625c446a869d095a25940a788930ad206ba425c1d50d3e238441fc0af04d61ca40f686f70e8920f6107820d0092099c1f983f10bea023c34185670ae2245c35988d7112a053c25648158496091410785f50fe6201c3ff83f10f3320047af86b30d3e202440986150ace1a0a26fc15109be12b43cc8805841e083402488d304ce188430d895d0d2625623f7c95107e6247a3ccc20f041a01241f983f1122e232c34f82670c4224ba26fc24511da0fcc47244ad8baa07541258605048a088c1a5801f00160abc135820b0e921bec3a081ed03d601dc08c811b023e1ffc3f7880507e60fc418a8f5f0a8e137a047c04910ba17d47c588591f22213c04788431ec21a7c2ec88650c121854106820f0446092c11f86850d06099c3f6883f08ba15ac2b3884103aa20f442a82af0be2054c256884d07d611f4425881500ee02443cac0af0e9f082c7908722895b17c4049820b0e9e1bdc3cc8f0f10960ffc423408f9f22213c7c588590bea012400e8013048a18242d585af0b82176c2ec85dd0bbe2144430884b107e1a440ea8865058a1a14341826708ba15ac2b3884110aa058c30885f1095a088404783db109a0e443ca8f0e9f233e2c42c840907f60fc43f6884b109a024c7c84f9382be15a427b4f91821a04140e38843102a20e411782b31f1f01d47c6c285015e0b5c39387cf0ec13e2e2fa8f8b109e12847c68843048a18242d585d905e2218434788649f1b17d4354869d10c221942ec86150c12083c3424f8b8bea1acc353884310c209147c4c5d90c113e1e7bf86849f0b16e41104f838036004c1ed80f701513e0630a85be9eff0d6c1a980ff09053df62f482009ef701246238c6d01d2317a7bccf790d661a9c4834f7991e21aa44b64f778c2a197c0cf86629eeb240c35989689ee7058c1104f718d5625927b7c6f70e513db64cd8f5111b53dae23e80fa9ed30fd42038f6792d20d6c1a989031e721aac2fb8f669e17077c7854f6793361854340868305a2120a7b2c61b0cbd3d8e0ef85f70c4216fa43ac875023a046c45a487590ea047c43341fd83ba07f2100c1dd04013d8643088430d56213a7afc801101e1aac3f94f0b8c423c2a7aec1930a3214c27adc7df0f253d6630a86829eaf064c64a4f55822a058a7a9c42f019919a633485ab0cc93d460ef861b04c93d3e2da84d69e9b077c12f4f4b8bc6199a7a4c2b11e8f0b7c1058f459e421d727a1c5f902ba12dc27944d989b216b426f4f41949e2a4c3578a969e7f083c10e817295472944551869315493cf61e284528d8f179c26a42f18d8e0b1434242e785e20b9c11047ad87b20cba377c6ef0f591ece3d9876b8f921daa79dc7cf0e990cc618083309e73267c4b4869f12053cde0ad84f69e6b057c25884f290ef21dc28288389e670bdc25f830c8ddb012c38586ed0ed60c32798c4bf0a5d3cbe0b580448e7b1bbc39e4f2d85ee0c34094876d0e6b1e8c39a4f2b886216fa39cc7d70e713c5e78b87389e5310d41af4f139e26012a793c03700891e562d487950fb61f023b8c7d50ee13c9628c852e9e47082c3a08f218fbe1d2278fc03900a93c3616886151e193c7619e817e9e371c1c78cc7d50e253c5e3eb87149e2b1ed43d1870e9e270494399c70b0f921cca788c4c10a5d18e622085cd0c711e9e3d487a69e1f0e441e74f0d8bee11e435d86849e170b2c1334263859618841314f09825e04ec0134aa182be13e24edcf09154214244ed4f0989f613fc4ee4f0789f629fa782c15b09e502761f2809d082d2a2e2f885f31515) (ReplayFast.packedGroup 6 0x1bd4393c0bb01091bd6103835b06961bd425384528deb02c44938207127e023c3c6844312d2101c1f7880b12aa08cc03a8093015e1c8c39386fb0dea1e4c3b087408f1b02c44938207127e0774047801d00261e344058407047a0fd405b87eb01fe3da47ba8f39131e17dc16885670ad63dca3f5c95512d20d6c1a98049105e120c2328dbb01aa384a3c6c04900ea31ac6b58cef02d6035c6be8d8d033636c444085950326263c6de81bf0b3222640d48dbe8e8308cc221844712d2266c1f7810d020a17944aa8903105e17cc04982b31e1e11b44cf86150cc609a416b462d8f9e1c9a103c0b1040e0fe4493425f8582097a103c0b1040e12b64aa83e9124d0fde02480a51ed5081e05883f7040e263a1fbc9690bd60774353869b1eea266c4cf8239053618540ff83bb0cc5081e05881cf079a25a42f589031e723d9c355899b040e202c15cc401124d081e2b38615079a0d4c00f8013066a02ac20a83390b320edc32f40b1816202cc10383ff1151081e05980b1040e17d404782b911620fdc2ed8609048a22943f786b30d3e22e4461853b0c2a12b432f43f7816622c41e6801f00360d6c1d085f506ba007445a83f70c1208341078245114a1fbc359869f1172230c30a85bf0d06159c25c43f78bea16ac2ec87ef117e1a9c34888b911860b14341856709fe22da15cc0b3080a22a2104c5f50bb61fec1088608816717d42ef823f0c1102c610383cd0bea023c1a9834b003e007400d80130016079405886090b5a176c2ee831b028e02cc204840501120cbc487891b023e1fdc03b8d770a1213fc25f8923123e36042cc84f0816700740f2800b0bea02c430485db028e17742ec85c10b56023c10380b304120ae44a189390d4e1a4449e8947058a1a0c2b384ff12750ae604782070bea02c430485c10bb617642ee801d03ca002c0a38209016616bc2d583cd00260ae44bf86a70d2225dc4c182c50d061a142b3856b1efe058c7c1822085730d2c1ad8451079a17d415c840b12561a4449782c51f0d0ae608f822703ca006c00580890572203c44882c50d061a9c40484ff0ace201a15cc1d50be6024c03b81ef1afa1d0424886fb0fd508261a5835b08a2007c005831b044e07940ea85f3003624d44af896d0722047c48b840b0112200403b81ef1afa35dc3a0862d097a1e62059c22703aa02cc104893512be25b408f828303d61d0c3798725122e102c7af8093049701dc05742098166089c355885d12fe047c1048f5f081624aa104c1d5012601dc26f81ee81670d2c1ad84510016079400d88e911e223d4483811f0882239420580891ebe01dc6be40b1811e089c0f282070be617d400d800b041a083c12286050496082420283ff011202c405988e911e21fcc2ea807701261e3446382b912160fdc30a868508ba3c3c413c7930df61efe39180ae87ef23a42ea88f106b60d2c0248451120e11046b5825307ed0ae62f982b907ed1e3602482670c3618844838691121502ce1e6801f00360d6c1d0820f041a17cc05980930f1a24d42ea8077104e16d43df88d50c363d8c4b6869312e11efe2ea85f30f7d209e024826711aa1efe15783f68f331bec3df85a88f1b024c108820f041a089c2f983cd00921acc34f878d0f32099c413893d128e159c4474827812617cc2ea8077015e212c39186850df611743f5c7931e1d1e6604985f30b6a1fac27a839100ee0c7405783d11eb61c8a3c6c69f003e006c1ad83a1044e1e642da87eb0baa01dc3c68f6310991fae42e8615128d1e36355822703aa175403b80af10961c8c30a86fb1312237c3a481510f191e6600f801b06b60e841ae8049003a099c2df84b90d5607943cc88df10ba0abc2ea807707ed1e661ad834b0f32114c3314799895a197c2a382a0895b0d6c1a584528167007c00d835b07420d741a5801d1ebe20043cc80b28163081c1e6801f00360d6c10483ff074210141258605048a083404782270bea0d741a9834b003a004c3f58335104e02c47af880101671acc34f8809102618542df84b90a76114c32f40b18422083c106822703aa17cc0248093016224d4256885d0d3e02cc4a387230c2a1bec1338749119e1e36157820a8163024c0ea85f300920e442ea807701621c8c39286fb0de61e4c3a1878d1e1e07b41d4826904d612447a688d4904f17cc47488f10fe60e442ea8077012602c439187250df61bcc3c9878d1e1e12441d447eb84120ffc202824b0c0a0914108808f03ca081c2fa88270fd520fe40a8724904f007400587fb09620cdc26d84d50282151c29f8f7913263dc447e47eb879a007c00d835b0742002c0f280890426083c106801d028e1fac41f8799104e223c27485670b7e18547bc8f711325223e108820f0d0616d4279482786b60d4c024848101f622bc34f8935111e209a457c947106a223e03b8f7a907f007c1a5800b100b0c6c19c47eb8036002c0f2808911d21fcc47a8077023e3182104c24b048a083c10682070be617d4047820907f61fdc04987ea8ff712c427a47eb844e075402488e5122e1aac359869f1256248c497861504ce1a0c4658567055e09ac48f815104163d1416b4209840e0f34005824b048a023c11381e50036022420782090fe61fec40287eb056617540ea828100f2234a40fc75f102b1f6c3a148058426083c02484a101f50826104890e8fff)) (q (ReplayFast.packedGroup 6 0xb142fb8243016e0fd47bf86850d0e16e4420822087eb0d2c00f800b07da0fd418a446d8bee0d6c1a985ab0b5e1a144328482838b0b2c0e243f78df21d1a0f6c1d503d90bc6084811a853b17dc30a868082cf077414d82390bca07fa08dc1670235047e286892282370a7408d808f05e21abc34c89971026047c1fb8946823f08c4497810507de20d40e3811f056601d47c6888685e3046c14e808f0bda242c3f9823705e223a425688e50e4604141f786fb103623b408f879308da3c3a2e0c5f90ff50fde1fc892e85e30fe4472429d8236129c047811b053a170425086150bee0bc434282cb059e0fdc42186af10b10fde33285e10cbe151c3f686af11ae0fdc44a47ed8a1a23f2332c50d0a1625da2e0c6150bee128417886850d020b2c2b385c1094e21c400d800b10d217942f080890cca215427e88508ccb00742f2800b0bc2051c41787ed0cca071c15047ed8bc217942a1887500e61fba14ec167053917063f68505100d0fde0bb887a853b023c14e82b985721a9435088fc8573264c3578906853b046c04781c705720a74430880f07ee241c11a892b037e0fe444e894305623e3a14ec11b011e1a9414e44ad91ca0fe41f788e911da024c03a80ae853b210c2fb88810a0a16d447c856709e6087414e42b990d61a94442429d89421a1a0e2c04903be18841334167821a046a08fc0930122209208dc08f023612b40b38873023e07140f4411f90e60a74400884f003a006c0058615038623c435789650a86199432f85c10bc222c4041814712be01cc08f87ee853b212c4b8869504be0a744b24167895a046c04786ad0d46201440b81670571205e430883910b20a7614e85430cd1059e402808f0d4612b40b38885038b071441e43f7812602444ac83f71065059e402808f0d5a12b408d801d0016185440b887b053a059c334866311ae151c2f2814712ee22e413a811f0fed205e40282c50bee185434184ad0236023c2fe8567102e10442f18663053a21da40bc805058a17dc30a86830ace12b408d808f07ee219c40b88718bc621a62cc865e90cf0b142fb81dd0472219240bc01b0016022440b86690a8621da40bc049052a0a744388869102e219c03c8443018635aa402c08f0d621a5c35684ad023617f40f4886b11fa242c2a186150cbe178c20883f7021d12b604784ad04be2014426c90b0d6225c2402c08f095a07a408d85fd1122213c47886af12ca142c426891712be1044187880491331d843e6c7cf0f99224604781e90c2a1ab435888fd111f210c440c5f70a0a142c47c88f510bb159c25884f3043a1a0a256c08f02360ba4256484d8bee1414285891712c6257c2b384b1064e13c2425c84b12e21a344b6484b8d461a5c4d14841803a004c2b3856b02c520f641e89650d46264a41ec6a10d5a25b2417c505116d1fbe0248d7d01b2358a256c187095a1ab43518697039e1fba3fbc0491c5603646e747ef86ba0d2c4cb89930cd218542a687498bc2198a379c9650d2a25c2256c84f0a1a073c4b2411b86b60d2c08d845285731ab434b8997038a221a129cf6f0fa1046e04783bb076e0ee408d82530c920ba4087825f095a1ab4358884311fa242c2fb82d10d06159c15c44ad811e097c42788f112e21abc2fb82d112ca1a0c2b384ac84bf1a5c34c88f082cf01240ef825e8237059c3a4874300920b947a687ef0d5a1a5c08d80b1040d046e0c3801d00161d0c0a0811b108209e40c587f68237061c00e800b0e86050408d87f7051609e4450411b830e046c43a88b90de6230a3fbc0491aea03546e747ef830e00740058141109e200446a88b1023609cc0398d748e9307a4087874911e21abc34c896512e217dc30a82d10cc2166434147498d5a1a5c358890b108623f430a86610a76142c47a416782ce21cc0e188f10d5e071c4b241678d5a059c0e181cf10f51d0e0ee823903fd059e0b386ad0d2e1ac4485886b11fa18542a186608de7185429d86608b830a6c14f886b0d6221ca256c50512c50ae628288f884a70d6c1a58456840f213c351886083d3059c4b686a511e1059e35186b1120d02c628685050a1602c4351895f12ca1fbc4b140b1932625fc3f78988811f170404780b1040e22ec113835b069620bc253845308ae0ae4405807302ce1fdc3a186f30e4a02bc04984ac82cf22ec039822703aa01247a888db04ea2cdc6b28253124e0fa44aa8093015e1c8c39286fb0de61d243a1820b02ce07a215cc5c106960d6c253845301620ae2417c01b00160eec04547ef89620074005883c8b8302c43f785c107ea249a402c5e10a7613542da865e8b831fbc058808f040e17044b483530696007c009800b020e240c7ba8f391ece1aac4c7899b0ace185419a82b9081a20bc32f85e1100920be1a5801f001614ec40247ef8162023c10385c1101622ec11380730fde1fdc3a186f30e4a02bc049809112aa20bc0818f3907ef0b441fb47f784d2089c0ea81e903da046c2e7888113360a747ba81c7131d170645d822703aa042440580730fde09a43fb87250de61d0c0f481ed0232046c08f85c10b9e22044bd899b0a8e3d3c32f47f7815e024c49383ef12a91fbe45d80490fde0a3c13a8f6c8fdf22ec024801b0016202c04180730fd7359406c8d8c8f1b179433147638bca185433147418f360b5c37ac6f90ec5081e103801b0016) (ReplayFast.packedGroup 6 0x1a1e2fb868680d7078c03541ff83ba07fa27ac5f909e923962fc8aa089f317e427c44f18bf213c246bc5f91e0913ce2fc84f289ef17e427b433386020cca197c301065d12e618284b886270bfc189431b85fe0c6a18cc2ff06310c5e17f831687cb17ec1f2484185fe23922d9c5b310811ed617f87b48f731b2425647a18bda2a2a388c7b90f41058e27781628c9b34847448c9f00621934024871100c2235c7a948ed844202e40f980828e271d4c37f4711993e362c4748e6f006223b4384c04b0e121f5c37f87110eb61dbc17b871291db064c74447138e260c2a474c42f11bd239601683610786134c18d48df894e2142326c64d1cf63a2446f8de491c30dfc1af48b5885a22d246fc0d51b16236c73786ed85ee1bb246dc301066e1ed246bc0e500a6235645b871490a30d8442848d388521274467c37d0df119363268d2091970d0c1a784528f771e8c3dd48c386c20bfc1db831a910319b42b2464d9102193474448bf898214d2326c64d118522de3eb88be8e2701d4021464d993e12a41db836105fe00e45de8bb908a6116c2178429085a10ac3268de51d0e16fc06a80e91b16014c015871306361f5426586fd0f0622da461c8c31cdd22064408e6f11863a22463c0290289230e17c86ed83261bb245fc7091177064c025488186c20bfc25383b708b6114c217842d1bca198406a85e11102362a45cc3810852127424147058eb61c1245bcf27071205ac714414b85fe0d841db802d0629050e0a5800f028522d621585be8ea3082c3b287509163008404448af8fae1c22454c30306bd229617f802d062d212e024884a84c7077c13148a191e6243434b8904913b035c0708e12912b187c34248918c6e14c237bc49d08521bda447c0e11dc1221e1ca85be8f831f042d44885802e0512376c4bf0dd91ca679884bf0e512206015831a8f2f1f3c3cb426183be0982400c429100121de252845690eb16fc7a6862690e7008c1af48718156021241cc4a3107121ae2d685b50ccd21a633b857a90cf0d8479e48658c360982430c35f10bb0c142df4859878a021242ac75b0e2121461db84528f3b1f5c3ce418184a20602427c4290cee126c243484d809201847a9484b80c210d40664843867a205a245c5fb0bee122a420c2190b7a13ca41ec36906de347a395c7b90e5520e633b8486906b190c32785be9067181c20a4817902e012a417c0bb10530efc04248258176207e1df80610056021240dc1e303c2009a40bcf150a61204e30386e2901f1b8c2b586dc8f6b00ac1b083c5062912263d187b4890b12241a784848fff17dc16587fe8d0b17dc34242b98572240c4cd86a9131d202e2628f2c9013044c78948078086201638987d50df9084e109820f01f5200624e84568f031e041a047fb8ea61e123f9c04b070e1fbe388875b0f151fb625384568fd3012c38580450e031f2438047b18fae1ec2047c68b011d09560eb80c304a91f7e0eb82548fbb1f7c3ee47b3903e0b623c9c6e700951da638a87538fae1da23a0c7710f5d1ca63d9830c8def0eec22946e78e221d6c3b746138eea1f2438b446d8f3e1f543c143f58fbe1d4a1e8c2af04e20b6a103c139054102c606c8d66811f023c0e680b0838b056c27a40b18162023c1e8810d11fa11b41fd898f0d32265c1fe8809021a23f47868829038a235c15785e3089a185433182690cbe17dc1fd898f046e0d741a580c307ea12843428613041e01cc45c8207053e1b9a1fac5e3089a185432f86630bee0ff41ae834b0036002c1d7808303ba0a7c2df854d096212841fa446d8162129c23646e782721532236c3d1127a02c408688fd009211b430486e711ae077c7a8861b052e09a413388b9055a08942ea889303d91b9e05883d1127a11b4250810d11fa0abc1378741101208bc30980c3020a20a2309c1d70fd212340248d6d1ad2338c6b5836b08360e2c3c181050dce20a43bc80eb068202bc309872904aa1bdc3ab4741880e248a304c01b00161c9a236c075021220221e8c0b1021a0f44058808f095a240c34a890b08da178428388f488db239425083f9003e006c1ad83ef07421e4a1e8c0b1011e0d6c00f801b0d5e18242fb8615038a11b446d82af0fda0fe420383ef127e202c4aa83a1045e024c2f9839109421a141fa821d0f2616b42f284f511760c74135874107a11e4e2fb861506ba0d2c34283f5042e16fc25884a70c2a1e4c32f47ed8bee11b449347939eee15321fac6150bee0d741a983f489bf137c0f646098d3a1abc04784ad133d02c60478609016212b412f47478bea3e2237dc98f133e1a6c4b446f987b2120a379c3ab0b7d19962f0853b0cbd18260e6808e895b17d4236c2491f110fd6342829d05e30b3c2bc425f84be25944c786b111f9097e7ba825f0d5a23c212fc6af0d622592121c6f30d5a1a5c4cb41e98bea0924304411b8bea182207fc0bb010502c60e4808f81620bc404780ff023618540f4884f11e21abc4b285f70a0a142c4b1885d12bd081e2f2820083d3023c35880ff05e202c408d86ad11fa185444741bd81de082c79d87308237097c42640ff820e046a058c2f10236023c0f48207107a212c12185f7058a0fd405b80ff08da06f411081dd016106f6178808f107a212c08d81e9058a03fc0de85f706b60d4c00e801302c621043438683090616d41ec84f087eb))) (q (q (ReplayFast.packedGroup 6 0x2ee606f8d8b005202ec180853117722ef426784c901b237940248061010a020c1d781310b7e009c21c803d00761f1407988ec9e1f327c0188f371e1e38a2743c3791d0d3cde0b5897b1e6b1c4c0224f0f894e14c41b28c9f00622ee45de819d1e0a25b4745837b0352219438a87170ea61c04185804500860e8c0b2807508b6114c6c58657116a00a47874f0586ca133c2648f049e6319142df4f2d866e2572794c363098e133418788b508b214e41af4f238dfe3c864578f1f8316012a78ec4370b7d25764ae8d209e2b0d942a488a98cae191445a88a90b7d3c3e08b81449e0f00a40a2802101093c1645a845708a619143794e89858e1e3a4b6c51f033a25b24aec95d067125de4bb804a92bb2574709ce8501b2037c6f288251b1520be015882e92bb257473d8375193e00dc0b588df008a10a421786fd1d0e379478c8d6d81d2014a4aec53106c638a4268802d0636359474280df12b9359601684d111852eee18b831506be131c2668397086616fa5dbc64b0b7d2cde1b28b318ca215223e3c70f0e0e1cf478c87c6957b0e9c1854621805a134418d42cb859618843444aa1896213ca545cf1d10c9241e1bd890692770dcc49d49a386860d442a6499f877e0c6a4cdc51f12d9265e291852113270eb41de85be931f0c8c4c4cf2709fe0c324c1c7710ecd25fe1ee80a892f7131418649779e4e04741864971822a06ba4b6c5990a9925a61bd84e512c525962f1866292c700e464f816b008a0c8c3b886fc92bf19dc24040a38442027e04f80a3004d256678c8052927b03cc068878f0fd9244e31485329097179c1e5417f822605fa3ecc3811e511f561ec832c8df314643a6464d8e260c32298c64d1d0a14c437c8d2106f23a1c07a87c981b2379237cc5310c9a3a14690837910963a1a298ce890326012c4898e890326012c74485190e161c0438784890e0e1f64744864d1d0a14c40c987c90faa39ec37c8721000624f44ac853292bb0efc6c54959993e25562848044927b3a24383864d1d0a1f643e48d210faa39ec37c872105f60bf40028f190e1e1cf40c98bb7177618bc31a85a90eb2327c4878865057603643ef81828df3106420d8e8709421be23eace890c9a3a143ec87070a620be4390893d0fa9254e25084828f930e041bf87c88fb31f642984951835205fa298c5311a411f267438e7b08361f22415c41b0f0114c63268e851d1214c419e837b06f23a2c74381931056205a49cc7b710aa012a415c6311056128c74645319d12064c29889390095253e08a802692970ed42df45319d12064c298804a928f00ac18d49438746021249fc4cb09a616fa499c4350f8114c6499864d1d0a3a240c985190a6123fe2ed84b109ad20ae31486311d1a0bcc2cd86770dbd14c6387848910aa2edc5dd852f0a62172c318862f1d1a0bcc2cd893d0f020bf417d882b11fe16a415986f505b924f620c841b0f823a1a499ce89126624e445d48ed805223b249cc0e50e0e3c6448749339d123a2c3268e85127222ec28b870f0e0e122439e81930a6218c474684a31d0e106c390800501b2037c6f28d8b00c224cc065493b89ca0c8a49cc64d1d0a3a2445d8e8b0a2e1c3c38584890e02064c29886311d1a0bcc08780ab193e24d601880429267093c0c1484b81b2037c6f2884b1b151f1603080cc8c9b34847448193009619341bc8e870852127474487c501ea379406a8d8b10ce39bc385876b1e6524ae1b0802b078a0c6a3e2cd210f8a193632688bb1d111f663ec8e88923703dc110464d9226193248bc5190e41244e3838f191a420394487cc9f121700c4029464d9d12193445d40b9816a02e4110464d894e19323ebc37f065d19366908e890c9a1f5c6f2842f0e161dac4288f331cdd1f5e48587071e32327c018805301d21f5a485c7071e323a2c6908c9f120f00c40d4805490cb00c402a484f80c2021241cc42b085a132c2df47e78c420b2c13047db8042020a3ecc5831d151f5e74387650fab163c74647cf80621c1c78c80548f930be439047c780aa00040bf47c586ce0dd41bc8e7b1d0e127421486f8813b17ec04e47c386d20e223e0c38110711eb61be87ac89cf17c4273430b85ee0c2a184c2f706110c3617b830c879f17cc1e747a98be63c3a300c5ed0c0119c62f786708cdf17bc337431f85f20c7a191c2f906451e8e27e8f0683d707540f541ef83aa07ba190c2f906411e3e0ef88648ecb0e0442747598eca1d62105c7cf041501763e7805c8eb71f3c3c746f18eb61bc239fc75b0e7d1cde3ad87368e3b1d6c38e45d78fae175a3a6c7d70e99001e3eb80068f231ea43c8472f8f521cba3cfc7db0f811ba63ed86e88eff1f6c3ec477d8f461f9a375c7c90dd51dd63e487748e431f5439046e58faa1b923bdc7d50f3d175e3e385d68b531f142d447798f8616a21a0c77d06811d363bd83408e971dfc1a047218ef20d02105c74d04151c7e3a5820a80bb1c8402e46e98e3e0172003c6e9000d1bc637880068dd71bac00346e58dca001a394c2f70e51240e1ba8f1e838b17e40e248fd8bee3d6247cc0491ea523d62fc8f3491e317e479b40cf8092033a065c0490195034602480d081a70124069433586020cd2196c30106591a062fb868084cf077c133426583be0992344c5f70d111a0e2fb8682819b012406643a186060e8218ac2ff0629) (ReplayFast.packedGroup 6 0xe041af4ffd916a19142284ffb832e012a7fcc36d0b160e227fbc19709823c4a7facfd312053fce01b8ff19276162c7f7c8c30f853fb616886889fd70e846f24fc9894a3f227f4c03900a53e6e7cd87c49fcf0d642a64fe5885e114a7f1c1a512053f861ac84529fbf0eac1dc8e1292970f244a54fdd907a0e1a05bc0bd016e08824afc38112bd25664ac86fc9fb703d43e24de58aa6153430b8de49faf1bac38543c38a4614841e183b10b7d3f564ac87829fa71c743c54fc58e421e0a743c18d0b221464260852f1f621cde39b87b6907b1c143c546e98dd21c7a02ec3390a620174015802d107a3274644811303160da4743483d907a389c0b5818b00961c2c3808fda907b20f47e64e7f831635d241ec18b1aea035406f8dcf11d238aa02ec33900ba3f1441e48098316202241ec531077e0c6c41e8e7f193a32942688c890226062c743c04b115e1e143e18fd71fb139fe41e83bf063612ec7438e7f09a2389c7e8c1131eb705ac0c58f129d0f0efc18d82f9006e3f347ad858b1d0e3f443c3838703163f4c05d874d010a05ec7e7c059000d3d6e7e6803705f20efc03687c30f0a1e0c3c387710e020c847938e85008605b40558093015e021439180591eb6001c0bd872108320e4c46f83cf08363f3a7e4c65108a13a1e1b48fc89d0313440ce831b132e153202ecfc506720174298883d1faa39fc64e804b1f7e1c2c2c587011d023a1c713816b1fb701140188d1e9fab14c41b48fcd194a3f542c58ca71fae3a1c644811300963f6638787070e6a1dc4191850309f604927ebc03918993f567de85309f9b0da47de8e291fa1230e3ba878680bb3f1419c805d1cfe36240c58e2709a2230c06f8e7c80bb3f1419c8531031601742c58fcd194a32247438ca69f9b14c42c5858103160da417c8fd11f921c5c7e687870e9a3f4c1c34fcd8316061c28a817912063f34461854d1b22037c7484fcd9f9a339c06a80df1f9e10bc216842b1b9e2dac5b4893e9f9300dc38087751f913f4e2468419087a21447488e2b1d263f3c4b64fd1806e1bfc3b98fc880bb062c19c805d18c6329464484d11186037c650405d8a620da417c80370f861e143c187871e321dc43808321008601743a6817b02f2001c432806f19cd017629883690672106402e8fcc9f9f3a442688e2a9f9b237c7e5cd2301be339a02ec39301260be44818053034e05d423480c501de001c39881db00de01727e4c3230a063c9a7e3c9390a5d3ef67de87c29f8b14c40c98fc51f820da468f4fc58a623f0e1b78fc18b223efe1c48fbd9c521e127ddc037064613fc7934fb98e2a1d4c1854fb78a3e15ea7dac76710e13ece38e87809f63044c0924faf80be08827d6c30d0eda1dbc39a8705024a0004022437386e625727d5c75306193ea621984311f293e9e01c837500a53e961ee832e90e30c2c02183a310e13e8e05984109f1b0efc7c64fa181a23d140664f9f8352240a7cec6f10ede0c327cdc2c901a13e6628d85629f2f10e421b8f95898e13342df4f938dfa1dc449d4f918ac61eec38d4f8f876e3e3619b83149f171264228486188520d9424c845308ae0ee41d586451c2621827c4c5190a653e1e2f084d69f070ddc3904f7f874216fa7bdc23d03fd3de6424850b12513dde214849908a53dd603080d09ee71c2c3808e849ee304c401347598eb216a27b6c16b008d1e462528450884f0d8c7434425884a109c1d487798f221de27b5c02b0f370d8c1df83148ea31d443cd4f699e2e015a7b3c02903f939ee1808e7a9ec300f41104f5f859209827acc3d307410f1e1b28657078e11627a9c51f0fb301243ec4f4f81a23d16164878e9d173ce42df4e8789a225b2742c16b1e4d39ee28f88e09cdf0de407480568dcf1b9c1864e29915e012a709c5231bcb14842df4d8b8282051426781fe9a430c8c0d284e10af1327e0c589518a36044c4a84bbd916a16fc291835e92d312ec186496385fe0d8c1af495d8a361d32487c3d5074120a60b280448a633a1c64f8d21006225742988e2910523cdc73748299d0e384a3e4c02b105114c63e48e7b0a623cec48747c99d0a0dd464f80310a621f24714816b12d2258c7938e8b09c21bf428f8f191206014c06c80df034a03946f28d8b0b321f141a785788f93327c1ba80310a622ef47458f3b1cde037c6c58f4f1e8a0d1c3e44f4f8e2a1c5c3a987010eea263a3e4c375193e00c402980e50f8a1f227a2c599033a147c1ba803112da153c25d830d0ece1dbc78c87710e0a240c1918f27034a140c282816503a229fc79ec2f305de1d1a79dc363114935b61bc8d6c9e73018c1d04e879a423a1c79c8e289d0f2574743853106ca3484452890f921e39ba79ccc9f1e5b05ac791c0311e460112787c0210289229626888a4918f231c0ff4e879a42327c73d8375006214c47438e2902d63cdc4b489631e4e39bc74584e10dfa147c2cc8f19120606942bc834f11bd3a1e2988d651e1e39ba5dec37509ca06a4046c3230c26240a043c08d001a021a4aec95d1e5a39bc4878d20977300047894943830e1532487cc9f00623cdc7148f0f1d0a037c6c580bb1772250c74580df1b1600a4298896d068e2ef404283a3061603643b38de51e321f1407280f51d0e243a5dec0610f91250e06f8d8b0052327c018837b0352015406c87151bca1d4c03089430615)) (q (ReplayFast.packedGroup 6 0x11622e8ce8d0762188471985d11a5518861b186208ba300c41b7842b07620d8c0b580450dfa3c6402a81a5216a16042c58e9d0a3e39ec1bf85790036002c1d08327062912be0b590b488430d847c743a580e6011a075c3790062014c0758055057611748748def179e2f4c3c287870ea61c04186830b008a010c119814f0e3e088c1d287231d2a2af405743a581ca174417b8bcf17a610bc47c87c500b2365400383a5095e1e7c210804ca2170f6420750e99d3243a4871c37900a5427e0c3803106ca2f545e8910b120e3a7428f909f031638cc4cd90e320c1442e21787150ea6237c2538e792213114c883c3a3061544164b4854ca207106c7c14ff782263fda880c5910f8515f61be838109e115de2be83510aed43fe03080ca929f0c0401e894ea1fb037c06e8ca0a1f7136c1b184d687b70f6c2414311862213541b283ca8ae71a1c3ff82c5054d15b62b6857306bd174e2e981eca1f317ac03f8f7aa1ef100c04150f584ce0b1c0e850f38b9e07b211cc2390b9317940fe422b8b9208aa867c049219d1f7e30887dea1e30b3c34350ef8d2643b63068670a1d70b1c13350e99a5603a474c4f69858e15ea337c7dd0cdd25461bd8f6912a142361bd908ca1cf3f4c73750e58f761e241c550e38c8a42a244cc5c311313f5e7eb804a809f1274087404d809a013c372817d0e41216632a84568df7002c00d88588487090c37d50618b324182870c23b0bd204e410050df8b2a4122545c7071e321c3c39e8a8aa1bb08fc0ff50db847e177c0fe50d986ea348286bc35d069606742a750d58d0a15d2405c18b1015434e1ae834b21a31674329854ea19f0b1c7a650cd8cba153a865c00300a93e663dd8f98a193176c0f44ff59fea1f0a863c65b0b7d42fe1ee84ef044141ce1bc9072a1733c643c183888fab0df43ea508da17201525f5c3d921192f9e756858117d62f9c69a836f07121e0c3c38f190e0232cc01890b500a6010c07280ab218e39d4174810f210a037c85f508590ca053c01880530086024415d9084a18f035c06e80e11bf2367c4268eb49f8b0d5c01343859f8a0e12862c03107121e0c3c38f190e02430e029804321830394055810ea17f129c75a50bd831e39d285dc69f148922160048884a1731c6c3dd85648f7b1cfc3de50b7896213c2790c3891e421e1285ac36f006242ce1c4883d008942c63e1883d1e4d3e4e01b8f931e4d42be03280f1019942b60fa8140a1570bb4155508f8a36423a854c4cf099216fa853c48f06d60e2a75ec36d06d63af27f3c3471fcd429601481f5028e00840f0811511d9428e2748330931f1e143c187870ea61dc4380898ea1430db42c3838a90e7012421c825b10e5427e024830300d210dc066835f01ca0d9c029432186ea0c8284ec36d0711411e8238f329a4300e478c87711a420152190c7711e3200e41908053079a40d284dc0311e6d14de1b283590a6e116284cc0370645425684a8db6a12f01a41d047ad86020cdc3d6509586de33d2849c3010f594246329854a9f930d947e4424b8452092a115c22b0c013d8601d8f609ecf021c03085df047e3d9c042508f8cda1582846c42906fa1202845c18f00954226018836f0e0e1c2c78c8701210f015402980450086024415d814f210b08cc3ca4fdd80620dbc7ee8042813b027420648b1805222c40a4508387220ea2470c30111c142062ca838c90e721cc068507f866e0c4a83ec03100961c2c3808042a0f70d8418d4f5f81a23d7c066507986ea0c8283bc36f070d41d60008122a0e703a4485507182ca011a837c65d0cb613522e3c5c70c0141b622685e30cbd41ae23c82d10d0d41a68348d0d097e345a834c4c5098234d2833c5ed046e02441055065927e418e016831aa08b0a141458279142127a64f4826f04ea278a4e5d045139614044e35061833a40124acc03112b2011282fcd4b1a823f3462c49e993c20a044f449ef994a035c641427784ee27d44f3826b13dd09de82f89e904ee278a82fc2710506278204cc09901f5413e3268042813701fc82740978136025c013505d878a00ac045505b861a1fec1c3505986de015282bc36f100f00c44038054a0ab195422a50538b2e4012828c0a1004d413e2f582008b5300c402843f787ee16a2826c4630f513d260a78f48a0970dbc02b4a33851e09d4519504986de0e22823c7fb07114116286850314f51e4e3c9830aa0870d641a790418bf217dc2ba503f8062011281ec029010540ee02f80829f5f00a4043808503ba3eba81cd039207629cc2858a7ea07714242868a74a07327244e58507138940de0068009015140d60728482a067106c1b5874ca0631c2c457876b0f0a0c2c1c383a3091a115222dc0390645115622a834708b540be3368472848f091c0b9432180720c82816c43501ea120a815c7ef071524f649e80cca0531c3c02550278a32060a812c297010d408e01b8320a0431fec1854553816605022a5c54b0692154a80fc15f09e5407621a80cea037185c30c835ea033136c26b901780560cdc3cd5015857a19ba809c009002e0522808c4c11f8d403e306866ea01b1a4c805c2b505b5402615982da88df0dac1c2846d08dd226635282310c02226416d47299e661ca43b5833d0f0e0e22803c36f07123f4c02a50058a3e153a801c6150d093ece07484231f66014a800c4291fff) (ReplayFast.packedGroup 6 0x76456f803115731b94383908a8e570654599804a8e1b075c0ec818f03050d06063811d177e2d9c1b28049085e0d040c3819d17061c345d98e7b06762f4464f470d8682061c0ec82f703b62f3a1a0c11d177e031c5b3842f00920d9417b81db03ae07641a08bb31cf60cec28d81a9030a1cec375803115990d0617b81db03b200e41a080070b321dcc5ad434186ca0bdc0ed81d900721b9437587670e7625a40eb81d90a9a266c28a8ae50675031e17b81db03ae035c55c8bc506f203a421180c70e561c3438c8341009605e47374ab9823a035c5df836501aa1bdc55c4aed885e115a55ccaed15712d6e49d833a96671c3c39a8bd2965b0c343fd8ff895db0bdc0ed81d900621b94383804b15da062c5964aed85ee076c0ec80310dca1c1c02586eb0e2e04745a48aed03262d4a576c365120e0cec830865d031e2cca572c1a903092b663c28386958f12448174ab18bd21352295c6fd1f690cfe05c8082823b038406c80df05ee076c0ec833f0dca1c1c37e87670f06012c185830d088641dc5a08b7115b201844388045005204745c7433f80622b6455c8ac1159a1e6c57280bb213e1e143a9830b061a0e8c262808703ea2b1a178c2f10ae90cee60e8bd5185a0cfc5f6833b16b603544748b7c867f0cec5ad8bd5185a0cfc1b78ca90ece1e0c06e830b061a0e1c1c48bcd07461234295433b97aa30b419f836f06761d9c3c18aed16fa2ac40e984a7180a2fb417f836112560f143da886711960d6c215842d1e52419461f81971745301606b8bcd06160e2418683a30a5714ac22a865d187d2bb62178fdb1876129c1c3849318860eec82a8453179a0d940cc8c3e86772f54616836f1e3232a45f687b506762df421787c501ca3fa419b8c0486772f546168ca917da0f141b08aed00620cec0748f77187532a60ed81d91a552f5619f8bd51b2a2fb406f8b5b05ee076c0ec80291952001c37286ff0ece03645be806110e22bb2714c029215937be2c890469b2b37bc5d18d9501be2d6a6f7c18b067d365619f8d95031e2f326cac36f1b2a1c54576803100a603940fa8ab103a603645be80610f8a43fc430903d0c4a10dc05a80b9127e05bc8524d95867e2ac40ed81d303b2037c5ad802b15da00c400380d901c20be45be8bcd180a0124030886103162e8c0fa894f017240f25eac18b17450cfe7148785067e30fc3d2c36f0f490cfe0eb81d9067e14545e88182867f37bc19f804b0e0e36545ea4def8b0241226cac1db03b20d8c5f68d2b85ee1b94654c03115d92f56385876b0e1e1cd42a684bb17a62e8c268830d17d92f4e0ec81d502511bc61b782f703b6076401883890de21e2a19fcaed0062061c025818703b6075c0ec870f0e0e1cf4372833f03052f4639e9028979f00e47eb433b83b6076478c86e50676014a546c0370085282e1b4909892ef10a47c54943885e1162430c25701e6032a3d8c0f5086a0332073c0e719511e962c883888f3f13940d48a0a8ba30df41af40eb834a2192073ce8d009b174473c804d0f0a22bc3d8875300960c3407380eb1d3614b47ae40eb8ba239e402687850ea60c2c1d180eb1b2a035406f8def1d2a10bc253852986ca114a075c5291d06174473c804d0f0a1d4c186830b0f063c6405d879f0f4a128407547a58746115474a80d90886111c6f78a6d1ece104454a832709fa2a323cfc5d11cf201343c2875306160e8c05d80870bca1e94253879e8f4b3a5433180d90c32186c7ba8dee8f3f174473c804d0f0a1d4c18583a30c121e0c78c8bd517a2232c43080eb9d3203ac69540e7809a1e1c38085d11cf21e143a9830d01ce2552294c5d11cf201343c28753061a12ec18583a3115e012c0c387870e0200dc4bb8f27008638cc0b280ab00ea3c1c6ca404d809a039e0188d2a809b2f3c5e9804d0f3e37bc695836f20920e1c06c848d1d2a14a474c842912861c1c3858f190e0221940298043008a0aec0a780e70466082c3d284969287160425d8bd517a2012c06a81870a56365474d8365078e114c1d98de48a53160425d85d11cf20bdc22e8fb321d2145429487151d3622bc1b2894300953d3e4aa83888f3f01343cf8f4f1a55427e1b5848f070d3d3e6ca806109762f3c5e990490b023e3c0c3852b1d36152c7f38f4f0f893e3e844804a8f3f01342e88e7901be3a5469590490e12427c2958e9a809b174473c830d0ede2154025804d1b2a03546f7879f06de34aa3cfc0df1d2a0e24695909f0b223a6a026c5d11cf20c343b38f1905ee1e7c74c836b070e123c74a8d2b009a014c6f780e510991e7e7c7879f1d293e3e2e88e79061a1d9c17b84291fb637bc695804d9e320dbc4328053018a03040264f5b822613147ad485d860621724d3c079134d3a7686c86fc8ba3174474d88bb0a6222bc3c285d11d3616448248d2a9d0f064c7e64d2187ce0cb2452c2f908360dc4390471f82d63a1a2e8c71f0ba23a0c1b18e851c660174452499f8056267a3cfc0d91bde1e6e21a8fda8e3f174474180370dfa1dc438f893b1d391c7e2e88e830a620da437e87010f0e147c38f8e95070e1f0c24785811d320e046908d2a8e3f174474180370dfa34ac78c871f21d223a46f7471f885212741c083208ba3174474a83370f3600ac38f479b8f361c7e06f8d948ba30edc1b1907f0ba20d8c5ea8bd1099a131c7ca88b50c8a)))) (q (q (q (ReplayFast.packedGroup 6 0x66c0fa8fba9e8b21347948f45128521c60308870a27b44f40fa8e2909760084186903d0ede02ac38289348d8f00a40fa913d1c52008408b86c7011545c60cd8f0f11f145be06e8530a2db1f74338516b85d607428b4c0ab1ee1459e07080d71c11459656180d7159d2c460cd8b10a2c70dac7df516181ea233a8afc1a9110145761bc8720a2b702cc0a350d389421f541ec80e521a5456617489398336074229ac9390a692a2e545804aa2af17a47bd51558c92196c45a85bf07560f5446583a1002a0cba224c41b0891454e68080d519d941c60fa9070a2a312ec1d18f0f0286452c8a7c29701a14536010800f0115452e2538454a29307740ef82a0a28f0dbc8248fd300ad451606e80e11b81429605d83bb214a4452838d0711c51450e801857aa2830184889513f833614c24c1c98308b51cfe21790af0e7d44f60cd8b248e7f00a4024842f0f8a018439f513b8bea17dc370513986de3efa85fc37f0dc61b7c30386791ec20cbc85f8330a26f3d84849513583363a32899c607044144c61bd912f83521f1e3e3804aa25b202c069512ba0420e22894c78f0fce1b7a893c211035d449606f8c46a2471e6c67c5121835a19e42bb511f81ca043a884c75322111bce1dc86f28ac317bc2f88560874f31c41d38cd29ee307d47b8511d8b0e446e1b68fbea23312ac36f511785da043a88ac4a70776115214ac2c1052a1e3a11cc0bb094e11540878239010d444e05d83bb010944461828117004d443e0ee8088a21b07c4126472983261ca2883c7711415440e385876b12f543be0f98086a1d302ec7c550d38ae21212866c6550dc542b62fa8414a14b1724043508f82d63ec2845c5172205420e12b8220a0e3008481e5055858a1a1a808c3af2021411e1dd8f8aa08b06942bb47298b221ca2132c62304c940a62778334a023018c3784425969a2d242128d6a9fd3045c25c4fdb87b20cd23bcc3910ef2420a7ebc67b0c4d3eee0458fb5804205227d9c1dd03c216bc2de84d5028d3e762728a789f1b00840a04f8b83ea021a39bc5191f621cdc2994f8380ca034a7b8c06120793d9e21780ce9eb33d24229865b11693d2622b8455077222d2794c42f1ee93c7609f8f709e1f00347874e9b83ba07840a44e9982e207cc0a14829805e20a44424e959986124c65e4e8d83ea3a0e17482aa9cf30d1c1ac854e9c6738cc06b80e11c2d38ce6f680d91d2514de1b2854b0a6e1542718c0d701ba317a6cace1d0926388a695c18b031e38c220fc41f08363202654c36d06d63bca621c36d06d2330261fc48f092a336a61dc36906d632f2619c19f0cba152a23ec47908fa1042616c5f906692fb60cf88c6977b0d945de4b8386ca15241ac8450823b0d0c08e4b27806e263a458c1f51162050c58fc0ab20e12c6620d851b1f052c4e38587010e0e1dc41b88fba962305c45f64b0786da0da47684b03883e106c7054ae583c6077c068471386da4252386c029028605240b28021207a022c05583a3008e1c4c18540c7818e1c340ce8b03033e2b945834afd89260e1a57bc4ab021d2ace030802903ea022a555c5e901763dea405c4391e391fee3fd838c8f170d1c1ac85508e571e14853470d818e1e2c5838b83018e2c4c063878b160e2acc55581db03a6076417b870d09760c34395876701c2037406b8b030dca2c6457b8afd005200dc2178061109a01248578b110e7f03cc4a788ec8e1b031c3c58b070a96202c0c2836d163e2c641b286510a9a2c9c28a858d07121cfc3864b1f818e1e2c0708b069017031c3c58b0713360d940708b188f17031c17b878b0b320614589836d1ff21e143c1875306160e8c28d8721083210fc58c83650cba11623c5c0c710162c0c589878b0a9612ec596830d030a1dac28f8787118e2c6406c80df213e2bf457b879b163d1e2e0638b1303aa19743298b19164e036406f8595092a2bf457b806103ea40f40848a248e7f1cfc3c54c1d87aa16fa602c011004a05025f6c1f102852f561a183510aa12f4e1a780cc83fb17a40fe4bd18b5616d426d4bcf8bf602941104bcd898a2cb25dfc6e50df920061b2865d100122061bb88809747178426d480b83b207544054b838b3206145898ff90f0a1ce45c14b8f96b61f0a5bec8a50f052d9e1868b338ff6427a592c1f502852b7e1168f4895ab0de47d94573853a15ca4a8c1a912a12b361bb908e93d341144f44ac1832e4042499c2b521dd116e1ba845a8e97067c869473b89524152378c4311eb10c260158f8c847b03d44994239853608e204dc23d0135061619d8b24823b0d442a740c7818e067c08e83090976061417b81db03b22b7c0188f9c8613031c08e82f70612266c19d837b030a2b7c0d4803116650c261b28c0d15be1bc42c085950a96194c61941858612147c19d83590a2a031c32e836503ae07640d481850e761dac88384588613031c32e8365033e0bdc0eb81d90aa2153c25d859906760dec0d4851b030a1cec39e876b0e361d2c1848057018a0e8c4a18b6695732d6c1c448c786ca43321a0c8c70285031e55c8341159a0d9406382f703b607640c7804b0e1e1c1c39e86e50e1a2e0c018851506762b045be8ad49707146c3864b7d809210bc4704b67965a2dc25adc7fb06192cce0ed81d90dd61c5c02a4ab986820bdc0ed81d900722ae2572c4c50e552b3608e82f703b6) (ReplayFast.packedGroup 6 0x349c028905f1a96012c45787850966354c84f80d9233912ce5918b210e7e035c683407180a21bac447819b0dda012c259870b0e021dac18688b100e2037c8da8ee113df00c44aa913880e31bb40cd84b311621e4c06a807520fa01c2458d1bb18dd223e37686eb0336014462c905f1a96012c3c9870b07461c043b5830d097622c467980df1aa61cec2538d5f0b2a458c6ac8429119e03d406a8d068dd71bb402883a484bf0144376825e874b097c1d28cc92136394a1d2d13900961c2c380876b061a25ec284903f1929097e1838c591a2e41a40b58fac83ef063c8cc405184be0e9402881f689d7050c787914e80a3061c376805118de46d406e80d5194a01c66418cc90dda2ba457584eb085e42bc40982e9094e01c43b5878720923fe42c0859519ba07443758cde80e310bc186915106150146028807122de46c2038c6ed235e0374038876b230e1e1c17990490e5b1654073407185ee01c418540518dda1cb4028888f01be3b82447c6ed1b6901460c382e900621bb417b8db501aa383444784bb061a1d9c3b78f190e0a24d4055806f0dca129c08780e502ea0142447c031085e42bc27582e92292306c253881302863c3c8b887b101a20394773829706f2115402983a31f711cb617486ed05ee0dbc8c3830b00e22d4c5ab872d1b7a463c22190771fba1e1c3ca8701207d01c601880708e5b0ba48c3830b07461cec18684bb06de00c43768dcb0b2a42d482481650f061e1c78c870100a624d407280ab22e2043c6b7849d01d2370a0fbc6ed04be33cc06f8d53074a037406a8d271a0e352c5908b23085e42bc2758813030e1cb40fb481382e205bc110472d89760c343b58787165a357421790af05d2316440980371a82129c396838906d645846ac472d96462c843964813885e42bc1748b231642413c05584a7021e03d46ac836b07121cb62c0859503a2357c375d1790caa204a0fbc4eb085e42bc5918b21030e2c44110816f03ed13ae07982571ecd07de253842f215e2c8c59081431e1e07dc43080d10442096c14b811508aa2bb41d183ab06920c2c2df876b097213ac3c39172874b097c37683a50dda1cb43758d8101ba38ba396c2e90dda463484d8e5305ee426c01891871b020c2c038c07100ea415c49a91b30dfd0e961838cf318b2345c834816b12f63cdc3b6876f00021cd438283a5024d1c36186830b09760e8c7dd444f911e14c212fc25f089e1c340c384b323791c360c384b300521bb4386872d01b203846f580bb00c21e6c0428e970746408484f472d8dda063c748470d830e12cc01486ed01760eec42789ef077602ec04391150bca129c1b783070e1a3c1c8bf84d5230e16d417986608e1b05944ac80e50392043a259c4b30dda45d43b78705227a3322259c1f505d21bb4259870d19a202ec7b880d919051c368c389690e1912ce05d9046889f097c22786ed09661bae84d8195194912ce376818f1c5d113e12f86ed089e463406c86ed2136376c3cd8e611ca60de417b909f231e1e1443281792065113e12f86ed089e334484d8e5a889f097c03686ed231a0ba413486ed05ee426c0188e5306de461c227830d0e5a038c4e7850920921e0c3c38f1910ca014c0ba80c10dd5113e84d8ba1173a00c41b7918706160e8c39d8e690b2a0e2485a87830f0e05b478c870100a6469c048893484bf1bb462c902f0dda097c6a9818723561bb418381f50d8e059422784bb0e19113e186876f01b21c146839169008d097e37691ab0dda316418391cd1a9640bc0c382e91d1a07d43638655095a1c346af84bb20de165459684b31f462e3c6ae844b089a113c6a0825f11c147363768d4b0b020eec7d151739ff235727d1c6ed23561bb4183873b22e60c345c7876b1a821e1c1c4838d06d612346ac80bb07b23e8c0435173897645cc8344537861a0c2c25d83a30a6d472e1b483869cff063c73f51c9a24a31528c4c18f2311471e0c780e6a38b063c69151c383a246a610891a8a3830d948dfce7908ad46f60c78530a3772d4c6da8b571f1d46e606e8e90a36f36440708dbca36b31bc06f8cd0a36705d400351b18dda46be0c78d90a30f00c43b3876f0ed63c643828787230d46b603a830aa357063c69351a9841e06ba3cac23300622194029814f0f29469e018886500a6053c15d82229d1704340e84c3f987e333c2498cd4878f0d941e384590c8a3a2a885c4a1221546961b28f29109a0b2461982610f1e148c2a451a3833e42428d0c35908b1467e1b68d5aa263146c898479581220aec3ca518586de41dc8c28052947f29a43548a3ea33b341c3cd8d58a33701840415199831638ba8cbd03f097619327f5cfe71fd546560c58e5aa327062c72451918316376a8c7c7151e321d4c3c1830b088641da3fdc7fb061946360c58c94a31710f439051898316322289ed13d02ca40fa8c3c93506de41dc02980ab230b123488f40eb86f203ac0e8502f8dda40ba8c1c1a502ca07424e7c031008a1c144ac89cf018a05ec3c0502f8316345a5dfc58d213927461bd842301d240ba4e7c03112b201140608bbe937b273c4e8869d137941162709044a3030b142bd517f861a0c2c25d83a31e0d45e60d59178a21f078c887517d84ce0a8a8bdc1dd03c205028bcc1ad044145de72780df1af545d6186830b09760e8c8b9455d9206157422d51738052)) (q (ReplayFast.packedGroup 6 0x27845564ab58b2200ba556c02f0dda07740f18b0d160a032c58480dd01c22be482e8b1a93c327843c288b7005d27863d2802e90f700bc128c591032e2b0419e8fbe83a702ec556402f83a621ec0178251031e475c5d7425183a621ec0178b0d2272160402589e1170e1c3c39e85bd0b5e327c5f7851f09b616541288bf3166e2f824f0cad313c22ad457280d516d92ad602588af0f0a1c2c38087071e322f8484f8be515e62db406d8baf03422c341b79139207e21942c08165034a47624f0cb3b13c200a402588af0f0a2ad45f0909f17ca2bcc06c8b6c956b078c88949e18b7a16bc26d89e0955f0dbc4324aad8776021a4f0cb3b041a27845f08aff214927865868251809622bc3c2909f17ca2bcc5b6913920ee160424a8bf32346035c5d741d390f6074c59091d704a2037c4f0804b0e161dac4bd8aad160a2abc7c78ac8955b074c0f081dd033a05240148abb155a422457c49e183c207740c3918d029200a40c78b3484a321ec59091d703c20774567825117823d6c5728b8516d206740a4802901aa2cd2128c87b1642063c8eb8acf0b5e08340f0804b0e161c041288f5b172e06741a08165207e2c6a128d1d7009622bc3c28ff90e161dac4bd8ae506ca1c043c9825101ae2d92128c3a30b5e08340f081df03ba06741a0896d156a05945ae8b7f008e094403b89e0959f2b3c570818f06ca012c38588af0ed61e144bd8ff9159225b45774b21805e21ec2de85af16422cbe0ce84da964321ec8eb8b2105e612ec186876f0ed621543c3804b031e2b3c026859520922c22590c87b23ae12ec0ef81dd061a27a4567918716112bfe0cf91b895e710d40ef81e323a92ad60148ab5163e443a574c65d08a92ad60f081dd0052051a4e7c51f06ca400243dc02f00a22fa2065c1df03ba0ba40cd82a0805f00bc0658b7910f60364614487b90f62cbc21040cb805e2cbc10c8217041a086c0ef81dd03c6032c57280fd1852020c06f8b5490f72ad40178bff05f20dbc59782ff0432086c574803f1f9a206c0c380491f3a2de48bd8165139d1d2e7ec8fbc805f2cbc55a874b1e5a00ba3a5c02f03be07743a581872332063c8e78b848e9700c41b787e9009641f47df81650e0e22bc055859515fe3c643c28bab05e64612017d1ab15920d8c1b782ff0b7a16bc10c81e10436078c0c5804b0e1e1c1c39e8f19193e46ec28f85990e96009c017803f00aa0dfc0d28ba50af22b3c194831701ba406455d474b809245940cf874b10f616545794aff83c207742688146956b2cbc5908ab523562c1255ac2ff03c2078c0c5804b0e161c048eb8b0915fe2ad40134aff8092035c57f4ab5956a00bc7974b2f83be07745978b9f23a62c825cfcb2f23ae2ba4018802d173e476e0c5804b20eb41d43854ba5843208340b9819f05d207442c0859915de12bc5d251d985d207428ebc1df03ba474e0cf91cf85d20a8283ac7011e5d2cbe015802d20ea2cbc06e8b84a0eb473c015818b00961c3c38587350e02474c57c8b0903ce41d28eac0f501a541d60b590751e5d474e0c5804b0e161c048e791d180623cba8e7c02b1576037456751cd8a1244e28ddcab5193e2bba8dcc1df03ba197415451b78a322b028dac02d034246628d8c785220146be0c98fc08253044c09451ab833a46628d3c1a90a36063c3e3519d831e44c28ccc1e103ba13440a45103a206012a8c9c3651cf546360c5818f1709127e33b849f0dbd2b962178ae4a2ff0d946f286570a95244e25d891308a145d6030825b01a145ce034893ea2e312d427951698fe6110c3c9516391e242dc7a18144a2a313441b1899ea06707d401480371e4e010c0b280ab0fb71f6c714472ba0661caa8a7c59d170545263c287870ea61c04546c30b00ea2a3289ec7870f8543360c9911c97071294328836517063f7c2a450c785d643325e4c365179141be01b893aa0d31eec566505f832e3dce7b9804a8e83063401b85170982160c49d87410a5d413e25d892a9f6745ec0ce8fb2a063162c0c5911a9f333e643c4502f8a12048a815c18f03163892094c1e702512d565ac8b5504412e8e182834506ae153c5d1854ca043153c2a5852109b5379e06a8de69f7746dc06f91b89f7317ec2084fa3894e2a4a3f5c7eb01ae03846b54f9d83162e7a29bc7530a6d3e162c58e669e9f0eec7e44e8da062012a718c58b1f7d38be2c585951cd5349e2c58f9c994b14241864bcb8592099a5e4c65d15d92d5e2c48acc96a719248634b238326464a4f7c5b11f0922c6815804a83ef064c0fb488f83ea0a821d9c3b300c60212227c1f5089d21c64e58a7f14f214144e4470d9c6231dc06a8c628dd71c5438b8f190ea61c043c18f4f0619113e014870c874b3d0c1a0425f8cba4452038c07101ae038470a40719bd60364748405184be01c402886ed074a012c38587010ed60c34375844f236a22c401880df12aa44e4770444f80a201c412f86ed074a1bac376806d00961c2c3b5830d10e203842278cd11856309c84446eb8dda1bac458804b0e161dac18680dd10e3012c3858701194a27bc29846eb8dda01b437586ed01ae00a4025870b0ed60c3438087070ee221c489c850909f640fc22d8aeb15d2320c39f8cbe90e33324706803110e11bae5e48bcb194a3e3c298425f8dda01c4693825f01ba33ca259c8131e1d097e12f86ed00e2) (ReplayFast.packedGroup 6 0x1c5438b88af0e02012c022818702ca45ea0f0c4710b7a08640f0821b03c613d401f8fc50af12aa65298aa914b511c62388f9121da149c017818b17213e467c890ed9832064c2384f918b02149c2cc8deb005e2b6c5ed8c1f0a362c541bd81a9120e3e44844c9070e2a1c5c3a9870121120c32871cb911e2f327c78b89068f9f1f3c025447188e221ec8988b1488e311c486fc87b183d422627f903e88e316642c0859b183211c443d86ed17b511c660c887b184a14640258ac1102e1c3c5c88633091200b4298852f033612ec74d446d86d6124c1c5846d08e1421e51b8a0f82ee283a810c30305fe0d1422b83ca89b3408426c4f9d9f3a136a83ac2c50d0941a630f8f2aa06b3acc06f8d9ca05302cc81c50199b7a035470a50018326399a7f7c37d06712ebe1b78bae9fc3064c72d4fc586ba3f127ecc0d901aa3702538c34506ae154212ac2b704a90afe23382bf21d91e8e3d18a709bcf045c2df4a9f98fe035c650448786860d1c243489d913a030254ec0e70182124c2984a73807a0dfc81447eb94e61fac06f8de694770dec28b8b82940b037c6c349ed8692468213cc279052209f44f64279940a09e451d4a7b85fe135253aca690a06270a4edc32f0b811e8e3d18a7b0a0e29e24eac4bb13b62752539c0dd0fd529c653a8a710a0229ca4edc50b0a0e216a4eac85f132214244be49d393a6276c54f89d51539271e2238445126d27164e289c7139213fc53c49c794e627164e389c50a0629c24e2c9c5138f13ec28489c69fab153c26a415582b205527ddc7c3118641e27ced0fb06293c962c88f249c5b05ac7164f9b8ca2039a4facf190e42014c20c9034927700e449d858b13e9262637e876713113d1e02290991d2f140c3e147778b121dda373c6e70095023601c837501193a461b787670ed63c643b887871d1f3e9c83c8465070d172678c87010f2a0112099c1330b913a362e2860082ab0554013461d8c3a1a02740c3650852194422b4b0986fa1eb419b8b09007a45c43ea4e7585ee2c62739c25b0c4d04ae0f3812a953712a4328845493b301441b2910893af0d247f049d58a06275a4e9c9d31536275427e89d89537142c2828a9a93a71434280850713a538b6074895896bb3e9c7e991ca96ab147c1c08962954f25743c24a118166105a4fac8c32091279e250843522c1278e19089a786b2436231ec075134d0ee61dc89768c7718ec31e82910516286a31ec63b13ea0a3c4f1463b850a0a2414089e68b9308ec2e4415782ae2d522d0c63b0b4218f2170c5f1045a05447a342dd8d6e0a72101c2e104060b72146c6bf16b909ee146827b1421277634c869d13b9285e136828704fe285a551ca5315462a9c52a4aff86c22bfa529c66b14a52cde34c8b3690ef0d9443b4deb805a46aa5d1c2ff174508e61dd823886e70be41b9420b8992082a6f4c0611f3507be2ea81ee9b2316748d14c19805e30626c7c3631d011dde83784e520d21dda614c7010ed625541864a3f947e29b2038c0711d2230a406c8dea985301446148e749a4b0cdc05d83bf221501c60288e7506c201c418484a7076e36447f280d51bd5328e217802b078a21344338101109d01c60288e75185237ac03880d506c2364402e87b4985323a44128fba97ff0efc4274be581ca03325e3c36f00623f541c34bc5807219dc1c0808d8af615d40d284e101192f063cd8de097770bcc88c4bab830e3a325cfc7070e161dc43b5845b09f60c32398c1130dc912e62818a0a8417045c077c4e9097103066928bab1d2e328c01880c1030e067402590751c5903062988ca317563a5c5cf803106de2f145e38be51b1e2f043c287830f0e22bc78c870100962194029804500860aec0a780910466082c39880ef018203647478be901ce16548d982f71ce60f143108bba97d316745f74bc18a62328c5d58e97173e0dbc1c485811782039c5f78be91d1d2fbe3288e7910ed2fa665185311782039c179918720ee2f946c780d9088637a4412830b1ce52f965f280d51bd12f96651853106de2f145e380bf17ca2fa406f8e8e97d3328c5d58e97173e10bc5e0887701cd2f9601887830f0e3c64380886500a6011402181bd857608cc0a780ad03792f0686f8530977712bc7164baf871220f449a4bab832614c42c88531227234925d2c8af0f0a1e925cfc0310a620dbc1a3836506c63a3c73980df1b1e03646f487c501ca463c0294b978aea0bc444a4b878ad223d25c2c19320f92e0e0c9912e96ff14ec7c34b798c2641e25b2c77120f12d762b582cf0d052aa65538aa314af2a9c5544a5394ae2a8c5538a5294af1a5434e868f14ad2aa63548aa8954f1abc34c8aa694a71a543468a52954f1a945534b55859a2f3a59bc68d0d2e29324f9c9f3140a1a4c5034b358062421a21cc43922e921de3288876964302ec4274b1b876e2e0c26684c7116a3f22586c4b106612c2617f800900262eea2e8c43500920c042e84b0597a2152257cc7150ee61e1457c4aff878a3dda57cc55d20912bce3d6800908412bbe3299052896f057425b84f483df08a403b81ee95c3035c06e8ce295a72b4c5708a4b0d3a2a5a570c69b0d662962569c6af0d5a1a545274acf805207d40a444b98a4212e2564c4d1005a0512050c3650ca2414a035c39d014201aa55dc4a510b12ab601890e293c33fbc505487b90f6))) (q (q (ReplayFast.packedGroup 6 0xd8446f83b7085610b48a590650c5231d40cb8535898214d245fc2ed093d1e2e06f80d518fe0136088804d01aa03740368531094e2ddc5b982e90f1622fc70683650cba067c4008a9708aa3a0c2d6820101362a6245fc78b1baa1bb47fd81971be61c3c1db848922961cec3148e110b1e22fa3c5c4a716ee2dcc0cd878b1c1a1bb46f98361005a0edc54b84cb20f51e2e1b2865d1e0a1e2c22b4a979e923d641d58b52865b17ec2fc832c8b271bb4038411181be013406a8e08809b164c036804d0fd6037c06a81111c022a5c5648df5066e3cec6eb84af1a052b2606a80df009a01b43f58593152e340c1b78baf00ea44aa088c59300da01343f580d501be044454bca971bea0ba42ca8e191b22340c25d918706192a5e2c0819f06c6162c2ca8e171c32194c8024111806e0be42c9806d009a1fac0cf80df01aa1f0c85887850f0e45240b287011bea010c037800702d604445648dd68b27013406f806d2032164406a804d01be01b480c8ad91a05013606a80dd0b2601340388a970e52378254bcb6916d60d8446f83b7085610b483282511b9d013606e80d50b262a5c5b48b6b06ca01346f088df076e10ac21690651f2a373c189816b066e42c46f1404d81ba03542c98a971bbe03042148e81170201326efc0dd0b26035454b836b225601d45d78cfa97030d942538b6916d6442422b87850c8a195c0479119213a217406089cf1bd92a5e54b8de10e5201c42ca8b8101ce0dac74080c0970337bc2c5859500e237b40738b01814219445d54a97894e2da45b5836111be0edc215842d20ca11546e782510b2a3e6c038459381aa2a5c46f83b7085210ac216873b22962c0455a865d076e164c2c88e1b1c422dee1b584930fe5164e1b08b7b0b26065c5c090651bbd2dee32e836116f641948c84b0181aa2a5c46f8429076e452c314865d1bee16f45804df79f7e0dac4218e1a9603129c1748e1d076e452c32e88df085a10ac1b08b011a0e41940cb8cf8952f035403682e9152e37dc0c384a7200e014467e500780961c1c78c836f006241f486080529c3b0dbc8624df7952e37dc174805119fa37e42c88031200e460c85a4df7952e16040288cfd1bf22b660c991389533084c0874a9785d20d940cf865d10022fa474182a70ffe365470e858101662b6484e87850a6e37dc6fe8a4f894e124c3368a9715321a945274e1d833e2fb4619852321c243d26cac59920092b666fd8e1d1b2a14dc1b58ad8a2cb14e42a2835e9e63443c45a836507663cc422c4fa99f522d528b0c437215145762c08ba2a27f42242a751319f423d42538d089034229c286ec1a1159d192e31f864b10b94226323865910b930a62f281fe92a3062c4a848998562226242cc42910b12e0e20d915c897300dc25c8044934f0e043b389a721b91c6e28b836f1705160e28b85828ac7241c38d87bb0e2e00c428d81a906f64224614856288e711cc0d2866b0af544be21780611f4144661b5838707121234249858101ce43b63288bab2381438e361868285c7184412a425983ea00ac8a6808b159e38a4031805f127e204c1718259054143763b3876b06421e1c24691caa1a7253c8b8508f873642a2740c49b1d011936326903ea10300f427783309123063c7df41918a320644448505d8a3e16645f645838b062b02828c4c1211d3ece483861320dd3a7601b8e9d00893e4624a90809d373c9c74b8a0a984b0d8c31084d107920ed45678e13022e154432385be8967019425948698702165c434425380e602bc129822a983f1adc8014c1384624022122c24502352cbe1628894962b177c01490da81470b34051483f83de20fc1254adb886612022efc5df21b926262ef823f0401029e05390508f3f187414e854e8b7b032c01f887b17b516a6179849e8517032c293802f17b5077e597854881971bb40178b1501960c0456d86ed005e306484d8b91033a077c4838c1f0516002c0148b4301be303c4e78ae5182641cc5b9428b807e3ecc74d8165232d077e01887150e2e3e443a9870100520c2c02180751685032e01f8adb0dda00bc60c84710b7a08640ef81e309ea2fdc19c85a921362e440ce879f0a3e032c4c48f1921b23e9c1a7838101ca304c06980e916e5032e0ee8a1d13ee0a2c06585308f3f086410b8c1f035e1e7a56dc6ed005e2b6a545c0310352401a40dc18b226116a643d8b1489af06a410dc18b0f8d0786280891e807f07740f1803f20ba2b9443d8b4301aa2dca01fc03f034a078410d8deb10f6306456d8b150a32064c45d87c70e0e0dd41bc8f1917ee304c2d4833721a5086e43d8adb162a2e44089818b1515078610c8217035d00fe01f81e11bd621ec60c8c1f14762c520f0c87b183e2b6c8718b14807f077c0ee803f066e078410d8deb10f6306460781930a32012c387848909ae14bc299858f0c5218dc612853105e6066c15144d789763a6c070913e843721ec56d8b9102d6044c0c58f130976130418b836318310786015887b21d900fe17f84710432083410d803f09ae0bcc0f0836706a6206c016802b02e607440c390ed1f8200ba876cc0f01be2d0a0f0c21908e208340f0802d02e607440c3804b0e161c0443d8adb17ee3a145c844d788e216f410c84f50aee16e42d78217041a1a1408d838103c215e4016851f02e6135c4e94fc587fe0fe43714f918062) (ReplayFast.packedGroup 6 0xdc64e687b3009a134425d84e10bf2303c7548cc514060c3476f87670ee20e6c762837121310e6e00585390a8a0e6c4708619215127363d9804d09a212ec7548cc51dc60c343b38f19120e351a3d9c02909a2037c6cc80df0f6600a425d830d0ece1dbc78c8705139a39d46db49cd805231a45a182dd0022002c00485390a8a14ec4e4835f190215d451a89da93932d145a08367166a33b23d9c2dd0052002426885390a7612ec6cc8b4318d236cc186909314061d9c6d2877120de36dc113c3810ae907ae3d98a1f13f227245418a43044e1a7c0f547b3939a140c4fb8a1d14fa290411387b2939b26dc4dc89bb139a08943d9c6b303d709fc15a87b303d5270652e89c10a06297a503c009001a0f541d0834f065d280e2fc80110016132429c85450afa0d7c80d84312151013629d804d094e04ec50188710bf213441458f0493ff124c2ca8a68912b1bcc378456f8ade2254500869513fd280e25386510bea1d1c1068f04881b17d420649d98bea21c2026c00d0bc2151429c84d10016004401485bd00121324026834f146a22d42fc83350671013625386450ca219741af8a6106ce114c3798a0313b2281c018805301ca03340268b3d0ac62d82503cad101ba2afa4ecc7151e3227643c18bf517e22f7c2c4904894072bec06e8b0a912b1a6c3568a088adf280c503869713f90b762de82dd0c2a17dc01480110016132426885390a8a1784854856f141a298421b8a65112a2cbc167813b0a8e14ec0e84a658ca619443f54a6191c20ce2506c6150bee00a4006829d1fda0b2c32986510b6744b43f5456f8bee41a47f7835e85bb134429385b30a8a15bc30a85f70276132429c85e10a760b74854456f8c2a132426885390a8a1784293856f0cfe19dc53085b3805e032c5ed456f8a72151409d84c90bc214ec2b788710d6e1d1c10788fc8adf17dc008800b0b6615f4834835e85bb18542b782dd053a1a2450688708adf00a4008800b0736299432986510d6e21c42b7835f086e1faa532c61514c2087410784f50e8e21c21cdc00b00120dfc197839b1cf529868018011001617dc34190691ffd28d62fd8619211d13de7d48363062d12d627a84f7096a19fc1c0857a9447136c0ce84d4941b087433c84f28f030bdc3c049ab8c36199a497c5db09a9173e0c98db48b4f227c352889a89bf0244159822285bf170c3518600836708a403985cf051e137a0aac6cd0489026e049824a8103291c04d8081050a27ea040ca6f148e2a147008a2301021f4c37a86b104620b7c15881b31419026e5378a47150a380451180810fa61bd435882028103291c53786b1046224c449785c714c2026c4d586010b8a29dc2d389cd21c208ec09c807d010205540b945a7846218042e28a770b862a1c2d385eb03ba17b42868505150629f42fc8b87096228345bf8adf027a024c4fd8a65072a05dc6f685be8137291c1188a6f0d62171c53090f91c22273404d89fb0a1629dc11886010a1a170c2828a83150e29f414b8b87146a05dc5064e11948e08c435885c714c201fc8708e8d14ed38065428a4714de0a04358822b0fa61bd4101409b8b8e142c5308a77027a026a6fbc093107d37b630d8a34982712ac0594133853e04ca2d2c09508ca1ac460982310ec21f343cb85a49bcf43242a54de3876e11522d2c3cf0b4a18026efcf61066935ae5648d6a81c72b2407147f180f201d43f84d03a1c616ac1224c878f9a08aa640c57502be15ea533c36309a215324e1ca691386140c5334a3194862a041388a3098ff0654025431586c60c52612c4b709ea0c140134b818442204c7aa815d02812b162ca838a875719441b2859d033a453c2a78e79099e384c1d58fc8958717ec8564a99a1ce429a12cc25918f903fe854806301fd22c632981f5034242aa3c9c92b10ce210441c442d885a406c22c4535885a116223dc3a3083307d48a690dc84b3096420c8c7f01c231dc5648c5f18920dbc23d8535190e12541c587850ea61e4c63a87c9831611b23c9cac5158606843c98c2518f11ede32386590c4213441da8de721b91e4e0d0844e8a6b096420c8c7f01c231dc5648c5f0ca60bb429a8c7503ea06841554535831611ec89c8c4888ff12ec6c8447b84b2106463f80e118ee2b145618ac918be16043db8535091a1254221848f190e1e4c64080bb0ca60bb43718c792022043c3e486df0c060bfc1b18e13003611fc23d835e8f6f1edc0c58c748f6f07d40d08595190e194c855453598920dbc3f9446d86de22c212ccac918be106463f80e118ee320c0c9846d0f6e14d463a8c83158a2b0c17486ed033644d463c888f04b2186c1e4865e8a6b164429a47b78b22064c3db853518e91ede0cd81f521560bb4447861b158a2b0c3768c7904b20ed441a893f022e2b3a236c41918fe038463b8ac918be18a43188c8708da061c0cb90ab03ea31d2236c62908da130489a8c7488db3c943db8855226a3fec63a44199592317c54c8365158a2b0c05d84a703a644541dd86f70a5217943288c491902106445a8c87016616542498411079a11bc2368fbb0cda039463d8c85041608e25b5c519102d2da65478a910d4a292256cc3b722952b260268a4f81aa31f4036870d0f162a641b2865d10023204174819f05560a9c5f48d9501661ffc6438a4f19092a6663e8c830b222b1456186ed18f2)) (q (ReplayFast.packedGroup 6 0x21bc7f98ec320c242248e345d585fe3ac465b83011d0e3a9a2e8c357068a067c89f45b99e36012a2d9c5e109a915f6464827d1211128e0c6873688ef0d841db907e880f01242179192866703d480e42dd82223d7a145c02903ea06843ed424da192154a0f1c0bb07763cc20aac67d1f6d04460f18069215103ae0788f82809b0554075863f0222013416e8029001a134429d82f30b7a12ac89d86e121520ffc1f984a3074105560aa80df009a032c0aa80eb0ca600a400680e10fd62ce423b8fa082ab03ac31f8653009a00a4006824d169e2d2c0aa424d809a13440758653049a0374738424d809a032c075863f0ca600a400680dd1786055619990a881d70934026802909a203ac0aa81eb83d63ae20aac4d1009a00a42ea815509a20a2c2ca853b0a8a1344014804d02220b740058539206a124c54984070cda2f8c75b8a61094702c423bc61922c1101e088804d0052002c26885390a8a19b405880df01c208646d08d8714c2191c8b0422786d62bf2075c1110976013418687671e3205542a384d1067200a409d85390a8a14ec113840701d611d606f84379b7212446d94407861a1dac3c3840701be3e4484f8dc6880f0c9406e8c3f0ed61e1c20384930b2a41246a8440781ce0ba48c38d56864b37042498dba844f031c08884bb061a13441458339049a0b74014813b0a72151429d832501be038406c82271ad236e463485310ba236cc5a2876f0e0a1d9c78c82e919da26f41bc9084844f12ec186876b0f0e00a459683871f22427c84a82271b8d0c9608884bb009a0c343b587870ece3c642a384d105160ce4014813b0a72151429d80eb165a1fec1c3859506d63bec1138ef481d736c466280dd159214c42e882e91dbe03ac6a3424d8222013409f813b0022002c26484d10a8a151c2f0853b0b7a10dc19c8325064e101c202901b0cc617e474582e9203e0414126903722f102c63c580b11b3510de088804d0052002400684d106720fe41f7833506ce0d3c1bf83a1086e1fac32390a90f162d3c06c8b2a886f044426883f907de00341d0804d02aa123401484bb01a2186c8548219061a1d9c3b58787070e308c60b8e75182108665f180df16790556088800909a20a2c501833906fa3f6a088c13b0022002c00484c90a72151429d81550222128c21b820d04321d1c438857d0b820d7c23a832e886f10dc323853b027605540888769001a42a4501887107f61bc221bc53b027600a402681550222128c3b480110016003426485450bc2198c2dc901b0c3611dc2d9411182aa12ac08843338fd610dc7d041118222013401484d106661756754839b81be3662199c11102aa013416e813f027614e429d84bb061a032c3b687670f761dc419985d50c7a13843d9839b06e20d9c66290991d891ece2708111009a3b7c7728b571dc518f643883fb081218f44e045d5809a00a46d843338976036407080df061a1dbc38287671e3214ec29c80cb02220b740148333073631a44e48371990217042ba433386e2044416e80290a76175419943718a7604ec3b48155005200346c983711ae117562c48a830cda36ca199c0291b7104460aa848d05ba04fc01484d1023214ec25d8111066620fc3d987fb01be2cb42ea85951b9920fe25581548f670414086810903d6165450f8a831362290c4d487b30d3229fa3d9c3fb07e2297c5318095107d07ae06f8da282230554246804d09a212ec0888ccf195e0dac82d41118a4e00bc29d813b0ed205540268029001a13440f58d9b0222037473883718c8e42a421b8105019907ae293802f02aa123402684bb0ff60c343b3876f0ed61dc4382878709720e1c1b58ca907363b320aac37109a2149c01781eb044e055401484bb0f660cce199830d0ed61e1c84f88e181be31b23d9c52706e200bc0f5839b044e055402680290276134429d85d5206a123c84f89c301be1e0c27091071b2d1da62fc89d88737002c29c85450a762384821839a8bab149c0178227005212ec18687670ede1dac3b887050f0e427c74d80df1b522d441cd422785ba14e429d8a03044d07ae1b8815500520024268853b097607ac2ea85d7061a1d9c3b7876b0ee21c143c3909f01be3a6c6e290931b59175e06f8da08bab162c7f98b2d14d2123c06f8d9d2126365a0f5c37102aa00a426884bb03d62cb4199c0df18c907ae06f8c7082ab0dc402682dd027e00a409d80090992134408c85470bc214ec25d85d70ed2424c0aa901f195207ac55c8eb313fe07441798eb883d716542c58dbf1df6194c06e8e9282ab21c419989c302aa0fac0f589c10baa287c4dc850314391da625d8b07216e1da43d98ed1165a3a823d9c7b309ca36fc75b9149061a0e243b785030e0a3c9a3d9ca791416162c3b98fab1d6d1da665d8d2719a5175e2938371005e013416e813f005204ec00684c909a2046429c85470bc214ec25d85d709c217e4501839b09ea057c640834f0ed20c343b38f190ee21ecc5058da71d9a34f45568be502211da66578ea11f9a063c8ac8e708baf18a443885750aee17f40aa836707020dfc0d289c303d61da46578d9b1a62415c432807300ea175c38a476995720c343b3876f1e321dc438287690f67315465d8e91199d1da625c88651a790dc602682dd09a214e429d84bb0f6627341b885750aee0d9c0d28d471d523314186876910c9) (q (ReplayFast.packedGroup 6 0x4401188bd011601e45204a639282072c33485d510fe24144b582ff004a0044011865f0cca17944be88bd011601e452082990292220c090c1211aed290617f83550046034446e8d6701860414418496b86aa0d1417f8011004626844b585f70c2a2904238885d0bc61794229808b128222f422180791b35298618282ff1561297e18282ff125d1e2e01280110f16052252ec9d51105290635986b1132126864d089730d3225aa4d0c6b10d3e268251ac405123923ee34b890c828f23dc182802500220c040a381c509fa23ea4e0c405124917a617f8301138113762f484dc94470c1453d45dd86aa177481049b196762d4a085c5d50022008c041808b0216100c4d849d58326275250fc2c32301283623c87fe94130bfc4ec8a03894e02c24ecc0110046020c1fe808a93ab062c71e483b860a0c0441d487f8386073c17481cb0baa0bfc43f89a98b1e1654756487f85fe21fc4c6c193217918f64ea863c91cb23944c689730d1a25ba4c6c6970d462692472c99d13421a444b54569860a0c042b488e492eb030c6f048fd91fa269434f896e91fb1aac349897290bf217c4ce86b112dd226e4d086931339225e16888fc9117175442f86a50d2641ac4d048798d4623ca42fc6a50d5625aa42dc80d0d4a1fd241fc921038a212241dc56709e11bc618283010de223ea3d9c9870a0e25d2302c10d136113d63d984f5132117462fb861510b9169e48284fd11ed14162828928849b0bfc180833883bf169c44541cb849a07340e5824d0c0a14ec29f8301060a077c27885d10baa154c0e78845107620fc282885a908b2114431485b933a0a1c482483f85fe0c0473684e51ced072e12686050a7614fc180830503be13c441f85d52192072c4e6483f8baa154c0e789cc8aa70c1417f80250022154c39bc5db09b518162e88301060a077c278824d0c0a0bfc0128011039a071c0a2902b10f118161268357068a18140e385508c0b09340ef85430c0a0bfc01280110602051419c84ad0d2b247427e89288c0b16044ec424d83be16f4180830509e20d5c1a2824d0a9a1524302869512f213f427f8991095a216a34ac4fb0e6e1404256897c8c0b0d5c1a281df0b7a09342a68549060a0c04278898512ea1cdc28384ad130d09361ab83450baa077c302854f17461a542e883032152217c126469586020c1427882ff17ae2fc42728589130909362ea81df0c0a2e8c34a8025002209323c5d0c902811a561ab83450baa077c302854f0c360c0418284f1135220fc4c188970d2a14044d046958d2a1e2c46e81b502ee226a44bc9870d2a26323c5c6950f1520fe2ea81df0c0a26a41ab83450a9e186c180830509e226444c2899911b21a644808177112e06d427a460586020c1427882ff1446151c2ed885303821cdc4c8898509eb141442d41df907e0d341ab859920820d1418282ff060202cc1068a030422092430284f510ba28242ba861503bd28261a2830505fe0c0c60284db1bc9280e1ab83450e8e046c2ed8548841b08342d7811a93ff24a44fbc50d109120fe2e889f7069a0d142de830506ae1664820801f115220fa4fbc5d50b320d5c1a2854f0386214a42fc357068a0c1400f834d115218543a445d18baa0d5c17f834d0ba2217c5f889c98b32410242fc2ff06022f5c2fb85f50bf213944c3898d0d320ba447d45d18ba2217c0e689c893b30bfc18089f709ca38d474f89d91a5927de17f8eaf13b734dc71f89d9831644e24e6c9db131527260cf8357068a174423890890aa20bfc18284db0bb60c042cc84f1139920ee44188790a0a20ea42fc19f06ae0d142e88471211215442cc8025002227242a98301060a13c44ec4845908a1a9442f49db930e1a9447d49d985fe0c044e6c339109224a428289209393175417f83012192072c4e0c339137b239c49486a5125917462de85d090a7214c4ca89910d4a24024d8c9b112d625bc3508966936326c44ca86ad133926c635386a3132126a6444887f0d2a220a4c1c9830d3a1abc4d0498f931e1a7435489a4931f266434989949307243434a890490a7214c48486a11209214e35786a9133920fe1aa82ff004620fc7d08e7101b2378241fc35505fe008c07080d71f4237d23edc369164e0e222aecf190ee2157239bc30505fe1f6c42b85090a1a25d439b89868fb70c1417f85010a0613ec42f873710a51ece280878b8a06217a39bc5db14451bc60e28844851f0d54011828f2262242231ec97910a614344be45d58baa0bfc180863d0b7a014419c873706de1bc46058cc30062426c3758e4d033a21bc483818f1dba039c2cc85d08de31cdc17f83010c7a175419c805106ae0d3401c8ff10f161bc4670859921b224943b38ca48de300e41b78fcd131e061c3e186f122b91e2e17f83010c7a175419c8357060a0d3442481c5039a06dc49089250af213ec3268ce08e6f0bfc180863d0baa0ce40288357069a3b2c666909b1cae0674378903f1f26212437e8eef039a4362378c025002205946028145016612ec494830d0a0a260a31ec63d0baa0c0462e8d451a3600dc79b463d8baa0d1418086ed0b7a31746a78d451652357c7f98fcd033a35840c78d952112039a2eac2ff1d6232dc69c85d51c820c0417f8ea706ae0d347f9816b095e3b0c2c08e9c8bab0bfc75883011d4e32dc5fa8bf3068a1754760819d0672) (ReplayFast.packedGroup 6 0x77a04dc14d0baa214c182830109f227340a9815103be06e4422407980f20044011809b028e02cc87b4147813601b414485d50d4a0b54182830310a6217c41b883b139a17c41e083fd07ce3d8c406895711ba08bc04981d7055e02bc39183f504460b8c0a9883103be15ac445409b8022008c39340798baa1aac35286a905aa0d541a282f5060201e404d885310be20dc44d814708b2250422385cd10762d246d38b4d139a138c4de8db107de0da42128957070a183c3bc41478baa1a9442f84a7051e0f9c45e83fd12ae203404981b2813701e40598275028e0a242ea86ab05aa08340e58d8d054a026c20285f502021754182830311fa3d8c2ed8961097e13146de8a711af9026e14485d50d56246445589110812089487983f10ff21d1448a8f6f0135072e4e38447080a244203cc0790166175435282d503960a3c4a0807510b6042442f428f85fe0c0c2f583ca83971754253885e80f31754355828f028e072c20488b300f224da147c6a505aa217c45e807300f2216c1fe894083971fc445680730ff9051e1fd85dc8203175417f81cb10fe04041478147053e113413a852d0b4e263c5f385d3134a18c46cd83fb1291174e0e581010baa11342d38a5f028e1a4c15a88c113020894140862b102201cc44985d28c5704042ea828f089a21fc204852c8b4f0404226829f04ea051c147887f0396175417f890d1212229c347890117ce18c46cd807300f21fd420188ea8a5b23f448689090d2223ca226c29f020217d41aa830505fe0c0c01185d9089a16f442e8b530c36034423ccac91b0e035c6b3444d8202176414f81cb06ae0d1417f834d0cd2197c43980b0853f051c0808011004643dc045428f851e040414cc5d9041a1742147c10106aa0d140088023028e0a3c201845901162062147c101028e00440118083103209d61aa834508ae0fec22c414781660402090c121132a1acc4b741218d521aac4b3410190fe072c2ea82ff02420a3c080814710a626745f3827514c225f429681c7110509d642f802306aa03445044147851e048408088dd04de09d4011835501a2175417f896b028e3c3441880c316da174414c85e50cc104061478275053e040432d81dd0bca174214fc28f0baa1a9413a802306aa0484068887f0396214c42f883b139a13f44c08a6114110a3e13a802306aa0484068887f0396175418282ff120a0a3c42989090afa2f9c41d862b0c621a8c4e688f3118a207416884790d0a16ac26a85a6851f21fc48282750b7a17442f088f70a1613f437841018022008c080882c84eb008c1aa812101a221fc2ea82ff0cca2414486868d12120a7c13a828f016109d643f8665053e229c48285d5121a1a3448488a10022008c226808b04e90a7e2ea887f0cca2414486868d1212040414f46658baa21fc45088370cca129c436828f0cb521b601183550242034417f8101016119962ea883710fe22844c1802306aa048406881cb05fe23744c8826f08e2051c14c866114ba02c2330c2ff060629042f189d907950a6618282ff00220c0c0118a65089a2d4c45e808b128201e459e414783960bfc00880230cd2299422688bd0116250403c8d86824321fc0e585d505fe004401188791306228409088370c361984836808b0cb6250445e899100f20a0453189b11b0d04862ea887f10f222844c181cb05fe004401189051202243434689090c36198483688a7011623ac13a80790cd2199414c814711ee048443648a19342228243cc87f0baa0c141818f630ffe234446c885f120a21e448448d983960d541a282ff0022008c33085e30116114c3d880b091a3226c78548c59192030c12a87570e5e038a451c3fd0fe9226e1aa802301a22834066483791361a9434c89a4853f21fc2ea81dd0bca1744486869711e6008c1aa81cb0cc2034417f8a028203072c330887f0baa0bfc0808669053e07d445189d50d3221b2080c1dd0bca174401180110202243434b88f3089a021408488f2820307742f285d100460d5406882ff00221a644d088e3089a02144518823020220da451c1dd0bca174417f829f03ea2754444482d81160eec147c0110046022c2f1887f0396175432f89d90c2a268447d88f284eb175443f85bd05fe20b4486869711e6113447580791362361c13a828f119120b630a85f706aa0d1418282ff0606008c5a9885d0bc623ac22980791e1a361c066827504c6232232dc5d5060a0bfc18186b10d321abc32d85e3079611344d089670bee185423886f28cb7196c416894910330d54011881901a21ec43ff482d85fe02c40e582ff1b3e19a41aa802301a2095c14c87b10326400c444481985fe02c232dc355068a0bfc229865b1032361c140826f118a228c24e87fe90330d5417f802312923c3406682631032208c451807911a1208e13789749033206403c88228cb70d541a28453060a0bfc18180230cb626c44a485f71e1a3d8c5a980cd08e22db441680c311b125264a48079118926c618282ff06062cf44d84a658baa21fc482896b089a25040e58355060a0bfc181802303ba198406888dd04de299453b880d00ea2cf45a98d8694ef17940ee830505fe0c0c7bd8b5316de035459e4a658022008c53280848cc3179430d82970cc129964b5835505fe008c06888dd04de29746f080c3020220c252ec2ff053e07d452e4a419282)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fe203bc9330396117423180259042029448a4019827a246401188e7124a1acc2ea80190dbe1b842ec8931056a44ec18283030196192c41a85bf0c16186c4668025123a080c0998076804b17645114019804604f448c88e7124a1acc2ea8357068a0c141818019125a1b8c01285270a9204d42ed88491ec608b4466827107a21d7c3bf84450b410096011813d1232239c49286b30baa0064371830505fe24bc492891d004a01de2848848804b249403b84fb12410066065802311ce04f448c89250d66175435b892900321742011c13d1232008c03f810702ae2494065802482af11c42e885e30bb2105a03fc023027a2464498807f0da2175434b8f3d1251051e14c884880ff008c498813d1232249434d85d50d9a27fc492869b0baa1b3414f40258d7a17442ea85d90d5a24a2011c92d004a01fc36189290b861a2c0a381070ff208943e583f506aa008c0818821019a070413188cc828f24b4176802480ff24b4012813d00fe21240ab89210a0a051c490415782ae24b401282051262246448a8463125a1834012868b12521b6411a856905be22343e582bd22d9055e49689310c1a0094345891902ae248410289290db208d42b482df111a1f2c15e87dd0ce2072c22e80a51041081636a827482af24b40128505028f1b54281892480ff24b4498860d004a1a2c09e891902ca0904124892508e21b540a389290b8601fc10287cb0fba08340e5888d02ae2082102c225020e1fe203fc9290b860094345891504961f8c3e6879705be08ac11282050d2a22ac3fc904d21c201fc488424b8c1a00943458286849324b4012813d0b021b6403b8135049624820bbc92905322492099c26b04da22ac099886e827b04f4492817704920a7e4948299860a0c0428081c5124109260bb8249053224b43658746853304f40bb8077124a24843148135049713ec48e4177827a249442481771252092c49680250d8209d42818920849705dc494813d124a1b2c2ea829912621a7479e88e682ef212409e850d124904f614f884902ee24a411a824b0d161b5c36786c511ce24b449882b50b8618043e986f51ef204f448e424b853e21240bb8929004a24b4125850b123905de2388305060617d43698025125a17642df861b119a06fc0e3888d02ee21ba14fc29f12521b4c3dc802512590a7e0b281470bfa0a7c012892d04961a5214fc165028e1a2c36b86cf0d8a239c49689310462170c30686010f961f74143c20d036e223209ec2d9050e0a0c43788ab0a7e04f2125c4710d9e17842ea85d112621a6408688e680330c1418085af0bc2092c00c428f8bea3ee2101c531040601c43ae85870cdd0a362ec85d084f7178c2e84019860a0c0c00c863d0bf209d42f08f8084eb0c14180801109e104f609e8274803f1dc484c401989ea215c4c2850d130d00461ab8011003e00641a68023060232046128574849707141254275860a0bfc26e42558bea17dc36d424b8496261427e897884971ecc27d850112f902961818301014a0f92112c2370c0108362af901480f301e40128908826b0d5c1a2830505fe08342ed81351fa9083618282ff0e6d068e6f581a28413166c2d441ef833e43420efc49b10b10756143827a82431a7409041cb8d220afa0e0c27d05c506e61bf9080804b18a401241b3a27642fa0d8c3751789068e0168d8e829b0d945f441218b02295a085c36517dd038e572873e8137179c1884077860a0c040e24025813602cc03c809b004a01dc47980e30816239a071c8a70baa1a9c480814d11ee04043fa80e311d6239c1f988ef098a37da071c3ff11cd01de01280790242026a012c10d0baa01dc0e7810b05ca026c0128d02818703dc1ed4025839e026c1ab8345069a0c0406181b10af208242a4809b0602073c1ab834d018606c42bc8209004a0704174801122b6068a061c0e30185042e4cc86a712e5038e04d80b30f15030e174807706ae0d140e7854f0136436c07187e706aa115c08580c281c707dc44440c386aa008c06887ea813717540dc86a300ee01e40d9890d11e6026c25087fe813717540dc86a300f206cc4798105036606e4011835501a601e440e88c90c22175435188f30afa095406187550eae1cbc071844711d6228c15b81d700ee01e448685d510a6026c83341b980f224140d9c5d5039e181203bc0790baa19ac03b88e503661a340868904836701dc03c89090baa19ac08688e480ef175403b81b3037217543478077138206ce0d9868f0d22259a0d9c9950d3625ba03bc1b30396102c20283ff10220fcc4b780b3128a256c4608463012601dc11488270f51072e49681b3829a175434881b312c2053451a41b38c1a175434885ef0202172c0e5840b080a0ffc40183f3016624dc4a681b31165072e2ea8691039624641fd8910839718342ea86910bde246408085cb081202cc1f887f9115624540d9c39103aa131425e83f703dd048620288e680f3175416a80790cd61a4c29681b9106d01e603c85d505aa17a203cc079060204848648209029a218c4c585031329048603c85d5036604840dcc405125906ce03c89a51076262c2f880b311820754112892d07fe25140d981e907e6102c2d5895b10220a34049889f04960ac40a9874e8367260427f8862829b05348648552829b14fc52f4147860a0c0441f409b8136159c2b589cd02a6) (ReplayFast.packedGroup 6 0x43641c08e3b02f20e4227ec24909ea3ef40258b9f189513e62cb909089bb0b7c12484f1192a166428f836517da13e42ca84dd030e266c25d8b8f205513e612484f1192a13d41448651193113d61248c8a89e3164426fc1931f7913762ca8fbc85bf092424d8c968493092416f44b98a3e02845f680e685bf0b7c25c84df09360da462d8c5509ba0d8c28f818b1f7e1fcc2ca848f18ba315c11e81ef1892036c62644e583161fca271c1ef0181137e16f84b9076e137426f84a715d2462226fc251005e0da47df85810b2a2adc58d8c5c89bb094462c44b9831612e226ac3651936109465a44b980961c2c3b5897b05be313a24dcff3127640c46254373887e0dca24bcf95133d11fe1c089e288e31bf4380855d2279118e3588a1884833c643b882411f4d11666ed879b1b0111361b4838921621e0c0b28f191fc6074221ec36905f22be421e874d0ab2155c48186132131111678c8794888323a4641443381ca1f12216c51f10d1093664a824d1925109632e8d94800f01bc003440d9a1a2af4672440b9b06360415f8d7e881332c411e8cb684a736f46e5909f047a370a0c6c519031a094a201cff319e90ff66588801193509361268c9887ef1be46cf43f598da12bc6bf43f38a3e269c88243eb8ee21c1425c43db85e60ba407342138dee08e410990a487a33cbc72e43b9a13e39821cbd0ef1f5d08b61c0822c87232df484f435587020d521c2c1a116490d7e2fb8061225a1f9c7b18ab3072e1f121abc2d11f6d0d562198525053d0d3628f8b30868b3f7c22843238cae0ee2182c1b106b2257c18287c0863f17c42f9831e8623075c0c14305879a039481186131f4d0c0e28e874c86030e0415882f485ff3e7c66942f587024104795829e850f1314143830c85c7166417142ed833645aa171c19f0c8e401216fc03906d2044c0c5874b00950b6e0d087b70aa10046008916485b30044216409f8022027a051c0110145029e00880a6812f004404b42bf80223d4a15ec011139d0ade0088f1c856b00445de42b18022406a157c0110fb10a960088f08853f00441af40278022009a14cc8af23610a3632e828986d22eac29b87850f86472c2c0848d23810a1e3b788551e3d0a0e23f830c84f7019c85442759f561dca138cfe71f41098e28f83690f862ae43c184bb13464362129c5911e2104a68178128849b147c2cb81b0849700dc21487650936257c07283cd00a6184c811424983163f32120c465204508c600880370f061e1c86c82310e020d3c1c0856d0c2a01140b281d10d7a41d211bc6551bc508d63c187870ee21c0425c4231806e3c643b89059208a282a116c67706e108ae221830a844b3a44186420d894a43b2102c5971635080e268854a83fb20f484f41db8b1612ba0e5d0dd02ba38a20e0c63f176d055e20b81570829045e0a28143022e17ac2df417783b2076c372415d82b617020abc5e7110d051e1b28f450cba250a09ec23b027207f2080c01102ba058401340cb90e223d481c4079845e137c3df4077a072170443840239d2e116a00cc08b0802020a008c24d002207340118011003204043458301109224a4282850b124224742b4883b216e223449885550b2e0af40658a61125a22ac8078c870fc5008e008801902021b5401186d300ed00962fd840c80230064080802509560042012c925027a0064080807902ae192c2e880cb028d004648c807902ae249409e885d004a244400c810106aa0d1417f892d0f2211040084147923a051c4924079803204043018078828f13ec13a8920804b00640808925004a180c2f389290a0e2472012c02507f601e6494892502ee27da012c157124a04f442e801905fe24640e5827b1262051c03c8eab08c6119c0124079803201e4080414782ae249409e885d03960064080864b12320704247820300f301e41f589290a1a051a101c01905fe164475d41cb82ae249409e885d03822464222892c8383006408084ab124a006417f81c100233aa400c82ff0022162c75b41c1803204041dd864106aa4082008c019020219cc0084157924a00641ab82ff069a17e42fb9041124224c42ad8bf0827b006417f8ab517b504d61b491cb11860c8a099c23704a503f676784e51ded032e18282ff0b6502963be86b480ff00bc5c84019849a006203cc355069a19d4240402388e201e200cc01908e2008c09e807700fe01e635f828d00f101fe09e8023003201dc473891912521ac411885d50d7224b403f80a505be1f4c37a80cb10424024134828321f222aa065c13d0046006403b80fd00fd0296494892d11ce08c448c86b1122211042e387d10f4e24641818301092e117404e407f882e239c48c89290d62175435c892d060a0c0c03f828304e222ac46685eb1ec501fe48c892911ce1ac42ea86b9125a22640df888c80ef11c44738919060a0bfc498869f056a175403b89290dba08c403f80a50ff2105c2f182db0ec22b0c3e6864b044a171426a891c814b246449880a512220fb448a85a501fa2082052c2310d3e171c3e986f5201501fe48c893100ee11c403f80a504d20d541a2845305020a1413788ab10de23342f285431355029613490f9050222aa03fc3050606105c2f18ac30b7e186c13788cc80ef1a7c2ea86c9125a0a2434f85d50d9224b403b87e50dea1f843bf860d0c722444806822f0806)) (q (ReplayFast.packedGroup 6 0x44bc12c4225844606742cc896d04c60fcc25d8595044a336a0d8c0292281008e028801f00460a2432881b11f7a162c2ca8ce083630a340c78c4c80470a243288365044625b425d8b8f0b2a317200fc55703620c1400f8567060a155c0d8801f004624ec75b40238aae06c4182801f0446166428f819d17c62f847e6818f1ce20ba422685951d7207bc6c888b10ca60d1c0588e83215e07c409c917903a1007e1b487db164e008c793864d0dfa13ec00f40238046142413a43058362155c11183eb06e60c140cd847f079240cc38084710f0e1e9475f447f84460dcc0cd83050aae06c41f58369079240cc37e87010f0e0e241c3909f0b02123423f87a51d750f261b983050362037c1f58e871b3d0dce2ab81b101be03841f58369007213d45d88bad091e427c7ee87830b921e1a182c557036203641f5855d060a24ec1e443058aae06c41f580b10446067406f83690b3215a43c18387213e123424a8d9d060a368a0d8c5570072088c1b98caf00a206747f88cd30a3e16641318b9f0b2a012c66a818f036232842828cce86e70dcc2ab455b927632d21b9c3730446038406c80df193631e42ac8c6486e7088c1b480df01b203848b48259030e157c02883730ad2329c2ad8c708ad31dc422d84e11e323e9c0728903034a147c2cc90d90aee0d3c4d1811d0bee185408880cc8abf1d9c3c1830b0886472a2abc5570abe34c22b3ce871d69157e2ab822301c2036406f8d1d19fa1564674455780a2157c11187db0b02155c2de8369033a2c747f985951f9a2c9c6aa8d57239612340c78d231b22194c17582ab0dbe0a9c73c81f1027219e4339893904ce42bc8bc455f98aa155e2af83eb8aae0fac3ed455f81c2037c623855b189915761118369034222c481987010f0e0e1c24a85591bf9156e111836901b245a40c3844f0ede1c1481982590ab302ec7b843eb88860faa2abc369164e472a2a9c19b0d8d150e0fa903c8a7f0eec88a84a708223cf4087452d8eb21f7a292c93b0a3b33cc06f8d528a0f129c5e4437386d23fe43c2858b06e644aa27cc18f00e10f262eb8eb6876b10e44a58ab285b718841e483b51c260d8c26882da89eb038406f80d901822f046c344dd912a16fa25cc65d034207d415482ab0582099a188c43516a907660ec831088df17bc2f9846e88bf3cec1fc862086030c0483b8b5d0f0611a45b2430188c2117c180449b932619ec56d44598cf61e321a6c3650b2e0d32224c48f089110761df8f8a881700a488943c784b6033a080c10118490c0e20e830287730af4047897686032de47d342dfa2463392126c3690e2a1dcc3c28e8e84930304673879b19f508d60c38195097108c62548bc88447126c124824d1f9a061c2de82310446037c06c82df0772166429383630a3e40144cd85e1098e0f1c11a909f08160efc01580bb0c12213c1808dd88817102c6b143c7849208c4126822301be036401b836905f20e2485889e10f061e1c2f88f1902ee1c0402180ab0f2a339440f8cf88773093411180d901be09241e38591046a11641dc43c7849a088c06c80df046200dc124836907121e143c388af0e02010c05588bb1b02207c6ed42df9b0620946ee4223846209342de8fcd030e092424d82df06c60f1c6ca899b04462e6c26e8d7d09ea165472f863f1f2a018c41744f589ba0924126823105be126c1e38223172a2e6401b8369071242c43c187871e321c0402187951a251376124824d04620b7c24d83c70446166428f83631f9a061c06e8e2b03de0ba46898e5f0b2a1132111cfcd030e0d8c18e84250722088c06b88e90426358a1e3c3630b7a2ea472e83b70722360c3da892b099a131c45a845307de0f1a1c8c8e915910b7e118824d1f9a092416f85910b2a396c73484a5046e07da16fc2df046209347e6803704920da417c8389216227843c1878702d205b427085f10ee205dc380902300860f340498391037e3f82111c36100ba1ed46ba41bf876e02ac05784a711be1c8c6f189d7119610442148223055a307c2ba81bf0afd0e4612682311f9a092456488e91fc10b7e1268fcd0492126c8004231849a09241b4823101be036416f8235070e427c221839107d70fac18543919aee37443cd8e3a85bf0924126823101be036416f8fcd093613742cc87db0722343226ec3691c7e360c6ee8b270f36427c7314231849a3f340c3824909360da416f82310b02165411a8387091a137428f84f517da38e472f84f909760c341f5c76707d61dba27ac4f506d2092416f82310b2a093411a8387091a00dc05d84fd1c72397c68986eb05e6447c7d344fd86ca0eec7f2821289eb0da424d824905be08c42c08595049a08d41c3848d09ba3f340c384fd01ba12e427a82e91cbe194c15589890dc513f66bb8d7d21da361227ac4b91c55137671f8e5d21da39aa118c2df049a0c7419c8fcd030e092424d836907121f6c71f8e390a3e16641b2854f124608c468642df84920b7c2c880511c790b7e1268fcd0fb62752126c24905be093406f8c61077e00ac06c8b2118e90b7e12682490936325c16f8c911eae0d840c3842523110b7e126803f04922b2c6488fbd0b0216442ca8c9516363262126c24906d20b7c27e818709ea37bc64a859909ba312c13180e10b2a322464c824d0a0b13e4748896889bb092426e8c908723147c3e18ff50f06) (ReplayFast.packedGroup 6 0x1146628237084e3aa403782631b6108de00380451a8d01be0038045198a166428f8d4706ea01bc727909b02d63a147548e9d12b21bf41b1834f0702039478c87711206116c06a81a509c238242bb823722dd01be00380451a8e3314213819d1d522b242b486fd0ece2a32022c00700de0114126915105160b6400380d9048231f216cc0d91ba90a2e8a88363133e00fc2cc851f000e0a6438386fd1e3e01840158363191e2e4c02589351f2e061c05580d101c2365404182970a610a261b1899f0a3e0e0482083710cf640447ca424d808a109c06f80071af60904634423783de08da022c06f063a093419c85990072147c0038289195a0b6402289351d0a05940558e370516088a16cc0070dfa0a6406c8df28513001c1118007033e0a2406c8c7d213608cc6ea42898b32067c01c851f000e01843cd886105120a6437e876712f60c2c1868c8f0886111c25d895514d22a044d1815101190a6678c90d91f4e0d3c2194289833e113c2b4876684c700a40ce803900c215a4295424d80de001c111831d0672001c0cf839b0b3200e400380df18d2093406c8d690ad21bf43b3804506160c340b28443097625540a19039182629a2129c7e71f6d09366bd909b18d108de3ff80ce80df01bc00384271a220904629406f800e01bc111c0e10a6101be1118007046e01ba120c18b1ee508de0cf80071a5e08cc62941cb896e072a119d0330e0a1dbc227422381be001c676417b8c2a1aec33141758092018401341518d76400a0a7c0491f2e0a7a07ec0631f2901be6978d11098a001c6978c531a2200dc0b580239e6a0c3200fc21d0b820bc2003c0231d0e088c00f8023029e001c0259151031e05ea003c01f000e0544011836901fa053c0378387091a088c420802f005a0edc1c8885120f62d6441c4007804603f40a7817502a24064025836900de0e246de8387006e0be429285951dee3be411e8ef1049a0c0412080070e99054600f82231aca007c111802306d203f40a7806f07121604025818714ce147c310802f02ea265c7f98c3081fb00bc00f822301fa05440bbc0bb005a0d841e283b30df6129c14788cb05b241920a8c25304c603f60a8801f02ee0a6407e825306c203745648071085e2aec0118ff3037f165478140fd863a008c0ba801f13c22b2447480fc82ef05d4011801f044635947f98d5482a305d4011801f0446054421382891b7a3f342ca8dcb031e129411b807082a305d401180370446007c1b482f921620e244f087830f0e13842f881510ee205dc380902300860f341198093084e06fc144cac911d2094e0ba8d52837f06fc6de41758046007c111836902ea094c0a7806f01be03640708389070e427c21e84950f4a0a248a88efd0f36387a144cdc91b2637342688d9084a70be41b482530512037c0ba840300450a660118ff31b9105d617c836902ea094e0c9851911761fcc8c5870682eb007c11180e102ea109c0bd417580460da40ba814f00de0e1c24a80d901be10ec00f8223084e094c6b7417582ea0a2600f822322a203840bdc27500e105d621d801f0446109c28e40238046440414680238446007c0bd8d6502ea008c49d8cdc82f705ec144828d916e1e12144d10102f7008c49d817b02ea098c66e417b82ea007c111817b0512037c6688cd321fa13445df8d9119a90a260ba8023127631c20bdc17500461e0c78c817b01be0bfa0bdc02302ea3e7c638417582ea05ec8804275817610720bdc785115e22ec0bac223003e109c43d836915d605ec6688175070e123413a879318dd09d600f8223084e05ec66880d5088105d6111801f084e05ec668802300721e143c18f190ee2240c7d3907901ca0f340ba8c6f109a320c6b688b919ad05d645782f9009603540ba8c831f9e23e20bdc223003e109c06c817b0092320a131c01f22a2088a125cc6301c231aa011c4f1004504d602481348047088c00f80231aca3162011c02318b105ee06f8c6f15d60364641813502f30384038413580c200fc016819b03ea0ed488884cb2025008e62a8223003e0d8c79d80df00460c74070805c804700fc011410b84b2036454f4023956e316416d8c46803f008c14c801e804722ec00fc135004609d40a7810b00960da40378389070e00dc00f822305f23fcc2ca8ebf1d82092c4c68ebb0caa09341808241226a1d341fb80078dfa05ec0038042829f00dc1b482888217007c13a802306d2012c0c3806f071216040858263018b16548e3406f809600dc1b482f90f0a1e0c3c38f190ee205dc38089031f4e0c7c81180450086053c04882bb046605e40ba874d0dca0e4c062806f0dd109d6011803706d209d4144c7070e1622bc3b887010f0a3d1a13ac04b04ea04d40c78d1c84eb04d469a82638096061c00f836906ca197421282630e021e1c1c483870b0212348df42638046012c0c3801f044640cc112813500463fcc6d042258a0e2b2209ac3691bde008c13180230fb60894457804b09f2008c3a9830d097622bc02581870b0200dc00f83651fce442424684fb0269098e37f87730f0a3a6a112c01f051a0142011c023044a32cc2c88023044a137c6594225844a008c00f8223063a098c64d855b033a16640508cb7031e0ce42ca89f884c70674134893b09a90896627802380a2008c00f828d05120d94328893b044a329c06e80d718e2))) (q (q (ReplayFast.packedGroup 6 0xd4689803106de00dc72281270dd6061c5578053034a03942168e5f0b2a42d455c816509763a2c7f388ce82531e0c22290b4806b00cc01b80351a1e04a471a836f0266391c06c8dd3091e0d8c06f87f320ee3f746bc81870f0a02ac0158d950f3a0c04427413386c6147c15780d91ba504a6687803106de166428f830701be049c3758d79030e014c05d80d901ca374c3e283db086a0d3c14c8fe6806b00d41bf80330a4e00bc28f8599025211741b5848f213e1fcc3c18787030e3c6438080d901c204cc557903f034a05947db81d105e60ba45978e250fee258a099c51f0b3241046868cf906c6053c4cd4129806600d4094837f0a3e1664820837f0a4e00bc22083d9094240b406c8dd0825300cc01a8e3b1a2a04a4732859501be405c1fa412986c6147c0f7805981c2030201ac0df018e00cc2cc8059006a0dac247841b213e1fcc3c287830f0e061c3a98f190e020364185830d01c20e8c25d8fe70a9604a40188fdd207e255423787948253339467c8d0b017640947ba405980660dfc28f85992082149c017805906de00c43758aaf00a606940728fb70af219fc27780d901c20f6425080b7205a043c1748dce824f00c437391cd0fd1016606f80d905bd00d62cc80df06fe35fc68a836f00621bac5578053017603640d280e51bb23edc1ed87ff21fd00ce1888059006600d41438caf0316333c1b18c5506d6147c02591390fe61c3c61f873503de405c650812918d500d61438caf0a4e00bc5718440806705ac7918555006e0924019836b00b20c446988527005e405c19b8cef084a348c0c58c7f08e23efa019c16b06d625ec2628f370eda1dbc7d68ab9000200cc01a87350dde1c140ca8595024e3db41148073026602bc28887230e4a1eac40a84e70b4607b2124c05906220dfc28f824906de00c40b5909b095e3cbc4ac87e90b02165437e870101ca061c0ca8f190f0e2abc83b81a5091a15e4277839b085a039c174824687373acc77a80c106c607ba124c05906223d6c1bf851f0b324104293802f1aa21104698405984920c442238059091e0f2202cc39b06fe147c2cc90410a4e00bc22483c9092a110465b840900b2113663c80d7193511261cd851f19620d8c1e48c3f03de405c06080dd18d9111e12483110892313c2238c5706d6123c1bf844c88e31ccc094444d86c6147c2cc90410a4e00bc06c87f31892061c0a7854c889311241e28c568893037c06c8c470f3609621fbc54906030e8c18043db85e62bda124c3f70b3205ac188837f0a3e09241b78031095e256481f87e90b2a038407286fd0792061c78c848d155e06942bc84ef07b6091e087824703a109261888f5b08920d8c1bf851f0b324104293802f0492036402581871336053c226424986c60dfc28f8599208205ac293802f0e161c0479780010492061c4cd814f01b211362208d0484933c4c25d899b033e036406f80e104911126699837f09420f64816833d81b233f20e0c3d507ba07020bfc18b00961c3c39e817f067a1fca223c37f0a3e166482084438a4e00bc220c7ad066e002400984f6887b0dbc78c877b08e6412a212c36306fe147c2cc9041033e0b8c4cd8f95098e13341d68a071f39100e0708d88862300dc28f8311197634f484d840286230c4421280371e5a036467f4425806e107606c8c7a86230c442128037083a00dc4bd876b0f0e3e44219909b1a7e08f46a24433997a08f46614425806e0f1420eccbb213634f2188c41d006e1094188404182ca0102212c42506c634b47968caa884b147c15f8cbd1a7e12bc2ca80e109c63b5a20ec03707ee147c65d8d3d08073a841b1803102d612bc3f48595032a3b4c0f78e7c87ef123c1b584e487e703a42478bc683fb07f479743eb86de2c0417343c986de13921cdc36f07350f16599897a8623012476683111d410ee60c5818f1c4d0ed62628b5b044d0b9e1739102876729cc110439b831645a2173c36f098a06543968ab883830dfc19681b90b2e12ac17381c103650dce2e0857686ab0dac1b78d3e808b044402240b5805207d405a903a863f0ba46c881390342194c155431d86ca0ee2182c7850f3a1122180c62908910bfe32e8ad885eb038406c8cfa83130e040d6818885332f4400f868506e10a2e04f8220831312d41784129822606240f3812884a72b245708ce6808b0d9402240598b2e194c45f4045885e24f201bc5990a3e0a2c12980070a620164213831d1a5e01140c7823718a600dc676425385320162069c25301a50a660ce84270b7a001c18e804506ca129c4b6823705323f942b48f0507461d9c1858bde85332b245a38f0480b3166428f805905172fb40224059808a0a2c21780070a6216648de805901ba33b48d28f29194637a45e8826080b3037414c8039000e0be478c8fa701ca213447c8d7b00b21cc214cc70700950a2e02283650516084c0038ac91ad10a2e003828981ae14c2131c0bb046509361b286f6806f00dc3844241894e44540e980bb077619445084237894e0d941dd911503a602ec294828f0c8a19440ee842b0166105c24b8338846706842a18021159d01be1aa82f4808b147c003831d008a303c2cc8cc500de36c411b83750466393c84d816b1d0a3aa44ac86fd05123b7c07482991c1108ce0038045198a01bc6d88427033a3aa41208e0901ae08cc2984241800e) (ReplayFast.packedGroup 6 0x32411191450b2a09e2144c001033a16f40f6822906fe0974124800d0042147c2cc904100ca204c0a280490416133c40580111b160bbc2ef8105019e1f9c36d8287824209c68a280e68243294c5548aa302421a8452c425d833a166410781e7185204e42a542498bbe01241bf851f0b3241041058247099e455c15b880b06fe147c2cc9041084e0b7406880cd0b6e1f9c082884b0aea0ca420b4247833a0812114c0010b7a0dfc0aa822881a7055428f8599208206742a58fe7028608d40d680f301a508d6409878f01d5055628f859920820674006802100ca01a40a08149215205c4409917902a908a600081ed00920dfc28f8599208216f40ce820b040a133c405801105ba42bc06880cd0fce09740728c810af627bc0d282ef020a44a431d82238182039c1b584931f96412c78c8783158907b61bf851f0b3241042de8001033a082c03081ed040a06b407984cf06be3eda109c19d0a96081461481711e1d0816138854a83cf16640d681e683f70b5450b827683db018401485bd033a053c045808300320fb419780170076204c0a041e79f6e0b140e841e586fe147c2cc9041038206b41ab41c1979e3d843eb414f80c201240fd81f3101637a47d08f61056e152a099c9b7137609fc4dc412580620de481f880500a9048e312826081df0c1484f40db898a1fea03fc7e71ed20982005c0f90cfe1212000c001001600dc721807f080e375482e828880ff036c000800b1c9e00dc721837f1726149c03f851f033e03bc71b83631336053c16c40ef8002002c6888c8f01b6067c2cc8e4f1726149c03f917701b2375417480610f3621847288379004605940e881a50356219438a8753061a0c2c25d83a31fce152c06882970172021a011c03112b2008c07281c081b7000400582231c9d00060058037000232e40b58bf917ee036c7628d3b21363a7c10283b71d960c74763837912b203a44748dfe81b7166401b8cb902d6147c69d909b1d3e0d8c0708531033e153401ac4bb101100ce4058e7a8003000482e800b0a620004203803302d6035c63e403380160004203853100660a2463e81951a0200d439a8703207d00d60898fb1024612ec0f3892b1ad100ce000800b0a62101c14380d71be50006143800b000232b4662803301b231f2019c5990b7a0cdc01a400183160a1c005804b00660d8c025870b0e021c3c39a816b207e3cbc0238d47000202ac7898123097607944cd819f0a62036c0f38d0119da00ac8cd403586c60dfc28f90410092053c4b18549062e0c4c00485e3066213a440540338e161c040b5903f1a5d002e01b8035001600cc0778e35171a149c017905d0772343c89c8595040a3932077c037006a002c646803320ba0ee40938d0e801700cc01a800b080e31d482e80d71911002e01a803306fe0d94293802f0a3e166482e9041024a04cc0c380a11b2a266c32b8645205603bc2638f9503da22d41d8801b00163e741d0832705e24352099c37f0a3e16648208527005e012c38388af1e321e1409980ef04262abc0d2857909d207b400584208427149c0178d15044e081468d4133824a149c0178599080e34346e88aaf20e606940998e3a824b41742cc840706fe0d9428f83070426061c6ca899b0cae12ec26d830d09621d9c2bc8f19034a2abc0924213a0ba101c093812599f2035c6854035806a00dc092803320ba0ee482e8c9d0a4e00bc56b8213187631443f983eb1d2a0814655421386ca147c15780d718f507b61bf83650a3e39ec78a84cd116903be82e85990a3e0af421480ef0266006c26684c7219e07b2092c033080e00d4092905d080e113480b870c83db13743228fd6824b41741f58c4901ae313201ac035006600dc092836b20ba0ee402587f30e16124c380816b03da40fc25d834d1a8904967ad803500660d9401b851f20ba0ee4025870b0e020494157816b03da40fc25d8d2d19fe267c06a8cea824b474469f40358066049420380350b3205ac1098031095e1fa42ca8234842705ac1b5818b1f7e07b42ca84bb069a11dc69c41258a4e00bc2cc812501de12ec7e841ed97721fa2099c2bd00360dfc28f904106ca3edc2bc867b09d20c8c26e40ef857a007400d837f0a3e41041b285490cae191407784dc824b101c01a905d018231fc38587010e1e1cd40ca840702d63cbc81f80011a662b24092904f19e100d682e836507d6084c1294033806e00cc01a8c8d06fe32442cc8133191607b46498c4b213e106c24783631596149c017851f0f0a1e0c3ce843d01be03a46308c75029e0fdc4a341ed9596110a099c59906fe32440998c4b091e106c06f8c6106d6147c83b87f30f0a1e0c0c38753087a036418680e518ea070625d8fe70f8904ce6488c9301be31843cd80d918e900d601980350266344c1b780371c8a147c0f68e3906c608a40f781c11c560694557818f0b7108a601b8e451cb2149c0178e5f09261fcc0c78337084a38aa0e0c51f06fe16642bc84e91f6e0d8c1b78b9b0a4e00bc33981ef1c56063c83e87f30156123419b89930382103a0f6c5991cb2344c018836f06fe147c09386eb030e2abc5569073034a03946eb8fb70af213bc0f68e5f0ffe124c2ca90ff1fba44ac03a8d7c83db166433c82f303a2059432684bb048e05442a54133806600d45cd80371c8a149c0178133088238e2099c5990066)) (q (ReplayFast.packedGroup 6 0x1ec412d8110804f44d4174802705d219fc33d8267054d009e1a3834b06fe12042ba806b0656009a019c37f03720cb4143401980320ba40084027856e0aaa00cc0010022068400c8aef04160dfc28f859905c625b483085bd208242a4267803307aa009c00d835b011e022c157402784160dfc28f8599208225b4267803305c642a483081a115de39ec5cb839f004e0ca415282b703ce099c150402786fe147c2cc904121520f5402681a10fae005c013857b035a0a6413381f10541009e0d090030ffe081c0f34019800200440d0837f0a3e009c32385450a82194c00c829b20ea050c0da857a8033004401386530a8200641a3837f0a3e019c80187ff029e033c1578011004e19641bf851f0a82410432380010416194c0339003042e16fc1a383630ffe053c16781dd019e123449c8165071e0bc427082ad0cd618a400c826914060a4c2ca838d0f0a1e24377877d0a1e144c35a84c3097a17b42ff82d70ec21d743ad875305ee2b24063830b075203643cc8ce306de0c0a0eec011004e0dfc28f85410ca6019c801814f0ffe00641a382bd019e077215fcea909223aaa15ec37f0022009c32980672006147c2a0814f0ffe00641a382bd019e0aba15ec37f000200440d080270ca6019c80182cf0a82147c0a787ff00320d1c06782bd146e283c4fe42bd8b2a0a4e5648d6901b236c2144c0b303d2050a033c51f004e15041bf857b1902410400886530a8a191c32c8019068e00041058b11035a16f43a38f61044216fc1f08067065e0e841fc840112fe03c4157827b822e077604d8ac9086e36c204dc2af092a35ac06a8324804f16640134065892a30fc24990b51aa1009e00c83470696000400881a104160dfc28f90410a96133c14481dd03e204c409f80650526287c0838f61004e09ec15e9075048a16dc04d810d082201ac08180ce84f7147c8208c810c4e09ec11042bd8ce619e48548f61004e019c1ce83b280cb000400881a10a960a2409f8131027207c40ee837f0a3e410400c834b03ce24e47b09179004e029c0328ddf0ae22eec0598121055f3f646b580df1ae50aa65498a910d26292214cc37f035a45e47b080a7065d0a26000801103423a0a143cf611f4a0882045c3af074100662cc8019002200040fa81a106fe1514045401986fe147c8208011000206840fa82ab05520b0400c427f86d600c4375907284fb0754521426b93e2279413589ea84f3133c105837f0a3e01bc1ad90a907be120a13bcfc5036509b60068f8c84bb1a345494033809200ca124c00d1f69091e5198a1304fa28820e0c0f3038108a65b48229152a1abc5264235944e118c51242298d521a9c3508a4a84471acc34d8a5a8153043408282d30151084e19a83ef066107ee1e0808683db17ec61641e584e628aa0eac27f04da28520b1c37f0ae2020c1ca833482ab459c298414f85a20b342bd412d81ce03fe07081fa8107178c7c040118106004405cc53101c203746d8409984261faa041c5bd06fe147c2cc90410002020c0ce80110a62082c0a7916681070044298837f0b3200040ce8083035a0b947db87e713d1020e00880830132000429885bd033a0dfc05c812d0f1e03fc0e489e8825b06742cc8e79025a1faa07fc19d0f1e03fc17989e8825b055406640b98a62040c4f4878f0c750266000819d002214c41bf851f0b3241042de854b1fce050c3c7881313d20bcc0da8fb703da400a041c001033a0dfc28f85992082006202fc80b0199004600887eb01320dfc28f8599208216f4000819d0052020c098813903e6079c7b0805f004e435c05c812d1f6e10b422c412d8b7a06ac8bc80f7015102e62cc8001005202640418131033a16f41bf851f208204e40f3805f03e63d8401390d701720bcc8018c81020602a205cc599000200a404c8083026206742de837f0a3e410409c81e700be07cc7b0802721ae18a4213801103a206940d59179017202a41ee839703ca041419a83a307fe15c437081d5113903fe2a2804d0e920ac400e8140810700041bf851f0b3241042de819d005200640d68fb70cfa03fa00cc0290b7a017c0418019037202e204cc099002200042cc819d0a9625b41a5837f0a3e410409681630fd616f40148e9900be253c06980f711d904b604c80110002067409687ea83db0f8c07b8952825b404c0148149004200648494099802202643f5411795a63d04547869914910266000819d1d3200a400885990a9618a44b6834b06fe147c82085bd084e022c0b1805f1ec2034c4a78027113a02640f2812d072e0e8c1ff83f9075e045c30a863f0af606940eac36b01ca040c0778a9f03aa07b41c3849303f7035c70c41ed8f0a1e0c3a98f1906162ab469841d581ce348c569914682c716640d68fb70cf21d8a045c0291f6a022a02fc029002a008402f8813028207cc110917902c5034e014894f015308847b083dd017202a2045c029207a404c04583ed00320cba008c37f0a3e166482085bd0002004415f84350f3608f406984cf0a8a1ec40aa81110bbe1d0c33d828681a7147c2cc9041033a152c069825d048e08d4787414583f609dc0ea8a1b04e628b2064c04900c200a44a7814f067d0046000837f03da08a412e85bd0a3e1664820824900ca204c0ce800d0042362c17781d1034a01241058145099e202c00891570bbe0a24407810f01ca) (q (ReplayFast.packedGroup 6 0x2260d08e79011202741b287ec813b17dc2fa913505d204845b180df186902260d0854b099e022446389ed1c260e640d08e7906ca115c463835d13da152c08e80011d060fe409f90d31a41022604481a10a96133c709835d09920474000913505d2025c0458e83127204fc0f8901f035e3d8419a839d129d02260d0913505d2022404bc2e90a96025c0e890e11d05025e17482c7054d02260d0854f0696152c26784c91cf20474000808b011224e2045c12f02e2235c409813b014e377a044c687035e407c108811b1bbe04841ea82af1ce616fa041c0a11d8a1244763407fa1fa092a03ec00d041501ee353822280ef17dc041406fa36a0b6a035c36906a9018e1b288a8806f1104584401d86aa3b1c1bc8d3a8027027c07d401180c60ebc15b808880030074179801d0b2e00040ce806f12da0d2c2138527006e004403580130ca601ec2168339036e01da03dc01d0b2e147c000819d00de268c8208527006e004403580130ca618fc03f896d0696109c328833900ee01ec3d184b7036e15ec33c8151102601f404b81e680fb04dc01489e9048d01ee2938037002201ac009801d0b2e1adc0db8fb680ef050c787888520722c5408089c480df00742cb80110a3e08b40008527006e0044035801309760674213801d0ca619442cb806f02720574890878f13d2022a037c03700220004213833909760674293806b0026007431f86530ca2165c28f81d10ed206b40d5808b02f642a460f878f0b820dc4099834f047e177c11083d7075e3ce200ec001084e166403b8527006e00440358013003a3cf4000833900de072481c406f8a3e1324267854500de249c491811f0a02211c0ae891e80ef00040ce8599003a149c01b801100d6004c28f833900ee268c0af8a1f036a450a03bc599003a149c01b801100d6004c051900300ee05740da857680ef004428f85990a4e00dc0358013003a028c801837106a600040268339033a3cf403b887105d20bbc08a8161035604046c581411d1601ec03e8416803b00042138011000200742cc819d067200dc0af852700d602741c0851f208205bc0c488131fce12841c080c282bf40a40a1409d8002109c00e8001013a0d944b6409d8022057c0008339003a25b41a58599033a268c293803700d6004c256851f0f4612dc0e285bb0b5a16d433181cb0796027408481e1082604dc0b141e1836e09ac2bd415f803a00042cc8427033a050c059817a803b149c01b801100d6004c000851f09921344267853b0a8a057c037801d095a057419c892703c2248a00ec0010a4e00dc008806b002601342a3851f0a76151426484cf02be01bc00e8141016613440bdc01103a206ac19c807682bf09cc008815f02ba0004293803700d6004c29d84cf04ba129c0bd821684bb09cc2938037002201ac009815f0002151426784c904ba17dc30a8749116a1bcc22942738002057c09c8527006e004403580130a8e0974135c7ff05410976008815d006e149c03580130a76085e0db857682bf00dc008800109a20ce4293806b002614ec2a384bb0a3e07443b481ad0356400c2e0807706e202dc059834f06a6057c3c78133153a022c25389c2826709ac099827d0a0628bc1398a1c82bf00042938037002201ac009804d0a8e02cc0a0801704da134419c853b0ed2133c82e86470a86085c4e183fb07e2057a10bc217014211d476240a1892a124c766406b805e2fda009c00120c21664000801f00d60e0428f904100220d94000801306e219ec854901107a60ba4250902d0fd5004e03580130b2e127a009c0110002004c213833880271664000801f00d60e0428f8013002205740db8578802700040098599003f06742a540138b32000403583810022147c82083710cf642a40ce83810022147c1b8867b003e00dc802836504ba02cc00990110141097600881d1035601da009c00104da004a050c0a1048f39f406f8d88802700043d8801283cf029c20a415fa2223dfa051c21d058a0b0c1b9406b8002067403540a18fce0512035c001002201ac2cb854b20a6079c05187e7006e147c53382f306720474820867321520d2c25d8e79014203dc0458139026204fc0af81d1047e177c8bc83af014e3ce2051c51f000201ac2cb905305e60474820854b06960c7c7418939026204fc0f881ab22f2025c05183da842f3b4c06f8dae84170e740b142079be2035c73641e78a3e0d0c29e837083bb0ffc31040818102077459b90ba83bb29bc536868d14d503de1518145011501ae0008427002206742cc811d0a3e152c1b8801f099e41841b290d7006e1a142db83390ffe12ec035808b01ee057c083810d048e1054098813f02c7029c1f2415f828a28c409c89cb03a2057c03b40f7816609140a2408b8a6239f40608b671cd901ae17482a680cf043422b401180220d94000896d00ce0dfc28f89c880cf004400084cf06ca082c1bf851f20c216f432288a9116a42a4379801b121d009e547825d152100660f88131027e0a2a009c1a122f9004600c84a1002200641bf851f0b3241042de80010416009c171896d20c242a4267827907be10c4037814f0902006c00983a102c60ba407b88131271009e0008011003216f41a3837f0a3e166482081a10416009c2a58b110cb2191c2df83df14e6120c005891a804f0dfc28f8599208206842a280270666) (ReplayFast.packedGroup 6 0x27c22f84d1033a299c30b852112ca0ba400f83a30c52008c0b2803b0b16001c19b8cc3216a351201dcf0101de3bea011c19d000203da00fc11713260cdc041800701962b743bb8c16802f007c00b80230021009e0e4814313a617941d2402381ce06740138fe70076008c138403b9ea21e3c16487c504e1009e073874904e2186c30c80239eea03fa00fc017033a004400080270076007c011816500f642743c1878700ca1c0402380ab046640fc67b80df1aad01ee6b090b519c1008e7f3838502863c3c14b80d1055d007e2c58f011ac23bec7618ce1003e0dac06f83f30a1237340118e228077191c026803a804f3bbc6a780271d6100ee25d819d05d2007c2c5909d0f061e1c380806500f607d44478087163e00ea03dcb2d03d5019666a8cb71cea336a01dc1d102820b1c4b8401f9e023bec5b38ec2802f0004008829d002e007c086819d1e7a0b9417782e90002090c0e4810302863c3c2f2878d02ce0d042d880d31e8601ea00fc011002e0ba414a819d000212ec3a48619003e040c032401f9e7a0a5414e810d0ade06ec2ca8115210d005e0ce80010022040400b8339012e074447887a3016200ea00bc00100220a740ce8101002e00ec7f389a3003e14c4053819d134600040888531033a268c00085b10b6a186c4f4809903e602a40e88885203e084a00fc29d0202165400f808b022e03ec088c78d0cc6050c80985ad11ae084a07dc1050b6216d430d80cf0fd63a6407b80a982de06dc46b80a9002a084a07bc1d1203e274a045cc3f092a124c77985631aa1007e14e809d022e041400f8f510c363e843c68248803f033c00f889c8077000414e819d0202023c25d85450e92186c30c82b106ce00ec298808b014f063c2b7408b820a019606781548077165408a838b022e1e140828753019e2274186801f9c6619b452a8a3d104626d200bc0010022067432c8647011602c4588854d1fce268c1318521003e05bc07d800100221964323819d0162268c14e810101161534290801f02de02240db82631fce2c442ca8065091a041401d8016803f074444280a6802f06744d18fe70c8e196400f801702de0222032cfe700020a7408b80f702ca0192058c0110c8e1964000829d033a040425d804d0992046c24681050212021c05882930222304406f8b46816312ec2ca87fb0161021e0fa888f207a021c8cd82670732087c85440b1899202c410c81118222017a08dcad3022e045406582bf023607d444780bb23362f2c0874115892a32a408a411b88ea33142b18d46822b2ae404e4101895a470c3a3408b802206741a183470a8a2c440458263020205bc07dc0fb05250406275829281f742bc07d829701a2033c00a80f303da088207dd013054207b484140f780020a741c281431e1e0a5c068827a81973b8c2488ee881931624757408b802206740008595011619642a2828916220d1c1a1829d019605940b781b700ca045c0828109046603241c58783007607b407b80c301f635ac06a8c6b216a33ba07dcf1915920364671890718bd03de06780cd215e0a5c12b800d170100ee064838b0f0e1c043c180150076404c066829701860b4c110882915c639d457340cb833a19642a2828906920d1c1a1864700020a740e88385110a069427580a71fd2138413d848d01920e2c7cc80c281931c4c06f8ca881872b246df80d91ae1029e80f8066811719642a28289068e0d0c000829d002e027408b808b1e86084a045c09d0cb215141448117020a0d1c00f816521ba022c06780b0813b12542498eb281170a5c0a4800d00ca045c08280cd016102262798066802f005400b901321ba0a5c06880b080cf07b460e8334803f0e1427580b08023007c0088365033a39e403340278ac6333200fc01106ca0224000819d0a9639e43cf854f09a213242678523004e0ce400f808a808b087c022401f894e007a013c01106ca06742a785230a96133c26480010f3e39e408e90d70112009c090808b8116039a04bc1b70195022e253911515da114413286f3028a08540ff40278bea02cc0f482b504da1bcc48740118002009c008819d0a96134426790b7048a01ee0e4833910e1009e0ce80110112152c2688339004e000485b84bb10e204f403d82cb01ee0514003853080f7048404e40278a96133c00090c92386046a00fca3f00f6290c3558a80802306740448097003e04742a58e790976134400881ed002a000482a8103021a033401380e717ea063c373402782aa22742498595004d00462a584c9023a025c000801121ae0b940454011812e0bbc1728f6121ae152c26784c91cf2000482a8089014e04fc0988743020e05d40088e1310e9029e04b808904da0b9417790d70a96133c264810300be034c3f5401f848a133c00f40978112025c2fa85f7024230d407080e6812f067404b40a382463d34024829e81431a1c340820f0b56046a04fc1dd1e75025e2a584cf099239e408e80890002435c04b88d703d204f4045809d02420b2c1688145153a08a41098109019e005481e87ea813b18ec07340978a96133c73c8089000207448788097041e0b1c08d812101ce05140ff8f750259025e000854b03a243c42678089013a04840739145099203240964089811206842a58001216e133c268913505d20ce404b809f02720aaa04fc87105d224e404ed1270235))))) (q (q (q (ReplayFast.packedGroup 6 0x3fe2052c0010bad028663c890719f902661b081de80fb0dac03e403b840e06c401d409186c2244c83d408f83f207ea03ec36f233d01ee0708a0480e7037c201406792aa14ca032d0a10fde3fea022c337061200ac05d8275077e20bc1a18319082e005447f8330807739b406e8d96805f03cc12b80ce804f008403e4023800e0944723401f8cce3d2c269831a802f06741014011802e19b4249858d0a4e00bc3458001004e007c14e800f094e043452a868b00460a041378a29147a1794008401f8b1a0004013801f06c61a2c22f803b008a1a1c30e9055043a3cfc2a482b9154202641c1833710e101160868120807702842028a82804f1a2c0328045004d005e00b818716f5009e34581c300ce0aa200bc595003e00ec2498001002e3594253807a802f000400f8493007616541b1868b0f3e01cc0478e33002e268c10282b1001a259418d4017892601cc345802700f6005c3a48105069e186c0678e3280f734ac4fe40738a96134469589fd021a27ca01dc595003e00040cf8493007619b4032845f04d20d8c345819f0f3e0ba4336849300ca008e52a8109020a26bc4da822f0566024416b87610c5a02bc036807300ea28a4544898907f2008a01dc5950926000400f8527005e001c345803b0c8e01ec1b1819f0f3e0294053845f0152037c72e8d55095e334a054c0011b0633d42578c70814f0d8c01583bf202e02ec0428947181203f2052c2e90d16045c0cf8100813f0d9432e819f17da39e41a2409d887e2572032c68b00ca2a4c16a829d21e208a46f381d081331874340861f053d025e872888080cf0284114406595264154524404d894e13f200fc04d00ca007c0338cc721363522033c01f00ca01340338f5b18a5019e00f8065009a025c1bb866d00cd025e0008d4d2136332a026c68b0b7a003c032801f00020132032c01f0d1616f400780651a5d0226034805e80cb3aac0008eaf0cda0dec71b80c900c901e606e8c60803f000434585bd001e007c03c8365011201ec2ca8097018202640ca911b19b212bc6ad40999926398c2b18d14812f0dac2498001012e19b47d140979a563efa044c61d0d020a74582407980f216546588d33095e38ea03dc3650cba067c73c87ec80f30dac249859500f2276c336807b0112022e0ca87f28113326c2578d1c80f70dac2498e251a1a0e24236878905220a14052407986ca1a2c32e8bed1866067c174861d09b2176c09040678b12019628d81a9193e1ef42b24045853a2a4a00fc5bd0d16007c0078001008a14c4032806701c23312032c0e11d51013672a8065191d011634585bd001e01340008595003e011406d838d0f0a22bc02591891a56063c2b18d0a808b1a2c0268ebd07161e143c388af0e02011463f8079193640fc68e407998fe05ac64d40459c4a038471c401f8002003c00f804500ce323c665881b18a5019e7ad8e5500cb158c6884045995a38dc6978f171d5d007e007804500ca0ba4000829d003e04140848067091a191c32c807900f60bdc174801f020a12340008023071a0ce41f787850f061e1c3a9870112f6022464b8c9316323242044c2e9033e191c32c830d0976268c7f380cf0f8a033412b801500d20cd40f685bf09da06bc0e88165207e1034689407b9d7a0e2c3c18f191e4201ea041c1a902fd01e6000801f091a02240cf8023071a0ce43c2875312f601e479f8267054208ec0b9815b02b2084c1b389a309762ae203cc01f091a074404181a5235243ac150820100da01e46258c9319222a6463a407982d21fec2858aa5135a28e44d98a510bde075c048807881133af41c587831e3201ec04484af067a34c2044ccaf010f036463c4083937e27744ef407b9c7e34344838c8a80cf00042ca80c90b12332c7ad8e5480cb0ba40cf804500020402026cc3f013a124c24a8d5121363962022c001008a00ee1b1819f05d21e7c01d4045801e00040cf82e90a962f44340803b824202cc15540278c42299c30b8964803f2b4c08b801f0d621a7c552401f822e2b4c52a869714a1005e2a282b10e91004630d82970cc5003e0ce80110002005c32e86571aca003c0228289003e0bbc013401f833a0d942a685211346195c1448d650cba1914000803b003e235c8bf87a306721bcc1ea8067002a3faa022c0171aca003c000801f094e3c1200fcbf515ea2ca42b18c44801f004400b86570cba067400f804503920bbc0a18f0f0682059c0079112808b004400f8f3d052a005c32e8001053a0114298819d094e029a022c5390cba0d942ca808f094e040c0838f671e0a17ec147853f0746112c14f8367225611e200fc011002e195c32e864506ca06740008101003e268c2a68521007605bc0b888d70f460ce404480150012404c8898c28807707440a18f0f2352102c614401f833a197402684c9008a00ec298801f03a204f44f4401f8002040414e91a9003e129c569403b808a13240268001033a04042ca803b03a205c400f40458cba19147a880450f1d00ee000819d0b2a132402681010cba3a248d4801e8047290c53f86991505007e32b865d00020a74253856f022e2a7400f8aab18520eec14781e2803f08d40ea81e4802f06740008011053a005c2688f3b0c42027c22f8a670c2e14844b282e9003e008c7778d4f1dd6333407b81a902ca0492011c00100220a7400b8f3b0c42) (ReplayFast.packedGroup 6 0x29677b91a71aa501ee03e80ff076e236c210833708ee188450380c3091a3efc73f807b1a56037405240ff80fa0cdc79d88910089030e26384cd076e0d8c0128ffd1f2902c647f834f0661028e01288cb00122c348aa409b861e0cb2041c083202e026a041c07d07162b243c1877b202e030c6b582af1b762744677407b88da2a2c69540459a463a4c0ed8e2a802f16f400540038006005c022406f8b3a2eea036c63500f5011602280ee80b31ebc7ae4013829e004a022c007008a016424a848f086501660228001197e31442c8836f000232fc146838a808b011402c4065800e330202cc0070839011602280070f36037c63340459886001c6608c51197a162c058401780da000c00b40378cbe096c15040178b7a019402c8017006e16442ca8cdf01be31bc2558044806f16f40328059002e01bc0418c59014600da041c00b0106028c1b7843b01fe107c28c88bb116e064c56087070f0a324c48b838b033621f42cd8c3e81ff2b9c28c8ac1192604d447040a3851a429a041c00b15d6335c051848f01b2320c09a87c9192901be02c801719ba020c57890a701be1e1463888af01b23fec6428135192d00de62b800b801600da00bc00118b603fc037819f06de0d8c00085810b2a33840f786531b22145400b84bb192e20240c581650f8e06948b5406f8002020c0008af1091e037c638806f0f92325a07fc001019703846534083806e3362039c073192501962de80cb066e01640328083224a037c38d8c6e81073cec041848f11c1020e07f8083224903fe06f8c6080cb0cdc7b58275008a123407f8c5900ca312a07fc36d0e36325407dc51b09ad03be06c82588197155401b40b1a14e1e0c039cf190352432c58c405980b201ca051c0df18dd01ce21d807e80b310ec412810a800701b40018058807b098431180a2800743340018073014e0cdc01e8f3b01c202961b680a51a1500f61b680b100e1000e8668002806f0cdc1be87ad07b212843ea832d001200f455084f3062e16d41a388cf090203e43419137016e20ca001c0730b7a146c19b836d01960d8c80b8f3b0b162a2c00180371e423452001c72b01be000c0fe8ce481970db421d858b019642e44838d591a4a1472065c43b214e1e143c188af1e32012c483818b0a3a09d468b407380e6001c07080cb1a3e160c687827501be33aa065c00701c2161c28b836d03b603bc06582751ff242d45d787890f061eec78c80df0ac22cfc3ca40cb800e2ed45d980ca81df001c5c48b8b019501ce00380ef01f601cc0038555033e03fc01686211e7613448b183e907fe364406f87a11b5e33ac59f80da81ff001c06f8ceb01fb076c6bc40fb800e037c6d540ef800e00ac05d83bf109e03ec8a880ee81f7001c06c80f79ba6076c67f405980da016407b8185015203ec00380fd1e760cdc6048c070346036c2ce8edc81fb00b40038ed901fa3bf469280df1b9103f624780d901be3f7470f8dc901562ffa07dc5bd01f60cdc07e8363202e03fc01bc37d065a00da07fc0ff01be360a07fc03103fa037c6e240fd806210ec6208e6701b607f47818efd09560df469283d9205a030a008c0e70022030207dc0070062476c72540f781fa02a42de8001000e00c407b80fb020203fc72481fd1da90406018836f0fe61fa4247816b1cc103fe255800103ee01140c580df1b0103ee01880fb03fa2e845ce80db1cd103f62de80a90002001c07b80fd1daa123c06c80df1fba38146d580ab103d03f607b800101fa03fc06c8e1a81ff000407b80fd01f60bcc25583370b3606cc1bf832d01a605e207ec00100620dbc06c909f01be1e0c78c805301c20394038827500be35ba07dcc39186e036c77f40f78002001c0058bfd1802036c76d823d01df036470240db86de12542ca8f911fba037c094400b8702002c19b832c81a70344321864f099624fc405899307aa425a02fc37f066e0cb406884cb09a6202c02f83c722e5034619b802d16220c5c0198347005d01a61e38069127e021e0cd8435005e12cc3d8405980da01640698d5d000e021c80b80d081a7000406f8cf3005602ec1df80d9109e341a02cc05904a2346406f80e119ea09d469440d181be33d2067c19b20e1016602c80070b2214640c98fc1102e01ac31486310412351202cc5bd066e0dfc196800b04a2037c02c80cd86d646ba02cccf11a2a09d402c400b866e06e41bf84a107b21f5400584e9016e126c88540cb80620dbc3d2859121662ebc3c18f1901be1e52050cd090002341a043cd4300023502036c06d010e322c62780a1103632d2050cc8b000232cc7fd870f091232cc0c68c8a810f01b40439031014102960c58e308143029c686408780da021c0008d371e5a38fa043c9d5009622bc3c2870b0e02021c38f91d11a69021e71e87a51a1901ee31787df05fa0bec3ac406d810e01ec05280a101c20db40368bb11a3a2eb4018858b1ff242cc5d784450f0502860658001131a012c38788af09121e1407080a100e1032e0708e768163162c448407b810e01ea052c0e1193502863d2859103223472043c0a50ab2021c0588ff90f063c6406c80a0816344d431480b10002154c0b280c9216a03642c88df8819334d40c9859110863f02058c0d91bf502be627871b1965029605280df1b3e33a4054c1931f85029605280df19d23194053c9071fa6)) (q (ReplayFast.packedGroup 6 0x11e06f8cf5078a356c06c879b014100360c280df06de00c43758127030e011c03185950b020144003800d001e036471189e71db900361b78127030e0bcc045800d0ea608aa031c36f157244ac85a8baf09760e8c0b280ab0f2a3c3c5af80290109011e1b780310dd6242c072909b01be2e9c6c180db01760f6c73540259aaa049c028836f00621bac0c78e93030e30bc0c282e9004a16042ca800d1df61d4c141402586de44ac85a8baf00ea1e5200cc00700060bdc1b680191ff2162c3c2912b013a029c69e401986da000c17b8ff90b161e14895809d1ff20db42c5912b07463efc3c387010f121eec59684bb179a01440538d13003233bc564807501ba011c69184ff1b22355c56689e71aa1006620c91c4801b00c437f8715207e460c82c40098e52000e0068009000632bc00c8c4f000202a465940198032313c65a858b06da0094645819d0a3606a43e3818f07fa053465b8493012d0096627836d01f500660578cb48013000c0068009003216f403580070002018c2c8851911d20092035c003001a002400c8065188601ac0318d65000e314407d8c8c80d70194003871b18a1018e0038cbe804b2b0464681771592319a00cc007197500262de8003001a006446d842100120cdc23b83b706c223a4012870c80bf146c8af40198032315400080a919a1006662a805f003233446358cd306da2b8c28d81a90f8e063c0c58ca1192213446c8858b209233545648789010e1eec4408cce80bf006480b8cd08033334c38d8c54801b003400185bd0032001c000805f1a5a3a8c5d28001000e22ec751405f8002017c75a8d3517ce129c1b78063131a0ba486285951d821cec32a827680c70dbc0258fbf0b2a3b04179808280bf00040548d31032603247e0862906d644546998ce9008b279c5644019801a000c2de800700020064022805f1a82064c00380011a8201740358fc080bf011425383b706c2001c000805f0326300c591818f20c601c42658a9680bf0dbc47483b706c2001c000804b0e0e3c644858fc31c0a03a47bb8ed4808b129c000837f066e11dc02284208033001c00080191a7a3b3c0c9836f000e00047e08ece8033000400580191aa603346a8401986fe0cdc19681b9001600040548ef100c6061c8ca818f00e20ba413a8dbd01aa3854024805f01a203c407981c10032134c40980b7221a0aac15086071ec9018e0008c2b184e00c41b7804b1f7e41f43f987e91f1e1c1c2c08595015a12342868f191df22abc48582f303662b7c2338a450d6e291a022c009005a0cc42748f871bc500ee24c8bea801b16f4001800d000e011401d8d3717e23a941b78063094e005c6d080dd1cee0ba404f85812189018e69b836f235e3afa01dc5bd000600340228007094e018c01d8b0f1a5a005c6748ac901ba2f2468e403b86ca129c01d819f0cba115c0518e788077076c1b284a7000e01ec0ce803b029a026c00780a38b020db40e790c481371bdc4f3847880f7129c71284fd01ba35da031c063219a34d2031c58b213a1e0c78c836d1f7e061c85a8165155e069403182e9218a0744254859e80c70db42c5898d1f7d011669880a71d6d005e25383bb048244540e9860904be02ec4eb88cb153602cc27e841100c63c141938fe8801b000c0068017008a0176214849910a1005e00b800c804703d47b3400d800616f40068045000e01ec01190cd1a85008e03e85bd00ba008c00388e91c0605dc06a8da880bb001c2de88e900ba381c83980d50e2a36b445781771ff6392a02ec4a706c2161c04d814b223a43140cc82e900b9026e474800701ee41cc78c87830f4901ee003804500f6350c6a08d652062343a03dc045000e23a404d807b1aca05dc70280d51b55026e4748ed91c0e035411b8dac80f7001c03d81db1c9101ee4748007046e03dc06a80fc808b001c7688d3d008a1c6c7674045800e2fec69e8ed11e2e39140d185811515003600185bd001a01f48d740119e7e1a1a006c00d0b020044022836100f60edc210833708ee052c004809b0145009625380248147162c0df409b8caa12943c880b1218d01ee5f68c3306a2133403d8421066e281c1968e12808b01142c58ef68117026c1c340458b0201142c585951df5011619b83631b2207bc1758653098e148c12a89931f2a281c18a4011801a01141db88db08420cdc23b802d140e004403880a50e161c0405191d11f0900462c0807d018612342528011011638ba052cc7f01ba3602051c58b1ab9026e3c387010f063c64557903f034a059417981d08113162c2ca8d6080f7026c1e1404580fa01140528070808b0cdc79d8089008a00c403d804b0e161c042c583d08113162c6aa40838e161c043838f190062430a03dc1950b163972006c00d00f500960128a9711962c32006c00d01060edc210833708ee2b6425380a281073bdc0538d52801b0bfc03e83371e760e247df87830f0e3c6438080bd00622abc81f8baf00a606940b280ab01ca0cdc0cf836305d203fc037808301120744087853b06260c5c1f3800d00122f4c19740bd8316344a044c2e9066e3cec80b819f1d060a9c059825b0202131c7be8089042a02f4082815682030cdc1b183130aa22f541968996811313342638f7d042a02247ca40ff859615cc32982a680df194c037407b80fa01ec03880a500fa108401681f71f7d) (ReplayFast.packedGroup 6 0x23406d800d008a1e6c051802501b2033201dc0d70229009605d81d30776009401d88d3016611f206dc00d008a02ec00080cb01b604bc01880f901ce028a07cc0d701b235b408a80cd0e2a411c4578ffb00f1039e00680cb008a036c1bc80f9019a106c07380f181c20452073c0bf01ce03c4134855900f2051400340f9801a032c000812f029a036e00080e2811b0234006804501b603340008be70b36050406440db8176074c25383bb0b360ce4508408d800201440228339025e036c04680cd01f21e6c06c80a281f30be4071804501b2028c087898d009603e4383410f8ab2417c03c408d8176074c25383bb222a275c4658417011a1adc05940f9819614645c1401d86ea0072067c3cd06ea3c64481817d13e902d62de82e9016a033c08780f91025053e17b882a808b000402880e300a203140a88051070222ec383814f094210a4022832101b505460a880510189054602880cb025e014406a80a3029a053e06f80cc829b129c1bc88bb03261c3c383873d1e322ab40728f67049e409c002891708c211ac0a683db01562e120a6c0c90ffe26a450081c71525019e0338f5c82973e9c4818935037a40fa0a4c6330c6e03f20a2c4bf098201e2034c0f50b7a01a20a1c5190326205a0a0c519032618c42c78816827f02c409386310b1e2daa09ec0a111aa41ca09dc2f715a9007e158801e82733c5c08441379e2e01d209ad19d0229009e260816b0945007e016801e8037006c0134069886a01a43d8402f901600ba099c1a90f9d04c60838e2d013904be08586ed01e504b60c781a90a360602001c00302a902e600180b88253000c58141278006173a092c00322a5048e0018b748243000c5b8411f8006308208ec0031dd9046e0018b76822f000c60d4115800614c2089c003182904460018c0c821b000c58b410b80063322084c0031ca5041e0018ee6820b000c6da410380063b82080c003181d03f60018ee481f7000c76f40f78006331a079c003195903c60018bd881cf000c5ee40e380063ab206dc0031d3d03360018ea88197000c75540c980063ac2063c0031a5d03160018d988187000c6d940c1800636da05ec0031b6102de0018c688163000c6dc40af80062d1a056c0031d5d02a60018ee8814f000c66540a580063b8a051c0031be502860018d68813f000c680409d8006383204dc0031c1d025e0018dd48117000c5b940898006382a043c0031c1102160018dfe8107000c76440818006369203fc0031c8501f60018ec480f7000c6624079800638da03ac0031ca101ce0018e5680e3000c647406d8006393a035c0031af501960018e5480c7000c676405f80063532027c0031a91011e0018d10807b000c6a34029800634ea011c00318a5005e0018d4a8013000c6a740079ff61c3c39e84890e0e065c28c81130436409c48b8533034e01b2001c0170046002400185bd000e00f425382e9060e00040cf825f0cba20040a68bc91d0603fc19c80b301022b246394007807a00a400080651886001c5968bcd1ff232ec06f84bb0f06018c6334029800201940148007165a2f3465d80d9097632340438c7a807b001c3768cbe802f008c0048003007a0034028819f002e19741188801009d005e0cf82e913ce01f407f806f008e1e143c487830ea61eec186830b12f612ec03191c9074e162c00b8ccf00be3352031c2631922325c0398c4a807b00240018023007a0034028865d1002067c0a6804f80fa011c29b8784808f3fe41c38cd90926338201ec003001a000c02880230012000c01e8259009e011c06c8cd2807b00240018bcd0079013e12c80d901aa31aa023c36d0b162cb406c912b097611ec648403d99a6036464240258cee00ea011c009000616f40128023008e0144217800110ee01f401e80c1189a329c0738a9d0a3606a42c68096807b0d9421788770002013c0078581007a063c89c80dd188d00f62178f291bd200f413083830b62038a027c42f10ee00040278063009a01e2031c3b5098a2cb4670404f98ae0b9c649404780460024001804718ee03042c9836b08460004653851b0f021c7462681a91cdd011e00480d704b1008e012849d008e03d401187e7090e12147f28aed07da0a540274047804a00240018051049a1c32014c00715ad009600180510012000c0128029000201f402380cb19a5011e2c58fbf2256005c0c78ca0802f10fc00b40298f3601fa012c0090215006621483650076234c7a783bb0031005e17b8aa71ff1002600480030b7a0094028800100fa0d94035802901123efc1c4912b030e1e141d185370cba129c7f28253046e02ec147801680530144000807d00d60d9406380312136049c3758187008e09fc253802900e2003c2c08baf225601d403140719cd63774113842f22121e12035c59d0419011e028800100fa049c84d84a7005230f473183ab001e16040c790c505d20302014c127030e0d945968ff909761e1488480a31fcd0096004800300a2009474083650002001c214849d22121e147fc8d4311a600ec44b8456804b0dbc09380511d020d94214849d100244243c280c50711006644b89768013000c004800d80020142004c009000616f400c8025001a011c68c805101be33d4014807d0f360364684402981be33d40148089116203846944029817600a455c912b09760e8c131884f05e9))) (q (q (ReplayFast.packedGroup 6 0xb45e48134805b00143768104805710bc79481d3222a37a414b878e804f006c0058027026a001405e8559005d009e078801b0062002c00285bd004e0394016802b0cda00cc0d4851b1e2e28ec846806b020a160400740338016006c2ac88251e2e007403c402d8036002c1bd8555000a0f6c05d813305d6061c01940278016006c1bd8aad0e321c44013802b05d61c54457804b030e1554002802d0067049c07f806e805b002c00d837b155a1c64388802700561c54457804b0aaa018421c8559104a2184344806f003a2752015c0050162209400e80c8804f106c563401b800a02dc07b800b004e03a412c881b233a006c03840279476042c28d81a9000a02dc1bd805712a21c74038915101e6053c8ce807b003f097c08a401d86f6146c02289068017002c0128007003a0294003801f0776129c376811d028e2ba401d809a803b001c00f800b003a001c05680d90136426c03280e10037156408a400b800e006c06c801d000e006c00f802b0152437c052842120e6020c38b87011e4e05dc005401f800a030200dc09b000a2094060400b82d60192002c007003600dc002816b00163fdc08e400b806e009a002c007006e0014013811c800b00cc01b800700ca00b408f833b003e006c01888bb0326146438787070e16122439e87710e02016400282f906ea00e481183930e41001628c8193000e047c19d80830016108400280a480730dd417c87070e163c643b887210e02242c811845b1e4e0aec2348095079e054c0b68750806f06a400f4033803e06a4013801f000e06a408e86ed0159007e01b8a3b007200dc1bd80330036007c0714039806e037c0198a3b020623a406a809c806f00cc003811d0dda009406a809b11d2037c052400b810602a486f800a804b009405640338066009e00080df004e0292019c01b06f6219438b877501be41bc00f8027019a01f419b8f3b005f3c5c0364027844a004a00fc865100e1c543a991ac8037006c07980df072201ea00ec007014d006e376810b01be01ec2538a4f002b2f24009c0dd02290016070862f0c6a3c645c180d9155a001417e82fb01da14b40c14007804a000400e8007013a004c00f810515fe03640814013803a0004003809d1832045c012810706f2004c08580d90206129c3c981310211004e0008007003a027406a8104800f007400a8193000e009400d8013004e007406c802e804f04040058026805f022c04b825900163dcc042401b8326009413a801b0026001c1c0802f0096036438387710062128408080bd0016016c03e82f906ea408c06786e4805f009413a801b0026036403d401b8026007405080df010d001e003801d002b004c0014007800e009400d82750026005406c8027806601ea003c025003609d41348013003a02240918121010e025c1bc81290982001a00dc013003a006c00f802181b202f200fc01d1591006e56480a08027009402e8025076e129c1b0801d003e00ac05d830910ce11540e99113221e1bec147834f06b2008400d8793082208e405986c90025007e01283b7094e00740138115005e035c0cc804b0e1e1cd412c809702d6130400f402f8332012c3878489005e009401f8361005a210483184cb116a14640484027803a0094017803f076e0d8456c86490c52237c21590651592009a017c11b01aa02ba00fc0d7014204ac04b4015877e0cdc015831901760c241bf8275105e023c00a90a321f5007601288e9104a00040178025003a08f447488250002024c1c0843501ea122c11e80fd008201a42c781150292050a00ec02511d22094000802f004a007c19b88e9104a00dc34584ab05e6166c06d8039003a22ec5c2870701563c6448580e5222e03c201cc07d022203ec45b8038806f007401b805300f9007e01288e9104a0004017801f0326009402184ab05e6166c01f804b0e1e122402481b30c520154018804b0e161c04387848900b3146403340558c5201c42608f888093007c01280430956166c4748825017e036c0c9851911761c3c39a873d03b20234828807e8087007c01288e9104a010406d81411e5a01ca020c0fd00da163c8db403780aa0be401b841b01be030a01bc0df00b202c2019c07d20be01b200fc02511d22094000801f005f041406f8102803f0094016803f11d20124000804106fe06e4196802f09560bcc2cd80430366007c1a3834900660c6426989ab0cce03ac339857b0dc2181c8bc403391d221ac2cd82f3095600fc1d683bd00ee26ac2bd86e101d606b4899402f808200944748825000202e41bf832d007e23a401b80d10066134c265802e80830094474882503261464069859b01b6012c387873d03b212ac00e80bf011a01f4070804102290236025870b0e021c1c78c808d114a044c0a580c281b7036c03d4041809622bc02040db81be02da046c0fb00f6012c457808c81a70094474882500020154029809381be04fa02ac08101be01f2029c519032603ec03d80fd00962c4c2c78fc680870bcc25583370b36034c0d9404180621bfc38a805300aa03940d283db05da02ac020403783360ba458881f109a600dc741403980720dd437f87150ee640fc0218aad2046116c04980ed08ca0b842818a48811b1c5455687730dfe0dd4793902308b605942328a74804f01ac01380b680b3163c48b863100b1011638e814e804b) (ReplayFast.packedGroup 5 0x27ec00889b68053009406f819f004200a473a8767089d00be00e800b003e03c401780251cea1d9c141402f801603c432985bd004e001c017801b02d600d46c8402f86c606842688621132e154200ec01d002700bc01180130f3600c2017c0d9002500a67ad801a80270064014802f00a2009457f809900260082017c019085221dc014c0190052002c4008115005e008c3cd80dd004100be400803a805300bc004849d08521614376802506c200a422b402f805e002c02e80338dda0092018c0df004100be000801e805b0c243a0801680573ccc8458766805318a40a1400380060492013c0030219009600180c68047000c04f40218006018a00fc00300bd0076001804e8037000c0234019800600f200bc0030051002e00180168013000c00440078006008a002c4a7152d000e005800300360014003824d00f5001e00d80030016001c2aa8005003a006480b85630199007600180050016093400d80071f6601f2002c007000a02dc00e87170eea007c00280b7003602f4003800315e6158c062401b8006001400d80d9014202dc003801d0e2e1dd44f3801fa0de020200ec005016e241c003401b803a006c077401d81b2000c3cd811b01761284003837b03523c5c3e78097031e02d408a401b8f36000a005c00b0036000c002810500a22bfc071401b803600bc003401b8016006c001879b01b2027200dc00b000a0412005ca3b000f000c00280070182006c012800b014a0eec21484990a520142005c007000a0304001879b0015006e0018007000a030457f879b014a002e06c809a8007007c00d802120e61c5439c801d0006002c013802b025a0452015c00500d641cc38a88af04be00b2013c01f003600848398715115e0074001800b01ae045401382ff0059009e0188005005a3cdc12f80c48043000c013801b0042002a00ec003004e006c005801d00433c5c04b401d8036009c00f801d000641cc06c87150e2e01b445787011ff6040c01090171d0a01f2010c01b01b2000c03680311e6e033200ec00500420282001c01f004e006c018800b000a000c050813d01b2041428d80bd1aca04ec0624003803e009c00d800b005600741df90e9000500be51d8102803b0dec00e90730846036438e80cd0a361e0200ec087003a028a015c02700160eec0178a3b013a00ac09a402f8776035c874811480570d9425c865d0a69007e0058005018600ac07d8a3b020e467400f402b804e036404440278036002c013802b023204da015c005004e030c01581150036002c03a8ab3077e158c065402b804e00ac07080fa804f00ac013402d917604e2015c00b000a23a4253802b018a)) (q (ReplayFast.packedGroup 3 0x2c019800d0032000408a80dd0042035c00e40018002007c005800d00320d842de8027000e2b641db800511d219242dd9065003600b40014001802e008400880090002002c28c819311761c3c244800d0032163c376852f209e009200ecca30045005e000800b006600341c880188023003400c84a90002002c2de80270dda0094008879307220082008c01b0002002c2608fd1000d0036014800d003a007c00880170053009406f80d900422094011401785ee00aa008c0f1005e002400e800b003e001c01480111e760cdc3bb80168023002c003801f003a00bc014801b033e05ac004866d08ba1ddc0c58017066e) (q (ReplayFast.packedGroup 1 0x341dd8018800700140018020800b00040068019094e2ba42de8027009a02ec1d5819d001e3c140e68f068007003400c84a700020d947f28ac88003) (ReplayFast.packedGroup 0 0x4c00680190002129c001802101aa005401140038006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31511 : (runProg 6 (evenMask 217) (s31511,get4 s31511 0) p31511).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3959 := (m.poolC true [55] [4, 32] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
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
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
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
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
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
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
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
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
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
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [24, 58] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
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
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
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
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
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
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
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
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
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
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h2 h6 h8 h14 h21 h24 h36 h38 h52 h72 h80 h85 h88 h108
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s31511 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4094,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1357,Z5493,Z1357,Z1357⟩,⟨(R u108 Z2264 108),Z6591,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R Z3075 u44 44),Z7364,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z505,Z4358,Z505,Z505⟩,⟨(R u14 Z1512 14),(R Z5784 u36 36),(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨Z2429,(R Z6774 u68 68),Z2429,Z2429⟩,⟨Z3258,Z7703,Z3258,Z3258⟩⟩,⟨⟨(R u80 Z810 80),Z4540,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6108 u71 71),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2652 52),(R (R Z7060 u71 71) u104 104),(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3353,Z7848,Z3353,Z3353⟩⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z4688,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1998 101),Z6292,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2859,Z7212,Z2859,Z2859⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4216 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z1393 91),(R Z5615 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2290 37),(R Z6623 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3144 121),Z7396,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4422,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1547 u78 78),Z5863,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z6833 u68 68),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3275,Z7735,Z3275,Z3275⟩⟩,⟨⟨Z901,(R Z4572 u36 36),Z901,Z901⟩,⟨(R Z1787 u36 36),(R Z6158 u71 71),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u101 Z2732 101),(R (R Z7120 u71 71) u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3405⟩,⟨⟨Z1139,Z4728,Z1139,Z1139⟩,⟨Z2112,Z6391,Z2112,Z2112⟩,⟨(R u57 Z2915 57),Z7255,(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3754⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z4266,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨(R u91 Z1425 91),(R Z5712 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2341,Z6703,Z2341,Z2341⟩,⟨Z3187,Z7530,Z3187,Z3187⟩⟩,⟨⟨(R u14 Z619 14),Z4464,(R u14 Z619 14),(R u14 Z619 14)⟩,⟨(R u91 Z1580 91),(R Z5965 u68 68),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2554 52),(R Z6854 u68 68),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3296,Z7767,Z3296,Z3296⟩⟩,⟨⟨Z930,Z4612,Z930,Z930⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z6201 u104 104),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2793,(R Z7142 u71 71),Z2793,Z2793⟩,Z3563⟩,⟨⟨(R u88 Z1238 88),(R Z5373 u36 36),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u108 Z2159 108),Z6510,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z2946,Z7282,Z2946,Z2946⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4306,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1495 u85 85),(R Z5760 u36 36),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2386,(R Z6750 u68 68),Z2386,Z2386⟩,⟨Z3206,Z7558,Z3206,Z3206⟩⟩,⟨⟨(R u14 (R u6 Z691 6) 14),Z4510,(R u14 (R u6 Z691 6) 14),(R u14 (R u6 Z691 6) 14)⟩,⟨(R (R Z1632 u16 16) u24 24),(R Z6006 u68 68),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨Z2594,(R Z6883 u68 68),Z2594,Z2594⟩,⟨Z3315,(R Z7805 u104 104),Z3315,Z3315⟩⟩,⟨⟨(R u91 Z982 91),Z4652,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1936 101),Z6228,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2827,(R Z7172 u71 71),Z2827,Z2827⟩,Z3616⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),Z5431,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2211,Z6546,Z2211,Z2211⟩,⟨(R u121 Z2977 121),Z7343,(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4106,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z1372 27),Z5507,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2268 108),Z6596,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R Z3100 u116 116),(R Z7371 u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z509,Z4368,Z509,Z509⟩,⟨(R u14 Z1516 14),Z5813,(R u14 Z1516 14),(R u14 Z1516 14)⟩,⟨Z2433,(R Z6795 u68 68),Z2433,Z2433⟩,⟨Z3263,(R Z7709 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4548,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6126 u71 71),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u52 Z2660 52),(R Z7066 u71 71),(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3373⟩,⟨⟨(R u21 Z1100 21),Z4702,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6365,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R u52 Z2864 52),Z7239,(R u52 Z2864 52),(R u52 Z2864 52)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4238,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u27 Z1397 27),Z5649,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2304 101),Z6662,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3158,(R Z7514 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z560,(R Z4430 u36 36),Z560,Z560⟩,⟨(R Z1551 u78 78),Z5872,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u80 Z2477 80),(R Z6838 u68 68),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3279,(R Z7742 u104 104),Z3279,Z3279⟩⟩,⟨⟨(R Z908 u2 2),(R Z4580 u36 36),(R Z908 u2 2),(R Z908 u2 2)⟩,⟨Z1801,(R Z6168 u71 71),Z1801,Z1801⟩,⟨Z2754,(R Z7126 u71 71),Z2754,Z2754⟩,Z3437⟩,⟨⟨(R u21 Z1164 21),(R Z5017 u36 36),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2140 u44 44),Z6396,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2929 57),Z7260,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3763⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4276 u36 36),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1429 91),Z5734,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2350 u38 38),(R (R Z6732 u68 68) u71 71),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3194,Z7536,Z3194,Z3194⟩⟩,⟨⟨Z656,Z4472,Z656,Z656⟩,⟨(R u91 Z1591 91),(R Z5974 u68 68),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2574,(R (R Z6860 u68 68) u104 104),Z2574,Z2574⟩,⟨Z3301,(R Z7774 u104 104),Z3301,Z3301⟩⟩,⟨⟨Z934,Z4620,Z934,Z934⟩,⟨(R u101 Z1892 101),Z6209,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2800,(R (R Z7147 u71 71) u104 104),Z2800,Z2800⟩,Z3572⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),(R Z5378 u36 36),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z2163,Z6521,Z2163,Z2163⟩,⟨(R u57 Z2950 57),Z7290,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z450 65),Z4322,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1500,(R Z5770 u36 36),Z1500,Z1500⟩,⟨Z2395,(R (R Z6756 u68 68) u104 104),Z2395,Z2395⟩,⟨Z3210,Z7565,Z3210,Z3210⟩⟩,⟨⟨Z739,Z4518,Z739,Z739⟩,⟨(R u88 (R u80 Z1646 80) 88),(R Z6018 u68 68),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨Z2632,(R Z7043 u71 71),Z2632,Z2632⟩,⟨Z3319,(R Z7810 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u52 Z999 52),Z4662,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u37 Z1959 37),Z6250,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2839,(R Z7180 u104 104),Z2839,Z2839⟩,Z3633⟩,⟨⟨Z1328,Z5443,Z1328,Z1328⟩,⟨(R u108 Z2251 108),Z6558,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2981 121),Z7348,(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4116,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z1380 91),Z5587,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2272 108),(R Z6608 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z3112 57),(R Z7376 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4390,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u14 Z1520 14),Z5848,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2438,(R Z6800 u68 68),Z2438,Z2438⟩,⟨Z3267,Z7720,Z3267,Z3267⟩⟩,⟨⟨Z830,(R Z4556 u36 36),Z830,Z830⟩,⟨Z1755,(R Z6133 u71 71),Z1755,Z1755⟩,⟨(R u52 (R Z2671 u36 36) 52),(R (R Z7087 u71 71) u104 104),(R u52 (R Z2671 u36 36) 52),(R u52 (R Z2671 u36 36) 52)⟩,Z3380⟩,⟨⟨(R u21 Z1104 21),Z4712,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u57 Z2067 57),(R Z6370 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u52 Z2871 52),Z7245,(R u52 Z2871 52),(R u52 Z2871 52)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4244,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z1401 27),(R Z5668 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2313 101),Z6668,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3172,Z7520,Z3172,Z3172⟩⟩,⟨⟨(R Z589 u44 44),Z4442,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1558 27),Z5946,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2516 121),(R Z6843 u68 68),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3283,(R Z7747 u104 104),Z3283,Z3283⟩⟩,⟨⟨Z918,(R Z4588 u36 36),Z918,Z918⟩,⟨Z1814,Z6179,Z1814,Z1814⟩,⟨(R Z2777 u38 38),(R Z7131 u71 71),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3463⟩,⟨⟨(R u88 Z1229 88),(R Z5273 u36 36),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2148,Z6495,Z2148,Z2148⟩,⟨(R u121 Z2935 121),(R Z7266 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3811⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z4290,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u21 Z1455 21),Z5747,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2376,(R (R Z6739 u68 68) u71 71),Z2376,Z2376⟩,⟨Z3198,(R Z7541 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R Z669 u78 78),Z4480,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u91 Z1598 91),(R Z5988 u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2586,(R Z6871 u68 68),Z2586,Z2586⟩,⟨Z3305,Z7785,Z3305,Z3305⟩⟩,⟨⟨(R u27 Z945 27),Z4630,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1896 101),Z6216,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2804,(R Z7158 u71 71),Z2804,Z2804⟩,Z3579⟩,⟨⟨(R u88 Z1249 88),Z5402,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R Z2194 u44 44),Z6530,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2954 57),Z7310,(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z3863⟩⟩,⟨⟨⟨(R u14 Z466 14),Z4334,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1504,(R Z5774 u36 36),Z1504,Z1504⟩,⟨Z2404,(R Z6762 u68 68),Z2404,Z2404⟩,⟨Z3234,Z7691,Z3234,Z3234⟩⟩,⟨⟨(R u80 Z751 80),Z4526,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u88 Z1650 88),(R Z6024 u68 68),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2641 u116 116),(R Z7048 u71 71),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3327,Z7834,Z3327,Z3327⟩⟩,⟨⟨(R u88 Z1026 88),Z4670,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u37 Z1969 37),(R Z6261 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2850,Z7186,Z2850,Z2850⟩,Z3642⟩,⟨⟨Z1344,(R Z5454 u36 36),Z1344,Z1344⟩,⟨(R u108 Z2255 108),Z6564,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7353,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4204,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z1384 91),Z5604,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2276,(R Z6618 u104 104),Z2276,Z2276⟩,⟨(R u121 Z3137 121),Z7387,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4410,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1535,Z5852,Z1535,Z1535⟩,⟨(R u108 Z2462 108),(R Z6805 u68 68),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3271,Z7726,Z3271,Z3271⟩⟩,⟨⟨Z883,(R Z4564 u36 36),Z883,Z883⟩,⟨Z1762,(R Z6145 u71 71),Z1762,Z1762⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7093 u71 71),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3386⟩,⟨⟨(R u6 Z1115 6),Z4720,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u121 Z2100 121),Z6379,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u88 Z2889 88),(R Z7249 u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4254,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1421 91),Z5702,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2322 101),Z6679,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3181,Z7525,Z3181,Z3181⟩⟩,⟨⟨(R u80 Z603 80),Z4454,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u27 Z1566 27),(R Z5961 u68 68),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2537,(R (R Z6848 u68 68) u104 104),Z2537,Z2537⟩,⟨Z3292,Z7758,Z3292,Z3292⟩⟩,⟨⟨Z924,Z4598,Z924,Z924⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z6192,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2784,(R Z7136 u71 71),Z2784,Z2784⟩,Z3519⟩,⟨⟨(R u88 Z1234 88),(R Z5342 u36 36),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u108 Z2155 108),(R Z6502 u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2941 121),(R Z7271 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3823⟩⟩,⟨⟨⟨Z406,Z4298,Z406,Z406⟩,⟨Z1477,Z5751,Z1477,Z1477⟩,⟨(R Z2380 u78 78),(R (R Z6745 u68 68) u71 71),(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨Z3202,Z7552,Z3202,Z3202⟩⟩,⟨⟨(R u14 (R u6 Z680 6) 14),Z4500,(R u14 (R u6 Z680 6) 14),(R u14 (R u6 Z680 6) 14)⟩,⟨(R Z1628 u24 24),(R (R Z5997 u68 68) u104 104),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2590 u116 116),(R Z6876 u68 68),(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3311,Z7794,Z3311,Z3311⟩⟩,⟨⟨(R u91 Z970 91),Z4642,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1901 101),Z6224,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2810,(R Z7164 u71 71),Z2810,Z2810⟩,Z3596⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),Z5408,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2201 108),(R Z6537 u104 104),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2973 121),Z7315,(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z3874⟩⟩,⟨⟨⟨(R u14 Z478 14),Z4352,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u14 Z1508 14),(R Z5779 u36 36),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2418,(R Z6769 u68 68),Z2418,Z2418⟩,⟨Z3246,Z7696,Z3246,Z3246⟩⟩,⟨⟨(R u80 Z760 80),Z4534,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6102 u71 71),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2646,(R Z7054 u71 71),Z2646,Z2646⟩,⟨Z3339,Z7841,Z3339,Z3339⟩⟩,⟨⟨(R u21 Z1046 21),Z4680,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u37 Z1973 37),Z6282,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2855,Z7206,Z2855,Z2855⟩,Z3661⟩,⟨⟨Z1352,(R Z5469 u36 36),Z1352,Z1352⟩,⟨(R u108 Z2260 108),(R Z6572 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7359,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,(R Z4084 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4096,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u27 Z1363 27),Z5503,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2265 108),Z6592,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u108 Z3090 108),Z7365,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R Z506 u78 78),Z4360,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1513,(R Z5785 u36 36),Z1513,Z1513⟩,⟨Z2430,(R Z6776 u68 68),Z2430,Z2430⟩,⟨Z3259,Z7704,Z3259,Z3259⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4542,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6113 u71 71),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2654 52),(R Z7062 u71 71),(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3357,Z7852,Z3357,Z3357⟩⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z4690,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R Z2009 u71 71) u104 104),Z6357,(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨(R u52 Z2860 52),Z7213,(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4220,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1394,(R Z5616 u36 36),Z1394,Z1394⟩,⟨(R u37 Z2291 37),(R Z6624 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3149 121),Z7397,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4424,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1548,Z5869,Z1548,Z1548⟩,⟨(R u80 Z2471 80),(R Z6834 u68 68),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3276,Z7738,Z3276,Z3276⟩⟩,⟨⟨(R Z904 u2 2),(R Z4574 u36 36),(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R Z1788 u36 36),(R Z6160 u71 71),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u101 Z2734 101),(R Z7122 u71 71),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3432⟩,⟨⟨(R (R Z1146 u70 70) u85 85),Z4730,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨Z2117,Z6393,Z2117,Z2117⟩,⟨(R u57 Z2916 57),Z7256,(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3756⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z4270,(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R u91 Z1426 91),(R Z5713 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u14 Z2342 14),Z6709,(R u14 Z2342 14),(R u14 Z2342 14)⟩,⟨Z3188,(R Z7531 u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u14 Z621 14),Z4466,(R u14 Z621 14),(R u14 Z621 14)⟩,⟨(R u91 Z1584 91),(R Z5966 u68 68),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2555 52),(R Z6855 u68 68),(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3297,Z7768,Z3297,Z3297⟩⟩,⟨⟨Z931,Z4614,Z931,Z931⟩,⟨(R u101 Z1889 101),(R Z6202 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2794,(R Z7143 u71 71),Z2794,Z2794⟩,Z3564⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),(R Z5375 u36 36),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z2160,Z6512,Z2160,Z2160⟩,⟨(R u57 Z2947 57),Z7284,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4308,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1496,(R Z5764 u36 36),Z1496,Z1496⟩,⟨Z2388,(R Z6753 u68 68),Z2388,Z2388⟩,⟨Z3207,Z7559,Z3207,Z3207⟩⟩,⟨⟨(R (R u14 Z694 14) u16 16),Z4512,(R (R u14 Z694 14) u16 16),(R (R u14 Z694 14) u16 16)⟩,⟨(R u88 Z1634 88),(R Z6008 u68 68),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R u52 Z2597 52),(R Z7037 u71 71),(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3316,(R Z7806 u104 104),Z3316,Z3316⟩⟩,⟨⟨Z985,Z4654,Z985,Z985⟩,⟨(R u101 Z1937 101),Z6232,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2829,Z7174,Z2829,Z2829⟩,Z3619⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),Z5432,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2214,Z6548,Z2214,Z2214⟩,⟨(R u121 Z2978 121),Z7344,(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4110,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 Z1377 27),(R Z5546 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2269 108),Z6600,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3105,(R Z7372 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R Z510 u78 78),Z4380,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u14 Z1517 14),Z5829,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2434,(R Z6796 u68 68),Z2434,Z2434⟩,⟨Z3264,(R Z7710 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u80 Z822 80),Z4550,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),(R Z6128 u71 71),(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,⟨(R u52 Z2662 52),(R Z7084 u71 71),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3375⟩,⟨⟨(R u21 (R u6 Z1101 6) 21),Z4704,(R u21 (R u6 Z1101 6) 21),(R u21 (R u6 Z1101 6) 21)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6367,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u52 Z2865 52),(R Z7240 u104 104),(R u52 Z2865 52),(R u52 Z2865 52)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4239,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u27 Z1398 27),Z5659,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2307 101),Z6663,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3160,Z7516,Z3160,Z3160⟩⟩,⟨⟨Z565,(R Z4432 u36 36),Z565,Z565⟩,⟨(R Z1552 u78 78),(R Z5882 u71 71),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u108 (R u80 Z2480 80) 108),(R Z6839 u68 68),(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3280,(R Z7743 u104 104),Z3280,Z3280⟩⟩,⟨⟨(R Z909 u2 2),(R Z4582 u36 36),(R Z909 u2 2),(R Z909 u2 2)⟩,⟨Z1811,Z6172,Z1811,Z1811⟩,⟨Z2766,(R Z7127 u71 71),Z2766,Z2766⟩,Z3446⟩,⟨⟨(R u88 Z1181 88),(R Z5020 u36 36),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u108 Z2144 108),Z6398,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2931 121),Z7262,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3784⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38),Z4278,(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38),(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨(R u91 Z1430 91),Z5735,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2361,(R (R Z6734 u68 68) u71 71),Z2361,Z2361⟩,⟨Z3195,Z7537,Z3195,Z3195⟩⟩,⟨⟨(R Z665 u78 78),(R Z4474 u36 36),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u91 Z1592 91),(R Z5976 u68 68),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2577,(R (R Z6861 u68 68) u104 104),Z2577,Z2577⟩,⟨Z3302,(R Z7775 u104 104),Z3302,Z3302⟩⟩,⟨⟨Z935,Z4622,Z935,Z935⟩,⟨(R u101 Z1893 101),Z6210,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2801,(R (R Z7149 u71 71) u104 104),Z2801,Z2801⟩,Z3574⟩,⟨⟨(R u88 Z1245 88),(R Z5379 u36 36),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2168,Z6523,Z2168,Z2168⟩,⟨(R u57 Z2951 57),Z7291,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z3858⟩⟩,⟨⟨⟨Z455,Z4326,Z455,Z455⟩,⟨Z1501,(R Z5771 u36 36),Z1501,Z1501⟩,⟨Z2398,(R Z6758 u68 68),Z2398,Z2398⟩,⟨Z3211,Z7566,Z3211,Z3211⟩⟩,⟨⟨Z742,Z4520,Z742,Z742⟩,⟨(R u88 Z1647 88),(R Z6020 u68 68),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2633,(R Z7044 u71 71),Z2633,Z2633⟩,⟨Z3321,(R Z7811 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u52 Z1005 52),Z4664,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u37 Z1960 37),Z6252,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2841,Z7182,Z2841,Z2841⟩,Z3635⟩,⟨⟨Z1329,(R Z5444 u36 36),Z1329,Z1329⟩,⟨(R u108 Z2252 108),Z6559,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2982 121),Z7350,(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4118,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z1381 91),(R Z5588 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2273 108),(R Z6610 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 Z3123 57),Z7383,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4394,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1527,Z5849,Z1527,Z1527⟩,⟨Z2443,(R Z6801 u68 68),Z2443,Z2443⟩,⟨Z3268,Z7721,Z3268,Z3268⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4558 u36 36),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1759,(R (R Z6137 u71 71) u104 104),Z1759,Z1759⟩,⟨(R u52 (R Z2672 u36 36) 52),(R Z7089 u71 71),(R u52 (R Z2672 u36 36) 52),(R u52 (R Z2672 u36 36) 52)⟩,Z3382⟩,⟨⟨(R u21 (R u6 Z1105 6) 21),Z4714,(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨(R u57 Z2076 57),(R Z6372 u104 104),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2873,Z7246,Z2873,Z2873⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4246,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u27 Z1402 27),(R Z5670 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2316 101),Z6669,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3173,Z7521,Z3173,Z3173⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4444,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u27 Z1559 27),(R (R Z5957 u68 68) u71 71),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2519 121),(R Z6845 u68 68),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3284,Z7754,Z3284,Z3284⟩⟩,⟨⟨Z920,Z4590,Z920,Z920⟩,⟨Z1815,Z6189,Z1815,Z1815⟩,⟨(R Z2778 u38 38),(R Z7132 u71 71),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3491⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),Z5307,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z2150,Z6497,Z2150,Z2150⟩,⟨(R u121 Z2938 121),(R Z7267 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3813⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z4292,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u21 Z1461 21),Z5748,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R Z2377 u78 78),(R (R (R Z6740 u68 68) u71 71) u104 104),(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨Z3199,(R Z7543 u104 104),Z3199,Z3199⟩⟩,⟨⟨Z670,Z4482,Z670,Z670⟩,⟨Z1603,(R Z5990 u68 68),Z1603,Z1603⟩,⟨Z2587,(R Z6872 u68 68),Z2587,Z2587⟩,⟨Z3307,Z7786,Z3307,Z3307⟩⟩,⟨⟨(R u27 Z954 27),Z4634,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1897 101),Z6221,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2805,(R Z7160 u71 71),Z2805,Z2805⟩,Z3589⟩,⟨⟨Z1254,Z5403,Z1254,Z1254⟩,⟨(R u108 Z2197 108),Z6531,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2955 57),Z7311,(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z3864⟩⟩,⟨⟨⟨(R u14 Z471 14),Z4342,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1505,(R Z5775 u36 36),Z1505,Z1505⟩,⟨Z2406,(R Z6763 u68 68),Z2406,Z2406⟩,⟨Z3239,Z7692,Z3239,Z3239⟩⟩,⟨⟨(R u80 Z753 80),Z4528,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u88 (R u80 Z1652 80) 88),(R Z6026 u68 68),(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R Z2642 u116 116),(R Z7050 u71 71),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3331,Z7835,Z3331,Z3331⟩⟩,⟨⟨(R (R Z1039 u68 68) u116 116),Z4672,(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨(R u37 Z1970 37),(R Z6262 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2852,Z7187,Z2852,Z2852⟩,Z3644⟩,⟨⟨Z1347,Z5460,Z1347,Z1347⟩,⟨(R u108 Z2257 108),Z6566,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7354 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4210,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z1385 91),Z5606,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2278 37),(R Z6620 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3138 121),Z7389,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4412,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1539,Z5853,Z1539,Z1539⟩,⟨Z2464,(R Z6829 u68 68),Z2464,Z2464⟩,⟨Z3272,Z7731,Z3272,Z3272⟩⟩,⟨⟨Z894,(R Z4566 u36 36),Z894,Z894⟩,⟨Z1763,(R Z6146 u71 71),Z1763,Z1763⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7094 u71 71),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3388⟩,⟨⟨(R u88 Z1132 88),Z4722,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u121 Z2102 121),Z6380,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u88 Z2894 88),Z7251,(R u88 Z2894 88),(R u88 Z2894 88)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4256,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1422 91),Z5703,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2329,Z6681,Z2329,Z2329⟩,⟨Z3182,Z7526,Z3182,Z3182⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4458,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u27 Z1570 27),(R Z5962 u68 68),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2541,(R Z6850 u68 68),Z2541,Z2541⟩,⟨Z3293,Z7760,Z3293,Z3293⟩⟩,⟨⟨Z925,Z4602,Z925,Z925⟩,⟨(R u37 Z1878 37),Z6194,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2790,(R (R Z7137 u71 71) u104 104),Z2790,Z2790⟩,Z3521⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),(R Z5363 u36 36),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R u108 Z2156 108),(R Z6503 u104 104),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2942 121),Z7278,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4300,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1483,Z5752,Z1483,Z1483⟩,⟨(R Z2381 u78 78),(R (R Z6746 u68 68) u71 71),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3203,Z7554,Z3203,Z3203⟩⟩,⟨⟨(R u14 Z681 14),Z4502,(R u14 Z681 14),(R u14 Z681 14)⟩,⟨(R Z1629 u16 16),(R (R Z5998 u68 68) u104 104),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2591 u116 116),(R Z6877 u68 68),(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3312,Z7795,Z3312,Z3312⟩⟩,⟨⟨(R u91 Z971 91),Z4644,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1902 101),Z6225,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2811,(R Z7165 u71 71),Z2811,Z2811⟩,Z3613⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),Z5409,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2203 108),(R Z6538 u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2974 121),Z7317,(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z3875⟩⟩,⟨⟨⟨Z488,Z4354,Z488,Z488⟩,⟨Z1509,(R Z5780 u36 36),Z1509,Z1509⟩,⟨Z2424,(R Z6770 u68 68),Z2424,Z2424⟩,⟨Z3251,(R Z7697 u104 104),Z3251,Z3251⟩⟩,⟨⟨(R Z776 u71 71),Z4536,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6104 u71 71),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u52 Z2648 52),(R Z7057 u71 71),(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3341,Z7842,Z3341,Z3341⟩⟩,⟨⟨(R u21 Z1049 21),Z4682,(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨(R u37 Z1974 37),Z6284,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2856,(R Z7207 u104 104),Z2856,Z2856⟩,Z3663⟩,⟨⟨Z1353,(R Z5472 u36 36),Z1353,Z1353⟩,⟨(R u108 Z2261 108),Z6580,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7360,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4098,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z1365 27),Z5504,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2266 108),Z6593,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u108 Z3094 108),Z7367,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R Z507 u78 78),Z4362,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u14 Z1514 14),(R Z5787 u36 36),(R u14 Z1514 14),(R u14 Z1514 14)⟩,⟨Z2431,(R Z6777 u68 68),Z2431,Z2431⟩,⟨Z3260,(R Z7706 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4544,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6114 u71 71),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2656 52),(R Z7063 u71 71),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3359⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z4696,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R Z2032 u36 36) u38 38),Z6358,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨Z2861,Z7214,Z2861,Z2861⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4222,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z1395 27),Z5634,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2294 37),(R Z6626 u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3150 121),Z7512,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4426,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1549 u78 78),Z5870,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R u108 Z2473 108),(R Z6836 u68 68),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3277,Z7739,Z3277,Z3277⟩⟩,⟨⟨(R Z906 u2 2),(R Z4576 u36 36),(R Z906 u2 2),(R Z906 u2 2)⟩,⟨Z1797,(R Z6161 u71 71),Z1797,Z1797⟩,⟨(R u101 Z2740 101),(R Z7123 u71 71),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3433⟩,⟨⟨Z1148,Z4732,Z1148,Z1148⟩,⟨Z2126,Z6394,Z2126,Z2126⟩,⟨(R u57 Z2917 57),(R Z7257 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3760⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z4272,(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨(R u91 Z1427 91),(R Z5714 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u14 Z2345 14),Z6712,(R u14 Z2345 14),(R u14 Z2345 14)⟩,⟨Z3192,Z7533,Z3192,Z3192⟩⟩,⟨⟨(R u14 Z622 14),Z4468,(R u14 Z622 14),(R u14 Z622 14)⟩,⟨(R u91 Z1586 91),(R Z5968 u68 68),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2557 52),(R (R Z6857 u68 68) u104 104),(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3298,(R Z7770 u104 104),Z3298,Z3298⟩⟩,⟨⟨Z932,Z4616,Z932,Z932⟩,⟨(R u101 Z1890 101),(R Z6203 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2796,(R Z7144 u71 71),Z2796,Z2796⟩,Z3569⟩,⟨⟨(R u88 Z1242 88),(R Z5376 u36 36),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2161,Z6513,Z2161,Z2161⟩,⟨(R u57 Z2948 57),Z7285,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4310,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1498 u85 85),(R Z5767 u36 36),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2389,(R Z6754 u68 68),Z2389,Z2389⟩,⟨Z3208,Z7560,Z3208,Z3208⟩⟩,⟨⟨Z724,(R Z4514 u36 36),Z724,Z724⟩,⟨(R u88 (R u80 Z1640 80) 88),(R Z6009 u68 68),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u52 Z2600 52),(R Z7039 u71 71),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3317,(R Z7807 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z989,Z4658,Z989,Z989⟩,⟨(R u101 Z1939 101),Z6238,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2830,Z7177,Z2830,Z2830⟩,Z3620⟩,⟨⟨Z1307,(R Z5433 u36 36),Z1307,Z1307⟩,⟨Z2222,Z6550,Z2222,Z2222⟩,⟨(R u121 Z2979 121),(R Z7345 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4112,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z1378 91),(R Z5550 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2270 108),(R Z6605 u104 104),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 Z3106 57),(R Z7374 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4384 u36 36),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1518,Z5845,Z1518,Z1518⟩,⟨Z2435,(R Z6797 u68 68),Z2435,Z2435⟩,⟨Z3265,(R Z7711 u104 104),Z3265,Z3265⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4552,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),(R Z6130 u71 71),(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,⟨(R u52 Z2665 52),(R Z7085 u71 71),(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3376⟩,⟨⟨(R u21 Z1102 21),Z4708,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6368,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2867,Z7242,Z2867,Z2867⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4240,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u27 Z1399 27),Z5661,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2310 101),Z6665,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3161,Z7517,Z3161,Z3161⟩⟩,⟨⟨Z567,Z4436,Z567,Z567⟩,⟨Z1553,Z5887,Z1553,Z1553⟩,⟨(R u57 Z2490 57),(R (R Z6840 u68 68) u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3281,(R Z7745 u104 104),Z3281,Z3281⟩⟩,⟨⟨Z911,(R Z4584 u36 36),Z911,Z911⟩,⟨Z1812,Z6177,Z1812,Z1812⟩,⟨Z2771,(R Z7128 u71 71),Z2771,Z2771⟩,Z3451⟩,⟨⟨(R u88 Z1183 88),Z5051,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u108 Z2145 108),Z6493,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2932 121),Z7263,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3799⟩⟩,⟨⟨⟨Z317,Z4282,Z317,Z317⟩,⟨Z1446,Z5736,Z1446,Z1446⟩,⟨Z2367,(R (R Z6737 u68 68) u71 71),Z2367,Z2367⟩,⟨Z3196,Z7538,Z3196,Z3196⟩⟩,⟨⟨(R Z666 u78 78),(R Z4476 u36 36),(R Z666 u78 78),(R Z666 u78 78)⟩,⟨(R u91 Z1596 91),(R Z5985 u68 68),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2584,(R (R Z6862 u68 68) u104 104),Z2584,Z2584⟩,⟨Z3303,Z7782,Z3303,Z3303⟩⟩,⟨⟨Z936,Z4624,Z936,Z936⟩,⟨(R u101 Z1894 101),Z6211,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2802,(R (R Z7150 u71 71) u104 104),Z2802,Z2802⟩,Z3575⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),(R Z5381 u36 36),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z2170,Z6525,Z2170,Z2170⟩,⟨(R u57 Z2952 57),Z7292,(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z3860⟩⟩,⟨⟨⟨Z459,Z4328,Z459,Z459⟩,⟨Z1502,(R Z5772 u36 36),Z1502,Z1502⟩,⟨Z2401,(R Z6759 u68 68),Z2401,Z2401⟩,⟨Z3219,Z7688,Z3219,Z3219⟩⟩,⟨⟨Z744,Z4522,Z744,Z744⟩,⟨(R u80 Z1648 80),(R Z6021 u68 68),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2636,(R (R Z7045 u71 71) u104 104),Z2636,Z2636⟩,⟨Z3322,(R Z7815 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u52 Z1009 52),Z4666,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u37 Z1961 37),Z6254,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2847,Z7183,Z2847,Z2847⟩,Z3639⟩,⟨⟨Z1330,Z5450,Z1330,Z1330⟩,⟨(R u108 Z2253 108),Z6561,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7351,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4190,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z1382 91),Z5594,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2274 108),(R Z6611 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z3132 121),Z7385,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4406,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1530,Z5850,Z1530,Z1530⟩,⟨Z2449,(R Z6803 u68 68),Z2449,Z2449⟩,⟨Z3269,Z7722,Z3269,Z3269⟩⟩,⟨⟨(R u65 Z859 65),(R Z4560 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1760,(R (R Z6138 u71 71) u104 104),Z1760,Z1760⟩,⟨Z2700,(R Z7090 u71 71),Z2700,Z2700⟩,Z3384⟩,⟨⟨(R u6 Z1112 6),Z4716,(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨(R u121 Z2093 121),Z6377,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u52 Z2876 52),Z7247,(R u52 Z2876 52),(R u52 Z2876 52)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4250,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u27 Z1403 27),(R Z5671 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2317 101),Z6672,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3175,Z7522,Z3175,Z3175⟩⟩,⟨⟨(R u80 Z592 80),Z4446,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u27 Z1560 27),(R (R Z5958 u68 68) u71 71),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2525 121),(R Z6846 u68 68),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3288,Z7756,Z3288,Z3288⟩⟩,⟨⟨Z922,Z4594,Z922,Z922⟩,⟨Z1817,Z6190,Z1817,Z1817⟩,⟨(R Z2779 u38 38),(R Z7134 u71 71),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3495⟩,⟨⟨(R u88 Z1232 88),Z5309,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2152,Z6499,Z2152,Z2152⟩,⟨(R u121 Z2939 121),(R Z7269 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3816⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z4294,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1470,Z5749,Z1470,Z1470⟩,⟨(R Z2378 u78 78),(R (R Z6742 u68 68) u71 71),(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨Z3200,(R Z7544 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u14 (R u6 Z676 6) 14),Z4486,(R u14 (R u6 Z676 6) 14),(R u14 (R u6 Z676 6) 14)⟩,⟨Z1606,(R Z5993 u68 68),Z1606,Z1606⟩,⟨(R Z2588 u116 116),(R Z6873 u68 68),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3308,Z7788,Z3308,Z3308⟩⟩,⟨⟨(R u91 Z964 91),Z4638,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1898 101),Z6222,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2806,(R Z7161 u71 71),Z2806,Z2806⟩,Z3593⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),Z5404,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2198 108),Z6532,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2956 57),(R Z7312 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z3866⟩⟩,⟨⟨⟨(R u14 Z472 14),Z4346,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u14 Z1506 14),(R Z5776 u36 36),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2409,(R Z6765 u68 68),Z2409,Z2409⟩,⟨Z3240,Z7694,Z3240,Z3240⟩⟩,⟨⟨(R u80 Z754 80),Z4530,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1659,(R Z6028 u68 68),Z1659,Z1659⟩,⟨(R Z2644 u116 116),(R Z7051 u71 71),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3333,Z7836,Z3333,Z3333⟩⟩,⟨⟨(R u21 Z1043 21),Z4676,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u37 Z1971 37),(R Z6263 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2853,Z7204,Z2853,Z2853⟩,Z3645⟩,⟨⟨Z1350,Z5462,Z1350,Z1350⟩,⟨(R u108 Z2258 108),Z6568,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7356,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4212,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z1387 91),(R Z5612 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2284 37),(R Z6621 u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z3142 121),Z7390,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4414,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1541,Z5854,Z1541,Z1541⟩,⟨(R u80 Z2465 80),(R Z6830 u68 68),(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3273,Z7732,Z3273,Z3273⟩⟩,⟨⟨Z896,(R Z4568 u36 36),Z896,Z896⟩,⟨Z1765,(R Z6148 u71 71),Z1765,Z1765⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z7118 u71 71),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3390⟩,⟨⟨(R u88 Z1134 88),Z4724,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u121 Z2106 121),Z6389,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u88 Z2900 88),Z7252,(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4258,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1423 91),Z5704,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u14 Z2333 14),Z6684,(R u14 Z2333 14),(R u14 Z2333 14)⟩,⟨Z3184,Z7528,Z3184,Z3184⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4460,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u27 Z1571 27),(R Z5963 u68 68),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2544 52),(R Z6851 u68 68),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3294,Z7761,Z3294,Z3294⟩⟩,⟨⟨Z927,Z4606,Z927,Z927⟩,⟨(R u37 Z1880 37),Z6196,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2791,(R Z7139 u71 71),Z2791,Z2791⟩,Z3524⟩,⟨⟨(R u88 Z1236 88),Z5366,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u108 Z2157 108),(R Z6504 u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2943 121),Z7280,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3825⟩⟩,⟨⟨⟨Z429,Z4302,Z429,Z429⟩,⟨Z1489,(R Z5756 u36 36),Z1489,Z1489⟩,⟨Z2382,(R (R Z6747 u68 68) u71 71),Z2382,Z2382⟩,⟨Z3204,Z7555,Z3204,Z3204⟩⟩,⟨⟨(R u14 (R u6 Z688 6) 14),Z4504,(R u14 (R u6 Z688 6) 14),(R u14 (R u6 Z688 6) 14)⟩,⟨(R (R Z1630 u16 16) u24 24),(R (R Z6000 u68 68) u104 104),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨Z2592,(R Z6881 u68 68),Z2592,Z2592⟩,⟨Z3313,Z7796,Z3313,Z3313⟩⟩,⟨⟨(R u91 Z977 91),Z4646,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1903 101),Z6226,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2813,(R Z7170 u71 71),Z2813,Z2813⟩,Z3614⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),Z5412,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2205 108),(R Z6539 u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2975 121),Z7318,(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z3880⟩⟩,⟨⟨⟨Z495,Z4355,Z495,Z495⟩,⟨(R u14 Z1510 14),(R Z5782 u36 36),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2427,(R (R Z6771 u68 68) u104 104),Z2427,Z2427⟩,⟨Z3252,Z7699,Z3252,Z3252⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4538,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6105 u71 71),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u52 Z2649 52),(R Z7058 u71 71),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3351,Z7846,Z3351,Z3351⟩⟩,⟨⟨(R u21 Z1055 21),Z4684,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u101 Z1995 101),Z6285,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2857,Z7209,Z2857,Z2857⟩,Z3666⟩,⟨⟨Z1355,Z5490,Z1355,Z1355⟩,⟨(R u108 Z2262 108),Z6589,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3052,Z7361,Z3052,Z3052⟩,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4102,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u27 Z1369 27),Z5505,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2267 108),Z6595,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u108 Z3097 108),Z7368,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R Z508 u78 78),Z4366,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1515,(R Z5788 u36 36),Z1515,Z1515⟩,⟨Z2432,(R Z6778 u68 68),Z2432,Z2432⟩,⟨Z3262,(R Z7707 u104 104),Z3262,Z3262⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4546,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1712,(R Z6125 u71 71),Z1712,Z1712⟩,⟨(R u52 Z2658 52),(R Z7065 u71 71),(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3372⟩,⟨⟨Z1095,Z4700,Z1095,Z1095⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6362,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2862,Z7238,Z2862,Z2862⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4226,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u27 Z1396 27),Z5647,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2296 37),Z6661,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3155,Z7513,Z3155,Z3155⟩⟩,⟨⟨(R u91 Z558 91),Z4428,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1550 u78 78),Z5871,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R Z6837 u68 68),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3278,Z7740,Z3278,Z3278⟩⟩,⟨⟨(R Z907 u2 2),(R Z4578 u36 36),(R Z907 u2 2),(R Z907 u2 2)⟩,⟨Z1799,(R Z6165 u71 71),Z1799,Z1799⟩,⟨Z2753,(R Z7125 u71 71),Z2753,Z2753⟩,Z3434⟩,⟨⟨(R u21 Z1162 21),(R Z4981 u36 36),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2135,Z6395,Z2135,Z2135⟩,⟨(R u57 Z2918 57),Z7259,(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3762⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),(R Z4274 u36 36),(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R u91 Z1428 91),(R Z5716 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u14 Z2348 14),(R (R Z6731 u68 68) u71 71),(R u14 Z2348 14),(R u14 Z2348 14)⟩,⟨Z3193,Z7534,Z3193,Z3193⟩⟩,⟨⟨(R Z644 u5 5),Z4470,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1590 91),(R Z5973 u68 68),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2573,(R (R Z6858 u68 68) u104 104),Z2573,Z2573⟩,⟨Z3300,(R Z7771 u104 104),Z3300,Z3300⟩⟩,⟨⟨Z933,Z4618,Z933,Z933⟩,⟨(R u101 Z1891 101),(R Z6204 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2797,(R (R Z7146 u71 71) u104 104),Z2797,Z2797⟩,Z3570⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),(R Z5377 u36 36),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨Z2162,Z6515,Z2162,Z2162⟩,⟨(R u57 Z2949 57),Z7286,(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z447 65),Z4318,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1499 u85 85),(R Z5769 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2392,(R Z6755 u68 68),Z2392,Z2392⟩,⟨Z3209,Z7564,Z3209,Z3209⟩⟩,⟨⟨Z735,(R Z4516 u36 36),Z735,Z735⟩,⟨(R u88 Z1641 88),(R Z6012 u68 68),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2620,(R Z7042 u71 71),Z2620,Z2620⟩,⟨Z3318,(R Z7809 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u52 Z993 52),Z4660,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1958,Z6249,Z1958,Z1958⟩,⟨Z2837,Z7178,Z2837,Z2837⟩,Z3632⟩,⟨⟨Z1324,Z5441,Z1324,Z1324⟩,⟨(R u108 Z2250 108),Z6557,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2980 121),Z7347,(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z3891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4114,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z1379 91),Z5568,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2271 108),(R Z6606 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 Z3110 57),(R Z7375 u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z512,Z4386,Z512,Z512⟩,⟨(R u14 Z1519 14),Z5847,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2437,(R (R Z6798 u68 68) u104 104),Z2437,Z2437⟩,⟨Z3266,Z7718,Z3266,Z3266⟩⟩,⟨⟨(R u80 (R Z826 u78 78) 80),(R Z4554 u36 36),(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨Z1752,(R Z6132 u71 71),Z1752,Z1752⟩,⟨(R u52 (R Z2670 u36 36) 52),(R Z7086 u71 71),(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,Z3378⟩,⟨⟨(R u21 (R u6 Z1103 6) 21),Z4710,(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨Z2064,(R Z6369 u104 104),Z2064,Z2064⟩,⟨(R u52 Z2870 52),Z7243,(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z3710⟩⟩,⟨⟨⟨Z88,Z4242,Z88,Z88⟩,⟨(R u27 Z1400 27),(R Z5667 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2311 101),Z6667,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3166,Z7519,Z3166,Z3166⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4438,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u27 Z1554 27),Z5899,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2497 57),(R Z6842 u68 68),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3282,(R Z7746 u104 104),Z3282,Z3282⟩⟩,⟨⟨Z913,(R Z4586 u36 36),Z913,Z913⟩,⟨Z1813,Z6178,Z1813,Z1813⟩,⟨(R Z2776 u38 38),(R (R Z7129 u71 71) u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3456⟩,⟨⟨(R (R Z1200 u71 71) u85 85),Z5053,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u108 Z2147 108),Z6494,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2934 121),Z7264,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3810⟩⟩,⟨⟨⟨Z320,Z4286,Z320,Z320⟩,⟨Z1447,Z5737,Z1447,Z1447⟩,⟨Z2372,(R (R Z6738 u68 68) u71 71),Z2372,Z2372⟩,⟨Z3197,(R Z7540 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R Z668 u78 78),Z4478,(R Z668 u78 78),(R Z668 u78 78)⟩,⟨(R u91 Z1597 91),(R Z5986 u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2585,(R Z6869 u68 68),Z2585,Z2585⟩,⟨Z3304,Z7784,Z3304,Z3304⟩⟩,⟨⟨(R u27 Z941 27),Z4626,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1895 101),Z6212,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2803,(R (R Z7151 u71 71) u104 104),Z2803,Z2803⟩,Z3578⟩,⟨⟨(R u88 (R u72 Z1247 72) 88),Z5399,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R Z2193 u44 44),Z6529,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2953 57),Z7309,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z3861⟩⟩,⟨⟨⟨(R u14 Z460 14),(R Z4332 u36 36),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u14 Z1503 14),(R Z5773 u36 36),(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨Z2403,(R Z6761 u68 68),Z2403,Z2403⟩,⟨Z3233,(R Z7689 u104 104),Z3233,Z3233⟩⟩,⟨⟨(R Z747 u16 16),Z4524,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u88 (R u80 Z1649 80) 88),(R Z6022 u68 68),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨Z2639,(R Z7047 u71 71),Z2639,Z2639⟩,⟨Z3326,(R Z7817 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u88 Z1016 88),Z4668,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u37 Z1962 37),Z6256,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2849,Z7185,Z2849,Z2849⟩,Z3641⟩,⟨⟨Z1331,Z5452,Z1331,Z1331⟩,⟨(R u108 Z2254 108),Z6562,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7352,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4194,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z1383 91),Z5596,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2275 108),(R Z6612 u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z3136 121),Z7386,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4408,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1533,Z5851,Z1533,Z1533⟩,⟨(R (R Z2458 u16 16) u44 44),(R Z6804 u68 68),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3270,Z7724,Z3270,Z3270⟩⟩,⟨⟨(R u65 Z866 65),(R Z4562 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1761,(R (R Z6140 u71 71) u104 104),Z1761,Z1761⟩,⟨(R u37 Z2703 37),(R Z7092 u71 71),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3385⟩,⟨⟨(R u6 Z1114 6),Z4718,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u121 Z2096 121),Z6378,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2887,Z7248,Z2887,Z2887⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4252,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z1404 27),Z5689,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2320 101),Z6677,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3178,(R Z7523 u104 104),Z3178,Z3178⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4450,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u27 Z1565 27),(R (R Z5960 u68 68) u71 71),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2529 121),(R Z6847 u68 68),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3291,Z7757,Z3291,Z3291⟩⟩,⟨⟨Z923,Z4596,Z923,Z923⟩,⟨(R u108 Z1846 108),Z6191,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2781,(R Z7135 u71 71),Z2781,Z2781⟩,Z3496⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),(R Z5317 u36 36),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u108 Z2154 108),(R Z6501 u104 104),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2940 121),(R Z7270 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3817⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z4296,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1476,Z5750,Z1476,Z1476⟩,⟨(R Z2379 u78 78),(R (R Z6743 u68 68) u71 71),(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨Z3201,(R Z7545 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u14 (R u6 Z679 6) 14),Z4498,(R u14 (R u6 Z679 6) 14),(R u14 (R u6 Z679 6) 14)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5996 u68 68),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R Z2589 u116 116),(R Z6875 u68 68),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3310,Z7790,Z3310,Z3310⟩⟩,⟨⟨(R u91 Z967 91),Z4640,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1899 101),Z6223,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2807,(R Z7162 u71 71),Z2807,Z2807⟩,Z3595⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),Z5405,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2200 108),Z6536,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨Z2972,Z7314,Z2972,Z2972⟩,Z3868⟩⟩,⟨⟨⟨Z475,Z4350,Z475,Z475⟩,⟨Z1507,(R Z5778 u36 36),Z1507,Z1507⟩,⟨Z2417,(R Z6768 u68 68),Z2417,Z2417⟩,⟨Z3245,Z7695,Z3245,Z3245⟩⟩,⟨⟨(R u80 Z757 80),Z4532,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6101 u71 71),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2645 u116 116),(R Z7052 u71 71),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3337,Z7840,Z3337,Z3337⟩⟩,⟨⟨(R u21 Z1044 21),Z4678,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1972 37),(R Z6264 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2854,Z7205,Z2854,Z2854⟩,Z3649⟩,⟨⟨Z1351,(R Z5468 u36 36),Z1351,Z1351⟩,⟨(R u108 Z2259 108),(R Z6570 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7357,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,(R Z4082 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4214 u36 36),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z1389 91),(R Z5613 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2285 37),(R Z6622 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3143 121),Z7395,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4416,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1544,Z5857,Z1544,Z1544⟩,⟨(R u108 Z2467 108),(R (R Z6831 u68 68) u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3274,(R Z7733 u104 104),Z3274,Z3274⟩⟩,⟨⟨Z898,(R Z4570 u36 36),Z898,Z898⟩,⟨(R Z1786 u36 36),(R Z6149 u71 71),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u101 Z2729 101),(R Z7119 u71 71),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3403⟩,⟨⟨(R u88 Z1136 88),Z4726,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u121 Z2109 121),Z6390,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7254,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3750⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z4262,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R u91 Z1424 91),(R Z5710 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u14 Z2336 14),Z6701,(R u14 Z2336 14),(R u14 Z2336 14)⟩,⟨Z3186,Z7529,Z3186,Z3186⟩⟩,⟨⟨Z618,Z4462,Z618,Z618⟩,⟨(R u27 Z1572 27),(R Z5964 u68 68),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u52 Z2553 52),(R Z6853 u68 68),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3295,Z7766,Z3295,Z3295⟩⟩,⟨⟨Z929,Z4610,Z929,Z929⟩,⟨(R u37 Z1883 37),Z6197,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2792,(R Z7140 u71 71),Z2792,Z2792⟩,Z3525⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),Z5369,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨(R u108 Z2158 108),Z6509,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2945 121),Z7281,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4304,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1494 u85 85),(R Z5757 u36 36),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2383,(R Z6748 u68 68),Z2383,Z2383⟩,⟨Z3205,Z7556,Z3205,Z3205⟩⟩,⟨⟨(R u14 (R u6 Z689 6) 14),Z4506,(R u14 (R u6 Z689 6) 14),(R u14 (R u6 Z689 6) 14)⟩,⟨(R (R Z1631 u16 16) u24 24),(R Z6005 u68 68),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R Z2593 u116 116),(R Z6882 u68 68),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3314,(R Z7803 u104 104),Z3314,Z3314⟩⟩,⟨⟨(R u91 Z980 91),Z4650,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1904 101),Z6227,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2824,(R Z7171 u71 71),Z2824,Z2824⟩,Z3615⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),Z5414,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2207,(R Z6540 u104 104),Z2207,Z2207⟩,⟨(R u121 Z2976 121),Z7319,(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z3881⟩⟩,⟨⟨⟨Z501,Z4356,Z501,Z501⟩,⟨Z1511,(R Z5783 u36 36),Z1511,Z1511⟩,⟨Z2428,(R Z6773 u68 68),Z2428,Z2428⟩,⟨Z3257,Z7702,Z3257,Z3257⟩⟩,⟨⟨(R u80 Z809 80),Z4539,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6106 u71 71),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2651 52),(R Z7059 u71 71),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3352,Z7847,Z3352,Z3352⟩⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z4686,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1996 101),Z6286,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2858,Z7210,Z2858,Z2858⟩,Z3668⟩,⟨⟨Z1356,Z5491,Z1356,Z1356⟩,⟨(R u108 Z2263 108),Z6590,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u52 Z3070 52),(R Z7362 u104 104),(R u52 Z3070 52),(R u52 Z3070 52)⟩,Z4090⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31511 ok31511)
