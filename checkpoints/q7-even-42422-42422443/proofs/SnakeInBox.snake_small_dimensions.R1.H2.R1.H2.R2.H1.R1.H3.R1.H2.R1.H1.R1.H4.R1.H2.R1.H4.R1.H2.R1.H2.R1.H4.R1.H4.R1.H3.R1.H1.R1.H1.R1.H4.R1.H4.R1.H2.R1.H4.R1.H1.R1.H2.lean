import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s34537 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391859) (lf 57349) (lf 57349)) (node (lf 88521357631633) (lf 8264898036627138740254) (lf 88521357631633) (lf 88521357631633)) (node (lf 68723570810909) (lf 7231817308207136849932) (lf 68723570810909) (lf 68723570810909)) (lf 1867944)) (node (node (lf 92919001325703) (lf 107212853608476) (lf 92919001325703) (lf 92919001325703)) (node (lf 8486285992611741450374) (lf 936847137911209992) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 565315) (lf 6051252716781923729434) (lf 565315) (lf 565315)) (lf 16980549845)) (node (node (lf 7674638256168252850312) (lf 125357412614216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11879702671) (lf 1112497970349654048) (lf 11879702671) (lf 11879702671)) (node (lf 16040730831) (lf 7674728336952530599984) (lf 16040730831) (lf 16040730831)) (lf 3547567)) (node (node (lf 2214830107) (lf 954862086713409588) (lf 2214830107) (lf 2214830107)) (node (lf 1098981675319574692) (lf 5239505895649074839560) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 191321466372124) (lf 3277117))) (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 8264866511433774596240) (lf 783720900679024684) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115557073053) (lf 6936768482219049484300) (lf 106115557073053) (lf 106115557073053)) (lf 69826572574823)) (node (node (lf 9887652997285959254020) (lf 107213658914856) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12416524453) (lf 806241099718197260) (lf 12416524453) (lf 12416524453)) (node (lf 1026937276495052932) (lf 7231970438291049119770) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2056315)) (node (node (lf 5704687645) (lf 125357412712548) (lf 5704687645) (lf 5704687645)) (node (lf 35737416622125) (lf 936838890433151012) (lf 35737416622125) (lf 35737416622125)) (lf 1008921229322190992) (lf 3244303)) (node (node (lf 4093878285) (lf 1008922874427998292) (lf 4093878285) (lf 4093878285)) (node (lf 2023591) (lf 7305550239107557474312) (lf 2023591) (lf 2023591)) (lf 1843409) (lf 3227975))) (node (node (node (lf 9463472261) (lf 13087408200) (lf 9463472261) (lf 9463472261)) (node (lf 29140078338083) (lf 837765196256067630) (lf 29140078338083) (lf 29140078338083)) (node (lf 12953575599) (lf 6493947546356924235790) (lf 12953575599) (lf 12953575599)) (lf 1144045712428351662)) (node (node (lf 113811198713999) (lf 954870335063883822) (lf 113811198713999) (lf 113811198713999)) (node (lf 26941055082509) (lf 1112479277443743758) (lf 26941055082509) (lf 26941055082509)) (node (lf 1477224663142154248) (lf 7231916398394055458848) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 8389566525)) (node (node (lf 14429708439) (lf 810733704497758236) (lf 14429708439) (lf 14429708439)) (node (lf 106114751783081) (lf 936845487502917680) (lf 106114751783081) (lf 106114751783081)) (lf 696389) (lf 3244315)) (node (node (lf 18144022421519) (lf 8486213928416270598172) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953526425) (lf 8781370829800298774536) (lf 12953526425) (lf 12953526425)) (lf 1876195) (lf 3408215))) (node (node (node (lf 10134560903) (lf 954870333587488792) (lf 10134560903) (lf 10134560903)) (node (lf 8412526040113757855906) (lf 720650715156185096) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11806208975238779502624) (lf 8781388847497343172622) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 2056371)) (node (node (lf 114909770817679) (lf 107214866546746) (lf 114909770817679) (lf 114909770817679)) (node (lf 103915728511117) (lf 1112477079225761818) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027432077) (lf 7674638258362913259556) (lf 14027432077) (lf 14027432077)) (lf 17114833121)) (node (node (lf 828750302635278472) (lf 92368641327144) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1482931) (lf 936856480001851443) (lf 1482931) (lf 1482931)) (lf 15101255833) (lf 3440943)) (node (node (lf 855771900802187414) (lf 7084387479601361141788) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1548349) (lf 7305793433487435923464) (lf 1548349) (lf 1548349)) (lf 13208400238163494748198) (lf 3391845)))) (node (node (node (node (lf 286727) (lf 3252619) (lf 286727) (lf 286727)) (node (lf 106113677910169) (lf 8264925058224903012382) (lf 106113677910169) (lf 106113677910169)) (node (lf 95509714830349899516968988) (lf 6051252709085342334988) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 16980418733)) (node (node (lf 684626317392527492) (lf 878300893987373086) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 31339370061861) (lf 1071955126732570632) (lf 31339370061861) (lf 31339370061861)) (node (lf 1614019) (lf 7305631313796454940698) (lf 1614019) (lf 1614019)) (lf 16443416757)) (node (node (lf 221203) (lf 138551552344136) (lf 221203) (lf 221203)) (node (lf 131404458762415) (lf 1112503467907874848) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040714383) (lf 8781587024572645507120) (lf 16040714383) (lf 16040714383)) (lf 3227913)) (node (node (lf 1946378253) (lf 1144013271063314484) (lf 1946378253) (lf 1946378253)) (node (lf 1515699) (lf 6493884492663606050824) (lf 1515699) (lf 1515699)) (lf 8523620439) (lf 3375425))) (node (node (node (lf 873787397950718084) (lf 3383707) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8265006124671490523280) (lf 7822230229749414133804) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 139100905906333) (lf 8781442889593360089100) (lf 139100905906333) (lf 139100905906333)) (lf 69826438324327)) (node (node (lf 918820095555379332) (lf 878300894926897196) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12416524425) (lf 1112496869495832588) (lf 12416524425) (lf 12416524425)) (node (lf 98531217785703672605851654) (lf 7674728324857902694426) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8523833451)) (node (node (lf 10182981059645553131524) (lf 13087211632) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 62126769446959) (lf 846773490995847216) (lf 62126769446959) (lf 62126769446959)) (lf 12470386349580669698066) (lf 3178773)) (node (node (lf 88521223397517) (lf 125353990160484) (lf 88521223397517) (lf 88521223397517)) (node (lf 3825639449) (lf 6493947543058389352456) (lf 3825639449) (lf 3825639449)) (lf 1859683) (lf 3539273))) (node (node (node (lf 13221601413) (lf 123158389719136) (lf 13221601413) (lf 13221601413)) (node (lf 55528894308389) (lf 98963563282484) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325087) (lf 6051252710184853962766) (lf 12819325087) (lf 12819325087)) (lf 1657386792661942320)) (node (node (lf 927828394321764486) (lf 1135014320159031342) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12685025453) (lf 1112492471583473678) (lf 12685025453) (lf 12685025453)) (node (lf 647179) (lf 7231970441589584003104) (lf 647179) (lf 647179)) (lf 16980598973)) (node (node (lf 2214797335) (lf 954848892573876252) (lf 2214797335) (lf 2214797335)) (node (lf 97318390276241) (lf 1071953476324278320) (lf 97318390276241) (lf 97318390276241)) (lf 134154714497220) (lf 3211553)) (node (node (lf 2080595991) (lf 6346436651858344083484) (lf 2080595991) (lf 2080595991)) (node (lf 11584834534455804051482) (lf 7305649318299359805448) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 15369789605) (lf 3178845))) (node (node (node (lf 11208351879) (lf 1135014318682636312) (lf 11208351879) (lf 11208351879)) (node (lf 8412526040113757855876) (lf 806241099449761800) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12953575601) (lf 7674638246268285353998) (lf 12953575601) (lf 12953575601)) (lf 9224480056518695862450)) (node (node (lf 114908697043081) (lf 1135014320964337722) (lf 114908697043081) (lf 114908697043081)) (node (lf 12684992677) (lf 936833392875012122) (lf 12684992677) (lf 12684992677)) (node (lf 1695823) (lf 7674692301558441803812) (lf 1695823) (lf 1695823)) (lf 17047716064)) (node (node (lf 10404224882845128286218) (lf 864785696119324716) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1482805) (lf 1071964470836232243) (lf 1482805) (lf 1482805)) (lf 123159665344664) (lf 3309873)) (node (node (lf 18144022470681) (lf 8412580074508629049372) (lf 18144022470681) (lf 18144022470681)) (node (lf 33539064504365) (lf 8781541966586139164680) (lf 33539064504365) (lf 33539064504365)) (lf 15504007335) (lf 3424615)))) (node (node (node (node (lf 548883) (lf 3449251) (lf 548883) (lf 548883)) (node (lf 88521223381137) (lf 6641602578033813061672) (lf 88521223381137) (lf 88521223381137)) (node (lf 139101174472891) (lf 7305631306099873546252) (lf 139101174472891) (lf 139101174472891)) (lf 16913301676)) (node (node (lf 756688309946753156) (lf 107212987826206) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 10920724719606218145800) (lf 720652909616037900) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1613893) (lf 7305649328194964455450) (lf 1613893) (lf 1613893)) (lf 974951)) (node (node (lf 10403111059) (lf 116561319690324) (lf 10403111059) (lf 10403111059)) (node (lf 12819226767) (lf 792723702357032996) (lf 12819226767) (lf 12819226767)) (node (lf 1513262256791076936) (lf 7674737350748855124028) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 3178765)) (node (node (lf 1946378253) (lf 1008911879311720512) (lf 1946378253) (lf 1946378253)) (node (lf 2023609) (lf 7674476113383164837896) (lf 2023609) (lf 2023609)) (lf 1576329145255379022) (lf 3178821))) (node (node (node (lf 2483101701) (lf 107212988088350) (lf 2483101701) (lf 2483101701)) (node (lf 11208532131) (lf 7084387488397454164012) (lf 11208532131) (lf 11208532131)) (node (lf 4362592303) (lf 8781496932788888633356) (lf 4362592303) (lf 4362592303)) (lf 110621361578709332567638062)) (node (node (lf 1171471) (lf 954870334929666092) (lf 1171471) (lf 1171471)) (node (lf 12550791331) (lf 936847138179645452) (lf 12550791331) (lf 12550791331)) (node (lf 1035941177349128326) (lf 8781587012478017601562) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16980599003)) (node (node (lf 5838675991) (lf 139651063988344) (lf 5838675991) (lf 5838675991)) (node (lf 62126769446953) (lf 882803945067020336) (lf 62126769446953) (lf 62126769446953)) (lf 14698602707) (lf 3293461)) (node (node (lf 87971467575436) (lf 8264843990133075312664) (lf 87971467575436) (lf 87971467575436)) (node (lf 8120705081) (lf 7674539163777948139528) (lf 8120705081) (lf 8120705081)) (lf 15504023779) (lf 3178833))) (node (node (node (lf 1006706695) (lf 13087408248) (lf 1006706695) (lf 1006706695)) (node (lf 88255274378863047984037892) (lf 105560633049152) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325151) (lf 7305631307199385174030) (lf 17114325151) (lf 17114325151)) (lf 2023669)) (node (node (lf 79724190736521) (lf 954870335466537012) (lf 79724190736521) (lf 79724190736521)) (node (lf 11611185293) (lf 1112496869630050318) (lf 11611185293) (lf 11611185293)) (node (lf 1679555) (lf 7305793446681575456800) (lf 1679555) (lf 1679555)) (lf 16980549821)) (node (node (lf 10330428900450345598984) (lf 1134992877669023772) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 797232803100295312) (lf 936852081955274803) (lf 797232803100295312) (lf 797232803100295312)) (lf 12618104419007622332438) (lf 3195173)) (node (node (lf 88521357615255) (lf 774704905868115996) (lf 88521357615255) (lf 88521357615255)) (node (lf 11585104751532957909018) (lf 7231916385199915925512) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 16443547813) (lf 3293533))) (node (node (node (lf 1122313) (lf 878297595318222876) (lf 1122313) (lf 1122313)) (node (lf 6912598055) (lf 882803942382665736) (lf 6912598055) (lf 6912598055)) (node (lf 12953559217) (lf 7674692289463813898254) (lf 12953559217) (lf 12953559217)) (lf 8121131093)) (node (node (lf 97317584773257) (lf 1026927930309902400) (lf 97317584773257) (lf 97317584773257)) (node (lf 26941189316623) (lf 806234503990509600) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436465167) (lf 7674737337554715590692) (lf 5436465167) (lf 5436465167)) (lf 17047486656)) (node (node (lf 102814874558611) (lf 94567664582700) (lf 102814874558611) (lf 102814874558611)) (node (lf 7852171301) (lf 936857586157355078) (lf 7852171301) (lf 7852171301)) (lf 14698569883) (lf 3424567)) (node (node (lf 53330676293663) (lf 954848890426392604) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723570860077) (lf 6493893502061884063756) (lf 68723570860077) (lf 68723570860077)) (lf 131407143526599) (lf 3539307)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 123708011454621) (lf 810740299420041256) (lf 123708011454621) (lf 123708011454621)) (node (lf 139100906021021) (lf 7231862344203410636812) (lf 139100906021021) (lf 139100906021021)) (lf 1957999)) (node (node (lf 1155085) (lf 878300894658461736) (lf 1155085) (lf 1155085)) (node (lf 11342766217) (lf 738667308125552652) (lf 11342766217) (lf 11342766217)) (node (lf 11953940565910645915652) (lf 7231916395095520575514) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 2023639)) (node (node (lf 5704458259) (lf 1026943873429831776) (lf 5704458259) (lf 5704458259)) (node (lf 131404458745999) (lf 882795694904606756) (lf 131404458745999) (lf 131404458745999)) (node (lf 123709085573265) (lf 8781541999571487998020) (lf 123709085573265) (lf 123709085573265)) (lf 3293453)) (node (node (lf 270365) (lf 123154966773832) (lf 270365) (lf 270365)) (node (lf 1564839) (lf 6051171642093026263048) (lf 1564839) (lf 1564839)) (lf 794705) (lf 3293509))) (node (node (node (lf 4630618117) (lf 107214061830190) (lf 4630618117) (lf 4630618117)) (node (lf 1859747) (lf 8265105209906579554348) (lf 1859747) (lf 1859747)) (node (lf 8523341883) (lf 7674737324360576057356) (lf 8523341883) (lf 8523341883)) (lf 139654017630414)) (node (node (lf 81605370723245044522893318) (lf 1135014320024813612) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12483657890) (lf 1071955127001006092) (lf 12483657890) (lf 12483657890)) (node (lf 40136939708425) (lf 7305649331493499338784) (lf 40136939708425) (lf 40136939708425)) (lf 16846119099)) (node (node (lf 10671562903) (lf 1008889889079164952) (lf 10671562903) (lf 10671562903)) (node (lf 11216124835161333678120) (lf 891809491229130800) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 1744981) (lf 3490073)) (node (node (lf 103364831715468) (lf 6420178592157042720796) (lf 103364831715468) (lf 103364831715468)) (node (lf 12953526453) (lf 6936696422425988169736) (lf 12953526453) (lf 12953526453)) (lf 64328208785445) (lf 3293521))) (node (node (node (lf 4764852231) (lf 878288798956634136) (lf 4764852231) (lf 4764852231)) (node (lf 125905692598437) (lf 1112466082901360648) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738222010417) (lf 6936714440123032567822) (lf 35738222010417) (lf 35738222010417)) (lf 2007219)) (node (node (lf 88520417992841) (lf 107214464221236) (lf 88520417992841) (lf 88520417992841)) (node (lf 1417357) (lf 1112503466699915278) (lf 1417357) (lf 1417357)) (node (lf 1794243) (lf 8781541979780278698016) (lf 1794243) (lf 1794243)) (lf 14093884496544902529086)) (node (node (lf 101715631349897) (lf 774711504548495400) (lf 101715631349897) (lf 101715631349897)) (node (lf 434227) (lf 1071960072789655603) (lf 434227) (lf 434227)) (lf 118211661586583) (lf 3326245)) (node (node (lf 105014166282383) (lf 8264952078723155656732) (lf 105014166282383) (lf 105014166282383)) (node (lf 138001394393243) (lf 7231970428395444469768) (lf 138001394393243) (lf 138001394393243)) (lf 15369543845) (lf 3277151))) (node (node (node (lf 9740205152082650513412) (lf 107212853280796) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15503532199) (lf 891811141637423112) (lf 15503532199) (lf 15503532199)) (node (lf 12953526433) (lf 8781532962685419290638) (lf 12953526433) (lf 12953526433)) (lf 8389566517)) (node (node (lf 6493974569610265067656) (lf 1135014321366990912) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11142328850567662002214) (lf 882803943993278496) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 909391) (lf 7305757426680649449520) (lf 909391) (lf 909391)) (lf 3227907)) (node (node (lf 981871590655615122) (lf 954858788178526254) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846777897163571364) (lf 1112519963132674118) (lf 846777897163571364) (lf 846777897163571364)) (lf 6510256157) (lf 3391803)) (node (node (lf 87046201075363972919820312) (lf 9371909845535072895004) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 68723839311925) (lf 8781289767206029213708) (lf 68723839311925) (lf 68723839311925)) (lf 15436906664) (lf 3441009))))) (node (node (node (node (node (lf 155653) (lf 3424627) (lf 155653) (lf 155653)) (node (lf 106113677910173) (lf 7895981169550786134046) (lf 106113677910173) (lf 106113677910173)) (node (lf 95507501207548606221221916) (lf 7305604284502109274124) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 7449960547)) (node (node (lf 92918464454789) (lf 107212853674012) (lf 92918464454789) (lf 92918464454789)) (node (lf 1384489) (lf 936823497270362120) (lf 1384489) (lf 1384489)) (node (lf 581699) (lf 6493974574551758274586) (lf 581699) (lf 581699)) (lf 16980549813)) (node (node (lf 7674638256168252833928) (lf 126456924258376) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040468655) (lf 936836688792412192) (lf 16040468655) (lf 16040468655)) (node (lf 14027448463) (lf 8781532981377116962864) (lf 14027448463) (lf 14027448463)) (lf 3383707)) (node (node (lf 18143888236557) (lf 1008905282241953844) (lf 18143888236557) (lf 18143888236557)) (node (lf 516153) (lf 5682227753418909384712) (lf 516153) (lf 516153)) (lf 191323345518620) (lf 3309885))) (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (node (lf 8265006124671624773784) (lf 6862999537914772619308) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139101174472861) (lf 7231916387398939181068) (lf 139101174472861) (lf 139101174472861)) (lf 62129856897071)) (node (node (lf 86321394720901) (lf 107213658980392) (lf 86321394720901) (lf 86321394720901)) (node (lf 11342749833) (lf 1112485874379390988) (lf 11342749833) (lf 11342749833)) (node (lf 1630279) (lf 7674692296060883664922) (lf 1630279) (lf 1630279)) (lf 8523849851)) (node (node (lf 10182836931263069306884) (lf 125357412778084) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 62125695688749) (lf 1112503468176310308) (lf 62125695688749) (lf 62125695688749)) (lf 123159329751184) (lf 3260687)) (node (node (lf 237581) (lf 1135023663994601556) (lf 237581) (lf 237581)) (node (lf 2023575) (lf 7674485120582419595272) (lf 2023575) (lf 2023575)) (lf 15101206689) (lf 3375433))) (node (node (node (lf 11074084997) (lf 116561319952468) (lf 11074084997) (lf 11074084997)) (node (lf 55528894275619) (lf 8265006131814288850990) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953575583) (lf 7231817309306648477710) (lf 12953575583) (lf 12953575583)) (lf 62129856716849)) (node (node (lf 113811198697607) (lf 963877534318641198) (lf 113811198697607) (lf 113811198697607)) (node (lf 33538393350157) (lf 806241099852414990) (lf 33538393350157) (lf 33538393350157)) (node (lf 1477224663142137864) (lf 7305703374689027883040) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 1711436586065756220)) (node (node (lf 14429642887) (lf 837755302262030364) (lf 14429642887) (lf 14429642887)) (node (lf 97318524493969) (lf 1112503468981616688) (lf 97318524493969) (lf 97318524493969)) (lf 958549) (lf 3277083)) (node (node (lf 2214846487) (lf 711654510547943452) (lf 2214846487) (lf 2214846487)) (node (lf 12416524441) (lf 6493992579054663139336) (lf 12416524441) (lf 12416524441)) (lf 15369789637) (lf 3424599))) (node (node (node (lf 11208302727) (lf 1008913529116033048) (lf 11208302727) (lf 11208302727)) (node (lf 8412490009117514285188) (lf 1112477078017802248) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11806208975238511067168) (lf 6936768483318561112078) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 1859795)) (node (node (lf 114910844559503) (lf 954870335869190202) (lf 114910844559503) (lf 114910844559503)) (node (lf 12685025453) (lf 806241100657721370) (lf 12685025453) (lf 12685025453)) (node (lf 1679557) (lf 8781442902787499622436) (lf 1679557) (lf 1679557)) (lf 17114833089)) (node (node (lf 1269787) (lf 783720902826508332) (lf 1269787) (lf 1269787)) (node (lf 1532083) (lf 936856486645727300) (lf 1532083) (lf 1532083)) (lf 15101239449) (lf 3178801)) (node (node (lf 855771900802187406) (lf 8264979100320919928860) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 35738222026805) (lf 7674728314962298044424) (lf 35738222026805) (lf 35738222026805)) (lf 13208400242012120989734) (lf 3457381)))) (node (node (node (node (lf 548871) (lf 3375481) (lf 548871) (lf 548871)) (node (lf 123705863954585) (lf 810734799177547806) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557187765) (lf 6493974566855176880140) (lf 106115557187765) (lf 106115557187765)) (lf 15369609389)) (node (node (lf 756683911430455428) (lf 107212987498526) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26940786647049) (lf 1071931486091722760) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630403) (lf 7674566195271317061658) (lf 1630403) (lf 1630403)) (lf 1135041811574325428)) (node (node (lf 679955) (lf 139651063988296) (lf 679955) (lf 679955)) (node (lf 131403519221903) (lf 1071944679626792992) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071971074416623758) (lf 7305793462074738245692) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 3260681)) (node (node (lf 4093878299) (lf 864793392700719162) (lf 4093878299) (lf 4093878299)) (node (lf 1564857) (lf 6936606350433440595976) (lf 1564857) (lf 1564857)) (lf 6510272543) (lf 3440961))) (node (node (node (lf 1089541) (lf 3441023) (lf 1089541) (lf 1089541)) (node (lf 1335331) (lf 8264952087519248678956) (lf 1335331) (lf 1335331)) (node (lf 9298023808194401697964) (lf 7231970430594467725324) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 61030076833839)) (node (node (lf 918828891648401540) (lf 878304193461829676) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 6789194545579406164104) (lf 891811141905858572) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 98531217821735768159698950) (lf 8781532969282489057306) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8523833403)) (node (node (lf 10182981059645553180676) (lf 138551552344176) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 35737416605737) (lf 846775148047990832) (lf 35737416605737) (lf 35737416605737)) (lf 14430150867) (lf 3195157)) (node (node (lf 103914654638235) (lf 1144039659342381156) (lf 103914654638235) (lf 103914654638235)) (node (lf 8120639541) (lf 6936669400828223897608) (lf 8120639541) (lf 8120639541)) (lf 6913040483) (lf 3162443))) (node (node (node (lf 13221798021) (lf 125357412974692) (lf 13221798021) (lf 13221798021)) (node (lf 55528894341157) (lf 8265096207105371308084) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325179) (lf 6493974567954688507918) (lf 17114325179) (lf 17114325179)) (lf 202317723467824)) (node (node (lf 927837190414786694) (lf 878304193998700596) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11879686285) (lf 882783596854009870) (lf 11879686285) (lf 11879686285)) (node (lf 876611) (lf 7305757417884556427296) (lf 876611) (lf 876611)) (lf 2072821)) (node (node (lf 2214797321) (lf 1008892088102420508) (lf 2214797321) (lf 2214797321)) (node (lf 106114751766673) (lf 1112519961656279088) (lf 106114751766673) (lf 106114751766673)) (lf 1761367) (lf 3277089)) (node (node (lf 2080595983) (lf 7084306414808068325404) (lf 2080595983) (lf 2080595983)) (node (lf 11585104751533025091634) (lf 7674584199774221926408) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 2007269) (lf 3195229))) (node (node (node (lf 13355835527) (lf 1144021517937393688) (lf 13355835527) (lf 13355835527)) (node (lf 3154452519) (lf 1112485874110955528) (lf 3154452519) (lf 3154452519)) (node (lf 12953575585) (lf 8781442890692871716878) (lf 12953575585) (lf 12953575585)) (lf 2007157)) (node (node (lf 97317584773261) (lf 1144021520219095098) (lf 97317584773261) (lf 97317584773261)) (node (lf 11611185293) (lf 1112503467505221658) (lf 11611185293) (lf 11611185293)) (node (lf 5436465223) (lf 7305793448880598712356) (lf 5436465223) (lf 5436465223)) (lf 17047716032)) (node (node (lf 10404224881745549475850) (lf 94567664255020) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 33538930286629) (lf 1071964475467087940) (lf 33538930286629) (lf 33538930286629)) (lf 14363033752) (lf 3391797)) (node (node (lf 35736342749213) (lf 864776897878818844) (lf 35736342749213) (lf 35736342749213)) (node (lf 33539064504349) (lf 8781587002582412951560) (lf 33539064504349) (lf 33539064504349)) (lf 16040911047) (lf 3539303)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677893785) (lf 774711499716657192) (lf 106113677893785) (lf 106113677893785)) (node (lf 103916399665309) (lf 7674566187574735667212) (lf 103916399665309) (lf 103916399665309)) (lf 15302492332)) (node (node (lf 106507) (lf 107212987891742) (lf 106507) (lf 106507)) (node (lf 92919941079177) (lf 806232303625043980) (lf 92919941079177) (lf 92919941079177)) (node (lf 55531042054213) (lf 7674584209669826576410) (lf 55531042054213) (lf 55531042054213)) (lf 974935)) (node (node (lf 14161207443) (lf 116561319755860) (lf 14161207443) (lf 14161207443)) (node (lf 16040583343) (lf 846775147242684452) (lf 16040583343) (lf 16040583343)) (node (lf 1513271052884099144) (lf 8781541995173441486908) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 3195149)) (node (node (lf 4093878299) (lf 1026926277821235264) (lf 4093878299) (lf 4093878299)) (node (lf 1564851) (lf 8781280757807751200776) (lf 1564851) (lf 1564851)) (lf 1576312651909808158) (lf 3195205))) (node (node (node (lf 4630585349) (lf 107213659177000) (lf 4630585349) (lf 4630585349)) (node (lf 1351843) (lf 837764096207568940) (lf 1351843) (lf 1351843)) (node (lf 4362592287) (lf 7305793435686459179020) (lf 4362592287) (lf 4362592287)) (lf 110621361578709332299202606)) (node (node (lf 9961593097067773902854) (lf 963877534184423468) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 102266259734690) (lf 936825696293617676) (lf 102266259734690) (lf 102266259734690)) (node (lf 1035945575395639430) (lf 6493992592248802672672) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16980598971)) (node (node (lf 2080563219) (lf 774702708455473176) (lf 2080563219) (lf 2080563219)) (node (lf 11215908654132681343016) (lf 882802291974373424) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 14430134419) (lf 3326229)) (node (node (lf 103364831715482) (lf 6641602569237720039448) (lf 103364831715482) (lf 103364831715482)) (node (lf 3825541145) (lf 8781343808202534502408) (lf 3825541145) (lf 3825541145)) (lf 1035953273856082082) (lf 3211601))) (node (node (node (lf 4764803079) (lf 138551552508028) (lf 4764803079) (lf 4764803079)) (node (lf 88255274414894044026257412) (lf 1008923971792142422) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 7674566188674247294990) (lf 1581121) (lf 1581121)) (lf 2056437)) (node (node (lf 88520417992845) (lf 1008913530995081268) (lf 88520417992845) (lf 88520417992845)) (node (lf 1417381) (lf 891811142040076302) (lf 1417381) (lf 1417381)) (node (lf 1794253) (lf 7674728328156437577760) (lf 1794253) (lf 1794253)) (lf 2089087)) (node (node (lf 88520954929289) (lf 1144000076923781148) (lf 88520954929289) (lf 88520954929289)) (node (lf 864788446912544912) (lf 936852088599216188) (lf 864788446912544912) (lf 864788446912544912)) (lf 14430134471) (lf 3227941)) (node (node (lf 88521357615247) (lf 6862999529118679597084) (lf 88521357615247) (lf 88521357615247)) (node (lf 12819341499) (lf 7305703361494888349704) (lf 12819341499) (lf 12819341499)) (lf 15369543845) (lf 3342685))) (node (node (node (lf 40134926082057) (lf 878300893853155356) (lf 40134926082057) (lf 40134926082057)) (node (lf 11342766243) (lf 882780301741817864) (lf 11342766243) (lf 11342766243)) (node (lf 12953559201) (lf 8781496933888400261134) (lf 12953559201) (lf 12953559201)) (lf 8121131061)) (node (node (lf 114909770817673) (lf 105560633008192) (lf 114909770817673) (lf 114909770817673)) (node (lf 34637904994319) (lf 806241101060374560) (lf 34637904994319) (lf 34637904994319)) (node (lf 647239) (lf 8781541981979301953572) (lf 647239) (lf 647239)) (lf 16913268928)) (node (node (lf 120409073885339) (lf 94567664648236) (lf 120409073885339) (lf 120409073885339)) (node (lf 93091568025198314593337380) (lf 1112503470458011718) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 16846119067) (lf 3506487)) (node (node (lf 53330676293661) (lf 954848890963263516) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723570860061) (lf 7231763265011608305676) (lf 68723570860061) (lf 68723570860061)) (lf 9076870067985174806694) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 106113677861009) (lf 7084387486198430908456) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115557138605) (lf 7305649320498383061004) (lf 106115557138605) (lf 106115557138605)) (lf 62129856929895)) (node (node (lf 1206980094170578948) (lf 878307491728326696) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 97318121808009) (lf 806234502648332300) (lf 97318121808009) (lf 97318121808009)) (node (lf 1026937276964839618) (lf 7305703371390492999706) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 206716307161204)) (node (node (lf 3557007385) (lf 123152819290123) (lf 3557007385) (lf 3557007385)) (node (lf 8781505959783715618958) (lf 891811143516471332) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 123159329751244) (lf 8781587035567761784900) (lf 123159329751244) (lf 123159329751244)) (lf 3326221)) (node (node (lf 33537319477261) (lf 126453501706312) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564823) (lf 6493893499862860808200) (lf 1564823) (lf 1564823)) (lf 794657) (lf 3342661))) (node (node (node (lf 303109) (lf 107214464483380) (lf 303109) (lf 303109)) (node (lf 1351717) (lf 9371909854331165917228) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 8781541968785162420236) (lf 4228243487) (lf 4228243487)) (lf 139654017630382)) (node (node (lf 96216999387271) (lf 878300895061114926) (lf 96216999387271) (lf 96216999387271)) (node (lf 12483674274) (lf 1112519959240359948) (lf 12483674274) (lf 12483674274)) (node (lf 44535120453641) (lf 7674584212968361459744) (lf 44535120453641) (lf 44535120453641)) (lf 1144052860663316666)) (node (node (lf 10268893319) (lf 711654512695427100) (lf 10268893319) (lf 10268893319)) (node (lf 11216124835161333661736) (lf 1112497971423395888) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 5704933445) (lf 3522841)) (node (node (lf 1302559) (lf 6862900449926877265948) (lf 1302559) (lf 1302559)) (node (lf 12416622761) (lf 7231844327605877866504) (lf 12416622761) (lf 12416622761)) (lf 1603345245797105732) (lf 3342673))) (node (node (node (lf 4764917767) (lf 878296495538143256) (lf 4764917767) (lf 4764917767)) (node (lf 125906229469349) (lf 806222407751811080) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738221944865) (lf 7231862345302922264590) (lf 35738221944865) (lf 35738221944865)) (lf 2023603)) (node (node (lf 97316511015049) (lf 107214464286772) (lf 97316511015049) (lf 97316511015049)) (node (lf 103915728511141) (lf 720660606197432346) (lf 103915728511141) (lf 103915728511141)) (node (lf 119860593524930) (lf 8781587015776552484896) (lf 119860593524930) (lf 119860593524930)) (lf 17114816751)) (node (node (lf 10805780617) (lf 783718703803252776) (lf 10805780617) (lf 10805780617)) (node (lf 483379) (lf 1071960077420576828) (lf 483379) (lf 483379)) (lf 1108003719927611542) (lf 3375401)) (node (node (lf 87421577519247) (lf 810733702350274588) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325083) (lf 7305757404690416893960) (lf 12819325083) (lf 12819325083)) (lf 1892455) (lf 3318163))) (node (node (node (lf 9740205152083657170950) (lf 954870333855924252) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 15503515811) (lf 891787500996575240) (lf 15503515811) (lf 15503515811)) (node (lf 12953460897) (lf 7674737325460087685134) (lf 12953460897) (lf 12953460897)) (lf 7852564565)) (node (node (lf 7674566190327676371080) (lf 116561319460936) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11142328850567662002190) (lf 882793495881351200) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 647183) (lf 7674692308155511570480) (lf 647183) (lf 647183)) (lf 3326211)) (node (node (lf 981886983818403986) (lf 95667176210478) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9002857885867424759972) (lf 1071971067906097203) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 8389402653) (lf 3440955)) (node (node (lf 10625756967207516225564) (lf 1008892085954936860) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723839311917) (lf 5903651734897633214476) (lf 68723839311917) (lf 68723839311917)) (lf 15436906664) (lf 3457393))))) (node (node (node (node (node (lf 286725) (lf 3473779) (lf 286725) (lf 286725)) (node (lf 123705863954589) (lf 8264916051025648255006) (lf 123705863954589) (lf 123705863954589)) (node (lf 95509714830349899919622172) (lf 7674539165976971395084) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 8255299691)) (node (node (lf 92919001391241) (lf 1135014318951071772) (lf 92919001391241) (lf 92919001391241)) (node (lf 26940786663461) (lf 1112503466297262088) (lf 26940786663461) (lf 26940786663461)) (node (lf 680003) (lf 6936696432321592819738) (lf 680003) (lf 680003)) (lf 16443547861)) (node (node (lf 1204243) (lf 13087146056) (lf 1204243) (lf 1204243)) (node (lf 97318524477583) (lf 936847139521822752) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040714439) (lf 7674737344151785357360) (lf 16040714439) (lf 16040714439)) (lf 3178761)) (node (node (lf 33537319477275) (lf 1035926880006225972) (lf 33537319477275) (lf 33537319477275)) (node (lf 516135) (lf 5903588682303826657288) (lf 516135) (lf 516135)) (lf 191323345420316) (lf 3326269))) (node (node (node (lf 1597587) (lf 3539325) (lf 1597587) (lf 1597587)) (node (lf 8265006124671624773776) (lf 7084360466799689891884) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 103915996946589) (lf 7305703363693911605260) (lf 103915996946589) (lf 103915996946589)) (lf 69826572574767)) (node (node (lf 95118293082253) (lf 1135014319756378152) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416589993) (lf 846775145632071692) (lf 12416589993) (lf 12416589993)) (node (lf 98531217821735768226848834) (lf 8781496940485470027802) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 8389615723)) (node (node (lf 10182981046451145162756) (lf 1135032463510175844) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 35737416622121) (lf 1071946878650048548) (lf 35737416622121) (lf 35737416622121)) (lf 123159329734800) (lf 3293455)) (node (node (lf 499741) (lf 123154966970464) (lf 499741) (lf 499741)) (node (lf 9076653869361316282518) (lf 8781289765007005958152) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 1843361) (lf 3408201))) (node (node (node (lf 13221568645) (lf 117660831580246) (lf 13221568645) (lf 13221568645)) (node (lf 29140078370853) (lf 1008901981559586862) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114341567) (lf 7674539167076483022862) (lf 17114341567) (lf 17114341567)) (lf 202317723713616)) (node (node (lf 113811198828687) (lf 107214061568046) (lf 113811198828687) (lf 113811198828687)) (node (lf 33538124849165) (lf 1112485874513608718) (lf 33538124849165) (lf 33538124849165)) (node (lf 647235) (lf 7674638256163890004000) (lf 647235) (lf 647235)) (lf 2072827)) (node (node (lf 7895918115861830975622) (lf 864776900026302492) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751783057) (lf 1071953475719815216) (lf 106114751783057) (lf 106114751783057)) (lf 14295916741) (lf 3326235)) (node (node (lf 2214846479) (lf 9297870667660967264284) (lf 2214846479) (lf 2214846479)) (node (lf 864792845361676440) (lf 6936714436824497684488) (lf 864792845361676440) (lf 864792845361676440)) (lf 15369789605) (lf 3473751))) (node (node (node (lf 13355786375) (lf 107212585173016) (lf 13355786375) (lf 13355786375)) (node (lf 8412526037914533249156) (lf 806234502379896840) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11806208974138999439392) (lf 7231916388498450808846) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 1859763)) (node (node (lf 88520417976457) (lf 1008913531397734458) (lf 88520417976457) (lf 88520417976457)) (node (lf 11879686285) (lf 882803943590625306) (lf 11879686285) (lf 11879686285)) (node (lf 13758931085) (lf 7231970443788607258660) (lf 13758931085) (lf 13758931085)) (lf 17114603713)) (node (node (lf 32437673631771) (lf 810742500590780460) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466531) (lf 936856482619195460) (lf 1466531) (lf 1466531)) (lf 15034138836) (lf 3211569)) (node (node (lf 855771900802154638) (lf 9297996768450533867548) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 35738222026797) (lf 8781532959386884407304) (lf 35738222026797) (lf 35738222026797)) (lf 16040911075) (lf 3359079)))) (node (node (node (node (lf 155659) (lf 3408249) (lf 155659) (lf 155659)) (node (lf 106113677910161) (lf 8265006123018195828766) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115557187757) (lf 6936696424625011425292) (lf 106115557187757) (lf 106115557187757)) (lf 16980222125)) (node (node (lf 756688309476966532) (lf 954870333990141982) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 31338833158153) (lf 806222408020246540) (lf 31338833158153) (lf 31338833158153)) (node (lf 1728707) (lf 8781370839695903424538) (lf 1728707) (lf 1728707)) (lf 991351)) (node (node (lf 1812127763) (lf 1008922877850550356) (lf 1812127763) (lf 1812127763)) (node (lf 11745419407) (lf 1071944680231256096) (lf 11745419407) (lf 11745419407)) (node (lf 1712209) (lf 7674728343549600366652) (lf 1712209) (lf 1712209)) (lf 3293449)) (node (node (lf 237595) (lf 1008908580776837178) (lf 237595) (lf 237595)) (node (lf 1515687) (lf 7231754255613330292744) (lf 1515687) (lf 1515687)) (lf 8523620383) (lf 3522881))) (node (node (node (lf 872488965) (lf 107212585435160) (lf 872488965) (lf 872488965)) (node (lf 2617548835) (lf 810742498443296812) (lf 2617548835) (lf 2617548835)) (node (lf 9298023808194401632412) (lf 7305757406889440149516) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 69826438324271)) (node (node (lf 918828892453732493) (lf 878307491996762156) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12550791341) (lf 1112497969007476748) (lf 12550791341) (lf 12550791341)) (node (lf 1035945575865442498) (lf 7674737332057157451802) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 8255266875)) (node (node (lf 1237015) (lf 139651063988336) (lf 1237015) (lf 1237015)) (node (lf 62125695672361) (lf 846773494955343920) (lf 62125695672361) (lf 62125695672361)) (lf 14698586323) (lf 3227925)) (node (node (lf 103914386186381) (lf 6346382606463792283672) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362543145) (lf 7231817306008113594376) (lf 4362543145) (lf 4362543145)) (lf 7181475939) (lf 3195211))) (node (node (node (lf 882795696314450053) (lf 126456924602470) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 88253503491431971867082756) (lf 1144013269855240244) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819226783) (lf 6936696425724523053070) (lf 12819226783) (lf 12819226783)) (lf 1007715)) (node (node (lf 927837191354318991) (lf 878307492533633076) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1450157) (lf 882803942785318926) (lf 1450157) (lf 1450157)) (node (lf 1486246156383567882) (lf 7674692299359418548256) (lf 1486246156383567882) (lf 1486246156383567882)) (lf 16980549821)) (node (node (lf 3825475609) (lf 1026906486611935260) (lf 3825475609) (lf 3825475609)) (node (lf 106114751733905) (lf 882808893070671932) (lf 106114751733905) (lf 106114751733905)) (lf 5839151175) (lf 3326241)) (node (node (lf 2080563215) (lf 6641602571436743295004) (lf 2080563215) (lf 2080563215)) (node (lf 94905178124558541550665754) (lf 8781388844198808289288) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1876165) (lf 3244381))) (node (node (node (lf 13355901063) (lf 878288799225069596) (lf 13355901063) (lf 13355901063)) (node (lf 6912548903) (lf 846775145363636232) (lf 6912548903) (lf 6912548903)) (node (lf 12953559225) (lf 7231970431693979353102) (lf 12953559225) (lf 12953559225)) (lf 8389599349)) (node (node (lf 114909770817677) (lf 107215269199936) (lf 114909770817677) (lf 114909770817677)) (node (lf 12684992653) (lf 1071941381091909658) (lf 12684992653) (lf 12684992653)) (node (lf 663631) (lf 7674728330355460833316) (lf 663631) (lf 663631)) (lf 139654889996480)) (node (node (lf 102815008792731) (lf 954857688666898476) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825639461) (lf 1071964471440556100) (lf 3825639461) (lf 3825639461)) (lf 15034138776) (lf 3359031)) (node (node (lf 35736342749209) (lf 9298023790048298139676) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570860085) (lf 5903597691702104670220) (lf 68723570860085) (lf 68723570860085)) (lf 16040911015) (lf 3359083)))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 1106053) (lf 1106053)) (node (lf 106113677893777) (lf 7084360464600666636328) (lf 106113677893777) (lf 106113677893777)) (node (lf 139100906021045) (lf 8781370831999322030092) (lf 139100906021045) (lf 139100906021045)) (lf 16913105068)) (node (node (lf 122891) (lf 1135014319085289502) (lf 122891) (lf 122891)) (node (lf 11342766245) (lf 720652914179440652) (lf 11342766245) (lf 11342766245)) (node (lf 11953868501719538221060) (lf 8781388854094412939290) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 2089207)) (node (node (lf 14161240211) (lf 1135023667417153620) (lf 14161240211) (lf 14161240211)) (node (lf 16040452239) (lf 882795691481915428) (lf 16040452239) (lf 16040452239)) (node (lf 1513271053890756686) (lf 8781587031169715273788) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 3244301)) (node (node (lf 2214830093) (lf 105562780860480) (lf 2214830093) (lf 2214830093)) (node (lf 1466535) (lf 5682236760618164142088) (lf 1466535) (lf 1466535)) (lf 1576329145255313438) (lf 3227973))) (node (node (node (lf 106501) (lf 94567664214060) (lf 106501) (lf 106501)) (node (lf 15235063971) (lf 9297996777246626889772) (lf 15235063971) (lf 15235063971)) (node (lf 8523358271) (lf 7674728317161321299980) (lf 8523358271) (lf 8523358271)) (lf 140203773452463)) (node (node (lf 9961593105863866925062) (lf 1026927928967725100) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11678351522) (lf 1112503466565697548) (lf 11678351522) (lf 11678351522)) (node (lf 8486466157489704943750) (lf 6936714450018637217824) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 17114816731)) (node (node (lf 5838725143) (lf 810731505474502680) (lf 5838725143) (lf 5838725143)) (node (lf 11216124826914795126824) (lf 1112496871911751728) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 14698569875) (lf 3227927)) (node (node (lf 846764701413228684) (lf 810731500642664472) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8120639529) (lf 6051252706886319079432) (lf 8120639529) (lf 8120639529)) (lf 1876069) (lf 3244369))) (node (node (node (lf 1543626759) (lf 139651064135806) (lf 1543626759) (lf 1543626759)) (node (lf 88255274414894044227608580) (lf 1144037459111051360) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 35738356260913) (lf 8781370833098833657870) (lf 35738356260913) (lf 35738356260913)) (lf 2007267)) (node (node (lf 97316511015053) (lf 1026927929504596020) (lf 97316511015053) (lf 97316511015053)) (node (lf 12684992653) (lf 936847138313863182) (lf 12684992653) (lf 12684992653)) (node (lf 1695939) (lf 8781532972581023940640) (lf 1695939) (lf 1695939)) (lf 8523833455)) (node (node (lf 10805780631) (lf 774706006990356510) (lf 10805780631) (lf 10805780631)) (node (lf 864788446912512144) (lf 936852084572684348) (lf 864788446912512144) (lf 864788446912512144)) (lf 14430134423) (lf 3260709)) (node (node (lf 105014166282395) (lf 7084360458003596869660) (lf 105014166282395) (lf 105014166282395)) (node (lf 12685107355) (lf 7674638242969750470664) (lf 12685107355) (lf 12685107355)) (lf 16443547845) (lf 3162463))) (node (node (node (lf 9740061028098481635332) (lf 878304192388087836) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11745435815) (lf 1112496869227397128) (lf 11745435815) (lf 11745435815)) (node (lf 106115288670369) (lf 7305793436785970806798) (lf 106115288670369) (lf 106115288670369)) (lf 8389566565)) (node (node (lf 114910844559497) (lf 107215269527616) (lf 114910844559497) (lf 114910844559497)) (node (lf 61026184060943) (lf 846775146974248992) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449731143) (lf 8781587017975575740452) (lf 7449731143) (lf 7449731143)) (lf 3162371)) (node (node (lf 120409073901723) (lf 1144008873016803372) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916265447589) (lf 1071965570347876403) (lf 103916265447589) (lf 103916265447589)) (lf 137453652033690) (lf 3522871)) (node (node (lf 10625612834976808796184) (lf 9298113862040845713436) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35738221977645) (lf 7305550241306580729868) (lf 35738221977645) (lf 35738221977645)) (lf 15504023721) (lf 3309935)))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 123708011454617) (lf 8265096200508301541416) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557138589) (lf 7674584201973245181964) (lf 106115557138589) (lf 106115557138589)) (lf 69826572574827)) (node (node (lf 1206988890263601156) (lf 107213658587176) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11879653541) (lf 738667312688955404) (lf 11879653541) (lf 11879653541)) (node (lf 954875284410613892) (lf 7674638252865355120666) (lf 954875284410613892) (lf 954875284410613892)) (lf 1693419988264583224)) (node (node (lf 5704491033) (lf 123158389522528) (lf 5704491033) (lf 5704491033)) (node (lf 1450033) (lf 1112497970618089508) (lf 1450033) (lf 1450033)) (node (lf 1008921229322190992) (lf 8781587036667273412678) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3162383)) (node (node (lf 2214830093) (lf 9664593992) (lf 2214830093) (lf 2214830093)) (node (lf 2023615) (lf 6936615357632695353352) (lf 2023615) (lf 2023615)) (lf 6510223393) (lf 3162439))) (node (node (node (lf 565253) (lf 107214867136570) (lf 565253) (lf 565253)) (node (lf 29139809902627) (lf 9371954890327439704108) (lf 29139809902627) (lf 29139809902627)) (node (lf 8523341871) (lf 8781587004781436207116) (lf 8523341871) (lf 8523341871)) (lf 131407076245678)) (node (node (lf 96217938927759) (lf 878307492130979886) (lf 96217938927759) (lf 96217938927759)) (node (lf 1417261) (lf 1112477078420455438) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 8781388857392947822624) (lf 44535120437257) (lf 44535120437257)) (lf 2072701)) (node (node (lf 14429659287) (lf 756690508969213980) (lf 14429659287) (lf 14429659287)) (node (lf 97318524526761) (lf 936845484885434416) (lf 97318524526761) (lf 97318524526761)) (lf 696403) (lf 3162395)) (node (node (lf 18144022454287) (lf 7895918118056491204636) (lf 18144022454287) (lf 18144022454287)) (node (lf 12416622745) (lf 7305631303900850290696) (lf 12416622745) (lf 12416622745)) (lf 1603345245797105700) (lf 3342675))) (node (node (node (lf 4765048839) (lf 878307490654584856) (lf 4765048839) (lf 4765048839)) (node (lf 125906229502117) (lf 720650710592782344) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806208975238779568176) (lf 7305649321597894688782) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 2056419)) (node (node (lf 114908697059465) (lf 1135014320561684532) (lf 114908697059465) (lf 114908697059465)) (node (lf 97318390243469) (lf 806232304564568090) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432133) (lf 7231916400593078714404) (lf 14027432133) (lf 14027432133)) (lf 17114718399)) (node (node (lf 12416458905) (lf 864783497096069160) (lf 12416458905) (lf 12416458905)) (node (lf 417827) (lf 891820490371940420) (lf 417827) (lf 417827)) (lf 15101255893) (lf 3457321)) (node (node (lf 105014032031887) (lf 810733702887145500) (lf 105014032031887) (lf 105014032031887)) (node (lf 16845856923) (lf 7674692286165279014920) (lf 16845856923) (lf 16845856923)) (lf 13208400242012121219142) (lf 3342687))) (node (node (node (lf 9740205152083657170948) (lf 1008913529384468508) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11745419399) (lf 1112497968739041288) (lf 11745419399) (lf 11745419399)) (node (lf 7121298999747529801888) (lf 8781541969884674048014) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 7852564533)) (node (node (lf 7674638247921714299016) (lf 117660831105096) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11879702695) (lf 1112496870838009888) (lf 11879702695) (lf 11879702695)) (node (lf 7449731087) (lf 8781496952580097933360) (lf 7449731087) (lf 7449731087)) (lf 3416479)) (node (node (lf 981886983952621714) (lf 864790094165835828) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1098981675520925874) (lf 1071971068510322768) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 8389304349) (lf 3522875)) (node (node (lf 10625756967207516225560) (lf 9298167905236374257692) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 68723839311901) (lf 6493947545257412608012) (lf 68723839311901) (lf 68723839311901)) (lf 15436906664) (lf 3482023))))) (node (node (node (node (node (lf 155655) (lf 3539315) (lf 155655) (lf 155655)) (node (lf 88521357598865) (lf 9371720695450234617886) (lf 88521357598865) (lf 88521357598865)) (node (lf 95509714816837451367415836) (lf 8781343810401557757964) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1630370142700265570)) (node (node (lf 6198790635083801870468) (lf 1144021518205829148) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786663433) (lf 1071931485487259656) (lf 26940786663433) (lf 26940786663433)) (node (lf 811075) (lf 7231844337501482516506) (lf 811075) (lf 811075)) (lf 16443547829)) (node (node (lf 188435) (lf 13087211592) (lf 188435) (lf 188435)) (node (lf 105015240155279) (lf 936836691409895456) (lf 105015240155279) (lf 105015240155279)) (node (lf 13893165199) (lf 8781541988576371720240) (lf 13893165199) (lf 13893165199)) (lf 3211529)) (node (node (lf 2214830107) (lf 98965711093812) (lf 2214830107) (lf 2214830107)) (node (lf 93696104730989123072213014) (lf 6051162634893771505672) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 1567320846488993820) (lf 3350935))) (node (node (node (lf 1597603) (lf 3359103) (lf 1597603) (lf 1597603)) (node (lf 8265006124671624741008) (lf 810742495758942252) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 139100905971885) (lf 7674638245168773726220) (lf 139100905971885) (lf 139100905971885)) (lf 62129856700463)) (node (node (lf 774704907479523460) (lf 878297596391964716) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879653513) (lf 882803942651101196) (lf 11879653513) (lf 11879653513)) (node (lf 98530627489893313900199942) (lf 7305793443383040573466) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8389615675)) (node (node (lf 10182981059645553180690) (lf 1144039662764933220) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 62125695688745) (lf 1071955128611618852) (lf 62125695688745) (lf 62125695688745)) (lf 5839167571) (lf 3326223)) (node (node (lf 4093878285) (lf 1135030261064368224) (lf 4093878285) (lf 4093878285)) (node (lf 4362543157) (lf 5903651732698609958920) (lf 4362543157) (lf 4362543157)) (lf 15101206689) (lf 3457353))) (node (node (node (lf 11074117765) (lf 123154966773827) (lf 11074117765) (lf 11074117765)) (node (lf 55528357437477) (lf 1144009971320422446) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819325103) (lf 8781343811501069385742) (lf 12819325103) (lf 12819325103)) (lf 202317723713584)) (node (node (lf 783713206245908614) (lf 107214061633582) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11879686309) (lf 846775145766289422) (lf 11879686309) (lf 11879686309)) (node (lf 876623) (lf 8781442900588476366880) (lf 876623) (lf 876623)) (lf 16980598973)) (node (node (lf 1253401) (lf 85771571232796) (lf 1253401) (lf 1253401)) (node (lf 106114751766697) (lf 1071955129416925232) (lf 106114751766697) (lf 106114751766697)) (lf 16443416773) (lf 3178785)) (node (node (lf 4228128799) (lf 9371657643955939688476) (lf 4228128799) (lf 4228128799)) (node (lf 1531963) (lf 7231862342004387381256) (lf 1531963) (lf 1531963)) (lf 15369789637) (lf 3539287))) (node (node (node (lf 10134610055) (lf 107212585238552) (lf 10134610055) (lf 10134610055)) (node (lf 8412526040113556504708) (lf 1112479277041090568) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691323553) (lf 7305703364793423233038) (lf 106115691323553) (lf 106115691323553)) (lf 1728691)) (node (node (lf 97316510998665) (lf 1026927929907249210) (lf 97316510998665) (lf 97316510998665)) (node (lf 103915460010125) (lf 936847139119169562) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679501) (lf 7305757420083579682852) (lf 1679501) (lf 1679501)) (lf 16980385985)) (node (node (lf 10404098780955983101962) (lf 837764098355052588) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1466515) (lf 1112503470323793988) (lf 1466515) (lf 1466515)) (lf 123159665344664) (lf 3244337)) (node (node (lf 1318945) (lf 7822284264148849655836) (lf 1318945) (lf 1318945)) (node (lf 68723839311931) (lf 7674737322161552801800) (lf 68723839311931) (lf 68723839311931)) (lf 15504007367) (lf 3408231)))) (node (node (node (node (lf 286739) (lf 3424633) (lf 286739) (lf 286739)) (node (lf 123705863954577) (lf 1008893185466564638) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115557187741) (lf 7231844329804901122060) (lf 106115557187741) (lf 106115557187741)) (lf 16913301708)) (node (node (lf 756688309946753158) (lf 1026927928028200990) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 10920724719606218145828) (lf 806229005090111500) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1859779) (lf 7231862351899992031258) (lf 1859779) (lf 1859779)) (lf 1040503)) (node (node (lf 5570256915) (lf 1026937276360065108) (lf 5570256915) (lf 5570256915)) (node (lf 16040452263) (lf 806241101328810020) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192777) (lf 8781532987974186729532) (lf 62128917192777) (lf 62128917192777)) (lf 3326217)) (node (node (lf 33537051025421) (lf 1035930178541109306) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515671) (lf 7305541231908302716936) (lf 1515671) (lf 1515671)) (lf 8523538463) (lf 3547567))) (node (node (node (lf 73733) (lf 107212853870620) (lf 73733) (lf 73733)) (node (lf 6644080675) (lf 9297969755648862617644) (lf 6644080675) (lf 6644080675)) (node (lf 4362592315) (lf 7674692288364302270476) (lf 4362592315) (lf 4362592315)) (lf 69826438291503)) (node (node (lf 918828892453707908) (lf 107213927022636) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12550774947) (lf 936825693676134412) (lf 12550774947) (lf 12550774947)) (node (lf 963883583311200390) (lf 8781541976481743814682) (lf 963883583311200390) (lf 963883583311200390)) (lf 17114833147)) (node (node (lf 2080579607) (lf 138551552344184) (lf 2080579607) (lf 2080579607)) (node (lf 62126769446957) (lf 882802288551682096) (lf 62126769446957) (lf 62126769446957)) (lf 14295916691) (lf 3277077)) (node (node (lf 103914654638221) (lf 702645109585575960) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362543129) (lf 7305604282303086018568) (lf 4362543129) (lf 4362543129)) (lf 7181492323) (lf 3342667))) (node (node (node (lf 1105927) (lf 13087408240) (lf 1105927) (lf 1105927)) (node (lf 88255274414894044227608610) (lf 1008911876090298432) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325167) (lf 7231844330904412749838) (lf 17114325167) (lf 17114325167)) (lf 111830139851395718072385586)) (node (node (lf 927837191354310790) (lf 107214463893556) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12684992677) (lf 882783600276701198) (lf 12684992677) (lf 12684992677)) (node (lf 1695949) (lf 8781496943784004911136) (lf 1695949) (lf 1695949)) (lf 2072765)) (node (node (lf 3825410057) (lf 85771571560476) (lf 3825410057) (lf 3825410057)) (node (lf 864788446912544936) (lf 891816092325429308) (lf 864788446912544936) (lf 864788446912544936)) (lf 5839052823) (lf 3178789)) (node (node (lf 4228112399) (lf 7822194192156302082076) (lf 4228112399) (lf 4228112399)) (node (lf 11585104750433446281242) (lf 6936768480020026228744) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 1876133) (lf 3277149))) (node (node (node (lf 13356032135) (lf 878294296783290396) (lf 13356032135) (lf 13356032135)) (node (lf 6912532515) (lf 882780298319126536) (lf 6912532515) (lf 6912532515)) (node (lf 106115557105825) (lf 7305757407988951777294) (lf 106115557105825) (lf 106115557105825)) (lf 8121131109)) (node (node (lf 114910844559501) (lf 954870336271843392) (lf 114910844559501) (lf 114910844559501)) (node (lf 1433647) (lf 1071955127940530202) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 8781532974780047196196) (lf 7449747535) (lf 7449747535)) (lf 139654889996480)) (node (node (lf 120407194837147) (lf 1035922481959714860) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094074917) (lf 1112519962998456388) (lf 4094074917) (lf 4094074917)) (lf 15034122392) (lf 3408183)) (node (node (lf 53328528793625) (lf 1008892084880998428) (lf 53328528793625) (lf 53328528793625)) (node (lf 33539064438813) (lf 6051171644292049518604) (lf 33539064438813) (lf 33539064438813)) (lf 15503777959) (lf 3441003)))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 1204357) (lf 1204357)) (node (lf 123705863938193) (lf 810740296735686696) (lf 123705863938193) (lf 123705863938193)) (node (lf 103916399599773) (lf 6493992581253686394892) (lf 103916399599773) (lf 103916399599773)) (lf 138553767592108)) (node (node (lf 221195) (lf 878296496611885096) (lf 221195) (lf 221195)) (node (lf 11879653543) (lf 1112477078286237708) (lf 11879653543) (lf 11879653543)) (node (lf 11953940559313576148996) (lf 6936768489915630878746) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 2023655)) (node (node (lf 3556974611) (lf 1144030866671910996) (lf 3556974611) (lf 3556974611)) (node (lf 131403384938639) (lf 882803944261713956) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513271053890756680) (lf 7674737355146901635140) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 3260685)) (node (node (lf 4093911069) (lf 1135012668878323776) (lf 4093911069) (lf 4093911069)) (node (lf 1466519) (lf 5903597689503081414664) (lf 1466519) (lf 1466519)) (lf 1843297) (lf 3260741))) (node (node (node (lf 2483134469) (lf 107213927612460) (lf 2483134469) (lf 2483134469)) (node (lf 1368227) (lf 9298023798844391161900) (lf 1368227) (lf 1368227)) (node (lf 4228341791) (lf 8781532961585907662860) (lf 4228341791) (lf 4228341791)) (lf 140203773255855)) (node (node (lf 9961593105864873598986) (lf 107213927415852) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12483674284) (lf 1071933684510515212) (lf 12483674284) (lf 12483674284)) (node (lf 44535120453701) (lf 7231862355198526914592) (lf 44535120453701) (lf 44535120453701)) (lf 17114816699)) (node (node (lf 84023517438318590189256710) (lf 83572547977240) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11216124835161333678124) (lf 891811144321777712) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 8043744303020015894674) (lf 3375385)) (node (node (lf 103364630364300) (lf 6346391615862070296604) (lf 103364630364300) (lf 103364630364300)) (node (lf 8120639513) (lf 6493974564656153624584) (lf 8120639513) (lf 8120639513)) (lf 55531981545509) (lf 3260753))) (node (node (node (lf 2617368583) (lf 878287699444989976) (lf 2617368583) (lf 2617368583)) (node (lf 99517413531813) (lf 806221308240166920) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738356162593) (lf 6493992582353198022670) (lf 35738356162593) (lf 35738356162593)) (lf 2007251)) (node (node (lf 114908697059469) (lf 1035935128759353396) (lf 114908697059469) (lf 114908697059469)) (node (lf 1548461) (lf 936826795805245454) (lf 1548461) (lf 1548461)) (node (lf 1794255) (lf 7674737335355692335136) (lf 1794255) (lf 1794255)) (lf 8523735103)) (node (node (lf 10268893321) (lf 810734804009386014) (lf 10268893321) (lf 10268893321)) (node (lf 864788446778294416) (lf 1112503469786923068) (lf 864788446778294416) (lf 864788446778294416)) (lf 14430036119) (lf 3309861)) (node (node (lf 88521357582479) (lf 7822230220953321111580) (lf 88521357582479) (lf 88521357582479)) (node (lf 16845873339) (lf 8781442887394336833544) (lf 16845873339) (lf 16845873339)) (lf 16443547813) (lf 3211615))) (node (node (node (lf 9740205143286557491204) (lf 878307490923020316) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11342766215) (lf 891787497708085256) (lf 11342766215) (lf 11342766215)) (node (lf 12953526449) (lf 7674728318260832927758) (lf 12953526449) (lf 12953526449)) (lf 8389566549)) (node (node (lf 114910844690577) (lf 107215269593152) (lf 114910844690577) (lf 114910844690577)) (node (lf 61026049777679) (lf 882793492458659872) (lf 61026049777679) (lf 61026049777679)) (node (lf 5302181903) (lf 7231970450385677025328) (lf 5302181903) (lf 5302181903)) (lf 3195139)) (node (node (lf 837756402579759250) (lf 864786795630952494) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 134702591025317) (lf 1071965574978715718) (lf 134702591025317) (lf 134702591025317)) (lf 8389402709) (lf 3359035)) (node (node (lf 10625756950164884652056) (lf 8265105201110486532124) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738221977629) (lf 7674485122781442850828) (lf 35738221977629) (lf 35738221977629)) (lf 1884388) (lf 3375473)))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 123708011454609) (lf 8264925065921484406828) (lf 123708011454609) (lf 123708011454609)) (node (lf 139101174472885) (lf 8781388846397831544844) (lf 139101174472885) (lf 139101174472885)) (lf 62129856929839)) (node (node (lf 1206988891270258698) (lf 954870334661230632) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 101716168319113) (lf 1112479277309526028) (lf 101716168319113) (lf 101716168319113)) (node (lf 1026932878448541828) (lf 8781442897289941483546) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 206716307161144)) (node (node (lf 5704687641) (lf 1135030264486920288) (lf 5704687641) (lf 5704687641)) (node (lf 26941189365801) (lf 936847139790258212) (lf 26941189365801) (lf 26941189365801)) (lf 114912791199888) (lf 3211535)) (node (node (lf 4093911069) (lf 139647641436232) (lf 4093911069) (lf 4093911069)) (node (lf 1368215) (lf 7231763262812585050120) (lf 1368215) (lf 1368215)) (lf 6510223393) (lf 3211591))) (node (node (node (lf 4630814725) (lf 107215269789760) (lf 4630814725) (lf 4630814725)) (node (lf 55528088969251) (lf 1144008871808729132) (lf 55528088969251) (lf 55528088969251)) (node (lf 12953575611) (lf 5903651735997144842254) (lf 12953575611) (lf 12953575611)) (lf 139654017433774)) (node (node (lf 113810124972175) (lf 107214061240366) (lf 113810124972175) (lf 113810124972175)) (node (lf 33538393350181) (lf 806234502782550030) (lf 33538393350181) (lf 33538393350181)) (node (lf 1477220814650114056) (lf 6936768493214165762080) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 8389615677)) (node (node (lf 14429642899) (lf 774704907478728732) (lf 14429642899) (lf 14429642899)) (node (lf 97318524526737) (lf 936847140595564592) (lf 97318524526737) (lf 97318524526737)) (lf 7852433477) (lf 3195163)) (node (node (lf 2214846491) (lf 8264852999531353325596) (lf 2214846491) (lf 2214846491)) (node (lf 12953526441) (lf 7674566185375712411656) (lf 12953526441) (lf 12953526441)) (lf 1603345245796859940) (lf 3359063))) (node (node (node (lf 9597689991) (lf 107212584845336) (lf 9597689991) (lf 9597689991)) (node (lf 6641602578041397330052) (lf 806232303356608520) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11806208975238779568160) (lf 7674584203072756809742) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 2056403)) (node (node (lf 97317584773263) (lf 878307492936286266) (lf 97317584773263) (lf 97317584773263)) (node (lf 11879686309) (lf 720660610760835098) (lf 11879686309) (lf 11879686309)) (node (lf 1712333) (lf 7305703376888051138596) (lf 1712333) (lf 1712333)) (lf 1148555360443678910)) (node (node (lf 12416393353) (lf 1035920282936459304) (lf 12416393353) (lf 12416393353)) (node (lf 417811) (lf 1112497972765573188) (lf 417811) (lf 417811)) (lf 14430150809) (lf 3359023)) (node (node (lf 720663361889681550) (lf 9297969746852769595420) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 9224227824150620029082) (lf 8781496930589865377800) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 13208400242012121219110) (lf 3375461))) (node (node (node (lf 84122371432583) (lf 1026927927893983260) (lf 84122371432583) (lf 84122371432583)) (node (lf 15503581351) (lf 936823494652878856) (lf 15503581351) (lf 15503581351)) (node (lf 1597507) (lf 8781587005880947834894) (lf 1597507) (lf 1597507)) (lf 16980549861)) (node (node (lf 7674638256168252850316) (lf 123158389325896) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819243183) (lf 891811143248035872) (lf 12819243183) (lf 12819243183)) (node (lf 14027448519) (lf 7305793455477668479024) (lf 14027448519) (lf 14027448519)) (lf 3514795)) (node (node (lf 1286173) (lf 98965710766132) (lf 1286173) (lf 1286173)) (node (lf 1098979476296319140) (lf 1112519963803762768) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 191323345518676) (lf 3195197)) (node (node (lf 10625756967207516209176) (lf 9371954881531346681884) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723570810925) (lf 6936669403027247153164) (lf 68723570810925) (lf 68723570810925)) (lf 1884328) (lf 3359091))))))
set_option maxRecDepth 524288 in
private def p34537 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10c6fd4e9583a20e923fac7db0fe93a4e1638301143508f611e81229bf314246fc413181e23a2205ac059012a120c383871f0f3e01dc03c80b3016a129c098843b04d6354a748c6b305713a3e04a87070e3e01dc0598147037608826a9cdf700ee0ecc6a94761870e1dc4408876105f13a3602080a88e1f1e1c3874e8b8976144a744c15b01230a9c047c08f002a0242743c30305693a160298df684d30a841d2426184d200641304e8380d20c5c0654e8183b60e92712c4f31c4939fe15483a49cfb0dbc0944775870e1e3c3ba4e7b80ea051c2b7473f90361cfa73cc3bf08f939de1d28069061a033a3e5c1ff0f1b1e343e54e758c0217fc2d885f29ce7010c15182689ce3122426e849c9cdf39bc606818717fd39be0ce8191190939b6383871390361c4a735c4890096127a734c14b00ed34de1b18d368f9f1f3c3f987969ccf169c2914e6586220e92731c6dd063218fa72dc4431cb607921efc36308920f7a453c19f114d398618a8d34914f069c0c98bfa912f225c4568325114d397e35e84049cbb0d8c1ef4e5b871e11f239ec73d024a20643944e5988b60cda72bc2d11cab08cc15c47e990221fa2729c52b0cd139460a38122900320043274e4f803e098a717c3151c5d39362c08e4b9c161eca724c1b301511cae383807d90361caa03dc07d000201ea723c5390add39160a382269c87137428d4e41873611f271fc7170e9607fa71ec1290e5b20243964e3b8e7a20643c847c390221f0a132c23304c907d60fa8e398e7a20643a34e3780be03440654e35862a18fa719c05f00820344045474d8f0e1d32718c45b03f538be15d801f019d38b66f786f29c570f1c15d4e298912011424f4e27837607ea712c4ed09f23472711c109024538861e382b89c3f1a043344e0d808e383270ec48f0cd1386e1b784089c33051c03a4e1785a2286a70ac23304bd383e0d48e0f01511dfe40d877e9c270f0423e4e119bde089a707c4d302f1382600b817a9b070b446c14dc9808e08cc70447818fe61e0238dc7870e3513262648dc89c1b0b44057474b8fe61d2a705c81b0f953826168825e9c0f017c0814e0580be03440644e038912139402485d3093d380602f80d9019137fe016809c9bfb1da43dc4dfb846600a26fcc30b019537de01680789beb060c6f081091b851d0e3f987429be708cc15d46cd808a0232363c6c70d9a19a26f8c2cf0466098a6f7c46b08f20e926f6c36706ca00a26f5c5eb096137a618a80ca8ed31f6c3b44de78fa616026dfc0391b7d379600b8de389ce02ba6f0c093006a065404d4ddf83ae07641d24d1f84da347a6eec4e5015d128602584a09bb701142504dd98d461a3c31286d89baf0d841de837c8e3b1c7440c87048f5f1ebc2664dd58f261eca6e9c09d1ba31444413c71b0f0e1eea3bcc09d0e2a01e4384c8090e110f363bc882682cb0d6c0b283cc9b9f0d6c1e64dcd9052209a6e5c1cb02cd372608481669b8f36f404e4dc58e3e1e4e40d87929b87059c6e0cd430e2136fe04d84951b7b1c6c3c3879a9b771e8440487209b731f5440c87b09b6f1a4468f477790521dda6dac5c10cd136ce09a85270aa136c621486129b5f056c04441e38d1a0eac0f14dad889e18f26a9c28f070e354c3ad4dab84d636726d4cc11181e12dc6094da7831a321a6d2c361083e0ee4341837c8edb0e1c34e876d0ef320a440546fd8dfa1de41e54d9d876a1a346ce4da39b360a423aec7fd0eb936863c5880f9022203a6cfc1510dfe20521c0c36107013676148869d1b371d743fe88129b330d841dc837c86e70ed434683590ce609140f1c69d06e61dac40641df83be0e6c0f14d97831a2fea3ffc1f70e261e3640d87488e031c043c647038e061ffc327476b90421daa6cac7030eda0e1a3f2c8290fc91fee3fe87fa9b271a1c1bf4739896e29e237fc6ff0e7136461b186950d6e19a21bdc36106f50dfe1b0837e9b1f1a9c1e5c35b07951efe41487be9b1b2e445c684b7171d286e11982b4942b2854092423184620a0250ac7970e5f1fcc397437986c20de24e5c9cb142a0fac50d4d8b886236262318d87870e354c3c44d85809202a26c1c0471a79360623b8469074935fe17584e7008e02aa3cac8090f2934c60248d309afb0e1c3b088110ee112c624584b09af7012427280aa9af30b740554d77806e0b0404e83350e26206c3b24d758192032c0458089028211341e18d389ae70c0c31e4d718b0635be38b8d6d8fe61f3a6b5c2390cd135a616c86129acf00fc240849704a635963cc87578fb61d5a6b1c2f51ab934ee01b8d3b013b024c04e4d61807e0a2c25c8d5f80a601e26aec0950169356e1658d3c9ab30c040654d57854e022a3cec8190f3935563a8881b0e0d354e414876c9aa30bbc1a84d4f804e007c2f584b09a9b052c0fb4d3f804e006469f4d4b80b202d26a4c4df0a02147a6a3c7111a8b206438e415382a60e926a1c8190e79350639f881b0e3d34fe26e849e9a7b13840554d3b84a21d4e38a852590121d4a291c523099e149269cc69704f20e9269bc44b0d6e0f7a69ac509019d34ce20c81b89a63139424f41f1886607c42314d2f8d2a18d4696c27f0be534ae311827105f134a62ad813d0add349e0528211037134961d3835904960fd41b94d23854a0a5c1d24d21874e0f8c22e4d1f8b56177a34dc68d0d35) (ReplayFast.packedGroup 6 0x6477e82b891e73434240802f1946014427d8e20848339743598614840700bc25c8203092a09043cb872f02510c865ee8153005e06a465182bd02fe35ec07580d3042a33ec63880511e2e13ec15e8e211aba0c8c19088f29da713f47694f178212395e38f873f0fdd1bee2da86128407120402984b90df61e6c24a415982a606a46518109057a05fc6bf80d318e2014427d8e5682a72d4c5ab815918e2080c78b805f01b2010c74f8311061a054c782420382b231c461782bd19d20b0467d830101be0ad400f80c704060d4a78bcbdd185e3c5c686815918e20af411982b91d6a34441bbc50700d63a7c186831116a62d5c0db81d307ba34a410a8211095e12c42a985570bce19a41d282a106ee0f1275ac17f0072026c744c7150f2a12e478344678a8a151c3344159985e0af40bf8f171a1a056423382c119f60c0c74480f108f60d4a744c2c119f60c0c5ee8eb50e2a1c243ca8f211d623442233c039057a05fc674846701361c4474f82331a8a350c17782b91a960f1c6888d1f020a05c4526c16b1945119e674817f1d3e0bbc27d8f0e82b330bc78b8d0d0072120404982bd02fe345427e8f1d19d20b0467d8159042a03c404d8bdd1e1e1c4438a871b00a20bbc6a2870901660adc15a822b0df20d3c14182a500ea072c3d78ca30c5a187c1ed83dd06f21b7c08b8a4c82b330bc78b8f1d19d20b0467d8d1509fa3434744846682a705640a94f238f363ab638d809a88cf0b0467d82bd02fe2d4c5ab8bdd1e1e3ad417787110e2a0ad46a287090f2a008c00f82371d5a06ec7908d1106a20d4c152846704260e942ab81449e4300e425c8e851e3f091c24b4f1d9a2a13f405882bd02fe3a7c11982ef05723c3c2238f1b05360a4c18d4f1b8086173c1314f198b9e184a78bc2bd1e153c56271804b0bb2127a789c2ef1d3d3c462238e5c9e1f2f746908eb49ad705cc2b885731ad60ae2786c79d0e093c2e2718f098b9a184a783c54109293bce7798efe9e0b0a8c0434f0380ca0222780c5a50add3bfe084818d02cd3bf635c83de9df735140594ef98e861c8c0594eef80a21c1c38f8d5d05de286c7778ce89def16941104ef58d0a1522779ce3b1d813bc61658e869ddf35847578d10895b17ac2564eed893e12742a286850b8619a2775c2ef1ab93b6e1c38edb02453ba603280289c43042404a8ee705de357438f873f00263ae41158e209dcf0ad415b822b078e1be43a0816a9caf395c50d82ef1dcb0f1c6ae8d4102d538ae1158e2a9dc73a6424b4ee18212059a76fc4b909293b760ad808e9db71bfc0a84ed98f92160276bc539093936162728d849dab0b2c6bd4ed380a2358a768c6df0dd5171611a85c49d9f152c766c5a50ad93b2e0ad856e9d9301943c74ec78a9612aa762c01905693b0e6c3845e9d83150424c45298a7a153408585289c8b114c72280749d7f176c2fb4ebd8a72160275dcd4302d600443b74eb9821205aa75bc1a31d6b2f74759c02d01353ac62828eaf8bd618f2756cbdd1d5701440594ea98a0a12ba2e2c5c51d4f17942d94ea581be0c2c28480cc9d470144750c1cb0165090e12186f49d1701446ae4e6383a620a46514e358a0e01ac6f44e2f8a0e01ac0674dfb82b615b26fac5ed050137ae01a809c9b9702740008d5c9b870bd46a54dbf839636ce3f78d75800e02ca6a9c06b0f1d34a6283806b0191348602887111a8a357268fc065091637ea414c1bb100520861e3881f8a1238ba40dc301019d20660168d529023017c6ba4809812636fa403c0971be9201634c8d28900700d46e1480189d63a2a0f1c67303c51ff62848e628fe3168428d46938d2636ca3f7c0971b951b663488d1e8bc31a442f045e38d22178a2eec6910bb9177e34885de892b120424a44998902126224bc481092d0f461ad83d087930d6c1e4469f8d1a1a7a34ec68d0d39154634985508d1f1a3c36c44ab890612aa1e7c35b079d05ae04b816a82d3025c0b444a589061292254c4830951059e04b8166816f025405b40b9812a02e2059c0950165129e24184a68fdb10bc690409b8126026a04fc093013d028604980a08f5b142471a478f8a0a37aa3bec78f0ef91cee3c7873a8f0f20443d6473590221cd237dc7870df51e163c387848eb31e1c3ac47458f0e1d12399c7870e651c9e3c38726899b206c26640139036004a3a8c81b0ea11f8e3fe87e28f4f1ff43d347e1904220023edc821103d1f5641087e08ee720a43b9475f90521d7a3c1c7db0f0504de40481368df3202437c47a190121e823b7c8190edd1bd640c86f48f7b20643ea464f900e193a3d6c8030c9d1eae402864e8c0f1fc430347738fda181a3b8c7ef0c0d14a63de8528899b1eb4266476f8f5613321c3c773070d1cd63b883868def1dbc1c341378e6a04da009c6f700251bee37d80128df31be400946f58dea004a6a5c4f7012a352a6edc4891bb5376621e8dd88943122425044b5891612d2256c48b09591b7e34a86de8a6f123429b449d891212721bec36106f934b634b8d2c8be71a5c2f94d258cfa3492259c48b096512be24584ae8b67123c2d9449b8912126a24fc489093d353e2828d4e8ab71a642ad4e838a123a0a74fc2d3143534c62448d309d3b037c3f9c06b0a0e35623ecc7f30fb1370e04981890212370c0504e9b858e286a74cc7930e0d3a5e28284da9bf7)) (q (ReplayFast.packedGroup 6 0xad27c7c4fb039602da7c6c6b307bd3e2e6ca873702a13bde6ef8ef69f1303642848e831bbe38027c3c0d900be37a62848de89f0b36f424b4f838e3e3e06389809c82b3056430a4f7f8d0e0e027bac10903121fba7a7c25f04c6175c1be4e6389520bbc2ed863c9c5b1af42bf4e1f985e2f740168e631e9e33ec7ba8d110a0e01ac25784b10bde387c68685571ef633a41608dff0e2e35b45a98b57034615042c085850b2e1af47164f7b8b9e068c2a0809b0e2e35b42c286bd1eef0b4c3084e1f96a62d5c70f4f759e9e33ec7ba8d0d1ea712e47a94f7589c6173478a849b19d214e41608f7b1bd53d467bc87169e9f3d3c74e8d109e9f00b47a88d0d09723d3a7a8c4e30b9a3d427adc31505753ade24484e309b5398e5ee8c2f18e2398c6888f5b19f63adc7bb4f5b9cc634445ee8f5b1d6f1c7c3898eb69eb73d6c7ba4f678a0a17ac31e82ef1ee13d6e028815309fa3d9c0598023003e06ec16682390396328c0bc84d709a63d6c2e586129efb0b343094f5b96a62d5c257853109f619a405985731eb5398e5ee8e631a1a12e47318f531a19398e5ee84e30b9a126c73185391bfe3dee38b81a31ef335b47774f779da63dd67b88d1505de3ac27b9ced30e3a01d2750c4fb1d413dc627d8e8a9edf008c1314f4985820a2c7a48e849edb173c14e86009b7712a46dd8d4a9ed70b4c1314f699bfe39b46fb4f6789fa3a2c1778f65859a0ad27b1c0091a753d860ae82289e7f120479f4f5f83a6033a7aec2c11bfd3d6e0e58ca29eb315c43344ea581be3a941858e8303b2075c6ef8d2308ea0d527abc3151d3d3d562d5826d0bbe19ec2dec7e70faa16f27a9c4831e7d3d3e7a787911e0d3d467318f4f0e2237aa7a7c0df1a860b3418082b7056a0f1c00f80c70376074c651819102d13d360c48ee09e970b046b08f499cda37fa7a0c7131bfd3cfe0d1854110113c863c987091d873c846ff4e63857a184a1bbc2d30c25054e1bb8153149b139c02080e512f30b6405542018a1238120a9c3771e8201940a98c71040223ce3c78d1482a730bc0a98f4106ee03647318d2884030804177837702a605fc6178f3f1a1a00e405087111a863d045268ce90e2a1e543968d450e321d5c3b481e716a22d5427e88f301e202dc6ae8f4b19f523ce0a9817f185e3cfc686803901421c446a18f4109fa08041778377149a33a438a872d1a8a1c643ab876903ce2d445aa88f319f602dc6ae8009000e015c02a8ec305063d2404748f386ee0b3415388f306ad08061bb8f4100ca25e46388507040125e61bb815302fe30bc79f8d0d007202843888d431e82293467487150f2a1cb46a287190eae1da40f38b5116aa13f44bc80f119f60bd405b8d5d1e970024003805700aa3b0c7608541049204a2761c333049a10cc1d38ec292f3054c0bf8c2f1e7e343401c80a10e2213f41bb87150e5a35147a38cfb05ea02dc6ae81bb000e25e47a4c1470a8204924bcc3771e7e3434617803902a605fc0508f4100ca3d1c67d87190ed22d4c5ab8089011e005c00c828305320aa415d81b706660f6c2a08453074a25e4113855d02893d1e1668f45854e0d42526c17f05a608cc68f82b9020a05c41e38a4c9e830ddc6888f4118e2036479f8d0d185e00e40a9817f01421c543ca815b0e2e35b45a98b57011e0a641548ddf1c02133c2a084990b6a3bba78dc2d304660a8c78d4f419e8233ec0a9817f185e3cfc686803901421c446a28d4b05ea1c543ca82ef1d3e33a427b87171ada1c6c240809316a22d5476085290a8216dc2dc85850ede3d0e35287870ee13d0609883769e7f0ddc79ec4e30b9a38a279dcd471a953ce61668f0a9e6f1c4c0504f03808a3c0a79ac6cb0cd123ce1bb80f10426023a1bbc37709ce06a447980d305b202ac00c82b505720c441204f318d861612479cbdd06ee06a40bf8c711e620b644794f3186ee3cbe2738f0985b23c22787c3bb0d120df21bbcbdd02a605fc617802d06ee0b341698cfb19d20a2c05087190ed23cbc688848b1e1e141c035820105de0c54188833308a63cc426d860d1e6716943794f318b4a1bc435a86de9c3f122c27185cd09b612c4257849b0c1e179c29586b11c3d3c3e5ee8c2f06ee0b3467d82d319d23cbc688815302fe00b405087111a8a31c47698d150a0a17ac27d863d05de3c3a797c15302fe00b405087171ada1c543848d611a1a3cb627185cd093614e4777c1590c1d3ad635e860e947f1c440504377985e3c2c6868377147e34442828eb518e20c5403582009d6b2f74016815302fe028451f8d111d5e33ec282871309f63bba757c50506063aba51fceb517b90dde0a9817f17ba30bc0168f0b1a1a02843888d450e321da468a8a3f19f63b4c6388eb51a22141c035820105de0c441bb8ce905160ccc2298f298b4a3a2637986f10d5e1b7a1bbc23306ee0ae2100c0cb0402033a51fcd1502a605fc5ee802d01421c446a2871b1d12344474e8c7109fa3a2c17782b71e5218b430f8a3f1e57112c35b86de9d13054c0bf8bdd005a3a240504db58b9636d2794c481012613e43d74f278b7a1f8c3d54f25899e184a78ec1d3036d0c8606480670749056635e858482a70af40a984e702b2010407280aa82b3054c0d48ca30212025c27382bd02fe2f740ac8ce9064234342a082031a22122c4798c7101a6141c69480ab09b6) (ReplayFast.packedGroup 6 0x45c66685411fd5403e1d5869ca01b1504783900b8f2e40266b689eea00f1f1c5ee80d1200b01044bc500381a2017c020808897bb26bc6868541022e33345ee814b007a27bc3e687090e5a1e540928ec1000e16d47e98074a0031e5c3cd872f0e1e3ffe7ff81249ff300f402984b91ff13ffe00380769ffb06ec7554ffb82963fd27fcce691fe33a64783c03d1e0d26be79e89ae9b0f1f6c3614d31837607da674c3dd0d75328e6c3845c935f33a47fc806b0a0e045c6668bdd0f8e0124272848916a62d5c698849d095e12c429c86850a5616c43348ff1135e328a7fccc7117ba045c6668ff7829601447fac1c50b363f0a7f7c5730ae23f9a7f4c5b504a53f9e2e385d50cd133a66888bdd0f8e01242728fef1fce33ec3e384e50092127429c8117199a014c0a5802f1fd233a414580750e0e3fce70589ee9fcf3f9c3e34ff1829600bc08481bf0e7a3bfa7f7cbdd1a22014c3e3804909ca045c6668c711fdb127429c8feb93de3eb439387d29fd3380c3e344c980a213227f3c0d5185d3f9616580ae9fc7039c617c2cb01551f1e6178117199a06543e34fe18b2218743b74fd98b6a34ea7e8c28304991f1e6178fd9006e045c66687c701361c5c6b6881b8a8227ba3e3cb5716a6206c7e887c71fb634327eec14701193f6e022848909c638a424e85c7135e119a3e3cc2f022e33342cd8fdb1a1a15042c087d30e361f1c6f54fdb822e33342cd84cf1036011476b85810fa61c6c7ed4e7f853239fa7a2c15f02ae0e9206dc0db1fb91f1e7ec881b0f8e31c461782bd058233ec18080db1e893f7e7e6859b1db3350c76c4fdd86023d1a7edcc2f022e37846664fd999d230bc08b8ccd032a378438b8d6d0b36160429c8541094234327ebc4f90edd3f466178117199a3f446514f859f0a02827eac7330fa523c624988f09ef705b415d4f6b82123f3218bc31706320e92776c2331ed539961868e6493df166c2c049af8ae6136a479c71b0139206e6178bdd005a045c66687c718e2067404d87110f7a26bc40d8d0d097223ca40dc9ef185e2f740168117199a067404d87110f7a1f1c638881b11e73444283806b095e152c2cd8eed0376164c27c88f29ddb1f1c638806b0a0e045c69480cf0602040a40dc48300a63dec617802d022e33340ce809b0e2e1d2c38a872d0e121c443e38c7101262d4c5ab814b037201d4145823d19f604147ea817902ee134c35c8eed09ae005440d4fd5822e33340dd859b03ed3dee617802d022e33340ce809b0e2a1cb438487110126328c02984830296042411e8074935f2f746178117199a06743e38c711ef63444283806b095e166c4d74f7b985e00b408b8ccd033a026c38a870900a639a24f7cce913de34346178bdd005a3dea4f7cc2f17ba00b408b8ccd033a026c38b8d6d0b36160429c84a0935f052c0dc89af0ac227ba250c5d309413f4e14186009fa306fc4034fcf8efa193a7e6c1bf02cd08f611e86f496a306545a84f9d89e612a2740c06700d20e925aac1dd1d012d467ce809a8f8f30bc01a8c2f022e33340ce809b0e2e35b43a587110f7a35145a88b551f9a1f1a7e2c0891f8a02327e6c117199a30bc0ce809b0e2235147da4fcb837a059c7e4ce3903ed1f1e27d81c50b363eb42c98595016e07dc0fd858100ae015421e83af0a4e1dd43e385509f8f06f477c81669f8b0a9c07f42919b2a1d6c1484e9789163a5a7e1cfad03ee3f063a587229f7f173424d4fbd80de0e927ddc7111a8a3eb627d8fac899306f426480b29f7304240924fb79f521c7a7dac05909ee3eb27d9c05909ee06f40c18fb18166351c04d4faf9f5e026a2fec5db0bf93ebe3888d451f5b07140594fab80a201da7d4c7131bc13e7638a87091cd13e6e15a82b904ea054e223831a822f054c08b84e71f3a045c16c8153022e139c7d38bdd1f5234347d680191f360ad41778fab0e3e1e4c37d8ec09f5b054c08b8fa189ce3e827d5c153022e139c7d38f7117b93ea60a9811700920b646ee4fa7808203940544fa58bd617ea7d1c4e71c193e8616c80ae9f3b31c406982d901593e6e08b84e702a600ac01880af05d633a270fc4e701d60b9405641179c3e056c08b4f999b7a3b027cbc72f0e2d3e4e2f784b29e631cb43a04ef78582027208bce1f02a62d4c5ab811718e2036404782a905323bda08bcc2f1c3e3cf46868f9319f600e47cb82a319d20b0404e87150f2a120403880931f32045c0d185411d8216e479842af847216ca08bce1f1f2633ec6178f97054633a41608f3d1a1a00e404e87150f2a1cb43888d450e321d5c14184810126054c27b8059016606ec0d185411d8216d41218105001e04241268ca3022e05dc4d682af1f35090e12181289f2f30bc70f8f3d1a1a3e4c67d80391f2e33a4160809d0e2a1e54388879d1f3a013c0328d1109ee17fc30085db0b6a12ac24c8f9f8a9614e42b54f9d9c3e3e4c67d8c2f1f2e33a41608f991e7a343401c809d0e2a1e5424080710126023400b80190346150476085b50b723e6c798c7171ada1c4426087a50fb613ec798876f0d4a16127cdc7171ada1c446a2815309ee01646a580b305de0bd40dd8d151dde0aec26784d30c7e05e469b4f99985e387c79e8f3f1a193e5e02185cf1e2a3c4c0468d0d003e019401c82631a220af47cacf831a953e4e07880909e0b010c7824f9185fa))) (q (q (ReplayFast.packedGroup 6 0x6ec2a585928a3b168c28e515f873e0aaa8a6d14d100145761de8378a2b73ea43d951598552023a89bc06b226d455e0a381fe9c97392c2c14d0d859634320e0c055038202ca8aac1470445393e00a8e4e9ab703d40208d5aa2a71f7439380b2a2a30764691514f89e20144289914da03601e28a5c4bb1002406c7425149837a05a28a3c0411a79451638f91438e26419a8a0c11103a205e289fc3bb06f144f616a81af014d44ee0cf8e30a22b0ba488a45d78bae17243345139a0e6419a89bc5070f721ec43fa87bd0b2a16440dd854b019e12d417785db0c6544d62cc913389da1452898c4d30c2544be1ad84370ee944b60e28a2ea2570f5415b512989be147a893c2d31ca939ae26e8e6aa24b181479351238b9e44862738ec585d6184a731c0591a8a1e747318d5c9a1b03541808d0d1d8a02aa686c4cf1a19447e16584e70156090600c82b505720bfc120511d89ce0bb4056511b88b60cea881c4e101de35e2828c04101d213fc828910282cf061c0b35087808243ca71bc033097a1252638ce3718e2421a88cc0390929445e26e849a9a2b1ef46a2859b1f5a07140278d14a22b08cc1ea82b8a227014c2545111892a1f3c2bf510f8192089c03380691bdd44368158226a217168429151098b9e1842883c5a10add44162d0851ca2071384074851c9d5b160c75687d28cab03dc29145b18cc619542d884dd0a9116c633186550b62127c2a45101822a14da84ad095014143fe2cb857ea1fb370404d50fb8d9e184287cd095013d43de19481faa1eb138474650c5a18a07927c9c06f1f253ef60368fbca1e7139424e50f1810a0f0c0b050ef9b7e1c42876c36f057e27320c7c18f1b7d43ae02884f1205b40b403b50e9900a1592873c053097201da872c4f5094d438e14790e19b361a7286fc7b70a2137466e8809aa1bb060c82e50db80d6141c25744ad8a0a12b286cc2470492102286bc4bd0a21432627786430a2541fe27b907ea05313c42884a378342026a51ac2c5014128c6338869c945f0144814807882d7042401a90c902d5288e5118a37145e0f8c51a4a23944628c41f68a2494470f9c1fc8a229dc700cc77190d5897a00cc03b50d380720272868c4f11ab9433e18783130749170e2e185e58bca0aba3b6c35b086e1db26dfcd431a8a13ec6df49898a2a16344c450cd80a201645c750cb8bd617fa09fc13f005143263a187170141431e344837ea18b113422482baa18713c405b40b980b213dc05c49fd89e2144a4f1c9d913c60fb44fe50c189a6183a85fc66d0d85403e339900ea17b1a9c36150bb901e1fe285cc0391b8e125285bc4eb0a2542d634b86950c7142ce02c805117a542c601890af80a201e2856c4d3015e006415c50ab80da12c274cce991ac137166e28d4aa153162c28850a782124282852c10903164282851cd451a95428672b8f8ea13f005c00a8144a13b140428d4efb80a23bec388509b835641b284cc04101ca022284bc1a320ce42566b78580a12741bc25b90918f66423e3c98f06a11b13b4266508b80b212a2838d0711bfd422601c902ea10f022404582751e8942166b685869fc701047f150838a061472840c30108de0d4a83fc059094d41f675c812907da161283dc2d9057141e62848e00a0ef1f3c2c247858f0a1f4a3a2c7450fa541d624a87cf0b0141ce4138514a0e300b40288e8b016637dc03b843b025e0c7c1358818a0df12dc80e506d89a60f54835c17b20d3008c15c5067806a41960d1809aa0c7014c25350619baa125282fc19120bb00e404d44c98296060408481250e5235146a184c89fc7139c7f1505b8a1238da6cec0731b39416609781ef02a11ac635884da887b10f43474319863207640665057896e144272ec43f1cb9415603585070195414e351868ea0a3019425785610111413e34186b31cba0e2c2238e9f06f54136219845ea097137471443df82da0f7a824c4f10a2640846ae504781de02b2822c4df0a35410e07580aca083142431e503f8b32164281ec5990a2140ee80c880085bb0b740575017833a405c80e50398d7a185281bc5990b0135e60238d78a06b1a746d0845ca06700bc7345031805a40be0ce809aa05b406c288502b82ba05541d250299df61c12813c47b0451409623d8356a0473bec3d850218e4e1eea80fc1bd016540762cf8510a0371c3c3dd4b5180a600b45a850198f421ed280bc8270135404e7258586a023209c04e47639a8a1d8a666c4fb038a02da4d7c03309ee12e47558dc5092d1f1e34389ae822f1f1c08b819919993ff66a28ffca00f125c3cc879b0eae1c3c128800900f13aa62da86bd0c2d38163598e5c9aab3554128497989ce25e26b2cd6504a1343606a82cb1a19344638780789a1b0c04065801f056933ee003807497bb016427b80b296af155c2574b53873e07924d7c25d06f51f1e3e38b5316ae2f7402089af00be0344045808902ae39fc63884cf200e26ba638ce05089a38da4d7c9af1a1a045c6668c7119f6133c2a084fb038a27bc2cd8feb0f92013c02c87bd1a2234562c9854b095d33ee6388bdd135e343408b8ccd20223444032901319f613ec0e2854113de166c3e48d450f7a02dc2c982f50a963aa468a501585ea02da808d01118e1404e3e3901317b92046283806509622044257501380823f8a6b1c4fd1ac5404602c89af1a1a) (ReplayFast.packedGroup 6 0x3f1a779c03d1de53f2e0c38fcaa3430cc48d04dcb89e2372a896c4fb225941be275906e9dc712f4771416b831205aa7efc1871fbd14a62418528a35f00f48f95149830e452251bc03d146d4106337869c9d830c2c8204359807a3b020f1c35903c5463616b91eea1e7139c8f64e0f81a6383a845c4f72115411e2709046a09f105482743198a120c62863c18d1d7141a620e918c9fd301248794f99877a431a75dcebb0a253b5e1be82609d77375424b4dad89fe36b2747c2a71cd3173c3004e3d8eae3f426d6c0f5225134f6220831a96f7122c27f84df09b518b6316859496eb0f54834817696b318942ca4aed8b32187c31691351b72165255bc61f1ab92a1e181912a898b36b431c429b80860a6a1adc4c516d20d6c5a28ab6898b2d6454384c516f613741ad8aed156d2d662628b7b06b62adc1af8359005a419c0d18b590e2a2c2c39681230252051c29c85a30add2d66016819524021cbc38b8de0898b0d6c55b84c516d22d1601c835f06b2419c2a08b74964b00e47cc9066898b131479c8b4495db011469e849c898b0c741ad8ab709e22bb438c87110eae35145ac82c1098a2c925acc31d06b62adc1ae8359098a2c948fd82830c0200dc7f444c5a3f2173c79284c495db0d6c55b8deb1dee2c941618b59222a2bb482f8b69094234f61af83590a72419c01a8b75834638f438a44cb8e2613263d99134898b47e40588a1b04660bbc15c8d5d1a96111c0278b75230a12c21adc35b007600f45928f1516d10d6e73484c902fe13145bd84f11a7a47e404a80b106be0d6c1ac91b316d213946bd91af00922a1c0808e8f0352132c5768ebb1dad46be8d991af16d13b5e3948ed7025146ce1af835d240546be1af835909ca35ec8d980e50a722c2c094859f0e5a1f342c04e6980a22a1c7348f3d16d139a6264817f098a2dec2a091f30e5a1f3481b44c9a3f213240288e68899313145bd91f91bba2da424084f11a7a2d1404a835f06ba1bd437c87050f621c846ae84c91cd32a1c6abc0411bc5132625e91ae898b34f45a291f9012a0d7c1ae914709c22a1c028802f098a377405680af16d203b4023848116162c9437a814b05161c1403a44c5a3f2451c543802f00a234f45a2809506be0d6c1ac817f1d1e12042628b69009235ec73880ed0a722c2c09484c902961cc4394872f15da1e0c6a2870b035a357403a8b59064a0c7c2014d3da3f202546ab8b7b228e03bc2708a871a7a35ec056805100562da42408e8e9aaf355c017803b007a2a1c5928b6901ce13946bc4d579cd2013c0288a8701ce01046ab4e69a3f202541af835d1cd22a1c07380411af6029c5b4817f2407120437a872923e70d7c1ac8541025139a68fc80951cd205fc747848116d201246bd80eb1616480439687cd21e614e42cf85809d1f0d7c1ae86f50df21ca43a091f29cd313c48fc809506be0d746ee8b69090212f437a80130e0a1ec473490d71616165c0758e8e9bbb01246ee51f386b605fc9008b0b035247ca900c35f06b247fe0a58122a3fb101c3c187d10b0947e616c91f9156d47ee1ae8359006e09328fcc2bd23f20b4c59251f9806e0d741ac809d0e321d5c12991f7849a47d62da8fd2a3e73ae457650d580a643528f8c4eb0976444a806c199201947be1e982b6a3db0bb405551eb8b36425a8f4c5450ab5479e3e9871b20cd47960dc893e9b7b36f46f551e39e8a02328f0d16b104e45fa8efc05f01b236ba8eec0451aad476e27f84aea3b3009c15a51d785b2451a87ac0e921e947560bc84d70191474e26f852080f739b403d51d189da40f28e7c4ed20393ffe0288fac9ed7137c78cc2df1e3138762468e1c9bcf06047b547338b3e12f40198541029606646f3870f0e663ffa7dcc1811f7147360299032a39700c48e4c28b229939ae2e98e6aa38f157425751c5890613cc3b751c38b6a126a8e0c2d91af546fe2d19044a37b14e484b51bb89c646e62e6849ea1bf16042768d6d21bd46de29c8fbf89c63efa8dac4fb1a2946ce022849ca3631e443cd87951a8a1c3c3da8d5d235f01e419385129dfb05d477e4d659aca125a8d6c0651b5d454e0e284fb0b36454a8d5c4f1203946a627d80b29a2334443cd4fc38582028274dc1c51f8518de31b84da9cdf0c0c74d48a7914e39ba8d3c6891bad469613886231b6d28c61db8a309b1f1ddc6c751a38ff6191a8d0c3ad233f19cc81a519d8cda1a728cdc68306f50a6e14d8262a33337348294387870e1bfc82c4efb9df63aca8cbd0211f1d1d4e3a98252a32b0eec343825b06fd464e38f802d1e6d464602a80570e69398e27b8e62a31f1e0438b518d8d1236628c5c6cf0c2946266c086eaa30f1c2403a4849909200a2707c1d30352383c054801d099e03228a3c0e9228d461613f831aa2a7454c2c947278e4e1f728c1c1cb0fde350405c518187860e926fecdfd066d45fe0ce809ea0b70c5482d437580860dd414f825e9cb30afc72c517d8a56156a8bdc2c3034e027a77bc0371ded45e614582c1067545de0358028a1070384841511b857e446a8bac14b051601d28b9ced305ea45ba8b8cd450f6244d278bc18b1e2e3a8e27d8ea2a2df1d8c19a5169808e45a28b6c1cb0e3e1cfc77f516b8b3e14528b4c2e7015d459e02984bb206535360cc8d4ca2cb0f0c155514d80a612ec8a651638a0e01ac69484af22c3)) (q (ReplayFast.packedGroup 6 0x282994c3011ec94c9e39f87d70b294c963ca8498a6471cbc3aa5321a32a10aa98fd15d011d3b465fd819717fd0f161e283810ca61a0c768531da3f6466c308531b9b2610aa972c2e325c9209e413906ea5970b8c96553198272078298bcf450506023a6bad073013906260d081891755059e0de8d7502cd4c5611586f4a3b701948ed531386a23c942e08d2d0bfd3b0e16f8ec2a4cb13ac82b522d847217ca761c29d0b9e48b48844e3789d600e404987b30f621ed438987930e123b0c71b8497092a499433d853b22493a467488f10a62313fc28d530f8b6a4c0a986d2e100c639d2985c2cd0c294c261718612a60f06740d38c4ca60b0d24300530389be3df2980c5db0bfd4bfe17190faa5db00e404e87130f661c443ce8d4525da40a297ecd450f3a4bb297dc23705754be62da8f7ca31b0bfc8c652f7a26215c46da52f58d8a19a2979c28308f60d3a978c283215d354602890af09e235741418d50a5df0a0c1a750858bb64212976d07f25d7162c5ee52e9888a18fa973cabf1a962c6a971c477069d0b6e16d92e2a5cb11c41ab52e388e24b1a970c6970bfd4b7e1818350904f209c84452dd9a96188c84552db81c6442a96ccd2306a149f61b0927ca5af0c0c31f4e879d0e007c69a52d585924b32969c79d0e214b461808e2ea59f062475952cd88e20d3a93bd2771bc14b2e23883529f4b16d47d252c98f3a418a963c29d06ad438e1da90e2a58b0e642f95293a52637aa961c4fb0edd4b0638d8dfea57f1e5c397812aa57b007c00c8088882b105415c52bb8bce0aba95cc1a1022d4ade34a863aa55311bc95452b58d2a1bc240cc4fd00a21c4438a8d450e1202cc6ae881900ed42ae2da8b24861314142f590cb21560c2469152b3a0563b32958cf5902f94abe93d8b24a0c3418428952ad8e22419a955c52b0a914aa6164835286130c2436e863a903304bc21d82f710314a9e23d92a58de21bcc32ac6af089e1b7a2d3c5a70ca9148626a84d10a414a8e35e85770de6114c0ff407b851601ec77b52a18b36160a94fc36904c14a762d286eea53716943785299850617f294bc4b91d09046608c8076a52b13cc91952938e2a1e541ac528b96aa38ba87ec18321fa4a2a948c55b0ad54a3e9468de08c0b18143b7528d8e2e35b440d528b83063f32944c61d0b214a169428710a50f14e491143cd879a1a3a265c4cb1ded4a163de9162a2b7456c899528389960272808d011216d3c862ed91f09c6f1ecc3da8f211c6d4a0604e927f8e2649aa93ec3b9074949ee2da8600a4f30d8c1b282baa4ef1c4c3d991ce9e633cc409451d58a9215aa707d1d51c1d49d631a85f88e8b49bc3a28efe90433bfc41090c6a4e349c47835273837634a28eac015002e034c0e981a923a949c63cb8d6d24df15040c685809c231694708526d8f223c1a935c7b323a1456602091de9f1303640ad8f8883af03640ad808f1a52415415481d69f1345647c452698a0e12c2892c6032249075e0eb8e649e0b036402f815b1e09388e0c2814b06de388a933cd5319e11bf637e86f683eb06fc0fa8de6a4cb12043b7482183762082800c03302963c1c2a081992001498e88992618a12176c92fc3150c791e163c28408a4bb1ed48e8508585de18ea7aad0850f2d38de02984eb00661ecc3d887b50f261e743848e37092e444c7aa8078a4b70e7c0b05259a122474292bc509062a1eb490780cea4ab0dbc1265253837605a2928c59d0b29493e84890c88233046437a45bd8b5616f42ef503380a640cc8e747e78fc21f9c36c50338f6a1c2481946418e06202a2a7c5090d2a1a5c18a864088af0444014429f80be3982149c54b0ad507f622b81c703f604740fe4137853e0a4c1d2405b820e016c0a4854f026d493636986eaa49704e41d25247837e491a924c02304bd491e0c28e30a48b1ec48994a7d94fa2a1425c8b7294fb12f425b8a7ca457141c91552438b36164a770c1811dc1490617790548f1b07fc3c685869edf09a47b7523f801e04a291ecd431bcd37d611b8df4a4773d142b75237853217b42ff4e1b846648da159c45b1c350a5615980bb005109a614a8268a47314e40a3856aa46f0f5416782b28e7b052c6f3818102121cf291ace0b215b15042c0506d837e164a704c2d507aa06b483690ad1c1202ba40dc199103548ce04b876ea46311240f04c7180be03440208c70a45f017c0218dec860f0c1c066844306a548b61308da506ad3dbe00b8f6ea4571a5c34c806b09690c1616f85cf053a47e41308361060945460d38cce88eb13bc2758be8860b037c7929151060a0c1c1908475054a0d5a8a8c0df019603341a8806722a136f66de8f06a4534044289522789de13ac66c52258d2e12d2911c19d13dd48862678614a43f379c5d8521d89da1dba90dc1bf02d1486618082b6a42f0c04895521586ce0d8c0bd5213896e144a908c6432269483e0dd86d30b29463e050918f0805420e2d19082a41b137c309512981ba44a2905c6871bad3d662b98f58a413062404d4f1185723c4415a520784ce413c30b51338b3a44ca902c4d30c2d480e26986cf0c2d4806839809aa3f71a1c1bd43219bbe0c828fcc6970bf147ce76086cf08e218448f7c5f5069d44a62819128a3db47143d84dd5892e37548e851b3880e2bb62da86bd0c21131e2638aec9acb00fc6b24fc7830e) (q (ReplayFast.packedGroup 6 0xd8c1b0897d13160fb44cb4a8995120a2c5934ee994f20a2c58d4dd19a8a34563d8916a96570d941b1907a95ff2574124897c9497351c82e4a0b9d922d724f6c2a70119278615392ae936b00ec99649b19a8a49124d2cd451a86059a14ac9830529263625e925893070d941b182cd0571255e49c8afe8e73043c53884bb16b9043e25e8738821b06fc2ce84ed005a487487e81830022043c0868eb30e221c5c3898d430f7a48cc3a587b3243641b42ca86ad03f6473c217868f097620ac3e18550926b00d46e8429595e613b449a8a69052a2a846f087110e2e350c6b68de715c6255c02f933b10362cc24abcd4515e60e4c1cb836306ce2b0c0f281c502fa2f7426b8d15166d0a5614a893514d20f260689004852b2bcc49a8a69008224e459b83c9052a165c1c98397158607940e2805917ba1c7c70589571d36047c2c0495786c60d9c0bf818102ee2b8a49cc36506ce122c774493595e60d941b3814b126a12ec25e8b371662122c49c80490052013c03581991fea2b0a49ccaf3052a165c49a84bb166e052c038850d1542040c6f081950e2e1d2c0fb81bb038a34a45614935a01a2cc449a9277154124d6244814b005e0d941b380490052013c03b87898e1249722aec05f2675108e4f683ed13c10f2614a8af30a1a0f24211810114d224d42ae90db166e12ec2b183610f1124d621183c90a1a040c5348af307120e5c1b08fe9166212f40b08789829626d2211c3c915e614342118789126a2cc449c8ded00824a3c550493995e60e4c1cb836100be019456181e5166e071425b8a0a926b4cec7f4805f01fd1e261b0848b0912233c59b84b71661108e1e48539052a165c579850d0f1205fc0c3842315c51e26579839306ca0e5c1b083670b021f4c38d8789158603fc0f281c51fd60104444804f00511e26068805f15424cec8448b3088470e4c1cb836306ce05dc0f280bd24f10f2614a8af30cb2199c0cc8423029629a41e485390a924cec027805f1fd62b0a1e4c3c907260e5c1b1836106ce26042a08b312676011402f849d03ca134c0be442395e606642cb8389072e0d8449a856302c226042a08b312676013c02f8e9b15850f265798393072e0d8457181e1037e255a14acaf3052a24e41e4859d07260e2423e83e115422bcc1b18361131a260c21189a70d4e19e43618823101e0d844c1900f1349108e211819d12950f26579893915420a541b183611362292c2cf819d131a260c4a5842f0fda1e243bb83c902c606c2525c59d132124e649c8b2b07260e2423e89b1852a2bcc1b183610b3e26344c183e31321250e1b18361128625041f1894492732bcc2cf82950cb2199c49c89b1166215242a089a093632bcc1b28367091236140248029035a013c571810900be2b0c2788fc692730a545798389072e29a40b0814b12710a56579850d07120d941cb836306ce167c5258fed020229a40b081990e66052c59889b110c601240528294a6f70bb46f14fed81a22b0c27880410b3e06649bd804f00ca2cdc8498b3109ca3fb29bec1091f8d4dee32c8667267637b459885490a822432525caf30b3e143432c83650cce0d841b380ff1542040c02f933b1662209c59b848b245e00a458780830a9215045928a4b049228729bcc0a5037140162739004a6ef29a43218a88a6eb12f479f537388a63a229b8c01702f934c66f087170e960654698536f88e21baa3d5c7a70f554db63438668a6d711447175369a2664d9e3d993659c16206a9b1cd811d11397e2298e5ea6c3203434d535b89762eea101cd0d04054c969928714a69f167c89c50338d7a161a617c5d30c01080e74980db185e080c8198cbb17964d3c60e503381b612dc9ac8b8720663022101cc2f09224d6c101535f80a612dc3d987b10f6a1e4c3ce8709092e47c403c92998b6a4a629aec2830bf14d6e61784b709ea3c1c81ec7950f6a40f29acc4b71e7d4a1e38b8d6d250e3efa9abc5cd0c014c9e0df93271bcd30be79c8c2ea6ab18041a48940a6a70dbc4ec53518b3a4872984c4e30b9a4c22617c0db185e2f1c6768cb716a23062617d32b09ea30bc02982030976485c607814b00ee1c243da901ca42f12ec804d27f20cd30be30c8c2f1b7b1b3c23886eb1e564862617c0db17762e340ca8a75094618640dc8bd9058a0dbc99482cd046e273473a83bb26392d4625d8b5084073434101423d89ce30ba101c23d201212e49a882e31ff2304c0498541034636f410192170212322a9a8c4b9022e4d4460982c51b794d4608b84b9007e052c0cb836f0a824afc783534f89722d42804c0db177e2e440ca854120120b8c2a0803f01b6486490b83c717620424863816b0e821cb43ca812904960d62804cb91177e065408b8a3520121c5a11ecd0d01b62f8c6698c35012600c402984830296065481887110e2a1c243968075050608f4007810919524d3461a8117058a49ec3a9534d85c6485a9a5c5db26930a0c2ff5347859244aa9a2c9ad22ba27329a1c3b5051d4d063418380a67f01148ef533d8fe6346299dc489008a37b299cc1d301924cde26b817ca66b0d8c90cc2cd243148760df8183012613e487e809b00221c4438987bd243a1ecc2ca861d226528d601b8a34a66301149985333859a0d42998cf4501114cbe01d819706de048a996c36f04a54cae01a803b18311d4e0d0836f0ea6) (ReplayFast.packedGroup 6 0x1c4c3d9804d159a13c4814898114e2260c59890c916d63b245ae879d1a8a016497584a693032a3c03d804d159a37ac2788d34809b37b458b8deb0e2a1c2404c898114e2013449b8b5d1d0a0a2c33349819bd61c4c3d9818501b6017c06c8b3114a24324572880316d606ec83c466793062cc2332c4f11d1501ee4c1807a8ad306a470f410f8b9e098203dc363151e199403d9127130200cc25e8389072a0aac0c2836306c215a433386430c0217fc2da85eb092e2a24593879b142e1c6c1b7810f16b62ae4367847305da10aa333c033097a18042da84970f361c6c0878dfc8ad3260432c86670a9206142d28389072a0aac33383970ab615a40a38a191b9615042cc8a1c9433014c86a8ee30e0a16d44cbc79d1e4217e24c0c389072a0aac0c28667072e29a45329377130e265c2d28a190de611cc2ad8a6d06de196433383610a9215a42a0821b1301286632c866706c21b3c2a48a6d1e7e15040d282bf06de295c4c08a29014a275a4cbc389072a299401f82ab132e043c38a87951f4a125a4c3d0cb0e71043e57a809c80f7199401e8a8f06c601ec50c810f224e2cac7f68987057a48a480884ef16ed28de0d7911c94332cac5638363126e449c026407b8cca00f4547807b132e12f4595899315420d8c5469127229e0a2c54d49979656295a4c3ca5715422aac8e48a9a80f70d8c893803901322bd4026809d0e22351403d92290e7212f46a9878f1d62296c0278eea80f713c4275807b1d6224dc1778abf1586296c1458d7680f70e241ca82ab06c229e459b8b1b1b96286408790b9023e01ea49bc36506ce122c8bb4665946e005401580430cca06143338397158e3b242ad880982b63b32332cb2b030a0d8406c8a510cca265c54d815b101212dc5558d5315722bc4321898706de2a92404c36112fe24dc08f811b1011265e57a809d0e321da40c280d914a2199c1cb899702b6023c1418ad31aa6415457782ef0c860cd24cbcaf5030a199c1cb815b132e141c569c55b1d99265e4148e008ccb061406c86650cc20e541c98aa115c62bd440181bb1c0234a42848b37168e1b7c2f984b7132d28de5958185146e37b48ef8ac3030a2afc5468af51dee1c4c3d9893915a613ac25b90572172165c29c8eca958f0e541c98ac6901312044048a9b007e166483a4a3795e20d8c89384f101622cac7f6927912720af41778a37007e2c4c25b8aab169e02741b781a10e221c546a2872d1aba002400387531c0f124c0944b138162381c51bcb1315364b9c6a38a369c0f06147038aab217214e4739c15b1e01381e01f84f1030a352c38f87211a8a1e4c3d087b1092a41fc82b85390a96165c0ad856689cb13940d48e8c9bfb2cac5504a8f951e46ea6f6c363224d372e7748b3695f3051c7664a8f95e22be4547804913d22a3402884f1154a2bfc6ae871f1c163efc29c81a5206d34d63888d451d162bfe177927895f32a3c0258045009200ac00a8a5714ca29b4162809d0e22351457c8a5b06ca0d8c15d82ef0f1e352c53c4af9872a0e4c4c18ac7863649e2547c04b008a0e541c4933505564d5a528c36306ce4ce24f5c28b1d0927a67df89cb8a72267e2cc9096933717342fd4997a022266c310899e93270d941b18f5a93171ecc3d887131a8a372a4abc80d0d390616578818492871b7c37447638a1234d470380cc8c1b34bc2ff43eb80664d7a14ac4e30b9a183a0c2c95716560a541b28363224e0aec1778185154a2c4c77b87110e2635143d9859f07d614543218b5b062a2b1c6a58e8b169e3b2453643eb89e213bc563831516b506164ab819707d613ac14a895708b60d941b182bb05de0c741c9838908fa2bd4595850d030a265c08180ff01760c5499d860d15722a9c3218dfd2425183657a8957052a027c38c87130ed21ecc19b864320de2daa0c2c3eb030a0a544ab845b06ca0d8c15d82ef1fda449c18e8393071211f457a8665072a1af4304860d0ec60c542f98943013e1c643b4935d0665250e5958295063a143455c8643132a040c7148a51096e2a9a3b1cb2b052a0c74286836101fe25f44c98943013e2a6c54682491a961d8c19949438e321c443b487831a8a0ccc86c92e687d7061414a895708b60d941b182bb05de3fb4893831d07260e2423e8af5165614341b08aab1636066c04f87190ed20cdc199864305062ddc18a80ff132e2bfc3048992830b0a544ab845b1fda0d941b182bb063a0e4c1c4847d1656143457c83eb017a250c0c281b906c60d8421189d4830b0d8c1b3817f033606140bb8a8e92872cac14a831d0a1a0e4c1c4847d1fda255c22d8af907d6040c1b28363057602f4245806b1bda020c18a912706ce18240dc81771286066c0c28ed092870d8c1b089eb13aa272c4f4864304922c9a1f5c50709160d8c1b0899712fa262c694860d07d6136c4a1816f03692be61b18393071211f41b080ff12fa262c1f5906c95eb0af47f6495792ae2bc616b8fec94bf0ba42e78e7292af2bd414a8b2b1526068c4ab8af9063a0e4c1c4847d0a1a06e44a181030aba03fa4abcaf116562a4c79f84bd096e255c52f506d8372250a578caf5052a0c741c9838908fa2cac54981a315e2250c59581b895e32cac5498af503460a5418e850d0cb2199c1b08103008a010c57c8af106de06e42a4854113ad401627590929fdb0d941b182b8932f))))) (q (q (q (ReplayFast.packedGroup 6 0x1eca354cf3d0a7f2f3c29f8c210d52045c7218eb30e2e35b48968cf70b3246dc2c0512d8a7e30843548117179e390c7598713213b1ecc25e91d09c8714fc0d18c208fcf354c67e46a98a7e1f9c0f380f90a061aa467b84dd0fe11f9e65f86a919ee168c3f38cf909fe390a3f3c53f18421aa467b90670e221e746a28cbf0b462f3c0708c6300a2137404984f717ba352c84e8cfd238a18ac2558fbf0a72162c84b46a9979e14fc9af8c208a7f2f3c7978cf72712045c07680d7197e4e1406b8c6300a202540768cbf0066120459484f709723eb42cd9153225a071438f87210e4615344d78793099a1e843ec84952226165429f86290d521f9a9c4cf2f19ee4e1e4c68bcea70b4d7467c538381f24e0628187f0a6ff01647ddcfbb1bc14dde25d8934a6bf137c79f935f09ae1fc29afc4b9246633e29aecc6309fe395426e84e119ee30848449357a36a1c4299dc4ff1d354ce60289152a66b3cf467b933523ae308299ac0591cce4cb665f8fbb21113e0e01c8f831f594c968489264a62b12e492c4dbb80b213dc6dd4e3fa062067471f4ef180323bc297ac04101a202aa8c0c1c51a69282e284805f1d060224045898714164602854c4f10f221e546a2879d0f6a2f74854907ea5d74c5415d52e786060ada6c4c2571b114b661f086c284e709cc01452c98a82425a957c36f00094a7626f8614a52b09d418d52778d12099a936c50909b517962f28466a027167c809901ca4d319cc807925d9b0e203212ac6130c2a172c2e092f4849f00c403a400584aa001412746638cc619742ba5233891648ca324c6490d394916355868ea46713fc26d521d8c3234b28e7c39907160aaa8e4cbdd204249928d4c0d1102143760e98e008307060c86e519d8b3a00e490e50dd9b7e1c4486e4d419eea3504751518b834624d28c4c0d3146e35c2771c0531dc5461e2f385b2a2ef0fe48cf516f804605f2296c52f0a5a05ea877d209032243ba324d0bb0c9136261dd919a88cb1a441d6826d1b111186232838308c128f610f847c9477140c28d4a3987ba0aea503c4d70d75280e5018a39140a163c51e4a039476280c2c48a069477162c2c68a3a9f93473c8108fac9e43139c79049b193623eb27b0c0d11d19357e018828b1abd3a1e0df8fc8944716947b04937875e288a408c937102137d618a8e8696eb120c94a41c3861e37d202dc1c300b51cf6017873c8b930b5c5ba42358b9208d2272c0e509c945b62738a68a26f0b7c884511f876a4672582c185160938860c68e20816b13dc05a4ee7812e3b9a121c03b0485441627c91369da3140c27080d7220913d627a8ed0a23303b488550d982962b9286ac5a1022d4286084818d214142c6145802d1dee34ec38a8009230d42be29c8abea0f71b4c35e9188a0eb167c837c051038a3eb4391874b1a9941b68b68ea29eb73c9c2c14a7989d629e46e1423f80a63d6a08cc079047e0462811c4f100a2408c86b4dbb8c7e18e417785db1b75415e2c592c8a07703bc88550379f5a351c818502d89f602546a2876f00163eb27e4cde70b3a06040a58fc89ec311e47b050158b364a12319c47b253918c631986310b5e17827d5c0d11afd059e3d981670f613e9e018828b00f117c616c8616846b08d42f885b29f4b0a2c8584f5b8b3e00bc0a58ee29e77144c80d8faa9e4f1af4791c47b1e6537e6731926c860f37e4033830b060e4b6278fc0330e121e5478f90ae9aab00c46aa90ae9ae314246b84d698b6a35a2790c2d90156136c00c8efd05713c4674886169dd31e3c00a91ba9dc713ac25d902c9da3120c01984b9092a125c6b0853b0a7e44943d74ecb85ea3cea74dc5a120893a1628087f09cab13fc3f84e2d8a72126a6fece1f1ba306a488f451d89ba14726e5c3c7224d35c66f48315003e008426d80cd1dfa0aea69ac4fd20292a1e25b911885930b245434bff808a02225bbc0f31ccd2dae1678e5496bb15040d190f894a3068c5284b5b834e28d25a7c6d30b212d3664c81cb18c92d1e2a08948964f111c15c4b1b889a0c6a58bcc3300b22fca589c039264a028257ac0391e461262577d16f1ab92a962738aa495cb06647fa4ae383963bfc6a08bdc957f488c0ce8feb0fa6000438d902e8fff06543ff8de0955707142cc85810f921f4c6b68d450e9a1edc05b81fb065244d2552c1a91f4d2a6e0848fde951f14e47164a8d82963a6a544c7270b2129e63218dd082cf1cfc6a2816693fb1c7c3cf87b313f920663888d451da620624fed2dd13f929b605580191e2129a6176918a94cb16b43528f2694b7190c277851494af00b40504a519ae2027a3b6c12f0ed9288e0f6904c8fcf1a442d587e6943b287416182c119c9287667b82c519b92866910863e942f0afc5114a0b827204ec0644989831a2ffa28bc6431ac6408428b49878196113406449618d560f2a16ec04705b9257602891a892b725844ae832912b5260681d91f08ccf00dc94044a78a7204a203dc06b24d10136547807b009a199c1ca838906c60c748938b2b15e249e458b8aa7169a0bbc2538a7105560a2c6bb8643130e2daa253cef70e223514177831d072a0e4c2538acd0636352c50544a79dee1c4c3d987111a860614330839306c2017c06c899314a22dac27686df15ca190c7a6836f1311013603d8a8f009a2cac553404d95ea01ec5478deb0e22) (ReplayFast.packedGroup 6 0x4c4a056cdf31d3613fc64484b909be3cfc5fd80ef05ca02b40bf8f070a821e5c6b6840a9be73ce46434dd79a9203d45d380ef17f637cc6eb8c869be73c2c2e693049baf3cfc25c8eaf1911371e36486689b5f02549614da783d6413203fc07f0205149e33885270fc1364e226924a997f072411d81e2884b109459fc21726f1050e20d915c827f050c09f4b3788323812205c5850b021af42cb840a966312f46b34b0f8d7a3ab2579c4b922252b1e0848fca95870b947924aa19636253a4c1c98301e524e6793865b8b323ab22aec051206d0d9602890d881e703cc6f68b0e81e703cc32d804d167e44a456340f38cb603cc2ae8ac3008a2cac55080371fda0af41b28363013a1c446a282bb12720bbc65f40f39b262cac5508b310cb63fb415e850109be147c06e80f315862bcc7648b3700b23e0a32dcd93072a08ec1c482ab267636941ca865b1ce9369626f8e849b4703b451b4d219a4237fa6cdc5b513692bbe17a84fd15dd365e6f58e6d252d365601784bd229d364e0268b3e99fb166489c4cf98dbe1bb267bc05909ee0bd45774cbf9a962cda20fc43b025e3652205d22123a50ef60d18b888463107c1de8d930462102c5b54ca18072371c24c4c97891a12242a44c638d763872610c4d10c292ff688f83b51b452f3e338869a96eb00f41ac8541257d15e60d185789637068c58d4b2d831a3002053c047014d2ca60cc8da6963706646cb4a1b831a2ff24d3c541139d110e221844113f1268e2788f3a934308dc15c49498c0234e42fb407f81fe01fc067465183961d122bcc199181d107e118841f08361842118cda504610b1e4278839064e20ca118c9490ca215f41184165886e0592118c3bd058e08c41cc847d043608744d386510af225261de82c704620e6423e821b234e268c1de82c704620e6423e821d234e086c4d0857b0ca30ef41638231073211f4109821b234e25241de82c704620e6423e8213043a194410d8577129519461638231077a0e6423e821b0412084c10e89510dc619424ffc879005127e602f80c6887b189421e49f7822e2f6425d8d0a92a7166c2cc8cc48ca3252c49d858d12a508c632882311be645724dfc4e70c1d26f64de8ca1030e33224dec19f0326321a4c4c177104f008c15d47ff834a045a328c3bd088249f4328837c8fcf21c4135886e8dfb068c0d289888d5309ac871453f84d64d0c1da867121c1147660a820318210b1e6eb86870ca20d8430084691a4508c6118915c84e74d0c3368d9b0d3508c61de843f046211f411982c704e5145e28b851d13ee163c4ff451d8b1a162c4fc4517937e26f42c489c689cb1acc72e429b80d2031a13bc5990a2d08c68d383bd06fa194432b843f04ee0ab412b927d043a08c42f7829a846308c4037829b8ab6159213bc43f077a0df4328868706c23dbc1048213077a0df421f865124fa194c72e8657043a469c0bc84d7143609fc13e85650962156a139c3bd06fa0584343829a84df09dc13941f784ea02f458d41c9878643c4042915e81031f9c29f81f7197e139467b851d1b0a06a464b8109012e02045e7802f02fe2cb459484ed0b323fa429c8581151a1f243e68c631a861e743de872d1d723bfc8b18125086e072467c814f0906014c8f88b750df209bc35686fc8a3b30840408bcf0346147467c84f30d52045c2cc93768a3b139467b81f7197e14fc3ff811709fe14723ffcc2109ca27a467b44e58d52045c9c38081810207dc65f853f1db9020604081f7197e14fc27280451b5d13963ff811719ee139461088118b324b223ffc1f716ee32fa040c06500c202043ff855b0a5607dc7808cbe8fff07dc7668cbe89cb07dc65f853f0ffe33dc6c284e502fe325c084881118c6056c413908717fe14e42a280610ab62a342b685a3022d2a363f785991db120460fb8cbf0ffe4cfc67b47ff83ee32fc3ff915918c51ffe0fb8cbf1022209c3ff8cf89023045c2cc8041102207dc65f8aa524e2325a413c15b00ca4262408c1f7197e14fc25b91ad19f11ffe29f933483ef07dc3f3c1170d5314fc88541f78d5233dc0fb8733179d07de3548cf703ee318c2cf853f0fce308484488270e2233e43de84ed22c51f9e0fb8c630d5233dc29f804109da20448498cf88d533cbc61081f718c6167c29f8de10e2e1d2c79e8bcf16a235349398cf883ef07dc3548cf900b206647f58f9f22a51aa60cc859f0d522f3c0288a8c8d531aa467b853f1e0607de0a381990d5233dc2cf81c50ffe07dc61087491fd2382c75e46a989e2424c2a08733033233e45e780650f1e33f47f98b588a7f14fc9968cf88a7f14fc3f38c2101d2045c0688c6309e2039465f86a9212633da996c53f0fce30840688c6301ca32fc07481170d5233dc032878f19fa4d945acc1c509e2167c38f87b30fae02dc5ac916a8fcf14fc9968cf90fce045c07980dd26ba32fa3f3c53f265a33e403286a919ee026404984810a1a1f9c63180ff09e2056c2cc90670f1e33f49c4c7110e261ef43b787b30a2a187476785908fcf4cb467c86a919ee024c240853f01b232fc844859f0e221c4c3de87b309da436c8b5854b0b221dbc30e87e6a65b1aa467b853f265a318c06c80dd197e209c08b532d8d5233dc29f80592712045c079932ca7131aa49ac8cf6a70b14e40cc89eea6bf056c4e58f00a25b06647f54e43a286)) (q (ReplayFast.packedGroup 6 0x38ee01990069c0b08dc18682b49c07473c73c4de385b2142418a82b5056e007c01380cf1dfa2a326e3c0d3146d36de08485411e0e1e443cb8d430e5e35b483e4da589d612ec80e4d77835a0b846ee4d5184d60c9c9a1462f84e218bc6db4cb583561722646c6750d4a16b43274c8b89e202cc81091aa99131e6c38787911a8a3542643c5410b021f343ca86fb06b1321670590390b05320e1728de2990342a47834c3f8b32437a617cd6d17f71edc8e84ba78a72470a577c4bb1e912b8602884f1006612f48d84adf8a6215d256ec7b123a12b6e7488614951b139c26d41658d4e0592543c3bf04ea0aaa532ce571d4528ce0c685411519288617790a093d70ad415b823907ae119a4c3d0c71c760d624b5c7111a863ae2143c2c1050e173485585cf196d1fd626f85cb1b8e1852143c2bd0c220af416082c30d9e0a1a3bcc94f065e2512143ccb50c2208cc78a8cc90c26137c08b828704c6099c1dd86318d060df2143c04326ea2ee20acc67514c902b614382bd02b218c43bc8c871e36139c640803f0a8202b437d8498815b056414382bd0c62451c64583c9187e13c43bc8c87015a320c3c887951a8a1ed43fa8c891a960c8c90947f58c62056414382bd228e322c0568c831d92484464647799e7a18c60ac86311e5e321a318c0ad19060a1c3188c8102b20afc64284e7057a1fd46458779056a0adc00c8fa1083218523fac0ad19060a1c3188c8102b2139c5d382bd0c2618542da86bd0a820d643cb879b1ada1c3c6b08c8909fe43fc822477985de02b464182870c6232045d384bd0eca30fc18a924f19191d9625e80511e3e1c84868463182b20a1c15e85bda24e3a7c2738fa30b9e111c59b861682b30a1c15e80ad19062fec1608c811e3616f45d38c8716363cfc8338541097a1c5c6458d6d09be05622dec4e3224e08cc2ec804b240d13d64c381e088bf0e2c18d433785b20ad2143c33719020a1c643845f1c062fea22fc45f19120cdc6408287190e39ac6458765174e12ec029802d0ef20a0c6174287866e117c6448765174e18c45fd80ad1906365c1438033013a1c6c388879d0e2a1c243ca84b92172125c33d80330972125c0568c830126014c56d8adf09ea16f47ce445f88be1d9619b8f1b19011c7607c910a88bf2e9c056933b191618c408183371902117c4b582e9036a229c4a34631866e448c640445f897a3c546434337866e323422f8da51915117e19b8c8d015a320c22f8bfb006e3bdc38a87090c62322438e84bb096e2e9c79e8c868e3b0cdc646845f17f600dc0568c831dee1c543848631191213ac3ca8ae115ba374c2cb89eb174e3cf491b8c8725da2a1c61f85390ffa48ea318c0ad19063ba4764878f190e2e9c027828b097a01e222fc337191a02b4641845f19123ac47748ec905de321c5d384bd0c6230fc0288fa50e3a4342318c3371aa6323222fc4e708be3c24643445f815a320c25b845f187e0f245d387891ac1117e25b803f09ce117c6b4849688bf12dc8544337815a320c3b2828b174e3cf4643803f15de30fc27e82f5066e32247ca805917f60b648a38c8b0c8643448109212866f0cdc99d8c8a866f2bbc61f80ad19061d941458ba71e7a321c2408285051218c45fd84e705b202b4641864305ea13f404a8adb15be166428a87b90f621da46a28605066e434469a843323221dec3c583d108be0f84510861514660ac47484631815a320c32184a305ea13f456d8adf1dee262c38c871114b61da43fa8d45066e434469a843300aa1dd42c687eb0c612bbe0568c830eca0a2c5d391290792322c2058bfa8ecb38145d38f3d190e395464580ad1906190c01f8e5d187e0bd45778d77066a00245fd876509ce0b643a886fb04a139767028ba71caa322c0568c830c860f242658bfa99ef190c67b4e559c0a2e9c79e8c87007e02b46419129187e0bd472a8c891f2a475c5fd4e55815a320c7028ba7225230fc17a84fd09be3cf4643803f0902476c82893110a962fec2cb809d1aee1c443de92891b5d381672e84df1c0a39546444e059cba381405684df00e24e0c8854e059cba3cbc64384b91c0a442a72ec031015a320c64586431cba45346444e5d815a320c645864322e630fc0388e5d17f6040c9208d769cbb02b4641864322e630fc01884e71e5e321c25e90c90f661ee43c98769092e0cd42da82ef05b20ad415b8e2f0c2e00642248b371f41381602980ad19060a2c01880d700f230fc38284f71a8a1e748898d4b1da6176c1778c8d0a0218f26ebd0b1023e0012598c4dd1d09102e77b87130f664842056cf39190e102c0568bfa8817102c7f18ba6815b02b44088c8a8817102c5fd8b31190e01241728de30b9a4bfc0d943078a120c1a598c40b17f62cc46eb8c809663102c5fd82e5015a322c6868c3f00a2381486882ef056a2cc400c8de29c0b02b4645840b17f6139c25e80330e3e1e4c97c8496966338142058bfb05ca139c0568c8b056a0adc1158f7d0c2a16d420c8b3106de3212702c40b17f60b9427380ad191612f40198d0d187e01446eb8c811e3e1c8486882ef056a0adc7be8615003216d47f28497166e1e6c21f870f25e20d3a6ebc2e509ce38348938e9f05fe2cdc30a440b9bae1c4c2054df383463aca6ebcf39190e02b484e8c8a8817026458d8eb2815b02b45d380f51d3613fc6eb82a7059a) (ReplayFast.packedGroup 6 0x214c41d826d109e0cb441b82c7055a4d92136c245028620cc427832d106e0b1c41d885307da0ab441e424586aa214c428883b270609b4416824507c2439c3ad83ed215210fc41e4245a63221444298143106620ec122911f102e1c0441b83b506aa123c24580810bfe2104375883f1a5e424c41c484189b200949098421081a20bc0bd8a1a84db050c4198853223e202c6e6826d1b3a210298cc1431066214c428883b201e202c6e6826d04e54c4e25b8bd49f0b00e47c250e790a620ec200882e9dfb439c452421d906620ec124884a83c720cc4278331107d050e268860f0c2a3bf40a183bb0f8d050e10e84d10c2a0ab442993830286078a77ec4d11df9363e247848d06c24db2456d3131159078e6c7883e828708741aa81e3150e214c268801b004218544288089028620ec98c83e1081a4d9693486a710794c66220801b004202249b284d9004a42a4156817b0df9078e429823b234a096412d8851106e20ec1ff81e2a4831a5437551a589a2183a81ac6ab079b0f34807421d89aa40d431f90bb06aa214c42a8839109e21346ec882b0fd2203c8d2884b0dd61ba4428866d0d3a403c1db883b105a0d84343821d1842318c841503590a640d43728021004e006c0128839109e212442893190cda213c30c9240a63319b485d884d0c46490634d88130ff621042878644a177123c2459240a06b214c41f8839109e0ca421884d510a219b41d890350c7a09e42fa869d21764c6281ac3b10cda3cac41e83e720694e1e1db869ca70719e433688daa6ef111c893536589a2006c054921321514d7613a8d3c87971a9c21783e70795363e428883d07621a7421783e71b1d4d0e13a91cf06354cd663284b718d10506246848b028145de21883b122ed0d561aa831d10a60a5c428866d0d36204c3fd93190bea213442786470c4620e419e8c20a633213c247848b0bee17cc306c6190c8d09b6247848b070a09ac136932d1072213442a8d2d0c32414a1aac85310660c74247848b109e214488f880b102637343fd931906aa21546ec88390c8e1864696923a86ab123c24586e50c1a0d52996c48f091609ac13688391a5e213298cc853004e009400d8021109220cc42788511082143c88f88130ff60c7432549318ff21fdc4078dcd223e231c6ec8930a6270fe41f388caa1630eb421783e721614c4621783e708b9439e44c83f911351d4e01d875298c711146314f098066439a2dec3c31e110fce16885bc82cb0fcc0b253058a0241120fbc34303ed47fe00c8978878b0e2c1e24e37897238da05ac02d0169206601688188ea70b143a94e75a5c239d2711c02f23fd181627c860483eb00c47114181830207d248cc02706960ad2486c91912194bc60e580aca5db09c441c4219a5da086410f882ea5db009c00d8021004a21f410a884898c713641ce843f18c5249648a849312494ba648589270926245a447c88f09262232105c45104164c6248cc49312312486490849312214b0e469812112194afe488812111b123c6214802711e14a5e26a844125d11bf637e882e965b068c5965289804e0b5c15c44278d02152220ac427082949f62fa860ea4ef1a543578e1ca4e70b5c30b4a1d943a30ac61182bf18313ee69378fb903de3bfa7e2c01b00423f128e1c4d9238549c63219228a49f35143ce92dca497067c059524184f217ca91dc84d0c422152478c419057117462e88e1c91bf1a241c048ad919a0fb446f48ab91e223ba1f8c3f107ca0f9c45c43f1915a0fc447c43e987d222ac1ff88e887d30fa41f688b8a427134400d80ab084202a20b3c59f02cd3b1626885cf1d89481e41d83e310791d6e41f885307f220ea20fc64324250a3e20f875b051d479e007824ca133056c84c476183161d826dbcd6f0b091d8601e8db6829f014c25c80331e0e1e443cd8d450f3a1c3c6a58bdd211601e403b843b025e09b40a7876093cb0634602442388460f8c1fc89e4a3a70f5416b916f057146c60d591b0a38700940bc841702f946c60e985c8a0d70f5416b906a816713cc02c81c501663f067e08e30a35b00cc25e8dd4a35732143d9436786ce04542eb51978a8245ca8c8d1e70b0945ce83b8358a2bb005400b85530a6e135c25751598a120c547404d938786364a50dc1a3143536866d09092a29f11041a290ff8436384a871c4530662256a1bac1a1181d0b3e11982cf06e943860d281990346303222bc06108ad437e20e8d98950f0d0454350b1866211726c7cd8f10152cde1d8869e82db05b42248b369b13109c6c44d9f876e367a12bc257227d42a61098e12868f0efc1a3847ca13b092c0f1509388621172841c3b9083611f283ec3b108c63684820504d9f7a12d2740ce81019d2c6e1768b1aa06f203c807501d9016403a803c4e309393fce27880950b3e2d64846861f0c3a02dc393859482cf13c40b38514852310c413583ad05213fa6362860e8387070c8f14fcb8d4e49a23b6c3b70ed939c60228e709f4b1a642b64f9fa32e44d27ced01923a1364e13a8d929aeb13c46ba4f6fa0e63bda0a0c1410ab53d2627f90449e77137c8414f1f88e61b3c7994f098272114469c420587160e3c102816d03c13c0e3678efd85ae185276cc43f08820aea72ac4d105da395430a4ebd85b2095273cc5490ba249da735c6c50d96387272ec5cf0c1d395636486d11c39))) (q (q (ReplayFast.packedGroup 6 0x123c24586190c4234b4481433d877e123c24684d504ea1b1c85a8b4a84eb1104054847d041a1634445427382ca242c48284d5041e22fc31f8625169639aa107c20f015105960548165041f0d1419e420584ea17fa0b2c20f12120814483866d088a02a413990ff10be4e1c405877702ca0b1c23e416581521364013801b004200941068215111627fc0bc81651a6e2382163c48d09160e3c2ad4273840a13442228473058e217c1398614858f083c484813911fe157c2bb88fa841f24241028907120a135409c84d10a36111434a80a9091e122c16389031a5e22fc2b6821b041e2274193826b13062ff4038833d02063954709433d923202a2163c20502721354268851b088a4c04107856c84e7009c00d8021004a420c21088cf0237046c4ff420f81520d3426880850436384c08182ed0c29081609c88ff1216081448588ff0b1a050444542058b1223f209cc273120e0814485820f07620edc1d588ed10be233c118813d027223f42c7888a841f241c482890b0152083c476834d043e1b9c1df89090cda1a8c34e880b101a37343ed8dd9117e110496c847c841f241c482890b08a61bac34f880b102e1f943bb8701041e0f8416388e106c61acc1b9833d119d0dce16388e1121613541fa88af055a182431f88bf120242ec3178902867b123c24686830776466c334825b07460e744a442c787c60f944678d89115d083e21a845d06520cbc45f88af055a2584470420584e6241c013801b0042009437086e5121223b433683b10d3a202c40b87770e020cf410782c7071e0e2c1dd83c3119e217c1fc89370236222c4ff820503c223840b186a7085e373a107c0a9004e006c0108025042e083c4ff888b07fa369a19ec0a9063a0d241a188af117e0fec84942c784e602a419e8085120e241437288ed07621b84484866d091e123434e88170e020b1c2e785cb0556364413a88e1117e0ca498842c7920e19b41d8869d10261fec163433d920e09cc37288ed07621b84484866d10be0cf447d869d10261fec16389070dc2242433686e511da0ec434e88170e02202c3bb8597091e12343428d9111c21a9c1f3842f1b9e24dc3a2433d90be23b44838a3110261fec08f88cf232a0b1e482848f091617dc69790bb117e1864194864684e7241c3008905113a09cc47686e70dca2424485866d223e1a8c405880d1b9a1f6c6ec88bf0b421104054834512121b0c48480a9043e1344013801b004200941f090ff147a02341dc8103119e100430a80a513fd09ce44e89050662260c0f18909043b4b8473541e388a6241424780270036123401080250d7a447c92086eb102e1c0485888e10d6e36446c78685119e23ec1fc91a106e6048421988af13fe222c20b83de8287244c4838493124502a6054827302861354370860d03c6176c31c8851076208741b082c7109e215491d8435067a11741f08e6b07222d2c8cd829d258e09742fc433d8f16203c3068b3710a10b1e10e860d028609cc163421d8152050c370885510a2078c2ed860d0152050c3708435043a1bf442186ab109e20ec91d83cc843b214410e883b067a40dc415433d8c1a10d442883b103c6176c05481430dc2213c91d883d0d1e403c8cf864d10160fd43f288370bbe0ab4976421d8c1a10d4428883b07620f8c8cf41e383c621420f9c3610d0619a20f1c84f109a1a5c0f981e30c1a02a40a186e1091e123442a883b106610d480791a110260fd4903875d106e0d8c35982ad0cd220e433f821d1aa1078e0f981e30d2e183405481430dc2123c24684d5217617d431f89830d8e0cf441d884b106e0fd484e433d8c1a0ab419e92070101078e30680a902861b8413981e30dfa42ec4218855107618642179034858f078c6c486fc83e702a40a186e10c1a1a5c341848f091a0d8433486b30eb61a8424581f31016373442a843d0d1e487441c41f3966e18320b6c927248a239a054c2c7004e009400d8021109209cc0a18521256a07cc139883f02da050c00d84d1015602a4214884307c621020f9c83b06c21a0c93b86f082db09cc41f88510762050c80788170e0207c43f68831107a05b441781f307ee1182163c273107e09cc95a8521058e050c41684290d52210608b804d1cd51aa6163882d0d52079c4208843028620f40b686091062212c219907d10a1210e41e884f055a0ca441c484184e64ad40a183e31cd60d8441d482d84e64ad40a186fd130639aa3adc435085e23aa37ec837065e213a354c2c7028623c40dc460d84e620fa163c2c70d9e050a163c14309b21bf490a882f0c1a20ec16386810242210a163c027004a006c0108849058e050a306c027004a006c010884902861a0c163d277058d106e3409276876b1a0464b43ada58621f2139c143004e006c01080250dc61b9c42a827310910df625c9312858f2154139c58d106216240a08844848b0ee41bc414382860b1c122883310a6213c41f83ad0dd6214434f8813102e1fec38090b1107a1834795424589a20914139835588361852139c24504e60ee4163837906fa0ed411d866b10721aa44284273848a0ee41aa844108fa0b1c1228143091e122c41988530b4a1ba4428932d1a5e09cc2fc823b23f50ed60a18832858f050c41982450286078c1dc84d1109e0cb441b841b0f8e183a136c4d10912123477a860e848b050c4198851048a) (ReplayFast.packedGroup 6 0xe6c948421f8286122433f811b0152021410e848d1fda39ac34c91d482370cf40a18219041a059408d80a90916473c1a5867f043e1bc42d08a7d1cd60e241ca82aa843f473c0548e0321fe087a1a5c6eb0dd20efc51e433d8b9e050a17dc0a90dd61ba451e839318c50b1e7f68e6a84330c744c184d1043a1854735802701520864970421d8286182410e4275864e0cc445e4273913e23bc19288c0843f325c780421d841a059405480270dd61ba410f821d1db20d1a10ec0a9041a059437586e90696087410f84d10036008426a848b0bfe083c0468e750f5a1fc4080426d911a21b42be8894843b0e341cc8a3c841f02a424784d50916453c709863f258908360a181650d9e1bac3748c210152087c2e58c970842009426c840d02f62c6c2a0887a83e71a8c934416d85ea00e47ca414382860ed48d2414382ca4ba40a1811b09aa2484106826d11560ec421a821d0c3242d431f816d09264104405880d1b9a1dac34786a10d5607cc10788d1055a3494458416d886a0ec44878bcf10163734347816d0d420ab40f988b511aa0cbc1fa919e84db08340b286e709aa02a410e863f0d9e453c2b7421d8c0242ec2fb420d8bee050c08d89250cda059497486a30dd21bac0548601077e0d3485d8619252e28f41f0820d121e1b0c411881d101e3734820838320a50836492866d0d4649745e74165841a13440b2860e83e339fc30041658dc20874357820d0d2a046c268848f091a1354245851b04da0e9c139841b0d8e24840a1890d201e143c40b81170e020f8c1fa83f7041e05941ef888f03e20ca42c5880511660ab4461427389aa134428d820d02361224246848b072e18042ad8273030a202439c4273823602a42458b7109722a04042856c84db087434a86af03e6083408d848f0916235446c849311a2106c4c183290bee34bc45d41f3891e12340f9421d841a046c10e841b0dc622aa10ec11b041a19643718c9711550836106867f091a122c3708c9721d10836244848d0a820b1c2a08489091a083477a8914841b0834372821d07c21504139848f091a172c13682751b221a9c471427384da23ba12dc08522c9087608d825b041a1b942da8c2104e624ac49788f90756087480783e307ee202c40b88e9110a1d7c38086b7055a0f7c4648895065210c423181c51e56186417d42738dca09cc244848d0a820b1e77a891284e719e41b485b50152008426a821d07f2100445688770d6e0ab41ef8217014a033c45e85a101fe03ec18e834900e236ac77e421d891643542d284b7199615041ac8199201508661a182b4841b096c08d84d909a21354012851b0de60834495891f0a1e08642398c2108421034442817b1635086622280a9091e009c246811704320fa46c88685056a24548a7811f10d10866054834b21fe08742b7420d8de6111426a84d10a36096c08d80a900360084106891d058e30841a590ff10c609cc200887d04320d82139c2bd06d216d4054848b022e047c25b82731942029461642c786d20f84139840f1f962392139c21d0759083612d86f306d20cf41068c210842220410e92be841b0cf4494825b07561a7c40a86ff0de613441398615023612f422280a9069643fc43290591122083423e82c70ad90cf608d850f04e61bcc6108421043a15dc2bd887a84e71bcc22284d509a2146c12d80a90036008408b840107da0ffc139834b21fe0cf41bd8874867b123c2468d910d0a15ba139c0a9091e009c24683e91b221a1415a88b1229e047c42d425b89a2135412d833d088a1b9428d835511a609cc30a80a9003600841a590ff0af621cc1bdc21506c302941a3808d020509ce610842104e50d56268833d06aa0ee43e38c20867b1a541b0833d06f6233219ec361070a236c1b0833d070b1a541bdc48b1b1e1b6c61087c706c70e341dd8e74867b096c1b08695091a308419e88ad06c61adc6da433d91b20ec4336869d10161ddc054833d0692020419488bb055a0dea1b0c25b06c2233446c811b11b64e0c1d8869d102e1c0440987fb10161f941f0848f091a0cf42fa88d70796193435388cb1b221a14468857d10e6105c454832f08ba192c1c284b70bc10f2e1f0827486f70f2c465433d91b62364247848b113217fc1988d2f067a22ea1b0c6951b1e1adc94442758cda0ec413a433d8cda0ec46d0869c84b71a5446e8d8f0d6e096c944833d18421f1c1dd85fe867b1a546c786db11f21adc474892b091e122c69785f3217623241c683290f8e0d3c1f8808084b71a546c786b711d21a1c495892f091e122c1dc833d07c20dec3e3823b04b622e445285ff07de0cb46978885119241a429f8914867b24ac08d84d109aa1b9448f851b0a1e0d5408b42759b0e255a139c57b10e50876244848d1de9083e471849311cd059643d849310fd04e6246848b21d1046e08d81390de2059408d81390de505960b2811b02724ad47354165823623b4482848f0916260c194832f117e22bc69786090bed046e0b286e3041e059405480270036008401286cf043a0d841c48393119e43fc23e885f042a046a10ec1651216241448384d504e6087445f863f0c4a0c9c191889d115e42ec6c48903119e09c4807880b0fca37342ef864d087908760b2820f027223fc367821d077e09d210ec21d02c909ce0b2890b027223fc482820f04e60dcc19e821c86e7)) (q (ReplayFast.packedGroup 6 0x20343ed811d111a07b447786e70dca0cac48a891707c21a8c85f411d804a04e4013807f015205042688671023a047c0bd886d03d222220bdc1390b4a12342458121004e156c03f80a9068600941db869f101a1f6c1e683e5072a1a642b0812d028605ec26881ed10ee23340f4d195084a184a0bdc6e70dca0cac1f0817b110a221c0f1c6a30d8505ee1f0840f083a232c85e88dc8287046c244848b19a2334c0a184bb122221946cf8a3080ff12342458139004e156c1cf81410ac21a641f283950b4a006c010808d1cea0c0c1cd838f015245640804025891a122c08d81390242009c2ad839f0282158434c83e5072a16941e680a90912006c010889310ce00940bd808d114601fc0398e7517760c2c0f481ed037e040c44188f7175a06b4195417b90ce24a448980a90686050c0f481ed110623dc195841d023e236a0a1c11b09a212242468cd31982190c66a8e6b0c1e0f7c6da40258272009c2b088670282224c246848b0ab60e6c34c83e5072a1694054802109aa033c03f802503da23dc37386e5069a0d2c72a80fe804b04841f2811b0272169401381411126158443384d50042033c03f8143118e24a405484d9091200946278fc5054e072c66080ad064605e40d69379116d050e08d80a90912122c080834d11ee07b4668935b19a501fe09c8121004e1584433811b0282224c2d284890036008404688a300e62eec0e28b9e804f04e40f986e50dc20f342b583e5072a169409080a9004e008426a807f041e078c10f8601028605ec05280fb019e3dec105417b863a046c37286e10b4a02a426c848f0912123401084d5004a0b2c07d80cf041605ec6c886870af221cc4428877110645dc43841438152040c0b280a5043209cc2be8142843f02a426c802109aa00941a481030202029406785bd041618f4795817a83c7083c0f983cd0ad602a4247848b1a5e078c19f85ff0bee096412d420f827207cc3708c2082cb046c244848b17a2340425d8cfe80ff04e40f986e50d2a0f342b583e5072a02a4247801b0042122c04285ff1a5e08c403f92cd058e0b9c91b86dd23c501fe05483cd0ad60214300815f00fe1a1c12e837e80ff08c4245848f03e602a41e6856b010a17fc69780710272046c37286e10b4a0f94244821f2386059403f80e70af206c4107886e80ff135401080cf023602a4244807f169a029413641658152135418e827500fe02940b2421f84620f84245848f03e602a41e6856b010a17fc697815702721b94370869507ca0e542d284511e8a079491b80db0dbe1a841738219043e09d493488a284eb09d41bd88f485cf0f342b581f30d2a051c08d8489072e340a118c48b091e07cc05483cd0ad602142ff8d2f023618040ab807102721b842d284d90912009490591d9167e05941078579137a38cc0bd817908960792107c2fb110a220c3f38bfc83e70f342b580a9041e021497081f307ca0e54735420f87ca07cc1ca820f074639aa107c3e5027216941ca83cd0ad607cc0b083911cd507ce1e6856b07ca0e5409c85a501521364268802700361bac0f9820f069a040c87881c907460cac1739169081e107435d85d104cd083e24583e503e60f342b586eb078204e42d2820f24b639d2107c0a909aa18fc1a283ca83e71bac1e6856b07ca0e54054801b0042021497085ff03e617b494b91e283e702a4042811b0dd6114c0a381390b4a165c2478489091634b4118820f03e633546818181033232ac17d81ff035a1d247d48c368463046c37580a909120c740738471037215e419e41f382361bac0ab8231015202142298147027216941f285970912083c1f0839703e6334c0c0819919520bec0ff81ad0e923ea461a41f38c8624a446c892d03e624aa1cbc3e5072a04e408d85a50b2e0484244802109aa122c6808cc119fe0ed499a8c71019e34c46114373805a08160ce8fae83c7123c2458d2f040904e61e6813882430f34246848b21d20f3447d89070ce22414090839707ca1a6c1ca880b1c3a373435081e324ee1acc48588e1087a10e445f83730d1d078e4848121072e0f941ca8e1d0d420f3447d89070ce21a6c40687db0152134424682550d8615f41f08b3f10f10486483866b0d360e5c09086591cd5048640987e3079a23ec054890903c60f841f488cf0242047c1ff887910be349c45743e98cd6046c34389010b7e08ec89f860083c70f34268890911f615dc47f85a503c61a1c30741e392120f3447d857711fe204c3fd8907120a02a434588cf023e217c93486a70d46238448586e51e5623b430c81e30c8e227418e8cbe87cb134426a87f087bf135436d85f50c710f362688489091a152434086850c1d0f2e3d68100876b11fc02c83ad93620e9e0e28ff2872f241408d848909aa1a5c34a90b51206242c3108b6e872b046c2448393809a2d8a1c4c59923910e162759265203212a21c1c4eb07d614421bdc32511890d8602c915286ab0a2c71d433d90de2204443888510e224c4312864686570e3c72042c7912e0b1c450832f11350bee440886f064e21c2163c32b063e22f210fc8cd11320c9445d421d809a2c7a10cc92b11f20cc4452420d835a4dea0b2c899113e0484437411b89a2087408d8614828721bc43b83311101046e08d92e1043a0b1a08dc11b055202a40428219041a050c0b2848d0916087c17d834b0d0a) (q (ReplayFast.packedGroup 6 0x374c8148a95152204d2123c619006212ec038850d004e03ec16f8c89048e16d424b8afb15ee09b2123c03100a612ec7928e631b761c1403c828324ea0d42013c4bb1d82176c013420f8432033c12e820b097601c4286820f01f60b7c1c182cd006212ec64482470b6a125c60789fd0e2637ca123c03100a612ec3088395249e1c1403c828306a20d5c17786e321a21c843d091f10c4225d412389aa872b00c48a68971048e26a21c1cc151e7e335216fcbed1e7e313a107c219019e097418e820b00a612ec286820f0a3a2c2c5868cd51c6e42dc1ca86470b6a4bfc3fc9151199e1fa475982c50e223da43ce86d923e1046601887b30f621ed43c98709092e046424a428d8b16418a138c09509d6120c3d88d450f3a352c8f8862b0edd09b68e88135812a00c402984eb0976120c3d987b10f6a35143ce87091a962f748f8906300f209c421d8135051a1dd43f585df0b5e423210cc273041609740678383006212ec0c282e509ce185430985b5072a08648e8801b00a612ec3d887b51cc60b7c38484d70c6e09b403c4395806213ac25d903d092d086657e8219189d0e0e10580cf0706033c018825d041612ec2738d0d1efa16d48e887b30f621e4c6a2879d092e335496e8c4e870700c44c0934b22990df61728f0a86f7139c97c435f9e0e335219fc4bb0b32462a16fc0531a8a1e74868908523e10b6e3d88d4521a209c43da870900f201dc69583b31af90a3e4c08271097645344d183b3051d033e06782739e720972067c273067e09741058c0f196e2bdc57d84bb00e214340678cd5040603ec627881905b63acc0d38cc8819f0b7c2e78f25053a033c07d8c4f06f60d4219fc33f04e6097410584bb00e214341be835f040603ec761437d85be173c792829d019e03ec79f835117da0dee93a8dba819f033c89b435f89763cfc60a433f84e6082c25d8f3f181109ce273825d04160cfc139434ba3a216648d54273996e00cc25d8272867f139c78c42fb95c23c1a12ec20b05f6097419f834b00e2143408184bb0b9a302c27181a3128e06e46d8860e869702a4382879d0b9a3afc8f8433f84160bec12e8f0b057a173402984bb067e3da46ff8283132e1c4219fcf151811097617d820b0976097419e834a84bb082c17d84bb06960bec10584bb23a2097419f805309761ecc3d887b50e261e7438491f100f2176c141832d1bfe30241aec5cf0bf1097619f84bb04ba303c14390108697302c79f8cc0867f00b40198c0e85f73cbc10584bb05f6496466042fb85f60cf625d832b8f1202a217dc4bb224632dc173c59907050b1e7f88d6084eb00cc12ec4eb0976096e2a0906084634b043e9420b84b608c41058c10846309742738f2f19a2096c1188cb9006209ce7be85b51ba909b637192ee84b7096c25e8cd104da27a4608426d84b6097625e8f2f19a1096e1188cb919860a2c038850d04b609746088103050e3da402780511bd2314212eccc31e5e3344273823119720a2c8b68ccb057e35a471d425b846232e46618031244e336412e825b18210976143927084b733641188cb90c86489c01884e705b23cbc66882598df63aea118cf1519a212f48918f3f1821087e3628f34828715bc0a1856c84330354183420f8c321434686851d0406082e79c937519a105de07d893e819f142418582df053a18fc371834e80d3074c26b8069019e0332034c5730ae2134c26b8e0f15622ad40e98db50c1e1b2c33480cf0192007c2d98069027718d432a40699c1e2ac455a806700d237bc94d40cf8ae2383c5588ab50ae636d426984d703a6183c36586cf0cd2045c0d292bb019e207c2d2813b042a08447448ecd02e70e6c2ad413b83a605dc00e81111ebe156c32a8516819f383c2b88ab1156a05cc26984d703a60954067847908d60ab474040cf8b4a1bc415682230896033c09d815d1ced07ce06c89f883db0d741af86f483d71a241dd837e83d310ec097846483c71cb491f417b839613ec0c88fb082cb0a1c86941438d0a394a0a0c36f247e26d209cc033093104ae1be8d05097a2f4a093c12b0006049a096c05909ee3f1c0018fb2824340848c0411d832a1674900411b869a380a054c4bb1abd01fe1ea81ab1311009633784930049009e7ce91f0804b16ec3ea936080433824056401b823602a4244801b091a008426a848b079a048409c83e50b4a0e54013854b0d3215842ad8141025a00940b288130f4e01fc067811d02f6078c5dd8fc5011a039c0a141e382420f9408d81390b4a009c2a583cd0ac200940b288130f4e13540a0802100fe033c08e817b097e1a641ca84d1091212341b08b9f1d7a3f120bdc11b0912122c25d8cd1267231d208ec11b0912334c261933918ed01fe09c8027091a122c2ad839f071e0f942d280a900fe0d0c08e807102063b14155411d879a048409c80270ac200940b288130f4e046c08e84be82cb2f3c34f83b710c104761e6812107ca04e42d28395004e1a642b0848d0916156c096802500fe02a41a181430282047443288610ce22f3c40688170fb61c040bd885d076221640f5885701520594197885b014a4de48e181b082cb10cc054848902ca11740e283e1266a03440dc417b8dce1b94195886910d60f840f1411d879a04841f281390b4a0e5401386990ac21234245855b025a009403f80a90686050c0a083b70d3e) (ReplayFast.packedGroup 6 0x3fa42f2443988722e1a21dcb8d0866306216fcf2f0b3e0b7c66e8bd1006210e60a58ee285bf167c79784390866066416f8b9f22da02cc5ec4439847e2f1a219cda5203602a219cc643239507de21284eb004a06142198f3d0872308c5548c370b3e29e4321851517e61ecc3dc805f0e7e1dfc3b4857908760b5c1ba8e051e8a10f415b82b905de008c00c8239257a023414181f71cfe0ce40a284530aaa1b1c99090fa887b0f1c1ea90c7180110ee6118c370c8630646158a1d08b60dbc88d8e5908060a0c17783c725f639d221ccf3d09d6120c01281850a1a139c21c843b19ba2cd41e48c6500b200ec16c8e2104aa10f464c443b89d6167c2738f3d0906143452d8b6f19de10ec63c805900760b647108255195610f62b8850b07e910ee79e8b6f0082139c068805f1c664bd487980890532095c6878f4508b60dbc221897c88731ecc705804109ce0b647d0817f08421852219c42509d60094219843922d636945c98643171110e628681030f6a1c2421c9167171110e63d98e0b087212ec5c693851f7d10e63da8709086a02a45c98643133910d68e68b8688670094797859f086636945e88a5b17c910ce01287b31c16139c16c86150d7a066495044318b6a43ea217c509216a01040688a0a8853067c0c38baa884b401401244218d7a4a8220fc5b5083b0b648988f25080109661b782ef08060f1c16c82b6804f13c467e4025804a009c5de82591e7a334212cc02504b2204460843d987b2281a20dc9512682250220bc3d70571103e1fb8574819f17d492f4025804a27a4067440da28a370a00dc01b08ad04fe00d813e8803006c546426f803609ba1ffc01b24d90ff600d8f2087f7006c91743f780361ac21fac01b09b500a600d802887d3272c25043d38506478a1bac3d306220ada067c259004e2e1479e8025804e0fa45dd80cf004a0dd406d8c4f05c60a9c1fa871f1a960bbc96643f587ea3a3c65b43f58e2600dc83243e9a6b20dd21efcf1b196d033e1ba8259004a033c25b8cc107d2143c3218cd505ae024c06784b70d9e33041ef8cb71dee1c448e2828707c214342bc8a51133e19dc35286c31046203c34d897313a203fc0d8831522550fa601283f107d232da1f8c2e907d7173c87d43e989960dd2067c4eb1e7e330414386cf07be32dc01b80ce87bf0ba4884437584b214346d48c0f0b324c92183c5b505f30b5c87d4025804e009417c8f1b17750be69ac8025004e096478d8b84804b0c1c1ef80271776036c6278259181e332465b8375146a1c446a28d4b05de13ac99580591f6210ec38987150e5a1c643ab836f058a024c18e8483037249ac1f583e90c32191c01287f70ea61d7c11682f887d3009c5dd82a71eca08dc73a430784b212dc870830687bf0f7c6608259181e32dc77b87150e5a1c443ce87190eae33241b7809326560dd450e84eb090606e41f480250ea60014004800f050604a409185ff0a72176c1f7c1471d8e15aa012c5b50c020a0c89f824d13ba0024007822f004a090a1f5ccc9196e0dbc4ed913f0702172c30043e9996e303c93f8ef687bf12dc12c8f3f07bd0f9689f931e87bf302c6068c0906de00fc15f84b721c2150478387990f2e1d5c3978129001e47dc6b343cd8212395c75043078a8230fa12cc25900820c1c4bc4259860e09640138bbd23820f32183c3071e720c1c0738027177a09641e6cbbb096e32045cb43cb85ea429a183d16d060d0ede17a90a0872b150470587930b0a3aa41ac430784b21434080830707290e5e0d28080872b3cf412c8c4b198633041c1c4b719010c1e1c182590a1a04041838f3d09ce01041ca839719a216641dac2d91f4205fc64343b39faa04a21d8c1a521590e5e2738041072e12dc6648599224632dc15f82d91f421854309817f0d7a16d42e5836f190a160c1c0871f0fa228b46a58757064e00121cbc18515ba139c16c86151a8a1e746a5908b20fe0bbc2ed854b066e0adc31d823707b61a543708f450ad90e5612c8c51189e0d7e25b9258860f096428681011e7a139c12c850d020206141cb830716023364665864305b23c6c65c836f057e0954516865707010d463d987b100fa351409480071ac50c1e91384e704b206141a8835f096e335457e864305b23c6c12a8307196e195c1b7838114590d7e91384e704b20d7c6a58dc305de335416c8f1b066e0c1c65e822b0df60e521afc71f1a8a1e4c3d890c906bd0e5e913825918a2315462784b72122107a1c1c2590a1a0e0c080439589d612dc01f8d651d76125c1938dc4870701040d98fa086a30e0c626430786a20e0c15f8cbd060e32da1c1cccf060e33221abcef902d10d4662682bf18910c1e6e19021083d096668682588403069461f416f80360804273926d02de3a3212cc25905bf45b46f142738b32160a12cc27323820f241399227004e2ef45dd8d7f04b10a36192840284e7009c0689227177a09cc12c8f2f1775096616c8bb509ce2edc5e08643007e12dc12c427381a2298c0c280bb8036011c74f91270466448406080bb151a00a435c85350bad09b68ff833684bb35143ce828d17b9091e8e881358062014c24187b103da1ec409a879d0d2247c210cc697256d083e28480d5216a0c1a105c4eb0976033e2cc8dd2804f09cc12e8219019e082c25d820f0c32091c15e802705be166401884eb0976)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14e432587c91c163514775862e8c972aa42bf85810d7a05fc37986e908e61b6c6158db5032643048a08c008c5f1e7c3eb84cb895616442ed84ca8bcb018431785e50c962f445e185cd09c600dc30786bd077a196a325c5e50c5e01342868061016203f4804864b0a1e016427586571dee00dc16087110e2e35146b68d5d065219aa336c4e30b9a0a5424d86bd0a72068c2c3466b97ba06ec02c84a302f63ed40128659175a169465a899117b2069c87c894b0a72084c780465989c6173414a8a8f0935195e533860d178d192e2f28e4322691796317804d00c22e342e684e314b2179231bc5c308ce3efa317c62f0c3212ec31b91d1005a12ec02c809509d6120c3d987b10f6a04d43898d4503da1c2458890708c6f00b425d805909d6192c31b464d8f661ed438987091bfe0cb46fb464ba3a216643d88dd31a8a0c8c6ae4637805a12ec275914b100248a43d8831f214518be0308619048e18bc60c42478976091a317c04d00c22a7c306c4e30b9a179614a8fe90d96170c33485451f7d02d68338713016917867788fe48baf3a6424a406384663a7c893817107b600a4031831a80c30264251823f00c23e8c2bdc1a907e5039e0738d7880c30264251823f00c213660758a37083703ac6fe423d86de106a030c099094608fc030857b1e5e0264251823d047e12dc25d850d178e2f4426c84e71b8e034c70789f7057e0dbc16c85d712c9177e89f89408af73cbc04c84a3047a08fc2bd8061894601822bdc059096e12ec275857b07c20bb42be8019056a109415c82ef031a0424772457b89ce12ec25b8bd10a1a128c5e3805909d6120c4fb82bf034a0dbc16c857b127e25940d485d78702194c536457b89ce2f1c01d82d90af6028c4e685d387021a1c309457b85b2139c057857b03522eb2030d09902b601842e8cf0122fa3b32288c0410a210cae2cc8e4b226908f604c84a3047e0cac2b4823c8b7f0f7424645bd945e415c38242018a8208022d9cfa1083a00642da8337092e0bbc6e245af8cf616ea2bcc3031dcd09061e382b6847b15e417284e70132128c11f80eb047a28dc120457987e615e22c6c5a50a123a0c18c902b221d16262cf80248afb06bc9bd457b85b238822bcc099094608fc195ca4d065515d61c5837886573cbc19545618082034427390f31c91157e16c8ada8a7f1dd430345358d7a101a072c0e512f10cae19580990946147411f452185b247fc788451d81a6383c6e3834b89ce0b648ff8ada86570d2c92c8b9f18ca0cac62d42758c8609d21a5c2d9190214741a5827123a10d2e1a5852122da3392290c09509d604d4289852122da0202290c41d0b6a02a414587051a8a352c1778323066e08ac6aa434b85b2139c0d2834a848f0254123451d89ce16648e88ae30f6610940d28c8485b70c0c9738d370c750a3e16d828e8a3747b48e8451181ca44f226dc28319ed0a3e0198053097613ac2899049051e1ec497e91c889b312dc25d8b9e84cb174c6ed82a30086017c13244d585de1d8a268cf1b17010b3e0218233059e386c00d8e64847f033c78a823e84cb099436644c389862e4a11fc025019e448c11f900509a10ba617490fa884b10945d6423f847e0092132cdf1234e0992268cf1b1719132e369863a89873cf461b446588ca2f1a250ce871885123e321828b223510ee221834686c310ec1b0448d97ba352c0dd82ef08ff209c0be4313856e0ae4189830f08fd122e027925689130f5489582b9017a45ba23fcf452579119662d80db19b9050601d82bf0281118e00789b488c335dc0d681011b09115e1a18e74886b2e547048b9c885f0c2c10c44259c122f620a0c1970281033e067842501b63f8c0128f3d200a2c5c79e80db1fc640145f9859f09d607147da83610e3e1c8c2a58e0b0fb2165421785390ad6051c2bc8ff4885f1b4c7f5857f033e1af49b78c2a84f70a9c2ff8e7504f609fc7b24425819e10bc012842508ae10d45c38b8d261217347df8f0b171606e40cc854706de0e049aa44358976014c6d287b10f6a1e7438491f1086a176c0188ec100f20a0c4cd8fc917e5115e2868457170e2e345c993091f7e080c5c581b90332151c07d836f0702250222bc50d0976014c6d287b10f6a35143ce870923e210d42ed803100f20a0c4cd8c37040603ec5f98d4b05de4cca217c4e705ca00942cf8f2f1a1a401411f8b9f03323ed4642871e841f0b9410742df83760a7a0fbc6bd0529033e21280cf03ed06163628ce8819f13ac01282df1e7a10bc2cf8457019e2fcc58b86cf1f5a0714391874b0fb2165436986eb08a615e40fd40cf88ae009416f842f030a0b5c79e92370ffa43ec067801908bb0c5415a40cf80be2aa48f18509019d115e01282df1e7a10bc2cf8c2309d630ac0cf845701662fca22bcf3d1856308c2cf805f1cc2495c0dd87dd08671d3489d442f9e7a13ac0c28041085e10cc6328059089602049bd81ad26fa3262225c059033e454c21dcff508763faa219d16d030a3cf421784330b3e139c225845b057e0dbc16c86130c2a172c1c08a2b0dce2892228c19f0f0a4a82225c4eb18da01640cc915315ca2aac21dc54b247110ce8b6843288730b6464244338b3e316c9258ce485bf13ac0c282df0866308c5c48fbf052a12ec0cc85390d7a404a219c59f0876138c2e68fbf093e00ac21c843314b2) (ReplayFast.packedGroup 6 0x2f9407d862312dd0dae15392e1069e0bde21f91e282670bbc01b809d01261c440f687190f060c740f3813114e62f9417b82cd1eca3c7c79182b704562f6435e83c70dea069c202840702660dac6c5433f9e7201da117c0771e7208ba13dc47b1e51091e2a78ea4845f01dc1178b51063a260c01b824704f6036c5f2819d205e167c38887171a861d2c76085ed0616036c53a82cd243237d41e381bb02d207ec5d6845316aa0a941a7427b848e0c744c18ad1173e31e40e1c2a7059a0c0c7b292e7069e007c00c843f0385091e0f3850d09461864101827b173d08be03b84a3004a08bc16282bd048e0a4e06f921926520c0400f83530196031c237922103a63e32123cf1f18d908be24184a3004a08bc098831d130600dc5cf8a7501be3a945f28247057a0b148408bd8848f024c04e87110e263f5c3d99135059a0c0430f8962845f12ec333415786de0684093407786be01da06cc64304b501de030807701b2055c60b8f3d171200c402984bb09d617342fb86010bb60a0c8898f0d00f1057e84684c882af01dc0ab865700ee055c06c8293006e128c0af802503ff138c7df85cd0a7206742cf902f0e2e35b4123415f806e03cc27584a309c63efc2e6854502be07fc30085f704f2176c34b902b04aa3b3415e854b013a4b4c252415f9f7e14e42e684e300c212ec1de8f510135055e79e80d980ee03645e884eb00c20cfc61140d980c201dc6118cdd006e0a4c68180d91a06018461184a3004a0674275859f240240bc38b8d6d0e221ef4389809316662cbc59a80f309064d444f7865b0c0a3f5c5ac85390cee180c30f861d18ca16542c881c70a9615342b587030c9e057c0ab880b0efa39945e783d1148e3cac52040d980c2308c04984eb0906419c2cc815b271102a61e3853480ef01dc06c840b015107fe1cc91cf1ce902a60548293094601dc06c8aef17ca3bdc38987b3006e1c4489a935f004a167c0ce8b6916da1c5c6b680932446471432d843d0b6a170435286771dee1c5c3a587190f061d5c38a82c10946016c0fe822f05060a2414283310bfe39d43ba81ff1a5a4bec412811f078e100c361422f800a34ec1b6822d045e14fa21ec07701b200dc054829309462bbc5f284eb1dee0b04388879d26be00940ce865b0126471435287171ada488c33b8b6916da18042fb82830532176c2f985a90ee61dc43ef87870b76153469d800909550f067da8024867b16940ad8f010c9615b2154c6c50dd5091e819860e81b301dc14980a901b107ce0bf906a81b333bc32184eb19f902a64f4807780ee128c06782930152018461b864323962e345548aa702b6091c06c8edd257a44d414182a905321ecc3dc8ddf0e7e1da40f982ef066a0af450e843d0571091e0308643067a2fca054c24700ee128c067829301510ce67f4846681530184054864323964cfc7df84e30b9a14e43218599226a1ecc70585810afe069435e9273171502a603084eb098612ec05485cd0e0a1e7475f9112848f01dc1498f3d00c2091c5fc83391701091e026806100b2091c13b84bb14b23efc27185cd0a8a095415e84db0c01091e0308247098501de0308c190526307c32184a3019e0f045f7933f170e12ec02988010f621ed43ce870921ca152c0178af900ed0f06321833da2e2370a18bc713205d0a4e19e83170526128c07984cb18ca193459a8f89004a13ac66e80370b3e40bc1e087108527132c19e83170c9a018427584a3052613ac0308679094600942ce805f20ce1a1638886838f7a495a33cc50923be43740158b2d013618ee38887170f7a35b42cc8678852714345688acd18b600dc77b82c10e321c4438b87690f7a1d2c6b692370b3219e401280ff033a488c32d85390d7a0a4c375845303fe1a0c0a3863f0c76023c267927c8d07114c1778441262e0cca149d2370da61b742c88f45052519e60ad85a50d0919363268bd10cf23192326c06109d6128c341864d1dee1c4c3d987171ada1d2c38887bd058200dc28490b5009a14342cc91350ffa0a6c0128103033a488c741865b0a721af434483150ec6438c713468985560f0c1df856b0dd61a1e2a58b4e8d0b3b34780854b0a7216442bf86d30d7a1ba214dc5a50b320a6a326cbc700a612ec8e8864d24c22602341cb9f15de316a33fc2830662455c0464317867a0c5c79e867e87831ef41e0467f8b32195c33dc0370cd73c2c32c82bd11e61f4a32bc4eb067e2f0a18bcf3d062d0f0602f9256862f0cf42cc86571dee1c5c6b686588537267c52885390d7a3c0437983c102aa40ac10d8209062e0a6a32bc599009a19ac32b84bb00a619348e8466b89d644e219ec4a3019e132c030866b17e630645538c2315523e2419e8b8c8cd7128c06780610cd619ec5f846718ce2119a33dc061267e2e2433cc4bb09d647443d8879d24c519ae79e866a8ce30064753466b8cd601340308fbf09c617342a38545093e006475385990cb21f3438480a914b23fa4334466b80c23cf42cc8b870cb212ec617464b8a56152c25585db1dea17da0b5c16b02120f1c97545bf8ae616fa2f2c539034e1602265c64b0bca0164251866b255a16640ad805909d6132a337c22b0575132e6a2879d0f7a357417784ca8cd73eec01244cb9d9a152c265464b8bca128c0678599009a016403084eb09463cf40ad85a51d9a3c042a5852b0ab6)) (q (ReplayFast.packedGroup 6 0x184c2b885731b6906ae79e8061186a016427b84cf09a6056c04b811702de1c7c3cf8d4b05de18f42ed8ecf095505be15f836f034a00f42a0807d0ea21e4c0948359001e47da04bc1ab20d501e603080131e7a30d42a08059225a304a034c2d707aa0c4a009c06100f201a40b782b3047e0f04273806109060e6401d8f2f17c632a46808053012e042414580130e0e01d40a5918919a5004e01d801304560b6422e423f80c208fc6348c5f058e2e8a11fc4e7231208fa14dcbcb0536324a11fc49100c20fa41f682c7097208fa1f6c54117622a6c5df43e980c232ec7fc8bca856705bc034807900c22fdc55a8c27156230745c88509058e30d427182951d6e0fdc7df866308cd05be03480611e7a05bc159905b18ed0ace02080e50a8215846298a9b188905be030806917ee2ad45588c051f123cf40308c350a8204247ef8c1280d301e4030816f00d20acc7078c6918be2e8c01d8f2f18ee150425c85d6856701841598c5317463fe41e0cf2f18ed0ace27380610a120ffc85a85710ae60acc7978b63075b36d420e439980c23cbc67642b380c20acc6628bbf058e32ea159c4e700c206647fc8bd515022f2c6da881b137e184c3e886bd057a0bb43c182b3022d01a60308bf7184e30745c88509073201a475b8c35058f12e4163439980c22e440818c131ff230d427182950d9e35c20b7c07900c23cf41cc816f18d22fdc62f8c7718a601041068541022e0dbc22d82bf103611443e887cd0d7a1d5c39689bf0b6a05020b7cf3d00c2017c0b78c35182613cc40d859b0d061f221ccc133154a2fda0b7c0d102dd01e603091231e362e44030912300f23c5461a4079805e014c2e784b91e0e1e443cd879d0e1e01e414184f30bfa12a21b9cbcb06e632ea1c4d209205e02b2096c061197604b4649435783960d5a1c2cbe321b2334a1c1c1af1c3d0d7e0e2913a867f0ad4309822b1fb10c1635e8db685ef197c32985488167166c059425781fe06e449e825712810b9e7f783f4853712e43b042778066344424b427598a63ee4622423f9a024004662407789ce4bd2030c07700c20fa411f409f8e264192030c23f242e09dc0308383013e2f447b68076813f08fc0d1838304ee08fc03b8e9f05a60bbc6a5871f0e26027c16183eb17b1018611f921706be018413b8b9f1d2601da030c23f034608fc17b835f05ce09dc11f8b9f17a22f64161809f0e321c5c38987690e961ecc13b823f17a20b0c53a8a7100ee018428684a323a239a414191350a1e190c5f282750ffa0a6c01242f7897649fc75942e787e201da147c2c3127d09d60f3913b08b606ec26a8332847f09d40f384a3047d09d6173828f04ea01dc25d85cf05a63c9417b428f85ce09d403b80610a1a128c2e782d31e363c9414782f79cc62b72173c305097601dc03082f71e2a0b9c5f9430585ee01dc03084d085ef09d47ab807684eb09d417b806117f201dc1828f1b070a2e4a182c27505ee01845fc8c29067e30dc25b827705f62e4a13bcf1b00ed09d617b830504ea09dc1c2c077053a12ec2e784eb1d3e0bbc6a585f90e42176c3d0911284ef09d403b829d05ee0c1425d833f0b9e01842758bf30bf2176c1c2911284eb0bdc18280530976018419f827504ee4c54611427580c22fcc13a8bf0860b018419f80770a1a128c78d8b8d17020a3c64042f780c20c1403b82f709763c541738c36870b423c3cf433f9e2a01da182c0770946009418282f7262a01dc78a84bb00c2308c3218981224e3cac2cc85a512362954314851a85ef128c01280771e0a01845c9806100ee0c145c484a30a1a0a3c86487b30f263c547838b8c851f3c546c6420b85ae44aa0f4c4e31c5104ce0e99078819f169481340b5a362323a03bc061016a07a454c8a9d0266014c25d8077063a082c01980cf17de47442cc8389070a073c0e6828e819f02d403b84a30526033a105c06103d202d419f8c1883db04240c5812883d3082c0998077094602d406784bb23a2025401880530976079c18e84eb09061ec43da8d450f3a07b412e87091a962f7488990eb00f211ec2d281e9149d082e09984bb24b204cc25180b5019e01dc17b84bb04150bde0308f3917e5082e06f85a50b322662099c133094602d40678077041612dc030829319022e02149c2cd0525082e25180b505ee033a0ffc3031e8d04ce03b80b50946033c03081311e722e3205ad359026601dc05a820b006a07fa1b5c7171ada08ba105cb5104150d8602c836084170c749bf8464816b27a40998077063a2c5458c820b06d62f1c25d80b486d7128c01282f7826201da105c31d094600942328c5b05ee00b410542f7857a0a4a138c3ed04a504ce19f8132845f166432c4135834e24e2099c22f026612ec8e8809304e204d2099c077045e00dc09982bd058a0dac18e898300b2120c17b8bd905922eb40c881090af10dae15e831d1306016424184a305ee2f945ec8f1f075a009217bc4a3054e04c49708025205e1c446a28d4b05de3d9415b834f003e006411b82f6826700dc251809d0e2235141e08133006e02743888d451a960bbc3898131063a260c1668f65056e08dc53a805909d605ec2cc8bad0c5e0f6c2a592b2826700dc04e87111a8a2f746a5805901620184275850d0906128c099802523c20bbc18e8983059a3d9415b801f003208dc11c85f306d6) (ReplayFast.packedGroup 6 0x16427b8061022e00dc1628a351f621c440dd879d03ba133c2698d7302f2176c255847b0a960d4c1088ecc83bb0b3418192f3067d05be009816b86060b3416d92e71a6e4b5c50c8f2509ca47ba097c23305a63a443084107838a4bc2072c6bd1e65017614483250e6a100c204877b0d4e0f42009c01300c203940d190670e2e35b4097805d0026039483387111a8a352c177803503460164058809901260184241816f01fa041c0ee823b058205ac6548f0b052a0b5c35e8117036e08f20eec03500b2024c2418e9f19da324c78582bd02d5041e02e801302de039483387111a8a352c57f81a30e2a1cb438487190f061d5c01a8093020e077416080611a8a352c57f82ef00b216fc105811706de095c14a85c31f7e1af423384090b4a114c95a425786de01842418be3051601d4002824d028e003c78085390485077683387111a8a352c17780611d3e16fc6768b230c6d041e0b7801300ba03940d190670e2235146a5805909ee02c404c8061070a3c2c15e82d3020e0dca0b7c06100ba004c07290670e2235146a580b103460bbc3ce803500b213dc04c809309063cf474f8ced058205ac654820b067a05ba072c05d00b213dc00984a3092203948338f3f0e2204ac3ce833d01ca018402e801326fe3312072c06100ba004c83387111a8a352c17787171ada1c5439684f700b2068c592871b0a822d140498619090603940ee85b70b72090c085810915d20a6c3d741dd80c23a7c5718c92820f0b5c0b740e580c2017400990670e2235146a582f305de1c5c6b687150e5a1c643c18757007213dc02c81a31f6206ec79f84b90e3615045928b450126120c0b180e503ce07741608243001e041c65a811702ae0dbc1268289064a054420484030e6e1a9c3bb83d083bb120c74f8b2103ba36ba072c05d0026419c3888d451a960bbc0d180b10132018407282c1041605be07f811703720dbc4a7893f064e095a072c01300ba018483387111a8a352c17780590346150474f816e80bb004c03081a320ce1c5c6b6805d01ca04be7968d0081cb018402e8c69168603cc00990670e2e35b42518f3f02563e2440d8cc480bb004c83387171ada068c03080e500ba09d400990670e2e35b43888d4303460184796812e80bb039402e801320ce1c5c6b681a300c2097413acf2d18ed097600990670e2e35b40d1825d04ea3cb40e990670e2a1c2401a806109462f8c029828b00ea051c73080670ba109d683387171ada068c79680611eae33b212ec01320ce1c5c6b687150e1200d4030825d04ea2f8c669805322e909d60d18f2c84bb004c04c810320ce1c5c6b687150e121c6c38880350346024c030825d04ea2f8c5b28b6119a6014c0a592a10b3647142948e3f00ea056419889a884eb3c2c14a82bd0d7a3c54528859b197509762e785cd19d9039602e8013164a16d479f84b90a822d1483387171ada1c6c38881a30126018412e823b01ca161435e8f330c0211e42fb8279055509765418541238a077629481590b09039640d8bbe80bb004c83387111a86018479e805d18ee0394097c821195103960308f3d0266334c02f90670e221ef4072405d80e2004c83387171ada1c54396871100c22d145928f1b04ba0b040ee827500ba14241468e0110522b9a02ec5411a8600d40d1809309062b5c6228109100649bc863824302520494097843700ba0db41c3428d8a1242d47c4427583ba419c38b8d6d0e2a1cb43888d43006a0184146854104e90a3683387171ada0b0440d80ad05be200a0eecb250b6e16e42da81a30a822d1483387171ada1c6c38880930c32018414681dd02662b5c8e2852905373d0c2c2428d93262b520eec099051a0c540ee428da446314a0eec509216a1d8c0ed81dd03e1097683387171ada317c10e8b231f12206c65d423f893e19c424d40e589e6166c92b4079878e4dc2009c01300c201e4072823f04ba3cbc680425d847e018412e82d91e162b8c654425d847e448c02c8061073209740d482d9083a38242e5811707020694876425d9e5e0e1211fc61900c208fc5a08b3d029e2f5211fc4e72246018411f825d058e2ec40c6828c84bb0f04030829b04ba06bc08b43c180b213dc03083e9058e2ec49be8bbe847f018411f81a907821c7c6a583ff85de0cdc1f6c0191f410f062a084e71c161e4c1ac85b5137e184c35e82ed0ffe161212ec03d00c22f2c25c85b2847f150402c806107d20b1c8968bbe81cb0184613806117222ac455a80e50c1a30d2072c02f09ee01842a082c7097230747838df90b9e1e44267860f04ba1af48884079802601e402080e500c2010411f82f11e7a016427b82b319524df466942f182fe4dec3ff42b389ce0a3616c81ab8a8218540d58612847f010479e8061154a083408b81a5047e34040598cd2847f0184020820d022e15040d284e705b2107430a81ab8b6a1af48b9416f9fd632ea03cc01300c201e45718c0480f301840098c271e36307479e8c350a822acc5588ab50c32120c03c81ab012e045c0d2836f057e05bc2b885731b6a183c35e91730b0a16dc3e887c90f0635146d784070812352c5ee86ad08b20bc40e6912f0c0d05be03081ab1e7a30d455a8ab1012e045c0d282bf06de15040b7871f1a9612341e3823f0b6a183c35e91fc847f0afc1b781a506b21e643ab8783051a001204bc2d7012e))) (q (q (ReplayFast.packedGroup 6 0x2ebc8778ba0813b0d7c009809d17a60464633409d80263cfc25e8ba1013a0b141d9409d802612f453d80370b3213b45a2809d0e221c5c6a2874b0782009455f81c5033a08140e083be878300dc00984bd026a0ece1648bda86bf004c01b835f19fe0e662cc866a86bf13b4009803707320d7c0128c7517c20eae02882048733004c2cc835f07323c9c5284399858a0b24685435f8b3219ea178cbf5184a2e3c79c8119186504ce0e585992045046625e848100a2025408c91d080d301a41e48ec90266004c678806918723cf468b8013006e3e1c66b829fa51a40ba099c06907923b2400980690266013458e8c1b1e7a33ac7c4829e8567167c964429fa51e0092099c06907923b24099425789ea0322099c06905660094099829f00d20acc012825705e104ce17882b3004a04cc0098c030b3a0c4e0df874485e3004c03482b3004a0bc4189829f9dee1c443de829f03761eb436984ed24a10c4e06d8f3d19fd0bc679e8c3285673e1c03441339d920bc4099806900be095c159813300d20bc412b801300be13b42ce8315053e495c10581bb0fba10cc61642578026036c02f84ed04ae422461242f1826601a4764805f01b6004c79e8c3319fe0ace77b84ed04af1674342413380d204cc76480248483061c0de84fb0b36090492340699d9201a2120c7490e8e1cfc6a28db283ff0b046ba4183a6ae40ba034c1ff002601a463d824100263f8c682804109ce3cf468b8183022e0bb417881aa8307335c2cd81c522761d2470581828483004c79e8d171872335c84487171ada060e40d8cd680d33cf400980690082060c63a8fa102fe0aca0c1c06900823f8c27381ff004a004c278818319be07142ce824121860bbc16c8fa1056e18540bf83c708321af4673845b1c621d243a5877f0f6e1014191851484831c8c3a5916d2276339a0c1c06909ce07fc16c861500823e840bf8fe31e7a004c8b680250d7a090416c84e7038a16740c18c871a15090616c84e719fe167464341c3833e00fc1b7881b0a820eca0c1c2bf08b638c43a487470efe35142028241218501a60ff804d002601a462e8bf504ae319c16083aa80d3004c0ff8025009a3cf40c18b1d183633ac12b80ff03860b5c034831319220f1c1e041c399be3cf467580390632339c04e87170e96167c1af41838026013479e81c304ae03fc0c18398878342246e0914883070b5c012804d0026060c1608f03099e42d403481df038a25520c1cb3b19fe01a40c18c9a873300940268257006e0b6c04e87170e963cf40388399168a0f0401b809d0e2e1d2c3888d4509e2167c0ce91e1038a0fa687b90c2878313c401b82db013a1c446a281c10e261ecc38b8d6d0e962ce4040819b038a16747c191d113de0efe0fd90c30012124c1488d3a873333fc685819b0b3e0efa0e1c013004a013479e8aad1866070c07f8c25078201a4601818707310f060098c251e7a30cc6168025033e0e621dfc1c51c610eae79e8c75004a4a34869439989e200941c3c54115550e162cf8373837a1d121b6c38d08f907762a081dd164907fe5268ec903fd0d860d1833d86b21f3c856424185de0902190c2db18b20b0c62b431985b6337c1618ce683ff004c0ff8f3d063231ec68b8f1f002630e408b81a719e2341416090d30e2e35b4388848100e218647398539217232842c284c10b6e36bc35f87730f450c6600981ff1e7a013418c8321067a2c7466f8c5d09e218ec82f917b1922025c673433d80263cf40ff8f1f06790cfe141816f86de06840b7433d86320c8416d90d309da18ea190cc7519d633fc278863b1ded0c666128f1f183630b40d28c330a820afc0ad803f0b3216043e887cd1ce63b343ab872d0a56083c77a8fd283ff03c40ff42db858a0b6a16fc5991c9a44d216dc2c101010a6e0228545200d09d62848e8306320c842c68f1d1445078e1b78b5b0ea6078c38a425d85ae105a107c54106de05be8f38128829f15cc97b409785ae426c04b412d8eb21f4a009c12d00260c744c1820f1fc601841be816f18ee2e8c25c814f201a314a0a7c013025a3f8c18e8983041e01845d1805306fa053c63b416f825a45b402c812d00260df47f1806102de0e14009812d09ce09740bf85e084bb04b4273801305ca06aa0b7c12d0026387c0d4816a829f004c09680eb09ce0b9430985b5097209dc1419024825b004c73780610026053c096816f04ba2fda0eecaed0b0d05be096806102de304c009814f06c2061c1648c04825b004c0a782c9029e04b400982e31e1601840ee827504bb0c2c17191f283bb0974009412d82de04b401b83890e2235140838bdc82df3c7c0a7c01302de077479c806100260c744c1814f04322fda0a7c061022e053c2258c12829f018461a806100260c744c1824717ee04c45c88061155e2acc009831d0c32053a0eec0131e7201840ee816f00260c744c1825d04ea086618182cd1eca086400f82371cc22d54146c2a525c509d663b8f531745097618e898304af0a9c97081c283bb01840b781dd00b213dc00980b1022e0c744c1861906060b3410c81c301f64b7c1a983bf263a095c162837284af25c44b289730ce60eac32441dd80263ce40ee423d8b9a138c7df849f002e0064753868108ce1acc95841dd80c2045c0d0801300c207746768f3f097204c45e541dd80260b341818f650046) (ReplayFast.packedGroup 6 0x1b6c79a413384660b4c133409d9eb205e2039ce6f00d301cc8b6809d00d2004c03984e7022e0b647858d17034a06aa04ec07322da01cc595821880d301cc8b68068812f066419e4069813a01cc0348013012e2f246738de318ba0144278822d0f6235140998d5d1ffe3244177802505b20ad40d483ec845b166486b8f2f19d508661168218813b01cc8b6809c842f3824653409d812e0274009806900e6085c7978be0842f01a4009807317b605ae2cc841d0b6a04660d2833c813b027404b807300260bc40b580731e5e004c03984e7061e166408c82d9057e184c30a85cb0d7a0c0c1c08025034a0dbc8768965042e28aa08cc11919fd0c3e63a830b883e46b20b5c16b00e6139c17286150d7a004c04b809d05e20df4181856900490c0e276819f0b3e4a843e48d6d1a8a1edc7ff90d718e90bc663781191e5e342a116c4e71d2e15c42b98505216a0eb204bc09700e608662738e970432007c2af421d92822534124893c843314142f58639096a1ad456f41699af637740d48100813b378c039409780e6139c74b85730a0a42d402685711b6a1074039c09d002601cc678822d013a01cc60e806917960864591801319e208740b48c5f1d620bbc178819d032232ec04b8c9285e341743888d451ee108b67748cec843301cc04e8c1d022e069c0348bcb005a026c3888d45002633c40b48f6718bd05a604e80730026499a039c09d00d2004c1168be7187201cc682821918f605a400982c11bfe0a2c38a870900a2093c0a58f1f19ad086604e8069002608b45f38c3900e634141608dff0e22350c0b4831505ae082c22e82b7195a007c1e3819124a639820b4c09d00d2004c1168be7187201cc68282c11bfe1c5c6b68117034e05a47968d1682d330e40d38be71a0a0b046ff87150e5a1c643ab828b043101ce009809d045a30e40348be7006205a463d805100e60b8c7858d1709020c0c1058cad03220424773407380262f9c61c8117058a069c5ad87190e2a1d5c39682cd06063ce468b8f3f04320a0c03992df069e03ec10a821b13590866018820e82d308b404e801316e62dc461c806917ce3a9466b819d20621c446a182cd25ce37d41e381bb02d20864656423f83423cda116c09d00d208b455885050bd642d47578c270f1e007c256823f0aa6045c2fb825d1b6908fe28285eb098a18e485a8eb10f1e3ef42568553219617dc6da8a8707761ad435786b71d2e182c50b422d9aa608fc01b809d00d23abc07e822d057a0b045ea8c6905e232741ea8d4f05710bc6028817a845b14142f584c5216a004c57882d70bd625bc30c878f1f7a4d244ac822d07761f944b2901d12e508fe04e81170bd63ac417780690026354c75780fd16b61c446a2823f26922d6c38c8769058a0bbc30c830f066a0ccc32287f90fd208b44af896f05560eec156898507c6263a116c5e30bba08b42d58d3a847f2f547b88c68847b39b4050422f80d641547af8102840b3d8c7b4409d80d2004c04e8205179208bc034809d040a20445c3422f9dd22f1a102c09d0026081460d822f17de08f47748c18847b166427884bd2122435a117c013013a08146a98c1a840b0814016809d00264dd41cc8cea840b02749ba8d530b3213b42828eb11dd217ac1778c5b0c7208bc332409d840a0c2c11e809d00d208fc1df84f10a0a0bc21dfc505173617ac77b86390e221b4c3de84ad0a9613b481f4205847a0c2c01b809d0a0a013427685991d623ba42f582ef216a18e436983bf1d5e08141e08e8b0e3e1c8c6a287130fb21ec45ad859521ae02045a6809719810f061e08c64840b13b41028ef6878300dc02684bd21ae374c3d982c105b61c4c6259209012e31021dfc59909da40bc102c7110f7a081218bc3170fad08f611e830b9aa6027211ec09d06163ba411e85eb235a16d42fb430b80d202742828b8109e20bc675885eb05de18e4369878f009e12b42cc90d10a962a2213ac019093908fe757809c847b2fcc02884f10a0a166475885eb05de18e46ae822f8da61c8c3ec82058b22152c2564133832636fa04ec0690266027411e820526ea04cc04e823d006e004c276859905e23bdc16087110e2e1ef46b6822f047e142485a8599009a3c7c68581a70cb643e435e85391e663c0410d827485e319ac67f4205802608145e9423f862a142431f920f0ec508f6284830b0c7e1b4c18e8037009a004c30c84ed0b32091c012902f033a1c4438b92010f7a35b42ca859124461a4c8d187c4826702740348013171e04cc0348013171e30942768599047a30cc25e90d70f621ed43de870909163e9a11ec013155a142402684e3052a17341fb823e8267004c284830b0c7e1b4c02684ed0b32091c0128f391866435c3d887bd0b2a06fc10c8c02813b01a4009809d026601a4009820526ea004c03482051dee1c5c6b6823d045e31d211ecef70b320a2c38b8d6d0e2a1c243888d4500a23a8c7ff895d049e00940dd8147045e329c65a8f010bca342a102c8111dee1c5c6b6822f17c104ce5fa8b8f040a300c11e8133186508f6102823d1805081608c8205186508f6751871f1c1608ba102c29509e22ab4026822f0f923ff411e409d80d2004c178809d00260efc01b937504090efe0098037040a16641df92cf03221c4438b8dbf1ada196463a43bf994e0ece7858295057a0d7e35e8a50840b)) (q (ReplayFast.packedGroup 6 0x30cc30c8aa9052f01ec86d85ef0bce0e720bbc6eb0d0e436a09ac10d186e01847578c32821b3db4286810d052e2f645e381a7058a0c0c1668135037205da09acbd9006e04d2181c2a517ca069c51a87110f7a0c04277806117c23a745dd859f09490a962868012852f04347b6850d052e0a9425180fb0a0a146c5ad87111a8a0b1418186190cca0bbc16682b712e23cac3128974860713bc5ad87171ada1c443de82c5034e00b40498acb189e167c8f0865b24461afc166883512e61dbc5e786030c3a203418185908a3713bc66483ab18d914162778c5b075632da251c619061311ec791929b0caa3cac164c2cd056d0a9614b810d1eda260c1848293054a0184016851b0c32196c35e932924320b3400f82371e5648846ac8e7502361baa152c4ef005a260c15281a716b61c443de82c8873b154c2ab92191b023cac10c42c980c2141416442a589de33242cf82a520610c26030850509de00b46758ce5034e3acc38887bd059301ec2f790db0b32196c2a5855720f61642152c7110f7a0c042524297821a1434152801318f2343c27882c907560a5a164c1a7005a24e2152c0610a1a260c1ce82970b3e40c40ce87110e2e1ef46b680131a3213b486d854b254212948b185910d7a0d1492642978a1a004c66a410d9eda260c0868bc7006e0a5c5cf82a517ca3c7c5dd902f0e262d62152c06117c229d4184429780c20b245f0410d80c214344c1810d0946079c81880fb0e22351414b866505de4b2a14bc2e315a231d423886cf25964b9491086eb089e0a5c15244a38a1a3c7c07d918d15fa009417186cf25964b9491082fd054b0a9419a417b82f632aa086c10d0c3236f2164c2e3060211c497f91ef00f504364c184a320621c443de85791306128c0308eaf05920434653457980c2346496881bb09da436c2a5924289470e7466a8d5300490e7603085051d4a018406f933c87172bc416b820b07aa0ae4011823704720c6c69e839d071611348e992b109a61b4498d861683df042401e8187067a0d6477981ef142910ee27382d9083a18542da86bd1eaa1262043c05f0876128c0434367833e166c2bc413780724a4c8fa820e803708cc893804307ba006c1b381371dd9018e7d1804300c606ca2bcc1c51f8246020f1c03503c50ee6237851687030e041bc83b90ca633e22b5c36f0342048a2b4c54105bd157e6f786ec8ab31b2430a455585ae3e6a2a7c06118cd153679a860e88b34ddc8c2428988b20a2419945498d7a1bba29fc0371f85051679e814483af48ac0eb415b8a8239f2089c1131dd9051600985a502b63c040a286530d0214d6222894282e73a2429581728a6706fc6f38e391a9914be0308c248a4f1a5c259451b804a066c6854509a1da44fc4e44505a4562d7a27ac43f004913ce95d866889d72e5c0df8b9489cb01845fa412fa39e04ba26dc3691c451356769902114b513462da809689974d9c52d41218242296a10bc2171a15132621f8ec918f104fe2b7813f0ad913163c98358898746142ff44bba14202b2222c6f3088a1ba209fc52b027d12de0d29196875700b41d544b5858637fa256c1b1154112a61c6831a894b436c8b08e2e8303052c0c044a3888642a2249c19d0b3643e21bec37d037109be13782aa891b0e3c0ae8ad2825b04b400241e38342078a245c7270b2507ae7cc81eb011911be011823488cb14bc73c445d9f363722225c1550aae3b3209dcdef1e664a6c744813b26d503966f780e4887f01048d4443d99e60dbc689429b85363f9c0f44437806612f475d4423833a42246b781dc804306340104411a4562de21dfd07302c90e6695880231471060e0ce865b03061af4910432583224802154c06119fd0a862da835883ff00dc0ff42679f2e055a109c4fd1a8a2adc6d7414f829e41aa0e8c0931a8a1dbc30f8e8a83572954507858f14a505162b792ab1bf504be4ad812f21c61042097c995064a25ea08fc11f1491044e74f809da6ee4a52039c4cf0c1d004e154801280d3044c8158144802701a400981ab00e602741f685c50b9e0efc1cc8233224e04bc21182d31db21acc85a91310dc61b2c31c8669086e0a8469c847d03a2450486f821304ce155484f443785a636641304433a4564a2a05dcb2b017508d600b82348847133c1bb434186824d7220cc5c10fe9105e01e8fb887ef49e44f54291864a0a42187c68d0ed90c0e3468526813b01a478d8069224e0efc1fb8069224601cc07e809d054218c400981ab07da01a41508e9f0b9e0b4c79290b5219e171436586c50cd204cc00b83030c6a17da181c0690b9e44c489181ab00264a6c2aa81b921c214dc1878539078102761df86c50d960fdc03485c50b9e448c00981ab07da47e42fc86690606413c08a823305a63a7c76b8635071e4a6c69990c501391046193897687ef0fc403443ed809a2dc21f3c02519ad05162aa814487c7069c61943c19a0a267c61242698072480211ac533027f04fc2ad41ab80d20efc6f685050bd6131431c90b50b9e3ac411a86e10dc649d40d582a104d2156482643bf80d20b4c88443bb8da248121d6c107189e06fc62143a580ca08b6116833487331044893437da22a06c219acfbd16ae0e9218ac01724910c3e3bc893e86070b4c13042f18846274c4ef83e713a90aa67ab8068845b1a64912421985523cd437541ab8de6) (q (ReplayFast.packedGroup 6 0xd5415e82010616096c8b68033097a14340098bf915c210c424b430b84020d5412d850d002613cc1919375063a0c2c20d83fd9afe3e8c2bd810086470a2c15f83fd18e60c8c6ca441b897a0bec63043fd8eca0afc63940d989de03621aac20104b613cc1fe841d006612f428680130b6a173c24b8ae106aa31821fed37509e60c2e25e850d00260bec5fc420184020c1c8d642018402096c9ba84f3097a1434009830b063a14340818c31182a34a42cf819f037638c43a58bfa8403096c9ba84bd07fa143400982011861096e25e84f30c8600cc277825a854b089407d839709e60044240850d002620445c28b9309da106c2cc84ed08e21b3c97f85b502ee13143eb428d8f7a3f8213dce09175d089678f80fb802213cc112821301f509a62cf858e842713ac01e85410b3210ea07dc0fb044a0e5c27980110902260c030827b04262ee45c58b9d17b600e4278811d1d5e0e9c5ef4213854a09ec03084810426167c0cf84ed051a146c5d08b8f074e09a2146c213059a0a345c98ba50072060a146c4ed04261204146841b97020e9c1a1c4a71a290a362cf82cd0845084e0308481170a2e5c5e08a6114ba024c01c81a720ba13c438887170f7a35b42cc92011b5e196c30282130b02180c30e86c100aa14ec3f085910f82154213dc27b0b3e018414692c9171d09ee1808b851772069c1a140fb89e608941cb801104f603ea1a9c6bd261503ee1a9850d036a106c07d81df098e24ea20dc3530a1a004c90c83c708361f5c03083010b320d0c214851b09da1292214c599060213bc21484a5175d10a6214919d171d10a696890db0892155c0f04343970a00941a1905c88371c4c39f905d1706486c5c243538b0610a45dc427b89ce0b2c56d80190366320a0c4c18903162e0a112c39708360e5c13d8983044a143400982cd08f6169495a835305fa0bfc81585271d2a089a112c983072e09ec16685a5036e033e23d9025019e4ad41a98d93044909ee28683970a6e004c23d8f2304f64a6c32a83db059114de1cb84f3002214dc5c181a3007224e229bc4f3072e037c29b8593170216646df87c91eb5164e40880108af3417438b8d6d15ea2bb42c245378322064c5c5439789e614dc00885990af22e6c1cb86511c122ea21cbc5990a6e00441cb858f883e0cf22bcc4f30a6e139c0308bd314d6260c86d85531d7914de279801110222e22130c2eb04c10ff60698dc70a0e0ff4694438387063742146c301059a381414684328a4f0e341c785a526c513ce4c68010817702ec6bf420984121baa216c45322a9099e6ff814b04cd0f06795842a867f1a6429342a98b9a3efc2718fe90bee1a5c2f3846684133cac367842c802f1b3c31940118022005c5e884e300c22f4c53589830b9a13cc7df4017802e00441548011002e3cbc030820886730cfc30042098a1a46dc1e040178412354c00b4209802e0ce4008820921b6154c59a84e713063af2104c3390022308c0168d0309de005c2868599041233040819285205d08262cc8c23005a340c2778b351306082464c81912412196c38886bd0f7a01ec2f78177089637ba104c599184600b468184ef0a0e01ac59a89831ebe068c833865b0e2201ec86d86bd0f7a09fc2ab8def02ed005e28680130672004468180171982167c63281c5094e1d1c6a64017867200446818537002231942788599002e06ec4ae87230fb20b742ca854b0da63b34104929a802f0044632801720da326200bc1a909ce2cd44c18fa105b2005c2bc82548a6f0ce40088c6509e2143461180fd0a6e0eac6604537984613c42cc906722721c4429b81d08b1b436c03d85e70a0e48ac7978fbf0206151c75b8f59014d160e0cf8193015915e62b8817886730044797833889e7151c2a28fe909e514de2d2884686733efc2e685392576267c2e684e313062a8c19c44a79a8a129a28dc06117d11416278934e89d706940cc8bb8894f0714253902c89b717542e3801922ba097433444c7820e13aa0dec1bd100d129e26390c2894736e416e42e789c60b9a0bac1751d6d031e29c8586803b031c066801d266d12862778cfc879b035476a439da50e40c21a1c59909da1c443de84a4862b0c04994801f018d0c0e276859922c50b7627685990b25004679c8010826b004c63e410d80263152008c10d026a004426c8d0d1776167c2778b9f05960b740c384e70c2a1af42c189a50f910b76165859f084a067c5ac8e0b0b061af412bc4e70c29004608684d9002104160d28c6c802304346868010814f141c035855704ad00464c1810d026a029c6278051002202b459483cc814f260c0868135002212840288b291ff500466868e09014e00c40828c4f004a2bf4664805105ca139c20e836f034a18542e085cb0d7a3d64139832b0f921f3412a82130e5a04542a985370022129a082c365014e38240308ad118ea31b417284e7033e0dbc0a58255022a15c42a985370a72049c39687cd13dd029e0538f6d196d029e053817f1fee0c52053ce0909de0c0c02880a719ca067c7fd40a7859601442cf80a705ba385c26982ef0686357438f872300fa1d2c08243159eda316a181cfa318b504160cc8d4d037605e408284db062904d609a8be500c23abc5f04135821a13640868d0d054a335483a8c78821b260c086813506062e345f98599094641bc607430380c2) (ReplayFast.packedGroup 6 0x29e2cf8c1480230dbc636400180c202d400080a717c23cbc05a8001014e2f840088f15179103660998f0f1dd9004605a8001014e2f845c7803700220b0427185cd093614e477b87190e2a1cb43ab8f0306722f6a05ac0a700c20004286801301b202d47978d1881b3036489180b481b3029c00880b500023cbc321806119d6166489a84d50f7231d43b4851d004a123c7438216816b02d478a80b50a1a004c053801100c2000406c8cf318760dac77b40d9800202d405380110b9a190c271806101b2166489a87b31c163efc29c85810afe069435e927318590366321850d0026389467e40b58a1a004c053801100c2000468c8c3309de190c01680b519d6166490083e30322342c88a8ca6816b1434009806108163462000c50d0026036405a80a700220c7409d80011afe3e8c08081a91e5e029c0088b9f17ca0edc5d6400182763cbc06c850d002602d409d80a700222e7c5398a6f17ca2f1c04a82f50c8644d47cf87b30f721ec43a887691a8a430c6b18425039e073400480010016015c15f82891fae1bdc1b781a5136a180c3ea85af06a104ee06c80b502763c5405380110a1a004c5cf8b8d17ca0bd432191351f3e262c5d682c3222a2f6209dc04d016a143406c80130552029c0088b9f171a2f945e386430b3207fa06cc04d02f6013405a80d900f6143400980a700220c7409d858c81b3029c5c680a70022143400980d917c904ee2d2813a820b4c8c12640b5816a0814082412d89523d3a082c0a700220c7428683fd014e004479784e71e0604b427382d90a1a004c18e810500a2082468789b11e2e335465581a9042504160829039065508262cc84d4825b139c16c850d0026190c20e861519de343c2da86bd05160afc0d2836f025a09ca102c0b5009a05ea0eeccc9057e32da0bdc507080248ac27382d921b614c412a40e5974e001205ac0a70022039405a4177a28a358a072c04d05521434009805101ca05dc016850d00260c74058805102a6027c0bd40e58a1a004c02880e502ef30dc32191711ac50396286801301ca00b404f8d0f05864a0a04fc02d00a2358c04f871e81cb00b4286801300a2190c68782c31bfe1c4438a8d450e1219947ff832719aa01d42d281471c8e267a05ac50d0026039402680b5237617347df801500324aec19f825d08cd02d60538011063a13b405a8c7917e6190c01681530b320c9462140b5814e13b4008831d0a1a02d461b859914b61ec43de91631e3e040a05ac2d71c0a0dd40538011005a07740bb91350f661c4c04d8205005a02d46ff41778a0e48ac27686430a1e0cd478f86cf08da335418b817683bb00b427682d703ba4a0428987b30e26026c10280b5858240bc90480b5050d081688a8b2c83bb190c87d85b50b9e33bc14582c1040903962868013009a0aa40538011063a143427680e5155230dc5f9864303ba01ec86d85990aae154c3d885e7220a1ef436984a522c608647328479020503960169065005a029c2868011063a1c4438987bd0f66077463c8b6f1a1e01ec86d83030b32069c2ab85ef0206039475641dd814e484400840fba6ce45aa06cc6430941029e286801301b2029c07d851a82d70bd485240fb80c2036405380fb041209ec06c8061014e05ac5d080fb070a0772104c0d900c2029c0b58ba101f61434009847509022e3c01c8f1f004a0e9c08e41dd9e3e00920b5c0fb014e05ac27382ed1b8e00942c48199190d05ae07d80a700c20364286801308ea2e3c01c816b175e0774321811d236200920eec0d900c2029c0b58baf01f64d341cb416b81b2029c0308b8f01f6417c0c887171ada0b5c78f858903b903ee07d80d900c2029c321825b17b5048679982791bdd029e090816b1c12029c06c850d00262ecc05380d90a1a004c084820914662e920b5c0a70a1a004c06c8bdf02d60482109c2d91f42006415c8f9b066e0f6c26140a78242084c053831d0a1a082478f85990202296c88e87b302fe48d2112c6bd0be1084e090822501b2084a112c121014e082418e850d00260b64037822503523e846f2801905720cdc1ed9185096212cc26b854b02f206ec2519210844b0b6427380d924221ecc7058599044a2eac3288b9c844b069481c82728413436c2a9922b0242139c0268ebc80df0b6403740a782420e5c07d8225014e08240cc826884130b8406c850d00262e5c2cc8651015a06b4100c4710d9e0822053c50700d6035488e81ad014e12ba090c50d002603640908b9305f62f04152831d020642240ce859f0e221c5c3898d450f7a1d2c3d9820103f644cc181832921862e92100c2a5063a143417d801301b204845e08103037634a40e28ba48243036417d8201170a0a9418e850d0c8613bc8b587b10f7a167c081812122c62e0209dc13b21b50bee78f850d00260bec06c8b93054a2f7c8bd81a70e2e35b42cc90ac83132e2c5c18189214d054e88a838a80df007c03782b902a60ad217dcf1f054a190c06c82011716096e89a85990f66382c1d8420180720a9432184ef03461664900413b8aae48ac2f7813a81b3080406c87330049036606c820109e60c8c12d820109e6018425e850d00260bec63e432380c212f428680131b8e383c06983231a261d84657432389de190c21b85b50617139c29040d984024dd42798061006612f4286801301b230ea100d37509e6))))) (q (q (q (ReplayFast.packedGroup 6 0x436c2a584ed033a036c2cc8d0300e200d46f0899f126a196c3888717097e1ef43a587a30b2207f48cc4087800214340a2804d004a004c09d881119a9002e026802500161434009813b18f200e414f802500160004286810c809b0094286801300020454043843f09da436c2ab85530a9601ec2f3813703ce029c03084110262013440d80970f9216d43de84a50b221b4c10c844103e1021e09b80fb00c2000408a80db03ce00942868013187601042738fab01a24bd47b090f3010e0f9421e8d1308b625f208ac025001614340098bf900c2045409a4137804a002c286800103e604360a2810c82630094005850d002604ec0008c370992346207dc0250a1a004c00080fb01b6060a07dc02500161434009800117f23f8c6354025804a04c407d864322b504c601280fb0c860004286814509de057c01280fb0a1a00040a2864309de04ec2cc8130823b069c09b40fb823a000428680fb01b60514012895325910476000850d01f6036c0a28025027633045978b3300c233fc86d854b006a0094030819d0b3e024c277800100e2047481790170cb61c4438b84bf0f7a0a346b687a50b22121c24292230daa19dc3f041319ede0f7a07dc02502620acc07d413181f6009427780010a1a04c40a282010c86057e2cc83be8263000415386010b3216d41b040fb80023c6c012809309de002c09d8071159e2b2c62d8599006e07fc627819d205e405c0308ead023a1c4438b8c750d7a190c3de8d6d00ca319491182cd0cee4884257854b0a7a0a342c884bf090e1b543d5402581f6009408ac00100ca0cfc28681450229009600080fb02620f24277850d00020514012864322d61ecc3c98e0b0b1204ec005806118ea139c0cc81dc8263000407d8fe30082002c10b897881f7057c27781310c8603ec2cc8515220a1b4c0b393670002166409d8065067e03ec03d90db0aae14543d887bd0f721da42a985e7009a129478d821905de399460c846d0425059e000815f00ca0cfc27781310c8603ec86d85570a9614340a2804d040a44d40bd87b303761e4c7178311054207c207dc50d00020514005813b17e603ec5f6415f800204c42868145004a018409d8c330b12132a098c00102ce04c406d813b1846436c2ab804d03ae14344a98c0b00ca0cfc2778199215a0cf43e485b50f7a129418881f082630004005813b17e62fc415381310b32057c5f64167800208240b342139cb230aa104c0db0a5d080600580010a1a051462541f38a1a00040a28013079230520c1c3c91851059e272800b80023c6c0054063a24e3a7c03182330123104c04e825e804f16d494f400b830620440c18027033a167c0b3800b01221434009813b1a0633bc77b87110e2e07146a2874b07d1060e01381e7030607cc0008065067e04520f9c50d0026009c030800b02ce341c058850b16f2060c273804d05b23c0c20082551a2615c41208cae8307060c0b3800b004e13c4286801304d230a20c1c00b004e01840f3850d002604ec61b8d1916de04520b3c00b0122009c18e81670306191c3fc87c309e242243888d4503821ef403081c5157e0b7429d85508307059c013850d0026002c030813b1a3233bc01b82cd0305059e0008fe30016009c2868013027630dc2ce82a702bf1344300400b8122009c0058481074d045627380010082019402682d91f42107478182550b9617042a98f93096617d48f181b307b6045415b8149889a4ac2005c091004e01840008071038a0e9c005848522a6322c25f87a30f7e15440a48ae48123009c282802702be02440b384f101f5059e28680130276340c2cf850d002604ec0008c37226a059c02081c50f7632ac3a6820d2276343a0eec3590a8216d4112858682bf057c9b4802682bf00047f1802709e21434009813b012230dc677803702390246109802782be07fc013809110221434009813b19aa190c660409182be07fc0f9802500020a9c2ff85ef0c0217042da8065067e0264026850d00260b340ee91e31e8a00640488f6505720d1479582190dd64574367853921c22bd20f9c15f03fe009c100803700020094032804d0a1a004c09d8afd054e0b340f981dd0346267c32d85390d7a18047a291e32442172c2e0801922ba0e9433482b908ee0f5c1e242018a1a004c09d8001196e32f432189e1196507ce11b820883bb11a417f834e804f009c0afc1ff03ba057c2cc850d002604ec66a84e703e600020afc00103ba3f8c286815f03fe190c4a980011fc604ec66084e703e701041da41dd8a1a04ec0af800103fe004c6078c150c86302c15386010b6a166408c833d181a05fc171820082bf07fc0f9827302be00040208fa102fe15a20afc0010082025428680130276335465b8afb15ee330417a91351f3e1ecc3dc87b1015a1d443b48d45041a358c69a8cc903ba0024005805500ae073c7d0828902be05fc3ba82df065626d429e8c8c84e707fc0f980b10a1a004c09d8c0f01fe12b42a0815321c20b7a0f9c1ff009a04ec0008fe3152e303c2cc82a70ca2180405685b50b96170408c833d1eb207cc606426983320e1a12dd28d20b9085e00080d10a9d084e2788342841317bc17e8280840b04ec00084f5181d07be2a081ee8023004462d41ff800214340a2417b894644d209dcf3d000104ce14d8fdb0d920f6205ac25d07ae0fdc11b8d3d0855) (ReplayFast.packedGroup 6 0x3bec0dd807f01021c5c6b687190f06168c20c8e9f237e399c99d84d7031e0c6466f817d131205e479583b882fb0dbc10882151d9a11bc0be83c71e561524203418f89fa3514745879d1df6014404a8483238a074431584ab0a96162c2c089fb0a7208442b340a98b9a411469f807301520aea0b6c09f002903de08490c71c561be202ec147220d009e9b98332802b05b45bb816d0b4e03dc00a823f004e05b40d0803508323c541ad8a8b17ae2f34161933b06de2d6c5f487190e221c540c787570f0635143968d4b17ba0bcc0e6805d02de11b4002423f88322f7a00ac02701ee00d400a823f17b6020478a8dc3178a1c7c1608f80847f13f4013816d09be079c01a81a1047e0b0c17a80a10e321c443b48d451b8634d46ae8a7b14ee015c02a8f1517920ff414481cf1f1508fe27e802702da137c04a90b317a6168c78a848317862d6c1fe8711028e35143ce8d4b17ba3f5c31584ab0a96162c8de8566802b05b400a802781ee05b4013841917ca169c5e8933b047d03de0b685a701ee0bbc013825d083202c40a981a3214e2eb207bc02704ba10645f2816d041603dc0d18bad07962f4207bc0f7255109760b683c502da106478a85a704ba02c405a42af8346464212ec69707220e84155899a816b2bc416b854504a602d42338fe7055e08e422340b585ae151c364825d016a08dc22f837e8753138c24e84db093505b60a2816d004e0b7c13ac2d71e15094e16b84e3056a0fdc13a416d828a009c16f8f15022e0684013814505be138c009829f006a05ec1b782c502da11c45ad87190e221c543ab8d450e5a358c004800704a62e9c094416d828a009c79c82de804f068c2a0802702b70b342bc4027894e02640138471077a150482e8b250e2e16d46b684df1ddd009e0d1815b083202c416982331f360ea417a84fd20ba1c446a28d5d000e417438a872d006a150459280270251056e1d482f5094e13f401a816d02f63bdc38887151a8a1cb46ae80071e3e045c1d8815a82db168c25383a905ea13f401a8f49098a05b48698bc90e221c546a2872d1aba001c78f81a302b62f6a262c2c11792068c5258dc2875310641d48145053d0ea683387171ada2c942da84df034615047774151800e01540928129075205420bac507243205d496844c381b60a7c101821289830d0c10183e680ef0bb403b44bf83ae0b741458053049d12f629c816e89670ccc12682ef0cdd10b6199861f06750d5e14582c122f2187c199419389f6064c1ab412382f60dbc0848eff0812048c0dd842c896306b487a44ad86ca0c9a254d08902c9129e5bb8144894b156c246915e894312e427b80331d5626bc51787210b6a0a0c3d084a10bf5106620c85a10025128e23781788943176c579448f81621c72245c1e70e39121e5bb8c0a86e7166c1b9448589c23a1211ec2c1047a093a00ad1bb002a0f1427f91c71e91012e058804a88eb3c5c10c4471828a07c2236c5390b6a445a234cf751935118e143828c831f063c51f440f85ca411a1fac40f07e90eae27d83ab17d1118629c8e70830f061c0ce8c06882f07148da8747227502468938e9f04660244096437386e6086219fc2d715e201948ed833f16f614c420b4447964e46121b6c96906da258a21ec4fd038a122c8c04113830e0674192404b80961764089443785ea0a1c69044319eb248ca1a7c2cd069d10ae1718558885307cc0588461158e09021fdc14505bd0e8e3288240847f2f845ec80351b860b0c11f412d85a6449c74f82331f36111c09643779c120a0218fc5cf06ed017618f805c829f0b5c0a74069874601a2107c1a5041d05be162816e85130afc14442cf87f60b3a212c2371f21108e2e09186883715c48804419a60a004a135cd4900250176135805c841f00f410741439f4a050a0b7c03502dd105e20c920c8823150420b42f1a1c20bc21e8cfcf07a1102e1d88a35022d0ff61628b5b0e321c543ab872d02af055c5d383e988c60f8e01b856a847f08fc38f43df8a02004a1ecc45b057e0cca1b6cd3d08820db21ebc03100a20a2c7b943c58b9a445a1dfcd1f0037449c1ed801a876f0a2c0b343b5854e03d498691dc800300044f243b180021ffa1d3c00125710e96000921e872f00045be438b800229fa1c3c00115010e160008a8486d7000457541178002045a1b0c00115610d560008aae86a3000461e434580022aca1a1c00119b50ce60008b02866b0004590432b80022c1a194c00117210c9e0008c12864b0004602432380022dfa18bc00116110c0e0008ad885ff000426042fd8002340217dc0011a110b860008b4285bf00045f142dd8002345a159c00119a50aa60008c76854b00045b342a18002346a14fc00117d50a360008cc485030004654427b80023112139c001196109a60008c92848300045d84225800232b210cc0011939085e0008d1c842700045f34209800233c2102c001187108060008d0483ff00045b941f380022efa0f8c00117a907760008a8283af00046764183800233820bdc0011795059e0008cba82bf000460e413b800233d209bc001186904d60008c268263000455a4115800231fa086c00118a503ee0008c5e814f000456a4087800231ea030c001174501360008bf6804b0004634400b800205146624001809a021c947802502761434009804d010e018468c800b0002)) (q (ReplayFast.packedGroup 6 0x16d45ba40e7883200541a8804704fa09cc2738fa305d608340bf81a9022e0d0c1b281c50b360a7c0738f1505f60a8471883950e9109f65108419002a0d4470b8419027600ec0c681090fde1d046a1872d0f9209f41508541103604a41a1836f039909f620c8109031a04ec3f78d430f921d04396801506a209f4532829e84fb00ec843853913de04a41a1836f0a22045a12ec4b9092d090e797828080c70b646ab80411fc6018a11ec2810a82297c15185cf06d2393c7ee81268443045c0db836f1ca2088210ac047025906f61b1919b23f6183a0bcc1c5198d059626f804304660b4c09685551c2a105472e4143878e3cac3788e5f0dd102a616682b7084a0f6c88585a1267601fe744834d1ce90196014827d0635006e26f8f02802b006c99d801500fe0194054841919b102a600a807f00ca02a407b801b02a20f1207bc41919a902a67a980a880cb01fc032801b09fa02a40288015006a02c40d190671f621c446a28e8b05de03dc0a141518a720a5435e82ae82873dac9818f3905923d9465b85b5075a0f541158753199103de9878b2480cb02a4038806481eb137c18f40a980fe02a400a8bbd01ea005402c8483003600d404a90670e221c546a28d431a960bbc74f8f6526062ed411585b501ee1d4c0569347177103d600a8419178210345db40a9803602a420c8015013202c402582a70c0102a607a85b500fe106405485cd002a2c948338cd51d96330207ac5b500fe005407a8b2519a103d600a807f20ce1c5439687111a8a068c00d8e710a72106466c8035016236fc056808d1986358c0038f1502a604a465c836f199501fe0bc807e8153006c046c0f5221501fe20c928f00364dfc68c8abf08c20eaa032c01b002a0264247404ba216180407c85f70532020c04285f30b62441a00dc06502ca0b0400d808d002a0264058831d01fe01fc0258419006a050c0f982b302a21c6438887150eae35143968d63015200240038153074e045c1f289b506de381c4bf414380ca02340b282c1006a06540a180a082cb006c0468065002a059c6f081438e2235148c0401b802a0194025801b0e3e1c4c0a1815182ca0aca0a1cfb7003708cc032808d00fe358c6e1804f0152050c1f6821303fe010c00d8028828702a4046806500fe00548c08317160a0efc0f940a9811a019469a8015020d023620c80150686012c94782a080cb01fc025841900ca0a7c15089e105f5019600a8065051a023400a805900fe012c1598f3f05fe1ea439d90671f2e00d40d1854102a10236046807f002a07cc153804b056613f40d1905d0e2235146ae82ef25a9027e0a38142811b00541d3804b0566045c03f81f301320b3478d8167058a045c0b3836f037215044e688df139d0196947898300960bf404f804b0152075c03f82df054a065427e803500ca0714166842522861c7c05b8fad05de00247b282c90032378438c87110eae36fc140820b07b6045c7a282c506de3f4404640a99e264514666409fa6fe0b7203fc07f013e1c446a2801501523ffc14640a980a2027c3888d45083200546b180a8813f01fc00a8dff1bc2118a03fc07f009600542ae82b280ff0b340d185410af1012e0258015013e01fc0bcc03509fa40bc3888d450f7a166c0e2902d0c5a333204fcf3d03e501fe0258419002a0d0c14f8045215e401a025c419002a00d40288f39009605e40ca814b00fe04ec17d828b047901fe00a8f3902f2052c02584e3083202c404f8183037a08640a9807e82f310641a1828d09fa10da025cf390832012a0bbc14b09c63c5409d83fd2612045a0adc365053d02a67ff834280ff0ff408b4015802a02a410a8117261201fa00ac0a900fe05e400a8051048605dc0ad4243802a05e411d80a9042a045c03f841900a202c47df81a30486358c160919284870b8405a4215842a05e400a80511ac6351c25a421580fe02a40e88b5b0e321c543ab872d04233efc2e685390c020a0c0b741d19e72056e78a818280ff05e427e80a9002a068c8338efb0e321c440dd87831a8a350c7698e8b05de056c17e8f131eca0b3416481d704560f1c863828100fe045c162836f23661d4a0adc01502f213f483387111a8a3a2c1778ed313061c5c6b681a31df606ec05484190a8235042c290ad0d7a165c0ad821905c205f429a41cd9e3e045a0bcc0a90832419c38a872d0e321d5c00a80b1039a05e415041cd86463efc78a8f390a7202d409d82fb022e0a2c0b741798152106400a90670e2a068c38b8d6d0e5a1c446a2839706b6014404a84810a822c947b88daf0b0a0bbc35285ad0cea3a7c3b8813b0f0e042c121416d8516375a054c5a3002a411427480a9228a3a2a054c2ef002a419c38c87830b46411427481a31df606ec7a484df02f205b420c831f039a350464a8caf01523d2c90685cd195502a616b82bd09be0c7c7a48c95195e32947a5836f015232aa0e6c1a30b46411426b8f491cce063e23f8f2b031e128c28b418f842a4a6a0bec6530cba0f741cc41798b4e00540bc841909f6419c3888d451d160bbc0d18efb0376350464f85a300fe419c04084fb0e22351474582ef0e2a1e5438c87830346106474f933b19c6341c16d836f0152340c25c8f0682f305e400a85a720ce1c5c6b687111a86068c2d1910b031e4cec23441798b4e005427e90670e22351474582ef0346) (q (ReplayFast.packedGroup 6 0x4cec0414085809e0004058859726760274041d10b0c0203e42fb80850532020c916813e813b166c00a800109be3c0c6068051009e302c17a8a971526165c05885b5013a033c2e68c0f01ce03c635e84b681cf1bcc29a8e5b02f9033e05881df020e229c0da89b8813b16d400a859b0162000402780f518124cec608805118160bd460682bf013a077c08380ad114e06d405c9183136e1c7c00780030c120ab43a889c504e226ea04ec0150b3602c4000804f01ea30246058c0d057e4cec2cb809d253a0ab4067831b071a11f48fd81b905e1033e220844f0ddd027600a8a97152602c436586090caa033c04e8019164e0c6c1c6847d0de1033e011846f02222c9c0f28a02813b019415c89a10472052418d406587b60ac40324051802a013c0288c15185200042cd81c5019e2e4c04e8bdd187613fc20b833f1861033e00a805106ca305204ec01500a230540e2859b009e30a400084df01621c7c391874b227630c416b8153030e321202ac0b507510146000801500a230dc0278f15094e2aec55c84df26760f142e68fe90a8a119c2fb8601091a17a41554051802a13ec0278c29094e2e4c00085a30066027402886bd00aa4cec61d84b90152307c14585bd1ac102a607a800080a3005400085a300a2307c2e780732089014600a804f1852129c5c980510002168c1458f49208a30ec03984b90b6a09da04ec051002a1f243e68d450e1235741778e9f183e35847a48c3a80ab15042bf404f802a106402780631726015461b80010b4e30540e284a1267630ea031c08d000101560278015083200042d38c1506ca2e4c6d683b4809f186400084df059a4c2c212804f0d9e015456d81b5114e08e499d85f30c3202c408381df138627043118621137219544e340558002186499d82cd084a02a422b910a809f169c000c01500aa013c0e5816306c2039c27e84190162000477f87430e46018c16690a11d460ca404e832701e2005a04ec16303ce166c0ef81b1264e18944e1401788f6169481280cf036e4bfc00b86cf232a0f02031c01500c604d2027c01500aa02740ad804f0e3e382c00a8055013a0c9c79e881b026d013e00a8055013a0c9c0e2832502620d8407384fd230204d47d680b7009e0bbc166842505923d941ed80191e8a27b20adc4ad0651027602a801502b602740af41698b4a4a9a04ec4191d3e027489b865500ad027674f84190162116404e835c82b7015400a80e702d20bd40ad813482d3015400a832501ce056c00a8419016204d425380fd02a60ca408b8ed305160f5c15f8725028e1da419984530b4a3a240ea822682b71064184405788f64a6a02ac05509b2056c08380e709fa015c0568eff0e861c8c0b48eab03e505a67f1805480af01547f183650b36056c0cc810700aa0c7407384fd074a09040ee838b07460b2c3a18d43264e05a46ee87230e8e1b5c0d9901f038207ec1f0842900ae0ebc651416986ca0b7a0adce09022e056c0b48184839f08cc106418580aa067c7f1836500aa0b2c16f859b09ce321a0b4cf3900a9056e0ad8f2f0565056e7048117034a015403ec54109ce01f41a9858480fb1f343ca837b06b1018e17a8ed31a6a3e3c1208145020d015602a8063030605a4146836503e201040e282e11306139c0ad811701ce13f416c8fa1036601f47d680b7000e0bbc0e182b705fa0f7414d407d8b36069417089830e3e1c8c1ca87d905fa16540f4829b0da63fbc0c2406380aa05a4146836503e21064058806280ab05a40ad8117083202c402a821501ce0d9c0b3405581ce0bd40b4815b022e106405882bf00aa040403e845b05b20db203ec055057e039c0f98ed305161c7c03e87511e5e083c159405581ce0bd4038826306720cac0d2836f007609f414e874f0a4a35143b38d631a6a0a24003805700aa073c76d429d80760dbc0d282bf1e5e0acc2a0820f02520a0c0078d9b0c0109f601d836f057e039c39887290eae35146b18009049a47d44da4263857e039c13e87310e521d5c6a28d630012098a13ec03b06de116c0cf8041057e039c17a827d0e9e1d542928d450e961e043b38d6308123964199804f000e04a42bb867e84fb0afc13e800f04c509f601d836f08b6067c15f84e701ce04a413180091ac61c7c3bf84090aee10e2131c41f136905a6073826305ea05140ad811702d201440d290a5048206a47d1817b02d73e8c27382d90ba643b20b4c26302b6045c16c81690762039c6b1871f09ce05ac1ca824282d705ac073416983523e8c13184e7028a056c08b841901620b647d0816900320cdc593831b071a0de40738d630e3e0694876839503ad098e0a2815b022e039c27e80b108e2069402884e708ea06a41ff8d5d0e3e0b640b4839505f9056e073815b05ea098c7048f1f0975098e70481e701ce056c0838d350e3e382c39f81e7020e10640588ee106d60d9440d83a505023c5405a908684bf104c22e415b9c12056c0f8821900160b841b990a105fa0bbc129415b82b606bc1b2828c82b701c4058911d1e3e0402073c419002a0d4413e82731c121064073813b002a0d4408b815b068609f413981a91c3e0bec552829f0516069416c8259857e14220adc41901ce04ec00a8351038a166c0cf815b05f6116c15f913b0e921d1c3bf8d4504b233320adc419002a0d447f1815a841b0a7412f826306d2) (ReplayFast.packedGroup 6 0x1c6438887170e361e0c6b6805b0a86488c2c080d503e5016e009829f23820ca410981f11e2a05ec16081a30a7e1c643ab87110126120c302871b0a52471430187170e961c54396876909c607741c5864f0fc21df4074815700f207cc2cd849300b6116c0a6842d03fa0a1437b4079800207c48e0832903460e14030838700260a7c78a817b0a7e1c643ab84e30e2a1cb4160803504261c4404984830c0a1c6c29491c50c06055c0a380cf0e2e35b43c181d301aa16941138581221e114c29c84d7231e01e424e40e982c6045c1e782d707aa259a067c32903e20b040b181dd07160dbc1b881170c9e0b5c1ea877d079e259a063cf2f0002031c0098061070a0e1c19481030346419c0e987190e221c5c38d87831ada033c2cb80d50a0e436c717807b0aae09fc7df8def0a723adc2c2857306221af467c40d58002068c04981f102c6004c14f81dd071601841098483238a14a430286031e2a46c40bd811705b60dbc06a81f70b0903562bb8543080e102422a83d0819f0ecc19440c78002138c009838500c20e1c06a80df09860ca40f985070b36425c1738e2c81730004084806101aa037c19481f3006a43f205bc001065201846948e3503a60a7c0f9906709f2405205ac0011a1a0182059c00104f602cc05a4063805e018a05ac00104f606640f38561048200bc0a581250e5a1f3440d8242816706644f787c91a86379c1b582190f9a1c240f38003000e15841d2814b00ea02ec145826881630b7c39e8280815300042a082a8813f000479e8c4e80ff0e6c1cf807e812b0584878838d1ce902160cb836f13aa029451240658ba62842010cf7f268226fa00ac0ff094e03f2000c001002a40ec010406382960492010c06309fa00840e28065016e1c8c3ec859b0b2a1b4c3a5871f1c1602140008095033e006c04040958b42166c0fd845308421bba032c08501e6000400a806501d200842cd84e105de033c040819f012a29ac16c933b066e0adc859861504720f1c3598fad22a61af436581930cd21c7c2a58ba90836382c0634085800216840318021038a34d4391874b002a166c0f380b1010a0b5470481df140a027c0cc81fa813f0cbc5074085800216840318021038a0bd42cd81e7002a02c40428a091cb6290c16c8a45065e287a042c0010b4200842cd806309fa071469a87230fb21654369843d0a9610640f380150162021416c81ab140a0cbc1968a0d06822802042c44d16a60c6a031c09f010a106400080150042018c04a8bd70152340c8288d07228e0af42cd81e702f21d1440d8c9f0fa21f243e684b10eae351439680810172083c1778e1719c502a687a817f228e0af40749087209614e42da89ef0fa21f243ab8d431bce327c7048d8301024abc671409f8002005420c809501de027c6ad80b480c700841b280a90832005400080b301de018c05aced517c902ce0548283010a106400080151a062f5c84380e9011e158c29140a98506021420c835b0042079c00a8001012a027c5a48bd701d2414487a808f1a0e05e40bf81470b36206c3e487cd0fa6351402d874d01720a440fc409f8042066400a800101de138428f859b067a16d45614085810a02561b28020810b0054000808523ae006c11f4085802a00048eb8021033e1064000933b01662fa2041c28b07b101be0488fa280cb442c0004021802a008488c800080b302d424e40218042000400a8f2f00ca016420c84e1221603bc660806f05b23c0c2da861501e20202037c5a11d36180479291cf05da0d1c7444021810600040108059002a138416c8b2b083a18542e585c1010a1c7c3c9806e810b0bd4000801509c2352c7698a6308622ef2037c5b5002a00047978059267601bc1ac8bba8107008417a84ba80df17042da801500023cbc032802100de32dc1eb85a10d8a027a037c06500420004019825d027214e465c9107028e0f5a036c4e109fe01bc257855307e9019600a82d104660ad40368233000200542708e0d05a2011c881841901620ae40b8806480db000400a84e11c1a440c0588419036608cc168825f16d5008620c806d01ee000400a84e105b2483430a85b50d7a12dc8cb8021199d01b6797801480b300548eb8000809716d40254051871e0e6c036822c802b106400a404fa08a173c79240158002006c04181e700a213f40278001002a0254243808517120164054811101ce308a088d33b0972423c083c7070f3e3c240a38118812b020c028804f0002137c083831f002a129c99d90cd0902168c17a84fd012a3a6c88584d71ac61c7c39084cd0f4204445c781190436081c0c4929b254a3cac23f4119894e3b34883854b0a5612ac252930082230054253933b219a358c39087a10e121c7c3c984fd09be00cc0888c1b037a2bcc25c8f090c36047c24a4111894e0f5c0a38ecd220e14ac2ad84a5073e39d2083c083009e014400084df2676041c18f8015094e2e3476987250ed2168c17a8a1d18320a2c1eb8333028e114c7668173220d041e027800101cf3c5499d84a70b9a18041e2809d8bee151413c848d0555021699d8c248107013c067809d01060214000801501ce02042d080f5033e305c04081b91efe4d4a073c051019e027404185b5010a00541b385cd012e30aa067c01b00010276000801b002a020c2da8085181a173408c8c0e8107000402780b10b42)))) (q (q (ReplayFast.packedGroup 6 0xbf40ce8010810705e404180510565020e14981788023004415e82c10586075c1f581168023079c04c8037063a040c16f817914ae1c6438887150ed21e743848013054206d400881d703760b5c08b808308b60bbc19d90550c46189c16e84bf00a60fba0ddc31d1c0a256415583c3029624ca008cf1300220cca0dac03705be0a2c0eb80110b9e295c38c878307e23ddc08b86bd1b961012008c5cf08b60ba408b4001800200420d8c001064106ae000843483370004983419380022b220c4c00117d9061e0008ba4830b0004181417d80022e6a0bdc001158905e600082a882ef000463941758002310a0b9c001188d05c6000827a82c300045fa415d80022e820adc001173905660008c5a82af00045cc415580022b020a7c001172d05360008c4a82930004627414180022e0209fc00117e104e60008bf28253000463541258002315208ac0010229048e0008c6e823f0004636411180023132086c001021903fe0008c7881f700045cf40f780023192078c00118cd03a60008c7481ab000462840d3800203ea067c00117dd02f60008c60816f000462440b580023172053c0011579021e00080a680c30004043404d8002018201cc001009900960008024806f02d401c8037028a06e201bc039016a05140d8800b007205fc05a8f3d016e02f400a8145054a033c0eb83d50a7e1c5c6b687190eae0b0401b82a5002a0514159839300be0b5c702837505723d14115801925421af406985b507a60942069c3d505ae0ae400c801500be48142448088819f0b3c0d840bd816e00e40bf80b5028a02f412d837d02cd02f60058039016a02dc1608145036202f406782d70a8225b2067c01505ae480c24440bda15602de01c80b51e7a04dc020c01505ae0dd47028131028a0c9c1b0805f03623d141ea82b9003208e42cd8097011216d424483bb1eb100e602080b51e7a00e409b8145064e0b5c098836121f6053c2da81ef0649010605a8039028a0c9c79e81370016045c0cb845b0a82279c78d815f06de09144eb4039817a08ec0058041022e0b0c05b8039074e028438a87950e5a1c643ab8b4506de083c2a083590252275c2dc85b702164d044fa89f30d7e1a34320911e818f030449f40bd8016010408b82c3016e00e40a283a701421c5c6b68f1b1036059a05bcf3d016e02e678d81d6816f051402083a70016045c1618f3d056600d405087170e961c5439687190f061d5c3b4845b04760dbc2048403078e1b042598283050a18042da8f7f07d205044ee8577061e38c2020cf3d016e002c00a8145056606540208281054a0b3c0eb82c105ae082c2e480bd127d02de0d180410016005416b80b70416172405e8b46816f051425487150e5a3cf42a089cf058209a4021823c8083002c05a814502c6010405b80b9050e0b5c4d340b989521c4438a87171a861cb46b68410816f3cf40848035028a43f4159400b802a036c05a81351e7a0bf4947800a816b0f2400a40598b360c9a020c11303460c9a00ac001016a05140868059022e0104026819b004a0b0c00a91e500020b4c07d8001016a05140208059022e009402682c3021a45fc38a872d0e321d5c79e811d0551010600080a7060602d40a284e705b201047d0810d0026024407d80b7055200ec0bf80a900b502de14d86c50c29016600082f90b6a01641548013016a0514086815303de09ea02cc001002602d4181804509c63c5402c40b580020c0c0538fe3009a02d402284e303d23c542da849d01f614e40f181170536138c21540b5854e49ec00082a91fc62c9402640038712000c01b8fcd04d1014606d80171a1a079c74982cd0296066405b8051269a045c0dc80b5040a08241b782c5268902d60288301265248641ed8237063a260c91592d10866076c6918477069d014668681e7016e4ca411b9219063a260c05a80b90a0e4b44224805103c102e61028807044902de00980db002e079c1018ff9054205dc1a840b58026079c0dd92d1037e09cc101822480f33a4c78a82fc802f000400b82df002601e405a8061065202dc74e81f10a0e0e141c390db0aae02e40638e2f045e06ec4018240818f1694188830d1bde3a2205cc0010b4a004c1c28061070e0af416082c31c0a05ec08b91270d9e3cac2af40b7816e07c40e682130346024c16f854100260a7c24081dd07160b0c6f58b130e321c4438a87170e3616d43ab8fd70e5a35b429486010b0a0a0c0b78158816f00041498060816b0ca42a091eb03e501e6000838500c202ec000801705be00f42a0806100f2000400b82df02f602d40f882d909ce1504030816302123f7c0f980d31b8e29b408b80210616197c1b782bf1dea28a203cc2411c1e38240f984eb00b7166c21d40179e5e000403c801703e2016c1208109031a004c1c28061070e0ca4081803520ce169438c87110e2a3c543c18d430e5a05ec7a68eb9058206ec1e380b71e3e045c0db836f0246088c0f686bd0aee11ac1c089e2816f051c0aa815d07c63994129811680f3000400b81f100b60904084818d070a01841c391c1065200d478a817b058214fc4018715037606fc39681f30b4a088416b837508e6381488640178002016c1208061079a02e40098387059a1fcc00b84c280b700040098061018e016c0ba831503a6130a02dc0c7238202dc0f891c10652068c78a817b0a7e) (ReplayFast.packedGroup 6 0xe446b586f10a32100202dc0651c12018c595803d008e013416c803109c20444053920d0b96170418f8f7f0862016c05b80d506de12e451340658062006c16c803109c2018c56d8019036602ba031d1190061016e08882bf016d00f616c8039006200f488c814e807b0b6401c806302b6011c01e81970a82016a031c2d9007200c46d1814f07c2011c16c8039017206aa023c2d90072011c79780fa808f011c02682d9006244647978149241a16d400d81590516047c00082bf03820012023c2d90c32011c037404d85b200e40be803122323cbc07b804d01e212e4806814c809b0b64018920d0b82172c27086150c3205ec079843100d900c603b803105b2005408084e71af6018a018c0770c3200c40698049808e3e8c175809080630b6403b8025002a0134145823b006205c40d48e09022e069412c403180ee0054012804d051600c430c8065022e15f40d78019009205e4054818d0212155415c89c9078e261c863824b1e61019603b8015004a013414580310476139c30c83e1057e0dbc797806501523e6c0f6822b020901de27382e500ee03ac1c1904280ef0b942738f0b00c7001c086403b80760a2c0a58cfb00c5012e8eb80148073451c00a400d807203d401c80770312003402580e7027101de047800d091600e2006c00d00ee0622006c08f0072012c09c800d03ce020c2d0910b00fe025488391e90ad9023e0258f3d0271020e01c804b166204e2025c0830312012c0068161011e3fe40a0408f811a00e2041c04b00ef169c01c404b801a0584025813f019e00e45bb82c70281012e20c80390312166c006804b012d003699d80388007002408b8017002a01dc0018017006e14e48f540038006005c00a8009022e079c0988361001a009c02f81331fb6094c16b8e05089e0304998400d86c2005c00a81310006002408b81e70922082c1ea82d71c0a0c4415c8f45257a001c26984888007000c1928017006e14e454d40038226003400b80370a7227bc0f387c90fa6350c38d8002801b005c78a800c8013002400b4041a45607fa006c2330086005402f8083006d002600a8009001a010c02f8037008208cc041c2d3016101061328014801b00dc29c801501b6060c00680d102be0b0c249400d802a036c0c1845b03320f840f3800d0372057c4a2828f002a036c2218e13068e023a006c1e700823cbc0134009802e005400680d103ce3cf40048026801b005c00681e700823cf4041404183ce1244007c4e7000d00360f3819f002a017c01b823b07c2166c0dc836f0012020c0228bff03d6158c4ec400980760dbc2cd801501b6067c004833d1036070c2da87d1001e38f4300400987c20b6c15f8134800f009c0598007015200248f580388013005400b814b0332382408b800901a6011c16880ab039e0402004c015002e052c0cc836f00122dd497c8024800f001c0598027090201041e48017033215040a5859b10360cf43e487cd0b6a1cb48d78063024e00340858fd7224219f4704811706de0cd48924041804e4a3c01380070322166c27c881b201a1f243de8041002e040c25c91630409010601380b30322206c3e9874d0332166c19e85b5026a010408b845b02c644ea0ddc2bf041d058e08b881b0fa21e0c0cc859b067a16d41a2835502c6071c30982bd05a6057c1b781c30b7216dc228840302161a9c1e84041806e0b5c1ea80410c2e14b42134191804e06642cd92f90679001e0138007002606420dac1b52061064610b8ff9022a005c94783c906a1001e0138541002604540038017087e47ac1a840078a8200f40cc814b0b3627bc19e87cd0fa616d4384872d0e36018c0939031000e0da41a8807505060924130813a8167009c0c885410166166c84b8324816705c468680b2836b1c5c6b692228323009c05cc59b062502c62328028804f020c0eb81bd03760acc05c808303ae009c29c81910586045c88a80b0832305e474982fc817302e4041c1790322036c1598083004e14e49a680b08323020c01385390566064409b8e09016201dc0bc419185fa0acc01385390582124a041c17903220bf406d82df022e009c29c82b3010604dc1628266810705e40418191822e0afc15980270a7206440a381b5026e06ee013853909260aca0dac1790a72002480182de8323045c00482df06de065c01d81270e5e1c5c0bc82bf01420f2409b400986de065c01d82bf0516052c0e08127049a1cbc004870b00e9009e1598037004e0b7c09b802f029606d408b819105fa06ec0df81d705160dbc0e0824d0012003c03a872b265d07060a587550eae1cbc386932f000e093a0dfc027037b04dc15280bb02f106ee17e82a502f20afc05d81d6836b0acc013813706ee00dc16f81a18b3614ca0c8c179004e343409b4143804e04da041cd0d05f9009e04182fd006e0b7c0168179002606d41598191050246c408b82c30342028438c8783004e0a2c0eb85a50286449a013c08305fa05e40da82b3050246c408b82c3006e0b7c01680a10e2a1c2438c87690b4a009c16e80531cf5009e2d28179050246c408b82c303a6004c0138e2e832306d4159801301060bf401b82df005a064404d87190ed21d5c0dd8117058616940de83c7224e075c1458027057608ac92a402782f20bbc1888026837b064401b82df005a25ac04d41bb836a3c7c15941b58106)) (q (ReplayFast.packedGroup 6 0x3d7407b40318042137c01685a700623c9430a85b50d7a15fc3e687d30f2a1c6c24c9031029100c615e82e303364252014c021001a003c2e683c50a7200a40398f250d7a0af4118857e8053173426f851f237e03e430083491e1500862cb80092089005e00b80230019005e00b8129001e00b408a84df0b4e04940ca859b0095005e04c831d022a137c38e85a3063a00843f8400f802e003c00180258052005c00780031ed6009400b800f000601540ab4017802e3cec01280f502ad009600b8029004a169c007402580aa014c0188029007e137c2cd802500b706740254055a5b600a2029cf390051013e2ba8380809b3fa42a640299d3616840108028806700cc83b8ede80972c3c985403789ba4e02018c0fb05be137c9c0402989be28ec291802301f100960118140801f07cc26f9381029d00262cb8009001e169c010c5030046003427f8021003603d4091831909fe140c05a8023001a2d6c38a872d0e321d5c5bb815d01e20a2c073820f01d1008628184ff09d200842818b770046003426780e701f6150459282af0b6a3ad2010c023001a00840738f5301ed0086011800d1e3e0084012804f1cd20af41418d96804b014c0d88f41020d00860738f1f00460034029802d023e069c07a809b02b20a2c38887150f3a1c2470c8118801f002427f85030b2e166c06a800f00460034010814f029a0a1c04f90d31e361c6438a80b70eae1cb400d811d02210086011807101f2148a007c023001a02340a78f391ea60522004c00f0012141c0128007005200844a940298b360f9a010c02500b2003c004850707be133c2cb859b050e008416982331d3e449c78a80c501863cac0138a03046a00a40218f53002d008614381670042005c01b85391e7a009c7818117034e2d6c58987170b6a3de2010c167050e37fc0248f4b0e321c540138f03004100960078009004a001c02580310269012e267800702620d841698e9f1c0a030418880c5018640ac708806904a900c60048507000e08140af8009000e003c0a28507008e04dc0a2801709720a2c78f8117057e3c1c3cc87970eae1cbc1074025801e05140048507004a00c416e8f15008d00c628384cf028a005c1008f1f063e045c18c820916b60a2c38c87150eae1cb41074025801e00240128030808f3efc2e6809d0c0100c60a280170a0e13a401881831e3e020416d81a716b61c6438887150eae1e74396804704220bf2023c12b1f0a365c94c8af28063051400b8f5300f100960a2801707be0094018813b1e2a3d4c15040319e960a2c77b82a10e321c543ab872d1e3e3efc25e8116804b3c7c0a28017012600242cb8117058637fc38891c5004a045c1618dff0e2a1c2438c8769034e014c04c81b7008e00c416980c71d3d011e016828b06ae01d42298147044602fc11440258126051400b82c31bfe1c448e287150e121c643b48053005a0024267859703a6009418f8031051639141ab40319ea6075c0a88fbe804b135c00481d3034e141c1ef85970182063a010c1171f7e1d5c39684bc801f002428383df0526166c260400987be133c2cb850b0b3604341848015002e008c006802d010e061401281a30136002438c871502f21d5c3968f1501a60b04145800f022e0dbc072816e801f3c5402a40098902005400b8031005a024c04d87190e221da47eb8023002a03f40128031063e034c1ab84531d124a940974007800e00e41f0802307920b6468683f30042003c023834b08b60024025818104d1012e22d800905160afc0f383e106de021408d8a10808f00240c1821900c607d2007c0230a3a00e41f080231a1a001c14680ad02ce062c0d9816a800f3cbc01c802309ce383c013804700961af4007828d062e15040d285850fa21f343ab872d079202ec00b80070376059a007cf2f0046383c007404b85b2095a003c00700930edc14640479a1a008a01cc4e7007229a408b40399da2008e01c8022807b16844ec4023804600c401e80bd2206012201ec04702fe00f41b480230096061c026812500b606b40b981091c46018e91e872880b708ec010803c809b008c88c8030808f008c0189119004600c420781291f4602f40258187024a011c0bb82ed0099011e7d1803d07c2008201ec023006200f407780ed025204940238177032e016c7d1816b0179016e011804702ee012c0c38031007a03b4092814b01de04a4052805b00c602f41b782bf136607245084063804600c401e80ef0146011c096405b85060a2c08780bc808f008c01e805b017a011c7d1405b85da008c018803d01da049407781290096061c023804d9bba03fc01dc1990a82206c3e687090e5a00ea023c0230096061c01880ed024a06b40d08172807b008c0258187006200f40bb82ed1b4644746bd8125035a03fc2a0873d02e500f6011803d0252008c018840f02fe3b5403e80fe807b008c6bf80bd06de012c0c3831d05160afc136804b26860b64508403980461214018c0130229008e018903b007a013402d803109c201947048b2b008e0b6490685cb0b820c7c7bf802300c60a2c01c82bf032610c47fc812280c705542188ff9016900e67048a11007205541b781928073382459584e10862284c25c80b506de048a011c2d90062138418f920d0b9601947048063165600e430c93431f36380c15b8023003247fc795826f015e) (q (ReplayFast.packedGroup 6 0x127c0158fbf0a7200240d1809b0e2e35b400d860e801300142e684e3093e00647df8545000e0d840988053009a108c00440058002001c00581370a82000c002805300b2052c0cc87cb13dd0016003800b026e1504098836100063c7c1d880050d7a00cc102804f00de154c10f4005800e004c00585a506c23ccc29a844508f2197c17b90e9002e0012005c0070026003483387171ada002c0a1853905ee169400d853480172c942da854120ce1c5c6b681a30026161496486bd0b2e14d42228661001500360138b250b6a15040d1905d0e2e35b4009928f0b0a4b2458286bd001d000e00980070006011c5828023034600a46f587150e2e1e546b6800d002a15041ac90ad003616d4007c5970a6a1114005c2f700150036271804a800b01b42f7801e800301ec003800d0002001422d81170d9e000c0f383f102be00ec010400d800201ec00181b5000201ec002800d0a7215047df8010801b0664000c00100fe0004006800e80371af436783b10b09003e00985a5008e114c0038f1f07623a249528f33007a1af403582050012012409b400d8002114c0098047005a026478f85a507623a2437992a5013600f435e806b0e2e00246b685850a7215040a140099e2a00d2000c0090002003413a8026801b0f8401c805300520c1c9494009803600060008051001201ec0d28007005200940dc893f05a6059c006836f0bbe24f2004c00f0012010c018802900a637ac38a872d0e321d5c0dc83b100a20114020802702ce00742a0820f066227c2007c009008600c401480531bd61c5439687190eae06e41d88051001e009c2a092930b6a00bc4e782d302ce3f4c107402f80a64a4c2da80d9003b014c6f587150e5a1c643ab805102ce237c107836f0662276a007c05309c63c54803849f02ce14e42da81e2801309ac02a8287003a0ec46f587171ada003c267800916ba16040138539008a1272007c2871bd61c5439687190eae02640dc8b05062e0ec401b8051007e019400780450082009c0b38b5d2526083c2cb85b5050600bc10e4055a216014e003832680a301ec08b404f8bce01b2025c045237101262a080328047000c193400f8046364c007402580e2018a007c025001d008e011800e808f129c0074045808a003a021c053001d0106021800e806300c4007403780a2003a01ac4a7008d00be9a0804e803f007c116402980920012012c0510111008e028808a803b01a4012401587f6009a005c56f0c020f0c2fb8565027a34e2000c0050016010400e90450b2e000401192c90069002e88580058002001c01b800b000a01cc79f4005800a015c02d898300de01b42ab85530bde179c03c40058002002c2a0800f000e0172000c005002a017c02b806100aa0004002801500be015c030805500ce00dc0d18077005e01d405087171ada138c02d89831e2a012c336800905ce46dc0d1802880eb001400a805f00ae018402a8067006e01d40e84061800a00540c6805f00ae001c27180370b9a07447df85390051017e00280150006001c1ce803680bb06d401b400580c2442c030802300be010402e8053001e40c438b8d6d0e96067491192a10a721684002407f8082442a03ec01d0fe101ee00e8e9a80f337bc10f8f3280930a1c193400d801a0122023c00d008d01de0068470800346c40004075801a0b6a039c00d025501be86d800080db01ec000406b9c5e0002034d1290001019e707800080cb032c0004063801a040a030c00d05f9017e0068c2280bb0034660405b801a0b8202bc00d05190156006821880a70374000405180be0002025c00d030501060708000807f0324000403d83b2000201bc00d026900d60068c0a80630344000402381ae000200fc507000100762818000802f01ac0004015806e0002006c0010526000400a800d062e0c744c18013052e130200ac00100a2003600080e30a0600341808d59019a007c033923105750036000831d001a260c00e801500260a5c0068013003a005a010c295004d0076000831d1306037c0e98057048e05a4795801c802f000402884c0802b00040208203085e0c8a006d2db0001001602e92a28003005426f8e850062005c01a8023001a068c002801516ee00840a490670e22350c6f38175002a00145bb81490b36008c0b2815303723dfc000803c806b008c00681a3006a001400a8b77004205242cd8ead0d7a005426f860e8043008c0068541004100c600a808d0009005e00a8b31002a137400b91b8804300540109096802f01140024015802a004c002c023000a00c400b81788063003478a84e30b9a3efc0698539034647ac08680299e3e183c182840a802f00140438185004600340078491002e166c08680a9164a3d4c15785b500c21af430085f70896048200bc02325920032002c4df0fe2008c014802109be0034007802d09fe00142d3801700b6052200bc02d1ea6016c06a4005801e005c011800d0052137c0028f250c2a173c01886cf036100c626f80050c2a1af40108a50800b00c427f8021057a37fc002835f00e5001638a87950e321d5c3b48711057a16d42e78a51057a00b4002825d016a05b40784005857a024c074815901ee47141458357000a0b5c1fc811e8063008426f8031007e0af46ff87171ada068c2c0403f805a3c9430a85b50b9e1af42bf87cd0fa61e5438d849902b2) (ReplayFast.packedGroup 1 0x1807d0001000e26f8001800200147df85390b9a138c00180070012079c0a581990016016475a878c8017000c004839d0009002600285cd09c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34537 : (runProg 6 (evenMask 217) (s34537,get4 s34537 0) p34537).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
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
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h8 h10 h38 h46 h47 h54 h74 h85 h100 h108 h116 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u45 := (R u47 (R u46 (R u37 Z2278 37) 46) 47)
  have u110 := (R u46 Z2329 46)
  have u111 := (R u47 Z2382 47)
  have u52 := (R u116 Z2647 116)
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u120 := (R u128 (R u118 (R u116 Z2896 116) 118) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s34537 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3835,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z805,Z5201,Z805,Z805⟩,⟨Z1519,Z6922,Z1519,Z1519⟩,(R (R (R u116 (R Z2699 u100 100) 116) u120 120) u124 124)⟩,⟨⟨Z175,(R Z4176 u120 120),Z175,Z175⟩,⟨Z985,Z5998,Z985,Z985⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7293,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u121 Z2978 121)⟩,⟨⟨Z404,(R Z4568 u100 100),Z404,Z404⟩,⟨(R u85 Z1177 85),Z6316,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1987 101),Z7644,(R u101 Z1987 101),(R u101 Z1987 101)⟩,Z3339⟩,⟨⟨(R u10 Z672 10),(R Z4829 u8 8),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R Z1358 u74 74),Z6713,(R Z1358 u74 74),(R Z1358 u74 74)⟩,(R u46 (R (R Z2351 u38 38) u45 45) 46),Z3602⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z825,(R Z5427 u120 120),Z825,Z825⟩,⟨Z1540,Z6971,Z1540,Z1540⟩,Z2811⟩,⟨⟨(R Z272 u38 38),(R Z4300 u120 120),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u116 Z1030 116),Z6054,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1762 u100 100),Z7343,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z3105⟩,⟨⟨(R u10 Z478 10),(R Z4680 u120 120),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1203,Z6371,Z1203,Z1203⟩,(R Z2061 u120 120),Z3385⟩,⟨⟨(R u10 Z688 10),(R Z4869 u8 8),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1391 91),Z6739,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u128 (R u108 Z2478 108) 128),Z3645⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4012 u8 8) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z888,(R Z5529 u124 124),Z888,Z888⟩,⟨(R u91 Z1584 91),Z7056,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2858 u117 117)⟩,⟨⟨Z336,Z4388,Z336,Z336⟩,⟨Z1107,Z6116,Z1107,Z1107⟩,⟨(R (R Z1843 u44 44) u52 52),Z7424,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R u46 Z3177 46)⟩,⟨⟨(R u91 Z557 91),(R Z4755 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1232,Z6463,Z1232,Z1232⟩,(R u46 (R u10 Z2135 10) 46),Z3445⟩,⟨⟨Z729,Z5068,Z729,Z729⟩,⟨(R u91 Z1426 91),Z6791,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u118 (R u116 Z2568 116) 118),Z3718⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4088,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z931,Z5971,Z931,Z931⟩,⟨(R Z1630 u64 64),Z7093,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u121 Z2941 121)⟩,⟨⟨Z388,(R Z4476 u100 100),Z388,Z388⟩,⟨Z1135,Z6236,Z1135,Z1135⟩,⟨(R u101 Z1935 101),Z7504,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u128 Z3293 128)⟩,⟨⟨(R Z612 u74 74),(R (R Z4795 u8 8) u120 120),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6537,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u108 Z2256 108),Z3539⟩,⟨⟨(R Z773 u111 111),Z5127,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1500,Z6839,Z1500,Z1500⟩,(R Z2618 u52 52),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3854,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z809,Z5228,Z809,Z809⟩,⟨Z1526,Z6932,Z1526,Z1526⟩,(R u118 Z2797 118)⟩,⟨⟨(R Z189 u100 100),Z4204,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1000,Z6022,Z1000,Z1000⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7298,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4584 u100 100),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1183,Z6320,Z1183,Z1183⟩,⟨(R u101 Z2000 101),Z7665,(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z3353⟩,⟨⟨(R u10 Z676 10),(R Z4837 u8 8),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1378 91),Z6719,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u47 Z2388 47),Z3614⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3881,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z829,Z5434,Z829,Z829⟩,⟨Z1546,Z6980,Z1546,Z1546⟩,Z2817⟩,⟨⟨(R Z295 u69 69),Z4320,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u116 Z1035 116),Z6064,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1788,Z7354,Z1788,Z1788⟩,(R u57 Z3116 57)⟩,⟨⟨(R u10 Z484 10),(R (R Z4712 u120 120) u124 124),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1210,Z6449,Z1210,Z1210⟩,(R Z2086 u45 45),Z3412⟩,⟨⟨Z699,(R (R Z4890 u8 8) u120 120),Z699,Z699⟩,⟨(R u27 Z1397 27),Z6767,(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2488,Z3660⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4024 u8 8),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z898,(R (R Z5613 u100 100) u120 120),Z898,Z898⟩,⟨(R u91 Z1591 91),Z7068,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z348 u69 69),Z4416,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1123 85),Z6128,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 Z1881 37),Z7434,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u118 Z3193 118)⟩,⟨⟨(R u10 Z566 10),(R Z4759 u8 8),(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1239,Z6487,Z1239,Z1239⟩,(R (R Z2168 u74 74) u110 110),Z3470⟩,⟨⟨(R u47 Z737 47),Z5073,(R u47 Z737 47),(R u47 Z737 47)⟩,⟨(R Z1468 u21 21),Z6797,(R Z1468 u21 21),(R Z1468 u21 21)⟩,(R u118 Z2574 118),Z3742⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4116,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z935,Z5982,Z935,Z935⟩,⟨(R u128 Z1641 128),Z7110,(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R u121 Z2945 121)⟩,⟨⟨Z392,Z4508,Z392,Z392⟩,⟨(R u118 Z1139 118),Z6263,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1958,Z7514,Z1958,Z1958⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩,⟨⟨(R Z642 u45 45),(R Z4802 u8 8),(R Z642 u45 45),(R Z642 u45 45)⟩,⟨Z1307,Z6561,Z1307,Z1307⟩,(R (R u108 Z2272 108) u124 124),Z3550⟩,⟨⟨Z778,Z5142,Z778,Z778⟩,⟨Z1505,Z6854,Z1505,Z1505⟩,(R u116 Z2624 116),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3861,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z814,Z5314,Z814,Z814⟩,⟨Z1530,Z6937,Z1530,Z1530⟩,(R (R u118 (R Z2801 u117 117) 118) u120 120)⟩,⟨⟨(R Z193 u100 100),(R Z4240 u120 120),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R Z1014 u52 52),Z6041,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1712,Z7311,Z1712,Z1712⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u65 Z443 65),(R Z4608 u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1188 85),Z6355,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z2033 u8 8) u38 38),Z7697,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,Z3372⟩,⟨⟨(R u46 Z680 46),(R Z4852 u8 8),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u91 Z1382 91),Z6723,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u47 (R Z2403 u45 45) 47),Z3632⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3984 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z859 65),Z5443,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1558 27),Z6990,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2830⟩,⟨⟨Z300,Z4336,Z300,Z300⟩,⟨(R u85 Z1079 85),Z6070,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R Z1814 u100 100),Z7375,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u27 Z522 27),(R Z4728 u124 124),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1219,Z6454,Z1219,Z1219⟩,(R u121 Z2102 121),Z3418⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4914,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u27 Z1401 27),Z6771,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u121 Z2516 121),Z3689⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4040 u8 8) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z906,(R (R Z5713 u100 100) u120 120),Z906,Z906⟩,⟨(R u91 Z1598 91),Z7073,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z2930 121)⟩,⟨⟨Z380,Z4436,Z380,Z380⟩,⟨(R u85 Z1127 85),Z6132,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1890 101),Z7444,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u118 Z3202 118)⟩,⟨⟨(R Z590 u44 44),(R Z4766 u8 8),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1250 u120 120),Z6501,(R Z1250 u120 120),(R Z1250 u120 120)⟩,(R Z2194 u44 44),Z3489⟩,⟨⟨Z751,(R Z5099 u124 124),Z751,Z751⟩,⟨(R Z1473 u21 21),Z6819,(R Z1473 u21 21),(R Z1473 u21 21)⟩,(R u116 Z2582 116),Z3747⟩⟩,⟨⟨⟨Z141,Z4136,Z141,Z141⟩,⟨(R u27 Z954 27),Z5990,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u128 Z1647 128),Z7120,(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R u57 Z2949 57)⟩,⟨⟨Z396,Z4532,Z396,Z396⟩,⟨Z1154,Z6294,Z1154,Z1154⟩,⟨(R u37 Z1962 37),Z7531,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨Z650,(R (R Z4809 u8 8) u120 120),Z650,Z650⟩,⟨(R u10 Z1327 10),Z6570,(R u10 Z1327 10),(R u10 Z1327 10)⟩,(R u101 Z2320 101),Z3575⟩,⟨⟨Z787,(R Z5161 u120 120),Z787,Z787⟩,⟨Z1509,Z6889,Z1509,Z1509⟩,Z2632,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z819,(R Z5348 u120 120),Z819,Z819⟩,⟨Z1536,Z6949,Z1536,Z1536⟩,Z2806⟩,⟨⟨Z247,Z4264,Z247,Z247⟩,⟨(R u116 Z1025 116),Z6045,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1737 u38 38),Z7333,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u10 Z463 10),Z4652,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1194,Z6363,Z1194,Z1194⟩,⟨Z2046,Z7739,Z2046,Z2046⟩,Z3378⟩,⟨⟨(R u46 (R u10 Z684 10) 46),(R (R Z4861 u8 8) u100 100),(R u46 (R u10 Z684 10) 46),(R u46 (R u10 Z684 10) 46)⟩,⟨(R u91 Z1387 91),Z6734,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u47 (R u46 Z2437 46) 47),Z3639⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3996 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z5481,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1566 27),Z7001,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R (R Z2853 u117 117) u120 120)⟩,⟨⟨Z326,Z4364,Z326,Z326⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z6094,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨Z1822,Z7402,Z1822,Z1822⟩,(R u121 Z3150 121)⟩,⟨⟨(R u91 Z544 91),(R Z4744 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1226 u8 8),Z6459,(R Z1226 u8 8),(R Z1226 u8 8)⟩,Z2117,Z3437⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z5059,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u91 Z1421 91),Z6782,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2561,Z3694⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4056,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z922,Z5956,Z922,Z922⟩,⟨Z1617,Z7084,Z1617,Z1617⟩,(R u121 Z2934 121)⟩,⟨⟨Z384,(R Z4456 u120 120),Z384,Z384⟩,⟨(R u118 (R u85 Z1131 85) 118),Z6140,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u101 Z1898 101),Z7459,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R Z3233 u64 64)⟩,⟨⟨Z608,(R Z4784 u8 8),Z608,Z608⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6525,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2211,Z3496⟩,⟨⟨Z758,Z5120,Z758,Z758⟩,⟨Z1483,Z6829,Z1483,Z1483⟩,(R u118 Z2586 118),Z3754⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4152 u100 100),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z971 91),Z5994,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u128 Z1651 128),Z7135,(R u128 Z1651 128),(R u128 Z1651 128)⟩,(R u57 Z2953 57)⟩,⟨⟨Z400,Z4548,Z400,Z400⟩,⟨(R Z1170 u21 21),Z6310,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u47 (R u37 Z1972 37) 47),Z7634,(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,Z3321⟩,⟨⟨(R Z666 u69 69),(R Z4817 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1354 u74 74),Z6596,(R Z1354 u74 74),(R Z1354 u74 74)⟩,(R u46 Z2342 46),Z3591⟩,⟨⟨Z800,Z5171,Z800,Z800⟩,⟨Z1513,Z6899,Z1513,Z1513⟩,(R (R (R u116 Z2695 116) u120 120) u124 124),Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3837,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z806,Z5214,Z806,Z806⟩,⟨Z1521,Z6923,Z1521,Z1521⟩,(R u37 Z2712 37)⟩,⟨⟨Z179,(R Z4180 u124 124),Z179,Z179⟩,⟨Z989,Z5999,Z989,Z989⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7295,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u121 Z2979 121)⟩,⟨⟨Z405,(R Z4572 u100 100),Z405,Z405⟩,⟨(R u85 Z1178 85),Z6317,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1988 101),Z7650,(R u101 Z1988 101),(R u101 Z1988 101)⟩,Z3341⟩,⟨⟨Z673,(R Z4831 u8 8),Z673,Z673⟩,⟨(R u27 Z1363 27),Z6715,(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u46 (R (R Z2353 u38 38) u45 45) 46),Z3603⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z826,Z5431,Z826,Z826⟩,⟨Z1542,Z6972,Z1542,Z1542⟩,Z2813⟩,⟨⟨Z284,(R Z4304 u124 124),Z284,Z284⟩,⟨(R u116 Z1031 116),Z6056,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1765,Z7345,Z1765,Z1765⟩,(R u57 Z3106 57)⟩,⟨⟨(R u10 Z480 10),(R Z4684 u124 124),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1205,Z6372,Z1205,Z1205⟩,(R (R Z2062 u100 100) u120 120),Z3386⟩,⟨⟨(R u46 (R u10 Z689 10) 46),(R Z4874 u8 8),(R u46 (R u10 Z689 10) 46),(R u46 (R u10 Z689 10) 46)⟩,⟨(R u91 Z1392 91),Z6740,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u108 Z2479 108),Z3652⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4016 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z892,Z5535,Z892,Z892⟩,⟨(R u91 Z1585 91),Z7058,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2869⟩,⟨⟨Z345,Z4392,Z345,Z345⟩,⟨Z1109,Z6122,Z1109,Z1109⟩,⟨(R (R Z1844 u44 44) u52 52),Z7425,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R (R Z3180 u54 54) u64 64)⟩,⟨⟨(R u91 Z558 91),(R Z4756 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1233,Z6464,Z1233,Z1233⟩,(R u46 (R u10 Z2136 10) 46),Z3446⟩,⟨⟨(R u47 Z731 47),(R Z5069 u120 120),(R u47 Z731 47),(R u47 Z731 47)⟩,⟨(R u91 Z1428 91),Z6794,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u116 Z2570 116),Z3719⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4096,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z932,Z5972,Z932,Z932⟩,⟨(R Z1631 u64 64),Z7107,(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u121 Z2942 121)⟩,⟨⟨Z389,Z4480,Z389,Z389⟩,⟨(R u118 Z1136 118),Z6246,(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨(R u118 (R u101 Z1937 101) 118),Z7510,(R u118 (R u101 Z1937 101) 118),(R u118 (R u101 Z1937 101) 118)⟩,(R u128 Z3294 128)⟩,⟨⟨Z618,(R Z4799 u8 8),Z618,Z618⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6538,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u108 Z2262 108),Z3545⟩,⟨⟨(R Z774 u111 111),Z5131,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1501,Z6840,Z1501,Z1501⟩,(R Z2619 u52 52),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3858,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z810,(R Z5237 u100 100),Z810,Z810⟩,⟨Z1527,Z6934,Z1527,Z1527⟩,(R u118 Z2798 118)⟩,⟨⟨(R Z190 u100 100),(R Z4216 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1001,Z6023,Z1001,Z1001⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7299,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R Z4588 u100 100),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1184,Z6341,Z1184,Z1184⟩,⟨(R Z2009 u111 111),Z7688,(R Z2009 u111 111),(R Z2009 u111 111)⟩,Z3355⟩,⟨⟨(R u10 Z677 10),(R Z4838 u8 8),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1379 91),Z6720,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u47 Z2389 47),Z3616⟩⟩,⟨⟨⟨Z35,Z3883,Z35,Z35⟩,⟨Z830,Z5436,Z830,Z830⟩,⟨Z1548,Z6982,Z1548,Z1548⟩,Z2819⟩,⟨⟨(R Z296 u69 69),Z4324,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1036,Z6066,Z1036,Z1036⟩,⟨Z1791,Z7360,Z1791,Z1791⟩,(R u57 Z3118 57)⟩,⟨⟨(R u10 Z485 10),(R Z4716 u120 120),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1212,Z6450,Z1212,Z1212⟩,(R u121 Z2093 121),Z3413⟩,⟨⟨Z700,(R Z4893 u8 8),Z700,Z700⟩,⟨(R u27 Z1398 27),Z6768,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u57 Z2490 57),Z3661⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4028 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z901,Z5618,Z901,Z901⟩,⟨(R u91 Z1592 91),Z7070,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R (R (R Z2885 u52 52) u54 54) u64 64)⟩,⟨⟨(R Z349 u69 69),Z4424,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1124 85),Z6129,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1883 37),Z7435,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u128 (R u118 Z3195 118) 128)⟩,⟨⟨(R u10 Z576 10),(R Z4761 u8 8),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1241,Z6488,Z1241,Z1241⟩,Z2170,Z3472⟩,⟨⟨(R u47 Z739 47),Z5077,(R u47 Z739 47),(R u47 Z739 47)⟩,⟨(R Z1469 u21 21),Z6798,(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R u118 (R u116 Z2578 116) 118),Z3743⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4120,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u27 Z941 27),Z5984,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u128 Z1642 128),Z7116,(R u128 Z1642 128),(R u128 Z1642 128)⟩,Z2946⟩,⟨⟨Z393,Z4512,Z393,Z393⟩,⟨(R u118 Z1140 118),Z6264,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u37 Z1959 37),Z7522,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩,⟨⟨(R Z643 u45 45),(R (R Z4803 u8 8) u100 100),(R Z643 u45 45),(R Z643 u45 45)⟩,⟨Z1318,Z6562,Z1318,Z1318⟩,(R (R u108 (R Z2273 u100 100) 108) u124 124),Z3564⟩,⟨⟨Z780,(R Z5144 u120 120),Z780,Z780⟩,⟨Z1506,Z6861,Z1506,Z1506⟩,(R u116 Z2626 116),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z815,(R Z5317 u100 100),Z815,Z815⟩,⟨Z1532,Z6938,Z1532,Z1532⟩,(R (R u118 (R Z2802 u117 117) 118) u120 120)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4244 u124 124),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1018,Z6042,Z1018,Z1018⟩,⟨Z1726,Z7312,Z1726,Z1726⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u65 Z447 65),(R Z4612 u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1189 85),Z6358,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R Z2034 u8 8) u38 38),Z7703,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,Z3373⟩,⟨⟨(R u46 Z681 46),(R Z4853 u8 8),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u91 Z1383 91),Z6729,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u47 (R Z2404 u45 45) 47),Z3633⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3988 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z5450 u120 120),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1559 27),Z6992,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2831⟩,⟨⟨(R Z322 u8 8),Z4340,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z6071,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R Z1815 u100 100),Z7399,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u27 Z524 27),(R Z4736 u8 8),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R Z1222 u8 8),Z6455,(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R u121 Z2106 121),Z3420⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4953,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u27 Z1402 27),Z6777,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R Z2537 u117 117),Z3690⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4044 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z908,(R Z5819 u120 120),Z908,Z908⟩,⟨Z1606,Z7074,Z1606,Z1606⟩,(R u121 Z2931 121)⟩,⟨⟨Z381,Z4444,Z381,Z381⟩,⟨(R u118 (R u85 Z1128 85) 118),Z6134,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R u101 Z1891 101),Z7445,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z3211⟩,⟨⟨Z596,(R Z4767 u8 8),Z596,Z596⟩,⟨(R Z1251 u120 120),Z6502,(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R u108 Z2198 108),Z3491⟩,⟨⟨Z752,Z5115,Z752,Z752⟩,⟨(R u85 Z1475 85),Z6820,(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u116 Z2583 116),Z3749⟩⟩,⟨⟨⟨Z161,Z4140,Z161,Z161⟩,⟨(R u91 Z964 91),Z5991,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u128 Z1648 128),Z7126,(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R u57 Z2950 57)⟩,⟨⟨Z397,(R Z4539 u120 120),Z397,Z397⟩,⟨Z1156,Z6302,Z1156,Z1156⟩,⟨(R u47 (R u37 Z1969 37) 47),Z7537,(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨⟨Z654,(R (R Z4810 u8 8) u124 124),Z654,Z654⟩,⟨Z1329,Z6572,Z1329,Z1329⟩,(R u101 Z2322 101),Z3578⟩,⟨⟨Z793,(R Z5162 u124 124),Z793,Z793⟩,⟨Z1510,Z6891,Z1510,Z1510⟩,Z2646,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z820,Z5352,Z820,Z820⟩,⟨Z1537,Z6950,Z1537,Z1537⟩,Z2807⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4272,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1027,Z6046,Z1027,Z1027⟩,⟨(R Z1759 u100 100),Z7334,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R u10 Z471 10),(R Z4657 u120 120),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1199,Z6366,Z1199,Z1199⟩,⟨(R (R Z2058 u100 100) u120 120),Z7746,(R (R Z2058 u100 100) u120 120),(R (R Z2058 u100 100) u120 120)⟩,Z3380⟩,⟨⟨Z685,(R (R Z4863 u8 8) u100 100),Z685,Z685⟩,⟨(R u91 Z1388 91),Z6736,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u47 (R u46 Z2439 46) 47),Z3641⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z4000 u8 8),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z883,Z5487,Z883,Z883⟩,⟨(R u27 Z1570 27),Z7007,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R (R Z2854 u117 117) u120 120)⟩,⟨⟨Z332,Z4372,Z332,Z332⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z6096,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨Z1825,Z7403,Z1825,Z1825⟩,(R Z3155 u117 117)⟩,⟨⟨(R u91 Z546 91),(R Z4751 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1227 u8 8),Z6460,(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u46 Z2122 46),Z3439⟩,⟨⟨Z724,Z5061,Z724,Z724⟩,⟨(R u91 Z1422 91),Z6783,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R (R Z2562 u52 52) u54 54),Z3696⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4064,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z924,Z5958,Z924,Z924⟩,⟨Z1620,Z7085,Z1620,Z1620⟩,(R u121 Z2938 121)⟩,⟨⟨Z385,(R Z4460 u124 124),Z385,Z385⟩,⟨Z1132,Z6233,Z1132,Z1132⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u117 117),Z7466,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117)⟩,(R u128 Z3239 128)⟩,⟨⟨(R u108 Z609 108),(R Z4785 u8 8),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6526,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R Z2222 u111 111),Z3508⟩,⟨⟨Z761,(R Z5123 u120 120),Z761,Z761⟩,⟨(R u85 Z1487 85),Z6830,(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2594,Z3756⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4156,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u91 Z977 91),Z5995,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u128 Z1652 128),Z7137,(R u128 Z1652 128),(R u128 Z1652 128)⟩,(R u57 Z2954 57)⟩,⟨⟨Z401,(R Z4556 u100 100),Z401,Z401⟩,⟨(R Z1172 u21 21),Z6311,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u47 (R u37 Z1973 37) 47),Z7635,(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,Z3327⟩,⟨⟨(R Z669 u69 69),(R (R Z4822 u8 8) u120 120),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1355,Z6621,Z1355,Z1355⟩,(R u46 Z2345 46),Z3593⟩,⟨⟨(R Z801 u8 8),(R Z5174 u120 120),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1515,Z6917,Z1515,Z1515⟩,(R (R u116 (R Z2696 u100 100) 116) u120 120),Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3839,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z807,Z5215,Z807,Z807⟩,⟨Z1524,Z6924,Z1524,Z1524⟩,(R u37 Z2714 37)⟩,⟨⟨Z184,Z4184,Z184,Z184⟩,⟨Z990,Z6000,Z990,Z990⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7296,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u121 Z2980 121)⟩,⟨⟨Z406,(R (R Z4576 u100 100) u120 120),Z406,Z406⟩,⟨Z1180,Z6318,Z1180,Z1180⟩,⟨(R u101 Z1996 101),Z7652,(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z3351⟩,⟨⟨Z674,(R Z4833 u8 8),Z674,Z674⟩,⟨(R u27 Z1371 27),Z6716,(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R u46 (R (R Z2354 u38 38) u45 45) 46),Z3604⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z827,Z5432,Z827,Z827⟩,⟨Z1543,Z6973,Z1543,Z1543⟩,Z2815⟩,⟨⟨Z287,Z4308,Z287,Z287⟩,⟨(R u116 Z1033 116),Z6058,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1786,Z7351,Z1786,Z1786⟩,(R u57 Z3110 57)⟩,⟨⟨(R u10 Z481 10),Z4688,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1206,Z6393,Z1206,Z1206⟩,(R (R Z2063 u100 100) u120 120),Z3388⟩,⟨⟨(R u46 (R u10 Z690 10) 46),(R (R Z4886 u8 8) u124 124),(R u46 (R u10 Z690 10) 46),(R u46 (R u10 Z690 10) 46)⟩,⟨(R u91 Z1393 91),Z6746,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u128 (R u108 Z2480 108) 128),Z3653⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4020 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z894,(R Z5568 u120 120),Z894,Z894⟩,⟨(R u91 Z1586 91),Z7060,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R (R (R Z2880 u52 52) u54 54) u64 64)⟩,⟨⟨Z346,(R Z4408 u120 120),Z346,Z346⟩,⟨Z1112,Z6124,Z1112,Z1112⟩,⟨(R u37 Z1878 37),Z7426,(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u128 (R u118 Z3186 118) 128)⟩,⟨⟨Z560,(R Z4757 u8 8),Z560,Z560⟩,⟨Z1235,Z6485,Z1235,Z1235⟩,(R u108 Z2145 108),Z3449⟩,⟨⟨(R u47 Z733 47),Z5071,(R u47 Z733 47),(R u47 Z733 47)⟩,⟨(R Z1446 u124 124),Z6795,(R Z1446 u124 124),(R Z1446 u124 124)⟩,(R u116 Z2571 116),Z3721⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4108 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z933,Z5974,Z933,Z933⟩,⟨(R Z1632 u64 64),Z7108,(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R u121 Z2943 121)⟩,⟨⟨Z390,Z4488,Z390,Z390⟩,⟨(R u118 Z1137 118),Z6254,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u101 Z1938 101),Z7512,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u128 Z3300 128)⟩,⟨⟨Z621,(R Z4800 u8 8),Z621,Z621⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6539,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R (R u108 (R Z2270 u100 100) 108) u124 124),Z3546⟩,⟨⟨(R Z775 u111 111),Z5136,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1502,Z6846,Z1502,Z1502⟩,(R u116 Z2621 116),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3859,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z811,Z5261,Z811,Z811⟩,⟨Z1528,Z6935,Z1528,Z1528⟩,(R u118 Z2799 118)⟩,⟨⟨(R Z191 u100 100),Z4220,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1003,Z6030,Z1003,Z1003⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7305,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u1 Z417 1),Z4596,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 Z1186 85),Z6343,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2011,Z7689,Z2011,Z2011⟩,Z3357⟩,⟨⟨(R u46 (R u10 Z678 10) 46),(R Z4842 u8 8),(R u46 (R u10 Z678 10) 46),(R u46 (R u10 Z678 10) 46)⟩,⟨(R u91 Z1380 91),Z6721,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u47 Z2392 47),Z3619⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3976 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z833 1),(R Z5439 u120 120),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1550,Z6983,Z1550,Z1550⟩,Z2821⟩,⟨⟨(R Z297 u69 69),Z4328,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1070 85),Z6068,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1812 u100 100),Z7362,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u57 Z3123 57)⟩,⟨⟨Z512,(R Z4720 u120 120),Z512,Z512⟩,⟨Z1214,Z6451,Z1214,Z1214⟩,(R u121 Z2096 121),Z3415⟩,⟨⟨Z705,Z4906,Z705,Z705⟩,⟨(R u27 Z1399 27),Z6769,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u57 Z2493 57),Z3663⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4032 u8 8),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z904,(R Z5649 u120 120),Z904,Z904⟩,⟨(R u91 Z1596 91),Z7071,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u57 Z2923 57)⟩,⟨⟨(R Z350 u69 69),Z4428,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u118 (R u85 Z1125 85) 118),Z6130,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R (R (R u37 Z1888 37) u38 38) u45 45),Z7436,(R (R (R u37 Z1888 37) u38 38) u45 45),(R (R (R u37 Z1888 37) u38 38) u45 45)⟩,(R u128 Z3197 128)⟩,⟨⟨(R u10 Z577 10),(R Z4762 u8 8),(R u10 Z577 10),(R u10 Z577 10)⟩,⟨Z1244,Z6494,Z1244,Z1244⟩,(R u47 Z2181 47),Z3475⟩,⟨⟨(R u47 Z742 47),Z5089,(R u47 Z742 47),(R u47 Z742 47)⟩,⟨Z1470,Z6804,Z1470,Z1470⟩,(R u118 (R u116 Z2579 116) 118),Z3745⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4124,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z945 27),Z5986,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u128 Z1645 128),Z7118,(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u57 Z2947 57)⟩,⟨⟨Z394,(R Z4516 u100 100),Z394,Z394⟩,⟨(R u118 Z1141 118),Z6285,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u47 (R u37 Z1960 37) 47),Z7523,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z647,(R Z4804 u8 8),Z647,Z647⟩,⟨(R u10 Z1321 10),Z6563,(R u10 Z1321 10),(R u10 Z1321 10)⟩,(R (R u108 (R Z2274 u100 100) 108) u124 124),Z3572⟩,⟨⟨Z783,Z5146,Z783,Z783⟩,⟨Z1507,Z6886,Z1507,Z1507⟩,(R u116 Z2627 116),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z817,Z5341,Z817,Z817⟩,⟨Z1533,Z6944,Z1533,Z1533⟩,(R (R u118 (R Z2803 u117 117) 118) u120 120)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4248,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u116 Z1019 116),Z6043,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1734 u38 38),Z7318,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u65 Z450 65),Z4616,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1190 85),Z6361,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R (R Z2035 u8 8) u38 38),Z7710,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z3375⟩,⟨⟨(R u10 Z682 10),(R (R Z4855 u8 8) u120 120),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1384 91),Z6732,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u47 (R Z2406 u45 45) 47),Z3635⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z3991 u8 8),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u65 Z866 65),Z5452,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1560 27),Z6993,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2850⟩,⟨⟨(R Z323 u8 8),Z4348,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z6072,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨Z1817,Z7400,Z1817,Z1817⟩,(R u121 Z3143 121)⟩,⟨⟨(R u27 Z531 27),(R Z4738 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1224 u8 8),Z6456,(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R u121 Z2109 121),Z3425⟩,⟨⟨(R Z721 u110 110),(R Z4981 u100 100),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u27 Z1403 27),Z6779,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2541,Z3691⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4048 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z909,(R Z5849 u120 120),Z909,Z909⟩,⟨Z1608,Z7080,Z1608,Z1608⟩,(R u121 Z2932 121)⟩,⟨⟨Z382,Z4448,Z382,Z382⟩,⟨(R u85 Z1129 85),Z6138,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1894 101),Z7451,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u47 Z3225 47)⟩,⟨⟨(R u108 Z598 108),(R Z4769 u8 8),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R Z1252 u120 120),Z6503,(R Z1252 u120 120),(R Z1252 u120 120)⟩,(R u108 Z2200 108),Z3493⟩,⟨⟨Z753,Z5116,Z753,Z753⟩,⟨(R u85 Z1481 85),Z6821,(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R u118 Z2584 118),Z3750⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4144,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z967 91),Z5992,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1649,Z7128,Z1649,Z1649⟩,(R u57 Z2951 57)⟩,⟨⟨Z398,(R Z4540 u120 120),Z398,Z398⟩,⟨Z1158,Z6306,Z1158,Z1158⟩,⟨(R u37 Z1970 37),Z7544,(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z3317⟩,⟨⟨Z660,(R Z4812 u8 8),Z660,Z660⟩,⟨Z1344,Z6593,Z1344,Z1344⟩,(R (R Z2325 u110 110) u111 111),Z3579⟩,⟨⟨(R Z798 u8 8),Z5163,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1511,Z6892,Z1511,Z1511⟩,(R u116 Z2677 116),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z822,Z5383,Z822,Z822⟩,⟨Z1538,Z6951,Z1538,Z1538⟩,Z2808⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4276 u100 100),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u116 Z1028 116),Z6047,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z1760 u100 100),Z7335,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u10 Z472 10),(R Z4664 u124 124),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1201,Z6368,Z1201,Z1201⟩,⟨(R Z2059 u100 100),Z7774,(R Z2059 u100 100),(R Z2059 u100 100)⟩,Z3382⟩,⟨⟨(R u46 Z686 46),(R (R (R Z4864 u8 8) u100 100) u120 120),(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u91 Z1389 91),Z6737,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u47 Z2444 47),Z3642⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R Z4004 u8 8),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z885,Z5493,Z885,Z885⟩,⟨(R u27 Z1571 27),Z7014,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R (R Z2855 u117 117) u120 120)⟩,⟨⟨Z334,Z4380,Z334,Z334⟩,⟨Z1095,Z6112,Z1095,Z1095⟩,⟨Z1831,Z7409,Z1831,Z1831⟩,Z3158⟩,⟨⟨(R u91 Z548 91),(R Z4752 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1228,Z6461,Z1228,Z1228⟩,(R u46 (R u10 Z2124 10) 46),Z3441⟩,⟨⟨Z726,Z5065,Z726,Z726⟩,⟨(R u91 Z1423 91),Z6784,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R (R Z2563 u52 52) u54 54),Z3706⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4080,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z927,Z5969,Z927,Z927⟩,⟨(R Z1628 u64 64),Z7086,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u121 Z2939 121)⟩,⟨⟨Z386,Z4464,Z386,Z386⟩,⟨Z1133,Z6234,Z1133,Z1133⟩,⟨(R u101 Z1932 101),Z7502,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u108 Z610 108),(R Z4788 u8 8),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6534,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u108 Z2250 108),Z3512⟩,⟨⟨Z764,(R Z5124 u124 124),Z764,Z764⟩,⟨(R u85 Z1493 85),Z6831,(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R Z2615 u52 52),Z3757⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4164,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u91 Z979 91),Z5996,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1653,Z7143,Z1653,Z1653⟩,(R u57 Z2955 57)⟩,⟨⟨Z402,(R Z4560 u100 100),Z402,Z402⟩,⟨(R u85 Z1175 85),Z6312,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1974 37),Z7641,(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z3331⟩,⟨⟨(R Z670 u69 69),(R Z4827 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1356 u74 74),Z6623,(R Z1356 u74 74),(R Z1356 u74 74)⟩,(R u46 Z2348 46),Z3596⟩,⟨⟨(R Z802 u8 8),Z5176,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1516,Z6920,Z1516,Z1516⟩,(R (R u116 (R Z2697 u100 100) 116) u124 124),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3841,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z808,Z5221,Z808,Z808⟩,⟨Z1525,Z6930,Z1525,Z1525⟩,(R (R Z2722 u21 21) u54 54)⟩,⟨⟨Z188,Z4188,Z188,Z188⟩,⟨Z995,Z6021,Z995,Z995⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7297,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R (R Z4580 u100 100) u124 124),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1182,Z6319,Z1182,Z1182⟩,⟨(R u101 Z1997 101),Z7658,(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z3352⟩,⟨⟨(R u46 Z675 46),(R (R Z4834 u8 8) u120 120),(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u27 Z1377 27),Z6717,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u46 (R Z2355 u38 38) 46),Z3613⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3880,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z828,(R Z5433 u100 100),Z828,Z828⟩,⟨Z1544,Z6974,Z1544,Z1544⟩,Z2816⟩,⟨⟨(R Z294 u69 69),Z4316,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u116 Z1034 116),Z6062,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1787,Z7353,Z1787,Z1787⟩,(R u57 Z3112 57)⟩,⟨⟨(R u10 Z482 10),Z4692,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1208,Z6394,Z1208,Z1208⟩,(R u57 Z2067 57),Z3390⟩,⟨⟨(R u46 Z691 46),(R Z4887 u8 8),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u27 Z1395 27),Z6764,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u128 Z2481 128),Z3656⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4023 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z896,(R Z5585 u124 124),Z896,Z896⟩,⟨(R u91 Z1590 91),Z7066,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R (R Z2881 u52 52) u54 54) u64 64)⟩,⟨⟨(R Z347 u69 69),(R Z4412 u124 124),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1122 85),Z6126,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1880 37),Z7432,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u128 Z3188 128)⟩,⟨⟨Z565,(R (R Z4758 u8 8) u100 100),Z565,Z565⟩,⟨Z1238,Z6486,Z1238,Z1238⟩,(R u108 Z2157 108),Z3469⟩,⟨⟨(R u47 Z734 47),Z5072,(R u47 Z734 47),(R u47 Z734 47)⟩,⟨Z1447,Z6796,Z1447,Z1447⟩,(R u118 Z2573 118),Z3724⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4112 u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z934,Z5976,Z934,Z934⟩,⟨Z1640,Z7109,Z1640,Z1640⟩,(R u121 Z2944 121)⟩,⟨⟨Z391,Z4492,Z391,Z391⟩,⟨Z1138,Z6262,Z1138,Z1138⟩,⟨(R u118 (R u101 Z1941 101) 118),Z7513,(R u118 (R u101 Z1941 101) 118),(R u118 (R u101 Z1941 101) 118)⟩,(R u128 Z3306 128)⟩,⟨⟨(R Z640 u45 45),(R Z4801 u8 8),(R Z640 u45 45),(R Z640 u45 45)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6540,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u108 (R Z2271 u100 100) 108),Z3547⟩,⟨⟨Z777,Z5139,Z777,Z777⟩,⟨Z1504,Z6848,Z1504,Z1504⟩,(R u116 Z2623 116),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3860,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z812,(R Z5294 u120 120),Z812,Z812⟩,⟨Z1529,Z6936,Z1529,Z1529⟩,(R (R u118 (R Z2800 u117 117) 118) u120 120)⟩,⟨⟨(R Z192 u100 100),Z4232,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R Z1011 u52 52),Z6038,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7310,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u1 Z424 1),Z4600,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u85 Z1187 85),Z6354,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2028,Z7695,Z2028,Z2028⟩,Z3359⟩,⟨⟨Z679,(R Z4844 u8 8),Z679,Z679⟩,⟨(R u91 Z1381 91),Z6722,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u47 Z2401 47),Z3620⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z3980 u8 8),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u1 Z840 1),Z5441,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1554 27),Z6984,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2824⟩,⟨⟨(R Z298 u69 69),(R Z4332 u100 100),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1073 85),Z6069,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R Z1813 u100 100),Z7368,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u27 Z518 27),(R Z4724 u124 124),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1216,Z6453,Z1216,Z1216⟩,(R u121 Z2100 121),Z3417⟩,⟨⟨Z711,(R Z4911 u100 100),Z711,Z711⟩,⟨(R u27 Z1400 27),Z6770,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u57 Z2499 57),Z3670⟩⟩,⟨⟨⟨Z88,(R (R Z4036 u8 8) u120 120),Z88,Z88⟩,⟨Z905,(R Z5710 u100 100),Z905,Z905⟩,⟨(R u91 Z1597 91),Z7072,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z352 u69 69),(R Z4432 u100 100),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1126 85),Z6131,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 Z1889 101),Z7442,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u128 (R u118 Z3199 118) 128)⟩,⟨⟨(R u10 Z579 10),(R (R Z4764 u8 8) u120 120),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R Z1249 u120 120),Z6498,(R Z1249 u120 120),(R Z1249 u120 120)⟩,(R u47 Z2188 47),Z3488⟩,⟨⟨(R u47 Z744 47),Z5093,(R u47 Z744 47),(R u47 Z744 47)⟩,⟨(R Z1472 u21 21),Z6818,(R Z1472 u21 21),(R Z1472 u21 21)⟩,(R u118 (R u116 Z2580 116) 118),Z3746⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4128,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z951 27),Z5989,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1646,Z7119,Z1646,Z1646⟩,(R u57 Z2948 57)⟩,⟨⟨Z395,Z4520,Z395,Z395⟩,⟨Z1148,Z6286,Z1148,Z1148⟩,⟨(R u37 Z1961 37),Z7529,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u128 (R Z3314 u120 120) 128)⟩,⟨⟨Z648,(R Z4808 u8 8),Z648,Z648⟩,⟨(R u10 Z1324 10),Z6564,(R u10 Z1324 10),(R u10 Z1324 10)⟩,(R (R u108 (R Z2275 u100 100) 108) u124 124),Z3574⟩,⟨⟨Z784,(R Z5150 u100 100),Z784,Z784⟩,⟨Z1508,Z6887,Z1508,Z1508⟩,(R u116 Z2630 116),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z818,(R Z5342 u100 100),Z818,Z818⟩,⟨Z1534,Z6947,Z1534,Z1534⟩,(R u118 (R Z2804 u117 117) 118)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4256,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u116 Z1022 116),Z6044,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1735 u38 38),Z7332,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u10 Z462 10),Z4620,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨Z1193,Z6362,Z1193,Z1193⟩,⟨(R (R Z2037 u8 8) u38 38),Z7733,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,Z3376⟩,⟨⟨(R u10 Z683 10),(R Z4857 u8 8),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1385 91),Z6733,(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2435,Z3637⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3992 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z5462,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1565 27),Z6999,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2852⟩,⟨⟨(R Z324 u8 8),(R Z4360 u124 124),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z6093,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨Z1819,Z7401,Z1819,Z1819⟩,(R u121 Z3144 121)⟩,⟨⟨Z534,(R (R Z4741 u8 8) u100 100),Z534,Z534⟩,⟨(R Z1225 u8 8),Z6458,(R Z1225 u8 8),(R Z1225 u8 8)⟩,Z2112,Z3432⟩,⟨⟨(R (R Z722 u74 74) u110 110),Z5058,(R (R Z722 u74 74) u110 110),(R (R Z722 u74 74) u110 110)⟩,⟨(R u27 Z1404 27),Z6781,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2551,Z3692⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4052,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z920,Z5954,Z920,Z920⟩,⟨Z1614,Z7083,Z1614,Z1614⟩,(R u121 Z2933 121)⟩,⟨⟨Z383,Z4452,Z383,Z383⟩,⟨(R u118 (R u85 Z1130 85) 118),Z6139,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u101 Z1895 101),Z7453,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u47 Z3231 47)⟩,⟨⟨(R u108 Z600 108),(R Z4771 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1253 u120 120),Z6504,(R Z1253 u120 120),(R Z1253 u120 120)⟩,(R u108 Z2205 108),Z3495⟩,⟨⟨Z755,Z5118,Z755,Z755⟩,⟨(R u85 Z1482 85),Z6827,(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R u118 Z2585 118),Z3752⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4148,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z970 91),Z5993,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u128 Z1650 128),Z7129,(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R u57 Z2952 57)⟩,⟨⟨Z399,(R Z4544 u124 124),Z399,Z399⟩,⟨Z1167,Z6309,Z1167,Z1167⟩,⟨(R u37 Z1971 37),Z7633,(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z3319⟩,⟨⟨(R Z665 u69 69),(R Z4815 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1348,Z6594,Z1348,Z1348⟩,(R u46 Z2341 46),Z3589⟩,⟨⟨(R Z799 u8 8),Z5165,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1512,Z6893,Z1512,Z1512⟩,(R (R (R u116 (R Z2694 u100 100) 116) u120 120) u124 124),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z823,Z5424,Z823,Z823⟩,⟨Z1539,Z6957,Z1539,Z1539⟩,Z2810⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4280,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1029,Z6048,Z1029,Z1029⟩,⟨(R Z1761 u100 100),Z7341,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨(R u10 Z475 10),Z4668,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1202,Z6370,Z1202,Z1202⟩,(R (R Z2060 u100 100) u120 120),Z3384⟩,⟨⟨(R u46 Z687 46),(R (R Z4867 u8 8) u100 100),(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R u91 Z1390 91),Z6738,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u46 Z2450 46),Z3644⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4008 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z887,(R Z5505 u120 120),Z887,Z887⟩,⟨(R u91 Z1580 91),Z7053,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z335,(R Z4384 u100 100),Z335,Z335⟩,⟨Z1106,Z6114,Z1106,Z1106⟩,⟨(R (R Z1842 u44 44) u52 52),Z7423,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R u46 Z3168 46)⟩,⟨⟨(R u91 Z554 91),(R Z4753 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1230,Z6462,Z1230,Z1230⟩,(R u46 Z2134 46),Z3443⟩,⟨⟨(R u47 Z728 47),Z5066,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R u91 Z1425 91),Z6785,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R (R Z2567 u52 52) u54 54),Z3716⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4084 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z930,Z5970,Z930,Z930⟩,⟨(R Z1629 u64 64),Z7087,(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u121 Z2940 121)⟩,⟨⟨Z387,Z4472,Z387,Z387⟩,⟨(R u118 Z1134 118),Z6235,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 (R u101 Z1934 101) 118),Z7503,(R u118 (R u101 Z1934 101) 118),(R u118 (R u101 Z1934 101) 118)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u108 Z611 108),(R Z4794 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6536,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u108 Z2253 108),Z3536⟩,⟨⟨(R Z772 u111 111),Z5125,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1496,Z6837,Z1496,Z1496⟩,(R Z2616 u52 52),Z3775⟩⟩,⟨⟨⟨Z172,Z4168,Z172,Z172⟩,⟨(R u91 Z980 91),Z5997,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1659,Z7150,Z1659,Z1659⟩,(R u121 Z2977 121)⟩,⟨⟨Z403,(R Z4564 u100 100),Z403,Z403⟩,⟨(R u85 Z1176 85),Z6314,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1985 101),Z7643,(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z3337⟩,⟨⟨Z671,(R (R Z4828 u8 8) u100 100),Z671,Z671⟩,⟨(R Z1357 u74 74),Z6624,(R Z1357 u74 74),(R Z1357 u74 74)⟩,(R u46 (R (R Z2350 u38 38) u45 45) 46),Z3599⟩,⟨⟨(R Z803 u8 8),Z5177,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1518,Z6921,Z1518,Z1518⟩,(R (R (R u116 (R Z2698 u100 100) 116) u120 120) u124 124),Z3833⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34537 ok34537)
