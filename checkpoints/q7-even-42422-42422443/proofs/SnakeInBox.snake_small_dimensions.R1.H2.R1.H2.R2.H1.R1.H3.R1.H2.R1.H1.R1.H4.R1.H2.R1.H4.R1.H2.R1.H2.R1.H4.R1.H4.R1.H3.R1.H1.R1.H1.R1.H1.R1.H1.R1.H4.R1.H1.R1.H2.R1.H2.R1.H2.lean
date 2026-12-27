import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s32412 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178833) (lf 57349) (lf 57349)) (node (lf 810742502202294404) (lf 1080958479038251036) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 12953559217) (lf 8781496930589865377800) (lf 12953559217) (lf 12953559217)) (node (lf 1925227) (lf 129753110380576) (lf 1925227) (lf 1925227))) (node (node (lf 92369178402948) (lf 3441023) (lf 92369178402948) (lf 92369178402948)) (node (lf 130304812916909) (lf 1117024664285020260) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436465223) (lf 8560081961807954444302) (lf 5436465223) (lf 5436465223)) (node (lf 2007267) (lf 8707755023276515573828) (lf 2007267) (lf 2007267))) (node (node (lf 1253401) (lf 810734803673841694) (lf 1253401) (lf 1253401)) (node (lf 12685058197) (lf 882803943993278496) (lf 12685058197) (lf 12685058197)) (node (lf 68725987057749) (lf 8117414150532183326740) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599021) (lf 130857722298476) (lf 16980599021) (lf 16980599021))) (node (node (lf 52228882915343) (lf 16107536428) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738221912093) (lf 129750358917200) (lf 35738221912093) (lf 35738221912093)) (node (lf 59930430971973) (lf 108857020432410) (lf 59930430971973) (lf 59930430971973)) (lf 3244301))) (node (node (node (lf 1138823) (lf 3318163) (lf 1138823) (lf 1138823)) (node (lf 15503581351) (lf 9297996768450533867548) (lf 15503581351) (lf 15503581351)) (node (lf 6778691653) (lf 999873890375827464) (lf 6778691653) (lf 6778691653)) (node (lf 1639378441399468076) (lf 8191237171017337569328) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 95667109314694) (lf 11678081070) (lf 95667109314694) (lf 95667109314694)) (node (lf 131404458762415) (lf 74774777298952) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698602707) (lf 8781532962685419290638) (lf 14698602707) (lf 14698602707)) (node (lf 8121131061) (lf 8707908145663846449220) (lf 8121131061) (lf 8121131061))) (node (node (lf 720660063086346376) (lf 954865384912748602) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564823) (lf 12013928496) (lf 1564823) (lf 1564823)) (node (lf 139103053717661) (lf 9932767252) (lf 139103053717661) (lf 139103053717661)) (lf 9335178535360133824700)) (node (node (lf 1318945) (lf 123157785346106) (lf 1318945) (lf 1318945)) (node (lf 139101174472885) (lf 1071977669606621276) (lf 139101174472885) (lf 139101174472885)) (node (lf 15638241477) (lf 15838576666) (lf 15638241477) (lf 15638241477)) (lf 3277083))) (node (node (node (lf 4630683653) (lf 3309933) (lf 4630683653) (lf 4630683653)) (node (lf 11879653513) (lf 9298275991627431346204) (lf 11879653513) (lf 11879653513)) (node (lf 5436399685) (lf 6936642382528994508814) (lf 5436399685) (lf 5436399685)) (node (lf 13503584176538450182222) (lf 127555160834096) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 83418980840616371656237060) (lf 15301959780) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1369129474381430828) (lf 135799216144398) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1098999269653364884) (lf 127552879132686) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 974951) (lf 8707854103567829532742) (lf 974951) (lf 974951))) (node (node (lf 18143888236565) (lf 95667980976156) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416622745) (lf 13154803780) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862871) (lf 846764694902669338) (lf 140202833862871) (lf 140202833862871)) (lf 17114833089)) (node (node (lf 123705863954585) (lf 139653010145376) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362592287) (lf 81372987424776) (lf 4362592287) (lf 4362592287)) (node (lf 131407143526599) (lf 8781442900588476366880) (lf 131407143526599) (lf 131407143526599)) (lf 3309873))) (node (node (node (lf 13355786375) (lf 3424633) (lf 13355786375) (lf 13355786375)) (node (lf 1342130966965370924) (lf 1080987067414741036) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 876635) (lf 7231844330904412749838) (lf 876635) (lf 876635)) (node (lf 1144045712696983726) (lf 8707755018878469062716) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7822230220957683957892) (lf 837755301926486044) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 483379) (lf 1071955127537877012) (lf 483379) (lf 483379)) (node (lf 6241869851) (lf 81369229377556) (lf 6241869851) (lf 6241869851)) (node (lf 8389615675) (lf 1071977664975962192) (lf 8389615675) (lf 8389615675))) (node (node (lf 6241624093) (lf 16107421726) (lf 6241624093) (lf 6241624093)) (node (lf 137451571470514) (lf 1112516664597741638) (lf 137451571470514) (lf 137451571470514)) (node (lf 1585320401457348640) (lf 1062946276330831898) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 1144052860462170304)) (node (node (lf 1859747) (lf 6346436651858344083484) (lf 1859747) (lf 1859747)) (node (lf 1581121) (lf 7231844327605877866504) (lf 1581121) (lf 1581121)) (node (lf 7047258153) (lf 891800692518862880) (lf 7047258153) (lf 7047258153)) (lf 3375425)))) (node (node (node (node (lf 155655) (lf 3342673) (lf 155655) (lf 155655)) (node (lf 1026919682631024772) (lf 6862972507520915324956) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 12953526433) (lf 8117450172732132589576) (lf 12953526433) (lf 12953526433)) (node (lf 16040960235) (lf 8781641058972081029152) (lf 16040960235) (lf 16040960235))) (node (node (lf 17985536004) (lf 10201686040) (lf 17985536004) (lf 17985536004)) (node (lf 4228259887) (lf 806225706286743560) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 7305757407988951777294) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 999906875724660804) (lf 2023635) (lf 2023635))) (node (node (lf 10330320810210796666888) (lf 1116979578335592478) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 516153) (lf 135800424103968) (lf 516153) (lf 516153)) (node (lf 12839492374438441861204) (lf 882786896194338836) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139105067180221) (lf 8781713149551467921500) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 122606352326807) (lf 105564793733166) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723570745373) (lf 14765416540) (lf 68723570745373) (lf 68723570745373)) (node (lf 13134604255219359170628) (lf 1044943972181000218) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3162383))) (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 26940786663433) (lf 9298113862040845713436) (lf 26940786663433) (lf 26940786663433)) (node (lf 954875284410613892) (lf 120955406614536) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 139104396091565) (lf 108863462883376) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1812111379) (lf 13087703092) (lf 1812111379) (lf 1812111379)) (node (lf 855780697969049742) (lf 1044933528968298504) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1744981) (lf 8191246159524894654478) (lf 1744981) (lf 1744981)) (node (lf 7852433461) (lf 990900775847329862) (lf 7852433461) (lf 7852433461))) (node (node (lf 828750302635262088) (lf 1135024766928781398) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 2023575) (lf 12616958003) (lf 2023575) (lf 2023575)) (node (lf 9298167940976811278492) (lf 1062930883168305172) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 17114816751)) (node (node (lf 53330676293663) (lf 138550948364346) (lf 53330676293663) (lf 53330676293663)) (node (lf 139100905971885) (lf 7231763262812585050120) (lf 139100905971885) (lf 139100905971885)) (node (lf 16443547845) (lf 1062970465587003418) (lf 16443547845) (lf 16443547845)) (lf 3440927))) (node (node (node (lf 1220741) (lf 3309935) (lf 1220741) (lf 1220741)) (node (lf 15637749897) (lf 1080989266169593896) (lf 15637749897) (lf 15637749897)) (node (lf 5436399625) (lf 81373390077966) (lf 5436399625) (lf 5436399625)) (node (lf 132507192090855) (lf 8707854091473201627184) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 117108525670547) (lf 1966147) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607919) (lf 16577052686) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761367) (lf 8560280120191559106574) (lf 1761367) (lf 1761367)) (node (lf 2023655) (lf 8781650087062056714310) (lf 2023655) (lf 2023655))) (node (node (lf 1946378261) (lf 116558702215196) (lf 1946378261) (lf 1946378261)) (node (lf 16711688377) (lf 1062957276212330564) (lf 16711688377) (lf 16711688377)) (node (lf 140202699579551) (lf 990879885126008858) (lf 140202699579551) (lf 140202699579551)) (lf 17114734785)) (node (node (lf 123708011454621) (lf 16644964472) (lf 123708011454621) (lf 123708011454621)) (node (lf 8523341871) (lf 720650709317664776) (lf 8523341871) (lf 8523341871)) (node (lf 9076843046387410583718) (lf 8191201133424225517600) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424565))) (node (node (node (lf 13355901063) (lf 3539321) (lf 13355901063) (lf 13355901063)) (node (lf 4094042157) (lf 7084387492795500675124) (lf 4094042157) (lf 4094042157)) (node (lf 1925325) (lf 8117288046444081840142) (lf 1925325) (lf 1925325)) (node (lf 16175194345) (lf 127555966140476) (lf 16175194345) (lf 16175194345))) (node (node (lf 2080563219) (lf 963877533110681628) (lf 2080563219) (lf 2080563219)) (node (lf 1532083) (lf 107764152565786) (lf 1532083) (lf 1532083)) (node (lf 6107586587) (lf 7305631310497920057364) (lf 6107586587) (lf 6107586587)) (node (lf 16980599019) (lf 1062977062656868432) (lf 16980599019) (lf 16980599019))) (node (node (lf 121508719763613) (lf 94569274638376) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738222026797) (lf 655411) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101321377) (lf 990895278289027098) (lf 15101321377) (lf 15101321377)) (lf 1135043461647171776)) (node (node (lf 12148121763) (lf 8486258964412544385052) (lf 12148121763) (lf 12148121763)) (node (lf 11806208975238779568176) (lf 8191075019440519381000) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 128108608659625) (lf 8560181050895361425440) (lf 128108608659625) (lf 128108608659625)) (lf 3547567)))) (node (node (node (node (lf 548883) (lf 3408215) (lf 548883) (lf 548883)) (node (lf 6912598055) (lf 7084360458003596869660) (lf 6912598055) (lf 6912598055)) (node (lf 581699) (lf 891787498379329544) (lf 581699) (lf 581699)) (node (lf 16846282987) (lf 103365904662576) (lf 16846282987) (lf 16846282987))) (node (node (lf 25840603750407) (lf 13087506460) (lf 25840603750407) (lf 25840603750407)) (node (lf 61027123601455) (lf 806241099449761800) (lf 61027123601455) (lf 61027123601455)) (node (lf 6375989263) (lf 8781496933888400261134) (lf 6375989263) (lf 6375989263)) (node (lf 1859795) (lf 120959433146436) (lf 1859795) (lf 1859795))) (node (node (lf 88520954929301) (lf 837764098019508268) (lf 88520954929301) (lf 88520954929301)) (node (lf 1564857) (lf 1112510064977739808) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441811996) (lf 8560172037099036901396) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 16980549821)) (node (node (lf 122606218043535) (lf 138550143057966) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557187741) (lf 15570722920) (lf 106115557187741) (lf 106115557187741)) (node (lf 15638241507) (lf 120952453726234) (lf 15638241507) (lf 15638241507)) (lf 3326223))) (node (node (node (lf 1597587) (lf 3359079) (lf 1597587) (lf 1597587)) (node (lf 89464347826477860678582280) (lf 9371954881531346681884) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1630279) (lf 130851011411976) (lf 1630279) (lf 1630279)) (node (lf 9298240007368016167116) (lf 11811815472) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14161207443) (lf 12885450816) (lf 14161207443) (lf 14161207443)) (node (lf 8781505959783715618958) (lf 135799215702030) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510330785941) (lf 9530114062) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114357) (lf 1071965570347958342) (lf 16712114357) (lf 16712114357))) (node (node (lf 32437673615379) (lf 1135043458626453624) (lf 32437673615379) (lf 32437673615379)) (node (lf 4362543145) (lf 990895284127760444) (lf 4362543145) (lf 4362543145)) (node (lf 69825498701915) (lf 127553281785876) (lf 69825498701915) (lf 69825498701915)) (lf 17114587327)) (node (node (lf 10625612834976808796184) (lf 123159530176596) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9298023808194401697964) (lf 8707502788712033533960) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 61029808136231) (lf 1071984262045827098) (lf 61029808136231) (lf 61029808136231)) (lf 3424553))) (node (node (node (lf 1006706695) (lf 3391859) (lf 1006706695) (lf 1006706695)) (node (lf 128105521160329) (lf 1080959579623637036) (lf 128105521160329) (lf 128105521160329)) (node (lf 7046995977) (lf 792711602964217870) (lf 7046995977) (lf 7046995977)) (node (lf 140203907735727) (lf 107764756545596) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 99516071190661) (lf 16912572540) (lf 99516071190661) (lf 99516071190661)) (node (lf 864788446912544936) (lf 846775146168942612) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 122609976533143) (lf 8781650056275731136526) (lf 122609976533143) (lf 122609976533143)) (node (lf 1693419988264583224) (lf 14764703824) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 51131384569883) (lf 136349911810076) (lf 51131384569883) (lf 51131384569883)) (node (lf 9150449853405299277976) (lf 108859637760070) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1144037465621446814) (lf 846773490995822618) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 16980517089)) (node (node (lf 8265006124671624773784) (lf 1080949682676662296) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12953575583) (lf 74772159610888) (lf 12953575583) (lf 12953575583)) (node (lf 66527500755045) (lf 7305793446681575456800) (lf 66527500755045) (lf 66527500755045)) (lf 3473719))) (node (node (node (lf 9740061028098481635332) (lf 3391869) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7315365933) (lf 1135039059573309492) (lf 7315365933) (lf 7315365933)) (node (lf 1925339) (lf 8781370833098833657870) (lf 1925339) (lf 1925339)) (node (lf 132507057856689) (lf 8707854098070271393852) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10268893319) (lf 131951864864796) (lf 10268893319) (lf 10268893319)) (node (lf 11363464596172608782356) (lf 16576544794) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 14832853203) (lf 8560009907512451268628) (lf 14832853203) (lf 14832853203)) (node (lf 9372081034554964132026) (lf 127558113624156) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 120958896832669) (lf 136350717116456) (lf 120958896832669) (lf 120958896832669)) (node (lf 33539064504349) (lf 135804450734160) (lf 33539064504349) (lf 33539064504349)) (node (lf 15504023779) (lf 891820483057057818) (lf 15504023779) (lf 15504023779)) (lf 3318163)) (node (node (lf 11611218053) (lf 9371702679952213475356) (lf 11611218053) (lf 11611218053)) (node (lf 11806208974138999439392) (lf 7305703361494888349704) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 136904835899561) (lf 990879885126402080) (lf 136904835899561) (lf 136904835899561)) (lf 3162439)))) (node (node (node (node (lf 1138821) (lf 3277149) (lf 1138821) (lf 1138821)) (node (lf 15503532199) (lf 7822257242551085383708) (lf 15503532199) (lf 15503532199)) (node (lf 1630403) (lf 8707754990291166740488) (lf 1630403) (lf 1630403)) (node (lf 68726792429613) (lf 7305793455477668479024) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1216014783430647814) (lf 13087604776) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 7449468943) (lf 891811141637423112) (lf 7449468943) (lf 7449468943)) (node (lf 5839167571) (lf 8117450176030667472910) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 130855037943876) (lf 2007157) (lf 2007157))) (node (node (lf 101715631349909) (lf 837765197531136046) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564851) (lf 891811144321777712) (lf 1564851) (lf 1564851)) (node (lf 139103322218709) (lf 108861583835156) (lf 139103322218709) (lf 139103322218709)) (lf 139104664527069)) (node (node (lf 999903581619609750) (lf 16107601972) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 103916399599773) (lf 15972810803) (lf 103916399599773) (lf 103916399599773)) (node (lf 134706081112293) (lf 130849266335770) (lf 134706081112293) (lf 134706081112293)) (lf 3490073))) (node (node (node (lf 73733) (lf 3178861) (lf 73733) (lf 73733)) (node (lf 97318121824393) (lf 9298185919634883772444) (lf 97318121824393) (lf 97318121824393)) (node (lf 126458200121538) (lf 8707863076682223829000) (lf 126458200121538) (lf 126458200121538)) (node (lf 9298226494919463764140) (lf 1062946276331094064) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 83417800140907063963435012) (lf 14362894422) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737416622125) (lf 1112492471583473678) (lf 35737416622125) (lf 35737416622125)) (node (lf 134705007206549) (lf 1062927584633421838) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443547829) (lf 129755660517446) (lf 16443547829) (lf 16443547829))) (node (node (lf 10404369013426501156891) (lf 16107372568) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8120639529) (lf 891820490371940420) (lf 8120639529) (lf 8120639529)) (node (lf 69825364451359) (lf 8707854076080038838292) (lf 69825364451359) (lf 69825364451359)) (lf 9408965512754617893054)) (node (node (lf 88521357631641) (lf 16107880534) (lf 88521357631641) (lf 88521357631641)) (node (lf 9298023808193998979228) (lf 6936642379230459625480) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 128108608643271) (lf 96767761055776) (lf 128108608643271) (lf 128108608643271)) (lf 3309867))) (node (node (node (lf 4764852231) (lf 3539315) (lf 4764852231) (lf 4764852231)) (node (lf 7181131821) (lf 9297969755648862617644) (lf 7181131821) (lf 7181131821)) (node (lf 745551) (lf 9529671694) (lf 745551) (lf 745551)) (node (lf 1144046262788374758) (lf 8781532987974186729532) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 6641530511650192507012) (lf 702645109250031640) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1080969475564880040) (lf 9932529684) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1108007568553853078) (lf 792714901499101204) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1121531563521933496) (lf 15972810832) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6241394717) (lf 95668115193886) (lf 6241394717) (lf 6241394717)) (node (lf 138001528627387) (lf 13288529990) (lf 138001528627387) (lf 138001528627387)) (node (lf 53332690051105) (lf 11811553306) (lf 53332690051105) (lf 53332690051105)) (lf 16712081601)) (node (node (lf 1335331) (lf 6862900449926877265948) (lf 1335331) (lf 1335331)) (node (lf 17114325179) (lf 1044909887320178696) (lf 17114325179) (lf 17114325179)) (node (lf 66527500754985) (lf 8191237162221244547104) (lf 66527500754985) (lf 66527500754985)) (lf 3522875))) (node (node (node (lf 83572078723204) (lf 3539325) (lf 83572078723204) (lf 83572078723204)) (node (lf 7315267629) (lf 9150539925943575281722) (lf 7315267629) (lf 7315267629)) (node (lf 14832738501) (lf 792711605111881742) (lf 14832738501) (lf 14832738501)) (node (lf 958563) (lf 108864805060676) (lf 958563) (lf 958563))) (node (node (lf 10671546503) (lf 1134992877333479452) (lf 10671546503) (lf 10671546503)) (node (lf 12685090997) (lf 2023450) (lf 12685090997) (lf 12685090997)) (node (lf 1126021967399051474) (lf 96766955749396) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 68726792364093) (lf 129757271130206) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 18144022454287) (lf 105564659515436) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570860061) (lf 135804584968272) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 999906875724562458) (lf 1876069) (lf 1876069)) (lf 3211529)) (node (node (lf 15369314437) (lf 7084324429206577840156) (lf 15369314437) (lf 15369314437)) (node (lf 12953575585) (lf 7305757404690416893960) (lf 12953575585) (lf 12953575585)) (node (lf 1080992019110461608) (lf 1071944679627030560) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3195211))))) (node (node (node (node (node (lf 155653) (lf 3211601) (lf 155653) (lf 155653)) (node (lf 1026919682631073954) (lf 9150359765465805717532) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 12953559201) (lf 7305793433487435923464) (lf 12953559201) (lf 12953559201)) (node (lf 7449976939) (lf 130852622024736) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171595) (lf 3539327) (lf 1171595) (lf 1171595)) (node (lf 15906349229) (lf 1117024664419237990) (lf 15906349229) (lf 15906349229)) (node (lf 6376005711) (lf 8707655914397899292686) (lf 6376005711) (lf 6376005711)) (node (lf 2007251) (lf 8781541999571487998020) (lf 2007251) (lf 2007251))) (node (node (lf 18143619768341) (lf 864777999202385950) (lf 18143619768341) (lf 18143619768341)) (node (lf 16443220149) (lf 1112496870838009888) (lf 16443220149) (lf 16443220149)) (node (lf 53332555767837) (lf 8560136008302017871892) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599005) (lf 8707863122861712195676) (lf 16980599005) (lf 16980599005))) (node (node (lf 52231030431759) (lf 136350985551916) (lf 52231030431759) (lf 52231030431759)) (node (lf 33538661785629) (lf 135805524607056) (lf 33538661785629) (lf 33538661785629)) (node (lf 64328745918533) (lf 13288128538) (lf 64328745918533) (lf 64328745918533)) (lf 3260685))) (node (node (node (lf 1204359) (lf 3342687) (lf 1204359) (lf 1204359)) (node (lf 15503515783) (lf 8265006121918684200988) (lf 15503515783) (lf 15503515783)) (node (lf 11953940565910645915652) (lf 1044909887320621064) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132507057873069) (lf 8560172052492199690288) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 95668115988618) (lf 11677491246) (lf 95668115988618) (lf 95668115988618)) (node (lf 131403519221903) (lf 12013600776) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134419) (lf 891790796914212878) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 8781695121958818873412) (lf 8389566565) (lf 8389566565))) (node (node (lf 828750302635278484) (lf 954870335869190202) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 2023615) (lf 11812134960) (lf 2023615) (lf 2023615)) (node (lf 9298167940976811344076) (lf 990873288056635412) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 2089087)) (node (node (lf 35736342749213) (lf 125356808634426) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557073053) (lf 1062977067421630568) (lf 106115557073053) (lf 106115557073053)) (node (lf 134706081079493) (lf 15972810778) (lf 134706081079493) (lf 134706081079493)) (lf 3293467))) (node (node (node (lf 10000343173) (lf 3342701) (lf 10000343173) (lf 10000343173)) (node (lf 15637815465) (lf 7822176178857304195102) (lf 15637815465) (lf 15637815465)) (node (lf 7047012421) (lf 7231790287708884205582) (lf 7047012421) (lf 7047012421)) (node (lf 13503584176538450182190) (lf 129754184122416) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 99516071190675) (lf 15302418532) (lf 99516071190675) (lf 99516071190675)) (node (lf 1369129474381414440) (lf 9529876494) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1098995421161226388) (lf 129751902421006) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 974935) (lf 8781641079862801956934) (lf 974935) (lf 974935))) (node (node (lf 2214830107) (lf 98966515908636) (lf 2214830107) (lf 2214830107)) (node (lf 16711622837) (lf 13154312260) (lf 16711622837) (lf 16711622837)) (node (lf 123710025162911) (lf 891800691847462938) (lf 123710025162911) (lf 123710025162911)) (lf 17114800369)) (node (node (lf 123708011454623) (lf 16107995236) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523358271) (lf 8117233999950018412552) (lf 8523358271) (lf 8523358271)) (node (lf 131407143297191) (lf 7305757417884556427296) (lf 131407143297191) (lf 131407143297191)) (lf 3326257))) (node (node (node (lf 10134610055) (lf 3449251) (lf 10134610055) (lf 10134610055)) (node (lf 1342130966965354530) (lf 1080989266438029356) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1486246157188972610) (lf 7305631307199385174030) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 132507192107241) (lf 12617121852) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7822230220957885309060) (lf 878304192388087836) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 417827) (lf 98418102239258) (lf 417827) (lf 417827)) (node (lf 6376087635) (lf 9932324884) (lf 6376087635) (lf 6376087635)) (node (lf 8523833403) (lf 1044957166320730192) (lf 8523833403) (lf 8523833403))) (node (node (lf 85837127663781805736280084) (lf 136350046027806) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 137451705688242) (lf 1062958375723958342) (lf 137451705688242) (lf 137451705688242)) (node (lf 1585320401457250336) (lf 882808885621522458) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 1144052860462039232)) (node (node (lf 11611218083) (lf 6862945485923151052828) (lf 11611218083) (lf 11611218083)) (node (lf 35738356260913) (lf 7305631303900850290696) (lf 35738356260913) (lf 35738356260913)) (node (lf 8121032745) (lf 108862389141536) (lf 8121032745) (lf 8121032745)) (lf 3408193)))) (node (node (node (node (lf 286727) (lf 3391829) (lf 286727) (lf 286727)) (node (lf 1026919682631073924) (lf 8412499009715336232988) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 12953460897) (lf 8191237149027105013768) (lf 12953460897) (lf 12953460897)) (node (lf 15906726115) (lf 8707863089876363362336) (lf 15906726115) (lf 15906726115))) (node (node (lf 17985536028) (lf 13087473688) (lf 17985536028) (lf 17985536028)) (node (lf 3288719375) (lf 98415417704456) (lf 3288719375) (lf 3288719375)) (node (lf 7449731143) (lf 103363622961166) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 1044942872669454404) (lf 2023603) (lf 2023603))) (node (node (lf 10330428900450345598996) (lf 1134993976845107230) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 466967) (lf 10737836064) (lf 466967) (lf 466967)) (node (lf 12839366271999406669852) (lf 107762072190996) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067049149) (lf 8781695136252470034526) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 105014166282383) (lf 123156980039726) (lf 105014166282383) (lf 105014166282383)) (node (lf 95509714816837451367415836) (lf 14898937907) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 13134604257418583777348) (lf 1062958370958917658) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3211535))) (node (node (node (lf 1335435) (lf 3539297) (lf 1335435) (lf 1335435)) (node (lf 57727649128457) (lf 8265105201110486532124) (lf 57727649128457) (lf 57727649128457)) (node (lf 1026932878448541828) (lf 122054918258696) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132507057627309) (lf 8117459201921619902512) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5570207763) (lf 12483387450) (lf 5570207763) (lf 5570207763)) (node (lf 1071961176731410598) (lf 1112516660436992008) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 51132995510293) (lf 8560181040999756775438) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980582645) (lf 999907975236288582) (lf 16980582645) (lf 16980582645))) (node (node (lf 32437673631771) (lf 1135030264486920288) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653869361316282518) (lf 12617932860) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298154428528259072156) (lf 1071938082557263892) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 17114816735)) (node (node (lf 35736342732825) (lf 139650460008506) (lf 35736342732825) (lf 35736342732825)) (node (lf 139100905971869) (lf 639585919246123016) (lf 139100905971869) (lf 139100905971869)) (node (lf 9003074085041039229124) (lf 1071977664975962138) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3211553))) (node (node (node (lf 13221666949) (lf 3342703) (lf 13221666949) (lf 13221666949)) (node (lf 101716705222793) (lf 1080990365681238056) (lf 101716705222793) (lf 101716705222793)) (node (lf 7047012361) (lf 8559955861018387841038) (lf 7047012361) (lf 7047012361)) (node (lf 132507192090799) (lf 8560289146082511536176) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117110136283283) (lf 1966275) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751766697) (lf 1044933529370951694) (lf 106114751766697) (lf 106114751766697)) (node (lf 12618104422856248672278) (lf 8707854072781503954958) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023639) (lf 8707908146763358076998) (lf 2023639) (lf 2023639))) (node (node (lf 51129237069845) (lf 123155772080156) (lf 51129237069845) (lf 51129237069845)) (node (lf 12416524441) (lf 1071964475467087940) (lf 12416524441) (lf 12416524441)) (node (lf 1144037465621479638) (lf 1044923081459761178) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 16980582641)) (node (node (lf 123708011454617) (lf 6346382606463792283672) (lf 123708011454617) (lf 123708011454617)) (node (lf 8523341855) (lf 846751500763086856) (lf 8523341855) (lf 8523341855)) (node (lf 9076870068535266164902) (lf 8560136014899087638560) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522869))) (node (node (node (lf 13356032135) (lf 3187075) (lf 13356032135) (lf 13356032135)) (node (lf 401453) (lf 1080966177230372916) (lf 401453) (lf 401453)) (node (lf 1679499) (lf 8191075022739054264334) (lf 1679499) (lf 1679499)) (node (lf 132507192074417) (lf 129754989428796) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5838725143) (lf 1008913529384468508) (lf 5838725143) (lf 5838725143)) (node (lf 1466531) (lf 135802839924762) (lf 1466531) (lf 1466531)) (node (lf 8255135771) (lf 720657309608706068) (lf 8255135771) (lf 8255135771)) (node (lf 16980599003) (lf 1071984262045827152) (lf 16980599003) (lf 16980599003))) (node (node (lf 121508719730837) (lf 102265856147496) (lf 121508719730837) (lf 121508719730837)) (node (lf 35738222026781) (lf 1466448) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101304993) (lf 1044938474622779418) (lf 15101304993) (lf 15101304993)) (lf 3162371)) (node (node (lf 15369347235) (lf 1080956280014962716) (lf 15369347235) (lf 15369347235)) (node (lf 11806208975238779568160) (lf 8560009900915381501960) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 136905372803303) (lf 8707755003485306273824) (lf 136905372803303) (lf 136905372803303)) (lf 3227973)))) (node (node (node (node (lf 548899) (lf 3490139) (lf 548899) (lf 548899)) (node (lf 11342766243) (lf 9150395794262824747036) (lf 11342766243) (lf 11342766243)) (node (lf 680003) (lf 108860778528776) (lf 680003) (lf 680003)) (node (lf 1126030764565946594) (lf 8117414165925346115632) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 43433863536647) (lf 10604339230) (lf 43433863536647) (lf 43433863536647)) (node (lf 61026184060943) (lf 846775145363636232) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449731087) (lf 7305793436785970806798) (lf 7449731087) (lf 7449731087)) (node (lf 1859763) (lf 122058944790596) (lf 1859763) (lf 1859763))) (node (node (lf 84122774184073) (lf 131952939196460) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515687) (lf 1044933530578911264) (lf 1515687) (lf 1515687)) (node (lf 123709890978005) (lf 8707745989688981749780) (lf 123709890978005) (lf 123709890978005)) (lf 16980484317)) (node (node (lf 122608365592719) (lf 139649654702126) (lf 122608365592719) (lf 122608365592719)) (node (lf 103916399665325) (lf 15570231400) (lf 103916399665325) (lf 103916399665325)) (node (lf 130307497681093) (lf 122052099571738) (lf 130307497681093) (lf 130307497681093)) (lf 3178773))) (node (node (node (lf 1597603) (lf 3408231) (lf 1597603) (lf 1597603)) (node (lf 11879653543) (lf 8486529180390187106332) (lf 11879653543) (lf 11879653543)) (node (lf 6912925767) (lf 8191345235418162102280) (lf 6912925767) (lf 6912925767)) (node (lf 9298240007368016167084) (lf 990888681219424304) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 945853788350218387) (lf 13087801408) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1071961176664227982) (lf 806232303759261710) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 117112149942421) (lf 990869989521752078) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980549845) (lf 120959567364166) (lf 16980549845) (lf 16980549845))) (node (node (lf 50029859659795) (lf 85772107743256) (lf 50029859659795) (lf 50029859659795)) (node (lf 4362543129) (lf 1112510066856788028) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701911) (lf 129752305074196) (lf 69825498701911) (lf 69825498701911)) (lf 140204578824415)) (node (node (lf 10625756950164884652056) (lf 16107864148) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9298023808194401697948) (lf 8781289765007005958152) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 108203214782563847118798886) (lf 1071986461069115418) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457321))) (node (node (node (lf 4764803079) (lf 3424627) (lf 4764803079) (lf 4764803079)) (node (lf 8560118009301034123400) (lf 6862999537914772619308) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7047094281) (lf 882783596853805070) (lf 7047094281) (lf 7047094281)) (node (lf 131407411994799) (lf 8117450201319434911804) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 117108257235077) (lf 16913031292) (lf 117108257235077) (lf 117108257235077)) (node (lf 8855301943827497320616) (lf 882803943187972116) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1108007568553951430) (lf 8781695092272004923406) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13872496543863466164280) (lf 14898937936) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2214830101) (lf 138548935098396) (lf 2214830101) (lf 2214830101)) (node (lf 1531963) (lf 135802974240838) (lf 1531963) (lf 1531963)) (node (lf 1144036915530088606) (lf 882802288551657498) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 16980517057)) (node (node (lf 1008911880453079196) (lf 8412490000317058220056) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 17114341567) (lf 9127018504) (lf 17114341567) (lf 17114341567)) (node (lf 7047274597) (lf 882793493264105504) (lf 7047274597) (lf 7047274597)) (lf 3359035))) (node (node (node (lf 92919001325703) (lf 3416479) (lf 92919001325703) (lf 92919001325703)) (node (lf 892973) (lf 1080969476167958586) (lf 892973) (lf 892973)) (node (lf 1794187) (lf 6936768483318561112078) (lf 1794187) (lf 1794187)) (node (lf 16175177905) (lf 8781641074365243818044) (lf 16175177905) (lf 16175177905))) (node (node (lf 14429659287) (lf 131954482839580) (lf 14429659287) (lf 14429659287)) (node (lf 11363716799950966136882) (lf 417818) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16846135515) (lf 7231916391796985692180) (lf 16846135515) (lf 16846135515)) (node (lf 2072701) (lf 129757136912476) (lf 2072701) (lf 2072701))) (node (node (lf 120958896808084) (lf 95669054717996) (lf 120958896808084) (lf 120958896808084)) (node (lf 68723570860085) (lf 122052099571763) (lf 68723570860085) (lf 68723570860085)) (node (lf 15772475619) (lf 107757508788250) (lf 15772475619) (lf 15772475619)) (lf 3514795)) (node (node (lf 15369347241) (lf 6420241642551826022428) (lf 15369347241) (lf 15369347241)) (node (lf 106115691421873) (lf 792708306576998408) (lf 106115691421873) (lf 106115691421873)) (node (lf 136905372803241) (lf 999887084515360800) (lf 136905372803241) (lf 136905372803241)) (lf 3424585)))) (node (node (node (node (lf 1204357) (lf 3293533) (lf 1204357) (lf 1204357)) (node (lf 11745419427) (lf 8264979100320919928860) (lf 11745419427) (lf 11745419427)) (node (lf 1728707) (lf 8781541966586139164680) (lf 1728707) (lf 1728707)) (node (lf 1639370194860933164) (lf 882802289357127728) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1216014783430770703) (lf 11543863340) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 97318524477583) (lf 891787500996575240) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430150867) (lf 8191237152325639897102) (lf 14430150867) (lf 14430150867)) (node (lf 8389599349) (lf 8560280149878373056580) (lf 8389599349) (lf 8389599349))) (node (node (lf 101715094446217) (lf 131953073414190) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466535) (lf 98418102501424) (lf 1466535) (lf 1466535)) (node (lf 123709890928797) (lf 8560181044298291658772) (lf 123709890928797) (lf 123709890928797)) (lf 139104664527037)) (node (node (lf 999903581619609742) (lf 138550545711156) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 139100906021021) (lf 15973376110) (lf 139100906021021) (lf 139100906021021)) (node (lf 130307766132933) (lf 14764703770) (lf 130307766132933) (lf 130307766132933)) (lf 3522841))) (node (node (node (lf 1409359877) (lf 3195245) (lf 1409359877) (lf 1409359877)) (node (lf 128104984289447) (lf 1080990364875931676) (lf 128104984289447) (lf 128104984289447)) (node (lf 117661100425350) (lf 8781650052977196253192) (lf 117661100425350) (lf 117661100425350)) (node (lf 9298240007367613317292) (lf 1071953475720052784) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 83418980732527781374738436) (lf 15033524320) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737416622121) (lf 882803942785318926) (lf 35737416622121) (lf 35737416622121)) (node (lf 134704470204565) (lf 1071934784022380558) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443416757) (lf 130855172161606) (lf 16443416757) (lf 16443416757))) (node (node (lf 10404369013426366930962) (lf 86871887822876) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8120639513) (lf 1112497972765573188) (lf 8120639513) (lf 8120639513)) (node (lf 69825364418591) (lf 8781650059574266019860) (lf 69825364418591) (lf 69825364418591)) (lf 17114833145)) (node (node (lf 106113677910173) (lf 139652339056726) (lf 106113677910173) (lf 106113677910173)) (node (lf 1564735) (lf 7231790284410349322248) (lf 1564735) (lf 1564735)) (node (lf 131407277777095) (lf 8117360113933724549152) (lf 131407277777095) (lf 131407277777095)) (lf 3326251))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (node (lf 3959808035) (lf 7084387488397454164012) (lf 3959808035) (lf 3959808035)) (node (lf 876623) (lf 1044913185855062030) (lf 876623) (lf 876623)) (node (lf 1080995317913796782) (lf 108864268189756) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7822122132367603810436) (lf 878288799225069596) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1080969475564863656) (lf 12013699092) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 9076798001593970114710) (lf 846758097832853524) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523849851) (lf 999920069864292432) (lf 8523849851) (lf 8523849851))) (node (node (lf 51131384602653) (lf 102265185058846) (lf 51131384602653) (lf 51131384602653)) (node (lf 104466222637234) (lf 16577511494) (lf 104466222637234) (lf 104466222637234)) (node (lf 53332689952801) (lf 990888681219162138) (lf 53332689952801) (lf 53332689952801)) (lf 16711950529)) (node (node (lf 319523) (lf 7895918118056491204636) (lf 319523) (lf 319523)) (node (lf 12819226783) (lf 1062924286098096136) (lf 12819226783) (lf 12819226783)) (node (lf 7047274537) (lf 8560172043696106668064) (lf 7047274537) (lf 7047274537)) (lf 3277117))) (node (node (node (lf 92368171745412) (lf 3359103) (lf 92368171745412) (lf 92368171745412)) (node (lf 7315365933) (lf 1135039059975962682) (lf 7315365933) (lf 7315365933)) (node (lf 15906480325) (lf 96766553096206) (lf 15906480325) (lf 15906480325)) (node (lf 111830139851395718072385586) (lf 8117459212916736180292) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429708439) (lf 1135014318951071772) (lf 14429708439) (lf 14429708439)) (node (lf 103916265447573) (lf 135804450734106) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810525) (lf 8707655917696434176020) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675347516) (lf 130856782774366) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 52229017165851) (lf 116559775957036) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738221977645) (lf 127555362160720) (lf 35738221977645) (lf 35738221977645)) (node (lf 59930430972003) (lf 1044942872669356058) (lf 59930430972003) (lf 59930430972003)) (lf 3227913)) (node (node (lf 12148121733) (lf 7822194192156302082076) (lf 12148121733) (lf 12148121733)) (node (lf 106115557171377) (lf 103363220307976) (lf 106115557171377) (lf 106115557171377)) (node (lf 1117020816129425576) (lf 120957017227296) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3260747))))) (node (node (node (node (node (lf 286725) (lf 3260753) (lf 286725) (lf 286725)) (node (lf 1026915284316078212) (lf 9297933718055750565916) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 106115288670369) (lf 882780299124572168) (lf 106115288670369) (lf 106115288670369)) (node (lf 893035) (lf 8560280130087163756576) (lf 893035) (lf 893035))) (node (node (lf 3020136453) (lf 1138755) (lf 3020136453) (lf 3020136453)) (node (lf 129754989985965) (lf 1466487) (lf 129754989985965) (lf 129754989985965)) (node (lf 7449747535) (lf 8781442890692871716878) (lf 7449747535) (lf 7449747535)) (node (lf 2007219) (lf 13153992772) (lf 2007219) (lf 2007219))) (node (node (lf 18143619751945) (lf 1008893187278503966) (lf 18143619751945) (lf 18143619751945)) (node (lf 16443154581) (lf 891811143248035872) (lf 16443154581) (lf 16443154581)) (node (lf 68725987057693) (lf 8707709960891962720276) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980598973) (lf 8781650099156684619868) (lf 16980598973) (lf 16980598973))) (node (node (lf 86441664369572614550765582) (lf 98967723868206) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 68723570810925) (lf 130849266335795) (lf 68723570810925) (lf 68723570810925)) (node (lf 13134604257418583777378) (lf 990900775847247898) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3293453))) (node (node (node (lf 1335431) (lf 3440993) (lf 1335431) (lf 1335431)) (node (lf 8486285992611741450374) (lf 9298023790048298139676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125908377247941) (lf 1062924286098538504) (lf 125908377247941) (lf 125908377247941)) (node (lf 132507057823949) (lf 8781532981377116962864) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 783713206178758790) (lf 13087653934) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403384938639) (lf 16577003528) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698569875) (lf 108861181181966) (lf 14698569875) (lf 14698569875)) (node (lf 8389566549) (lf 8781713136357328388164) (lf 8389566549) (lf 8389566549))) (node (node (lf 828746454143238280) (lf 1135009370007896122) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1368215) (lf 16577331248) (lf 1368215) (lf 1368215)) (node (lf 8265136760400524181660) (lf 999880487445594132) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 14093884496544902529086)) (node (node (lf 35736342749209) (lf 16107651130) (lf 35736342749209) (lf 35736342749209)) (node (lf 139101174472877) (lf 5903597689503081414664) (lf 139101174472877) (lf 139101174472877)) (node (lf 16443613413) (lf 999920069864292378) (lf 16443613413) (lf 16443613413)) (lf 3326235))) (node (node (node (lf 1122437) (lf 3211631) (lf 1122437) (lf 1122437)) (node (lf 12416524425) (lf 9150539910550412492830) (lf 12416524425) (lf 12416524425)) (node (lf 4765294601) (lf 7305577264003856629774) (lf 4765294601) (lf 4765294601)) (node (lf 13503516619794991923246) (lf 130853695766576) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 117108257235091) (lf 15436636262) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751783085) (lf 12013649934) (lf 106114751783085) (lf 106114751783085)) (node (lf 9003002017000365523092) (lf 130851414065166) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2040055) (lf 8560289158177139441734) (lf 2040055) (lf 2040055))) (node (node (lf 33537319477275) (lf 102265050841116) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953526441) (lf 999906881429028932) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862815) (lf 87966299193370) (lf 140202833862815) (lf 140202833862815)) (lf 17114800321)) (node (node (lf 106113677893785) (lf 139653278580836) (lf 106113677893785) (lf 106113677893785)) (node (lf 4228341791) (lf 8707529810309797806088) (lf 4228341791) (lf 4228341791)) (node (lf 9076870068535266394310) (lf 103364830920736) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375413))) (node (node (node (lf 11208351879) (lf 3473785) (lf 11208351879) (lf 11208351879)) (node (lf 1342130966965370914) (lf 1080990365949673516) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1679555) (lf 720654011073822734) (lf 1679555) (lf 1679555)) (node (lf 16175194349) (lf 120958896275516) (lf 16175194349) (lf 16175194349))) (node (node (lf 2080579607) (lf 864776899690758172) (lf 2080579607) (lf 2080579607)) (node (lf 417811) (lf 103366105989146) (lf 417811) (lf 417811)) (node (lf 8255168603) (lf 990873288056193044) (lf 8255168603) (lf 8255168603)) (node (lf 8255135803) (lf 1062971565098647632) (lf 8255135803) (lf 8255135803))) (node (node (lf 103914654638229) (lf 138549069316126) (lf 103914654638229) (lf 103914654638229)) (node (lf 1548349) (lf 1112518863621029958) (lf 1548349) (lf 1548349)) (node (lf 15101321437) (lf 891816085010481178) (lf 15101321437) (lf 15101321437)) (lf 1144052859925168320)) (node (node (lf 12148088995) (lf 8264898035527627112476) (lf 12148088995) (lf 12148088995)) (node (lf 35738222010417) (lf 87970057289736) (lf 35738222010417) (lf 35738222010417)) (node (lf 132506789404901) (lf 8117459193125526880288) (lf 132506789404901) (lf 132506789404901)) (lf 3440961)))) (node (node (node (node (lf 548871) (lf 3490133) (lf 548871) (lf 548871)) (node (lf 3154452519) (lf 9297942725255005323292) (lf 3154452519) (lf 3154452519)) (node (lf 7121298999747529801888) (lf 8707745983091911983112) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16846266603) (lf 8781650066171335786528) (lf 16846266603) (lf 16846266603))) (node (node (lf 147337511141380) (lf 10470121500) (lf 147337511141380) (lf 147337511141380)) (node (lf 7449485359) (lf 806232303356608520) (lf 7449485359) (lf 7449485359)) (node (lf 5302181903) (lf 8117414147233648443406) (lf 5302181903) (lf 5302181903)) (node (lf 2056419) (lf 1062957271447371844) (lf 2056419) (lf 2056419))) (node (node (lf 10330428896601853558792) (lf 1135014319085289502) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 93696104730989123072213014) (lf 12013797408) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492374438441861148) (lf 8117450179329202356244) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980549869) (lf 8781713150650979549278) (lf 16980549869) (lf 16980549869))) (node (node (lf 122606352326799) (lf 16107552814) (lf 122606352326799) (lf 122606352326799)) (node (lf 95509714830349899516968988) (lf 16577708126) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 130307766132963) (lf 1071965570347876378) (lf 130307766132963) (lf 130307766132963)) (lf 3260687))) (node (node (node (lf 1597579) (lf 3391845) (lf 1597579) (lf 1597579)) (node (lf 10920940896786848227366) (lf 9371909845535072895004) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1026937276495052932) (lf 127552476479496) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 139104127590605) (lf 8191246178216592326704) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10134659219) (lf 13087752250) (lf 10134659219) (lf 10134659219)) (node (lf 1071953480082833550) (lf 1062947927477813256) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12544308438262509879316) (lf 8707754993589701623822) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712114405) (lf 1044943972181082182) (lf 16712114405) (lf 16712114405))) (node (node (lf 50029859676187) (lf 1135032463510175844) (lf 50029859676187) (lf 50029859676187)) (node (lf 4362543157) (lf 12617441340) (lf 4362543157) (lf 4362543157)) (node (lf 9298167940976408625308) (lf 120956211920916) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 17114718431)) (node (node (lf 53330676293661) (lf 16107700288) (lf 53330676293661) (lf 53330676293661)) (node (lf 139100905906333) (lf 78074452492296) (lf 139100905906333) (lf 139100905906333)) (node (lf 1892455) (lf 1071978764487606298) (lf 1892455) (lf 1892455)) (lf 3277089))) (node (node (node (lf 1613957) (lf 3482023) (lf 1613957) (lf 1613957)) (node (lf 128105521225897) (lf 1117024660258488360) (lf 128105521225897) (lf 128105521225897)) (node (lf 7047094341) (lf 8707529813608332689422) (lf 7047094341) (lf 7047094341)) (node (lf 140203907735783) (lf 8707863098672456384560) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 99516339658901) (lf 16644137080) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607917) (lf 1071955127135223822) (lf 132504104607917) (lf 132504104607917)) (node (lf 122609976631495) (lf 8781641049076476379150) (lf 122609976631495) (lf 122609976631495)) (node (lf 2039929) (lf 8781695123058330501190) (lf 2039929) (lf 2039929))) (node (node (lf 4093878299) (lf 125354795368476) (lf 4093878299) (lf 4093878299)) (node (lf 16711622825) (lf 108857020432435) (lf 16711622825) (lf 16711622825)) (node (lf 1008928926708973726) (lf 1062937480237678618) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 16980582625)) (node (node (lf 864779649745649816) (lf 7822122132363240767512) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12953575611) (lf 882780298318921736) (lf 12953575611) (lf 12953575611)) (node (lf 9076870067985174806694) (lf 8707709967489032486944) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359031))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 7315267629) (lf 9297996781644673400884) (lf 7315267629) (lf 7315267629)) (node (lf 1794243) (lf 8560009904213916385294) (lf 1794243) (lf 1794243)) (node (lf 16175194289) (lf 130854501072956) (lf 16175194289) (lf 16175194289))) (node (node (lf 10268893331) (lf 1026927927893983260) (lf 10268893331) (lf 10268893331)) (node (lf 1466515) (lf 108863664209946) (lf 1466515) (lf 1466515)) (node (lf 104576584825608357357961242) (lf 87970862596116) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598971) (lf 1071986461069115472) (lf 16980598971) (lf 16980598971))) (node (node (lf 103364831715476) (lf 126455112319016) (lf 103364831715476) (lf 103364831715476)) (node (lf 68723839311931) (lf 974928) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709958095008) (lf 1062952873400696858) (lf 123709958095008) (lf 123709958095008)) (lf 3227907)) (node (node (lf 15369412771) (lf 9150341751067296202780) (lf 15369412771) (lf 15369412771)) (node (lf 11806208975238779502624) (lf 8707583853505326350344) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 132506789404841) (lf 8781541979780278698016) (lf 132506789404841) (lf 132506789404841)) (lf 3260741)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178845) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11745435815) (lf 9297969746852769595420) (lf 11745435815) (lf 11745435815)) (node (lf 811075) (lf 8117459179931387346952) (lf 811075) (lf 811075)) (node (lf 1941613) (lf 8191201142220318539824) (lf 1941613) (lf 1941613))) (node (node (lf 1215997190170861574) (lf 13087522846) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 3154436111) (lf 882803942382665736) (lf 3154436111) (lf 3154436111)) (node (lf 6510223439) (lf 882783597659455502) (lf 6510223439) (lf 6510223439)) (node (lf 1728691) (lf 127556503011396) (lf 1728691) (lf 1728691))) (node (node (lf 88520954929289) (lf 131952938606636) (lf 88520954929289) (lf 88520954929289)) (node (lf 1515671) (lf 1112518861070893088) (lf 1515671) (lf 1515671)) (node (lf 121510733455517) (lf 8781532965983954173972) (lf 121510733455517) (lf 121510733455517)) (lf 16980484285)) (node (node (lf 855771900802154638) (lf 102266661453876) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 103916399665309) (lf 16577790056) (lf 103916399665309) (lf 103916399665309)) (node (lf 15906676963) (lf 127550328799258) (lf 15906676963) (lf 15906676963)) (lf 3227925))) (node (node (node (lf 7158066364012550996100) (lf 3424615) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766217) (lf 1080989265364287516) (lf 11342766217) (lf 11342766217)) (node (lf 98531217821735768159698950) (lf 8707854069482969071624) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8855504637150434525356) (lf 999895880608383024) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1220629) (lf 14228217940) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 806241099852414990) (lf 1450033) (lf 1450033)) (node (lf 134705007206597) (lf 999877188910710798) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549813) (lf 122059079008326) (lf 16980549813) (lf 16980549813))) (node (node (lf 10404224882845128286226) (lf 94568200896536) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8120705081) (lf 1112516663926652988) (lf 8120705081) (lf 8120705081)) (node (lf 53332690001951) (lf 130851816718356) (lf 53332690001951) (lf 53332690001951)) (lf 140204578824383)) (node (node (lf 10625756967207516225564) (lf 138552693194836) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9298023808194401632412) (lf 5903624711100845686792) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 108203214755541699262988326) (lf 6936768493214165762080) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3162411))) (node (node (node (lf 1543626759) (lf 3473779) (lf 1543626759) (lf 1543626759)) (node (lf 3959808045) (lf 7084360466799689891884) (lf 3959808045) (lf 3959808045)) (node (lf 1477237857751449668) (lf 891790796242763790) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 140203773485231) (lf 8560172059089269456956) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117110136316053) (lf 17046790270) (lf 117110136316053) (lf 117110136316053)) (node (lf 1080961229026328744) (lf 891811142442729492) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1108007568553951382) (lf 8781713106670514438158) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114409) (lf 15570108496) (lf 16712114409) (lf 16712114409))) (node (node (lf 51129505521685) (lf 139648446742556) (lf 51129505521685) (lf 51129505521685)) (node (lf 4094124059) (lf 13288128563) (lf 4094124059) (lf 4094124059)) (node (lf 1843297) (lf 891809487940616218) (lf 1843297) (lf 1843297)) (lf 16980385985)) (node (node (lf 1008911880453079192) (lf 1080958478769815576) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12819325103) (lf 990866690986426376) (lf 12819325103) (lf 12819325103)) (node (lf 57731273498665) (lf 107762877497376) (lf 57731273498665) (lf 57731273498665)) (lf 3391803))) (node (node (node (lf 92919001325701) (lf 3441021) (lf 92919001325701) (lf 92919001325701)) (node (lf 4094042157) (lf 8412670162993851039802) (lf 4094042157) (lf 4094042157)) (node (lf 1925259) (lf 7231916388498450808846) (lf 1925259) (lf 1925259)) (node (lf 16175145137) (lf 8707908141265799938108) (lf 16175145137) (lf 16175145137))) (node (node (lf 10671546515) (lf 1116978478823964700) (lf 10671546515) (lf 10671546515)) (node (lf 93091568025198314593337364) (lf 1466394) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967070931) (lf 7305703368091958116372) (lf 14967070931) (lf 14967070931)) (node (lf 68727732019293) (lf 130856648556636) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 990895282853224596) (lf 98967589650476) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 33539064438813) (lf 122057803939920) (lf 33539064438813) (lf 33539064438813)) (node (lf 15504007331) (lf 13153894426) (lf 15504007331) (lf 15504007331)) (lf 3547567)) (node (node (lf 12148088965) (lf 6641602571436743295004) (lf 12148088965) (lf 12148088965)) (node (lf 106115691323553) (lf 96766150443016) (lf 106115691323553) (lf 106115691323553)) (node (lf 1117024664621465828) (lf 1044923081460154400) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3539273)))) (node (node (node (node (lf 1335429) (lf 3342685) (lf 1335429) (lf 1335429)) (node (lf 15503515811) (lf 8412553052910864777244) (lf 15503515811) (lf 15503515811)) (node (lf 1859779) (lf 9127460872) (lf 1859779) (lf 1859779)) (node (lf 1639378441399517228) (lf 107763951239216) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 9961593105864873598982) (lf 11543273516) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 131403519221927) (lf 74772159815688) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698586323) (lf 8560172033800502018062) (lf 14698586323) (lf 14698586323)) (node (lf 8121131109) (lf 8560289157077627813956) (lf 8121131109) (lf 8121131109))) (node (node (lf 101715631349897) (lf 1135014320159031342) (lf 101715631349897) (lf 101715631349897)) (node (lf 1466519) (lf 135801497845808) (lf 1466519) (lf 1466519)) (node (lf 123709890863261) (lf 8707754996888236507156) (lf 123709890863261) (lf 123709890863261)) (lf 139104664395965)) (node (node (lf 8191210140627843072142) (lf 105565599039546) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115557138605) (lf 16577839214) (lf 106115557138605) (lf 106115557138605)) (node (lf 15906709733) (lf 14898937882) (lf 15906709733) (lf 15906709733)) (lf 3162395))) (node (node (node (lf 172037) (lf 3244397) (lf 172037) (lf 172037)) (node (lf 128104447402121) (lf 9150620974244193681436) (lf 128104447402121) (lf 128104447402121)) (node (lf 126457193447558) (lf 8781695088973470040072) (lf 126457193447558) (lf 126457193447558)) (node (lf 1957999) (lf 120958090969136) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840616371656237074) (lf 15033172035) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 35737416605737) (lf 1112497969141694478) (lf 35737416605737) (lf 35737416605737)) (node (lf 1098999269653364932) (lf 120955809267726) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 991351) (lf 8191345269503022563398) (lf 991351) (lf 991351))) (node (node (lf 10404369013426501148690) (lf 92369446043676) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12953526453) (lf 107764152664132) (lf 12953526453) (lf 12953526453)) (node (lf 105784551419033653416149022) (lf 8707908119275567382548) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 17114833137)) (node (node (lf 123705863954589) (lf 16107962464) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362592315) (lf 7305577260705321746440) (lf 4362592315) (lf 4362592315)) (node (lf 131407277777063) (lf 8191147090228696973344) (lf 131407277777063) (lf 131407277777063)) (lf 3178801))) (node (node (node (lf 10134560903) (lf 3375481) (lf 10134560903) (lf 10134560903)) (node (lf 1342104577880981538) (lf 9297996777246626889772) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 745539) (lf 6493974567954688507918) (lf 745539) (lf 745539)) (node (lf 1144046262788374702) (lf 8117459208518689669180) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 7822230220957885309074) (lf 774704907143184412) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466419) (lf 9933086740) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 882786895388688404) (lf 1794139) (lf 1794139)) (node (lf 8389615723) (lf 1044956066809086032) (lf 8389615723) (lf 8389615723))) (node (node (lf 4093878293) (lf 117658348077086) (lf 4093878293) (lf 4093878293)) (node (lf 1126004373065261234) (lf 990900781685899334) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332555735073) (lf 999895880608120858) (lf 53332555735073) (lf 53332555735073)) (lf 16175079617)) (node (node (lf 811043) (lf 8264852999531353325596) (lf 811043) (lf 811043)) (node (lf 17114325167) (lf 1071931485487054856) (lf 17114325167) (lf 17114325167)) (node (lf 8121032805) (lf 8707745996286051516448) (lf 8121032805) (lf 8121032805)) (lf 3309885))) (node (node (node (lf 756688309476966532) (lf 3383707) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12685025453) (lf 1135039060378615872) (lf 12685025453) (lf 12685025453)) (node (lf 15906611405) (lf 8117360104038119899150) (lf 15906611405) (lf 15906611405)) (node (lf 2023669) (lf 8191246189211708604484) (lf 2023669) (lf 2023669))) (node (node (lf 14429642887) (lf 1144021518205829148) (lf 14429642887) (lf 14429642887)) (node (lf 12416622741) (lf 1112485875721568288) (lf 12416622741) (lf 12416622741)) (node (lf 68725987057755) (lf 7231970434992514236436) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020088513050675216444) (lf 129757942218856) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 52229017165839) (lf 123156845821996) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738221977629) (lf 129749620490291) (lf 35738221977629) (lf 35738221977629)) (node (lf 59930162520133) (lf 1062957271447273498) (lf 59930162520133) (lf 59930162520133)) (lf 3178765)) (node (node (lf 15369412781) (lf 8264916049926136627228) (lf 15369412781) (lf 15369412781)) (node (lf 12953559225) (lf 8117414143935113560072) (lf 12953559225) (lf 12953559225)) (node (lf 1117024664621465768) (lf 122056528871456) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3293515))))) (node (node (node (node (node (lf 548869) (lf 3293521) (lf 548869) (lf 548869)) (node (lf 1026919682362589316) (lf 9371720694350722990108) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 12953526449) (lf 107761266884616) (lf 12953526449) (lf 12953526449)) (node (lf 909419) (lf 8707854082677108604960) (lf 909419) (lf 909419))) (node (node (lf 17985404932) (lf 85771235647516) (lf 17985404932) (lf 17985404932)) (node (lf 1433647) (lf 806222407751811080) (lf 1433647) (lf 1433647)) (node (lf 5436465167) (lf 7231970431693979353102) (lf 5436465167) (lf 5436465167)) (node (lf 2056439) (lf 990899676335702084) (lf 2056439) (lf 2056439))) (node (node (lf 31338296188949) (lf 131951999672350) (lf 31338296188949) (lf 31338296188949)) (node (lf 9002857885867424759956) (lf 98417028759584) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 68725718556701) (lf 7305793440084505690132) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067180253) (lf 8707908158857985982556) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 88521357582479) (lf 102266258800686) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570810909) (lf 130849870561360) (lf 68723570810909) (lf 68723570810909)) (node (lf 13134568226422340206660) (lf 999907975236206618) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3326221))) (node (node (node (lf 1597575) (lf 3490145) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 8412670146501176623132) (lf 1384489) (lf 1384489)) (node (lf 1026937276964839618) (lf 1071931485487497224) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 132507057823917) (lf 891809488611885104) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1204243) (lf 12080734260) (lf 1204243) (lf 1204243)) (node (lf 131404458745999) (lf 990890333439754248) (lf 131404458745999) (lf 131404458745999)) (node (lf 8043744303020015894674) (lf 8117459183229922230286) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566517) (lf 13288210502) (lf 8389566517) (lf 8389566517))) (node (node (lf 828750302635278472) (lf 1135014320964337722) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2023591) (lf 1044933531652653104) (lf 2023591) (lf 2023591)) (node (lf 9298167940976811344028) (lf 1044916484390387732) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 14093884496544902398014)) (node (node (lf 53328528793625) (lf 136351925076026) (lf 53328528793625) (lf 53328528793625)) (node (lf 103915996946589) (lf 6936615357632695353352) (lf 103915996946589) (lf 103915996946589)) (node (lf 15906676933) (lf 1044956066809085978) (lf 15906676933) (lf 15906676933)) (lf 3490077))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (node (lf 15637881001) (lf 7822257249148155150376) (lf 15637881001) (lf 15637881001)) (node (lf 7047094343) (lf 666610815545278478) (lf 7047094343) (lf 7047094343)) (node (lf 13503584176538449985582) (lf 8191345257408394657840) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 99516339626131) (lf 1966219) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030849705) (lf 9530433550) (lf 132503030849705) (lf 132503030849705)) (node (lf 1098999269653250196) (lf 8191345238716696985614) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2089207) (lf 8707863110767084290118) (lf 2089207) (lf 2089207))) (node (node (lf 51129505521691) (lf 105563585773596) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953526425) (lf 1044942877702815812) (lf 12953526425) (lf 12953526425)) (node (lf 122610245099679) (lf 10737680410) (lf 122610245099679) (lf 122610245099679)) (lf 17114734817)) (node (node (lf 123705863938201) (lf 16108011622) (lf 123705863938201) (lf 123705863938201)) (node (lf 8523341883) (lf 8781316786604770230280) (lf 8523341883) (lf 8523341883)) (node (lf 9076870068535266394278) (lf 8117414157129253093408) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391797))) (node (node (node (lf 13355835527) (lf 3506553) (lf 13355835527) (lf 13355835527)) (node (lf 1417261) (lf 1117024660526923820) (lf 1417261) (lf 1417261)) (node (lf 1794253) (lf 87970459942926) (lf 1794253) (lf 1794253)) (node (lf 132507192107185) (lf 122058407919676) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5838675991) (lf 954870333855924252) (lf 5838675991) (lf 5838675991)) (node (lf 1482931) (lf 135802302988314) (lf 1482931) (lf 1482931)) (node (lf 6376087579) (lf 7231844334202947633172) (lf 6376087579) (lf 6376087579)) (node (lf 17114833147) (lf 1071978764487606352) (lf 17114833147) (lf 17114833147))) (node (node (lf 121506840682645) (lf 139648580960286) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738222026805) (lf 1112519963132674118) (lf 35738222026805) (lf 35738222026805)) (node (lf 123710025212065) (lf 12616957978) (lf 123710025212065) (lf 123710025212065)) (lf 1144050660901912768)) (node (node (lf 15369314467) (lf 8412471988117571960860) (lf 15369314467) (lf 15369314467)) (node (lf 35738221944865) (lf 8117288043145546956808) (lf 35738221944865) (lf 35738221944865)) (node (lf 136904835916005) (lf 8191246169420499304480) (lf 136904835916005) (lf 136904835916005)) (lf 3522881)))) (node (node (node (node (lf 286739) (lf 3359063) (lf 286739) (lf 286739)) (node (lf 6912548903) (lf 6862999529118679597084) (lf 6912548903) (lf 6912548903)) (node (lf 565315) (lf 8781532959386884407304) (lf 565315) (lf 565315)) (node (lf 16040943843) (lf 8781713116566119088160) (lf 16040943843) (lf 16040943843))) (node (node (lf 1171471) (lf 10469531676) (lf 1171471) (lf 1171471)) (node (lf 61026184060967) (lf 1112477078017802248) (lf 61026184060967) (lf 61026184060967)) (node (lf 7449862223) (lf 8560136005003482988558) (lf 7449862223) (lf 7449862223)) (node (lf 2056403) (lf 1071964470836330564) (lf 2056403) (lf 2056403))) (node (node (lf 10330428900450345582600) (lf 783720902490964012) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1515699) (lf 16577200160) (lf 1515699) (lf 1515699)) (node (lf 12839492372788973043740) (lf 8191237155624174780436) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980549853) (lf 8781713156148537688168) (lf 16980549853) (lf 16980549853))) (node (node (lf 122608365609119) (lf 136351119769646) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557187765) (lf 15570108467) (lf 106115557187765) (lf 106115557187765)) (node (lf 128108474425541) (lf 655386) (lf 128108474425541) (lf 128108474425541)) (lf 3293455))) (node (node (node (lf 1335443) (lf 3457381) (lf 1335443) (lf 1335443)) (node (lf 10920940896786378440712) (lf 9298167905236374257692) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8412670172895966150788) (lf 129751499767816) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104127393965) (lf 8560181059691454447664) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14161191059) (lf 12886040640) (lf 14161191059) (lf 14161191059)) (node (lf 1071961176731410574) (lf 1071955126732570632) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 121510330785989) (lf 8781541969884674048014) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712114389) (lf 1062958370958999622) (lf 16712114389) (lf 16712114389))) (node (node (lf 50031738724379) (lf 1135033563021803622) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120639541) (lf 16577429564) (lf 8120639541) (lf 8120639541)) (node (lf 1826911) (lf 122055723565076) (lf 1826911) (lf 1826911)) (lf 17114718399)) (node (node (lf 53330676293657) (lf 138551351017536) (lf 53330676293657) (lf 53330676293657)) (node (lf 7084401006900703232156) (lf 8117206978352254140424) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 61029942616135) (lf 1062977062656868378) (lf 61029942616135) (lf 61029942616135)) (lf 3375401))) (node (node (node (lf 1105927) (lf 3359091) (lf 1105927) (lf 1105927)) (node (lf 128104984289417) (lf 8486285994806401679404) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436383241) (lf 8781316789903305113614) (lf 5436383241) (lf 5436383241)) (node (lf 132507192058031) (lf 7305793462074738245692) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108525703317) (lf 16644595832) (lf 117108525703317) (lf 117108525703317)) (node (lf 132504104607913) (lf 98416223010836) (lf 132504104607913) (lf 132504104607913)) (node (lf 118211661586583) (lf 8707863079980758712334) (lf 118211661586583) (lf 118211661586583)) (node (lf 1693419988264583272) (lf 8781713137456840015942) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 6241361947) (lf 16107405340) (lf 6241361947) (lf 6241361947)) (node (lf 16711622809) (lf 108863664291910) (lf 16711622809) (lf 16711622809)) (node (lf 1144037465621479582) (lf 1071944679626637338) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 16980582593)) (node (node (lf 1008894837821505688) (lf 8264843990133075312664) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12953575599) (lf 891787497707880456) (lf 12953575599) (lf 12953575599)) (node (lf 1908841) (lf 8781496943784004911136) (lf 1908841) (lf 1908841)) (lf 3424567))) (node (node (node (lf 2751668233) (lf 3375485) (lf 2751668233) (lf 2751668233)) (node (lf 499757) (lf 1080969475765305396) (lf 499757) (lf 499757)) (node (lf 1925315) (lf 8707583856803861233678) (lf 1925315) (lf 1925315)) (node (lf 16175177961) (lf 8560280145480326545468) (lf 16175177961) (lf 16175177961))) (node (node (lf 10671562903) (lf 131951865454620) (lf 10671562903) (lf 10671562903)) (node (lf 1482805) (lf 12013142042) (lf 1482805) (lf 1482805)) (node (lf 14967087323) (lf 8117288049742616723476) (lf 14967087323) (lf 14967087323)) (node (lf 17114816699) (lf 122060555403356) (lf 17114816699) (lf 17114816699))) (node (node (lf 120957017759892) (lf 16107503656) (lf 120957017759892) (lf 120957017759892)) (node (lf 33539064504365) (lf 2023504) (lf 33539064504365) (lf 33539064504365)) (node (lf 6913040483) (lf 1071960072789655578) (lf 6913040483) (lf 6913040483)) (lf 3252619)) (node (node (lf 12148121769) (lf 9297915703657241051164) (lf 12148121769) (lf 12148121769)) (node (lf 11806208975238511067168) (lf 8781370829800298774536) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 132506789388457) (lf 10738073632) (lf 132506789388457) (lf 132506789388457)) (lf 3342661)))) (node (node (node (node (lf 1106053) (lf 3195229) (lf 1106053) (lf 1106053)) (node (lf 11342766215) (lf 7084387479601361141788) (lf 11342766215) (lf 11342766215)) (node (lf 1614019) (lf 8191246156226359771144) (lf 1614019) (lf 1614019)) (node (lf 68726792478765) (lf 8707709976285125509168) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1216014782356905990) (lf 11275427880) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 7449468967) (lf 891787497708085256) (lf 7449468967) (lf 7449468967)) (node (lf 184724396580942) (lf 107761669537806) (lf 184724396580942) (lf 184724396580942)) (node (lf 9224480056518695862450) (lf 129755526299716) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88520954912905) (lf 1135001673426501676) (lf 88520954912905) (lf 88520954912905)) (node (lf 2023609) (lf 882803945067020336) (lf 2023609) (lf 2023609)) (node (lf 123709890928845) (lf 891794095449096212) (lf 123709890928845) (lf 123709890928845)) (lf 16980353213)) (node (node (lf 999887088878010510) (lf 105565196386356) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 139100906021045) (lf 15839158380) (lf 139100906021045) (lf 139100906021045)) (node (lf 15369789637) (lf 129749620490266) (lf 15369789637) (lf 15369789637)) (lf 3277077))) (node (node (node (lf 1089541) (lf 3457383) (lf 1089541) (lf 1089541)) (node (lf 15637749927) (lf 9150611967044938924060) (lf 15637749927) (lf 15637749927)) (node (lf 127008023044231) (lf 8560289124092278980616) (lf 127008023044231) (lf 127008023044231)) (node (lf 9298240007368015970476) (lf 1044931877553176624) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 46732801155093) (lf 14228676692) (lf 46732801155093) (lf 46732801155093)) (node (lf 26941189365801) (lf 1112485874513608718) (lf 26941189365801) (lf 26941189365801)) (node (lf 121510330671253) (lf 1044913185855504398) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443547861) (lf 127556637229126) (lf 16443547861) (lf 16443547861))) (node (node (lf 10404368998033204142098) (lf 123155503644696) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3825541145) (lf 1071960077420576828) (lf 3825541145) (lf 3825541145)) (node (lf 69825498701855) (lf 8560280123490093989908) (lf 69825498701855) (lf 69825498701855)) (lf 140203773386943)) (node (node (lf 10625756967207516209176) (lf 123159664394326) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9298010295745849426076) (lf 6493920521460625080328) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 131407277777123) (lf 7231916398394055458848) (lf 131407277777123) (lf 131407277777123)) (lf 3195179))) (node (node (node (lf 2617368583) (lf 3506547) (lf 2617368583) (lf 2617368583)) (node (lf 7181033517) (lf 1080962878158569516) (lf 7181033517) (lf 7181033517)) (node (lf 1477237857080344584) (lf 78070694494222) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 140203773452463) (lf 8707746011679214305340) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136348821) (lf 17047249022) (lf 117110136348821) (lf 117110136348821)) (node (lf 1080969475564880044) (lf 1112497969544347668) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1108003719927611542) (lf 720657306387431444) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712016057) (lf 15838576720) (lf 16712016057) (lf 16712016057))) (node (node (lf 4093911069) (lf 92369580261406) (lf 4093911069) (lf 4093911069)) (node (lf 94905178124558541550665754) (lf 13289021510) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690051153) (lf 96762392346650) (lf 53332690051153) (lf 53332690051153)) (lf 16712081633)) (node (node (lf 1008911880453062808) (lf 6346391615862070296604) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12819325087) (lf 999873890375385096) (lf 12819325087) (lf 12819325087)) (node (lf 8121032807) (lf 8117450185926272122912) (lf 8121032807) (lf 8121032807)) (lf 3506491))) (node (node (node (lf 756688309476966532) (lf 3473789) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59927477755949) (lf 8486457139288823463994) (lf 59927477755949) (lf 59927477755949)) (node (lf 1053962173263921290) (lf 7305703364793423233038) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 1085498367919587504) (lf 891820483728162884) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14429642899) (lf 1116999920441557020) (lf 14429642899) (lf 14429642899)) (node (lf 11363716797751741530132) (lf 974874) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16846151899) (lf 792714903646765076) (lf 16846151899) (lf 16846151899)) (node (lf 68727329366109) (lf 127558247841886) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1302559) (lf 102266124582956) (lf 1302559) (lf 1302559)) (node (lf 68723570860077) (lf 122053777408080) (lf 68723570860077) (lf 68723570860077)) (node (lf 8634112179769926238370) (lf 990899676335603738) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3383707)) (node (node (lf 15369412777) (lf 6862963500321660567580) (lf 15369412777) (lf 15369412777)) (node (lf 12953575601) (lf 7231970428395444469768) (lf 12953575601) (lf 12953575601)) (node (lf 9150666052579048063144) (lf 1062937480238071840) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3162443)))) (node (node (node (node (lf 1597573) (lf 3162463) (lf 1597573) (lf 1597573)) (node (lf 11745419399) (lf 9150422815860589019164) (lf 11745419399) (lf 11745419399)) (node (lf 1613893) (lf 990866690986868744) (lf 1613893) (lf 1613893)) (node (lf 13429788191944845590572) (lf 8117450194722365145136) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 86871016292486) (lf 13087637548) (lf 86871016292486) (lf 86871016292486)) (node (lf 105015240155279) (lf 98415418146824) (lf 105015240155279) (lf 105015240155279)) (node (lf 14295916691) (lf 8707745986390446866446) (lf 14295916691) (lf 14295916691)) (node (lf 8121131093) (lf 8781650085962545086532) (lf 8121131093) (lf 8121131093))) (node (node (lf 6789122479188201341064) (lf 864793392365174842) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564839) (lf 11811577904) (lf 1564839) (lf 1564839)) (node (lf 139103322218653) (lf 8781541973183208931348) (lf 139103322218653) (lf 139103322218653)) (lf 139104127525053)) (node (node (lf 999903581552427150) (lf 116560715481146) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115557138589) (lf 1112518865097424988) (lf 106115557138589) (lf 106115557138589)) (node (lf 134705812644037) (lf 15570108442) (lf 134705812644037) (lf 134705812644037)) (lf 3195163))) (node (node (node (lf 565253) (lf 3260781) (lf 565253) (lf 565253)) (node (lf 12416589993) (lf 1117024659453181980) (lf 12416589993) (lf 12416589993)) (node (lf 1035945575395639430) (lf 8781713103371979554824) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 69826438291503) (lf 122057602613296) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 83418980840616371454885892) (lf 15033983072) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1369121227842879528) (lf 98415820800014) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 990909030104334484) (lf 122055320911886) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1040503) (lf 8560280150977884684358) (lf 1040503) (lf 1040503))) (node (node (lf 1286173) (lf 94568469331996) (lf 1286173) (lf 1286173)) (node (lf 12416622761) (lf 13153894451) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424664121374) (lf 792721498568917018) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 17114833121)) (node (node (lf 106113677910169) (lf 138553498501216) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362592303) (lf 666607517010395144) (lf 4362592303) (lf 4362592303)) (node (lf 128108608413863) (lf 8707655924293503942688) (lf 128108608413863) (lf 128108608413863)) (lf 3211569))) (node (node (node (lf 11208302727) (lf 3408249) (lf 11208302727) (lf 11208302727)) (node (lf 1342130966160048162) (lf 1080981569856520236) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 876611) (lf 6936696425724523053070) (lf 876611) (lf 876611)) (node (lf 1144046262788341934) (lf 8191246184813662093372) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 7822230218758660702340) (lf 774704902311346204) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 434227) (lf 1112518860265586708) (lf 434227) (lf 434227)) (node (lf 6376104027) (lf 891794094777647124) (lf 6376104027) (lf 6376104027)) (node (lf 8389615707) (lf 1062970465587003472) (lf 8389615707) (lf 8389615707))) (node (node (lf 6241361941) (lf 123155906297886) (lf 6241361941) (lf 6241361941)) (node (lf 1126004373065261234) (lf 1044943977214443590) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1585320401457348688) (lf 1044931877552914458) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1144052860462170336)) (node (node (lf 1368227) (lf 9371657643955939688476) (lf 1368227) (lf 1368227)) (node (lf 17114325151) (lf 6936696422425988169736) (lf 17114325151) (lf 17114325151)) (node (lf 66527500738601) (lf 8781532972581023940640) (lf 66527500738601) (lf 66527500738601)) (lf 3350935))) (node (node (node (lf 92369178402950) (lf 3408255) (lf 92369178402950) (lf 92369178402950)) (node (lf 15906250925) (lf 1080990369707769956) (lf 15906250925) (lf 15906250925)) (node (lf 129757137707204) (lf 8191147080333092323342) (lf 129757137707204) (lf 129757137707204)) (node (lf 2056437) (lf 8560181070686570725444) (lf 2056437) (lf 2056437))) (node (node (lf 7895918115861830975622) (lf 783713205909569566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16443187381) (lf 1112492472791433248) (lf 16443187381) (lf 16443187381)) (node (lf 68725718605853) (lf 103364025614356) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020088513050138345532) (lf 130857453863016) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 17044242358287) (lf 125355869110316) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723839311925) (lf 129754385449040) (lf 68723839311925) (lf 68723839311925)) (node (lf 64328745951333) (lf 1071964470836232218) (lf 64328745951333) (lf 64328745951333)) (lf 3195149)) (node (node (lf 15369412741) (lf 8412490002516081475612) (lf 15369412741) (lf 15369412741)) (node (lf 106115557105825) (lf 8560136001704948105224) (lf 106115557105825) (lf 106115557105825)) (node (lf 1117024664621449384) (lf 127554087092256) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3342667))))))
set_option maxRecDepth 524288 in
private def p32412 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x223428283791c25042e34d86bd0806213c45586e1072204ac44681c51112039419d86d110be219c439882910e21e6408580b502e613ec1aa86fc9abf234423a846b1aa20dcc1bb88a711360a140f781fd112e18c4460866f0bbe357a7ddc84f115607240e1888d11260de40958d508a8b0aa41108658874736e41c8c39111a23eec2a281a10e823ea41d14fbb872223443aa85449f5311cc2a78fbb0a9521ee7d4887a9f7b1874441c78b101721b441d45458a8a202c7de81a1010611cc0cb854b01f606541eb83bb0a5e21f445d88af11aa22ac0d681af0d7e1b8c44688890e4e048c4418f991f993ef61c888d1101606847df854508ea1d4432e8fbd11413efe0418fbe901715142398fdb115e06941c881a10746224c40588d10aca0f040b7817107361d3405a80cf019a0d9445588cd116a229c19a869f1e223f867ca82f48a8b0e442a2873f11a13ef60418fbc9fb7153c1d14fbd98f60a647224fbb81060f4463fc0fb032915167de88ae8723151445d8fbb1fc231fc1c8888898ff0e8c7f08fbb0a8a06847f18fda87470684041819718fd0e4604181a1034e224c43e83d1081a06541d18391064a226c45582a904aa22827f1c3471fbe033c0914fe18a8a1bcc239846b111a14a47eb4fdf805a00ac00c802101e63dda7edc54511761bcc239846b0a4622d42808e3c9f7715140d088bb115e3ef47dd81af035a21f4444888d01de3f6c0914fdd8b4e18e27ebc14302b2356a1abc2e102560d5a6aec2e106ad15162a288af0eba231a43ec0830fc30c5418881948a8b3f5c6ae81a10106224c2a281970a5e235435f86db1fba0f0c393888910f606ac199887d111a1f840b8836507d13f7646a86db0d7e068404181970a5e03bc0ca831107760f5c09188ab1fb61c9c170836d111a21fc43987d502860d5a7edc08301de06541dd81970a5e23547e686bf0db61c9c3f08fd990fa21ea7ebcd5d07c206840bb83c1034a202c0b8816f06ca02d406680cf114e22d419686a905ea3e541f44fd590e61f8a6aec5651faa31fe44980831fae35740bc8c7e9faf020c0bd817d18a13f560d080830aca065a7e9c4e7030204da7e8c0a9026d3f3e0438003026d3f3604180ef019a065445383d707a222ac78888ae9f971c7c2944fc9826e3f1e797877c9f8b03ec7e1c49b09ad3f063c387df0fdd0e8600c802903ae0e8406c4fbf87b60aa419281948fcf1f9c3f488789f7b0684016802b003200840418fbb032e15241ef81951eee22ec0d788889f77224c0d488ba834b224c0d288889f73218c3e447d390fa1f4a7dbc3db0551202e446880b11253ed60a78cdc9f1717b47d94397872e3e2a5e4c14f179138be71b8e2f0882388a7d9c2190b913e7635e832f1f393ec61ee8651042a0aca7d7c3dd0cb5203e06a85248f971af434f8f250da61ea67d4880e898f0c3426387a88eeb1dd43e542f585be0bd2405c1a3115d1dce439880a821b1dcc0864fad85ce0e8419e86b5060d3eae36485e51f2d3ea643e885c84630ce435e82308f6721343d94545810615140cb4fa7867a081a7d2c7e510c3218c43047738ee6219a427c2e9109d08c611886d31f471ecc42688649f430b9c19e83069f3f18a414246278c4e081a7cec6d305e6066e3e3885e832f065c190819a9f3706cc680c77f10da1eaa66dccdb029e34027ccc7750fcd213e1e6835a906f213441b47778eee213c33d4f978ae217227cac7e30f8f21cc3e347cd8eee1f3418647b18fca218c3d8483190fa20c266bc15919ad3e4e373869699df053c0a18cee8ee71dcc3cc4f2185d23c827c8c2e90d8e1bbc34b4f218dde3c827c7c83110fa1eba157c2730c0a1872156c2ad063e0aba7c6c1df04491e5e42387968987126c2614f8b85d21bb41b04f898d9603cc24d84d49f0f1b143568f789f070ba41ad4f458d8a3e0a1f7c3bf07de0c347a287e09ee71b147b94f858d9208742ba85c6825319fc34784c0824304a418a81209f070d3435786d89f03059c25b85249eff0d2c1294407880e0fdc19547eb90b61faa263c8630f9d10f620c843c897f12fc34184c69efb19fc34784bc9ef703cc09345cb8432172a7bcc34d0db13dde07780ed0a9a11cc01a4f7581aa130a7b9c34f0db13dc604180a09edf08842b885c69edb02247b5c2bf1ed31dfc43687be9ecf020c04f80a100f601e407d83db06963c8a7b2c86b0f693d8e2c0861a9ec3058437c808b0a1a3d7e3c18819908e20627aec1791eb7016424680968ee31dc43dc4f598c1211da7abc11701b11dbe3b787ea9eab13d434b4f539e56097a3dbc86d0f6d3d4614980989e573cac3db4f4f8c0e0a3412f4f4d849e01ea3b7c76f0f0202223f8c86b0fe13d2e012801d00f53d26302861a9e8f0c343e28f4590fa1f327a1c3cf05653d06120807a9e7f04140d94f3d8f6a21ac3be4f3b80b2026279cc24900f53cde01f80889e6b116c12f4f338efa1e2643587889e6304541954f2f90d61e72796c79f1e5721b43c54f29908220843c24f278a021a9437e48279052209a792c49909953c8e364821906553c861ec83629e3f0f64377835e83f3079c0fc80349e3b0d1c0e281229e370f040d483ee9e331b1c32b82210b993c5e54185d514993c5610c85c69e2703cc26a423b849a08ec1954f11865a0d9c1f445b38ade16ca0f8c1e303e200d2367c6bd0d9d) (ReplayFast.packedGroup 6 0x121c24284ef0a3a1ed437984d7157a32bc2b28c63a05e1cb42918fc50a95135e72f82750106135c1f390210f0a1dfc410886d0f821eac1608287014605dc24a81b489af12142778de71bda402c6c385650e5a1df42a5886b09ad147613a845b08d211e428e8487092612447578de11cee3ac4755902107ce1e14396882110821f047b182c120ca3ab228ec47908d211ac13a82b508b614746f48fdb1d5e378473b8ca320420f9c3c2882110821f0430d8f6305820b0c2bc8ead050e089c334865d135a0284397840d002e00947d3451d88d609d422d84591cbe14745a98eaf1bc2328c04583e70f0a208442087c10c360b041618579050e089c05180a102ee064c0c88017004a01946c082072012400c68b451d9cbe09d422c84850a3a3b3c045902f0efa05dc43590011b15147623c846904ea14744a790671ba2318a833c3e7128e1d7424a894aa0cb0a1c830451d8a3a09d4832500385ce400a832c2b5050a12544be5063840e400e17e832a9ba312146f38ded201605dc04590030f0a374441087b9206d3b267ed8ea69bd337a4758848f1d5537a624284831d91374622d8dd11ec61cb46f490618cd2197282fc1670a493fee2b48ffaa0bb1cdc2a7505b8d021a343904ebd9d8e3fbc75e505988b630647f78c14a0af1cb432e5055850a28027c0c4791f01414e3598696a0a31bb41ae504f883a1a5a826c10100e1412e3ce9044a093116441c884110d620843ce8785026e000c046504782360caa822c4591fa1410e08b8078a05b0a1c1f082c0a0530a144c0501d88b63b3c7f78ec28f6b1ed4753501b80b63dc2730c4a901bd397e0ab814d1a85370e42387da8f0f1f7c3c347b58f6a40aa6c3c14d01151ed68148177090611643da818d1cbe407480d8d868f6b40a40bb902d08b61ed47308dc30c3a35946f5c45902863f3a3dac7b51fb52f8e33487290cb91ed66f587b48f5b211c3d647b5a05a40a40bb8be307ce410c0a287b4a087020c22d8d8b179e187402d883b014221b4143901f8f7e0b023dac3e70106116c801861d1832016c0508287206e0b043da886b0f79400e22c900310712f8e8169029203e2f8c805883900b621ac3da90371ee1406e0a68fce902f21b440b44d78f3a1b2c277819102ee11648058355027a04e4054813f19d2149425884d69bd701b48168083056a406c43687bf204e37ac1f3815705820b0c0458287044e1e140508821002e00943ee9024a083005c0129024906b20d44318880a07f153c2a8903d89ea40ee36584d6a05340b48145039907e2064286503788b60a1c1aa8260a06b13bc2a75033982e306c817c4ef0e5a40ba6f3c483090a116c6f38ded201a1cb46f2903189de40be2b2854ea05b09a41368e60a057121c652502988b63ae430e884110421e1424390291912022c0a68c54a053116c75c861d108220843c2902920462fe4045814d179d408e0419022a0533ae4813c039202d40961c682ef050a0802811c05b013d40860ab808aa03b116c763901d1cbd407e22d8deb1b86407613b861ca0371dfc41d845b0c3a306480cc0390111405e22d8ff2a02b119c809c6cb0d8e152a808c31b0d26171a807c4690b7619ac32d500d9fde37aa805c18d1a8540260a1890b01523f223d0c8470f41131e2ae8ef4830b19b432e40e9827204ec07484c70309401e04590058efa400e43590018f3a3ffe1aa81389ffb15746ea4ffb8e5a153a7fcc04700f91c1638287110d2d3fde030843c9feb0aa43304fcf9072210443588210f3a1e147e74ff39fce02227f8c27d05a13fbe37c827b02c21874794808a9fdb0fe4204832a9fd711942358fe985da0bac01a4fe79e5218727f2c90701493bbe777855d1bf93f8e08e80789fb7120c75a4f6d807208ac7b64fd58b7610f27e6c58907d63f544164fbf8ed219443b14fbb90421f026dec72d0ebd36d61288d51823601f248fc04b08f212dc214490b807a054c043490980f601e41a58122920f061c0c5832a920b00f404689039e52186a480c82110811f96026842c8f9311c42a6479981ee13521a6c34d04a50e4617380cd06820c1a1adc2e906b50bd60b481650981042e7dd82f5021624241c88757120d0e467dd810b121604fc239846b0a523efc482410b9f76356409f810b072211cc2358dbd0a52074c6dd42f59f76356408586cd0f920bd4481812b1b7a1e6448f47c99f763564085890b025636f449287999e421d8a17ac79906ca0e4419a83f10fca218c3e486cd1f7636d405a8d5902161a6c17a8d511e421d8c6de8301120136f61c880831f9a31746dd81810aca36f27e6c0830ad215ac0a78c7d0302391a6a8cdb50f3204fc0858d50852b0a541f74fbb9ab23eec0a78e3c9f7f141471e4dbb829e36ea7ddc13f08e611ac294856508d611cc09f8529010615ac0cb4e158106384e18a8311033d36d66ac814919f1357e2b385288fff1ffc2314d5186020eca3ccc7991ab131ce3c387df10111e661c88799029a36d23ccc46b08e604fc3cc89118ad614a21adc3d706b51e660a7814d1c251dee42d877a87470e8c470837711b90e8e1bc83891221042e1d18403109e11d423588d111563eec3cc81bb112631cc1b98377114e226c14281fd0c621d64466810b1abd31ce44984031f7611cc0418d5118e6042c0c088cd1c2a1d142a7479991762344239846b0a52)) (q (ReplayFast.packedGroup 6 0xf941f081a1091a122422c8779204e2df45c0872d1bce022c23887850efa365c410886b06aa1f043ce80e904520afc225828720c23ba23bcc4810de61de437c85690e5a1d943348b7388963ba23bcc4810ad21cb43b2866908963b72029c4890902014c8178c2080a70f8c1f283e1091212048178ee5204e00e42b5808b06da1df43bf886b10da1e743bc8d93090212245bb8b7300a60684246845901d204ec11480a900e237dc692484189161204420814d1b31210622d848109163bb413b84891dce06348118c27007202243c288211082186c2bc877f10da1de43be886b0f3a1f048138fef1dc2020c15a8b851ba12e1e24d8696970b122424584811dce159c0298b85170e0684246845907c20f941b683e31b3203a409d8229015201c46958df78202059c0e84d51848a35426f9c6691be537ae36b832a8f57135c3d58dea9beb40e430e4df38dae1d826f5c4811cc52146428867a98cb0d546c84ac1804a08124e5cedb1fde3b923d5c7ab09ae1234240845b139632cc7f78cb89397135c24087ab15820f9c6f584d709021eac560845b04ee272c0bb8c650df237d2632cc651b21272e26b84810f562b0413b815707ce0ad414289cb02e227e46c6c75d1401272e15a848109162b046c680a3050a0a9c13b815707ce05c44fc89d713fa10340d383471395363622d8fef1dc12b0622d8df71fde37c23d5c4d7158215542b2848d091212047728cb51be609e40ab83e71b1a1e143bf882110da1f043d582c1036a0a1c0bb80a29bd709d4810878510421f0416082871bd6028a6fac61d108220843c290209a8b05346a24ac189ae122c244848115823b947768df7205e37ae0bb8d9718cb051422c8275200a4082560c45b04ee2b0430e884110421e1426b8c651b1b122424090211be5319626b827708b62b0430e884110421e146328481205e05dc8108d45029a4122632c48b090240846fc4c638af2186a560c6f309ae122c2468489090231946c68ac1196a32ec2778c629b1b135c63286f3091612046c6848909023b4a6c6cd8d1db13196379827709161234244848108d211e46f58cb51976319464a872d02ae022c7e18785196e208433487c1200137ae379848909023b4c23c848b09020ad4819902f200605dc33482770902116c6fa8dd31ae63a2c1f390211bd61e1430d88210f8217841614df584ee116c22c803f01121e143be882110d621043ce8f631bea36540ab8ffea0071cb4801503384ee11646fc83e702ae40843c2877d104221ac3e0879d05820a1c05181771ffe3662816c0ef12114076285900d902e200a805c83b10da200a801c7650ebe0d242068193054e153c238865ca0031d94816865c9fcb0a1c1604d8da05e06446c644d789ae396a7d3c4791f4d3f6e190840c9f4f105c7d385229f8b12d425787b4836f1e0c3d681b69f87116c01f8f631e5202327d3c4b5095e3792764d02f0e5a152c3658fc48fe7209443187f29d7b1d943af8349081902fe05f879590b61e5272fc0a9027537b643088249bd30854155435d85d20d726afc4ef1abd37963da84769b1b13bc2b2872d0a46152c5a6c6cb1f851ed6308860f0d2d135e3da845b04ea135c6f28487090a120c5a68d8d203a37a40c6872d1bce408c2389059007202243c288210f7237b47f78d8b206e197433484531d9537b66c290370cba19a42298ebe9bd3116c75e4de7831a3fea6f2ceaf0df23aa25a6c7b509ae09d422c8487169a0f9c0ab90210f0a1df43bf882110d621b43e0879d0f560b041438d8d014605dc28e855d1ffe3612051c0830145363665686f9194d2d3622d900d1bc914761f381b489af09d43da84d70a3a36346f48fdb1d5e3aac2488ca3010615ac379845b1bda11c46f38d811cee05346c387850efa208443588410f821ee43ce861b169a15e472f8177208a345c0b384b70a59397e2368083014a005c2154ded8de611642948523027e059c2548dec9b1b09d4379845909de159c2948523027e059c2548d8d1bdb345c6f68d809b1b13bc13a8487090a36346578c55188a022c3be8ffb10d605dc8254d8d890a09d46c64ded811600f4054877d0f0221ac42d879d0f2a37b26c6c18d204614bc819808b00721df43c0886b10b61e743ca902f08b2347c6c680a91bdb04ec1b980be8a3b135c13a87b508d611a423c851d1bd23f6c7578eab1cee1244651856b1bcf00fc5a78b530de6116c0448785104221043e087b91ec63ab43348b4d0cba196c39785bd16a20c540318fe496a33fb419586d70ed12d3622d828705820db4130451d88f2119c26b82750f6a116c28e8eaf1cee00fc5a68ca30926022475887850efa3fec410886b02ee21043ce8d811ec605348228ead1a2e19a46f34b4d88f239dc01f8b4f0ace4054297846b011e0634811809f014630440328063050e02247f687850efa074c410886b027e1f043ce8b51169a068422c82c1057e0f941b683e3045203a46c0451d8ace119c2358275056a121c242851d195a3b3c0c680a30a9e1944814451d890a121c23c846704ea116c22c851d195e324c7fd803f02ee022462a877d029a3f3c4358f630f3a32ac8228669188a379e0b3894e8a3b063481184850a5e063428e90329ba30b041618287044e029455ec017004a2af228ec18d205e147255ec285040914762428479089e3a0a26bcec91d4e) (ReplayFast.packedGroup 6 0xcaa863c09f00c60caa862c49b09a9430e3338634a11b124c84650c18c12198c31a50bf89c204ea819c0450cce090416a8ee505b60a747989032a17b137c2854f31823a3cc23f7c7ef21771e1c04350b9812204d285bc6710b3a18d285ac24900ed42ce24f80b2a163018403c508b8cd23fec396908aa15f1cb42a550ad8152052c09b50ab81ea03e401a50a98f12025a3c6c7a10f1a025a853cf530139429611382bea147008c03c50a18b7610e284fc061006942762388ffaa1373e2421d5099851642643c58098a1331edc302828b0fee004c12f5097a126097a84acee300ed424e3dd87fea123090c16d508f8e4e1f7c440508d80a23d42845c4710cb116de0f085b6a113093c16c47d587d61f543f150878efa022a842c6610aa216b42648434a1070a1c052508183be00d283fc4b30d2d41f6205866d05b141ee0af803d011941e6025842ea0ef165c2d48696a0eb12ac21150738e5a1d92838c115047141be4248644a0db011c835c06100f5419679784e120ca04da834c4df0f9d419e79784e10276419600887ce9cbf138472f5059808a4162830c7230c81416612080769dd30fd477450518072021a825c1170f85412623c804b096e10ba820c2a31ee140e62dd865aa06f139c42a503580a2025a819cee900ed409e13c90188223044408c832a8b6f16442db8576a04b0a8c0514fc980a202627cec06701493dde27884f30b2e1a5a7bac0891ecf000404c4f258c0a3c4614582609b6b0a4c79d4cef83023f4c5f1c009012d21ce30182930c8d21c62b3903490db019c7ea42398472092c195486b80ce027a431c0990016097a42dc4792021216602d8f6690af03c47bb43a182ca0e8242ac03d1f91214e3508f9c90a318445f1484d808636d2414c14919dd1b0e35d8f748b671b042d945b58d8216d2211c40f0845132e36184ca8da31b0c79246bd8d7a1b42369c6bd0da51c9e35f87268e4b1afc3924435882210d2178c2df05e10bce16f82f285ef0b7c17b47fb877a3c423f4c2e920a11f663f487d88f371fa43cd47df90c61fea3b6c8630ed91eee3ef87ba8f4b1f7c3d247918fbe1e423fbc86d0fed13b641484ec901b20a440647a790521e9a417c84d105d20b64398850904321cc438481f90e620b23eac8730fa91f7641087dc802b216c00a47cf90d61f3a3b5c86b0ed5204e435881e8cf7216433d47fd90ae19ea3fdc8530cf51fe642a867a89db204c27644638ff6118a3fbc7f908c51f463fe84628f9f1fdc231430d8fa20c323b6c7cf061900563b680148ed71dac00a50218106065a79dc48d1e754046023842a9f671b247d94f8b8d923e2a3ccc4a30f311f9620b87e49f2f1b247cb4f798d8a3de27b7c6c91edd172e36485ca8873106421c40a5810602921b1c2e906c50d8617483608e731b1c39c44a78836129a36cc6c50db110a620b842881670bb4059430785ce0c1a2e4c6c90b91173636485cc8b8b1b242e24f158d923c522e3c6c90b8d10fe20c843e8877106421d4577883a15da213c417084d10be20b842e885b105c216409f8106027a789c6cb1e25134e36584d289b71b2c26d44d58d96135226cc6cb09b13e1e20b90208d171a2c808491f882e247a2f8c5f11f0d3f260a480a91f920232112c5c3044940860268479096a16a42174dd189e63742803c29b1f19401614d832a9093208442450038b1e167c34b4fff88f210ae20b842a9f87181413989049e3f0a8c32d4eed84820b42770c1171dc13ba62028ee29dcf01241024ee380ba3b8a772c3f505420b62771c05f06553b866fb80da9bf3180c3234df7804601da040c24f00ff01fc00b80809beb1be4286420b848e0caa101c20b003a080a050c08300ca0a940504dd189e21a5a6e3c171127d3696128832a9a8b055c6a24d498ee21e8a3cfc86d0f3d31fe01780de98cb17fc2fe85710b99307e36a8768970b2e140a181591ad12e166e3814f1a811dfe436877e96632cc4599832a9703106c23b4b7d882e01342154b7785d23c7a4e5c14d02c23692423c6f90c3920fe142883e908300e411580891ed20b0a41fc277130120ee02d87c3808601da3e0c72f054e19721afc2e907ae0d7a3dcc15702c205346a447ab88b6116437c8df48f3b0f6c63f44d7800a097a1f2c01b005e0812029c4d70902398c26b848d090232c43d584d7091212040298177031a364c134814d08b2401a029c4d70f562104244848100a60f943bcc14d02c236421f2d02f029a364a074c7df0f85014e3d5902309ae1204420848908b6014c6108c25205e3fbc60f405380a6135c24087ab04d212241f280e91db63b9437c902681d3135c3d5805307ca1204420826901060ad40748b7f1706022c3c288210f821f7416082c3050e089c0528017004a019403190251fda1de2074c4d70f56014c1f2826901060ad422d80e9090209a422d84590df2022c3c2877d104221ac6c88c650f721e743edc13b001e098a1f2c481108209a4041848907ca2dd45bc8ee5204e022c3798785104215ac3e082c105860a1c11580a51dc6019403186691fda1d943978b5087cb40bc42040e98c3a20ec41f886d108e1efc3ed82c105860a1c11390410149014e3d5902309ae1204420826908b6014c0748c1f1fde3092074c4d70f56210424082692046014c244845b1396135c3d58841090209a4811805307c6))) (q (q (ReplayFast.packedGroup 6 0x262923d247089a114c54a52479552113c5a35245a48a491c602525582d2494e38b8526a4a305a42018717076533be7978789092233ba927c66523b516362c68dd0a49b03dc01a524b808a081a8f1c70f0d6e149a04ac051012921fe36d91e30dfa0fbe410887e85770aec10683eea493121c04d409d80b2123404e524788a2112c73b5245889a111c2298c02a48711c423386650c6149063e9886ea47f2d5c2238b6aa47b11c491dc6c90d8e196291cc44708863a1291bc069087948d602480d8a46711246165231a46248cc2258c1ca4673a9c918c44708a6304a8c1c04901ba036c1739182a45f11342238e78a45b48b452685e1150148b62f185dd149148ae2549226a453180c24287cea1530144854877ca44f186c912c579085906163968184a447218c045522184f2187290fc1770a9948765f18136a437053c2708136a433057c8fe92179ebe142a90ac061087514b626f84830fed149e29384670a59484e1ed82aaa423050c13c808aa41f15540d952018efe1e24900808681f303e40778078a41b00fc8e24fe79fce0232905c3ff05ad48260238858a15b13848565207823210140eb520598e6125a901c2fb01b148060008096a3ff181413151fd807a057c043515d807e021a3c9c105028202a405d87930f123cbc8ae47b38f661fe28fdc20f0baa08ba31dc69d0d9d18ce31984690c7547e62208445183947de327882b8442171a3cdc79b1055086e01a8fe904360caa375c6e90dd611da8fac34f024d0f261e48724a3e7005c0128208a3e30a9c0c580a2a3df0a3413051ed80c23f528f5c41708f211da8f4c5f11e8a10b27bcc7670eca1aac7bc51e7833e47960338f70a3c71b6c39251e187860faa8efc3c107d547761d583909f4b0cd435e8fa507d5476e3048636a3b313bc23b51a7809a469a8ebc001010d4756396865e8e730f7c39c51d39e66459a8e8c6f30a4543b633590eca39f11c431a51cd850e3cea8e5c4710a4947262b290aea0ff12ec83f51c7807247160ac8086a38713848bc412f8f6e1dfc30282730fee022c044812f000a098a8e0c6c50bed43fe31d86350dd243fa8dfc24304fe0b6a860c59b218146f60c6809ea37706340e951b98e2615ac29484710c6146de3488612a36b183430584b5236712bc34b51b19e66432a8d7c40b05b520263c88808a35b05e404b51ab8e5a15428d4c7130a451dce2d38772a34f169c7ff51a58c36468e7948088a34313843fb519f831a40928ced0250546241c202823f05a1466e01e8088a3330afc04d91978f121ef28cac5710879464e2b28528a3230a2c3c48f651ea2463e0059170a31b10646f2518b8b7e0caa8c4c7891eb5461e304865ca30b091411a81f1230702b4195506fa0de1f428c0c10101bd45a630287ff0f4a1eec8b4517f806a031c104517d84da45520c8c191013d45a68b48136a2f713dc27a8592a2f318143e751778c0a1fda8bac53d099210ea8b9c293013545c6302826d04bd45be145916d8c0a097a8b5c249040d2166030843d10b210ea8b4c00f04bd3d462498f50a2cf0a6479d5165864a0aaa8b1c5290a4a1acc3748696a2c302a488a515f893613022c9c5930b461a5a85ed0bd223e1e4440e515d80a2448a816d02d00f1456e0bc9034a2b3168410351578c06186a6d2c23d1b4945563028f62a2a7139c8a8c48f0f9d401604f90051ee1453e1a08306a29b0a94153832aa29712c488051498322451e0c9832aa00b0f6c8025145808a016c7a05143894640ea85ec559217945061438f70a27f05dc052513d815e44ee26684a6a27307b401a47d99aba19ee3ec867aa22b05ec27381369023018c032832a901b11ec88a44ad89d213ac256880d0ff91dce13f82028997440423b44998932132c2568773102144de83b90108f1b13840bc878d026d44d608d8ee2a26700941034f3d8c0a09cc1318f3d011544c63968552a25f133c253512d88323d62895c177012d44a60228078a24f044c195512580d60caa88fc491223d448e0bc9045012d448605480baa23f05f404b511d80b212340bc81432237025c7998086a23311f438c84b90a55445e0828932a22b169c86151138b4e4122888c341024d3f067e09074a21f021c3cb8782a21b0a4c884510b88f6166c80850b5808a42d2884c4910302026a883c0d90d76036a1afc6ed06bd44160c69022a20702844839022a203183487fc60b0d2d43f605481491fa543ee10082050b4a0c1a87cc26b0c0e40643c387fea1ef374434b860d08ed2e0604186630c1216745c050f5882e11ec23b4ee788f63b9a879c6090cc640e2878c1e10b7215da877c0af094d3b9e2d38b7c81c73b9c18340dd81c6006c06e4b818b6e2e02876d025054602840c58187120e08ec20282d8970311f431887190e0e37445c08696a1d70f543f450e982923f42861c60904fe430a873c77d0f124332841c177210542c602390b0a1cb08e403b50e38e1a1a5a870c47d21bf1c4c31848638f0a1df43b8878910c5437623d85a72021436e79e8f4ea06709fc81950d9a19a435e3c5877f0115435619f86bb060d414e20c847b0b3611dc21e843b084e18c42dc849b0dd6414a869c77d0119434602685a7085d1bbe3b487670dce1ce21ecc3d90dde1ce2867c5710b8d43361458f3aa197124c14c8fc8861b20dc18650c9920e027c0518063053e) (ReplayFast.packedGroup 6 0x1e45e9410b9bfa1aec0428ced241e3eb47d0839d07fe215c085520f99da04fc7efc56b03ad37f609f8085003200a406d8dfd19db3f7c0a1814919d93f7e67181531a8d37f609f846b08e615ac2924ad988ea11ac33987150c6d021604280cd15b23f7c4464ad99bfa021406a846b0032363c6a3811717a6113c56c4eed84de3bb27efc14f029a37f404280cd01aa11cc2358fdf0a4a14ac1cb83011b8a0704887c8ab0256224a7efced11bf6045c614846b0032113c2148e909bfb02146fe814302ae3bb27eecfd90f5d3f2e1808dc49ddb0c046b34dfd810a03344464d2f86023992443c149029e34b242bc26b1135095e12b8c6702f632fa12bc18102f237f2042c2ef02024c341a0808519c6363c01e848704ae021c3be87810efe1e243ca88030172030400488570246351c88f8d9d110e3f7a56ec71f0c6d215e2548af919c60d04173847308d6215c18386830cfe1ad45348d750956366c29581c70a45215e2548ce308d6006442b8d9b09562b662148d7490af05a44464257827e054c0af815d1a8e366c6b3856b04ad12b6902808884af11cc23581338e2e14a2042c2ef02024c34239846b221e34842438133027e050c0a6814f19da33fc69680850f0a1df43b8878904ae33e41ff84ad012e01445e08893038214a404d83a9050e3bb2256c177030234bc2b381d284af09ac14592bf0136002c095825c810b053c696814d19fe121c23a846b010a33e4135828b254a3dd4003803f0f16342c0978d330e3e0a0c7ee408588ea11ac042808904ce09cc699871f0ce618da042c08504fa226a099c2ef0202443c015801902664574828808b1a162f04133827304d634cc67c82410b4e0812099c2ef02024c348878d21090e0d043be878910ae2b6467c84ad001e00240088097013204c40998f3d0f9e34cc12b931095b30d041778101261a443c42b877d19de34bc3c487850ee23484243847304d60a2c95f809b001605dc7a78ffb1a69221e2aa849690af1df46778d2f0f061eb4080802d005600640918ced01e6215c0bc920e895b0bbc080930d221e1df46778d2f0f0e3484243834108d63f2c699860504e6226c25683a9074e221c6af87ff09c234b2256cf2f15ba2b641838cff0d3219fc35d835525420d844908f3d027607742564fcb85de0404986910f1a42121c7e5931184fe226a7e5ccef1a5e3cbc3c4826f19fe3f2c69684e10276096412a87cf261f003404c4fcb88e611ac2b381691f954c360418c4918b2443e01e80a90292443c05c530b84e6023286cc26b21b14c263028fe6a60f106420d9272a60b22fc45d803481f30f6c03c807b01f240b408d821506553da61618f6901154c0e3578f72a603088415852d58e62063c2a74fd3a5aa14f204ec1811fa63cb404e52ff86960caa97ec15901154bee02282f9048a080297cc5550a9d4bde15f83310581395e13a8e56a5eb09d40b0808a8e3b1c7434b52f380ce00d2978c5c3065549a62489268a32f4afc8cb82bea5df0a2c15f52ed8aba125a79fc64f0ced05560aa8f3ea5d70f841dc51ef8c0e47ba974c7030d2d4b9e3a981d69aa301146a852dba5b60262972c3550c0e419a806d00d0a194b8e7408ea525c30a8c8f252df84de395a883d107097a036a96ec17707c206d28cec0a123392b0600b8ac0a5b71e3c4248646a5b300947c2843c92db178c4b652d78ae2171296ac8230f22025a969c29325a33dac045445d88ba004422f92cd06aa1e8c967c77104c54b361aa815102754b2e0ad851ca5930c0410052c782ca100c1dc52c5846a077c10052c3815a044c06f52c1829e04da95fc28b01314af612082daa57716942ca8696a57348148fe52b78aae4ad62418496a56712142418e9ea39f119c8e752b1808e10b2957c6f90c063f9a956c20f255715bc2da52a980ce170421e52a7890a125a952c26b01111f46440872688c71814138835508c61f443d087710276003c8ff52a389c2051c09b52a182a218141aa90669beb137c6fa529f84da181424b929da016186a8bac4df10261e242ac911f02fa013c8ba529b84d60a2c7b6529984f2022294bc0fb09a94a562ce8632a52701e485dc43b01e6242240ec50d21762072948c18d10d54a3e38a8632a51b0fec90bc23f05b546a6277856523511b460ac830ba42e022a087c0eb0da10426087830b02114a2e19786bca24b01a4892528999de1df2943d05d0b994a160a68ceea5070d546d05281805e007406f4c7f809231fc104527f845a49f67d186d2a4f73b5c93a8e96a4f3050c8ae527780ce10ea93ac44f185d49ce079903aa2670c84188812685ef005c899419b83360bda938c479085d49be02480df24db00bc103526ba26601da934c1812069499e23c8426a4cb2524210894ca3b705ac06e4e758d3e1af2069c0d3018a00d2534d077084d29564cc89ad06ce2692529c38107060dd453449f994a60dc44fa836713f10dc6529836b06e2295252ec27f23b52966139826f1ce90e1e173838714ba29641bc89f494b7135421f4a5393ee294c1be8a5a94bb0e1c1b9837114090e1e17482e714ba294c1c389f6a4a30ba41739250a4c73ae474b84411dad307e3878c1ea4c305a41da525fa4ba3a9c2278e78a4bb11142248e84893314d424c4d8981de067a655ccab0302362292dc0f101da00d292cc167096e012c0705257890e)) (q (ReplayFast.packedGroup 6 0x1e027a6c10501710e2e17082df02c21be41c54f4189e6164a11cc23900f241c403d423980be0174798823900fd3cd626f92189e43010c8214eed822e41626fec0451e8137d68119213203531ce9768c7325f937b60238f4c9bcb05048224dc990021e2440187b70516463c95f4777818600d237ec77710de1bf26e1c41b209d35060bb809e9a5f05048b04b9d82824482289c417095e144c6f24b998822137c24487ce9717012c2154b2988f64342585c04708512bde0be84910ab2137c7e94ad98922025a563c28b1e6a4afa269c49b09a52b0e26f915094bb016c82048158aae48a440a8df491ff1064035908091a303cc09146558caa11da466cd410302372245dc6e10df922d63dc8b84915f1aec06a914e915711cc7d481bf0a9d229e19c86d2866f0f1c19b454588ea020c2a282ac8fcf03ec0cf467f90ea218435e43eb866a1a6c1b686e107d61f9c37d43619f060d84188867f0db1226e35082f2912f03340b6488782d204ca442c6a1251521e601580190fab090410247c58dc235723b5c6db0e4d06961ea836282630bcc7ca83ea816f0f5432e4093829e45a2048cda30122050c70181491a6a00a409f8019010a036408b8c31029e3bd492c8e99089e3b62048cda3010633143e280b700020024046877d1e5e024444d8879050239b41aa90b904c102467808da30f8a02dc000808d0efa18140418cc50f0a1dc4005916d0122024c8328ef5034a1f54618801900422234449816902d640b205bc7d518621f1405b8005210e020c6628085005600647b288790482080413e827f034902de3ea8c310f8a02dc2aa8da3173a020c6628b9b011a1df43c48cef1df621e444b81311c0605e4443809682630064010888d0262224c0dc8189031e4392098c88508e605dc2a78f21115604c412d876a912f020c6628099110f121c76c48798106331472282ad051622823eac46b00323b6422784531d323bfc2d0842a8f8b021423a846b00560064133826b04e61f547228f011862082485b85a71dfe114474c40b79b46020c66280b71c0605e445d889320423b6442b8c310faa1f142b28ef490af121c85490508f8b368c27080b71c064bf4185878309521eb43e247d5810a00ac00c826704d61f5472240b7816e22ec44681bd11251f561208200816f00ac00c802100524c140418cc51b46060477d8085003200a42b38ef509c2229c44681c711121f5425480b701be34d23eac30b243209bc69a81651cd91f166d18083198a021400c802902f240240d991811a691dd636d83c30f8a1f1c3ba8fd90fc621e439383eb0ab21bf23b6c18111fd09867b28f2f04c20974230800f02751bfe33a90908a3f124c96d43e9901244221d4c69b1f490e9e27092c11f8e022a159c32505650e863718726873f05f46ce43978cce29721cac26b04de38421c9ce1d071f1134720434398e6022a19bc6e30a6e1c9a0d5c6b103550a5614a81368667015402b876c834b0ccc0d2916d053239b41aa8da2866747fc13186071e0106d61a1830683570d0c36c41a5a50639aa085c14d06aa02341c58dc30f05039623a846b04fe18da042c1ab010a020c0d28ac3158e042c645826f06aa226c45581ef01ca225a085c10b111a02144448365074e226c139826b03690a5622c8096834b042c44681ab010a0064010833311360e9c0f78077112e0a545948b2d17f600e4028808d0efa1e2407288ab066e1e24442825b0ed604c40d28096866f3f240d2c4871cc503964448337109e0d6c7c183d5115e069444988a101ca0aea14ac08508e60d544558f21109e0e5c1ad8f8307aa235445788d1034a224c45086bf052a060414c8b9916163fec5c5438d850e0b62199c26f04d609cc085888d010a22240da8e1104de09cc04288890216223413581b51cd6008482c88c717f6199c7368303a36241420dac2f906020eac1cf83950606234445788ab0dc20ccc1de83e90fc6208437f86fb09f61a6c35186a5119a230445a86d90b4212fa0d5c1ab04ce09cc135826f1b42356456c8d6683572bdc579808318b2042c042802b003200840148889111a226c1d38d67035613ec0da88af052a234435a851f260a06bc6a3816703aa0c1c70a833f068607f42978897119a23042ef85611bda18ea14ac88906660db4455835b1f060f540d28893114203941458294836b06ac085888d11360e9c6b382ef07c20e3c45a808b0f0a1e0c3ee87ad036a0e321c7c6bb01ae3e820dac6f307c222340418c5908e611ac25485230aaa07246a381b502fa15946ce41ab9136042c44683a702e6035c042846b003200840f781fd00ee10bc5e98d75089e363a085c085021606ac1c78d9b02be05846718d671dda222444d83a9073a0e4c46888af11560ccc1de86e10faa35721c7c10b029e221c0a68d2e838706ac6a3814f1bf506ae0a181591b35042e08581c3074206ac1ce838f02863bb444d438f83860e3c7e5810a8357070c1c7810b010a222445781ab1f950e861c78d67028637121c7c14d02ae351a0e1c13f010a3f7c6fe810b096204fc04282e708ea11cc235838f038614a41d0885704ce22ac1ba8b2f04e609ac12a8e6b1c22228438392bb059218d242bc08508e611ac29483a11136215c389828490af0b3446341c3871e37f408584b70386443c42b438f871e213a42bc085003200846c78d75089e) (q (ReplayFast.packedGroup 6 0x4e9a081c60325321e1448092210dbe1e043ca8fbb04f2054c27680bb035e041c08182c105860a44147935689db02ac05484eca7830db416053bf867a0caa9dec5ed0ced4eee0ef81e10b994ee660880671faa4b529dbc067087a4ed68f2822124254ece005916ca76302bc25e53af8ace13bc82e53ad86aa47ba9d5c18d01494ea632886570bed4e9e3018644a74b30b44368c129efb3df41b153a3899205dc29e53a185fa03729cfc6cb0d8e15429cec2770df21882837c60720dd062e21e886b0b7e062c0c3939b9b4a3cc403f53998df205442865397915e0c1c35a8526a72b020c20c91e510d6062c483821b04424e4e171843ea723016c8944fe3808a3f8a9c7c49b1e2603629c6c1051a414e2e01792348ffb180c24587ce89db13b43fe5389a2ee200a9c3c60517314e162e1843ea59305141aa92c89ef70b8c07080db06823dea89dd13b0d2d4e0e0f08576a7031814910537fa66e16b421e537787ce4dda9bec55717d1464e2779192a6f7180c30e53798e661bc29bbc28d04d20b029bac7210ec14d4e27384628237046c9a95147808a092402d807d1aa2044c8a680a50b7a451a9b9c4e1245145961909164a6e32404310536f907200147b29170a6db0a344c6481589be20529b5c37f10a54da60ec916ca6cf1edc8b6486585ce0bac103458590ca20bc2c253658b5e4cda9b1c6070c894d860218113015a036a9afc245046a0caa730c0a71cc1423e148908ea6bb09b47a48f4f0af20764102820726b70c0414253598af23d229abc7cd0f5e08ba9aac0ef06554d4e17e923481d33eec2428fdd0ab603a228ec17b0a394d464249336a69f13840a88462a69b24047a4534b8ab63bba8c5c84d231610f29a4c1d9040d4cde3039336a68f10ec079843d0b7e1064041860504da3d2430e85790de64d1c091832b03263e74143917103b200d40618206a68f0c441a7834705563e742a185490ec51ece02282450f654d162739228a6870c048ed451d828a1472978c43b087a354426892f0a683064c1538f9c9823107c60851fb84ee211a872c2e300693d261368f489fa32d3c2218b7a828305047e84fdd8c0621247dd890104da0a348ab861d0c8e191415f82c125ee43947ee91fa828f13840a3533f850e4792608d25f23f2304299ec28d0c8d4cee18083b0828f051c28552f9854e064c052529f85de03027c7c4e125da48a4400420b846e082a7c6c6031006211495386470e464be2074c26d051a03a494f82bf25ee17547c791fa8b7b16f47c647b385fa0802272c301024503a6146826d0c06103c247906f0c8a138c27288451096202c3db80e90c363d3c97b82bf0b0615f40ed87b3045d4ce6033843d0b7e21b49095163a2c611da909c86b2426479299bc28d0c894cd6226933388823ada998c353076d4a7694e92aea65f4b54996c44f265711346164ceb82ae05746754cd78106016c0228fe8905320a466b8ce4a27307fc89c532984063eb416d532785ce0bac1045325847e0bf4101532382ae05846f85321807e053c98f8f5f011906460318190a63f13840a7850ca6370c0498d531d84de300298dc16521930ffc1dc5005a1920c940329004a633019c4358187200939ce36486cb00ce10fa6d5ce73029a05846d54e739ade053c739531184fe19c42ce82432382080c1739310970b055c5c25317893612f2848c03f029a0d54848808ca62b0a7c0c580a48497092c03f4bd789c2137c5eb5313890a120460d5311a6220a6c14f90c7080a093416d53119ee2028c16a8063031608ea41dc11710754c362408483182d38161408cf18e3e18ca52ece0502be33c2345c6c9087d092e8f2829f10d6297402d824f049610f421d868b01f63c8a87bc47d21ed4b9624192db89ce1f3a96aced508a23072163c20323e60b1c7b8515189be181c8a852cf8ce24a52919c23f24654b3624284811d85364e27084df1b254b26273817b02714b1617382e9076d4b0e07a80ef24694b06254830a90b3011442c52b580b63c82957c55b25694ab624292eca543119c2388638a517200c95b5283a40a021a92ac01f00660802919c2f90405431e48390c6a41f1b2c07d832aa3831b248e051f588fa1c7c0b48d5ea3bb052409a51bf8af21bcc31951b98602080a821c0f72085042e137810aa2470544972433184f64aba15dc33105753dd60a091228f1b051c3c64a53890e3dd21d3c14f074d0dc65298370a31f11f48dc508184fe42021c5c27b0715460627092cca2d315a496a445d802611728b0c44724651e4e01d87929b0f09ec6c351218ce246fa85bc27f216d3c961368f24a0eb010483a485385be214a887c0432585226e197889aa20f011496250e587861daa1d0c3c7074117562ea92aca1a315ac92a4e5f81e647d20a5c14b1cbd42fe0c983dd01491e6635a91dc8b6f183c2db42e38d961e62170c2e105c642e6303826295bb11f456e50a987fe0b6a79cc0451e71038e0718202a1231e1430392cea10319c42ce82e58e2618ca05fc03f05ca0b7c05f915ca0e3092403f453d89be14f282cc0611e41413e3bf904590064bb27d2c0491f4940b60a7902ca08703cc2679106a05b0b9417090be9f5f3ebc32c47d5808a1f52810c03d010d3f4e2b885e91e293f2e2b385249f8301249644fa9807e3f048fe4fa5860223fc08892349f2b16843f240bf817e) (ReplayFast.packedGroup 6 0xd42fb80b30b721a3c252861308ed2a4e1308aee95172a2c1308a92820721ac0c38102a667139c0a68462849711342279333172a2e44616824b023a4c62919c27d246549fe19c927ea7c3110475d53df9da6110475a53dd9db2113c61853dba3f2107c9ecd25f18254f5e769844f18553fc61ff8ff0a7ab19ac16a53d3829e2f4a221d3d327aa110c60953d5985a4f4e22884451d6d4f463c390188fdb09f416947978fda1e5c0605371a6e21e129e7c90126f5453e35c914ea79b090c9e5c04520d54f26030843e95572aac554832aa78f4494268843ea78b1b1c32f53c380c201da284c4df0a114ee662b8149188d4eae18093aa803b00bc00e80e0a7574e2c7e053a586623b42770c1671dc14e5608b8080a723057404650d384fa46e242cc3ff10b11afe86986bf272211349ae9346a7234ccc9aec0611bf94cce99993479daa110c75353418d8a1b1c3b353398c0a09cc01f932ca1a7434c35f92d4a34700fc8d1532da3463d8a989d31303ad4c6e832877ca62703bc0e9514784fa4c6a869c6bf2659423e2e08696a0d31e1c3214fe5889a33023ecced109563482360c6750b761f6491b86c104753f762498bd18532218e43180888fb319d43ec46bf848619d4205803f0d7e011484492bd20d60a1c133827d18362f4473182611b1d306e6588c118882329235fc2730d7d2f4601f8c1a8d7f1afc608840b048619d416c828705b609f401f8c1b1cc609845e84f3d892241a260dc487172702243c2877d0ee21e245c94c118d7e2eb25c9d3b301312e3e2bc9369040d216613e82da8663058419846bf90b209cc227841f0d7d21662278cb08d7f1afc121867524be2dbc5b587d98b763f542fe923700d61b5c19586c185421cbc32f46bf807e02243be844f0f12432c76c426186aa053413090d28c8709cc04445838d7e1b0432040f980b6406c07c90228afb052404340bf8c064692055c0ab1c62113c2268bf51f1a3902055c0bf1dae15f405f93b904f215f405580bf081e307476c90190c061e143be845112023eec4248ed524423044033843d0b063b4c2f5d1531b1d160e2d686f327560a1c160864307c21c8c2b487650bd61d8a2bec0ab017e4e4408a81031d4e110c7c68ed489c705248a990d28207016c7f18045220a10647398cd7272902ae05f80ab18224ce496a40ab807e02fc6f78ed725321e143b8890104f2016c2718ed90c06455c7b18ed5008a0924081807d1a42040405544e3817e37bc01f80bf1dae4a643c289011e92011402d803f017e3b5c94c877d16d62dbc20785811daa21b41248ea700fa04040558d21228e3b4c3028c1b1b1d02ae76b857d0842160c2bc803f25321e043ca87850ee2240413c8b6916da054c05d80c1001e02ac05482ef04060a141b282af22da3cf414486e10fb1040e022935d1dad02fe08185cf017e00fc20f840f089e11045c7885904f22e4c7c68c3109c630ac2428067087a16b42764f8d80b63ce25c9c03f25321dfc3be840f220a063461884e31f3a1214914828709ba3e3242cd26324f62e5c42c4b8f8b9e21b49d287eb96b62d5c07444eb86aa0982081c44f089a11046168b9110b23ada074c05b1fc6440a05fc03f09d62e4c94c87851092110405f8de300ce21b421e8e030b5a121499b40bf89d62e4c7f2803f25321dfc40192af089e1e1405f8efb090a3f7205fc4eb17263f9407480671ce600fc94c877f1006113c3c28771120202fc9538b8e817f13ac5c98fe5007e4a643bf8803255e113c3c284950aba02fc7ee8ef4817f15542758b931fca03a4033843b09a210f42d6803f2532113c3c2884909de02fc0818141a67e041a081ce7300ce2e6c6188d352316064c398854e817f157424a84eb17263f940748067087a16b401f92990efe200c957844f0f021fac3be8f2f0f0a1dc44248fbb120209e42e7840f02a6050405f84230b0615f484786032452040c35f8640a11f019c7398b8f973630c41248045268e01f20a0cb8f0842455c30d84610282368a074c03f2532110422787850b9e2d545ac80e91d753f962e78441089e4e9402d803f25321dfc40192af10da3ad45ab8b5b0f021e543c28901049201148a3807d1a3204040a98f49084202ec0548d82972709ac275931310da3c04242841f24f6016c21e85ad007e2a6c0444b8f82ee06a47f28f9c89d700fc9d392990f0a1e043bf89010f2a200c226844f088230b45c98dff1d6e2e3c02d92af087a3bdc2d68d9f028613ac77f8b91172a4f0c9a08d3089d700fc94c877f10064abc3c2884912021df413c840f090a180c8ab9229020e19042c1857d09d213ac847534180b64bc69a092f0a7872e449e184211e914f0e05a804500b610ec26684d1087a020c05480b3017623fc54b81010b8e01f49a082451e454e9e2268efca6af05340a18dcca4a705ac9295313883e498a7b5c0ad03313bae0b385269837122496d4a35946a3baa54dd3510f092a5e20e81e1006928d62218eb0905b177c51a46df82864452276c60301121e143be877f109248a440186410a62125a271c03f25321dfc4018785109224043be827915362a5c20793131836125c301922922ae155430e86df0b0615f42768c170a62138c6fc8641105a0a3c41992aa89db13743018a9b152e06347c6854f051e1c8c32092ab10662f3c274882c85233dac94c4107890a))))) (q (q (q (ReplayFast.packedGroup 6 0xd20d8d145183a06c469047f389821f920d8c59903623a9a374c1771bca360222ac17720ca36020d8c90b0f061eb40a9810519d618f422a848f16e6019c21e85b90b7e49dc739890b0f061eb43c087950ef6054c30a8ed3099a45140908105036219d40b789d08363155404184ef23d61ba401d8105018202ec1778009015201c411381b10a9e1cac30946e98aaa12a423c926723d6148c2cf86e916d61a5a22ac06719d610f42d6890b0f061eb43c288490f0e054c082841f0c0619141438f9d02ee06cc9f481050b3211548a281211da2363c0b784e111b21ffa22ac52f0b9e13ec22a41b182ee064c0d88aef241e0f842afc6d706a1115622a87f30abd4fa69f48ed2a88b16847ff53e9921634be3be8f2f1a5e363a7e8c5591da12dce5b981b299d745146758fd127d2301c8a2932aa887114c68853e9a7d233ac7e8944188a63a529f4c44f19d53f46675914527d2301c8a28bc1228a4f6c0338e73090a180c48587850efe49dc21e8849100616b42df92af092e041c3208555050e1c8c7ce80fb228a2a8c9eb84071fa14fa6675925f089e342c08280671ce61214301890b02a61e143c1877f10921eb440192af092e155421e85ad0b7e041c32082870e463e740bb81b107c22d047498fd18cea3f443b352eb85de4baa675cceb27cb3a1494fd14525a933ae8a28c1d04e633ac742803901121e043ca8d2102a600e413e82430c060414482857908424a7c1014ceba28a307492f8e6304e2398c6758b731cc600e49f24b7382ee21aa2ccd1450b322dcc5f24c2388a637fa2cccb73184645142cc942922c2247c245914527d251042cd8c2ea883012c215847b185d4fa68a2827327d21dfc401942ea87f200c3bf827327d3022c86993e8a863157497e8c058efe200c953459996e650c4602458d8b321632a1bc5cd0bf150c68a28441180d30165b99145286630129ddc5cb25ae3a367c2820496e711245b94d77828635da5b9c44518462dcc31e804904fe10c42258ee71d16090c338859d040a4eec2fc4b8b88f62e2a5b9c445184650dca18943f1d1a434c5b9543f8072181c24584110c861df43e7844b287e434c76a543f9d0e13846b950d38486168486954379cc6111461194311dae181c7f78ed0a863247c7425397888211246034c0998124dcc5e6525d86824e5a611d43124ba50dc611543d8af23f0a611d145184610c4918543b8af250e6139861aa86f4974a18844b1da950ce8a291f8a4bb50c4a14943124ba34827ffc04d1ffd4976a198153020a242c3c08795286e168492e5437807210c492e82430c7a013421684a901820bbc10381e103be173433a85f8a86737bca18c44128610b9633982e4a3a337448e85431a28a50cc224943122c150d62ae92b8a863122c8a29435180e30bc02685a1085611e41399430a86b45147738c06a8671124a1946ff84fa1bfa7a0c4f11e8150ce8a28be4a8634fac1a1942fa5da30a2a16c59b084d50ae0bd9036a853451460e422d867208b2a13c6f90a2150968fc8e84a84700148b65421a2024ff2a0fc417008e3fa2a0ec143010e506e3bf8803255d4d8e4249362a83305246c748238f4a208aa0bc0f309b1402e9578e929a93402c8ab4a9384e22a4a09acd4902693b36220844d1d993b2e220844d1d954fbe02293eea68f4cd49a3540f829235a2a02c15928093f7e0b783b89a0b34140af940e99cb102c7ef4cdb99b605340b08ce4a3bb050c0ac8d909a8702a48ee4ce994b224fa38ec54309a91c2e385871c99bf33a40a9814319bd33a66a1814919d10ebe0b28301075d036e25880af01b52f265e4815902862f5282fc47d20bd39c609a8139001e11841314d6d9ada05340b08da89adb35b40a78e70a6af4d5c6b681571a99505695183e4a82712ac77952a3847e08cc1954be382f22f8c9514dcd9b9a055c0b08e069b9b37340ac8e70a1530f549304e0582d20ffc140871f077238140fb90a8a8230c941898122a81f05747384d059a0a058469c540d829a2f4aa05c45908b61f6a9b0c04326c20384176832a9f9713bc0b38fcaa8130a04947452b88e214aaa03c48519a13f763038fdc9dc3010c7705405828636a2a01ce07029e35329ffc24327fd33c62ce8cf0a803045c03f53ff8b3a434a9fec71f08fa18e25f3c68909792f265e48be699e319c467853fb8b023b529a4c2fd269144d6021807b226a01fa9fcc3d30cb94fde3818764a7db0a749f653f58d921b142fe4fdd807e3f729f9c28727c54fc620082daa7df0b9c17582008dff100437f53ed85420caa9f3c06307a24f9a998c30126614fae0ac815317854fa60ab815917f94f9e8e093e6a0c70124432802500c6418a9f3c207277f0b9c9df500780ce08cc2e19006a7cb02243be8f2f0f0a1dc45498d8ea7c719d45454fd18dae45222dec0650b7931960a68a9386aa47fc00781349517100416948598efe190a35fd38d1bdd070635f91450d7e07048f293da83831afc8a281c084973f44226844116bd07060e086bf04964b520e0c6bf228a1afc14f82a30536185401f841f0486102c33a86ff10b2099c0e08a8b1cc64f6c1438e7315264c62545c03f089e4f6c1438e7315164c620e0c083062a0c5c36b8c65252221ac03381c0a113102c33a9088a6eb19f434386c726e9070620c86d70dde15ac0e0847f06a207a40fd81fd05fa) (ReplayFast.packedGroup 6 0x4bdc16087750c7a0ba44c383bd057e22843348b13045621fc0ce898b0e8e1d5c3a88993131e264436d872511363ee4440487f951a111c02290911609067631e88d905d2261c16083bd06ca25cc173898506320c740d6855d12b225040ce83ad0e5a26444c986a710fd2c4e31488d916262e8c5658605090e218c6e480050002125c0d490a68eeb19dc2e78853131e1d2c3a187571322264c4c586a70eea0bca4acc2c103522562314c6290e2a512417482e728960ec41f08b9b285e1e147dd88d9287a0a34160544b850618a2a24c6290cca50f41418980a87f152421d542f8c5250f4045813f050650ba586c431088e092e041831b06320c3c18e824b16be2d1c2248fe1155526be23d859b0c6118a646c8b0d16560f9c15a943f06320c3c20689af0c5226b2a23c051257d50fe59588d9161a50f415a8319061e10341f38978a87b09ac46c543b809a0a0c9f4542f85d20b9c38a83b6935f0ba41738997932e26741b989ae94d70dfc1b68a6aa7df118428748d9964223645868ac528764fbca17520190064804400543b95ea050c045942f090e05e43be8789012e013c18c831d032a011444a88931fd150be57a81790286215c551542d890e4bb2a14c48702f240d43c4880125d9509e40092a6a58b05ac962541f8532181c1378862a7ef09bc7ee5189a3121df29f7c267213d4fa617582e70b4e082299dc27f213d456617582e722b1427e12093ee91b32c8499d841701060bac176909f00ce23629f2c45317214f3e23d942ca13f427c2248b56a74b4cac5a052c58e3e4b1299dd33b164144b623e912ca6772d048a2932b889e2a8a94fd29f1532110454a529f889e499e2248b38a36f050ca0d9050a30312a4594509fa28a2a8a848c2eb05da106484f4fe180b6507a354c6a9065a0d9c7f087fa944b28941b98a16a0d31a9c45d4cf1928a250c1b38946982b049c06c4807807e09bc04690910efa003c797918087570a04121859d259e0eac101461f84fa33c20d8c24304fe167496782030bfe1c640da40118b3206c4008861f090a45144039069123e30540ac92ed100620043bf8bcf236e021a834c807090a1ba448f8eb298133ca48ab4807a28a4f6230fcc09100e019c20c8011036218f48a2808320d2012c7f4891f24ce4a7c40188010efe2f24043808b000e09ec99593730c3e2ff2995c4190106019c0258fe9228a187c5e55267923e121437490e588a63bc2834d1451fa33f449958c069fa3113ca204c09900e30240d84c0b84e6022a604c63d0092019c20c808324ee4b648724b859816113461b4807802206c46048067087a16fc2dc9277123e1064041804b1fd239cc8a2880709a213345c2943f253d2e167e888030efe41448698b849fa3121437492a70aaa070c33a840720d241448a98e650f0a1bcc13d93ce900f247c8a28807287e3f42403c067087a16b493b891f009645149a592a71006201c3bf884920a2041c09f82871ef63e742599296981330240085115800e48a26f5c00d245137962038766981345146f291151bd64a7c40188010efe190c933800718114a7e242942e9bd744546f55267a2ba050c5e94deb80ce39cc8a28aa30cea49dc6f5843ca22b113c24286e9222a3a428eec1570286358a88ac0671ce649dc21e8b410cea37ae26884cd0b7216fc88a4de59bd63f4440091451bca001c01f92291816139c5e64de59bca3f468a28fd09bd7113c01c8de52015004600885991d4d004600894288c3f09f42a092d91f8115060338e73046608fc93344558af212a4216415b82b6509a008c1b10c0600e4008804b08aa150430f8e631bd600e48ee80870f0a2404139827d0832020c0338fe91ce6186c500857922fe48cc0ef9267a292027a6f5c03923ba021c3c289011bd541a62008a618e0a454a2a0c1b10072004422a856d16e647740438785120215045b98a610c0637ae13e830128760b1a530c27d04e6298230fc039274915060b8894a88ab1154834884288ab41242bc860328710046301914508aa004474280671ce64a7c7688b6b24ee10f48e3815909a213342df85b90f0a1e0c48088191b1e138433a84070c3e454c2a185411f3a1d8414f8dea8c3f1bcc382850f1cc6108430f40118c06499c7448e87238e0564008877ca4cf180c20793d71da2471c561877c88ab11549f2461f84f6187a8a9c7690eca1b5c398832a88ab11540339277087a16e42df8675099a13447398b6b222b101c2b28c1f0d2e1cac9fb4455807245146c78143010e1df430191151d1211546b951158c064f5c22a8d8e99d709f499d40119e5e004422a8ac31b21115679791530023103c00891151ae506c62cc914508aa304c2cc845519d606c424286e908a63adc827d4451d651ba682791c688ab06c43748454a36f001c9b94455a28a11545e049d193a247aa7e8d2af18551ba60d88ceb0dd200e48db8fd10aba34b28dbd44508a634c27e8d2a71bcb216440149d189aa1a3c8db46e983621156033890b0f0a212421e85ad028106c66909429036233ac301859913a23ab40a9890b0efa37947548455013e242c3c0877b02a600ec082804f00e217847e144559e5e1ba422a4de582a650f47ff4b739fa23b4a2b9c5730b8d274693b8ceb0362274426684d100ce020c05984170c7a4b6446c49d18c7a019c20b808324ee4b6417188d9809a)) (q (ReplayFast.packedGroup 6 0x119c27a84f71cd22cac7288453226e2fea90ec5571cce396c8f68431029e2fec828877d10da1e2464584e1243a014404b81771cb616ec8458dc4a43b3cbc3c48487243951be1098034a8db103c8a8546b89564862158c21505613d660418f58a8d3302404551cb8e620f6c2a7439f88d2472a12bc2571a8e0e7c62c4d4d86aa35ea346c6910d1a13e262fce6b06aa3532340c6910d0212f2525cf7905b1292662f8a490ba2292a62fc5df0bb229fa466c8cd18bd45ee2218e94886f0b8c01a843701fa1362265c41722f6132aa33c4b3097643faa26c189031e4d7aa13c65d0cb208842e445938096164c21553e9809621fa920c03f283948a691494269e5b05ec0a18f9b24f1208e87e8f2d24d114f685688230a7935266a492a69e6b1ed479a4a6d854e02921f8d2411ab90fb610a93e8867f0b9c19f832a87130fc418483ec87070e241b78385070628821c4d44d141e0e24536544d86ee0dd450a4809a23e20249574fcb88f23f2aa04c0472785385e1378e16922311f44884b0d809a2c3246cc04d11b116f611b85bca69706849a5528d84fa4a3298cce7326310fae1de83ea90e7124c43945778b2a15da8acc04d22b144f627a913ca4131d5c90453af8ce65022967c18f275d475e3579316a28709fc9674b7f81f6513207bc0f722852c1e0ce8b068a2f25645bf45138a2e144a7d2c1651f4945fe024917ea13309b484c47bd8f7a0afa8bac0470b4209242168203115e3fe257bd17515ee1df48eb54658d6e1302a31c0a123e2431a8c5c06123155186301848f0c891ff620887fca8bf053c249817920ca1df48e2800100061e32913c30b0f0a12a44809226a8bb09e41a1c343092d385e139826b1c2d2b1e0008005158d516e0a78d66a8b3018412485a11ff2515e84d92b093132624589545580c23ce2a29c72f0ec915de0f085c10aed51467ea801710fd513e7d782a8a443180c91052378d221a042605173892645ca5e8c27317a1431691b90c4a89b150c86250a38036428aa25c5af0c06122c32254499aa638840c08c74a69b4d343c24cab99563b12573c3db1b11285e5738a1726bd50f61e783db03a950be1398e96a7d30f6c90750e9863a1a5426a47ef807e1fbc2114fc78ca608842b9457d807a43a47e3857ca7cb054c7cd890a92231c4c488536784f624160ae8904a6570a8c83e52f380c24652935c72d0cc12e4e13c828b172548760bc81432439493e030843d1fa601ea923c03f081e13849234fcb896e3f2a923c7cf0efa2e8a91fc7a50ffd482e00b8428a3533dcc3b150738ad241ca7e2cfc51e6945ae38a924ea2bf053c82850a780720232849c47d235141a602d80a48aeb08742ba85c89dc312dc7704fe1808608e25f3c6af22bd2b9e33e8be6942f1a5434284bc93f3053c573437193f20dc450b8a0f06d2284250bc37b06de285a7e4c04906020822078c0ef01e2027a2bbc60b0aed3ee69b3878a9eaf09cc7ee4ec989de3b2279ac41708f2476269bcf7107b6027a52eca5d02b2054c69b4dc9808a49aa60ac47d0e26493a5d1c14f010d2b6625180f701651f6e0288ad88f7709ac97e47a58f4a1eec3ed4b63833a2cf25aec46908ce0f4c1e686f096732ce40ce895903822d0259ccb5d1672114c5514b3996ba2ce418d8319061e0c749f28aaa96bb2ce49ae923f17212d261578fe7107200147b291fe825b121c097878b0c0a09cc321808b000a00040038097025604b484991fe967301341219158825f1dfc3218007025d2c4e033843c826f1e7c09b4b0d85ce2a9c46c49898b5a4cda4acc95913122d02582c6850d2a0b9c17684bd01c12c060028f4e95db0a1c559c4871f912ab60218f56954f09fc121859d04052a3617582e70092081a4c9c26b1fb926264c4932a9323020c17582ed08324bca4c4c0451311262e304847d23b126265cb8989089a2e424c4c2eb05ce16748b54985a28a02aa4accee7172d236618d830f27d2236413f825290ff11ec43f48d985d60b9c2d3820690ff166c21547758502482a314c5571e69067646c82b50c52067404180ab0eea2d2420b887f009a3fa243fc6290eea067446c82b501562d243ab8aad00ce11245b1477591b20ad4314819d01560bac17387750eae335c0228419167221fc3c28901161a09249ac820690ff06743ba88d9056a18a4055875716024844574477591b209e4187831d05ce0bb43ba88030efe022c8cd9019011204fc544803718291dd646c82b504f218a40ce80ab01061dd420c806723ca10f47f482870b5a00dc04487851092041c43f886d009a491a43fc04d16951dd646c8279253e1dd45828a9908a62d7ca2285a115da2d743f281430aba13849604775833a12045868449092e2a342ae9445154d1d5e0418fe0833b2b1446c828b03390fbe40188010efe1e2452943a5890e0e94529809b0f0a1dfc7dd8803058206a424b43a58f161e3c3c4877f1f76200404582c1035a125a0cec8d904d6236415a862906360c641548973050a0d941738985131a06741d2898b0eae1d444c789910d360cbc44d87c710be1af21d2c87f06ca25cc174898705ce26142ae855b0eea26241d287491322264c83483ef07411dd643f87bf0efe1dd243fc7bd0f121efc3bf8a5315651dd60d6808a8e4b121c6e48496833b236415a862906360c6415482e7130a25cc1428365131a) (ReplayFast.packedGroup 6 0xdde6c689fc856f0ddc15b89e290f72824506837713e51b3e43d86cf14120ddc50649f18d3e1a9452046cf90f61b3c50f837714811b3e367820d10ba278c4f88a2f9fb20e8243dca05140e280c3b5887b0d9d225e0e28896841b0adc1064a2d867239d24f6ce911d2e1be4728494194362504517497192e227b24c1c93d0bc6178451b497f930617744bf4a2b929624ec29b8954944f1b3c4c3c87b074118de45780e31f460aac4c381cb0eba1d5409f88b50a56197451390e103fa11f431b4987827e0aac7d180e3115e261c45a8527073e1c4c3a9865d144f0a149ab8a2b04e205345168a2702ae34fa516c1571a9d28ae708826d144e35bc0a18dce944f0a345284a1d88d611cc29249f9a69637ea4e5c1e10d2d129e18280c301a20b9c3bb8a9708da11bc98384a6937f04fc51689be93772f540a68bfc931f0584708498787f20b224b6c13f135226fc0958d9a92cf119c2a7495f86f235a24aec95f12da259c299895c92f7272c733496d8a6a14dc4dd42c98682038c20693bf037e07140e58fa3131e2cbc0a68af885573e8c07188af06820f3c526840d277e072c0df81c50d964e7c155897b059225b24bdc527073e1d4c32c4969813e0aa2130c26f04c1087e1e7821f277d1a0e1a080c30d0525061bb89fc8dc701ac9c242cf810a00d2166c1df04090b2616489f916650b260b0814d15f508b6232846d0a49047e53f8cdb02be503a071c6e3109e22bc08f8a1d0722038c16782c9059a0ad43ac894112d2261c513822d12f60dd44cf4a2793060dd44d34987930e0dd44b9496992d20dd44b5420d841a49fa4a0c93d129225044a8822d841a08b419c869f24f927160a681611b4d038e50e8341060e1b8c07189c5022e39a42d0902c938b0d0450e8307023e0b341c886e3115e19d47318a27138a37f472a8061268d28a6249860317a1289e5ff89c5089e39524e2cb29123e22d467440e38682287408f82cd059e1b8c07181df1e96289c4e293be944f1b1436485fb1669287608f86b9060a0b3c1668341158237f40924a1982be33f2295c4690a55277e4fd8a1906ee28a24e0cd451cc5043e29d810e936f3f442fe8e8a922f08ec2ff45fd9fa24b5208fc341115e213c37189b70d621ae418289c10bfa102c78e87e5023e29748a2891713b1270645787e50dc6213c1a085fd1e3a49740e5811f228a245c50e89d8936f102c4ef45fd848617fc2fe81fd144d257e4e089b70a76257a4ecd2651af639546ed8c9d1a9a2762513ca4d05a9287650e8d6b02ae352a50ec14d0286372a505c6c50d8e1d7a4f4c59d0bfd279e4f48377143e28244f389e293d327844f98a0313cf083451549c786aa271a4efc34113be090409349df8dc6277c9fa8b9493bf0d0417383f7060e44d488849d982f227624e3c26f13ed268e6bd8e9b02a23952371c5cf03561b8a479c8f313d628c42ed8a3a924b271c51e491787a2065247cc55113b6399a1d1c3a3122e24941ba88f8931f1b2c9cf896d93b62e32371c98f143a1b8c4b649718bae178c4f446e38dc6173c2b889711bfa268c4e2c3f52265268e2e786e30ae225c436483410d720c1c06181ff03da2a0c166808522722bfc20b93bb0cce16aa4b8c6c904464efc2e483f500c244ca4b6c5d712d9129e25386f10d2d1b8e4278a8115060b344c78a1d12e222bc1738f1701a2033410281df1f4627143ae89a30b9e1b8c4ef89e71416289c19c85d90d3e1af4519885d1f0a3f6431e83c893bf102c20387530a4e277a7d1c6c707a64efa78bc341024a0d04183867d15060b343ea81df277e0fd40914a839502287416a897103fa270a540c98f143a0b2452689c792de17644e34a4d879e1b2411093be931f263c16489c8947b2a0c2ed8a4c931f213c4d38a81130609544c749ed93da176c51e4a8192e207f41668a80943b07dc16789c312e30d041738971059e3c5c1fa8f2314393c5e4b88241222129fe0ae8cda92e317842ee89708d070c1c34180b29473287453f85d7150128762e985dd150527fe51c8a1d06ee27fa518c21d14612c4620c92309493292478b8a8095ff0d041738419224a1dda518c2230eed28b62838505136128ae116869b1f461b3a4efc9df1666055c58849df82b2058457f49db93b6277c515853b1461277e29b85351459276e4ee89db0a66277aa3ac0c301a222bc3bb9305116e2244281c5031cc926fe4a989b50a0626fa4dcc03d06611f2e4d9896f12c226e44e480eb06721f2a72bc2791cad40b65fd902d1cc51dde0688776a8df085ca3754738dc63f6414683c8a8e3139c2be52ff89be155ca3546518ca20aaa90fc61108ed487679c85a104921f9401288af040d4116243904495ef124457b51c38f121f3c04b84dd243d447e799911ea26f471c0ac81b6a0cb004c8b8451f80b6028403c807b1a6e03c497f445f88be147a816c44f1ca1117e22f84850902121c7368e5b10da322a22fc78512021df430a845f055d2cb602385a10859147e2ae814f0116457c8fe82791b8a2fec67f93951c21117e22f91c31cd5117e73586f50dee155c2aa814f081e001c22f8411082a003420980870f0a1df44248f2f20ca419c81681770a3e173c90e8e6d165a1f7c3fc8881106e0e846fc8641052e16d228fce67226e39a47368b2d08a61f7c5fd888120460e8464582990a3d44de9cf872d0a9e))) (q (q (ReplayFast.packedGroup 6 0x1814481812c88473d2441c88430f123d943c38ac725310dde2bc831b06320c3c18e8aab0b022a5402688648497129c2808423094e1404282824b01560ddc24c8b16849719a415191e50496114c2238a988a0b129c3368b1a8a03185433384e592b22c6a253c669094e18544ac8b7b09ca0fc4280806708962d3a280d1411ed9139630a895900b61d5c59e803f254a1e147dd84cb22820afa265c2eb05ce089c02286270401129e15a8669172e02ac253805b0eae110c5b19023220a3dc45748177168a0a1c2419037025e2b4c3df90a51075129e3498685094e132c2d5804d1322139454c8447153d13962258453169d132e253830f06360ad412980ab10ca01341ab8a95267e3db2253c2b501562aa45bd8b4708922d7c24cc04d1321108e8a28422888726143ab8b3c884726143ab8b1687e3256454f43d18f12495a1e2c48717250eee243803917250dde58c844915210d5e54a926716790ce64cd836713510c261458abe859f3f5400b90a108d21844214842b0936400a166c5a3099507fe0ff81f700f50ade51f85e313d50aae01f876f0845085e2958adc8083010483a84ab0f2d084e34484c081c70114071420da2f6110c92241f583ea34340a98dd683eb05640af8ce683975014a0141c584d633ea0dfc17924010496239846d006903ae27880b281c708d4166402d868200b420184e481a30114560807a80eb35dc6eb407388f610ba016c0e3068201cc18f840d039606fc0e2807503ea00b411a8124805b22bc2938213042e02d406880c3041a03ac4df82cf005a366c0a6947481d70214a37930711ce236c47d88eb11d227c428080eb0931083611b81aa83eb01cc03a8213042e0d04071831f081a07140df81cb064e213c4578fad0e821d3c11a823703ea030c106808515fe51bc1d18b11056d083618f840d037e07140e5820d024f106420b8b1122f501d61a080e300e622bc1738075024e3eb406880c3063e10340df81c503be1d4c3a7874103960c9c465820d224a088c155903f282e24943e542ab8a5e505c4ae420da60a00d445588d5143a224c29b897a824f01d41a080e300e60c7c20681c5037e072c42788af0a4e049c3ac82ab137e26941bc8d6902562582093c84f024e08344d4884f134e01d4427896b0682038c039831f081a072c42789a1109e038c1a08073063e10340d081bf0a0e256c5168867104e158429b884f13561d244d2420d824e0d040718073063e103403a81bf0556141c35283790dc2083443a886f10c21f4c19c830901c60d04039831f081a06fc4b14339878a0d5a184ca2d1cea0c246ae812b12ad0aae1a080e300e60c7c20681bf12ca01d442780e3068201cc18f840d038a072c457852712d9049e45789b50682038c039831f081a07140e588af0a4e26c403a834101c601cc18f840d037e213c4578505024e291453c812b12bd049e03a85050682038c039831f081a06fc42788af0d36049c19c82ab0bbe17641bb867f04190dde45783411246248453a8a770d7228c418342c98a6e0f2c3b542ab8a0a1a6c453885f1042267c106c3791175049e5218a47078a04ac1bc86e107e222ea03ac34101c601cc18f840d038a22bc4a4834101c601cc18f840d038a072c155812700ea06fc427820d0e92253a106c9510de627c410642ab824e01d40718073109e0aaa15bc8e311ce23f447b869f144d0aae1a0831f081a06fc0e281cb115e254c3a082c90555049e1a080e300e60c7c20681c50eb2253a03ac5cf035601d41a080e300e60c7c20681c5130501d62e7834101c601cc18f840d038a0c9c42788af0d7207b418381ab010a23cc3a48753094e088c4b84073824e173c0d586370d06225c09380e3056e173c7bf807500e607dc0f283770bba23dc47a803486ef23b44608034856f049c44b863712a2178c49e4127824e1d3c15b88970c6e22bc164c9490d3e254215bc1270eaa0adc44b863705920f447d1884f041b28ac1068944856f18dc44b8950855725145158951041b289c4aa412786ee213c7d182ab059218dc10682b701c6049c1dd82c906820fe4091412785920d041fc8126877722bc19181e9010a129c08b80610ebe07bc44b81fd07a20e8c1dd85511dee19bc14243bb87a222bc93994170d2212844b3906920ba41e42e685fb13b10e8e297941713b50dde15b8341041a07f444b863705920f441918fa3115e0b9c0fd81ef1fda1d640d5812720d60e8ca0b89db06ed0e8e1e8855124e61a4425092870bf10dde3f293df1d250ade44b86370eba253a106c8970c6e0aac7d180e3109e08342bc82b706ee0e8c3ae86331c2e28021d1c8af13be21ec2938941074614044e38d5a8747288412a8a0486ef213c1558637112e038c7d182b704d218dc44b893e856f22bc70882b7140a27ec50389f713e61b84a39886f1e4e0dda15bc26b1c21083644b863705563e8c071884f041a384415b875904d6280215bce11115e25340fb826b140a27ec50389f713e6280c4f086a528e62174453420d912e18dc164884f13fe0fe442781f7115e18dc44b89df07460b241918fa301c608343ad8941115e149c1a086b9060e07b409381ab094e016c030859d0b42254c4f6850118363acc86c8e3c841b22bc4278637112e277c16483d107760aac7d189f110f61b3c15b8a4113de083450242b793ce0adc4eb8a070a6e) (ReplayFast.packedGroup 6 0x155c95c445782822fec22b8505a8aa396a22bc14117f6394402386a51acd0e9673584311c2205045fd919b0f0a3eec42485051cd2115c8f687f51cda3e641498873074a0b0497b91e08a1705045fd848708a238442238e5b089a394448f8e650d72142c3c2877f1f76200c97692b71b8a399c08b94091ace089c0a792d3057e39b4143850505e7182417946b984f21ae2370c14121ba2fea282c4471cb638442438e6b089a3944370850519fd1b862438e111cd609e4285877f1006125c3c28fbb02822fec48f8e650aba371408b9409044e4bba228c4510d9f111c72d46b9a1ba39aa358c1531f851a9e023924e8a1705045fd84511c22437473582792336022c67f891f28b63992228c14126ba2fea166c5a116f905060a084531cd105060a0844f288a39420a0c44f1ca22cbc5958e650892114c72d8e690d4e1ac43c2877d0efe21243c48803059a39ac0a08c8b090e014404c828708a239b433582cf20711146953845f1acd0b3622882cd19fe113c7288e650892396c2298e690d621df43c493cf28a212a473686292196399c9488c8a88a339941668cff02be01b46e281750242445a166c4491cb6114c734844f1ca24fa47358e650d621e1442482cd19160506589886d0b5a050473642cd8892396c2298e69089e39449f48e6b1cca1a9c358878310321df43c4848700a202641438d67029e138422f82cd0a1639b425484508d6300e48fe8cff27d2190c73546a788a639a47328039089e394470886a71cce120c2ab92b72572200c67f877f27d24a6473546a78892396c70884531cd2399401c86a71916121c02886e91b8a1ac43be87891ea2025c73681770b76422a353c4491cb6113c72884531cd2399401c8b2f1656020c0338b1310da47942d68e6d050e1a9c358cba31acd1a9e24287851092191408386011cd619bc82946a5a21639ac24086a51c22053c22f945c8d4b4874040469fa88a399209bc1370f151a56056935e896302bc2584685899a10fa258c04902d60c0425880e08cff11c488c914a8c6f34dc0cc45c380d6170c21e462795364a9224ec6b3093a130230ed25b024501062bc820102020bbc020451b8c0a09c442345158a3614542908fa68a2712d428945e384d62c0495242cd89c2180c95388030efe1fdc0038ba280e711ec0258073227a0b322efc6090ada0bce332905681470a8c2de866b0486410405182d9002e00949f342df85be0f047a382f28347068c8ef410f8d3e043c3d486bc8b130f6c9aa42f38d4e0dfc179453989ee152a0dac6b1036903f607e924c87371abc261423d87361fa202fc0050119017611e805f00ba4e6a11ec07900f608f4798452b881641ca283c5790555140630184930ffd13961218202899725645b544519faa403c9054423894e2c821e8d28901110d5e02883d080e301c4135842306ae1854272435780e20d5c33882730a2d0d5e1ab84238a2e09cc038435780e2099c84f8615161a256422842f592b22d3a038cb6b167201c2175cc092031092e1498493232d01c65b582eb044e092c4ac86150cee4ef42f782490a0201c4589835705ea2a8a1abc61501560d5a17ac04d264e108c4ac861505ea0a12211c44915a90bd64ac8605033a059426586f30c3a4f44421407192b218540ce86850d2a0b9c1768423089e141ca2287e5009a4c9c2158feb009e1304142860505ea036426581010de6187441e877b007201c2283cb1716962aec242829300a2465a211caaf15222a1c14984230f79140612582eb12b2185433b93bd0492140494f8b1323361df43c48507162e2d2c54a908d1575141e283844f1522108c5434507889e2aba280c0b505d6092c4ac86150cee17bc3428695288a1fca1bbc3ad03ad0bae1258b2105d62dac4ac861506ee140428380ab0eae2d2a283c959159a121c282c03d1725140628088430f0e466a280c95922ae15e428043c3890a180c2c18789052621cc7a8809b05824bdc36d83c31bd614e419987d08a0301144324423a32225621c3c56f1066207c2c4437784962dac4ac86150cee45649d242eb96d6092c17582e7033a256430a867706ee0e1c09f816715c251a42bc842324962a22211c44f22b22b4a1c3c19d0496256430a867706ee494417382ed070e496428093a4870f256430a8ae115a2180c211861d0de60a141c34423959e256442187871b0d0dde56d8959033a0c6c18c830f063a108c1bb813f02ca2cdc5988ae508be3014045450185ce0bb455644cb85d20b9c20183b28847108c4ac8ba1093318147f7442392b20ddc09f94690af22a321ddc6031fdd0dde8ac80491609092e1258ac509320ddc145842307762d3c02c848d219a465c3c584cb0efe1edc28b942325310eee24c866904960ddc211831b06320ad415483ba88470a2c4ac84870c0a2e4c002800104be0fc6795925687772dec030828b05d201148488feb121e246457783551cc60a0c28b84230af216048088b3c86ef1264125866906ee25641f88b7b06123db21bbc499049619a41bb8b7b06123db454f43778cd2092c24c837715520eec56543778cd2092c24c830f06360ad41298453150e0ddc21144998cd212643368b1b164e114c548445196f62a7c2288b3c8933140428b824b0cd21264253cb3916d5126658d8ab5164e113458b8499088e2c6224cc04700c23fac808857915c6)) (q (ReplayFast.packedGroup 6 0x90443348998cea23d2433c417003e009c20c88cb0cea23f22a9c4170832497c43342318d9a226415a841d083219b42e28127118a154c036823090cf4f6c60341b18c3e06c2328c31d12990f761ee865083f7050c0fd4683a28a219a134c269275904ce0b481328a5719b429544518aca11422c8c59121e103b607686828b7b11ec86042a5854a16f24aac3a51c21151e250854692a34d048a944e3807a138a0d8c671036101960329062929b0c549e3494984e631924a0c5651d91201e0a68806807700ec7a640118342004249ec6c526e9248e7668a3492434cec81949198302351a25ec6b3082e106c25e490f879e4fe22a9c5531189240e13992de91fb01ec1064231841e08c246ac8d505320a3463a46e78d8e1b9c6e148fb84d638622a9c553113123de7518299193923d620b841904820832479c3551ae9176613585d891db12342c546bd86aa39c22ecd0e71e6d154e2ec88ce867711b49838552852b1b2419183270d8e3fd20fdc00f00163cbc3c4829483d3020c27b921e821b07a40fd803481cf039c19d810d0d7923ae9a58b7291d31e243cdc29924911586023846709ea4044a3284288a9b28941b3837f14410bb62b48117022a011c17690b308510bb60118117008e119c23c82ed031e41742a680f7087a01ec927842d246e092478a42eda02a0bb40118115008e4d7c03d41098ac21e6c08448e781ba4ec406c429582f20a52471c313060e441a3d4c7a91f6a343246dcedd1a4e3ea474547d98fb23a122fecfd10bfa3a1246ace2505163282460c7370cb90a4624884df2131092e13c824b0526000414847ffa23e242a38dc40f0ffd0d2e1a5871a8f671ecc017811a91770914022807f1e961f5e1a0820089af09cc26b86428f4f3904660914518591c767218cc3228a30ba2c4c347079e162419580f30aa50f5e07d871c847b0f5c11e439987320d6a165c345059610321cec33d073a10322edc20f0bb608ba294c4ef0a51058e3e281630f4e1f5a455d125087d229e014801901b11e5e08e87969023204405248979aea360c2208d8e9127306c64b48878d920884195487b8cb2088432e48758c0a1e143be877120ca1f3a2c9c47b0b2517262ba85c9083a00d2437c6090cc6196233cc3e702ae3da22c5c27905162e4c30280050002097c79592be8b0f161c33c858a90cf406c10a8df4904f0dcc4fa481f9c3e436464c43e987d24ada3e9c60908fa48ec6e18dd11eb11f2e38a830105064b1a38dc2150b111c268248f811f0e3dda10bc71f042d19fe1419420842f2b7433f82168dc31c2438d8b290b4e12cc4e586e0895b121c25641498ad619d43b4411d8f96052408e8bd2826715ac09946c3922219bc413411d823a50621e1c69706b20eca08ec1530292351c1e1815d0f52219c01e811d0de636840ffc2730fa5047609f815d0292054c6a387a907860ad4211881f228a21bc2b58ce503a6047443a8d6315d61b0c233887b22d23b8c79881ff04fa43220ffc27d03fe038a43dc1d3228a2b9c6c4908907ae0f7c1d981ab0ec51b0e2938d5f0a52362427883d70d860eca43ac56b03a6149c672914508f212d46af8ae71b1242241ef91a890df0ffc1d2481f903e219e6b388398ce6381240fc1c11b410f0e0a4803d103e20e443380ab078621bc22683c518b521be0a4881f1072219c05583c3089a36ba1e1cda1007a4a6422087850efa24047dd884904f22bcc62c8d8323da368c1e1922090cf20e440f87a902a605246a3803d02ba04fc433886f0aaa159ca228d7d1af2120c41e486f9ace2be46ba8af50b1d219e3d481530292351c0ae813f0ad635d44338d830292111c6cf486788f2218429487171acd218623c8b0b095e12d48088061008e11cc27984392122465434b48478c9a1d8a41ed2052531167e20190728b1f11e402390110852163c2cf84af1ba21c2c29448278b1a463a40fc14902ba359c09f815d0292054c6a387a9104e35d41418af90e3e18544ac881f122120e60a48d58904f356441388388a0f12a42834839889a367a413cd67007a209c8fa8d9d1b4611042418d831fee20ce2d68626904f47b42208d828f971f2ca0c4821895e37448b144398d961b2421c481f9e824a823fbc1c11cd51fd624880988fe74a647998f508f971ea43e5814908a651146cf47d38c0a3fca3e8c47909e213cc8018427096a1f423e5c1490f951f4623890f11ba11f2e2278d748f7b374425787b523d51ea60a4815f1b351e5e696814f19c51dbe38a866f0c651dae27785651d92148a374c5ef00f51b861418fc88d9f1c043868dc28d3f1ad418345b3863e0c4412945478a8e4a5a108c2110c7e16ca1d4c3bf075114161b183b288a313bc44343a59cc6114473485051ca20e9434f46b98cd6093c772805c87e3180c24382730532218c002800107e245b2282ce6302822fec8a284511cd2322c2208e5b23da39b435c85051cd51ae6731814117f645142288e691916110472d91ed1eae39b2285c27922ae20e442187890f0e3d4400092988a0b05045fd84511cd2093c338850522861d3c4f44505a216394428282671fb91416338824f05b5115e08b90b4874b115c731814117f639a42828e510d9e322c228850b1c22111c67f8e5b0dc21ae41d246cf82822fec73492090d9d1416734844d1cc5115e731814117f6115c22085048d4b) (q (ReplayFast.packedGroup 6 0x18fe00f91388c77007c66b461d803e43da30cc01f0ca917ce00f8fe88bd3007c37545d1803e476210dc01f043516ae00f917e88ef007c8c241f9803e07e21e1c01f08ed07c600f81f0806b007c01a40d3803e011c124807d0b424ac4067884d01a612ec259811301aa077c0f082030b9a0a142fc85fb0d8a1d643a583c30655008600f80470b42092479c907125623d2c01082f701aa0d0430e45139016020c8bb8f49270213742bc86f324e2144c7d345858e5a15b2144c801256d058e3db880b270204bc8bb916d23fe13fc14481628adf3d2c7e0455389e213cc95d92a08a770a0c94a4537850e0982299c241228a09fc338859d22420b540718f428a4b033c8c94521916a371a281c7a50e3504f6145813c84bb459c441851a827b0d54273818122121e2c3cf87b7027a003c12e44db89be155c28644c588ba4d3a25ec01f1f0e11e4041842b0852165c28a8513104111be36493c481471684051446da292204220cc4192285119627791c8886711046ea441d8892378a20dc70121c510663318609054609fc121865d0e820b4a20bc2050406078435d869687db08642f48f9687bb301c8a28c9687930604248814f22350f1e0a08bfa875b182c87a868087131adc5c3435f89c2402219dd2b908b2486219ac4a925610cbe6c78d21196243f476940c18676389c2278bf0817b030400180bc84470164246878d0006447210ec01f043a088c01a4317a45a3e5c49242e9828608f686b8f5c84633f5c6dd8d46845b211c3b4421588061da20d7c15704f6022a0d4d46d1001066e10a865a824f504c699410f862a3f6a077c607248d00ce019844508823092019cc19089e3aba018c4411c51009e6ff855b1da9007e077801f0ea2232a00fc3c71166007c07780330a4222dc20e841b0e1e1c0c01388a9065a00c41b388ad05d208f47c88697112a235c36586c51172043c467403181de007c381870f0e2e00c2019c01f01de11b423288910a4a1acc38b8703004e22a41be803187da0f22013c0ef003e1c0c3878717078e107420d82e70d2e0c5c34f8027035e00c429081d7161d00c61168167161d009e23684650f32203a00fc0ef024e007c3a588ca803f00cc018801f004e4c141e382b501de107420b88cf033622a417386b50dce1d9c33986750b56230c44c869d0461066e1e388b3119e0cd4077888510d23e6478d87fb112a22b411e8891035a0df41c441279196066c1af80ef083a10643a5873d07ba06a47c58433078e03bc236841b024e08f40ea854f065e3c4c46788d7112a22dc1d688b8824f00cc00f802700624c1446788d7115a049c4548987110910ce1e380ef0f3207540fb823d0066007c0138031260a233c46b88ad024e230c462869d0ba2289a0d4c0ef06be007c01381a90f3201dc2a941a9835249521d6c335021d06a6077835f075a3e7a0cdc19b01de232c3a588ce83370d7c07781a9160e066c09f86f3083a105c20d87150e0a2bf45818b1504d600fc984419b83522c1c0778433113e066c0d48b07078e1b3407786e71f3e1d9a219c26b15fa3844367827b1b7d06a6077835f078e06bc1978799117e22cc0778335035222dc4548e75112a217c11e87c7115a0d9c44d419b86be066c07786b51151066e077871102ea1aac46780b50d32066a1eec3c711650d7e1af83dd07db01c446543dd806600c400f8027260a0f74077846d083a106c38286e72026235c0938b8c87bb1c4407743c9806600c400f8027260a03bc236841d08361b9c34b88d72026049c733435f87920f1c0778033003e009c01881d306be22b44598891260a0dac25e8503116d0f2645a8890865f033c3598417083614842624127824e0cba1e3c0ef0ea6232a077c0ef003e009c03d8552875338dc71385af1c750cee222833a869713f43e741278a5e14cc09388b8867711045f943378d42066a197c53711290ae636286c70ec10ac6146829918f103be46580ef11a5084618a832504a5066e197819b1109049e20d841901f6136a077c0ef0422107420c8f8b00e21c8c2378417003e009c20c88c5024e01e415882b906961984452863f12463a8c74184471d1d0ae64628723082e106c20c889506763c4c45c84330a7639f4755844d1d890ac620c86cb0d8a22e446784330bae2d82077c2b1066e0ae446b8747035e22cc0d08033003e009c0189305035222541ef80ef032906be019801f004e00c40d742b9866e235c7d887430422107420c8f8b10ce105c46288cf116622942eb8e2f07520ae41bf889f03de22a219bc867004e3dc410a83dd11ad06be4599305035e222a164c4331d5908462b7821105631d2446b42118ade234c33482c9079a17bc2e7841d08323e2c43386db066e0ac446288c3114a084431f883507910cde4338584859315bc1a285ef0be6173c20e84191f1601c43ae874911ae0b244978931125a249c495863b10ba20c47ec821107420cdc48e8533121a0fb449442c98b9e17cc2f7856f068a1d743a488d70db6107420c8f8b00e200cc00f80270062231446788c3115a4c141e3863b10ba20c47ec82110e4e0b244528533112a0fb445c4585804e3dc469b86691bd115be2f985cf0ade07bc45988d311524dac467456f8bde17cc2e7841d08323e2c46988c5119e230c459889f0d360cd430c856f0b0a1b4a433c86711ea093c2a948f5824e) (ReplayFast.packedGroup 6 0x1d1a2e6c4310d6e18f440f85cd0ff611048d384471a211d1e31e84470e8d207e77388d3088238742238e9504d6466c3be8789103d234e2208d0a903f1adc2188db513511fee77387fb08821ea23fdc6b70c7a111c3fd8ee70e8f10c42e691450e8e207c220803d010e1df43c488f71e75173613f8241008a16743388aa7040a038c0f085cd0bee4ebc0da481f888234423fdcee70d6e111c21887fb004211044eb803d010e1df43bf880311a627c47c6881e93e31e2435b841113e245448b38e21220a31d24f8c6b71b6a27be7c68c9691a7388c74d89a5256e234c64e49d788621fec0108441082233cc686860721b20a2462191051a1d1fee3fd890b0efe200c3c28fbb0882275c4f68e1f26ee394a4f6c90b0efe200c95649d7a55a111c38a8e9b130f19bc29d47fb890211046798d0d0dd709ac63946b788621adc37584410ff6261c4eb8e9713c7090477084b70042224c0ab8e6a93af090421889c7a80a1f524c3c7fb023a1adc3758d328ff71adc37587fb1e01224e13e89868ff7224c35b86eb138e1fea449c6b70862224c4eb802113bf0904a0049d791261fec35b89590dd6090415a806d112216842db90d30cd6404435a92b11cd611a438e8ef3095241fc1378059217a022c77c877d0e661e244d0d1cd0cb9224e3fd86b70dd610c44498021049e2242449c7fb0d6e1bac12082b500da120444985a10cd640442ff92b108ce2f9c254871d1a663bcc02c90bd007a3be488d81772261224e35b86eb0902111c78394351a791fee35b875d0dd73b9c37547d5a8020082375c7d50dd642044cf4747a28a1fea375c431124200843a384411126173c37584310446225a449c4471d291d1e8a288930b9e11043a348938882111c64e46b791263b9c72189d70d6e224c77389a1288a277c4f18e6b029a36824f1c4b7288a10c49a181170042050c4f749df80b2120422389ed1a7926864eb88931dce01144f18d6d0602277c4d0814f13df111c6d749e393ae1adc02c88931dce12044f18d3913db00f495f89e79e664a924f1c15f1a65275e4498ee713ae390a4f0c5a104922af442349df8b4209244ecc2f700f5275e86c86b78d6e224c4e5cee71e01271ea228890936b313456f80e88d6f224c77389b50d6d26fe18082f71e7126d62d082490d6a2564022851f19851ade4498ee711211a2659484bb0966440423d85a70d6d13e6074868701d21a04882868909f1224e2208e970882269c4cf89591c3a224c02c859d049212044d5826b21b24afc3c5877f2336345441a8e59029a35fa4d5c59d0e95224e2188e990492167435a8b811125247608b891c934f10c493184411c3a267c22089ab0b9e1dbc37589a71ca126c60b0814f1ac526ae21889a99f1a224a3b7c59d05061dba4d3c16121b126960af90d89343111c783499f888e110474a499b8972452a4c5c2a30cd60a9412187ed07f60fcc237846c930f3f040b583010039260e02684bc92f713bc23285650e2e1b2c7d343cd8e3e05ac1418301076e0ee41e6836292e30a0c9fe496d8c12199432c49578506255a490c6670c1248ec490474b88fa19943a5496b9f0e0134938938323652596921870d0e1d14262ab85088d8f13849cc40819bda0094363808090bf12bc594401b803649b2306c60d10bd1726303933c843b08742e449639862257e8a28cc492bb1ca43af876508121b624adcf79235d255e332928e929b05dc498c4e10af924be1ef8a6c826f04dc7ad492d8efa4bf2493c66b124d24ae88e8d9e92530ad435cc06d0e39093e33582b50846093c02393f50d71249e151846f21d9248e08e9282923b1194817816701b6062481d490d8aba3bc247ecef50aae3bea296c52d25150a26561828891eb0fc463e48d788922fd2469d1051d39233e380876080bb016c02e48cba3a21882462c77f0f6e178a461c55d117f056494148b98df24fbc7f7405d9a6e017245bc6bb098122ce0138ef6910b11e40418884915b442c2408411197a330c1a5883c91534adc65e48a582f60d7a1a5c60506960aba44fc35323fd226e2ab84812571226684e90568d3b01643c487f101321a747ad43358af20cd244ac4810b1513f613680590c0a120484c8725219a13f47de4891888e3bf2445c4df0aae403495b48859f0e16dc2d087bd085d1bf60bb8a928af71a8c2bd86fc91071574010414582f20d540a28e7090eb1c4c50586c290d34e848c148678aae32fa128d10304a220ea42fc4f70785217633691d4908f442c1429174906b0a0c8dc483187be461a410c4411c39203e27b861107851fee2208c9c8fab110474c47a588823a423c6c441192d1dde33887d501c60784a1b475d88823a5a3acc08300b6034a3a9c79f0f6e39c23a5c60921bd1d262ad8efa8e8f325c8858cc082b712a40ad4743a47a404a39ec28d22e11c9e00d8df68e1f17a437346eb9d22442c77846e7a4763d541e146e1958245d236dd227011500860108de28da709f49f846cf88f209fc59485a7095e46d431c8707082d1b3613e8a8a8d8f093c02385a1040a4ac4103827d115d1ade14186e10c711ad636486c50bf51a760bb8287210910ce4a08428883b137443a410d82c2058a010c433083a111c5f280211bfd007e00f810c83d3007c0f4469b803e42aa07ec01f01f91a6600f87768d03007c7ac4437803e10da32ac01f1315)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28e05e80d301f217342408411047a30a4051810d21a62fec9a78bd2814702f406980f91852028c2e688d702c630c211ec0bd01a603e461480bd0b9a08f437087850efa1dfc4808803017a034c07c80a30b9a1204208825912c516c612c8bc6847b034c05e80f9014617342408411047a1dfc401871c84b30d2c953423d817a17342d88bc7176e058e3028fef047903e6a2291608147034c05e80a301f20ad4211810d0b4216dc121866b0fca4fd45d6907f0546214207cc0bd1852028c2e680d3009a02f42408411086203e4401810d0b4210ac46b8bad08ce181438e87bb0a5a00846f38c2a821b02f48b040f9816a173405e848108221dfc46b929904f203e43dd800502c6022a051c0bd021a034c12c80a322c104363858411090202f42e6810d100630a420884810b9a1c763c289010efa0d2c24b470b8b9a02f4370c5b1178104363bf82730c8616c40458005176e2f0c9f5810c8b9b034c77380bd185d16c601e864284b302f45d6413b8f3e1dfc0a784e123422e8c0458259000604ea2b7cbd3029e26ea1eec27d04864f5211ec279088e120420888c50e8e0a343df8803108a37e408382bf25ee0b0495385b1045e06b43d891e081f309e43bf808b233606bc1bc40d3a72e02f607c80d3010202f2069c56f01f202f421880d3272a0082069c44107ba47741ee80d3017a11042e683a504f608f46ba43b784e631ca1acc70b0d2e0cac1ac83b687bb02f4220806d07ba03e405e824104fa034c139860527c60a1c38e456f81f202f4040856f017a234c370815d07491b86469803d017a03e4218877700421b84043877d0f123cec14390888eef234c370803d223a11046ba46e181f202f404085cc8adf03e405e824104fa1b842b78441023a342a38ec48110c63cec0028f528dc31684068456f8ade02f413e80f901a60904139808b0efa1e249f98f3a8adf02f413e80f90482034c02285cd0b4208140ec827301161e143b893f322d903e605e82410862267c07c86e10ade111c38e80211dc21d764e28e688e3b05640ab891f1cdd15be37080bd048209f42b746e181f2034c30a84310eee1b84223878d0042296438e875d23351e360a981571a051dde05e80d3090210c4370844704e618143bb80210eb20a1c431803d1a611dde22380f902a634c23acc2411fe11b8605e80f9228a111c08e8c4a81f302f412084310dc21f5437084470882120407c8c730f8903e607c844701a6185452c40f981f21b8405e824101a610c413e8fc1004a3bb4010844704e608f46cf46e181f21d6422386e101a6185452c808b0ebb1df43c48f3b050e02f412080d307e241f477f475981f21b8405e82411fe20a1c2238f3b0f1634c43bf90208dc303e4223875c81f302f415a8758817b02f437080f90b424ac41248777108e0bdc06a90708eef168412489be8eb301b43bb46b78ada252a07cc7a70d6e034c30a87590492011405e80f9022e1e3403e85a115824d6c6e4478d849220ec3c645278602059491a40f98d6e1d6429385a104921ad4a22848101a609e4218802118e6067402280f91979149e21880210a4e050c21888968a4f02f43ac87a50862008406982790882022c3c2877f1202200c9578e93103e034c240827901161dfc40184970aaa1e14480844100da1044218874727023a6437989410a4d207e124816b0c2a01147a482850af22b04101807d060a0e423d2c48101a609e4218802118e61e923acc759088202f422387c59de2247c74a475981a602f4240858b08621204069827918e6008422392b5198102f637080bd0eb21f14a22881f02be38f240fccf90eb302f437080d309021f14a22875902be3e343fdc58b19791d6635b87590f8b02f408e871c86f309e43bf8089000a1edc405938123fe0de40b1471d888e34c233dc67b0f8902f637087fb0b424ac4254824901a6302c38e8f3920e21e0417b81010f2a0bbc05e471d8e3a33e23fdc71d0f4f111c7204777888e1e9a38ed0d90e391a76238869c8ebb10c40108d31007a24aa38ec0d304f2022c3c289010efa1b8438e8f8d0eb200f4a2288ac8eb33e34624471d81a6120413c8447086234c438e875910b633045c88b950af203a4a348efe8eb3330402d91bd1de2226c77b471d84f2022c3bf8803092e0084486827901161e14480935910b51b862208e1d0b9a1ade44a80d28b9b11044f7899e81a710c42e680d304821d743ac86b713c6271a35bc7590eba034c12082b50b9a1adc036881f21a61c74370826723a6022a370c5a10dc11d763ac881f01a651142e686b712523bcc69991d323f9034e40f80d3288a1d662e6875c81a7173435b863d12b210c44d3881f04921684808846b0eee1d640698ac105ee099c1808d6d01161df43c48e431b6a330a3bbc81f0b9a1adc41087fb1f1a1ddc6da88c50f1520862e68e42903f17344484777989a057c66545cd8b9a09fc12086b70c7a10c440f859d0eed207e773899e8b9b26a42e6881f222620824d4c5cd103e444c21887fb135209242ce8835088239440a688969353173440f9113133d1fee3fd86b6903f3b9c2e686b7133e09242ce88350882207c4d88e90903f110470e87fb80da120420887478c0e09ac146808b0f0a1df43bf8fbb10921dc43e78803057e4bdc99b864723de4a9c2ed85318a6228bc3d745cd8d6e207c2e68ee7023a) (ReplayFast.packedGroup 6 0x4b0c07f40e5916a253a042c0e505420212072c173032a398c11280e5036a203433381110af207dc15b88da844b05840ae8d22822306d41778e6304fe18cc379869f023e08fc1ae8e8b1b2a00fc085408581ca0e1449086090cce48ec15a842304fe089417e91250222021415a84230c12199c91d82fd224a203413f90c308d616ac0f282d5835608ce91689b682230ad421186090cce48ec07282fd224a09fc11281951cc61de447782b508461824333923b05fa09fc112880d11e6430a072c3850cce09fc1fa8385032a03940b98e630222047c119411184fe1fa4088423384fe3e0c1c1411188160dc2072c38504fe1824333923b056a108c40685770092089441681110b4a1f8406f8233047e226c89280e50e022332119c04901be0ad4211820105b60b5401284050376225a088c385101a09fc304866724760ad421182250c664c948f9820304664a8c0888c7f0d6620c4434438582e20e1431f827f0cce235c44a863291af1a7c7d69216915b0d1c03b463f854201240ca8e630c12199c91d82b5084609fc406822511ae0e1417e8d451f06449431f80e511c223741b488e50e8221ec4564385832a398c6a2838491e711ac4694085810a18fa466c3890875225e9f68869a62e03fa413d1d708750e0e1c18a05104e27da416c049056a108c11280d90fc3170c08844fd8e5a15a43b3419590d206521aec9eb105a28fa12bca1b13fa0da45114195856a108c13f880d0cce15dc1508f8311e606542d2825706ba01140308241097e13f4100914f225113f6304923b005e00ac27e84670c5a4de489d435d832a23cc0b888b5101a199c44a838505af0d7416b4257832a23cc97081970af205c445a880d0cce225449d8385119a399c0be8896832b23cc97082a10c12199c91d82b5084609fc8e78257032a1f8495184d122611f8613f8667265218ca0cac2a1056a108c3f08195064a20c212bc19702e222d4410856d04ae2772479c2a102e222d4304866724760ad4211827f101a23cc112890c91df23bc31f42258092008c01780ad2546080417e832b27da0892486c2b508462234469889b05fa0b6c1a3923491e70a840b888d78c12199c91d82b5084609fc40690c3264a11ac46980ad2829234e02488ff11590a8613f82a0915b0cac892904308750d5e1ab877c913708fc89281f890d324844344897991a321c7d48c40912b09fc2d281f71f420b6a1c2c27f127e0a844a1838506de254c3f4894491234a04887904690d320347e842d797ee11345ff42a18cce0a848c383d305ad20c6304866724762144150883090a3483c892843a908f18fc34f863286bb113c2298e548183030470c40b796ee02dc1ae483b8c1219943e08ebc8e6f063c39b855090433bbc2ab89f8903f193c58947d58aba4df22dec47b0b7a18c23e9c03d12451ec65598c968f4f152421f46378c6e027a29ec5570a791e968a28e288f1b157465e47778012446a3b7c17d27c905163b88f2f02891d1e91793471cfd04f66498e191c9e35c409e8e7c8e3b23cc72846e1829e3562346c6e30655196e2ab84df203a4ada2cfce2d0c5233d226dc13b10051276241848719510fde150872f07ee292a1fac2a107ea0b5a222c5690c12199482b872d12da0884a1e82a881671a3c05943a58cca1c542cf423d8dc21272111cf5f09b503e607c8223047a09762ce93ae844703e40518431044608f4406841904b9088e1d2823d0146398c07c827f101a199c304859d216e4a54121847d264611146e98e87044635ca222d15d0efa17fc3c4873b13410e9607c880d01462484a12425d9836325212cc17d123103e6051825d01f20e942228cb10cb6028c12c465b814618242d3911312e2398c32d8d208b9b04740a68ce08a0f00f49c8444988fa18c42838522888b097407c863b08fa1a04279874b0cca16542d287d284bb028c60e844504ba11248d385cc84bb13ec12e91f9047a16745c585cc8b7b1a3483c42518b3a0a0c293802f1f9103e60518e31047a11242de8251014603e486c81610b3a398c12488348e17063c82e4251847a442c0518e85047a16f4224826b0086020c02d85f30cc6182491d8251014600fc79b87830f5a37bc2ce8249106a398c3859187014a05dc965872d11d51c2e41a8e63050e09846c746e188f626bc594868d8bd241fa32dc15d21b116f60518ed104bb028c718825d047a196c4d280a319ee34242de910b04ce2efc87390188cb7028c71885d904bb028c12e8cb1047a028c04186630c12127474245cd81463a1212ed1f9047a028c8858e8504ba08f47d485790cc60924022876f13d216c60da89d889fb203c373449da1ea26bc24e8b288893028c76843a5814638c212ec0a31a4109662ec8e84847b028c76a8ee72471058e34683c2821b513c32d40f9814632c2032c1e10092020c0328a97040e1a6406380cb10d1034e18f8f971f5d028e22480a2817b217c33f40a381a602f407c8c290146173406980bd02c60ad40868259047a434c4aa825d1861096608680bd0b9a120420886e10f0a1df43bf8901100616c41a592b8847b043405185cd088e02f41f88c3c821b058c2e680d3047a04348698499074908f605e80d301f204342d087e502c619ac12185ff17ce028c02c85cd090210445e0889b23fa4ae43028c2b0efa15548e141638146173405e84fd11ad)) (q (ReplayFast.packedGroup 6 0x133c455406b8c2a132c00e85bb10de1cb400e86630c121674318846b252a16ec437853b16ee450c7d7923b23da15dc394802d021a08dc03586e30bee0b8c3a281bb032900b62dd8067054a10fc17181f10bee1b5c36a832b099e1a5a00ec01d0e2600740168655010603b481784650f3a0bca076c01d08fa0e5c01686550106357c22281b9205d00b607680450c2a03fc016831d06320c6c4ac84230c7642445ba8aef157e0c240cf82a90ed9077e74981c7889a3bda016c01d0aee1824332874b2476169401640ff803a09fc60a40ed803a0b9c3a540c3921e06f2016cdd1118e44b200ec01d12ae0074141802d22d502c60588c9b1bb205e46bc40b184b231840bd8c5280ef018407385c31e6201f2016c5a501da01840738045003a182423584670c4a18b47f5807701fe00b42ef872d10f602c436c830f121e1624061402d80c2039c02282830c12071c487802d00f1071e0308045279607dc1dc81c700f103fe03b862d0c4a169405886d91b7902c600e80ed00ee0e9402280611fd618b407390dd05060c4c188824525f60be445683b11fbe3df44484077803a01dc05884030ad902c62d280ff01da1b64304862500ee243c02280611fd618b423580e70ebe02c439481df25760cac2679214805b045401691071e6103fe03b80ed00c2011412288ac80ef03b402280611fd618b4312846708d6169407390dd003a01dc36c80ff0ada1d843e580b10e521cbc25f802f03be4aec897832a81ff169403b86d90c5a18943b4407781da018403b8fe30ad901de076862d008a18942d280770ed103b600e828301da45aa07ec4c915ed02c6394872f2576449401a80b109461a32076c47b0bf90076332801d046501de7b980610be201da072c8211cc5030e03080e7008a01f421d81e701fa4d7a00ec30500c2011400e85a5018607dc0f6807720960e4407680fe81870c1403080c30cca0c14022801d0b4a169c473811701c90c3e3b485850ec10c1600e82e78b4e17f216ac2d505ce0e041ba899c85cf25dc1b5897885ab251449f8369128d08ce0b9823285430dec4cc401d803a05cc00e86650467047c4a7421f843e29cc537837314f9084656c8034839b2b1c044401d8cca00720e4c68f09a9066e27b9378832b0794088c3c71cc5039e365868a81af207c8f240cd93aa295c5338a5f0d42039a063c8cf21c61d82061cf2102e1007600e90590399021641089bc803b007404280c70b66030c06b8b2905a9030e04280c70c1216cc188831f0336007491d80490aee081c017802b0b7a07341fc82330186037c0e386d90d56514a063c08503360074304923b032a044417e80c7019a44940b881bb039221ec4b4865c83931d0439f81d4837718c4319846b003d0446042819b0542182491d8049039a1f8408881bb069a030c93741bb8c120214024819b022200740e682a124761f840ca886b0552461c7c181bb03920842088c31303be044410342119fda07520e4c211046506ee0e4873f03750656042819b003a182491d819505fa44940b882530876483c3f3854910f5094e05090c6832b02140cd8609247607343f0819483370c6c0cd4195810a0a84129819523ae1b8c0614195839a02140ca818d088906f643d82a90cb906ee0f282d71cc5065600e8253019202140e681bb037a182491d857705ce0844088819f23ce385403381f10c661d9c32b8195093610fa173c0490c1248ec103835103be2142129c085039a012430480df24de008c05680af02220c4c12982a9033e50fc8c34253a522135493b421f94d629c41b38a7a83cb265c19c836d06fe26520e7c7690e52438a0e6c1710039066e18782531519030e1a682f7104d0076304923b0aee0074173830503360dc40e780af01861a5c39a865d079e073407241cf803a18240e7806100920794072811700f907960f281ef006a11ac31a41cf833618241b8801d060a0b9c91d857701ca0d7410f80af01861a5c0e681cf16ba18c21aec60908f62ca431888af039d087e00e860903360dc4182808501ca16cc1c2821f06ba073210fc3210c1248ec10f8382870b0e14463801e870b0c1431981cf06bb3dcc11941cf839e1d540e6419b803a0b9c04282a103350ade3bc8e628543182491d857708f62ca42de8631096606542a2865c8337007417e82e70c1248ec0cd80ad0b860caa0cdc01d05ce0bf4304923b224a01240cd88c70069066e17382fd0c1248ec01588d2822308440cd825281ff00d445a888c803b182404280ff06320dc41ae801d070a039200ec0490b66007207fc6092476021407f811111b20d72088c0850c1248ec07f80e507a608440d082b71cc601242bb8615160a1f84453923501ba1de4011802f015e209c7c182090542044431786b30bd21a5a1e9c6092476012443282070fc24e2a07fd0dd023608d41229361142e018402480fe823701244328207005e077c06c811b224d007617b8207003a209c11942b78c12021430a895906ba0adc1b880e51fa20e1608b83f903990e0e1e9918686e30f7c1ed865c86bb182491d80490aee11ec59490110b7a18c4259802b114e0654103887b1efd0ade072861512b2182491d80490fc248d406e8023005e02b410382a1039a075c5bf843a854348ec2048fed03373c8c0cd41958d663e4a088c54d1426284450a83eb141d03fe05690430226) (ReplayFast.packedGroup 6 0x111c75a41df8762077c76984531855077e769837b03be3b4c77c83a50146482475a43b583f250221d8c37b1ded0e9665f83a3890e162a1cec6a710b50e1602380612162247c85d437b86f638fa1c0c47924a204cc20193410fa10dfe2dd90c521410dee77c8381070a0dfc769837b072e32fc1c48efb021b16ec85085c3087243a4167810c872f21b493b8e7321d216843f2849b09aa0c5419081870723459440843819df23b4c1bf8381072232fa1c4c24b044e0e221c8d1ed04923bec1c4c29304f2142c2bc85f90b5a041c422884b0efe1e445294381a3da4eda1bfc37f1da50dee71f8ef91da60dec1c09455070b4f5c74943818702028c1c1cca90632162a1c0c0ab1d250deea22837a86ff028c75a437b9da602162b68084861b2404915830a841f09e430182930926142c1258f5110e636d48b992f70c8a083c2ea805507960c321bac7171f0e013423c8403026643442b584f309e237443b4907703c206ac7a2820686e74b6421b43718ee23eec13c860506d20a2c9e08f1086df1e44280436b807e09e49b8929886d309e4302938105164dbc7f94349822e149a19ec2b5084609fc7c3847b0b4e217c87f430f88f60bde353901085eb0a3413588c5203d0b9e13786bc859705e43cd42a79ce62d9a14fccd319de36c214dc14d04de0d54130808d050e1e143be90690ee23cbc0bb8e70848f028c9598e9f1cfa2314033884526fd09160a79282847b231442241f79b26139c6c841ed82c2222a0e7c775053e0a6c94690c683770ab44c641a983524ada09ec01d19890496462880282230a6492b410f8bae299a07fc943128a0dbc49f40f99d623a3c2ec8cba81e3049442786f081cb02b4293401d8c2a182400e80ff01f2167433185b705ea04f4041841924762e0405b8957072a0394078870d0e1e18bc29040f181f2007407f859d0cc616dc30a82f5027a02dc072841912ae1cb430480c124764a5441d80f10eb60b2c4f440f18e5a0a946f981910655039639680830c1215a40c68de712ce2592060c2a7118102de07f813d003a185407c82f50cc6182491d8b81083216dc2ce80b7121e255c07287410e1a1c043aa8697018210340878345067a080c3178681094205c445a819913b63ad2072c0ff003a185407c82f5027a10642ce89570cc6182405b890f24762e0494a80c1081a0b2c1ce834905ee15b4088883a8183182407f8663003a185407c82f5027a07b405bc0ff027a007430a80f905ea198c304923b03ee007430a80f905ea03c438680ff0cc6182409e923b0b6e1c0434b859d12ae1f040418b81047a106405b873b018218bc34084a5039d030639f8395037608cc4be897901ca0f9c06041bb8e760a942db81bb048e082c4838063014a3c642fa41bb8e762b04088d3a91ee102de00e861501f20bd4078870d01fe198c304813d247616dc38086970b3a255c05b87c112da461c0dd862f0d02129408881cf93d2020c105806303e1044604186d70222221c031801f14a906ee07f813d083216744ab82e681e303fc09e8609003a185407c82f50cc648ec5c082a5252a1f040dd81cf061e1b5c078832a837703fc331813d0c1216dc00e861501f20bd4041923b170208f49ec413d9dce03fc3318609027a06ec122872d018504f612280ff0cc606ec09e86090e82030a1aec06d24610ce68a28df4862f173c18b432789de158210bd2c5042d0c8e29788ea863b50ec344431b8d960e22074c63b01d1066e308819a8633120424e4309890613b2179ca0b16a1085e0b5821685bf09d433c42a9865a0b7a12cc4851f1d094e30284d68293102c0a4413d848a06ec07f859d0cc618240618745027a09242ff413d848a03fc331929501f2007429d826727b604f2122c1bb01fe1674331824322861d3c2ff41bd864e0aa20ddcee701fe26ac07f859d0cc60c2412485b70c2a03e400e82f50c120c644ab839503761cb40de824509fa1d84467870d0a4205c445a862f111a1b9a122c2f301fe167433191c10b6e185407c801d05ea1b54122874d0e023d548e5424581fe16744ab866320e609620ddc0ff061216743318249037617fa111c49d1d56124465141bb81f2007407f86630612092418c859d12ae185417a91c10dae0c8c397832109b20c743a68223072a1bcc0dd80450c120dc48c38287048a045c0b9811f07463ad2122cf370efa01f40e8804f027e0c6c1228ea6844722d41298171032e23e20ddce771cf6393c73e81bb0446022a191cee31e710c7607f8663063216744ab830901f200741ca8249008a461c3b282870ada04f418e8045022e16c218ecf370efa1e2403e804f18361fd49ef431b991239747338d65007e0f2218cc30901fe09fc33192bc861303e400e93d885530c8c154846e860b1ee40b88cf084a71ee412942e781fe198c1ca898084b322d4129c171129d09163c4925709d6315211bc2451dc611da00dc01b019622da119c0211bc107de022851e83db243c91d840904a5079e022807b11763b8a0f1c363076a33ac0b740f180b6027c69b8083008a0c5419480f10d36078c84a40ff9dce03fa0e7c60901d213e4315923a8377058473d41b9803648d20cace270b3e38aa07fc01d01f203b63a393471ced01ae97f8d1a803b185400e806b0996198c30485bb1f5e21bc91d859d21e615dc39f873b0e824ea40e782470416))) (q (q (ReplayFast.packedGroup 6 0x1c8bb40799f2a12a412485a101463b042ab84df2432347408b8ff91b922b041808267042a39aa013c1a3004e01e41dac0a31d71032603080c9019e0ed20d1c1a3086e009c1c2886108f204cc7358275006d11160339213276a4e4c47f44378346511403c802706cb30bc196c4531df907362ab855b1c0d068e03c8085034601e4013851703be3bcc2ab8483092e4ae4401877f25ea39ac24b880324120bc446288010f12200c3db877f039a3352178c49710021e2440187b70efe018421d82e3069226d40e6c26b0399068e03c8027086e077c241849710061dfc0d18e6b25ea0cb20d1c07903be120c0138437092e200c40b81a306ca3bcc464852d0b9e107c02685a1138610b42c384a9105e142443b86dd0d461bea0d1c02700f2068c21b81df1cd6120c24b88030efe0bc4196cc3504ea4062178d2f51cd5068e21b8079004e077c17880850906125c400881303450bc661a84531e0d068e20189ad0342120c26f844502ca253c05a83650602266419682f10f8e1f8c0d191e10a7d111695c8bc508a634f221bc079004e077c213c5571de5084e33e821286f3001c2964237814604c62ab8eb281870e14042402780f2028c061802703be120c09880210ab64abc41e88030002000c3cf88090dbe315401092af100609e43cf84830ab620f400186df000e31cc051819d1b0a08dc95788030efe120c2ad883d0f6e00f405182790c0a4a742f185792092347a11bc7b70efe011c1298513050e11ba098c279004e0184894909b084d030e0ef8079004e030c13c81a1090604c40518279008e15542ab8b5716b63acc23c8f87288a1c2468c919b0f0a240442d84290af212bc310915720ee1bcc4ae8eba818709e40d08483018604c624b883d1006001c1bc40378ad600da061d20904f2120c2aa85570ff600de0238479085212bc42d85971f0e247ca2c920900c204c414288e31226424406190cf27920b8c78983b4804f01e411b80a303be021401384830042156c41e8039007a247c5de402780f208dc04288c703be009c13c848307ea125c401877f011604fc3cf883d007a00dc00184370dbe2f4a21bcf8708f206745478bb5209212dc2bc85971ef635246e890ef231a2fba20cc91f17810fd62ad8be4804f11e42418039107a114c166802687a700e441e43bfa4ee4e8c7ce4337a4421bcc1794237846e01e40ef83370146304c2418039107a155c82743378b4251141cb87e506fe23240d0848304f20cdc1dc8497107a200c1bcc03d0efe0de404543b98aae30a219bc483204e00e43bf883d11fa200c1c488a8846f08dc1dc82790ad62a8c552870917820cdc8cd43b9a04e0cde3c2890126b23ffa11bc07903be08dc2aa82c8864723248bb42c98906125c401877f04f2466c04581a105924a6211bc079046e077a164c00706f108de11b8557137908de8728c28845733242298bae83e7126c90a41eb8ad605a420180cd21a24c0c0eb407980f23b5a0dec26b25dd030e0de86970f6a1ca42f480c30ec904c69288403021b15ac9a0837480f304340f58079026220fc731413184da3b5460e822b06ca06844c0896f03de07cc4cc89c30afe21047b6832d077e04c2087c7690eca06ac394850481c30b8c9c780e080f3043403c8061008e09b408792b1202211ac21d82e31f1250248f481f114c6299c2ee8ed4821f018421d806105c6043c836421582c20c2a087c1f903e609b448940cd8ad61c5c10a407983d604340ef8079019a4ac41e98dc903560cda066c1df021a07ac03c80cd0b523dcc76a89250d924b5c07483b8819b011c1914079808e47a403c9417022e0334958885b246e3ecc51c8ed4819b47a40f983ed04da29945338a5f0bae0b2203cc04723d201e408792b110b64044269846b08d23b546588a3904f21b247d985cb0d2648dc06681ef12fd033605a8491044e01b406682371b1e1cbc0c0865d050e4662087d1e903e60fb476a8279021e29921e9d303066f48b476a432380f20ee20f5c10d03be106419b81eb064612dc1fa41eb84f2231c4c0804d06463e1c23c927107a6165c0f5896f088a3b541158436888b39cc0338f71132200d46e882e307863f1c21f4427808e10b483681f313011066086833707b748c476a43d383e6109a19bc1df07a60cdc13c84b71bde0f6c690440d8af2216a19bc1df0772110c1e981df066e155413c804724e215e423c8b6f1bde0f6c69092531b1e27047c3859709ce05ec7e788ca87b734bc8cd433787a604340ef8279008e49c42bc8def0d6234847c383db1ee626044e481fd066e26621edcdef2686398c4e08d8f0a3a340404543d383be0c8e2b6832313790cbe26f81590ab20c2a086c32f03be0f4c0868479088a1064813877d0f121e144248fbb07950436813877d088a103408683da881b1e24206908d19651116813878510922c4c43685ad1db2019c8a0946087a70f4c60e443787622eaa20ccfd506fe482a206c60311922b0a197c1df07a630742068ea7204e1df47978411065e180c2f5432f96d62dbc2d090491db2260c197440d87a63074813877d1d4e077c9c38ed08813162c65943f9a71a30721fac12112721afc60e43eb8762311a1edc3b1197501e602d807887a7077c7c683b887972da45b68cb1041e3b62111c2230b150ee665883b18922162a191c3231bdd077e0ef8e3e86f7) (ReplayFast.packedGroup 6 0x116c1f1833286eb44141ba8cb91d5e0e066cb814f21b10dd61ba88ed1d4d0dd68828cb08613045c18443238e5a15a424680c3011605dc3be869d1ff50a6e6708d2b1a2e311c69484e108220c8a128cedf1c663aa4659848d0811091e0518e5a83e7028c75941eb81463aea0e3c0a31d6d02de01b90dd016d06a623d8b0b2022168c0f984c0827f4b5c2e29237085d02de09f8f8d016d062e02d8e73031502de09f81a9016e38740f58e11007e0a6c6ac40b7806e04fc1ba80b7038e091c05192b51cf235d4685886b09ce05dc2be41c7806e02dc1e9813e835304fc1ba8037016e4ad40d492b30206077a0d4c103266904fe01b861506ea25640d481c70ad60e4c43a8167027e3884a248d5328e233ca09fc61512b215ac43a813f1c7e45743be8c7b19de35620e3c375006e02dc0d481c7070200dc05b8251006e02dc207861512b215ac3898875141604fc0b3816922ba1df4797839506f2316464592e504ea1804870858d08910e5669a8cc521fa368a0e3c375006e06a405b81c70703325c14fc3791d31071e14f81c68573121ca03429f806e0a7c09f816922ba1df422684a319810a7e30a89590ad61c4c488918f23c6282c6e892f3268d06a61ba81a9053e38fc70e8e3d09be155c26b946b19f2010c08b8480853f06a41c98374835300dc05b81a904a332fc1bc8efa83530dd401b81a9016e325c7488e9905260fa46ba41a986ea00dc05b829f0352045c02180a3090209441ca8ca51fba3aea14fc375006e02dc14f81a9857206a41bc8cbc857334d497f8ef4853f00fc3e5829f089a0ae21bace3107020dd4744945527bd0dd61c08375006e016c6c783df1a42115c13a8e630e2a14ea22bcd41206d0f7e02d845687a74edc9a343819d0a0dd4081934686eb00dc1ba8e3086f30a4c249860704d62314431878b08ed0dd665880b71db2264c742436382c2286215cc4850eba021c941877d0aae1e246d3910d19910a7e01f8dab010e1df414f844d1e150a7e226829e83bf028c73e8e7b0d4a341a0cfce1b1b6a3252061d189011500de01b80271c8502162298e40806300c470e4037806e0d8c01380c307a6021448f81210a2624e2061c02706c600dc0cf80c309ad067e26b9455072503360ac855b090631cc941888b0c2e0de201bc3df006e009c21180cd033e02ac70e8717080615ac15c838106e903361ef80cd06c6077c01383d31c7a142c1cb84ec8a3b18141bc86428a172fd401c8c7b00a20f246ac43d387a638721efc363004e135a066c1df06c600dc01384230a1614742b584030e2e1d9415c80cd21a2135c08180610d5e05a41ef839b08750f7e08b81d107be14848c580fb2429148670986d88a3b100c38b82b902d215ac2c781ea8a17135c0308f210a1638f2097c55709064adc95c8803025e3362285c55709064ae467c45099c8247b4722430982ca075a0f6c3a7014e3e9201bc02703be0c240f68e31006e142c28445139b722fd40828cf88a173844285838509ad142e6db941b035d00de01b81ed1c62142670e944509db39042298bf4806f38c40f68e1d04e600dc26bc0a31c5107b67188e1103da38f2267c0a328aa38a2184c02703be0d8c18483d3889e2fd2184c2731e6e1e14480844d007e028c2078e291c8247b4722830922ae16b42bc82490bf10d8e0138e30842b137c2ab8f6083db1be40f6402da2f21df2013c027042a00b474b40b1820a342a016c1df004e085427684cf005a02c41b183b380ce21ac31b80fb24ed0d8e05184830042300c2ad83d2826316b4589402d899e077c27682150262009c1b184d70e2e15ac20187650e4603348688169090600b41ec83b306020e6c284811d1a2a337409788450b9114260518279011623c43be92770a1100b605187170ad6282c928802d27b114266b893451d050d8e09884d7033f05a42b587170806074c989876507be067a0fecfbb10921e24107410f820a24d2016c7170ad6100c3b2816901061cbc3948363021e49841d985b703fa00b2276c4cf03be085401384d709da065c0518483092e200c3bf804504f2022c09f8ced0602038490a8021242235c2280cdd5242235d227cce73167513b626780a3042a009c27681031cf113b60ef84cf042a009c24184d98b16325a03bd35f00ed135e01382151cae40a2269cc971d32142c12583890bc23a520cbc55b1ba902c60cb80b112c1133e01382151d091296942877d1b0d085601384a524f612940558cc3042a12949d383b523da264c78044cb81562eb2252c4a5042a02ac265844f1759132e2528215015611340518ca528aa3302252c49d0429128e6cf92851cd112866c192851cb50cce1998098893b00fc1e24215842a3b5a240c249278508560558cb10762077a098c0270262085474b447780023d4210ac215026211dc93a412780c23c8425f8127136511de10a813108cb0ed422694551df9085676b8131804e04c410a8e90886f267c07642919afe1b1c72c421583be137c1488483042904c621b80ab0522077c0988cbd089e0ee439241318146111ca2a8ca702621c92223c44d1de110de14881df09be103c2419389256d0a460138e851da202ac65881df081e124426f860504da0a2c84b800b05210dbe13c80a31cf64adc401877f0116053c6b8432386de36d210ad2b70646200a0d1c4830aae137c95b883d1006)) (q (ReplayFast.packedGroup 6 0x9d472843378646325c191801d01860e8c74b432380620c8c337832328aa030c0c483b483fb09e40fe80888647030c191801d1fca0cd622689931dfd0c8e0618fe50186113401f83c51df90b0e3a892e6856f0074158828b1975030e0618e8483fb1e140fe877c818700c406182b70cde02aa15bc26b0062030c334866f1e6e0aae3be87890f0a21247dd83cb1dad030e06180e1815600741e940c381863b644c98cb08187007476b827901861f649fd82aa81874d1c08b8061008a007421d8ff700fa089c79b87851f760b0c1f08ed10186059418088e701c2037438886af0ad208b2061ce63056e3cdc3c188190f0a240476b88b908424e7202cc4df091a016413c81611ec2022c06187850efa14d448087f1086a174c9ce4309829e355a179c0a3043d0bb61d18cbc837723540dd41b9860206e216ec8ed1ced0a4e1f58d2481bf028c65240b7814639e2018c3230062007405b830f01be135a05bc0df064600c430a8959016e135c16e839281bf00c477380df006200741918293016d0b7603080e70ad21122149c06101ce15a430a8959220a3fdc21d84d1099a106c1258fe5192d092e1bc82479d32113477f40df864600c405b80a3003a441406f83791836324a06fd3e11d0500c60188e4300620c8c05b910518f6135c590806101ce037c1f1821881bf441463d80df04330fc472240df89ae18f4123403180620c8c05b80df0496145c1da8061087613447fb85ad064e039c88283e322d24c040c792d90526313410c8cd48527011c7808293123600d49af82ed0e4d092e05b83230062037c1d19105041e092c7fb85ad18920864662424b80c2039c8828ac507c50866242803d0c4d083e05191051949063e2df8da51e62502206fc323016e037c0c785171d2e0ed42b4806101ce3bcc277844d22d23bf490a843d09a2133410c418f864602dc06f818f041e441464b42198b7e16e410c420f890e441426c418f84f244142268f370f0a24040c784ef041e45a41d180610ad244145628cc1242a47b421e84d1198a16fc19b42199fda0bcc60f92e8841f028c815858b1835063e22381f323da32f41c48ef481bf0c8c05b80df0a2e3a5c2b4818f08060ed4030844d087610f41078efc831f39ac0519105274e173c75c8cc327ee11da06fc18f01bd083e26884cd0b7e16e410c418f880602dc2b48323220a06240c780610ad2100c9a0910516823fdc21d84d30b8213343829072831f062413c8f370f0a1df47dd88490f12063c90a91ed1fee134426685bf0b72086416e8a85158a083c5cd4219a68229820c7c44d074633020c4c0a30746329206fc03109f609e40b9811f20a900c605b80df00623f2c71e8323016e00c406f824b1c86045c2b4840302ca07440c7818902ee4d0459091050432028c63b8d55090e09cc0f7424b81be390c06f80b7064600c44c781170146384437c8b2104e6022c3c2890126f638a403080e706d63912018c0df064600c470e8117008611342408e40848f38742268508843f0e8c653421980c250248c5843b0a923de20f7c14f074e000c3bb40df816e037c2b48308824f121c88d40df864602dc06f8fcb022e4414051812703de145c7358ec11b522e7c6659409029a09d41f1822725a63c220f7c127016e037c0f78fcb022e5024113806101ce441465e8b8904960f8c77a41ef816e037c19180a3024e3f2c8828ca700a6162a093c32301be02dc09385171cd63f2c2b48117076a01847fb94090876039c10c84d107c63fb47e9901108ce45a46d28f1520b6087a093c323016e037c08b8109048e5024113806101ce44146458b2b04960f8c73641098df24bd40b08fef0f0a1e0c23089011032143c19a939c81bf037c05b85690a5e045c05a81a100da24e408489bc81bf02dc2b4832301be26f47358d671ca2117c2268e6881bf0c8c06f8e97014613ec0938eb881bf045c37c827700864bd40b08fef13021e0c23088190a1e12a4851807f03de037a23bcff71e0216ec77e445798aa0e8c6c5421188764b641084323864638c2224d21508923fda10fc7650ed22ddc0d5821e864702dc1919105066632c2224c4d1099a106e2dc841a86670074199441b8b7e3fb420d895088130de47474323864638c209bd10518f2355c270813687c715a41b585c3022e3cc4193870a826f123402c811702ca07440bb81370006446a1b5d1ed0e5a01842b494090876170c7bc84d11fd90c262018308864702dc8828cb106460cce1bc8ed8833f3a3c0cf8e7686473b5c19980b70646100c83987171da10c8e05b91051962398c05b8333064609e41b583e30f0a022c6c385cd056e247c6b943e386e2398a1b5d1ed016e1cb42b482791e6e1e147dd8901083e3b541b58f630de618048004323a20a0c8c20190730e2e0942191c279220a398c1f483231966315c817817707c6311c28387850efa1dc47978a928647398c13c832301150fa673185cd056e0f8e021891c86471df479787850ee209e41918ea91b021bf481743df84f20e56045838b86e21e121bac2791d4e363c658814d06450cce05b872d0ad20dd48f68333080613f48398f790de61c447b994091dae0dae76a8e850b020daa199ced7016e44146588e6304ea13ec05b82b70a5e068404587850efa1e0c7dd87dd0f1220641c5828b04ea2db46c786c70ac63fbc16092f7104a) (q (ReplayFast.packedGroup 6 0x11e42284115803a38e424684110052053c270813719ee00f4084d1790efa4c2a06dc09d005200c406d8677021247d47694109806200a406d867700aa11ec2188047021232dc65d85af05061f2c15882ad027e09ac52741098062036c1998676813b38c4018802901b619dc3e582b71b1e348408e80a9013a32c206dc02900620154038806b08f2434409984af08e213cc049c29520ee3ffa035c06b220a024c5bc80e8812701ac811817700b63dc4143801d04d64414208848903ee03a45c18b7101262bc203dc58b070101ae00e8ed711da32c202cc18103dd00a602a8047006200a402d806b08f20164374901080b300c402a80db00620154014806b00b2016c0418f712046192c0c391eb01d6016c041804700f607e442d40598ad6045c0b382c300b101ae014805b00aa011c018807100d6017695a807b0bde10b4109805c80d7015403580db006101ae00e82851c2e01ac08f8173127d01ae95a802880a71b147df402980d603c4014805281e3015488591ed0211014e02a803100a6038686e867680a700c402a806b00a601c400e80e120b201dc70880f118fa39246ad84a51c8d03c670b8e11131e022c3c2877f1202200c95b851b1c99038600e805500a638440238e331c721be4139816101c233dc01e85071fce1e143c184611202206431084550a1d038682c806b80a6135c718805380aa014c08a8053005203840788055006201c400e9059191601dc65e806b044e41b2070c05500a6038408ad0dd02130154023803100e219dc10f9409022a3fdc36485e5031e40442168467242a45a47c440e181e20154029803100e2007408490591c2e01dc243804701c23be468284270685038624380e10ff5032603081171ff2039c21d85c30ad251342688ffb12ce3fb42399011161603240e840f180aa014c7318029037a32cc86e8055008e32e4070c16104ea022c3c2878312022064070402980aa216c353805508f22c2c25784b510c20184023803100e247b47fb80e70ad619242e0864d231a1a5c014802b0e061bc407883610ec506f602a90dd0379087e2f68ff6837b398c0de821f1dad01de030843b09a20c9c8b48076843f09dc1128394837b4164029418b846e32fa029c05300aa442c4f040538062015402980db9dce19da02cc4b71dd5014e018801d00aa09ac02980a300b2036c1da8e5b0146062c0ae83a31889062e23c80a3008e022c3be8ca5085225042508eb480b3028c02c8c8902130e8c735405981463ae40518109043d014e018805500b2036c00e8ed71cc600741358053031605741f48292831711e4045878512020f7c651841127021bcc3b58c5726a632d206dc56b008e01c408b9049096e059c06d8f81073e13cc14a907681f31be43c28783120220649f791fa80b300741288e6301f23b546588ea706ea016476940f9803a3b5a070c161273a115445c406b82124bd43c2877f1f76200c95b81bd199d0156035801d01f20152035c055130a062a02ac06b01c2015426741df84920f92070c0e10317015470e40e181c201540c5844d006231e4117801d03be1f2c71d8e3319ee124c1588fa923fa174c9b18784845f00fc71c860504e64cb20c5c0551c81040e2428c8481c3038402a838e81c3015471b8c791c2209bc7ee8f371c761e1400e890122aa38e2035ce3100ab01ac7c6806b020610dc02a8e8480d7015403580e1014651540c540e180aa32542048055192a01ac00e91ed05ba3a5a035c0e100d600c402a82b90cee08bc46a836b0496321c629814d09d6421a15cc0e100aa007474b819f992e121c26c40e180aa3254204819f00aa3254035856b01c2015400e8e971cc60dc43c28d871ae5067e02a82b9192a39dc2468e8b033e3a3c3c785af26a10ae602a8c951cee123400e858b1d2d08be00e81de81c70a0c071833880ab0154116c0ab0313007407cc05b008a1a0c03d4055807e103c03680f9031201541169455014632bc24288c50c4e09ac30392a5051a1efc40188450c8e1e143be82bf25ee4a9c3b887cf0bb614c48f7422d80aa3f9407c405789060ae202ac0f9045a51542e7828b04d6028c01f806d01121e143be8fbb0f120afc16092f72492495c1e0805700aa08bc3d78b5916aa1f32116c189066a03e20efc47d0e2615ac038828323ea100c099926107b213cc27892a10ec61b1495d418981f2028c00e81df1fca47b40c48cac83bf03e400e803f03be47b41e283b483bf00fc00e844d0c7a077c1e2847683bf0e8c765407780c2039c022807681f301ac0ef80f9006200fc156826b19760ac4116829fa8aa306a116c67718ae0984731816905061f2c9dc89f281f3077c03580f928aa018401880710cee1c4c23e82b7045a398c141813301ce154a116c03f132609846cc40f983be264c07c41df803a077c8f6826b045a32e465b91a322f908b6035801d03be47b42b5822d01c34344201871701c108b670b8e631dae0e2c79b41df9962176475341b9822e06e20c5cc93090e162c1bc8e97003a3a0a070c06108763fdc11693031e8a1f0c1cd40c3814639ea035c29f0206030c14f806b01c2441495992b503bd0386882801d1d2e0dbc0518e7c80d70a7c018807101c2030c03581f281c3062c070406b853e040c018829f015619bc14f80c3256a441422680a300d63b1214fc323192e0cdc191829e86d7) (ReplayFast.packedGroup 6 0x1df440980250906155c1df925e804b4b84010919f1cf9005606d8d14801b00342118025002a01ac60391c70efa114c3c490cb005901ae00a806b1752303c243801d076e3032035c015238e1df43c4806b28820f7414387b080d7471c3be87891942121c8ad8d7e804b108c0068015004a00447e893ff24f5009600a81590aba028c1808049004a300c6078067003a0a8c0528c0d02ee09cc045877d0f063cbc3d68819036604045e681471cc2486a012c01502b21574180827d238e1e143c189010f5a01ac12193ff09ca3f042bc802500f20a8c33580a525ba1fb203ccea50c0a50e2035c015014613e42298ea31cfe0a8c8038f9d09f6007423f91c70f062064041855d034209f46bd91b7263e3a7437981932292203c1fd81e2802b00540358be118c201e46ef83f11bba4ffc02e407998c2121c5f08039003a3774302827308a6218c03d8dda80d709f48a383ff0de60ebc1a9806b179a053c03c87cb181901e63028273169101ae8a3827d07fe0ebc37681a5288209f412193e2802b028c13e801517c2300c8a383ff075e1bb40354015860209f401c801500f201749ff84e51bba15e413980be80f309f48a383ff075e1bb403586ff041901ae0d291e4802b028c00a8ddf0546100433687ed048601762298dda802b13e413e914707fe0ebc8ce86ed034a4794741400d89f600340d081f5084600544f68bbb00d6114c0088d1104ba344a016c6ff1939005600a8d0b23fa1dfc401802d285a2ea2016c02d1942007403c805c805b47f43bf9044802b13ec0d081f50aba028c13e816f002a34545dd8cdd236e343c4c59442802b47f43be87810f063cbc3ca8819005a0074151804f02ee0052027d1fd0f061eb41af81551799005601e8f9d014a3a046b8804f04e602a40a588df13e6096c00a402d807a303c6bf810501524c7c89b80b90de64baa006c27d0846003404e8485005a0324046402d89f61ea46ee8ce71a8e05bc139919b09c2237c01640c9814609f40648d131a0e18141399291113a0a2468740c98dfe47f43bf88030146032422992b718064a445c240c9814635ec0648e7e813b028c13e809d01c2341c9708d1481c303840108ddf1a8e019c15184e1227e15f2070c0a309f2467406dc0a31d0635fc064c94d10d50276006827d09f6036c04e8d131a2a310c5dd8cdd0c0a09cc028848700720f240f7845310c6343c0bb8d11050e19ac44c409d8192027206dc7a91bba05bc139893e819347f43be878904fa090c03c8c0f19424fcc559409da882301a046c08d013a344c1f88c42813b47f4049c77d0f12432c64b408d97520fc4606407b850e0f7203cd1fd0efa1e243c2877107ba0a1c3d88ba9181a495c13993b280ef432c02ec4531939003627d87a900b200345f0845304ba376a006c607090a007413e805d00d647f43c2877d0ee21e2403b84e1001a1f3c00988df04be0eac14c88f708a62ea203bcbcd2196314a035cc4306062eea006c4e10c0e12148fe877d0f12419c3e78255001a495c64b405d814613e433981ce80b3007474c40538cd200da018c05500a65114014c05d00aa014c2d08029049201dc0188059220a03c48858e271c7238cc63c830919ee10442468273007a02343be917909c2355a02ec03100a603c426b403180b2014c07880552216036c02c910500a603c402a910b005200c412485a100ee0944135866905360aac83d405980d600a4029824900aa168403b8f95095203c402c803100aa014c02e80f100d60c6401482490b4201dc05180790316329c95c8c4480f301ac02a8053221601e41d18ef880f301ac02a805301e2442c064807880d70154029910b0062017407882511c6202740358cb080ef05940dc406b891a01ea02ec04700e2016c02e405981460652029c03100a619dc773805480a701640188055005201c400e805300d6024c030920908763fdc326807705c60d240718c83090e0382071ce3d025e38fa070ce4919f61a94726409380620154014805300d6135c02c4053880601c423c871721a204cc2b5847109e6024c02d80e900a63dc2049c4af012501ae02c801d00620154014807100d648247fb864d00ee038477c8483084e1f4c17840e185da068c1d2406b80b2028c3f58059003a01ac06dc3b50746083a035c059003a01ac051831901b63b047638d1d084e4ae206dc05901460e0c064c237059101ae01480310806045c0b2830100d647c407482c30d0e1412035c03100aa00a402c80a3022e059418080dd09520d2405780f7014e00bc072801d008e01c422b806b0ad21cb439b90af0a7211c414a935f20ee081a035c0a300d63b04763814f0cb501ae05182f304f2053c1d3865b06f632aa02cc06b00aa01649048ea680b338c4018805501c201ac0148055003a016423c8133026e218404e4059803a01ac014803108060154023807100b215a439680db00ef032403b40db84d6328c7578ea91b020da40a7828b0de6022c96887630f0a089c0d589010ee22e3c7a440599da600741358cb10922162c76f80591b2d027665182231d5d01ae718809d00d600c433b802900aa169c071406b813a016c014840300d605a438b90d10ad63dc40eb93031f7d027620884310052015404e80db18f238d46ab848d026e38cc27081151c760ea4158906e822b015401481371c6615a42018114826f))))) (q (q (q (ReplayFast.packedGroup 6 0x32661591810cb502e62429229000e4a0a03ccee7185d013e43580670106036200fc00d009e01e405c84230192007a078c47b0c1a01cc259859281d339cc18e40d981b218da072c49b165100be02582e309aa00d425982fd2501007e00f83bb078d007e00f84fb005e21ac0bb80e501663804699835f1b4102ce93b80fb162616fc73993cf0ce202cc24d824d22921352072c4531a6237fc2ae810527c9036619280fb019710fc2e3857302c502ce9e7859b17ce17fa017c01f00ce39cc04184fb009605c445a80b3162649dc2df80cb09a2133443581930a8615248a4823b005e00d406c85a10035036621685e70bca3792017c4d1009600bc2d082fd01b2397c33a8916819749dc410856d1ef6090c7c489e500de273a059c4fb003e22d40b8863d016621ac1ad80e506ca020c033804b006a13ec45a81711ce601cc06583c723ca0c1416280fe81cb0d6c0338e73010613ec7c2843f0a8e150c072894b128a157462f40e588f6183403983ad20fd02ce27d88b502e2208435b401f80ce4c547c19319080a020c27d80e5023e05cc1e38947128a0c5416a836706da250c4a982ff003e09fc059872081cb18f498c84fb0282046403393151f06101418a91e5252208fc17e83510ee60794355905b0e421b5c415868f14b5038633a84d1099a08ec80185f905b216fc2034079819201e407040e3896644f2070c0c901c23b9c66140e180721214303829910c609bc1e340c9817210c406484530c06121401c82730c863fcc3c2877d0efe1bdc37a890110921dc4401858305c2125c95b834b00261054209825f21721f7c3fc8297110220dc1d085b50c8103260648ee70659036e2298cc0819302e421184fb015102e6035809300720cc437f83c6813b0fc465240939dce0ed2035c0a308a63ada027c00d009e027405c84531dfe01ac04984231c06471c3c188190aba13ec0548f9502b60f1a049c0bf012613ec211927700ce39cc7808efb279e4fa4338859b09a22f9c69b8916812714bc7808453012502e60f5809d809e4b84006804f00d600840518883013a108c8e387831032114c0668eb51b063adc4c586c7078d027697080a300f501ae211809d010600e405182a700d607ac033929123ca21ac98c9315050e05dc05c8dad09c209842be82731cce07b469d40b98072120c2ab84df0172114c6d886050c86053c98d40b989f616847ca9233095236ac139830a80d700e405c91e526320a1c064845300d63c3a064d3110b4236cc91982611cd502e60518ee71d9d0276211904100c647c4151866d265611bc951404f801a027402789cb017202fe2298efe817313ec21181eb0152121c73680251b4502a616684690b22168412186b51f2a09f486984e5158204a421d86bb170d024e77d8eff279e4fa425486291a69013e00e80a3009e114c77e80931d71013e027803900a2114c05c8093015200e405184870c0a09cc431828707ba3ad410a83c6817300e402880a91dee014401c83c91b3d02a6243860504e6190c431877d050e1e2489580a8816310e436040a98cda226204eccc50846114c05180779982329456486c080b309ec7b0404f80b2013c04e807680b301640548e032852368a054c059090e02a40108883007222fa054c059013a114c6ff80938cd6024a04ec039090e230a049c5bb0b42090c2fc4059884602a4270809300b231c46278039029e157440e86f908a632448698cd280b3028c65284230152457c3c188190f0a1dc43be814f0072138427d8273016205c44478453013a016423140b19e5e024c21180a909c213ec13e893f113a05bc869830112ea114c636840122f2502c2ae81470d5225e2054ccc501be2ac422986c118b5027655c86c1191d024e662815f016a13ec04981750cda253a049c27d016a09cc6338121021d023659485a728cd01ee00e8eb880ef380c02ec01d1c01013e662802d803a330a012c2710989005633585bb0f4e197a006c00d08460054603802d004a39440b0809320a100960168039004a01740518e99120639e42dd8e511d2e40643be8789192e2bb402740598df2405a012c02509f6114c4d1402d807200b42ae815900b212149414059805a00e4a20805900bb007455391431cb20bbc379810b1afd01668e387831032497c2ae886d05223a92016c039014600b402c8dd52622017474083311c9d01761219319080a046417e855e80b30834016805900ba01ae13f9319080a08fc33982da80b300e4229806a805b028c01c802d003a240c80c87851202007497092e30a36393a016ce831cb2019c7b885371afd0056006801500b2301c1b190510efa1e2404680770ce200b203cc03906620502035cea10662395202cc05917ee303c5d4801d090e303448184c51799016605180591c9e3a0c649801d090e3a0448184c51ae101661b1802500b20d8c828877d0f12240c74c85bb192e2acc1438e511d2e013e42e82151d25009682887851202114c7518e55003a146c7504015801a00542428025009e50d45dd404f86c615742428039250500b612189e9036a2a9a012c0a31cf20d8c27d8dd500ce4c540b98f830e3a251200ac0a3002a15740128bbb1806303c03382a3014a05dc0274025802a0d8c05191c70f061eb474c82a31cf215747ce8177016206ca00ac0a3002a00949708c02804b0a8c1b180a320a2) (ReplayFast.packedGroup 6 0x28c75a91b71b05028604180a303e6114c48f8b5b1d6e337c44280a1002e44fa050c0a320a21e143be8d830ee23cbc173897b1cb5025e00c806b0846000c03b809710da114c6ff8d9f236e3bda04bce730106025c7e28479009a10a204bc86d21c901de051801d25c2410400b80771d822d9425e4077a082005c050892725c2028c0f98479123e10a421584b5095e15e47cb80970f6a2b5c08e8fc280d701ac0518e7900d6325c00c806b003a108c74b944104e619ac80c877d0f122acc143846f0d8101ae001801900ee02c403540ff9ffe15e43028273234902c600c800300ee51140f94077884601dc05880da80ef108c058807721ca108c058845300a2247c6ff8d310ffe054c77b885702ee40ba03bc42300ee0074058836481cb0ffc336810c80ef108c05890e501ca114c21180b1014601dc48f8ef71a62208c6cf40e588f200e42778567259e404c7c3860504e6190c7f987850de624046af8fa70a46186c0b48f8308ea12bc2bc819b211e25aa04bc66d1e3d006600184230032025c7e88e991d22420474880e51d2e00446ea40e581ca497a078c16907fe159c8dd40e58ad6102c33a806725224c6498a86d70ddd025e04b80191fa1025e00180191d323a448408c9707e23a5a00cc003003207cca22806a80330064001809681c339cc7c3911310be0cf413f85a701c20b1c33f830681c3013411f86ce81bf13bc26685430c3a1c6429140b39c024f946994097812e511402680670106247c1084065809a39cc033808326324c548f2886b062a0c4c11f80b3087e3e147e3882b1ede00d48f5806501d502ce2a389d081532c4c2dc80831ce61f448f5927725224c6418a81c90c25025e211809721ca3bcc03393e90166027a04bcef500724794143864301ca1e1200cc0030032025c06f8131021d025e966803901463b0c65383f10c0e0a642298ec110c63afc13791430e2a397200cc0ff0006108c04b80a9197a036c27784390032330a054c00301fe025c05494451dce0d92054c0970846121c872804d015221fc0784097812e049c65e40978846040c1f880bf09de11e40288487087209cc80c877d0f122acc04b828702ee02441e1856520621cac39880e10f91006623c887f279e00648da83c281ff000c07f811f01be04c605183f11d75047e0f9810fa34e0ed207fc003084603fc087811f024f114ca228cc0823f043c1f89445017d043e65e810387e23bd2078c0f11cd503fe0818ee701fe114c0548f068207015c7738e6b01e203fe23c82cd06c903c67848ccb0072507a00fc1cd1e05000e001801f17e9012e5a68a68803f000c26b801f0006387200fc003003e012c436808480970214078804b01fe0ecc435804b24ee150c45e8db91ab2391412c8e4281ff49dc9f493cf0242144c24d886b07ae24da078c08500ce46f41cb40e98cee00da064c039066102e600d8a9680e716cc6f4404f803a390a025c55d1b71007e0018423003e012c00e804f156e114c64080598b760b3c33486590e5a00da027c4870072230c6dc401f803e007402c8c7b0072014402784531c8216ec6ac814f024e05dc845404f803a014c02740598906155c01c8059048a314202cc03900a20f240a38d60803f3b9c63d801f1c863914028803903420cc470880730aaa356458f8b230806457c0a7877d0f02049c3c493730ef605dc0bf8059013101ce01c86e12505016645881d505764132027c4531c95012e7738c7b0432390a00fc4870205000e00f8003001900be0a784e1028100360518c128007003400f810f25c2003400f810f0846000c017886b02ee012c5ee8931178d012e08a848500b22f4a001c423021e013c0178e7309f6012c0018bdd17de2f24270855d063a30fc1398605244e4bf2001c02f1ce6020c27d8003022a03c45e480b909c201ca05ccd4700222f6a039c0831ce6121407880b917b6016607f8497000e136a001c04f005e03a427d8bc917ae1f5405c8c3917b62fb40bd941d0006486c3d088052559013e017804f186204545f2848517a64ae45dc826f224624b2027c02f009e045427d88b51ce6020c0648bdd1802138402c8c3f00e612a498e830a819339cc041848501e20324008813e81932f6c270814a809f00bc02780c917ba2fbc61d88a5178d03265eb8131090a052c27d88b50191013e61884fb116a013c0ad801117be047c5f4415b890a2f5c0a5404f89f611ec9f4804e82ab00445f2413180222f7c4dc8bb4823f0cc4003881481cb21240988106805f4a4427d9319005e0c5493b831309aa1a4458980a90b8d032e61c8bdb0a7a2f12017c86b02ee4a44033808309f600bc61d8bdd1802120c1378025206e30fc5e38119019500be435817725222f5c27d8485005e047c072814b020a05545e58bb904e621520aac6f90a1a206c480851a81cb0c5493b80e509a900be18a929100ce020c08c802f24ed032e025887f0195052e27d8e6b17b615bc0a0c60704de0d5422e923e81970c4c18a847b005e032a09fcbdf004a351a096c01d185d043e0878141027e30c45d68487185e09f41398bd309c204b4336877d122a45e20a3d2b710061dfc28e4141827e2fec24c8c2e827f0074618412f985e0f1c2628bd2822b15745f2410f9dce30bc085c3f1175904162ab8c2a81ff125c401877f17462f4a06cc49710021e2414c930f22a1)) (q (ReplayFast.packedGroup 6 0x1dfc40180690b9e028c0388ebb254e220c8274071801a000c0328279007202243bf88030f0a212448080a303d60634301915724424a9c08184850d461554147842b01ba41844b3406980ca003400180b7012e01a403894451f2a0dfc813877f100600e41e28ccd256e3342038c069001a000c04b80b700ca409c3bf88030efa1e2484692a7288a219c65e4069801a000c04b8065016e02e416684690b22119c7ca85a1288a10e4813877d0f1209e401c80f51faa16ec85080cd00d2121c2569035156615540bb828712ce417481c873300e241fc1058be70bf503d601c83c5198903362dd8439158a0b3c07a40b980ca003400190270efa1e242e7863d211a03fc0814097816e003400182b500ca02e404b944510da0e5c77a8efb019a380a05cc0b724ee019c0418065001a000c81387850ee23eec13c91e5099a0a1c15f8227009a51142d08f9500364da401a40b7801a02dc032800d000602e40cf410384f20bac81387851202488435188491f76028c08382bf04520372077c06f057d02e604b800d017103761c392aa817321b474c4065814602e40328c12817301941da8ee724be019605c806501ba3b9c0068003003a2ea41bc8c0e81c7121c5d940b981ba30ba032c95901ba30bc07780e30106019c077801d08f60b340268b290b4e003400182b500ca47943068073017248dc415843f099a006c47f921281df00740068003181e038611e80de81bb0374077800d0006330c24380e1288d03fe1468cc481df037403380ef1faa003400191e5050e3bf41358f6c81df003400182b5276d038e0068003056a0074041804d0889037677380dc817301340338e730106038c05c907e81d7065c74940dd801a000c06e80eb285e327c1458357203103ae006800301ba007407582b50376235415684851146228413590f912e61374311862b078503ae15a88d51942014492b80e18072279a06ec00d01ba3a5a06fc4851311037600e800d1d32025e0068003090a2c4c2d680390c4d005614392d0801b037400a849d001a113c04b8015802a4f6a06ec00d24e9025e15a84ca801b025c227800c819704546144097803a113c6188015089e025c4c98bac812f121401f801510662c4a017c01d1de9006600e8eba802b00bc00a80ff0032000c2118097019603749978aa50d81037608f80de8197187c9974097805e03fc00c800308464cbc21c8be5185200fc2ae91c50efe200c36092a727b900be00c802f001900ce0828096805f005407f8003005e20e4098402f81fe0064001802f038204b2017c01501fe00640018423005e049c01981c10196121c5d840cb83822f6c0778c3e8067049c948886b263203ac0bb848324ee132401981c1019500ce0b2811905f6481c5bf80dc805f005407f801900060a0401793ff265d00be6148bd317824cbc3cb84e1095619c4081400986aa05e43a9878b235a002c004813504c500560178015006600640018955281a2f4c096915d04f61e143be8be5028a2eb2017c003003200cc00a802e81bf107c93d810b186100be0178bdf17962e9c600927902f223a43be402fa81a45743be8789005e4f745d682cb17a500be5d293f717dd0056051803301fe0064001840f005e007400a80df179e305c5fc930d2666306206fc41f01be21b416b40dfa81a45743be844d1e5e21b45f58bd9259230da00ad3db083e0052017c02f006603fc00c8003023a037c09780e1185e00449ee40e181c20472097c01900662f9208ec11d185649045e9411d97de2f7c6a38be9281a121408e40df814600bc01980ff0032000c2118c1301be047e617815527b9037e73984ef010611f41e1860b133621ac06f9276802b00547e840eb838230e2019c12f005e03fc00c8003084600cc5e58e670fee120c273801d1802181c38d879101d62e9c14c910881d7107c07582d6806704bc01780ff0032000c01f81c1281a00cc08f8bdb18722ec413783d0823f1134a06801d210204fa019c44d038200fc0a08bdb023e00ca0a0d40d003a4c4409fcc3d17b2121408e8c36825f000c07f81c1005e03fc001841f084649ec09781b1265d04be2b384ef083e417c23e84ef2026266c85b8fd0805f25540178019185230bc5e9827102a204bc24a87aa8263107c0e0927a824f070461a411f8a6e4792017c01918522554001801d27ba0064242802f17a50476273835504de181c2814103a2ba1e0c40c87ef237e143a07fc01917e903d639686690cb103ae33887130ad6052450586d72009038623e871302da464a058c35504e2502a00cc44f000500561518067002a3e72001c01917ea00640018e1c810b39cc0338479010617448f28f350ca61a12032ce7300ce3e1c026808322262ca442f91b50c3a47ac54b80eb062a0c8407a83908007000c00c94450109000e00c80031c7900660328019180d02a6261843a80cb0064032800c80f319d41c640658032000c0328c29003a02c45e08c2f007a03fa032c42300060064614807900ca03845d64065985e01945d68155186101960548bad25220192054c0a9175901e600c810300f102f67c385a70179040e00c8102821f15e47ff410d87ea30aa081c3f1186102c605a84188143050c0df4097877230ca03bcfb9013101ae00e8ef2803301dc0518e7900324b840354077803201ac001842300ee025c15180a10042) (q (ReplayFast.packedGroup 6 0x4bea006c0650006001c120800c80cb000c9ae80648123018421d80f31fee17040738479123e218442d8f871616048c18d87bd1f120c4443e86110e663e0c2a785190de1019605180650932396a032c1f30146000c8a28ca50122008424384790006028c0038047012e1dfc40184970866019204bc0a3035e396a048c0a30006090403f8e5b1d66045c13d885b0c0a34642bc890480df01bc1ff852b0ad20dda042c34f281101c6120824f0cda102c2b4907d0e860fdc14e8fe11e6205cc0eb406f8cda102c396856912b501a6a2280e4801b19b43694007801a001a019c479123e4044a0485970065001e0f580a31dce001a032c55b1d6900ce90a88d10626171c7fb4007801a3ae4019800d000e38a40018031004209cc6a49469035a0bd2003c007081a000a02bc2ad26d900ce0068eb9001a000c8a2809c801b000c1ce80078146003475980a3000e015a00fc2790065001e051800d003e000c8a284850062220c010849710061dfc46180070f7604ec6aa4057801a3aea014c2870eb1007e773800d03d600341da80a3013a003602b801f00de00a400680571de6015c014800d1c0200a400680571e0200a4006801f0006067402b84851fee019496c943518e6099c70b81c51f923f4c7e04065890a000c02385a104921204042826718e5015e1878002803f000c014800d00d2007c86e8e06803f000c86e806900064514032805700520034781801f199605f424b81cb240101a6032800300520034034807121ba383a038c003228a43740ac806119aa3c3407e843a80d3000c86e8069000645140328057005200346378e0b039a0362034c00321ba000c8a2806500ae00a40068069199e4bb44618801000e4542034c003228a015c97688c3100200043c4811080cb00a4032800300c210ec266819d01ce01a423d81a90b260244306406980520034780806580ca121400191450052003486e80b71996099c13e8607053237349114065800600a400690dd1c0200a405b8267286100a6001806101ce011c0148ded094e08e4790906d063e3fdc8678f15246e4ac2006c00d00d201940388f05199a382495788091006000442c407180ca000c006806900c244a40388579012e0fc463440978c06025c139929c812f0fc46634065801a025c05c8064812f01a400680b9012e155c1f88c6a812f000ca2c8273012d02e61398032812f000c03080471a9215e4808846b1fee0dcc21d407180c2515a006c0711dea01c40018061087613447fb800d0c2a011c89480971b8241b4927890902b24ef495880cf129d025e0388e03016e099c019d2fd0efe200c2ae849708b2116c019407180e201a400688f501720034034807111ea025c95388030efe022c3dc80b704fa2552038c07100d202e404b92a7100620043bf880b011602249bd84ff2229025e1f880968173099c05bc00300c210ec2688ff7033a011c1209129010a15c42d092d90b8e0804189812301aa1a642358b0a810b018421d84cd01ce011c95884170406035409440718006018421d84d11fee003430a8047216241b49278909277a4ac40678231129d003600682b50c2a01be001945901d101a6904800280cb051c70640338006011c97e8159244d00360018061087613447fb82b50c2a011c13690b120da493c48493bd2562031446381f11301000e001800d00d2301a001c0690146304c019848300d230ac032800308f200cc2438071016e02fa032c033090601a46158033090e02fc001806f00e1000e00184950065000e0348c2900d201349e9803308b61164006800300ca09e436d40338196028c0348c13001a000c15a807101b602140198479016e019430a80d7006d02de041818d09de21c430c91e48067036c03480331852003400191e5050e01c406d808500ca09e4066808b083a379a042c071033a02e405b8f870109036e032849710061edc3bf91e5050e094a038c06900e2036c24280e281b701c4065c00d000601942c580be80e3032c03840cd80d24f4a065c0a300d2304c00680e10005012e2a7855109ea012a05fc069175902e6034810c816f01a40654071986201a60348070809713dc025406980d202da04bc78d18cd01be7c3819d010901a6229806f00ca0034001803900d20f1406d406f9ce601bc0268991097a02e2037c04d00de02e4032800d0006409c3bf88030f0a240403490e5256e3d2477b8579012d02e6032800d0006409c3c2884900d2037c05f406f809a02e423c84fb033a01a4006800300ca185461187c5085201bc69884a901b61e4c6cf40b9809a0674034800d0006019430a806f007202e40068003078a019205cc069001a000c032822b18da09e40448c730aba0564302878508b20c32037c2b500ce39cc43591e524ee2c4c69b822101f6483c79f8287056a01bc4b7833f069a0d144cc89c9135a214c1be82a125a101be0378939068e0d3c1a089ad1392266415e885306fa260452a8399129d02de1ae8069038d01c67e8806980e200e403480a3001a000c03283c5194901c6038800d0006019403485cf01460ad430a80370cd23aec146810280e30034001806504f200e4044877f100602dc03480a30b4201c405c8233033a2d6c4c18eb30aba4bb40ac845925821f9205cc071016e168402680978856119c6f34071816e1684026800d0006019413c80390112) (ReplayFast.packedGroup 6 0xb402a800d00ba001c01f8009003a34d477d815309064a0a016c019001218544ac8021001a007405182a7003e2c4c2dc8083013249da003c007001200740068e988033003400c4021801a01d2005c009001a0074722800d0016002400e8084801b008400680e10059013e27b86f08043013c001802d228a01ac02b803f090a230c71e400d809e000c0169145006212140108097007e230c0064097800600b48a280310042028c0278485000e025c47d8c72809f00b405080e1005a000c035804f00ae00fca0e91451ab10286035804f0142049495740a18146000c3d2802c809f028401680e1014201ac0518009003e0bd41f3804f1cb502860518003005a4514041801f001218544ac8e3f1c522c9458992770b720266266861d0006007c12480090cde1b544f4406b800600b48a28031004203846dc4057805a01ac0708007000602e4016404f8e26261a016c003005a015c00f402d809e00b202bd4550146007c0058009003a31dc3378056809f007c00193cd0016304200fc04f003d02164af800280eb002c09e8008809f013c051800700ea02140058fe4810b00b402780a3000e01d607080ec809f001c027839280df078430e404f809e000c00591451fc9013e0598002805b0214005c009000600b4051800b003a515475d402d8016007e004801d000e091a005c3790006007c00584ce803f002c00383790725002e02a81a1000601140478009003a0ad4120827f001642042ce9143154e19c456091c110f20f948e785ff22521b5c3a6874f0f324ebc1698955003e086c87591cb03864d2c12b400b80160154243802d009e111c906877d0f123cbc5f18d9e809f1134005402d8016002413f8003048201540518007089a03b40309129005a2e5415a8673042e4fdc4aa402d82022e540d08003008a002400e80bf005a4b643eb8122801701540058075090e01bc14c804e80eb0684003815900e901be02a8007255a3a42027c80310021dfc3c48f67010d002e0038e95001211f40018055090e001c027800b092e48bc05b80610e26424c29291288017002413f8055090e001c40188010f6e1e24050860705320fbc04c826f0016358c132871f02d64cc2027c0550146121c00480070006013c030806f0b4a030c24b80b70152424a061c055000e200c400877f0f12242c3cd817919b901be004827f05c901560618055089a01ba061c0071baa0156003800300aa030c9ae80090006001c02a801d0a664d1a061c00700060154059d35d00d500be01780088127002400e84c680bb002400e87488033028c00c800980060024232805c80f70c04258816b06b1017600480071d2d002602e8003130a002414f805d000626140048fe480bb000c0618009000e021402e80cd00d647b474c405d81860024042807b000e028c27c800300b60ad4018819d019601ac02e8d0b1d32024c3bf880325e202ca049c003056a00c4003850080bb000c02d8007014613e403d806b008a0ad4018819d04f2242c3c2877f1202200c9578e931d2a3a6497c8093092e116c93b8b132552170c30d872d09a20cac2f0935f05be01f4728834f00b9024e0038b43167e242c3be8f2f0f0a1dc4480815301263a4481781771aea350c80486e509d23f0c15789490af50336070806a819701ac00480c301c20212061c0070012000c04280b9a28a3872004c4870b160022037c003004251546ff40098006002405c9455071e02e403740bf9a623bdc459876e817300249ae8002816f068400380ea8167001c805400989ae02cc03580a304e607040108487007e000c120860510c619d414386cd12aa055c0048d8281674d1c035407b80060ad403d409d806236e203dc03100f5025e00380c28127001c7fe4085800e325a03dc0071ba901be0038e1c80d7028c027c0071cf100b619083250ca23e148678204803f0c84159400d88823aca003c06b010a024c00384830dd5001e003801d001a007c77c400d803e000c0068031033a001c00e806b00f601848f685c30876039c7fb84d10b8202142ae8093005a4be4195935f00de3544a048101013a39ac05981771f3a195c02e402d800e007c027802c80bb133438283fd0ec61d842a1805c8127000c003801f009e007435c4085800e0074001800d003e00c4700406b803e000c0068031033a001c00e807b010a01ac7794085803e013c001800d0062001c00e8385199501ee00f809280df011c8f4808480bb47dc7ce401f80060174904801e80d7018407380470979007e001805d001a00c4027838500d601bc00f8cbc80df000c0068031009e319a035c00300ba00340188385009e317405c8c7c80bb000c0068031004201ec00f80a31d66001c02e800d0146000c018819d008e2d6c25e405d81463294027c003012e00340188007070a0174027806f090e1bac035409d82b20f9c0db92f480bb00340018031000e01bc02e404f800e0034037804e812f024c037c08f00060034018806f012e0e1404e801f05d9027604b8003001a00c41c2809d001a38f204ec0b900dd025e0518487001a025a025c9670095025e2c58e2880f7028c0068e2880df121c001800d0062162c6dc400d80064d74006402b84fa00aa006c0a3000e003403d40658cda0ffc29584fd00de1c447b9402b80c210ec0798ff70b82039c23c891f1f0e2c2c09187bd0056)))) (q (q (ReplayFast.packedGroup 6 0x764113820705de0c0401d80a0804f002c30a80ab001209e430181a1006200b401c90271fe60cc43c286f712023eec3b89157051a1cf417a91ef25ee3db40ee83bd1f99004e01f8615015602cc00480130016511433b802680c309e401690270f0a24040879156802700240308007017200fc30a80ab016609e41978013006e12a40168b2d0ced018604c803f0c2a02ac059800904f200c401690270f0a24048ab857900263ffc00540138012026400980b8807f0354773803e802709ac01c848f09be43e4952801321b500fe06a800901060264059803f00ca01a413592a50f0a1dc47a781d900c2016c022803500e601d4070803f254a1e143b888c5108a09a456c80e30506021402b80ff0876013a042c59d03bd01d6041847d0c1a03841e6802080e702cc01f92a50f0a1dc4005805b04d602647a7800f01c235041d34061813200241358007016600fc95287850ee203840a1826901c60a0c49f806102d6048407a893480c3002400380e1028609ac059803f254a1e143b8809904d2038c141893f051a25cc0168f4f03b201840b780731f8101a600480b3013202e4247803f081e181c952877d25b60382032c0b301aa002404c8031005a019405c848f081e43e427380e080cb02cc01f8009013201948fa80e3051a0984070406581320024018802d0bfa0384030c26b016600fc95287850ee23d3c0ec800f0f021e5446287bf051a16740058807029e038c1418fc90006028407780ba80b301c4002c065000a185403080dd01be00b400488ed00b2013a002c06500620012032c27300d20194002802d001640643c2890100ea02e415786f30a5501d613990190f0a1dc4480877d010a01d430282af1fde1bd437b808e80d301940308005005a09cc80c87850efa1dc479780690172045c07040698f1200b493480e080cb0014030811d26ba013c03480b100ca02e2085c4e101c102c6005860504e618545cc877d20f6044c050406984820ad4211806913be038c050803d20fa025629b80e0811f1e2401c80511e7a0f243ed8013082a104c0c1867b04c5001630a806101ba037c139800500120a2c476804f011e00b402cc0592536015a047c007070a41b4005822702b24b42002c005011e002c13986051fde038c336827d1301023e030804d123e11e400380df01ba028409080f502a624cc44485150851001613980050c0a002c120866d011e1b347f780e2811f001c005827325fa1df43c482871e764d740274005800e037c0308005009e0ba4070406181660184038c01d01a9018604781c1001200c4016803f25321df43c487850ee23eec13c807500c20a2c8b7809503b60384130807102fe038c0b2830103fe0b041548942811f00fc003808f00124a643c2877d0ee209e48b781fb01c1023e047933900ad023e06f80dd0d82007405980d5011e070401893da811f013c00380b3007e048a012c0b10049018600e80b301aa0284047806100da17f2047c125011e049c0e0800911da013c2dd85c30215049e0308051000e242c3be87891e5e3dd407041258142018409283b10171049609281c10011049602880070ffe02e2030c0b300c2049400485d9009d049601f806101aa013c0e08007024744740704061824600b40188061008a4a4a091c02d23da035402b80a1016616040e086b1000d047e23d804d0b4e2ca442f827f21023e1c33f91b501b218e47c2870712d504761278030821719a4396810b211501c67b2878905163c94095809480cb0ad4211806500e1045e09b902f01c605dc0814115806202da089c66d08160ad421182410da63b9449e8fe082230594901410d8f2a2e72085cfb70cbd01ee0b58893060209f49d584b90f66441c089807a812311a4308860f20fe10ba03bc60f1f6500ae7cd808a800b0904a04802b012100062498299145209cc002800100ed03ae2e785791d1a15e407581ab0405023613f808c820f09d48534105803a014a081c14d05cd009e15a802681ff122c9b240eb8af2292200dc49f0035036610290d50411008613480e2803f008400f80eb03fa036207ec04700c20bdc23582108007000c3ec40fb80060f6a07ac00307f103ce001844281db000c9c640eb80062a72074c00315e1039e0018b8281cb000c5b840e38006398a070c0031b1d037e0018b6a81bb000c5b740db80062c2206cc0031849035e0018e3881ab000c76b40cd800638ca065c0031639031e0018ede8187000c76e40bf80063b6a05cc0031da502de0018c208167000c74240a98006348a051c00319ed02860018d208133000c76c40978006309a049c0031be102160018b6880eb000c5b6406b8006365a02ec0031b21015e0018ed480ab000c754404f80063a9a017c00316a500b60018c1c8043000c5f9401f80062a8200cc003196100360308eec8017000c7684009800638c2003cdef00070034004801d00aa001c017920d0efe200c00192b71df5000e0038055005e007c001802100b6006402b884d162616fc2dc927700160034004801d01460a9c01680930c2a256426884cd2292462c7ce826b217e0f541e78da30cde031c027932080af001c02a802d001a024c004801d005e34d4255833a805f00b4006802e809f1b5437986972202013a016c007001a002400e800300aa007c00c802d00ba015c021848102023bec7968da280af) (ReplayFast.packedGroup 6 0x47f4270835f007a00a200cc011003a2614059802701e6020c0018fc5014201c405c80e104f250aa007c02d002245140078001003a00561358020801f00b400891450056003c2aa802d000612a425b8001001623ac0ac92fd0f0a1e0c070877110321cb4270850f0de60044070805b000612dc00092f901ba01c400584bb0966020c02185f30032029c06280ad074e4d7c0bb94090095003e000802d0022016c04180430be6000c2549145001e038c00e8985016612dc25984bb00764be401f830100360334063805d2422050c3c289010ee200540f4907f152e1a5401a4015800612dc008805b0106010c2f984251aa2005403e80cf023500560089145019a089c11a801508d9006e0018011003a261405984bb00b6020c02185f3096612a425b803f0f6a4be40ac92fd0da21e143c184dd09c21dc440c83c300d6144421286f3003202b49af801a807f039407484e10da100ee01680030952004400e8985016612dc005832f017100ce33582a3054a090c3f683fb07e611b2007c02d00224514019803b001e00444c280b301ba18ec4c1402f9ce600ba01dc189002100ce002802704de055c019800a806b17cc302861b055e15e4379801b003100ce97e8003095203e406a402b845a02ca014d2190f02069c0864019952e00d434b81d9113e066a001c0110006000400e89850165004e13090830205000e0018b2d00ad000e02392251652004c00891450062000c04980cd018e3d24421878724220172001c047085211a4216803b002200045968019228a00c402d80290056000c052926b0cc224bc0cc40039652000400891450062006401f805b0eae004c8a68d51000603541368033269a022a01fc011228a00c407380db01963d2479487ba805700448a28b2d008e10b42cb842908ce0004018805b01060fb42ba821d1f5647dc326807d014e03dc18f9411014a040434c8f6b02ee441c2a582670aaa00fc0ac802a807f0e9c6a3402980b600a42cb8757008e020c91d942701a64d7c03e8925062e3c6410e9411014a02bc7b5873320ed00ee90480108067057c41440038022451404e80d7014605647e140018002000a014c04723d21ab47b9807c804f00448a280088033000400c8002803f0644008401980221d5c19480470a3d004e0238479085100460008018801b1e8c3d087710f06017c8ff4005800200740014001802600040168039000a0284008801f01c2432c3c5877f1746002c88980b327ee009c9974001803e003405980011dce0352006c00d00260014050800127ee0354013d3ff01c500369a3860700260ad4211800501420374120800d000e00049fb80d501c620d42ca807b0016517c070402184e6035a009c01f06f20022002c005000e242c3be878900b202642498299013605e4070401181aa01640008098800b007c002802101ba037c00f8013000a014401e802700123d443f9878b01aa1dfc00880e302d21b0a013c0dd01be009c00f8059016a000408f80d4804f004c05a8027006600a4004403386f2007a014c0b3038206c406a4027803e0014010c00b236247f2009c01f0026000406a401f80b20262009c00500da0082008c15d020d001600280131dce02ca002c013007a001431e801101aa02cc016801f01c6180c01e833126ce1034005401f81ba180c249863d016a007c005808101fa009c02788450822468407040278c7a02d402b80fd009e00a4a25401f88160ad4211847902d215ac67290d1026e04cc38b81d30b1e4c0c27987390ec5001606a80050131004e0168031048203740e080d5016a004c022827f056a108c45d8dfd03ce3d2c77490fb05a21c7c8544013808a09fc005815f00fe03447a58040802300c400f80968007006404c800f0006004c06a80270022001a013c603004e038c07880b9038202cc1398033009e247c20880a109c60382019c0f10172037c98c886b01c205dc81b80a105f6046425b91da804f45140168039004e013c205844b01c2015c130824300f1009e8a2802d007202548f240138006003c8a2808301be037400980bd0006003c04191450026187c2fe401384fe037c06e90810bfa013448f85a71652217c7c3806f01b1000e00780990026001c001801101a9000e0078013000e002c8a28159004e3b9c2fe93ff075612fc001812101ea2732013c00f228a002c009800704fe02642cc804f00ce020c06f80dd01c609bc013847b009a169c59482cd0952015c19780b90a8219cc3b983e501d60234423834101ea274a013c00b0166201c0704013801e002c8a2802d013200e401380d5038202cc01980e30216004c02784110916112c084805702be434c05040138066038c13e81c1016601341399145005a00e406f9319047e0be4070820103b2004a019d145019200b2013c00f26224514010cee70bf9004e0a784e126161e143be87710ffa45b499f804e801f002404c803f0c2a09e405580b30026003c0108061288a015c14688c50f7e211415f80ff044e00cc027402188f2002413c86030062159c0168039204e3fcc3c286f30ee214a40b4802101c1003e01f8615015602cc026800904f2026430180830016009c003815925fa3fbc3c2878101c624047dd87710f2a455c2bc800f00b60a3439e82bf03b2089c01a801b2561003e0038615015602cc0268009005a0a3439e82bf001e)) (q (ReplayFast.packedGroup 4 0x7401780b308960074024802b01be037402b85a1012200fc334801f20ae0044143803104164d248b84043803a002a020c00f005a009c000801d007e112c02b4015805e02ca005c00b002900fe0058052807b002c0824037801600da008c0c1002100d6436801080672c4c0084031a29a0042017c011001602aa012cf9d0021008e8f28010802f21ac008400980160022009c05b0021003604f80108017003400580270171002e0038001002200ac8a2802d007203840a180870efa3cbc3c287711202002c017800d056a108c151804f0172019c7ce80130c0a09cc07190072292318c919400b81c200440158031016610c400682b5084645140168039000202e400380dd0546050c04387850efa1dc4797898300160094071866d10ba0614200803300ee1fb2006c01100564514016803901c2139c00680170822122400381430211005e01a804e801b000400880e109ce0ad4211802b20824094011801702ee09cc006903701c60374050946302320442006c14d06aa003409c403b9306004201ac01125c20002018d433002100ae0388000805305bc013c011000246f40318067031a3fec81e856923550086005814f01c1003e00780308037045400780b6803301b4090400fa28a0042001c02d001e000400184a901ba006400580a101c2) (q (ReplayFast.packedGroup 3 0x15b447589368003001c0138009007a0002004c005000e000402180090186003c00b80550896004c006400f800a004401380bf02ee40dc02e40098002001c0048013003600340bb800f008640dc07040098002010c004835d00ad002680c877d1e5e003c02b8009050e00940bb90ad01c1001600280150002037c06e803a8027004c01640099eda002200ec00b01d9006e013801a8023002c054400f8142002e008804f001600d4000400b8022013c002800f00460a1c00580091eda015a007c00f0006001a007c00f0002001401380330046193c01b400f801e03ea008c0010012010400380030072010c04487850ee2) (ReplayFast.packedGroup 1 0x280010006002c0d0801d0032001c01480211265001e00280010342002c0018019003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32412 : (runProg 6 (evenMask 217) (s32412,get4 s32412 0) p32412).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [4, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [43] [24, 58] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h21 h36 h38 h44 h56 h72 h77 h82 h85 h103 h104 h108 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s32412 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3689,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z930 82),(R Z5098 u56 56),(R u82 Z930 82),(R u82 Z930 82)⟩,⟨(R u128 Z1647 128),Z6837,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨Z2700,(R (R Z7471 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z3883,(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨Z1136,(R Z5857 u56 56),Z1136,Z1136⟩,⟨(R u37 Z1959 37),Z7114,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2932 121),Z7738,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z565,Z4202,Z565,Z565⟩,⟨(R u82 Z1350 82),Z6310,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2341,Z7242,Z2341,Z2341⟩,⟨(R u128 Z3186 128),(R (R Z7830 u44 44) u108 108),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨Z739,(R (R (R Z4809 u8 8) u56 56) u72 72),Z739,Z739⟩,⟨Z1514,(R Z6619 u104 104),Z1514,Z1514⟩,⟨Z2553,(R (R Z7362 u77 77) u104 104),Z2553,Z2553⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3756,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z980 91),Z5136,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u36 Z1726 36),(R Z6858 u104 104),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7647,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z3994 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1183,(R Z5999 u104 104),Z1183,Z1183⟩,⟨(R u121 Z2102 121),Z7135,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2950 57),Z7763,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z613 u108 108),Z4478,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1388 91),(R (R Z6466 u44 44) u108 108),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2374,(R (R (R Z7265 u44 44) u104 104) u108 108),Z2374,Z2374⟩,Z3209⟩,⟨⟨Z777,(R (R Z4842 u8 8) u72 72),Z777,Z777⟩,⟨Z1539,Z6666,Z1539,Z1539⟩,⟨(R u82 Z2583 82),(R (R (R Z7380 u44 44) u77 77) u108 108),(R u82 Z2583 82),(R u82 Z2583 82)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3816,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z1027 82),Z5190,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u36 Z1819 36),Z7042,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2827 u56 56),(R (R Z7669 u44 44) u108 108),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z485,(R (R Z4026 u8 8) u72 72),Z485,Z485⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z6140 u104 104),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2166 u108 108),(R (R Z7154 u44 44) u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7784,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z672,(R (R Z4754 u8 8) u72 72),Z672,Z672⟩,⟨(R u91 Z1423 91),(R (R Z6542 u44 44) u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2414,(R Z7296 u77 77),Z2414,Z2414⟩,(R u128 Z3294 128)⟩,⟨⟨Z810,(R (R Z4888 u8 8) u72 72),Z810,Z810⟩,⟨(R u27 Z1559 27),(R (R Z6757 u44 44) u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2632,Z7432,Z2632,Z2632⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z5490 u56 56),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1885 37),Z7072,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2858 u103 103),Z7702,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z510,Z4142,Z510,Z510⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6226,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2285 37),(R (R Z7180 u77 77) u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3112 57),(R Z7806 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u6 Z691 6),(R (R (R Z4780 u8 8) u56 56) u72 72),(R u6 Z691 6),(R u6 Z691 6)⟩,⟨(R (R Z1498 u77 77) u85 85),Z6588,(R (R Z1498 u77 77) u85 85),(R (R Z1498 u77 77) u85 85)⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z7340 u77 77),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,(R u128 Z3312 128)⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z5073,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1606,Z6783,Z1606,Z1606⟩,⟨(R u36 Z2663 36),(R Z7453 u104 104),(R u36 Z2663 36),(R u36 Z2663 36)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3696,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u82 Z934 82),Z5103,(R u82 Z934 82),(R u82 Z934 82)⟩,⟨(R u128 Z1651 128),Z6842,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R u101 Z2729 101),Z7477,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),(R (R Z3974 u8 8) u72 72),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38)⟩,⟨(R u21 Z1150 21),Z5962,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u37 Z1969 37),Z7119,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2937 121),(R Z7743 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z587 u44 44),Z4242,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u27 Z1363 27),(R Z6320 u104 104),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2350 u38 38),(R Z7249 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3193,Z7840,Z3193,Z3193⟩⟩,⟨⟨Z757,(R (R Z4815 u8 8) u72 72),Z757,Z757⟩,⟨Z1520,(R (R Z6630 u44 44) u108 108),Z1520,Z1520⟩,⟨(R Z2565 u18 18),(R Z7366 u77 77),(R Z2565 u18 18),(R Z2565 u18 18)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z995,Z5163,Z995,Z995⟩,⟨(R Z1760 u100 100),(R (R Z6863 u44 44) u108 108),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2794,(R (R Z7653 u44 44) u108 108),Z2794,Z2794⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4000 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1195 u85 85),Z6014,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2117,Z7140,Z2117,Z2117⟩,⟨(R u57 Z2956 57),(R Z7770 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z617 u108 108),Z4644,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1392 91),(R (R Z6505 u44 44) u108 108),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2379,(R Z7269 u104 104),Z2379,Z2379⟩,(R u128 Z3239 128)⟩,⟨⟨Z787,(R (R Z4847 u8 8) u72 72),Z787,Z787⟩,⟨Z1544,Z6738,Z1544,Z1544⟩,⟨(R u82 Z2587 82),(R Z7385 u77 77),(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3463⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3824,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1031 82),(R Z5404 u56 56),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u36 Z1825 36),(R (R Z7046 u44 44) u108 108),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2833,Z7675,Z2833,Z2833⟩⟩,⟨⟨Z492,(R (R (R Z4035 u8 8) u56 56) u72 72),Z492,Z492⟩,⟨Z1236,(R (R Z6144 u44 44) u108 108),Z1236,Z1236⟩,⟨Z2170,Z7159,Z2170,Z2170⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7789,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u6 Z676 6),(R (R Z4759 u8 8) u72 72),(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R u91 Z1427 91),Z6558,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2427,(R Z7301 u77 77),Z2427,Z2427⟩,(R u128 Z3299 128)⟩,⟨⟨Z819,(R (R (R Z4898 u8 8) u56 56) u72 72),Z819,Z819⟩,⟨(R u27 Z1571 27),(R Z6764 u77 77),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2644,Z7439,Z2644,Z2644⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3864,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1097 21),Z5587,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1892 101),Z7076,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u128 Z2890 128),(R (R Z7714 u44 44) u108 108),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u27 Z524 27),Z4160,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6254 u77 77),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2294 37),Z7193,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3136 121),(R Z7812 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z713,(R (R Z4784 u8 8) u72 72),Z713,Z713⟩,⟨Z1502,(R (R (R Z6601 u44 44) u104 104) u108 108),Z1502,Z1502⟩,⟨(R u128 Z2471 128),(R Z7347 u77 77),(R u128 Z2471 128),(R u128 Z2471 128)⟩,(R u128 Z3316 128)⟩,⟨⟨(R u82 Z914 82),Z5083,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R Z1628 u64 64),Z6788,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2677,Z7457,Z2677,Z2677⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3718,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z954 27),Z5116,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6848 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2740 101),(R (R Z7636 u44 44) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z317,(R (R Z3980 u8 8) u72 72),Z317,Z317⟩,⟨Z1157,Z5982,Z1157,Z1157⟩,⟨(R u37 Z1973 37),Z7126,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2942 121),(R (R Z7748 u44 44) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z592,Z4322,Z592,Z592⟩,⟨(R u91 Z1379 91),Z6328,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2355 u38 38),Z7253,(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u128 Z3197 128)⟩,⟨⟨Z768,(R (R Z4824 u8 8) u72 72),Z768,Z768⟩,⟨Z1529,(R (R Z6638 u44 44) u108 108),Z1529,Z1529⟩,⟨(R u82 Z2571 82),(R (R Z7371 u77 77) u104 104),(R u82 Z2571 82),(R u82 Z2571 82)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3784,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1014,Z5177,Z1014,Z1014⟩,⟨Z1765,(R (R Z6867 u44 44) u108 108),Z1765,Z1765⟩,⟨Z2800,(R (R (R Z7660 u44 44) u104 104) u108 108),Z2800,Z2800⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4007 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1199,(R Z6108 u77 77),Z1199,Z1199⟩,⟨Z2150,(R (R (R Z7145 u44 44) u104 104) u108 108),Z2150,Z2150⟩,⟨(R u121 Z2976 121),(R Z7774 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z630,Z4724,Z630,Z630⟩,⟨(R u27 Z1399 27),Z6510,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2385,(R (R Z7274 u44 44) u108 108),Z2385,Z2385⟩,(R u128 Z3247 128)⟩,⟨⟨(R Z798 u8 8),(R (R Z4869 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1548,Z6745,Z1548,Z1548⟩,⟨Z2613,(R Z7393 u77 77),Z2613,Z2613⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3835,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1035,(R Z5427 u56 56),Z1035,Z1035⟩,⟨(R u36 Z1834 36),(R Z7056 u77 77),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2841,(R (R Z7690 u44 44) u108 108),Z2841,Z2841⟩⟩,⟨⟨Z499,(R (R Z4042 u8 8) u72 72),Z499,Z499⟩,⟨(R Z1248 u72 72),Z6190,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2214,Z7165,Z2214,Z2214⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R (R Z7797 u44 44) u104 104) u108 108),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨Z681,(R (R Z4765 u8 8) u72 72),Z681,Z681⟩,⟨Z1446,(R Z6571 u104 104),Z1446,Z1446⟩,⟨(R Z2433 u103 103),(R Z7332 u77 77),(R Z2433 u103 103),(R Z2433 u103 103)⟩,(R u128 Z3304 128)⟩,⟨⟨Z826,(R Z4917 u56 56),Z826,Z826⟩,⟨(R u91 Z1585 91),(R (R Z6771 u77 77) u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2649,Z7444,Z2649,Z2649⟩,Z3577⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3874,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 Z1104 21),(R Z5648 u56 56),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1901 101),Z7080,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2898,Z7720,Z2898,Z2898⟩⟩,⟨⟨(R u91 Z546 91),(R Z4175 u56 56),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1328 u18 18),(R (R Z6264 u77 77) u104 104),(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨(R u101 Z2307 101),Z7198,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3155,(R (R Z7819 u44 44) u108 108),Z3155,Z3155⟩⟩,⟨⟨(R (R Z721 u70 70) u77 77),(R (R Z4796 u8 8) u72 72),(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨Z1506,(R Z6608 u104 104),Z1506,Z1506⟩,⟨(R u121 Z2516 121),(R Z7353 u77 77),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3326⟩,⟨⟨(R u82 Z921 82),Z5087,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R Z1632 u64 64),Z6820,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨Z2688,(R Z7462 u104 104),Z2688,Z2688⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3746,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z971 91),Z5129,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6853,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2771,Z7643,Z2771,Z2771⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z3988 u8 8) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u21 Z1164 21),Z5994,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u57 Z2067 57),Z7131,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2946,(R (R Z7752 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z603,Z4374,Z603,Z603⟩,⟨(R u91 Z1383 91),Z6458,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2367,(R (R Z7258 u44 44) u108 108),Z2367,Z2367⟩,Z3201⟩,⟨⟨(R Z773 u77 77),(R (R (R Z4834 u8 8) u56 56) u72 72),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1534,(R (R Z6645 u44 44) u108 108),Z1534,Z1534⟩,⟨Z2578,(R (R Z7375 u77 77) u104 104),Z2578,Z2578⟩,Z3437⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3810,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1021,Z5181,Z1021,Z1021⟩,⟨(R (R Z1812 u100 100) u103 103),Z6875,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2804,(R Z7664 u104 104),Z2804,Z2804⟩⟩,⟨⟨Z480,(R (R Z4020 u8 8) u72 72),Z480,Z480⟩,⟨Z1203,Z6128,Z1203,Z1203⟩,⟨Z2162,(R Z7149 u104 104),Z2162,Z2162⟩,⟨(R u121 Z2981 121),(R (R Z7779 u44 44) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z642 u5 5),(R (R (R Z4747 u8 8) u56 56) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1403 27),Z6534,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2398,Z7280,Z2398,Z2398⟩,Z3263⟩,⟨⟨Z804,(R (R (R Z4879 u8 8) u56 56) u72 72),Z804,Z804⟩,⟨Z1552,Z6753,Z1552,Z1552⟩,⟨Z2623,(R (R Z7427 u44 44) u108 108),Z2623,Z2623⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3841,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1051 21),Z5441,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u37 Z1879 37),(R (R (R Z7061 u44 44) u77 77) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2853 u103 103),Z7695,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z506,Z4051,Z506,Z506⟩,⟨(R Z1252 u72 72),(R (R Z6205 u44 44) u108 108),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2221 u108 108),(R Z7176 u77 77),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R Z3102 u108 108),(R (R (R Z7801 u44 44) u104 104) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u6 Z686 6),(R (R Z4770 u8 8) u72 72),(R u6 Z686 6),(R u6 Z686 6)⟩,⟨Z1477,(R (R Z6575 u44 44) u108 108),Z1477,Z1477⟩,⟨Z2439,(R (R (R Z7336 u44 44) u77 77) u108 108),Z2439,Z2439⟩,(R u128 Z3308 128)⟩,⟨⟨Z830,Z5061,Z830,Z830⟩,⟨(R u91 Z1592 91),(R Z6775 u77 77),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2656,Z7448,Z2656,Z2656⟩,Z3596⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3879,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R u6 Z1111 6),Z5677,(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R u101 Z1936 101),(R Z7110 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2916 57),(R (R Z7734 u44 44) u108 108),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4182,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u82 Z1344 82),(R (R (R Z6268 u44 44) u77 77) u108 108),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R Z2325 u77 77),(R (R Z7231 u44 44) u108 108),(R Z2325 u77 77),(R Z2325 u77 77)⟩,⟨Z3178,(R (R Z7824 u44 44) u108 108),Z3178,Z3178⟩⟩,⟨⟨Z726,(R (R Z4802 u8 8) u72 72),Z726,Z726⟩,⟨Z1510,(R Z6612 u104 104),Z1510,Z1510⟩,⟨Z2541,(R Z7357 u77 77),Z2541,Z2541⟩,Z3352⟩,⟨⟨(R u82 Z925 82),Z5091,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u128 Z1642 128),Z6830,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R Z2696 u100 100),(R Z7466 u104 104),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z931 82),Z5099,(R u82 Z931 82),(R u82 Z931 82)⟩,⟨(R u128 Z1648 128),Z6839,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R u37 Z2703 37),(R (R Z7472 u44 44) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3886,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u82 Z1139 82),(R Z5863 u56 56),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u37 Z1960 37),Z7115,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2933 121),Z7739,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z566,Z4210,Z566,Z566⟩,⟨(R u82 Z1351 82),Z6312,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2342,Z7244,Z2342,Z2342⟩,⟨(R u128 Z3187 128),Z7834,(R u128 Z3187 128),(R u128 Z3187 128)⟩⟩,⟨⟨Z744,(R (R Z4810 u8 8) u72 72),Z744,Z744⟩,⟨Z1517,(R Z6620 u104 104),Z1517,Z1517⟩,⟨Z2558,(R (R (R Z7363 u44 44) u77 77) u108 108),Z2558,Z2558⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3757,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z982 91),Z5141,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1737 u38 38),(R Z6859 u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2783,Z7648,Z2783,Z2783⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z3995 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1184,(R (R Z6002 u44 44) u108 108),Z1184,Z1184⟩,⟨(R u121 Z2106 121),(R Z7137 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2951 57),Z7764,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z614 u108 108),Z4480,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1389 91),(R (R Z6467 u44 44) u108 108),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2376,(R Z7266 u104 104),Z2376,Z2376⟩,Z3211⟩,⟨⟨Z780,(R (R Z4843 u8 8) u72 72),Z780,Z780⟩,⟨Z1540,Z6690,Z1540,Z1540⟩,⟨Z2584,(R (R (R Z7381 u44 44) u77 77) u108 108),Z2584,Z2584⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3817,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z1028 82),Z5199,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u36 Z1821 36),Z7043,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2828 u56 56),(R (R Z7670 u44 44) u108 108),(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨Z488,(R (R Z4028 u8 8) u72 72),Z488,Z488⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z6141 u44 44) u108 108),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2167 u108 108),(R (R Z7155 u44 44) u108 108),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7785,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u6 Z673 6),(R (R Z4755 u8 8) u72 72),(R u6 Z673 6),(R u6 Z673 6)⟩,⟨(R u91 Z1424 91),(R (R Z6543 u44 44) u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2415,(R Z7298 u77 77),Z2415,Z2415⟩,(R u128 Z3295 128)⟩,⟨⟨Z813,(R (R (R Z4890 u8 8) u56 56) u72 72),Z813,Z813⟩,⟨(R u27 Z1560 27),Z6758,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2639,Z7435,Z2639,Z2639⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3861,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z5495 u56 56),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7073,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2886,(R (R (R Z7705 u44 44) u104 104) u108 108),Z2886,Z2886⟩⟩,⟨⟨Z511,Z4144,Z511,Z511⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6246 u77 77),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2287 37),(R (R (R Z7181 u44 44) u77 77) u108 108),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z3118 57),(R Z7808 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z694,(R (R Z4781 u8 8) u72 72),Z694,Z694⟩,⟨(R (R Z1499 u77 77) u85 85),Z6590,(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,⟨(R (R Z2460 u44 44) u64 64),(R Z7343 u77 77),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,(R u128 Z3313 128)⟩,⟨⟨(R u82 Z910 82),Z5076,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1608,Z6784,Z1608,Z1608⟩,⟨(R u36 Z2667 36),(R (R Z7454 u44 44) u108 108),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3708,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u82 Z935 82),Z5109,(R u82 Z935 82),(R u82 Z935 82)⟩,⟨(R u128 Z1652 128),Z6843,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R u101 Z2732 101),Z7480,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R Z3976 u8 8) u72 72),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨(R u21 Z1151 21),(R Z5966 u77 77),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1970 37),(R (R Z7121 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2938 121),(R Z7744 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z588 u44 44),Z4246,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1365 27),(R (R Z6321 u44 44) u108 108),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2351 u38 38),(R (R Z7250 u44 44) u108 108),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3194,Z7844,Z3194,Z3194⟩⟩,⟨⟨Z758,(R (R Z4819 u8 8) u72 72),Z758,Z758⟩,⟨Z1525,(R (R Z6633 u44 44) u108 108),Z1525,Z1525⟩,⟨(R Z2567 u18 18),(R Z7367 u77 77),(R Z2567 u18 18),(R Z2567 u18 18)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3764,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1008,Z5165,Z1008,Z1008⟩,⟨(R Z1761 u100 100),(R (R Z6864 u44 44) u108 108),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2795,Z7654,Z2795,Z2795⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4002 u8 8) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1196 u85 85),Z6016,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2135,Z7141,Z2135,Z2135⟩,⟨(R u121 Z2973 121),(R Z7771 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z621,Z4668,Z621,Z621⟩,⟨(R u91 Z1393 91),(R (R Z6506 u44 44) u108 108),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2380,(R Z7270 u104 104),Z2380,Z2380⟩,(R u128 Z3240 128)⟩,⟨⟨Z789,(R (R Z4848 u8 8) u72 72),Z789,Z789⟩,⟨Z1545,(R Z6740 u104 104),Z1545,Z1545⟩,⟨Z2588,(R Z7386 u77 77),Z2588,Z2588⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3825,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1032,(R Z5408 u56 56),Z1032,Z1032⟩,⟨(R u36 Z1828 36),Z7049,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2836,Z7678,Z2836,Z2836⟩⟩,⟨⟨Z495,(R (R (R Z4036 u8 8) u56 56) u72 72),Z495,Z495⟩,⟨Z1238,Z6154,Z1238,Z1238⟩,⟨(R Z2193 u44 44),Z7160,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7791,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z678,(R (R Z4761 u8 8) u72 72),Z678,Z678⟩,⟨(R u91 Z1428 91),Z6562,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2429 u103 103),(R Z7303 u77 77),(R Z2429 u103 103),(R Z2429 u103 103)⟩,(R u128 Z3301 128)⟩,⟨⟨Z822,Z4906,Z822,Z822⟩,⟨(R u27 Z1572 27),(R Z6768 u77 77),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2645,Z7440,Z2645,Z2645⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 (R u6 Z1098 6) 21),(R Z5594 u56 56),(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨(R u101 Z1893 101),Z7077,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2892,(R (R Z7715 u44 44) u108 108),Z2892,Z2892⟩⟩,⟨⟨(R u27 Z531 27),Z4164,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6256 u77 77),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2296 37),(R Z7194 u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3137 121),(R Z7813 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z716,(R (R Z4787 u8 8) u72 72),Z716,Z716⟩,⟨Z1503,(R (R (R Z6602 u44 44) u104 104) u108 108),Z1503,Z1503⟩,⟨(R u128 Z2477 128),(R Z7349 u77 77),(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3317⟩,⟨⟨(R u82 Z916 82),(R Z5084 u56 56),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R Z1629 u64 64),Z6789,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2678,Z7458,Z2678,Z2678⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3739,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z964 91),Z5124,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6849 u44 44) u108 108),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2748 u85 85),Z7637,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z319,(R (R Z3982 u8 8) u72 72),Z319,Z319⟩,⟨Z1158,Z5986,Z1158,Z1158⟩,⟨(R u37 Z1974 37),Z7128,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2943 121),(R (R Z7749 u44 44) u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z593,(R Z4354 u56 56),Z593,Z593⟩,⟨(R u91 Z1380 91),Z6334,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2356,Z7254,Z2356,Z2356⟩,(R u128 Z3198 128)⟩,⟨⟨Z770,(R (R Z4825 u8 8) u72 72),Z770,Z770⟩,⟨Z1531,(R (R Z6639 u44 44) u108 108),Z1531,Z1531⟩,⟨Z2573,(R (R Z7372 u77 77) u104 104),Z2573,Z2573⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3786,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u82 Z1016 82),Z5178,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u36 Z1773 36),Z6869,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2801,(R Z7661 u104 104),Z2801,Z2801⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4008 u8 8) u72 72),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R Z1200 u85 85),Z6110,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2152,(R Z7146 u104 104),Z2152,Z2152⟩,⟨(R u121 Z2978 121),(R (R Z7776 u44 44) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z631,(R (R Z4733 u8 8) u72 72),Z631,Z631⟩,⟨(R u27 Z1400 27),Z6512,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2388,(R (R Z7275 u44 44) u108 108),Z2388,Z2388⟩,Z3251⟩,⟨⟨(R Z799 u8 8),(R (R (R Z4872 u8 8) u56 56) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1549,Z6746,Z1549,Z1549⟩,⟨Z2616,(R Z7395 u77 77),Z2616,Z2616⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3837,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1040,Z5431,Z1040,Z1040⟩,⟨(R u36 Z1837 36),(R Z7058 u77 77),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2845,Z7691,Z2845,Z2845⟩⟩,⟨⟨Z500,(R (R Z4044 u8 8) u72 72),Z500,Z500⟩,⟨Z1249,Z6194,Z1249,Z1249⟩,⟨(R Z2217 u108 108),Z7168,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z3076 u44 44),(R (R (R Z7798 u44 44) u104 104) u108 108),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u6 Z682 6),(R (R Z4766 u8 8) u72 72),(R u6 Z682 6),(R u6 Z682 6)⟩,⟨Z1447,(R Z6572 u104 104),Z1447,Z1447⟩,⟨(R Z2434 u103 103),(R Z7333 u77 77),(R Z2434 u103 103),(R Z2434 u103 103)⟩,(R u128 Z3305 128)⟩,⟨⟨(R Z827 u72 72),Z4960,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1586 91),(R (R (R Z6772 u44 44) u77 77) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u36 Z2650 36),(R Z7445 u104 104),(R u36 Z2650 36),(R u36 Z2650 36)⟩,Z3589⟩⟩,⟨⟨⟨Z175,Z3875,Z175,Z175⟩,⟨(R u21 (R u6 Z1105 6) 21),(R Z5659 u56 56),(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨(R u101 Z1902 101),Z7107,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u128 Z2900 128),Z7721,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4176 u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1329 u18 18),(R (R (R Z6265 u44 44) u77 77) u108 108),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u101 Z2310 101),Z7228,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3158,(R (R Z7820 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨(R (R Z722 u70 70) u77 77),(R (R Z4799 u8 8) u72 72),(R (R Z722 u70 70) u77 77),(R (R Z722 u70 70) u77 77)⟩,⟨Z1507,(R Z6609 u104 104),Z1507,Z1507⟩,⟨(R u121 Z2525 121),(R (R Z7354 u77 77) u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3337⟩,⟨⟨(R u82 Z922 82),Z5088,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1634,(R Z6821 u104 104),Z1634,Z1634⟩,⟨Z2691,(R Z7463 u104 104),Z2691,Z2691⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3747,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z973 91),Z5131,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6854,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z7644 u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z3990 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1180,Z5995,Z1180,Z1180⟩,⟨(R u121 Z2093 121),Z7132,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2947 57),Z7755,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z605,(R Z4406 u56 56),Z605,Z605⟩,⟨(R u91 Z1384 91),(R Z6462 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2368,Z7261,Z2368,Z2368⟩,Z3202⟩,⟨⟨(R Z774 u77 77),(R (R Z4836 u8 8) u72 72),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1536,(R (R Z6646 u44 44) u108 108),Z1536,Z1536⟩,⟨Z2579,(R (R (R Z7377 u44 44) u77 77) u108 108),Z2579,Z2579⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3811,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1022,(R Z5183 u56 56),Z1022,Z1022⟩,⟨(R (R Z1813 u100 100) u103 103),Z6876,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2805,(R Z7665 u104 104),Z2805,Z2805⟩⟩,⟨⟨Z481,(R (R Z4022 u8 8) u72 72),Z481,Z481⟩,⟨Z1206,Z6130,Z1206,Z1206⟩,⟨Z2163,(R Z7150 u104 104),Z2163,Z2163⟩,⟨(R u121 Z2982 121),(R (R Z7780 u44 44) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z4751 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1404 27),Z6536,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2401,Z7285,Z2401,Z2401⟩,(R u128 Z3291 128)⟩,⟨⟨Z806,(R (R Z4882 u8 8) u72 72),Z806,Z806⟩,⟨Z1553,Z6754,Z1553,Z1553⟩,⟨Z2626,Z7428,Z2626,Z2626⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1053 21),Z5443,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u37 Z1880 37),(R Z7064 u77 77),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2855 u103 103),(R (R Z7698 u44 44) u108 108),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z507,Z4124,Z507,Z507⟩,⟨(R Z1253 u72 72),(R (R Z6206 u44 44) u108 108),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2222,(R Z7177 u77 77),Z2222,Z2222⟩,⟨(R u57 Z3106 57),(R Z7803 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z687,(R (R Z4772 u8 8) u72 72),Z687,Z687⟩,⟨(R (R Z1494 u77 77) u85 85),(R (R Z6576 u44 44) u108 108),(R (R Z1494 u77 77) u85 85),(R (R Z1494 u77 77) u85 85)⟩,⟨Z2444,(R Z7337 u77 77),Z2444,Z2444⟩,(R u128 Z3309 128)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5065,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1596 91),(R Z6776 u77 77),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u36 Z2657 36),Z7449,(R u36 Z2657 36),(R u36 Z2657 36)⟩,Z3602⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3880,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u6 Z1115 6),(R Z5703 u56 56),(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u101 Z1937 101),(R (R Z7111 u44 44) u108 108),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2929 57),Z7735,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4184,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1345,(R Z6272 u77 77),Z1345,Z1345⟩,⟨Z2329,Z7235,Z2329,Z2329⟩,⟨(R Z3180 u64 64),(R (R Z7825 u44 44) u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z728,(R (R Z4804 u8 8) u72 72),Z728,Z728⟩,⟨Z1511,(R Z6614 u104 104),Z1511,Z1511⟩,⟨Z2542,(R Z7358 u77 77),Z2542,Z2542⟩,Z3353⟩,⟨⟨(R u82 Z926 82),Z5093,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1643,(R (R Z6832 u44 44) u108 108),Z1643,Z1643⟩,⟨(R Z2697 u100 100),(R (R Z7468 u44 44) u108 108),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3692,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z932 82),Z5100,(R u82 Z932 82),(R u82 Z932 82)⟩,⟨Z1649,(R Z6840 u104 104),Z1649,Z1649⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7475,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u6 Z264 6),(R (R Z3895 u8 8) u72 72),(R u6 Z264 6),(R u6 Z264 6)⟩,⟨(R (R Z1145 u70 70) u85 85),(R (R Z5927 u44 44) u108 108),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u37 Z1961 37),Z7116,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2934 121),(R (R (R Z7741 u44 44) u104 104) u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z576,Z4226,Z576,Z576⟩,⟨(R u82 Z1353 82),Z6314,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2345,Z7245,Z2345,Z2345⟩,⟨(R u128 Z3188 128),Z7835,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨Z749,(R (R Z4813 u8 8) u72 72),Z749,Z749⟩,⟨Z1518,(R Z6621 u104 104),Z1518,Z1518⟩,⟨(R Z2563 u18 18),(R Z7364 u77 77),(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3760,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z985,Z5146,Z985,Z985⟩,⟨Z1755,(R Z6860 u104 104),Z1755,Z1755⟩,⟨Z2791,Z7650,Z2791,Z2791⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z3996 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1193,(R (R Z6004 u44 44) u108 108),Z1193,Z1193⟩,⟨(R u121 Z2109 121),(R (R Z7138 u44 44) u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2952 57),Z7766,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z615 u108 108),Z4506,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1390 91),(R (R Z6468 u44 44) u108 108),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2377,(R Z7267 u104 104),Z2377,Z2377⟩,(R Z3233 u64 64)⟩,⟨⟨Z783,(R (R (R Z4845 u8 8) u56 56) u72 72),Z783,Z783⟩,⟨Z1541,Z6733,Z1541,Z1541⟩,⟨(R u82 Z2585 82),(R Z7383 u77 77),(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3449⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3820,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1029 82),Z5282,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u36 Z1822 36),Z7044,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2829 u56 56),(R (R Z7671 u44 44) u108 108),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z489,(R (R Z4032 u8 8) u72 72),Z489,Z489⟩,⟨Z1229,(R (R Z6142 u44 44) u108 108),Z1229,Z1229⟩,⟨Z2168,(R (R Z7156 u44 44) u108 108),Z2168,Z2168⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7787,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z674,(R (R Z4756 u8 8) u72 72),Z674,Z674⟩,⟨(R u91 Z1425 91),Z6550,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2418,(R (R Z7299 u77 77) u104 104),Z2418,Z2418⟩,(R u128 Z3297 128)⟩,⟨⟨Z815,(R (R Z4893 u8 8) u72 72),Z815,Z815⟩,⟨(R u27 Z1565 27),Z6761,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2641,(R (R Z7437 u44 44) u108 108),Z2641,Z2641⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3862,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z5499 u56 56),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1890 101),(R Z7074 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u128 Z2887 128),(R (R Z7712 u44 44) u108 108),(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩,⟨⟨(R u27 Z518 27),Z4146,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6250 u77 77),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2290 37),(R Z7182 u77 77),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z3124 57),(R Z7809 u104 104),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z709,(R (R Z4782 u8 8) u72 72),Z709,Z709⟩,⟨Z1500,Z6592,Z1500,Z1500⟩,⟨(R u128 Z2464 128),(R Z7344 u77 77),(R u128 Z2464 128),(R u128 Z2464 128)⟩,(R u128 Z3314 128)⟩,⟨⟨(R u82 Z911 82),Z5081,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1617,(R (R Z6786 u44 44) u108 108),Z1617,Z1617⟩,⟨Z2674,Z7455,Z2674,Z2674⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3713,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u27 Z941 27),Z5113,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1653,Z6845,Z1653,Z1653⟩,⟨(R u101 Z2734 101),Z7481,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R u6 (R Z272 u5 5) 6) u38 38),(R (R Z3978 u8 8) u72 72),(R (R u6 (R Z272 u5 5) 6) u38 38),(R (R u6 (R Z272 u5 5) 6) u38 38)⟩,⟨(R u21 Z1152 21),Z5970,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1971 37),Z7122,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2939 121),(R Z7745 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4248,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1377 27),(R (R Z6322 u44 44) u108 108),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2353 u38 38),Z7251,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u128 Z3195 128),Z7846,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z759,(R (R (R Z4822 u8 8) u56 56) u72 72),Z759,Z759⟩,⟨Z1526,(R (R Z6636 u44 44) u108 108),Z1526,Z1526⟩,⟨Z2568,(R Z7368 u77 77),Z2568,Z2568⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3776,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1011 u18 18),Z5171,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R Z1762 u100 100),(R (R Z6865 u44 44) u108 108),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2796,Z7655,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4004 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1197 u85 85),Z6018,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2140 u44 44),Z7142,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2974 121),(R Z7772 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z622,Z4688,Z622,Z622⟩,⟨(R u27 Z1395 27),(R (R Z6507 u44 44) u108 108),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2381,(R (R Z7272 u44 44) u108 108),Z2381,Z2381⟩,(R u128 Z3245 128)⟩,⟨⟨Z793,(R (R (R Z4855 u8 8) u56 56) u72 72),Z793,Z793⟩,⟨Z1546,(R (R Z6741 u44 44) u108 108),Z1546,Z1546⟩,⟨Z2594,(R Z7390 u77 77),Z2594,Z2594⟩,Z3472⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3830,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1033,(R Z5412 u56 56),Z1033,Z1033⟩,⟨(R u36 Z1830 36),Z7050,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2837,Z7679,Z2837,Z2837⟩⟩,⟨⟨Z497,(R (R Z4038 u8 8) u72 72),Z497,Z497⟩,⟨Z1242,Z6162,Z1242,Z1242⟩,⟨Z2207,Z7161,Z2207,Z2207⟩,⟨Z3052,Z7792,Z3052,Z3052⟩⟩,⟨⟨(R u6 Z679 6),(R (R Z4762 u8 8) u72 72),(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u91 Z1429 91),(R Z6569 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2430 u103 103),(R Z7304 u77 77),(R Z2430 u103 103),(R Z2430 u103 103)⟩,(R u128 Z3302 128)⟩,⟨⟨(R Z824 u72 72),Z4912,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1580 91),(R Z6769 u77 77),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2646,Z7441,Z2646,Z2646⟩,Z3572⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨(R u21 Z1099 21),Z5596,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1898 101),Z7078,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u128 Z2894 128),(R (R Z7716 u44 44) u108 108),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u91 Z541 91),Z4168,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6258 u77 77),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2299,(R (R Z7195 u44 44) u108 108),Z2299,Z2299⟩,⟨(R u121 Z3138 121),(R Z7815 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R (R Z718 u70 70) u77 77),(R (R Z4794 u8 8) u72 72),(R (R Z718 u70 70) u77 77),(R (R Z718 u70 70) u77 77)⟩,⟨Z1504,(R (R (R Z6603 u44 44) u104 104) u108 108),Z1504,Z1504⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z7350 u77 77),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3321⟩,⟨⟨(R u82 Z918 82),Z5085,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R Z1630 u64 64),Z6790,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2680,Z7459,Z2680,Z2680⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3742,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z967 91),Z5125,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6850,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2753,Z7638,Z2753,Z2753⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z3984 u8 8) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u21 Z1160 21),Z5990,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u36 Z2016 36),(R Z7129 u104 104),(R u36 Z2016 36),(R u36 Z2016 36)⟩,⟨(R u121 Z2944 121),(R (R Z7750 u44 44) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z596,(R Z4355 u56 56),Z596,Z596⟩,⟨(R u91 Z1381 91),Z6340,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2362,Z7255,Z2362,Z2362⟩,(R u128 Z3199 128)⟩,⟨⟨(R Z771 u77 77),(R (R Z4826 u8 8) u72 72),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1532,(R (R Z6640 u44 44) u108 108),Z1532,Z1532⟩,⟨(R u82 Z2574 82),(R (R Z7373 u77 77) u104 104),(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3787,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u82 Z1018 82),(R Z5179 u56 56),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1791,Z6871,Z1791,Z1791⟩,⟨Z2802,(R Z7662 u104 104),Z2802,Z2802⟩⟩,⟨⟨Z459,(R (R Z4014 u8 8) u72 72),Z459,Z459⟩,⟨Z1201,Z6122,Z1201,Z1201⟩,⟨Z2160,(R Z7147 u104 104),Z2160,Z2160⟩,⟨(R u121 Z2979 121),(R (R Z7777 u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4736 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1401 27),Z6520,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2389,(R (R Z7276 u44 44) u108 108),Z2389,Z2389⟩,Z3252⟩,⟨⟨(R Z801 u8 8),(R (R Z4874 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1550,Z6749,Z1550,Z1550⟩,⟨Z2618,Z7423,Z2618,Z2618⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3839,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1044 21),Z5432,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R u36 Z1839 36) u44 44),(R Z7059 u77 77),(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨Z2847,Z7693,Z2847,Z2847⟩⟩,⟨⟨Z501,(R (R Z4046 u8 8) u72 72),Z501,Z501⟩,⟨(R Z1250 u72 72),Z6198,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2219 u108 108),Z7170,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u128 Z3089 128),(R (R (R Z7799 u44 44) u104 104) u108 108),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z684,(R (R Z4767 u8 8) u72 72),Z684,Z684⟩,⟨(R u21 Z1455 21),(R (R Z6573 u44 44) u108 108),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2435,(R Z7334 u77 77),Z2435,Z2435⟩,(R u128 Z3306 128)⟩,⟨⟨(R Z828 u72 72),(R Z4962 u56 56),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1590 91),(R Z6773 u77 77),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2651,(R (R Z7446 u44 44) u108 108),Z2651,Z2651⟩,Z3591⟩⟩,⟨⟨⟨Z181,Z3876,Z181,Z181⟩,⟨(R u6 Z1109 6),Z5674,(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R u101 Z1903 101),Z7108,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u128 Z2903 128),Z7727,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u91 Z550 91),Z4178,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1330,(R (R (R Z6266 u44 44) u77 77) u108 108),Z1330,Z1330⟩,⟨(R u101 Z2313 101),Z7229,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3166,(R (R Z7821 u44 44) u108 108),Z3166,Z3166⟩⟩,⟨⟨(R Z723 u70 70),(R (R Z4800 u8 8) u72 72),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1508,(R Z6610 u104 104),Z1508,Z1508⟩,⟨(R u121 Z2529 121),(R (R (R Z7355 u44 44) u77 77) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3339⟩,⟨⟨(R u82 Z923 82),Z5089,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1640,(R (R Z6822 u44 44) u108 108),Z1640,Z1640⟩,⟨(R Z2694 u100 100),(R Z7464 u104 104),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3749,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z977 91),Z5132,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R Z6856 u44 44) u104 104) u108 108),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7645 u44 44) u108 108),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R Z326 u5 5),(R (R Z3991 u8 8) u72 72),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1181,(R Z5997 u104 104),Z1181,Z1181⟩,⟨(R u121 Z2096 121),Z7133,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2948 57),Z7759,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z608,Z4416,Z608,Z608⟩,⟨(R u91 Z1385 91),(R Z6464 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2370,Z7262,Z2370,Z2370⟩,Z3203⟩,⟨⟨Z775,(R (R Z4838 u8 8) u72 72),Z775,Z775⟩,⟨Z1537,(R (R Z6648 u44 44) u108 108),Z1537,Z1537⟩,⟨(R u82 Z2580 82),(R (R (R Z7378 u44 44) u77 77) u108 108),(R u82 Z2580 82),(R u82 Z2580 82)⟩,Z3441⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3813,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1025,Z5184,Z1025,Z1025⟩,⟨(R (R Z1814 u100 100) u103 103),Z6879,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2806,(R (R Z7667 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨Z482,(R (R Z4023 u8 8) u72 72),Z482,Z482⟩,⟨Z1212,Z6136,Z1212,Z1212⟩,⟨(R Z2164 u108 108),(R (R Z7152 u44 44) u108 108),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7782,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z4752 u8 8) u72 72),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1421 91),(R Z6538 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2404,Z7287,Z2404,Z2404⟩,(R u128 Z3292 128)⟩,⟨⟨Z807,(R (R (R Z4885 u8 8) u56 56) u72 72),Z807,Z807⟩,⟨(R u27 Z1554 27),Z6755,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2627,Z7429,Z2627,Z2627⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3858,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5452,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1882 37),Z7070,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2856 u103 103),Z7699,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z508,Z4130,Z508,Z508⟩,⟨Z1254,(R (R Z6207 u44 44) u108 108),Z1254,Z1254⟩,⟨Z2276,(R Z7178 u77 77),Z2276,Z2276⟩,⟨(R u57 Z3110 57),(R Z7804 u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u6 Z688 6),(R (R Z4776 u8 8) u72 72),(R u6 Z688 6),(R u6 Z688 6)⟩,⟨(R Z1495 u85 85),Z6578,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2450,(R Z7338 u77 77),Z2450,Z2450⟩,(R u128 Z3310 128)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5066,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1597 91),(R Z6777 u77 77),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u36 Z2661 36),Z7450,(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3603⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3881,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u82 Z1132 82),(R Z5748 u56 56),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u101 Z1939 101),Z7112,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2930 121),Z7736,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4188,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u82 Z1347 82),Z6304,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2332,Z7238,Z2332,Z2332⟩,⟨(R Z3181 u64 64),(R (R Z7827 u44 44) u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z733,(R (R Z4806 u8 8) u72 72),Z733,Z733⟩,⟨Z1512,(R Z6617 u104 104),Z1512,Z1512⟩,⟨Z2547,(R Z7359 u77 77),Z2547,Z2547⟩,Z3372⟩,⟨⟨(R u82 Z927 82),Z5095,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u128 Z1645 128),Z6833,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R Z2698 u100 100),(R (R Z7469 u44 44) u108 108),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3694,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 Z933 82),Z5101,(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R u128 Z1650 128),(R (R Z6841 u44 44) u108 108),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7476,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z3903,(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨Z1148,Z5958,Z1148,Z1148⟩,⟨(R u37 Z1962 37),Z7118,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2935 121),(R Z7742 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z577,(R Z4238 u56 56),Z577,Z577⟩,⟨Z1356,(R Z6318 u104 104),Z1356,Z1356⟩,⟨Z2348,Z7248,Z2348,Z2348⟩,⟨Z3192,Z7837,Z3192,Z3192⟩⟩,⟨⟨Z755,(R (R Z4814 u8 8) u72 72),Z755,Z755⟩,⟨Z1519,(R Z6623 u104 104),Z1519,Z1519⟩,⟨(R Z2564 u18 18),(R Z7365 u77 77),(R Z2564 u18 18),(R Z2564 u18 18)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3762,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z989,Z5159,Z989,Z989⟩,⟨(R Z1759 u100 100),(R Z6861 u104 104),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2792,(R Z7652 u104 104),Z2792,Z2792⟩⟩,⟨⟨Z406,(R (R Z3998 u8 8) u72 72),Z406,Z406⟩,⟨Z1194,Z6006,Z1194,Z1194⟩,⟨Z2112,Z7139,Z2112,Z2112⟩,⟨(R u57 Z2953 57),(R (R (R Z7769 u44 44) u104 104) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z616 u108 108),Z4508,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1391 91),Z6478,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2378,(R Z7268 u104 104),Z2378,Z2378⟩,(R Z3234 u64 64)⟩,⟨⟨Z784,(R (R Z4846 u8 8) u72 72),Z784,Z784⟩,⟨Z1543,Z6737,Z1543,Z1543⟩,⟨(R u82 Z2586 82),(R Z7384 u77 77),(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 Z1030 82),Z5354,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u36 Z1824 36),(R Z7045 u104 104),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2830 u56 56),Z7673,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z491,(R (R (R Z4034 u8 8) u56 56) u72 72),Z491,Z491⟩,⟨Z1234,(R (R Z6143 u44 44) u108 108),Z1234,Z1234⟩,⟨(R Z2169 u108 108),Z7158,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7788,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z675,(R (R Z4757 u8 8) u72 72),Z675,Z675⟩,⟨(R u91 Z1426 91),Z6554,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2421,(R (R (R Z7300 u44 44) u77 77) u108 108),Z2421,Z2421⟩,(R u128 Z3298 128)⟩,⟨⟨Z816,(R (R (R Z4894 u8 8) u56 56) u72 72),Z816,Z816⟩,⟨(R u27 Z1566 27),Z6762,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2642,Z7438,Z2642,Z2642⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3863,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1095,(R Z5503 u56 56),Z1095,Z1095⟩,⟨(R u101 Z1891 101),(R (R Z7075 u44 44) u108 108),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2889,(R (R Z7713 u44 44) u108 108),Z2889,Z2889⟩⟩,⟨⟨(R u27 Z522 27),Z4156,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6252 u77 77),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2291 37),Z7192,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3132 121),(R Z7810 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z710,(R (R Z4783 u8 8) u72 72),Z710,Z710⟩,⟨Z1501,Z6596,Z1501,Z1501⟩,⟨Z2465,(R (R (R Z7346 u44 44) u77 77) u108 108),Z2465,Z2465⟩,(R u128 Z3315 128)⟩,⟨⟨(R u82 Z913 82),Z5082,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1620,Z6787,Z1620,Z1620⟩,⟨Z2675,Z7456,Z2675,Z2675⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3716,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z945 27),Z5115,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6846,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z2738 101),Z7486,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z300,(R (R Z3979 u8 8) u72 72),Z300,Z300⟩,⟨Z1155,Z5972,Z1155,Z1155⟩,⟨(R u37 Z1972 37),Z7124,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2940 121),(R Z7746 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z591 u44 44),Z4314,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u91 Z1378 91),(R (R Z6324 u44 44) u108 108),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2354 u38 38),Z7252,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u128 Z3196 128),Z7849,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z760,(R (R Z4823 u8 8) u72 72),Z760,Z760⟩,⟨Z1527,(R (R Z6637 u44 44) u108 108),Z1527,Z1527⟩,⟨Z2570,(R (R (R (R Z7370 u44 44) u77 77) u104 104) u108 108),Z2570,Z2570⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3780,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1013 u18 18),Z5176,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨Z1763,(R (R Z6866 u44 44) u108 108),Z1763,Z1763⟩,⟨Z2799,Z7656,Z2799,Z2799⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4006 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1198 u85 85),Z6022,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2148,Z7143,Z2148,Z2148⟩,⟨(R u121 Z2975 121),(R Z7773 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z628,Z4704,Z628,Z628⟩,⟨(R u27 Z1398 27),(R (R Z6508 u44 44) u108 108),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2382,(R (R Z7273 u44 44) u108 108),Z2382,Z2382⟩,(R u128 Z3246 128)⟩,⟨⟨Z796,(R (R Z4857 u8 8) u72 72),Z796,Z796⟩,⟨Z1547,Z6742,Z1547,Z1547⟩,⟨Z2600,(R Z7392 u77 77),Z2600,Z2600⟩,Z3508⟩⟩,⟨⟨⟨Z88,Z3833,Z88,Z88⟩,⟨Z1034,Z5426,Z1034,Z1034⟩,⟨(R u36 Z1831 36),Z7051,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2839,Z7688,Z2839,Z2839⟩⟩,⟨⟨Z498,(R (R Z4040 u8 8) u72 72),Z498,Z498⟩,⟨Z1245,(R Z6170 u77 77),Z1245,Z1245⟩,⟨Z2211,Z7164,Z2211,Z2211⟩,⟨(R (R Z3073 u44 44) u64 64),Z7794,(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R u6 Z680 6),(R (R (R Z4764 u8 8) u56 56) u72 72),(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u91 Z1430 91),(R Z6570 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2432 u103 103),(R Z7305 u77 77),(R Z2432 u103 103),(R Z2432 u103 103)⟩,(R u128 Z3303 128)⟩,⟨⟨(R Z825 u72 72),Z4914,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1584 91),(R Z6770 u77 77),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2647,Z7442,Z2647,Z2647⟩,Z3575⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3873,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u21 (R u6 Z1103 6) 21),(R Z5604 u56 56),(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨(R u101 Z1899 101),Z7079,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u128 Z2896 128),Z7719,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4174 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1307,(R (R Z6262 u77 77) u104 104),Z1307,Z1307⟩,⟨(R u101 Z2304 101),Z7196,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3144 121),(R (R Z7818 u44 44) u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R (R Z719 u70 70) u77 77),(R (R (R Z4795 u8 8) u56 56) u72 72),(R (R Z719 u70 70) u77 77),(R (R Z719 u70 70) u77 77)⟩,⟨Z1505,(R (R (R Z6604 u44 44) u104 104) u108 108),Z1505,Z1505⟩,⟨(R u57 Z2490 57),(R Z7351 u77 77),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3322⟩,⟨⟨(R u82 Z920 82),Z5086,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R Z1631 u64 64),Z6791,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2686,(R (R (R Z7461 u44 44) u104 104) u108 108),Z2686,Z2686⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3743,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z970 91),Z5127,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6851,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2762,Z7640,Z2762,Z2762⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z3986 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u21 Z1161 21),Z5993,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z7130 u44 44) u108 108),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2945 121),(R (R Z7751 u44 44) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z602,Z4362,Z602,Z602⟩,⟨(R u91 Z1382 91),Z6454,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2366,(R Z7257 u104 104),Z2366,Z2366⟩,(R u128 Z3200 128)⟩,⟨⟨(R Z772 u77 77),(R (R Z4827 u8 8) u72 72),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1533,(R (R Z6642 u44 44) u108 108),Z1533,Z1533⟩,⟨(R u82 Z2577 82),(R (R Z7374 u77 77) u104 104),(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3417⟩⟩,⟨⟨⟨Z35,Z3789,Z35,Z35⟩,⟨(R u82 Z1019 82),Z5180,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1811,Z6874,Z1811,Z1811⟩,⟨Z2803,(R Z7663 u104 104),Z2803,Z2803⟩⟩,⟨⟨Z475,(R (R Z4016 u8 8) u72 72),Z475,Z475⟩,⟨Z1202,Z6124,Z1202,Z1202⟩,⟨Z2161,(R Z7148 u104 104),Z2161,Z2161⟩,⟨(R u121 Z2980 121),(R (R Z7778 u44 44) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z4744 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1402 27),Z6526,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2392,Z7279,Z2392,Z2392⟩,Z3257⟩,⟨⟨(R Z803 u8 8),(R (R Z4876 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1551,Z6752,Z1551,Z1551⟩,⟨Z2621,Z7424,Z2621,Z2621⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3840,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 Z1046 21),(R Z5439 u56 56),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R u36 Z1842 36) u44 44),(R (R Z7060 u77 77) u104 104),(R (R u36 Z1842 36) u44 44),(R (R u36 Z1842 36) u44 44)⟩,⟨Z2850,Z7694,Z2850,Z2850⟩⟩,⟨⟨Z504,(R (R Z4048 u8 8) u72 72),Z504,Z504⟩,⟨(R Z1251 u72 72),Z6200,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2220 u108 108),(R Z7173 u77 77),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u128 Z3096 128),(R (R (R Z7800 u44 44) u104 104) u108 108),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u6 Z685 6),(R (R Z4768 u8 8) u72 72),(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1470,(R (R Z6574 u44 44) u108 108),Z1470,Z1470⟩,⟨Z2437,(R (R Z7335 u77 77) u104 104),Z2437,Z2437⟩,(R u128 Z3307 128)⟩,⟨⟨(R Z829 u72 72),Z5058,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1591 91),(R Z6774 u77 77),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u36 Z2655 36),Z7447,(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3595⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3877,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1110,Z5675,Z1110,Z1110⟩,⟨(R (R u101 Z1904 101) u103 103),Z7109,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R Z2908 u104 104),(R Z7733 u104 104),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u91 Z554 91),Z4180,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1331 u18 18),(R (R (R Z6267 u44 44) u77 77) u108 108),(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u101 Z2316 101),(R Z7230 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3175,(R (R Z7823 u44 44) u108 108),Z3175,Z3175⟩⟩,⟨⟨Z724,(R (R Z4801 u8 8) u72 72),Z724,Z724⟩,⟨Z1509,(R Z6611 u104 104),Z1509,Z1509⟩,⟨Z2537,(R Z7356 u77 77),Z2537,Z2537⟩,Z3341⟩,⟨⟨(R u82 Z924 82),Z5090,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u128 Z1641 128),Z6829,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨Z2695,(R Z7465 u104 104),Z2695,Z2695⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3750,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z979 91),Z5135,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1712,(R Z6857 u104 104),Z1712,Z1712⟩,⟨(R Z2778 u38 38),Z7646,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z3992 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1182,(R Z5998 u104 104),Z1182,Z1182⟩,⟨(R u121 Z2100 121),Z7134,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2949 57),Z7761,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z612,Z4470,Z612,Z612⟩,⟨(R u91 Z1387 91),(R (R Z6465 u44 44) u108 108),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2371,Z7263,Z2371,Z2371⟩,Z3204⟩,⟨⟨(R Z776 u77 77),(R (R Z4840 u8 8) u72 72),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1538,Z6664,Z1538,Z1538⟩,⟨Z2581,(R (R (R Z7379 u44 44) u77 77) u108 108),Z2581,Z2581⟩,Z3443⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3814,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u82 Z1026 82),(R Z5187 u56 56),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R Z1815 u100 100),Z6881,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2824,(R (R Z7668 u44 44) u108 108),Z2824,Z2824⟩⟩,⟨⟨Z484,(R (R Z4024 u8 8) u72 72),Z484,Z484⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z6138 u104 104),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2165 u108 108),(R (R Z7153 u44 44) u108 108),(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7783,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z671,(R (R Z4753 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1422 91),(R (R Z6541 u44 44) u108 108),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2406,(R Z7295 u77 77),Z2406,Z2406⟩,(R u128 Z3293 128)⟩,⟨⟨Z809,(R (R Z4887 u8 8) u72 72),Z809,Z809⟩,⟨(R u27 Z1558 27),(R Z6756 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2630,Z7431,Z2630,Z2630⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3859,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z5484 u56 56),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1883 37),Z7071,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2857 u103 103),Z7700,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z509,Z4131,Z509,Z509⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6224,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2278 37),(R Z7179 u77 77),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3111 57),(R Z7805 u104 104),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u6 Z689 6),(R (R Z4777 u8 8) u72 72),(R u6 Z689 6),(R u6 Z689 6)⟩,⟨(R Z1496 u77 77),Z6586,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z7339 u77 77),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,(R u128 Z3311 128)⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z5072,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u91 Z1598 91),Z6782,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2662,Z7451,Z2662,Z2662⟩,Z3613⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),Z3882,(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨(R u82 Z1134 82),(R Z5853 u56 56),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R (R Z1957 u70 70) u104 104),Z7113,(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨(R u121 Z2931 121),Z7737,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z560,Z4198,Z560,Z560⟩,⟨(R u82 Z1348 82),Z6308,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2339,(R (R Z7241 u44 44) u108 108),Z2339,Z2339⟩,⟨(R Z3182 u64 64),(R (R Z7828 u44 44) u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z735,(R (R Z4807 u8 8) u72 72),Z735,Z735⟩,⟨Z1513,(R Z6618 u104 104),Z1513,Z1513⟩,⟨Z2552,(R Z7360 u77 77),Z2552,Z2552⟩,Z3373⟩,⟨⟨(R u82 Z929 82),Z5096,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1646,Z6835,Z1646,Z1646⟩,⟨(R Z2699 u100 100),(R (R Z7470 u44 44) u108 108),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3670⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32412 ok32412)
