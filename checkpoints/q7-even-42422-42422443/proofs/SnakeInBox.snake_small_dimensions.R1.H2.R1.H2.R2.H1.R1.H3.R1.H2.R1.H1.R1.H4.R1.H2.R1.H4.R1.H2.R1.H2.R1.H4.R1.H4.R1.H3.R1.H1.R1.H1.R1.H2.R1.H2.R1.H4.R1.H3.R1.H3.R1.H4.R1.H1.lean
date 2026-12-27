import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1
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
private def s41537 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 57349) (lf 57349)) (node (lf 855771900802187414) (lf 1144000075715772444) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 11658900736126696718364) (lf 936852081955274803) (lf 11658900736126696718364) (lf 11658900736126696718364)) (lf 137454793089250)) (node (node (lf 9740205152082650513412) (lf 3219847) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11745435815) (lf 139649520484448) (lf 11745435815) (lf 11745435815)) (node (lf 12953526433) (lf 7305703361494888349704) (lf 12953526433) (lf 12953526433)) (lf 9224480056518695862450)) (node (node (lf 83418980840614172431630340) (lf 105563585773596) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4228243471) (lf 806229005090111500) (lf 4228243471) (lf 4228243471)) (node (lf 1712209) (lf 7305604285601620901902) (lf 1712209) (lf 1712209)) (lf 16980484285)) (node (node (lf 10404368998033204142098) (lf 109964048269376) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1515699) (lf 936830094340128788) (lf 1515699) (lf 1515699)) (node (lf 119860996178076) (lf 8707655920994969059354) (lf 119860996178076) (lf 119860996178076)) (lf 3490073))) (node (node (node (lf 1335443) (lf 3375445) (lf 1335443) (lf 1335443)) (node (lf 87046201075363972919820312) (lf 8855220868584682405918) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 7084401006900703232156) (lf 1062963869255565392) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 9298240007368015970476)) (node (node (lf 1269899) (lf 13087703092) (lf 1269899) (lf 1269899)) (node (lf 10920724715757726105608) (lf 8855464078357723643962) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1468229559387742214) (lf 7674485122781442850828) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 16443547829)) (node (node (lf 7822230220957885309060) (lf 117658348077086) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62126769446959) (lf 846753703746043916) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839151123) (lf 7674638246268285353998) (lf 5839151123) (lf 5839151123)) (lf 139654890127552)) (node (node (lf 18143888236557) (lf 16107044960) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362543157) (lf 936833392875012122) (lf 4362543157) (lf 4362543157)) (node (lf 1576329145255378974) (lf 7305757417884556427296) (lf 1576329145255378974) (lf 1576329145255378974)) (lf 3326245))) (node (node (node (lf 10000343173) (lf 3457381) (lf 10000343173) (lf 10000343173)) (node (lf 811043) (lf 7084387486198430908456) (lf 811043) (lf 811043)) (node (lf 12953575599) (lf 6493893499862860808200) (lf 12953575599) (lf 12953575599)) (lf 62129722499121)) (node (node (lf 148437157003279) (lf 756690508633669660) (lf 148437157003279) (lf 148437157003279)) (node (lf 11879653513) (lf 666607515064238088) (lf 11879653513) (lf 11879653513)) (node (lf 1646791) (lf 6051252709085342334988) (lf 1646791) (lf 1646791)) (lf 8389615707)) (node (node (lf 13745439023113) (lf 11678351406) (lf 13745439023113) (lf 13745439023113)) (node (lf 1080969475564880040) (lf 806229005224329230) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1745045) (lf 7305631310497920057364) (lf 1745045) (lf 1745045)) (lf 3178761)) (node (node (lf 103914386186381) (lf 7895918118056491204636) (lf 103914386186381) (lf 103914386186381)) (node (lf 864792845361676440) (lf 936836691409895456) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 7852564517) (lf 7305757426680649449520) (lf 7852564517) (lf 7852564517)) (lf 3326257))) (node (node (node (lf 9597689991) (lf 3482023) (lf 9597689991) (lf 9597689991)) (node (lf 125906229436579) (lf 837768498280611892) (lf 125906229436579) (lf 125906229436579)) (node (lf 11806208975238779568160) (lf 6936669400828223897608) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 679987)) (node (node (lf 14161191059) (lf 85772107743256) (lf 14161191059) (lf 14161191059)) (node (lf 130303739076749) (lf 891811141637423112) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695883) (lf 7674692288364302270476) (lf 1695883) (lf 1695883)) (lf 2072701)) (node (node (lf 10805780629) (lf 131953073193006) (lf 10805780629) (lf 10805780629)) (node (lf 64324987297813) (lf 1112518859862933518) (lf 64324987297813) (lf 64324987297813)) (node (lf 117661972889752) (lf 8707754996888236507156) (lf 117661972889752) (lf 117661972889752)) (lf 3293455)) (node (node (lf 18144022454287) (lf 1080958479038808092) (lf 18144022454287) (lf 18144022454287)) (node (lf 1126004372998078618) (lf 1062939679261089828) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1108012517094375590) (lf 3244349)))) (node (node (node (node (lf 286727) (lf 3162443) (lf 286727) (lf 286727)) (node (lf 1318945) (lf 8855193846986918133790) (lf 1318945) (lf 1318945)) (node (lf 139100906021045) (lf 1062952878165819452) (lf 139100906021045) (lf 139100906021045)) (lf 200119438671981)) (node (node (lf 92919001325703) (lf 3416479) (lf 92919001325703) (lf 92919001325703)) (node (lf 11745419399) (lf 7084387489496965791790) (lf 11745419399) (lf 11745419399)) (node (lf 1728707) (lf 7674692286165279014920) (lf 1728707) (lf 1728707)) (lf 8121131093)) (node (node (lf 99516071190675) (lf 10469769244) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243471) (lf 720652914179440652) (lf 4228243471) (lf 4228243471)) (node (lf 184725470322760) (lf 6493974567954688507918) (lf 184725470322760) (lf 184725470322760)) (lf 16980484285)) (node (node (lf 87421711769747) (lf 138551351017536) (lf 87421711769747) (lf 87421711769747)) (node (lf 2023609) (lf 1062930883906732052) (lf 2023609) (lf 2023609)) (node (lf 138552693850268) (lf 7674737332057157451802) (lf 138552693850268) (lf 138552693850268)) (lf 3277083))) (node (node (node (lf 1089541) (lf 3539285) (lf 1089541) (lf 1089541)) (node (lf 106113677910169) (lf 963857188119035934) (lf 106113677910169) (lf 106113677910169)) (node (lf 9298010295745849426076) (lf 5682227753418909384712) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 7584145455)) (node (node (lf 17985404941) (lf 14228676692) (lf 17985404941) (lf 17985404941)) (node (lf 11342766245) (lf 98416626425882) (lf 11342766245) (lf 11342766245)) (node (lf 8486430125394151096454) (lf 6493920523659648335884) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 991351)) (node (node (lf 5838675991) (lf 10604183582) (lf 5838675991) (lf 5838675991)) (node (lf 1369155863667154990) (lf 891789700019830796) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14295916691) (lf 8707709957593427836942) (lf 14295916691) (lf 14295916691)) (lf 16913400000)) (node (node (lf 33537051025421) (lf 138554572243056) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362543145) (lf 1112479278651703328) (lf 4362543145) (lf 4362543145)) (node (lf 6913040483) (lf 8707755003485306273824) (lf 6913040483) (lf 6913040483)) (lf 3457321))) (node (node (node (lf 11074183301) (lf 3457383) (lf 11074183301) (lf 11074183301)) (node (lf 1351717) (lf 864783493874843688) (lf 1351717) (lf 1351717)) (node (lf 12819325087) (lf 8707502788712033533960) (lf 12819325087) (lf 12819325087)) (lf 16175177905)) (node (node (lf 927828394254614662) (lf 900827138327379996) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 19998818338) (lf 806229004821676040) (lf 19998818338) (lf 19998818338)) (node (lf 14027399305) (lf 7674566187574735667212) (lf 14027399305) (lf 14027399305)) (lf 8255135803)) (node (node (lf 31337759285257) (lf 13423181896) (lf 31337759285257) (lf 31337759285257)) (node (lf 483379) (lf 1112477078420455438) (lf 483379) (lf 483379)) (node (lf 5839052823) (lf 6936714443421567451156) (lf 5839052823) (lf 5839052823)) (lf 3293449)) (node (node (lf 103914654638229) (lf 6420223628153316507676) (lf 103914654638229) (lf 103914654638229)) (node (lf 8254890043) (lf 1062937480976498720) (lf 8254890043) (lf 8254890043)) (node (lf 130307497681061) (lf 8707755012281399296048) (lf 130307497681061) (lf 130307497681061)) (lf 3522869))) (node (node (node (lf 10134610055) (lf 3473779) (lf 10134610055) (lf 10134610055)) (node (lf 125906229502117) (lf 1080962878159061044) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575613) (lf 6051252706886319079432) (lf 12953575613) (lf 12953575613)) (lf 2007267)) (node (node (lf 1220629) (lf 105563317338136) (lf 1220629) (lf 1220629)) (node (lf 1062946280693858444) (lf 936847137911209992) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1794187) (lf 8707800028486463782924) (lf 1794187) (lf 1794187)) (lf 14020088513050675347516)) (node (node (lf 101715631349897) (lf 105565196386356) (lf 101715631349897) (lf 101715631349897)) (node (lf 103916265447589) (lf 1112477078823108628) (lf 103916265447589) (lf 103916265447589)) (node (lf 745555) (lf 6936696432321592819738) (lf 745555) (lf 745555)) (lf 3490067)) (node (node (lf 2214846479) (lf 7084360458003596869660) (lf 2214846479) (lf 2214846479)) (node (lf 68723839311931) (lf 846773494955343920) (lf 68723839311931) (lf 68723839311931)) (lf 16175128745) (lf 3440961)))) (node (node (node (node (lf 1138821) (lf 3293515) (lf 1138821) (lf 1138821)) (node (lf 35736342749209) (lf 900814494077878302) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557138605) (lf 936857582130823238) (lf 106115557138605) (lf 106115557138605)) (lf 139104127639781)) (node (node (lf 756688309476966532) (lf 13087473688) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1384489) (lf 837768493180338228) (lf 1384489) (lf 1384489)) (node (lf 178127595175940) (lf 8707800026287440527368) (lf 178127595175940) (lf 178127595175940)) (lf 8389566517)) (node (node (lf 99516071190661) (lf 139648446742556) (lf 99516071190661) (lf 99516071190661)) (node (lf 104465417232550) (lf 738667312688955404) (lf 104465417232550) (lf 104465417232550)) (node (lf 114912791199944) (lf 8707583856803861233678) (lf 114912791199944) (lf 114912791199944)) (lf 1040447)) (node (node (lf 120409073901723) (lf 126457259802696) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564839) (lf 806234503587856410) (lf 1564839) (lf 1564839)) (node (lf 8523620439) (lf 6936714450018637217824) (lf 8523620439) (lf 8523620439)) (lf 3211553))) (node (node (node (lf 73733) (lf 3318163) (lf 73733) (lf 73733)) (node (lf 105563922088092) (lf 864785697729937448) (lf 105563922088092) (lf 105563922088092)) (node (lf 4362592287) (lf 6936606350433440595976) (lf 4362592287) (lf 4362592287)) (lf 201218144911406)) (node (node (lf 774704907278172292) (lf 15302418532) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 101716705222821) (lf 630578718045208584) (lf 101716705222821) (lf 101716705222821)) (node (lf 5436416071) (lf 8707529812508821061644) (lf 5436416071) (lf 5436416071)) (lf 2089207)) (node (node (lf 14429659287) (lf 95668786282536) (lf 14429659287) (lf 14429659287)) (node (lf 132503030849709) (lf 936825696293617676) (lf 132503030849709) (lf 132503030849709)) (node (lf 1744981) (lf 5903651739295679725588) (lf 1744981) (lf 1744981)) (lf 3252619)) (node (node (lf 33537050976269) (lf 6641584554839210524696) (lf 33537050976269) (lf 33537050976269)) (node (lf 8120639529) (lf 1112485875721568288) (lf 8120639529) (lf 8120639529)) (node (lf 15369789603) (lf 7674638258362913259556) (lf 15369789603) (lf 15369789603)) (lf 3244331))) (node (node (node (lf 1543577607) (lf 3309933) (lf 1543577607) (lf 1543577607)) (node (lf 10773132748219717271556) (lf 900812290893873192) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 17114325151) (lf 6493920521460625080328) (lf 17114325151) (lf 17114325151)) (lf 1974481)) (node (node (lf 1204243) (lf 85771236081692) (lf 1204243) (lf 1204243)) (node (lf 103915728511141) (lf 806232303356608520) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695949) (lf 7305649320498383061004) (lf 1695949) (lf 1695949)) (lf 16980599003)) (node (node (lf 88520954929301) (lf 1409144) (lf 88520954929301) (lf 88520954929301)) (node (lf 1532083) (lf 846775145766289422) (lf 1532083) (lf 1532083)) (node (lf 1108003719927611542) (lf 6936768486617095995412) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3244301)) (node (node (lf 12684894365) (lf 9297915703657241051164) (lf 12684894365) (lf 12684894365)) (node (lf 94905178124558541550665754) (lf 891802890870874148) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 134706081079461) (lf 8707800054874742849596) (lf 134706081079461) (lf 134706081079461)) (lf 3473719))) (node (node (node (lf 13356032135) (lf 3375481) (lf 13356032135) (lf 13356032135)) (node (lf 8412490009117514285188) (lf 1135009372222488634) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115557171377) (lf 7674566185375712411656) (lf 106115557171377) (lf 106115557171377)) (lf 2023651)) (node (node (lf 46732801122323) (lf 131951596797976) (lf 46732801122323) (lf 46732801122323)) (node (lf 1433647) (lf 1062947927477813256) (lf 1433647) (lf 1433647)) (node (lf 14027432077) (lf 6936642382528994508814) (lf 14027432077) (lf 14027432077)) (lf 2072827)) (node (node (lf 6789122479188201341064) (lf 138550545711156) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 134702859460773) (lf 1112485874916261908) (lf 134702859460773) (lf 134702859460773)) (node (lf 8255135771) (lf 6493992588950267789338) (lf 8255135771) (lf 8255135771)) (lf 3227925)) (node (node (lf 88521357615247) (lf 837755300651417628) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738221977629) (lf 936845484885434416) (lf 35738221977629) (lf 35738221977629)) (lf 131956832239816) (lf 3195205)))) (node (node (node (node (lf 1204359) (lf 3244369) (lf 1204359) (lf 1204359)) (node (lf 53328528777241) (lf 94568604172318) (lf 53328528777241) (lf 53328528777241)) (node (lf 103915996946589) (lf 1062958371697426502) (lf 103915996946589) (lf 103915996946589)) (lf 139104127590573)) (node (node (lf 900812294652502150) (lf 13087522846) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 31338833158153) (lf 1135006070466150452) (lf 31338833158153) (lf 31338833158153)) (node (lf 1468229559387750471) (lf 6051171644292049518604) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 16980549861)) (node (node (lf 7822122132367603810436) (lf 98966650126366) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 104465350049934) (lf 792710508217499660) (lf 104465350049934) (lf 104465350049934)) (node (lf 131955422757064) (lf 7674584203072756809742) (lf 131955422757064) (lf 131955422757064)) (lf 17114833089)) (node (node (lf 8043618171440365453450) (lf 139651399532616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 2023591) (lf 846775146571595802) (lf 2023591) (lf 2023591)) (node (lf 6107619359) (lf 6936768493214165762080) (lf 6107619359) (lf 6107619359)) (lf 3195173))) (node (node (node (lf 2483200005) (lf 3309923) (lf 2483200005) (lf 2483200005)) (node (lf 2617548835) (lf 7084360464600666636328) (lf 2617548835) (lf 2617548835)) (node (lf 4228243487) (lf 5460875831733246869512) (lf 4228243487) (lf 4228243487)) (lf 1974385)) (node (node (lf 7527046286980775231620) (lf 16913031292) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416524453) (lf 639585917299965960) (lf 12416524453) (lf 12416524453)) (node (lf 1477224663142154248) (lf 6936669403027247153164) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 1693419988264583224)) (node (node (lf 14429708439) (lf 109962437656616) (lf 14429708439) (lf 14429708439)) (node (lf 132504104607913) (lf 1062926485860220940) (lf 132504104607913) (lf 132504104607913)) (node (lf 1745107) (lf 8707556838504631844884) (lf 1745107) (lf 1745107)) (lf 3326211)) (node (node (lf 10805813403) (lf 900814493675225112) (lf 10805813403) (lf 10805813403)) (node (lf 12416622745) (lf 891800695136108576) (lf 12416622745) (lf 12416622745)) (node (lf 7315693667) (lf 8707709969688055742500) (lf 7315693667) (lf 7315693667)) (lf 3178801))) (node (node (node (lf 2617368583) (lf 3285391) (lf 2617368583) (lf 2617368583)) (node (lf 10773348927599102173188) (lf 810743601981456430) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 35738222010401) (lf 8707529810309797806088) (lf 35738222010401) (lf 35738222010401)) (lf 1007733)) (node (node (lf 5570256915) (lf 1080959577409585198) (lf 5570256915) (lf 5570256915)) (node (lf 130304812916909) (lf 1112485874110955528) (lf 130304812916909) (lf 130304812916909)) (node (lf 1679499) (lf 7305703363693911605260) (lf 1679499) (lf 1679499)) (lf 17114816699)) (node (node (lf 10805780631) (lf 105564793733166) (lf 10805780631) (lf 10805780631)) (node (lf 33538930286613) (lf 936847138313863182) (lf 33538930286613) (lf 33538930286613)) (node (lf 14295834777) (lf 7305757411287486660628) (lf 14295834777) (lf 14295834777)) (lf 3162383)) (node (node (lf 12684861581) (lf 864785696924631068) (lf 12684861581) (lf 12684861581)) (node (lf 855787295844221082) (lf 936838887815667748) (lf 855787295844221082) (lf 855787295844221082)) (lf 6912794663) (lf 3473723))) (node (node (node (lf 40134925950983) (lf 3473785) (lf 40134925950983) (lf 40134925950983)) (node (lf 1368103) (lf 109962706485320) (lf 1368103) (lf 1368103)) (node (lf 12953559217) (lf 7305649318299359805448) (lf 12953559217) (lf 12953559217)) (lf 2056371)) (node (node (lf 46732801187861) (lf 11544002588) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228259887) (lf 806222408020246540) (lf 4228259887) (lf 4228259887)) (node (lf 14027448519) (lf 5903651735997144842254) (lf 14027448519) (lf 14027448519)) (lf 16980549869)) (node (node (lf 50031738724379) (lf 12483035194) (lf 50031738724379) (lf 50031738724379)) (node (lf 9002857885867424759956) (lf 891811142442729492) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698569883) (lf 8707601877799440515098) (lf 14698569883) (lf 14698569883)) (lf 3375385)) (node (node (lf 87421577519247) (lf 963856090218020892) (lf 87421577519247) (lf 87421577519247)) (node (lf 11658630518499585720348) (lf 1062947930162167856) (lf 11658630518499585720348) (lf 11658630518499585720348)) (lf 131956832010408) (lf 3342661))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 155653) (lf 155653)) (node (lf 855771900802187406) (lf 6420223629252828135454) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 106115557187765) (lf 936852088599216188) (lf 106115557187765) (lf 106115557187765)) (lf 1941613)) (node (node (lf 79791760605869319544422404) (lf 3277179) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15503532199) (lf 131952939040880) (lf 15503532199) (lf 15503532199)) (node (lf 12953460897) (lf 7674638242969750470664) (lf 12953460897) (lf 12953460897)) (lf 2007157)) (node (node (lf 83418980840616371454885892) (lf 109961632350236) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 516143) (lf 1112473779751305228) (lf 516143) (lf 516143)) (node (lf 62128917192777) (lf 7674539167076483022862) (lf 62128917192777) (lf 62128917192777)) (lf 2072765)) (node (node (lf 10404369013426501156891) (lf 125357211287616) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1564857) (lf 1112503467102568468) (lf 1564857) (lf 1564857)) (node (lf 138553096568988) (lf 7305757414586021543962) (lf 138553096568988) (lf 138553096568988)) (lf 3162395))) (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (node (lf 10625756967207516225564) (lf 6862999530218191224862) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9298023808194401697964) (lf 1112518864292118608) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 9298226494919463764140)) (node (node (lf 1155085) (lf 13087752250) (lf 1155085) (lf 1155085)) (node (lf 10920724719606218145800) (lf 1135012667535917120) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 127008023060679) (lf 8707502790911056789516) (lf 127008023060679) (lf 127008023060679)) (lf 16443416757)) (node (node (lf 1677910035) (lf 10603986974) (lf 1677910035) (lf 1677910035)) (node (lf 62126769446953) (lf 1112492471449255948) (lf 62126769446953) (lf 62126769446953)) (node (lf 6107586579) (lf 8707655914397899292686) (lf 6107586579) (lf 6107586579)) (lf 17047716032)) (node (node (lf 33537319477275) (lf 16912449632) (lf 33537319477275) (lf 33537319477275)) (node (lf 3825639465) (lf 1112503467505221658) (lf 3825639465) (lf 3825639465)) (node (lf 1576329144852725790) (lf 7674692299359418548256) (lf 1576329144852725790) (lf 1576329144852725790)) (lf 3375401))) (node (node (node (lf 11074084997) (lf 3506533) (lf 11074084997) (lf 11074084997)) (node (lf 11208532131) (lf 837761896110571560) (lf 11208532131) (lf 11208532131)) (node (lf 12953575583) (lf 6936615357632695353352) (lf 12953575583) (lf 12953575583)) (lf 1657386792527724592)) (node (node (lf 1215997190170861574) (lf 878294296783290396) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 12416524425) (lf 806225706286743560) (lf 12416524425) (lf 12416524425)) (node (lf 13490512009) (lf 6493974566855176880140) (lf 13490512009) (lf 13490512009)) (lf 8389615675)) (node (node (lf 18143619768329) (lf 12081004596) (lf 18143619768329) (lf 18143619768329)) (node (lf 1080969475564863656) (lf 693632415926796302) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 16443416725) (lf 7674566191972782178324) (lf 16443416725) (lf 16443416725)) (lf 3211529)) (node (node (lf 10537361549) (lf 711654509474201628) (lf 10537361549) (lf 10537361549)) (node (lf 1531963) (lf 1112503467907874848) (lf 1531963) (lf 1531963)) (node (lf 13134604257418382426148) (lf 7674692308155511570480) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3375413))) (node (node (node (lf 10134560903) (lf 3359091) (lf 10134560903) (lf 10134560903)) (node (lf 99517413531813) (lf 900818893063913524) (lf 99517413531813) (lf 99517413531813)) (node (lf 11806208975238511067168) (lf 7305604282303086018568) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 111830139851395718072385586)) (node (node (lf 10403111059) (lf 86871619387416) (lf 10403111059) (lf 10403111059)) (node (lf 130304812884109) (lf 891787500996575240) (lf 130304812884109) (lf 130304812884109)) (node (lf 1794243) (lf 8707709956493916209164) (lf 1794243) (lf 1794243)) (lf 68727732019261)) (node (node (lf 101715094446217) (lf 11677925422) (lf 101715094446217) (lf 101715094446217)) (node (lf 93091568025198314593337380) (lf 806229005626982420) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14362935448) (lf 8707800032884510294036) (lf 14362935448) (lf 14362935448)) (lf 3326223)) (node (node (lf 34636831121435) (lf 94568469954588) (lf 34636831121435) (lf 34636831121435)) (node (lf 1548349) (lf 1062947929356861476) (lf 1548349) (lf 1548349)) (lf 16175128805) (lf 3277117)))) (node (node (node (node (lf 286739) (lf 3195211) (lf 286739) (lf 286739)) (node (lf 18144022470681) (lf 756691606870229022) (lf 18144022470681) (lf 18144022470681)) (node (lf 103916399599773) (lf 1112518862949941308) (lf 103916399599773) (lf 103916399599773)) (lf 200119438647396)) (node (node (lf 110511187370119) (lf 3441021) (lf 110511187370119) (lf 110511187370119)) (node (lf 15503581351) (lf 1080959575597514798) (lf 15503581351) (lf 15503581351)) (node (lf 1859779) (lf 8707709954294892953608) (lf 1859779) (lf 1859779)) (lf 8121131061)) (node (node (lf 86321931657349) (lf 131951865233436) (lf 86321931657349) (lf 86321931657349)) (node (lf 97318524477583) (lf 1112477078286237708) (lf 97318524477583) (lf 97318524477583)) (node (lf 184725470445649) (lf 6936696425724523053070) (lf 184725470445649) (lf 184725470445649)) (lf 2089087)) (node (node (lf 102815008792731) (lf 139650862661696) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564851) (lf 1112518860265586708) (lf 1564851) (lf 1564851)) (node (lf 6510305367) (lf 8707755000186771390490) (lf 6510305367) (lf 6510305367)) (lf 3293467))) (node (node (node (lf 872488965) (lf 3539287) (lf 872488965) (lf 872488965)) (node (lf 106113677893785) (lf 1080950779504492574) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298023808193998979228) (lf 5903588682303826657288) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 8523751471)) (node (node (lf 147336437276676) (lf 14362894422) (lf 147336437276676) (lf 147336437276676)) (node (lf 97318121824393) (lf 98418102820912) (lf 97318121824393) (lf 97318121824393)) (node (lf 8486466154191170060422) (lf 6936642381429482881036) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1040503)) (node (node (lf 5838659603) (lf 138549069316126) (lf 5838659603) (lf 5838659603)) (node (lf 1369155863667154984) (lf 1112497969007476748) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 14698602707) (lf 7674737325460087685134) (lf 14698602707) (lf 14698602707)) (lf 3162371)) (node (node (lf 18143888187405) (lf 774704908015468568) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362543129) (lf 792721498770374688) (lf 4362543129) (lf 4362543129)) (node (lf 1594330349893869602) (lf 8707800039481580060704) (lf 1594330349893869602) (lf 1594330349893869602)) (lf 3522857))) (node (node (node (lf 738671712145571973) (lf 3178861) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 29139809902627) (lf 864783495485456424) (lf 29139809902627) (lf 29139809902627)) (node (lf 17114325179) (lf 5682263782215928414216) (lf 17114325179) (lf 17114325179)) (lf 16175177937)) (node (node (lf 927837190347636870) (lf 954848892238331932) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 19998916654) (lf 693629117391912968) (lf 19998916654) (lf 19998916654)) (node (lf 14027399305) (lf 8707583855704349605900) (lf 14027399305) (lf 14027399305)) (lf 13946306041455445753914)) (node (node (lf 31338296188937) (lf 1409120) (lf 31338296188937) (lf 31338296188937)) (node (lf 417827) (lf 806234502782550030) (lf 417827) (lf 417827)) (node (lf 12618104419007622332438) (lf 7305649324896429572116) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3326217)) (node (node (lf 10805813397) (lf 6641584557038233780252) (lf 10805813397) (lf 10805813397)) (node (lf 67624059232283) (lf 1112518861070893088) (lf 67624059232283) (lf 67624059232283)) (node (lf 16443613413) (lf 8707800048277673082928) (lf 16443613413) (lf 16443613413)) (lf 3359031))) (node (node (node (lf 11208351879) (lf 3506547) (lf 11208351879) (lf 11208351879)) (node (lf 125906229436549) (lf 98967590207540) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115691323553) (lf 6493974564656153624584) (lf 106115691323553) (lf 106115691323553)) (lf 2007251)) (node (node (lf 29138736029715) (lf 109961363914776) (lf 29138736029715) (lf 29138736029715)) (node (lf 1062952877965025420) (lf 936823497270362120) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8634058124478226382986) (lf 5682263785514463297550) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 1711436586065756220)) (node (node (lf 10805780617) (lf 109963242962996) (lf 10805780617) (lf 10805780617)) (node (lf 103916265447573) (lf 738671706172063764) (lf 103916265447573) (lf 103916265447573)) (node (lf 1007707) (lf 7305631313796454940698) (lf 1007707) (lf 1007707)) (lf 3522835)) (node (node (lf 4228128799) (lf 8412526031313100505116) (lf 4228128799) (lf 4228128799)) (node (lf 33539064504349) (lf 1112492473865175088) (lf 33539064504349) (lf 33539064504349)) (lf 15503794345) (lf 3522881)))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 1204357) (lf 1204357)) (node (lf 53328528793625) (lf 963864888861179934) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557138589) (lf 1112503470458011718) (lf 106115557138589) (lf 106115557138589)) (lf 130307900350637)) (node (node (lf 900803497552822404) (lf 10470121500) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 22542605918217) (lf 8412553066105004310580) (lf 22542605918217) (lf 22542605918217)) (node (lf 178127595274244) (lf 5460875833932270125068) (lf 178127595274244) (lf 178127595274244)) (lf 7852564565)) (node (node (lf 117110136316053) (lf 92369580261406) (lf 117110136316053) (lf 117110136316053)) (node (lf 96768768655502) (lf 1112479277309526028) (lf 96768768655502) (lf 96768768655502)) (node (lf 1080978823360118984) (lf 6493992582353198022670) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 17114816703)) (node (node (lf 6862900449933387776138) (lf 131954818023496) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564823) (lf 1112479278249050138) (lf 1564823) (lf 1564823)) (node (lf 6510272543) (lf 7305649331493499338784) (lf 6510272543) (lf 6510272543)) (lf 3277089))) (node (node (node (lf 1409392645) (lf 3440993) (lf 1409392645) (lf 1409392645)) (node (lf 105563922088088) (lf 900814494748966952) (lf 105563922088088) (lf 105563922088088)) (node (lf 8523358271) (lf 7305541231908302716936) (lf 8523358271) (lf 8523358271)) (lf 201219084517422)) (node (node (lf 918820095354028164) (lf 15436636262) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 97318121808009) (lf 806221308240166920) (lf 97318121808009) (lf 97318121808009)) (node (lf 4899528713) (lf 5903651734897633214476) (lf 4899528713) (lf 4899528713)) (lf 2023655)) (node (node (lf 10671546515) (lf 98967321215016) (lf 10671546515) (lf 10671546515)) (node (lf 132504104607919) (lf 1112503466565697548) (lf 132504104607919) (lf 132504104607919)) (node (lf 5704933397) (lf 6051225691885624573972) (lf 5704933397) (lf 5704933397)) (lf 3260675)) (node (node (lf 88521223397525) (lf 8412471985918548705304) (lf 88521223397525) (lf 88521223397525)) (node (lf 8120639513) (lf 846775146974248992) (lf 8120639513) (lf 8120639513)) (node (lf 15504007331) (lf 8707655926492527198244) (lf 15504007331) (lf 15504007331)) (lf 3260715))) (node (node (node (lf 2617319431) (lf 3342701) (lf 2617319431) (lf 2617319431)) (node (lf 10773348927599102173218) (lf 1134999473396383784) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1581121) (lf 6936642379230459625480) (lf 1581121) (lf 1581121)) (lf 1974449)) (node (node (lf 1543675923) (lf 107212853674012) (lf 1543675923) (lf 1543675923)) (node (lf 97318390243469) (lf 1112477078017802248) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679555) (lf 7674584201973245181964) (lf 1679555) (lf 1679555)) (lf 16980598971)) (node (node (lf 84122774184073) (lf 16912842876) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466531) (lf 891811142040076302) (lf 1466531) (lf 1466531)) (node (lf 14430150857) (lf 7305703368091958116372) (lf 14430150857) (lf 14430150857)) (lf 3260685)) (node (node (lf 103914386137229) (lf 783720903631814684) (lf 103914386137229) (lf 103914386137229)) (node (lf 105016045559963) (lf 891811143516471332) (lf 105016045559963) (lf 105016045559963)) (node (lf 1099008066820260004) (lf 8707800060372300988486) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3522871))) (node (node (node (lf 7305658333200028598407) (lf 3408249) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8412526037914533249156) (lf 109962706288712) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557171361) (lf 8707583853505326350344) (lf 106115557171361) (lf 106115557171361)) (lf 2023603)) (node (node (lf 29139004497941) (lf 139648178307096) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719375) (lf 1062924286836965384) (lf 3288719375) (lf 3288719375)) (node (lf 1941709) (lf 7305577264003856629774) (lf 1941709) (lf 1941709)) (lf 16980598973)) (node (node (lf 1269787) (lf 139650057355316) (lf 1269787) (lf 1269787)) (node (lf 134702322458773) (lf 846758097833058324) (lf 134702322458773) (lf 134702322458773)) (node (lf 1794259) (lf 6936714446720102334490) (lf 1794259) (lf 1794259)) (lf 3277077)) (node (node (lf 105014166282395) (lf 7379562406379015110684) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723839311925) (lf 936847140595564592) (lf 68723839311925) (lf 68723839311925)) (lf 131956832239784) (lf 3227973)))) (node (node (node (node (lf 1335431) (lf 3260753) (lf 1335431) (lf 1335431)) (node (lf 53330676293657) (lf 1135001674701570078) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100905971885) (lf 1112518863621029958) (lf 139100905971885) (lf 139100905971885)) (lf 9298240007368016167116)) (node (node (lf 900812294652502148) (lf 13087604776) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 31339370061833) (lf 8855464075059188760628) (lf 31339370061833) (lf 31339370061833)) (node (lf 1468220762355195910) (lf 6493893502061884063756) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 16980549845)) (node (node (lf 7822230220957885309074) (lf 102265185058846) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1450033) (lf 1112485874379390988) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 8707601871202370748430) (lf 5839167571) (lf 5839167571)) (lf 17114734785)) (node (node (lf 8043618172539877081226) (lf 14362083414) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 2023575) (lf 891811142845382682) (lf 2023575) (lf 2023575)) (node (lf 8523571231) (lf 7305703374689027883040) (lf 8523571231) (lf 8523571231)) (lf 3227941))) (node (node (node (lf 172037) (lf 3342691) (lf 172037) (lf 172037)) (node (lf 303139) (lf 810740298346299432) (lf 303139) (lf 303139)) (node (lf 8523341871) (lf 5682236760618164142088) (lf 8523341871) (lf 8523341871)) (lf 7584194641)) (node (node (lf 1171471) (lf 17047249022) (lf 1171471) (lf 1171471)) (node (lf 11342749833) (lf 806222407751811080) (lf 11342749833) (lf 11342749833)) (node (lf 14027399367) (lf 7305604284502109274124) (lf 14027399367) (lf 14027399367)) (lf 206716307161144)) (node (node (lf 14429642887) (lf 131952670539816) (lf 14429642887) (lf 14429642887)) (node (lf 8855301943827497320616) (lf 1112518859728715788) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14295916693) (lf 6051252713483388846100) (lf 14295916693) (lf 14295916693)) (lf 3514795)) (node (node (lf 86322065875085) (lf 1026915283241828376) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526441) (lf 1112497970349654048) (lf 12953526441) (lf 12953526441)) (node (lf 6778806309) (lf 7674737337554715590692) (lf 6778806309) (lf 6778806309)) (lf 3211569))) (node (node (node (lf 4764852231) (lf 3309935) (lf 4764852231) (lf 4764852231)) (node (lf 95119098552483) (lf 963865989312331822) (lf 95119098552483) (lf 95119098552483)) (node (lf 35738221944865) (lf 5903651732698609958920) (lf 35738221944865) (lf 35738221944865)) (lf 958515)) (node (node (lf 82814444134824463330082835) (lf 1026927929504596020) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 130304007577741) (lf 846775145363636232) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695939) (lf 7674638245168773726220) (lf 1695939) (lf 1695939)) (lf 16846250171)) (node (node (lf 10268893321) (lf 109962840309806) (lf 10268893321) (lf 10268893321)) (node (lf 31339638464533) (lf 936826795805245454) (lf 31339638464533) (lf 31339638464533)) (node (lf 14363033800) (lf 7674692292762348781588) (lf 14363033800) (lf 14363033800)) (lf 3211535)) (node (node (lf 6936696433977169445004) (lf 900814493943660572) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1126004373065261234) (lf 936847139790258212) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 13208400238163494748198) (lf 3522875))) (node (node (node (lf 40134926082057) (lf 3506553) (lf 40134926082057) (lf 40134926082057)) (node (lf 3154452519) (lf 117659287683158) (lf 3154452519) (lf 3154452519)) (node (lf 12953559201) (lf 7674584199774221926408) (lf 12953559201) (lf 12953559201)) (lf 1859795)) (node (node (lf 83417800140907063963435012) (lf 95667980976156) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719375) (lf 1112467182681440268) (lf 3288719375) (lf 3288719375)) (node (lf 14027448463) (lf 6051225688587089690638) (lf 14027448463) (lf 14027448463)) (lf 2072821)) (node (node (lf 50031738740763) (lf 125356808634426) (lf 50031738740763) (lf 50031738740763)) (node (lf 9002839869819446395028) (lf 1112497969544347668) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16846119067) (lf 6936768489915630878746) (lf 16846119067) (lf 16846119067)) (lf 3408153)) (node (node (lf 105014032031887) (lf 9371909845535072895004) (lf 105014032031887) (lf 105014032031887)) (node (lf 11658900736126696767540) (lf 1112518862144634928) (lf 11658900736126696767540) (lf 11658900736126696767540)) (lf 131956697792680) (lf 3162439))))) (node (node (node (node (node (lf 286725) (lf 3375433) (lf 286725) (lf 286725)) (node (lf 855771900802154638) (lf 6862945487022662680606) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 106115557187757) (lf 936852084572684348) (lf 106115557187757) (lf 106115557187757)) (lf 68727060930661)) (node (node (lf 9740205152083657170950) (lf 3375485) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11745419427) (lf 7084360467899201519662) (lf 11745419427) (lf 11745419427)) (node (lf 7121298999747529801888) (lf 8707655911099364409352) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 8389599349)) (node (node (lf 83418980840616371656237060) (lf 116558702215196) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 385039) (lf 720652909616037900) (lf 385039) (lf 385039)) (node (lf 1513271053890756680) (lf 8707556835206096961550) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 16980549869)) (node (node (lf 10404369013426366930962) (lf 131954281152576) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1515687) (lf 1062930883168067604) (lf 1515687) (lf 1515687)) (node (lf 138553096503452) (lf 7674692296060883664922) (lf 138553096503452) (lf 138553096503452)) (lf 3195163))) (node (node (node (lf 1597603) (lf 3473749) (lf 1597603) (lf 1597603)) (node (lf 10625756967207516209176) (lf 8855301933377975222302) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9298023808194401697948) (lf 5239505895649074839560) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 9298240007367613317292)) (node (node (lf 147336437276676) (lf 13087801408) (lf 147336437276676) (lf 147336437276676)) (node (lf 97318121824421) (lf 109959216627784) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486466157489772093634) (lf 5903624713299868942348) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1135041811574325428)) (node (node (lf 2080579607) (lf 125354929586206) (lf 2080579607) (lf 2080579607)) (node (lf 1369129474381430824) (lf 891789696731340812) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14430150867) (lf 7305757407988951777294) (lf 14430150867) (lf 14430150867)) (lf 139654890127552)) (node (node (lf 15944730714125) (lf 17046683744) (lf 15944730714125) (lf 15944730714125)) (node (lf 3825639449) (lf 1062947928685772826) (lf 3825639449) (lf 3825639449)) (node (lf 6510223393) (lf 8707709967489032486944) (lf 6510223393) (lf 6510223393)) (lf 3408169))) (node (node (node (lf 10000375941) (lf 3359079) (lf 10000375941) (lf 10000375941)) (node (lf 15235063971) (lf 9297996775047603634216) (lf 15235063971) (lf 15235063971)) (node (lf 17114341567) (lf 7305550239107557474312) (lf 17114341567) (lf 17114341567)) (lf 1974509)) (node (node (lf 96217938911367) (lf 783712106397941788) (lf 96217938911367) (lf 96217938911367)) (node (lf 6789194545579406164104) (lf 666607519627640840) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13490512009) (lf 6936696424625011425292) (lf 13490512009) (lf 13490512009)) (lf 8523833435)) (node (node (lf 18143619751945) (lf 12483657786) (lf 18143619751945) (lf 18143619751945)) (node (lf 1466419) (lf 1112473779885522958) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 8707583860102396117012) (lf 1761367) (lf 1761367)) (lf 3227913)) (node (node (lf 12684861595) (lf 711654511084814364) (lf 12684861595) (lf 12684861595)) (node (lf 4228358203) (lf 1062937480237834272) (lf 4228358203) (lf 4228358203)) (node (lf 15906676963) (lf 8707709976285125509168) (lf 15906676963) (lf 15906676963)) (lf 3391797))) (node (node (node (lf 11208302727) (lf 3391859) (lf 11208302727) (lf 11208302727)) (node (lf 95119098552453) (lf 98967590010932) (lf 95119098552453) (lf 95119098552453)) (node (lf 11806208974138999439392) (lf 7674539163777948139528) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 2023669)) (node (node (lf 14161240211) (lf 95667712540696) (lf 14161240211) (lf 14161240211)) (node (lf 846773498580074636) (lf 1112497968739041288) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1925315) (lf 7674737324360576057356) (lf 1925315) (lf 1925315)) (lf 68727329366077)) (node (node (lf 10268876937) (lf 138550143057966) (lf 10268876937) (lf 10268876937)) (node (lf 93091568025198314593337364) (lf 1112473780288176148) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14228717720) (lf 6051252716781923729434) (lf 14228717720) (lf 14228717720)) (lf 3358995)) (node (node (lf 2214846491) (lf 1135001674567352348) (lf 2214846491) (lf 2214846491)) (node (lf 35738222026805) (lf 846773490995847216) (lf 35738222026805) (lf 35738222026805)) (lf 15504023753) (lf 3309885)))) (node (node (node (node (lf 1161947396767268868) (lf 3244363) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 35736342749213) (lf 9297915704756752678942) (lf 35736342749213) (lf 35736342749213)) (node (lf 139100906021037) (lf 936857579513495603) (lf 139100906021037) (lf 139100906021037)) (lf 1639378441600868452)) (node (node (lf 110512261111943) (lf 3539325) (lf 110512261111943) (lf 110512261111943)) (node (lf 15503515783) (lf 8855464071760653877294) (lf 15503515783) (lf 15503515783)) (node (lf 6778691657) (lf 7674737322161552801800) (lf 6778691657) (lf 6778691657)) (lf 8389566565)) (node (node (lf 99516339658901) (lf 10469965852) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015240155279) (lf 738667308125552652) (lf 105015240155279) (lf 105015240155279)) (node (lf 1513271053890756680) (lf 7305631307199385174030) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 1040507)) (node (node (lf 120407194837147) (lf 13422559304) (lf 120407194837147) (lf 120407194837147)) (node (lf 1466535) (lf 806232304564568090) (lf 1466535) (lf 1466535)) (node (lf 8523620443) (lf 8707800036183045177370) (lf 8523620443) (lf 8523620443)) (lf 3326235))) (node (node (node (lf 1409359877) (lf 3162463) (lf 1409359877) (lf 1409359877)) (node (lf 88521290514584) (lf 810742502201393192) (lf 88521290514584) (lf 88521290514584)) (node (lf 4362592315) (lf 6051162634893771505672) (lf 4362592315) (lf 4362592315)) (lf 8523669551)) (node (node (lf 95118293049477) (lf 1138784) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879653543) (lf 114361222750288) (lf 11879653543) (lf 11879653543)) (node (lf 8486466157489704943750) (lf 7305577262904345001996) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 974951)) (node (node (lf 84023517438318590189256710) (lf 139648580960286) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 97318524526761) (lf 936825693676134412) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134419) (lf 8707754993589701623822) (lf 14430134419) (lf 14430134419)) (lf 3195139)) (node (node (lf 33537319477269) (lf 6641530511643681980440) (lf 33537319477269) (lf 33537319477269)) (node (lf 8120705081) (lf 806241101060374560) (lf 8120705081) (lf 8120705081)) (node (lf 15504023779) (lf 6936768495413189017636) (lf 15504023779) (lf 15504023779)) (lf 3162411))) (node (node (node (lf 1105927) (lf 3195245) (lf 1105927) (lf 1105927)) (node (lf 55528088969251) (lf 9298023796645367906344) (lf 55528088969251) (lf 55528088969251)) (node (lf 12819226783) (lf 5903624711100845686792) (lf 12819226783) (lf 12819226783)) (lf 16175177905)) (node (node (lf 927837191354310794) (lf 954870333855924252) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 19998916642) (lf 1112473779482869768) (lf 19998916642) (lf 19998916642)) (node (lf 1646729) (lf 6493992581253686394892) (lf 1646729) (lf 1646729)) (lf 17114833147)) (node (node (lf 10330428900450345598996) (lf 15302230116) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 417811) (lf 806241099852414990) (lf 417811) (lf 417811)) (node (lf 14430134471) (lf 7674584206371291693076) (lf 14430134471) (lf 14430134471)) (lf 3178765)) (node (node (lf 103914654638221) (lf 6862945485923151052828) (lf 103914654638221) (lf 103914654638221)) (node (lf 4228341787) (lf 806241101328810020) (lf 4228341787) (lf 4228341787)) (node (lf 15906676901) (lf 7674737350748855124028) (lf 15906676901) (lf 15906676901)) (lf 3408183))) (node (node (node (lf 13355835527) (lf 3539315) (lf 13355835527) (lf 13355835527)) (node (lf 6641602578041397330052) (lf 1135006073687605300) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575601) (lf 6936696422425988169736) (lf 12953575601) (lf 12953575601)) (lf 2007219)) (node (node (lf 46730922074131) (lf 117657945423896) (lf 46730922074131) (lf 46730922074131)) (node (lf 1062952877763625100) (lf 1112503466297262088) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1712333) (lf 6051198666989325418510) (lf 1712333) (lf 1712333)) (lf 1711436585663037500)) (node (node (lf 12416458905) (lf 12080382004) (lf 12416458905) (lf 12416458905)) (node (lf 101716973625493) (lf 806234503185203220) (lf 101716973625493) (lf 101716973625493)) (node (lf 745499) (lf 7674566195271317061658) (lf 745499) (lf 745499)) (lf 3178773)) (node (node (lf 2080595983) (lf 8855247889082935050268) (lf 2080595983) (lf 2080595983)) (node (lf 68723570860085) (lf 891811144321777712) (lf 68723570860085) (lf 68723570860085)) (lf 16175112361) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3178833) (lf 1335429) (lf 1335429)) (node (lf 53330676293663) (lf 94568603975710) (lf 53330676293663) (lf 53330676293663)) (node (lf 139101174472885) (lf 1062958370958917683) (lf 139101174472885) (lf 139101174472885)) (lf 139104127639725)) (node (node (lf 900812293645844612) (lf 13087506460) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 26940786663433) (lf 864790090944610356) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630279) (lf 5682236762817187397644) (lf 1630279) (lf 1630279)) (lf 7852564533)) (node (node (lf 117110136348821) (lf 11544018974) (lf 117110136348821) (lf 117110136348821)) (node (lf 104465417232526) (lf 792710503654096908) (lf 104465417232526) (lf 104465417232526)) (node (lf 131955422773452) (lf 6936714440123032567822) (lf 131955422773452) (lf 131955422773452)) (lf 140204511772862)) (node (node (lf 8043492070650799079562) (lf 13422755912) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 2023615) (lf 806241100657721370) (lf 2023615) (lf 2023615)) (node (lf 8523620383) (lf 7674584212968361459744) (lf 8523620383) (lf 8523620383)) (lf 3326241))) (node (node (node (lf 2483134469) (lf 3514795) (lf 2483134469) (lf 2483134469)) (node (lf 105563922071704) (lf 1135001675372658728) (lf 105563922071704) (lf 105563922071704)) (node (lf 4228341807) (lf 7674476113383164837896) (lf 4228341807) (lf 4228341807)) (lf 1648386740367179822)) (node (node (lf 918828891447050372) (lf 16107724912) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879653541) (lf 630578722608611336) (lf 11879653541) (lf 11879653541)) (node (lf 44535120453641) (lf 6051225687487578062860) (lf 44535120453641) (lf 44535120453641)) (lf 2023639)) (node (node (lf 14429642899) (lf 102265856147496) (lf 14429642899) (lf 14429642899)) (node (lf 106114751766697) (lf 1062926485121556492) (lf 106114751766697) (lf 106114751766697)) (node (lf 7852433429) (lf 6493947549655459119124) (lf 7852433429) (lf 7852433429)) (lf 3293443)) (node (node (lf 88521223397517) (lf 810742501127651352) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526453) (lf 891800691847618592) (lf 12953526453) (lf 12953526453)) (node (lf 8634112179769926238370) (lf 7305757420083579682852) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3309867))) (node (node (node (lf 4764803079) (lf 3162479) (lf 4764803079) (lf 4764803079)) (node (lf 10773348921001831055364) (lf 1134999473396580392) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 35738356260913) (lf 7305577260705321746440) (lf 35738356260913) (lf 35738356260913)) (lf 16174948529)) (node (node (lf 1812111379) (lf 900815592314437678) (lf 1812111379) (lf 1812111379)) (node (lf 130304007577765) (lf 806234502379896840) (lf 130304007577765) (lf 130304007577765)) (node (lf 1794253) (lf 8707601870102859120652) (lf 1794253) (lf 1794253)) (lf 17114816747)) (node (node (lf 10268893333) (lf 98967723868206) (lf 10268893333) (lf 10268893333)) (node (lf 1466515) (lf 1112497969141694478) (lf 1466515) (lf 1466515)) (node (lf 14430150809) (lf 7674638249566820237332) (lf 14430150809) (lf 14430150809)) (lf 3293453)) (node (node (lf 10537312397) (lf 810742501396086812) (lf 10537312397) (lf 10537312397)) (node (lf 138001528627387) (lf 891802894159364132) (lf 138001528627387) (lf 138001528627387)) (lf 1892455) (lf 3359035))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (node (lf 8412526040113556504708) (lf 1026930677746794568) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953559225) (lf 6493992579054663139336) (lf 12953559225) (lf 12953559225)) (lf 2056419)) (node (node (lf 46731190542357) (lf 86871887822876) (lf 46731190542357) (lf 46731190542357)) (node (lf 401455) (lf 1112518859460280328) (lf 401455) (lf 401455)) (node (lf 1679501) (lf 7674512145478718750734) (lf 1679501) (lf 1679501)) (lf 16980599021)) (node (node (lf 32437673631771) (lf 105565599039546) (lf 32437673631771) (lf 32437673631771)) (node (lf 6936804533563976614036) (lf 846775146168942612) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056411) (lf 7305649328194964455450) (lf 2056411) (lf 2056411)) (lf 3293461)) (node (node (lf 88521357582479) (lf 900805695434719260) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723839311901) (lf 936845487502917680) (lf 68723839311901) (lf 68723839311901)) (lf 1080990369708572840) (lf 3260741)))) (node (node (node (node (lf 1597575) (lf 3293521) (lf 1597575) (lf 1597575)) (node (lf 10625612834976808796184) (lf 1144008873956327454) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139100905971869) (lf 1062963868517138483) (lf 139100905971869) (lf 139100905971869)) (lf 9298240007368016167084)) (node (node (lf 1155211) (lf 1597612) (lf 1155211) (lf 1155211)) (node (lf 10920724719606218145828) (lf 864793389479493690) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1468229558448218118) (lf 6936615359831718608908) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 16980549813)) (node (node (lf 7822230218758660702340) (lf 105563719991326) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737416622121) (lf 846753699786547212) (lf 35737416622121) (lf 35737416622121)) (node (lf 6107603027) (lf 6936768483318561112078) (lf 6107603027) (lf 6107603027)) (lf 16980517057)) (node (node (lf 1286173) (lf 139652339056726) (lf 1286173) (lf 1286173)) (node (lf 9076653869361316282518) (lf 1112497969947000858) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8523538463) (lf 7674638256163890004000) (lf 8523538463) (lf 8523538463)) (lf 3260709))) (node (node (node (lf 303109) (lf 3375461) (lf 303109) (lf 303109)) (node (lf 6644080675) (lf 810740299956912168) (lf 6644080675) (lf 6644080675)) (node (lf 8523341855) (lf 5903597689503081414664) (lf 8523341855) (lf 8523341855)) (lf 7584194609)) (node (node (lf 148436083138566) (lf 783709907374686232) (lf 148436083138566) (lf 148436083138566)) (node (lf 101716705222793) (lf 639585921863368712) (lf 101716705222793) (lf 101716705222793)) (node (lf 14027399367) (lf 7674539165976971395084) (lf 14027399367) (lf 14027399367)) (lf 2056315)) (node (node (lf 1253401) (lf 11275272232) (lf 1253401) (lf 1253401)) (node (lf 1080961229026328744) (lf 806225706689396750) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14295916693) (lf 6493974571253223391252) (lf 14295916693) (lf 14295916693)) (lf 3547567)) (node (node (lf 103914386186389) (lf 774706007795548188) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953526425) (lf 936836688792412192) (lf 12953526425) (lf 12953526425)) (node (lf 7852630117) (lf 8707755005684329529380) (lf 7852630117) (lf 7852630117)) (lf 3260721))) (node (node (node (lf 4764917767) (lf 3342703) (lf 4764917767) (lf 4764917767)) (node (lf 99517145063587) (lf 95669055127598) (lf 99517145063587) (lf 99517145063587)) (node (lf 35737953509409) (lf 6051225685288554807304) (lf 35737953509409) (lf 35737953509409)) (lf 1007715)) (node (node (lf 10134659219) (lf 107214464286772) (lf 10134659219) (lf 10134659219)) (node (lf 103915460010125) (lf 1112492471180820488) (lf 103915460010125) (lf 103915460010125)) (node (lf 1794255) (lf 8707655913298387664908) (lf 1794255) (lf 1794255)) (lf 16846119099)) (node (node (lf 88520954912905) (lf 117659421818926) (lf 88520954912905) (lf 88520954912905)) (node (lf 33538661720085) (lf 1112503466699915278) (lf 33538661720085) (lf 33538661720085)) (node (lf 117661972889752) (lf 8707709960891962720276) (lf 117661972889752) (lf 117661972889752)) (lf 3244303)) (node (node (lf 1302559) (lf 963864888726962204) (lf 1302559) (lf 1302559)) (node (lf 9224227824150620029082) (lf 936838890433151012) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15504007367) (lf 3178813))) (node (node (node (lf 9740061028098481635332) (lf 3539321) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 6912548903) (lf 1144031964640034902) (lf 6912548903) (lf 6912548903)) (node (lf 106115288670369) (lf 8707601867903835865096) (lf 106115288670369) (lf 106115288670369)) (lf 1859763)) (node (node (lf 83418980732527781374738436) (lf 98966515908636) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3154436111) (lf 806225706555179020) (lf 3154436111) (lf 3154436111)) (node (lf 13893165199) (lf 6493947546356924235790) (lf 13893165199) (lf 13893165199)) (lf 16980549821)) (node (node (lf 50031738707987) (lf 131953878499386) (lf 50031738707987) (lf 50031738707987)) (node (lf 9002857884217955877012) (lf 936830091722645524) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16980287645) (lf 7305703371390492999706) (lf 16980287645) (lf 16980287645)) (lf 3424537)) (node (node (lf 7010483411371519295630) (lf 85769960816668) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11658900736126696767516) (lf 891816092325429308) (lf 11658900736126696767516) (lf 11658900736126696767516)) (lf 15906726115) (lf 3211591))))) (node (node (node (node (node (lf 155655) (lf 3490121) (lf 155655) (lf 155655)) (node (lf 855771350710796430) (lf 7084306415907579953182) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 103916399665325) (lf 1112503469786923068) (lf 103916399665325) (lf 103916399665325)) (lf 200118633341028)) (node (node (lf 9740205152083657170948) (lf 3391869) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 15503515811) (lf 8855247898978539700270) (lf 15503515811) (lf 15503515811)) (node (lf 1630403) (lf 7305757404690416893960) (lf 1630403) (lf 1630403)) (lf 8121131109)) (node (node (lf 86321931657363) (lf 117658213859356) (lf 86321931657363) (lf 86321931657363)) (node (lf 3154436111) (lf 806232303625043980) (lf 3154436111) (lf 3154436111)) (node (lf 184724396580936) (lf 6051252710184853962766) (lf 184724396580936) (lf 184724396580936)) (lf 16980549821)) (node (node (lf 10404369013426501148690) (lf 12885884992) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1515671) (lf 1062947928283119636) (lf 1515671) (lf 1515671)) (node (lf 1135026967093543068) (lf 8707709964190497603610) (lf 1135026967093543068) (lf 1135026967093543068)) (lf 3244315))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 106113677910173) (lf 900806793335734302) (lf 106113677910173) (lf 106113677910173)) (node (lf 9298023808194401632412) (lf 5460866824533992112136) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 8523751527)) (node (node (lf 17985282052) (lf 13423370312) (lf 17985282052) (lf 17985282052)) (node (lf 92919941079177) (lf 135799081689100) (lf 92919941079177) (lf 92919941079177)) (node (lf 7896134315035445444742) (lf 6051198665889813790732) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 2023543)) (node (node (lf 1677910023) (lf 131951999451166) (lf 1677910023) (lf 1677910023)) (node (lf 1369155862660497448) (lf 891811141905858572) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 14698586323) (lf 7674692289463813898254) (lf 14698586323) (lf 14698586323)) (lf 17047617728)) (node (node (lf 33537051025429) (lf 16107110512) (lf 33537051025429) (lf 33537051025429)) (node (lf 8120639541) (lf 806234503990509600) (lf 8120639541) (lf 8120639541)) (node (lf 193520556703776) (lf 7674737335355692335136) (lf 193520556703776) (lf 193520556703776)) (lf 3424553))) (node (node (node (lf 11074117765) (lf 3408231) (lf 11074117765) (lf 11074117765)) (node (lf 1017911383462019235) (lf 9371783751342576058408) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12819325103) (lf 7674485120582419595272) (lf 12819325103) (lf 12819325103)) (lf 16175177937)) (node (node (lf 783713206178758790) (lf 878297595318222876) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 163831125229602) (lf 693629112828510216) (lf 163831125229602) (lf 163831125229602)) (node (lf 1712329) (lf 7305631306099873546252) (lf 1712329) (lf 1712329)) (lf 8523833403)) (node (node (lf 31338296188949) (lf 12886310976) (lf 31338296188949) (lf 31338296188949)) (node (lf 434227) (lf 806232303759261710) (lf 434227) (lf 434227)) (node (lf 5839151175) (lf 6493992585651732906004) (lf 5839151175) (lf 5839151175)) (lf 3260681)) (node (node (lf 88521223348365) (lf 9371657643955939688476) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094124059) (lf 1062947929088426016) (lf 4094124059) (lf 4094124059)) (node (lf 15369789605) (lf 7674737344151785357360) (lf 15369789605) (lf 15369789605)) (lf 3473717))) (node (node (node (lf 13355786375) (lf 3424627) (lf 13355786375) (lf 13355786375)) (node (lf 125906229469349) (lf 1026919682630516788) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115691421857) (lf 8707556831907562078216) (lf 106115691421857) (lf 106115691421857)) (lf 2056437)) (node (node (lf 7748434236364146507923) (lf 102264782405656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1062952877965025444) (lf 936823494652878856) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1925339) (lf 8707754992490189996044) (lf 1925339) (lf 1925339)) (lf 1711436586065756268)) (node (node (lf 12416393365) (lf 102266661453876) (lf 12416393365) (lf 12416393365)) (node (lf 93091568007182266614972436) (lf 806232304161914900) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1794139) (lf 6493974574551758274586) (lf 1794139) (lf 1794139)) (lf 3391763)) (node (node (lf 2214846487) (lf 6641611578635998052380) (lf 2214846487) (lf 2214846487)) (node (lf 35738222026781) (lf 846775148047990832) (lf 35738222026781) (lf 35738222026781)) (lf 15504023721) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3260747) (lf 1106053) (lf 1106053)) (node (lf 53328528793629) (lf 837764099294576670) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100906021021) (lf 936857586157355078) (lf 139100906021021) (lf 139100906021021)) (lf 139104396091627)) (node (node (lf 92919001325701) (lf 3383707) (lf 92919001325701) (lf 92919001325701)) (node (lf 8486285992611741450374) (lf 1080959576134516782) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 178126521434116) (lf 8707754990291166740488) (lf 178126521434116) (lf 178126521434116)) (lf 8389566549)) (node (node (lf 117108525703317) (lf 138548935098396) (lf 117108525703317) (lf 117108525703317)) (node (lf 855780697969049742) (lf 806234502648332300) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1080978823360118984) (lf 7674566188674247294990) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 8523833407)) (node (node (lf 102815008776339) (lf 125357748158536) (lf 102815008776339) (lf 102815008776339)) (node (lf 1466519) (lf 1112477079225761818) (lf 1466519) (lf 1466519)) (node (lf 6510305311) (lf 6493992592248802672672) (lf 6510305311) (lf 6510305311)) (lf 3178785))) (node (node (node (lf 2483101701) (lf 3211615) (lf 2483101701) (lf 2483101701)) (node (lf 864779649745649816) (lf 837764099965665320) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4362592303) (lf 6493884492663606050824) (lf 4362592303) (lf 4362592303)) (lf 201219084517478)) (node (node (lf 112711552966797) (lf 1597536) (lf 112711552966797) (lf 112711552966797)) (node (lf 11342766217) (lf 129754385539180) (lf 11342766217) (lf 11342766217)) (node (lf 1646665) (lf 7674512144379207122956) (lf 1646665) (lf 1646665)) (lf 974935)) (node (node (lf 10671562903) (lf 11544100904) (lf 10671562903) (lf 10671562903)) (node (lf 106114751783085) (lf 936847138179645452) (lf 106114751783085) (lf 106114751783085)) (node (lf 8043744303020015894674) (lf 8707800029585975410702) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3227907)) (node (node (lf 33537319477261) (lf 7379400274593406222360) (lf 33537319477261) (lf 33537319477261)) (node (lf 3825541145) (lf 792721503333777440) (lf 3825541145) (lf 3825541145)) (node (lf 15772459235) (lf 7305703376888051138596) (lf 15772459235) (lf 15772459235)) (lf 3195179))) (node (node (node (lf 1006706695) (lf 3244397) (lf 1006706695) (lf 1006706695)) (node (lf 55528894308389) (lf 9371810772940340330536) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325167) (lf 6051198663690790535176) (lf 17114325167) (lf 17114325167)) (lf 132507057660081)) (node (node (lf 7600842271574514024582) (lf 1035935127148740636) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 163831125229602) (lf 720650710592782344) (lf 163831125229602) (lf 163831125229602)) (node (lf 2703450) (lf 6936714439023520940044) (lf 2703450) (lf 2703450)) (lf 16980599019)) (node (node (lf 10330428900450345598984) (lf 16107536496) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1482931) (lf 1112485874513608718) (lf 1482931) (lf 1482931)) (node (lf 14430036119) (lf 8707601874500905631764) (lf 14430036119) (lf 14430036119)) (lf 3195149)) (node (node (lf 10805813389) (lf 7084306414808068325404) (lf 10805813389) (lf 10805813389)) (node (lf 67624193450011) (lf 846775147242684452) (lf 67624193450011) (lf 67624193450011)) (node (lf 16443547813) (lf 8707755018878469062716) (lf 16443547813) (lf 16443547813)) (lf 3424567))) (node (node (node (lf 13355901063) (lf 3252619) (lf 13355901063) (lf 13355901063)) (node (lf 8412526040113757855906) (lf 1080966176693944378) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575585) (lf 7305631303900850290696) (lf 12953575585) (lf 12953575585)) (lf 2056439)) (node (node (lf 29139004465171) (lf 10201333784) (lf 29139004465171) (lf 29139004465171)) (node (lf 8707709976289488437388) (lf 1062924286098300936) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15906513101) (lf 6493920524759159963662) (lf 15906513101) (lf 15906513101)) (lf 16980599021)) (node (node (lf 12416393353) (lf 131953475846196) (lf 12416393353) (lf 12416393353)) (node (lf 103915996881045) (lf 806241100255068180) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107586587) (lf 8707583863400931000346) (lf 6107586587) (lf 6107586587)) (lf 3195157)) (node (node (lf 88521357615255) (lf 8855274910680699322396) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570860061) (lf 1112497971423395888) (lf 68723570860061) (lf 68723570860061)) (lf 16174882985) (lf 3178821)))) (node (node (node (node (lf 1597573) (lf 3211601) (lf 1597573) (lf 1597573)) (node (lf 35736342732825) (lf 1080958479173025822) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557073053) (lf 1062958375723958342) (lf 106115557073053) (lf 106115557073053)) (lf 139104396091565)) (node (node (lf 7379454317793297612932) (lf 10604339230) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26940786647049) (lf 900818887963639860) (lf 26940786647049) (lf 26940786647049)) (node (lf 56630687899719) (lf 5903597691702104670220) (lf 56630687899719) (lf 56630687899719)) (lf 7852433461)) (node (node (lf 6641530511650192507012) (lf 95668115193886) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 855780697969049742) (lf 806241099718197260) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 131955422773448) (lf 7305649321597894688782) (lf 131955422773448) (lf 131955422773448)) (lf 17114833137)) (node (node (lf 8043618172539944263818) (lf 138551887888456) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1368215) (lf 1112485875318915098) (lf 1368215) (lf 1368215)) (node (lf 8523571287) (lf 8707601881097975398432) (lf 8523571287) (lf 8523571287)) (lf 3178789))) (node (node (node (lf 106501) (lf 3228003) (lf 106501) (lf 106501)) (node (lf 1335331) (lf 6862999535715749363752) (lf 1335331) (lf 1335331)) (node (lf 8523341883) (lf 8707493781512778776584) (lf 8523341883) (lf 8523341883)) (lf 201219084435502)) (node (node (lf 918828892453707914) (lf 1597560) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 101716168319113) (lf 1112466082901360648) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436416009) (lf 6493947545257412608012) (lf 5436416009) (lf 5436416009)) (lf 206716307161204)) (node (node (lf 10671546503) (lf 105564391079976) (lf 10671546503) (lf 10671546503)) (node (lf 132504104607917) (lf 1062947927746248716) (lf 132504104607917) (lf 132504104607917)) (node (lf 1531287650685304852) (lf 7674539170375017906196) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3318163)) (node (node (lf 103914654638235) (lf 837764098891923480) (lf 103914654638235) (lf 103914654638235)) (node (lf 12416622761) (lf 891811143248035872) (lf 12416622761) (lf 12416622761)) (node (lf 1876069) (lf 7674692301558441803812) (lf 1876069) (lf 1876069)) (lf 3326251))) (node (node (node (lf 1543626759) (lf 3211631) (lf 1543626759) (lf 1543626759)) (node (lf 10773348927598900822020) (lf 9372080988917983051816) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 35738356162593) (lf 7674512142180183867400) (lf 35738356162593) (lf 35738356162593)) (lf 16174948529)) (node (node (lf 5570207763) (lf 900827139535339566) (lf 5570207763) (lf 5570207763)) (node (lf 103915728511117) (lf 806241099449761800) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925325) (lf 6936768482219049484300) (lf 1925325) (lf 1925325)) (lf 17114816731)) (node (node (lf 88520954929289) (lf 102266258800686) (lf 88520954929289) (lf 88520954929289)) (node (lf 1482805) (lf 936826793187762190) (lf 1482805) (lf 1482805)) (node (lf 14430052505) (lf 8707655917696434176020) (lf 14430052505) (lf 14430052505)) (lf 3326221)) (node (node (lf 12684861589) (lf 837764099160358940) (lf 12684861589) (lf 12684861589)) (node (lf 138001394393243) (lf 1112497970618089508) (lf 138001394393243) (lf 138001394393243)) (lf 6913024071) (lf 3440955))) (node (node (node (lf 22541666164743) (lf 3449251) (lf 22541666164743) (lf 22541666164743)) (node (lf 8412526040113757855876) (lf 1080973873275338824) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557105825) (lf 6936714436824497684488) (lf 106115557105825) (lf 106115557105825)) (lf 2056403)) (node (node (lf 46732801155093) (lf 92369446043676) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719399) (lf 639588116323221516) (lf 3288719399) (lf 3288719399)) (node (lf 15906480269) (lf 8707529813608332689422) (lf 15906480269) (lf 15906480269)) (lf 16980598973)) (node (node (lf 32437539397651) (lf 109963645616186) (lf 32437539397651) (lf 32437539397651)) (node (lf 9002857885867424759972) (lf 846758101792555028) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1794203) (lf 7674584209669826576410) (lf 1794203) (lf 1794203)) (lf 3227927)) (node (node (lf 105014166282383) (lf 963856088607408156) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570810909) (lf 1112503468981616688) (lf 68723570810909) (lf 68723570810909)) (lf 126459139653800) (lf 3293509)))) (node (node (node (node (lf 1204363) (lf 3342673) (lf 1204363) (lf 1204363)) (node (lf 10625756950164884652056) (lf 7084333437505344225310) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100905906333) (lf 1062963873282097232) (lf 139100905906333) (lf 139100905906333)) (lf 8855504637150434525356)) (node (node (lf 1171595) (lf 13087653934) (lf 1171595) (lf 1171595)) (node (lf 10920688686960707141640) (lf 1135009369001033786) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 12027736550504451858438) (lf 7305550241306580729868) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 16443547861)) (node (node (lf 7822230220957683957892) (lf 109961766567966) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62125695688745) (lf 846775145632071692) (lf 62125695688745) (lf 62125695688745)) (node (lf 5704933395) (lf 7305703364793423233038) (lf 5704933395) (lf 5704933395)) (lf 17047716080)) (node (node (lf 18143888236565) (lf 15435874400) (lf 18143888236565) (lf 18143888236565)) (node (lf 1515577) (lf 936847139119169562) (lf 1515577) (lf 1515577)) (node (lf 1576312652178309150) (lf 8707655924293503942688) (lf 1576312652178309150) (lf 1576312652178309150)) (lf 3309861))) (node (node (node (lf 9463472261) (lf 3391845) (lf 9463472261) (lf 9463472261)) (node (lf 319523) (lf 9297969753449839362088) (lf 319523) (lf 319523)) (node (lf 12953575611) (lf 6051171642093026263048) (lf 12953575611) (lf 12953575611)) (lf 7583965233)) (node (node (lf 148437156880390) (lf 878297595049787416) (lf 148437156880390) (lf 148437156880390)) (node (lf 12416589993) (lf 1112467182413004808) (lf 12416589993) (lf 12416589993)) (node (lf 114912455614601) (lf 8707556834106585333772) (lf 114912455614601) (lf 114912455614601)) (lf 8523849851)) (node (node (lf 18143619768341) (lf 138549740404776) (lf 18143619768341) (lf 18143619768341)) (node (lf 1080969475564880044) (lf 693632411363393550) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 2007253) (lf 6936696429023057936404) (lf 2007253) (lf 2007253)) (lf 3383707)) (node (node (lf 10537361557) (lf 6420178592157042720796) (lf 10537361557) (lf 10537361557)) (node (lf 12416524441) (lf 936847139521822752) (lf 12416524441) (lf 12416524441)) (node (lf 7315693605) (lf 8707800041680603316260) (lf 7315693605) (lf 7315693605)) (lf 3309873))) (node (node (node (lf 4765048839) (lf 3457393) (lf 4765048839) (lf 4765048839)) (node (lf 99517413499043) (lf 1080959579624177710) (lf 99517413499043) (lf 99517413499043)) (node (lf 11806208975238779568176) (lf 6493947543058389352456) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1007699)) (node (node (lf 10403094675) (lf 125357412778084) (lf 10403094675) (lf 10403094675)) (node (lf 130304812884133) (lf 891787497708085256) (lf 130304812884133) (lf 130304812884133)) (node (lf 1925327) (lf 7305757406889440149516) (lf 1925327) (lf 1925327)) (lf 9372081034554964132026)) (node (node (lf 101715631349909) (lf 11677728814) (lf 101715631349909) (lf 101715631349909)) (node (lf 64325524299797) (lf 1062947927880466446) (lf 64325524299797) (lf 64325524299797)) (node (lf 14363033752) (lf 7674737328758622568468) (lf 14363033752) (lf 14363033752)) (lf 3260687)) (node (node (lf 18144022454295) (lf 94568469757980) (lf 18144022454295) (lf 18144022454295)) (node (lf 1126003273486450842) (lf 1112503468176310308) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 15503777959) (lf 3195197))) (node (node (node (lf 9740205143286557491204) (lf 3187075) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 6912598055) (lf 131952938975328) (lf 6912598055) (lf 6912598055)) (node (lf 12953526449) (lf 6936768480020026228744) (lf 12953526449) (lf 12953526449)) (lf 1728691)) (node (node (lf 83418980840616371656237074) (lf 102265050841116) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 385063) (lf 1112470481216372748) (lf 385063) (lf 385063)) (node (lf 114363102445710) (lf 6936669404126758780942) (lf 114363102445710) (lf 114363102445710)) (lf 2072813)) (node (node (lf 10404224882845128286226) (lf 138550948364346) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 93696104730989123072213014) (lf 936847138716516372) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 138553096569036) (lf 7674638252865355120666) (lf 138553096569036) (lf 138553096569036)) (lf 3473689)) (node (node (lf 720663361889681550) (lf 1144000075715575836) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 11658900734477227950108) (lf 1112497972228702268) (lf 11658900734477227950108) (lf 11658900734477227950108)) (lf 16846266603) (lf 3227975))))))
set_option maxRecDepth 524288 in
private def p41537 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e127bac04704e53dce1dd84849bc315942fd8de10be13dc62fd85f90b5a17827b7c043057609da7b6c7431ed722043a74f69891213aa7b3c5310ac93bd60f88ef49e73132c28b47ad9e721eb27b2c061008202427b1cf1b0b093d762218f5d04093d861de8f4102e13c8e22d8f2287bb0d4422483dc9ebf0d441ee4f5d870e12127adc78301fa21fc3b64f5988b60ca27abc15d04591f063f387c09eab1494340486590ca198a7a9c18500160b327a8c0450376037c08f4f4f878e31927a6c01b04e13d2e0d18cbc9e9307740664f47803a13aa426c84d1102205a7a2c5310b0d1dbe3a1808791021dba042c087000202127a1c4c70a2d3d061c984849d1b19447464f3f90de1dc279ec0d503093cee43a88329e7321fc3f74f3785020c421edc35107b53cd610e8f338f0621fc3c74f3180c238c2797c061007e0252796c1c31e5715dc2c247958fce1e52066c09f01993ca622d82229e4f0fa41654f2585d609c2791c2eb128d3c861b6839c9e3f035407d4f1d827a046278dc6d307b53c6624586809e2f0bcc19447df91021f7a78ac3bd09093c4e1ab82589e230db408e4f0f9c4a212a786c15d01253c2e175894e9e13011c1734f0785e20b22782c4ed1d191f8e42c87e29e071f9c3ab4f01827a01fa77fc1a901511e4e42c87929dfb1eec1944efb8f5a21fc3dc4ef9813e3bac00780c89de302747784ef781423bd606f8e4a9de7027c778c06101913bbe175826c9ddb06bc0544eeb89ea027c774c1cf01653b9e01580a69dcb1efc40e4ee38a623a5a770c1d104693b7e0d28e9e9dbb0d5c1394edb8056020276cc1a11d8a035474c478990b21e2237ec54103ae160a379c6f30dfa1a0276bcecf014d3b56237848107393b4e26984d91da30d541a980269d9f37a43044ecd852e0942765c3c712891efe41887be9d2f00dc74b4ec9803e004c27b80b89d8f0b0c0b180969d8b00cc0d580a49d8707d40fb839c9d8300cc0558de90c0d0f66418885086ef0d44203837906ee0f64024825f01be009a75fc34f021a0ee41bc4eab86a23aaa75ec07f1d771d6443f87409d730e1c1c182069d6f204c2674eb58fe2205a759c0371d63029c757c5071d5b1d5c3f3881e9d5711241ec4ea9814e1d44040874590de1d12753c75b1d4b22044264ea3857609b21e8c34907a1225e75182090142027c0ff88969d47028404f81e503d233f2750c56d03da060274fc0d503013a5674a80a69d3b1d6c3f8c8810fe13a6e3a680a49d3306046f7874c9d2f02942478e958eae1f9c3fc4e938ec20302446cdf301791fae3f587ed11193a460b280928fab223c3ea46bb8d521aea008c01f0022058408c4e8f8b8a1a02739ce7306c93a36263850e9d1705ac0494e75868e1a2c73a4e8982d608ba743c5390d0139d635483a71ce93a1608985809bfb0a741bf8dfd0f451f2634e837a8e7b1cf43e44365868e0d92411c88910453a0e66384b119913a061a78415076a1a741bc4e7b87621aa473d47cb9cf20a8a3d4c8610f511cfe1bf87cb0e7e21c435c47e98fd221d643b88749cff053c3c0887a86fb0d3c1be4e7d814239b61a88e6c9cf70a8c35c8e798f52218443c4e77869e0ed41bc4e758d720d8c739c7c510e5080e2a0811e83ff07fc1c982028e77146c39d88270a6d39c610f874f11021e42737c73d0fd51df63be814e9cdb10fc1ec484990c22122431c73f10c6198a3e2c8890f8939ae39f87cb06fd1e9e3f488770f4d211644788449cd305341bf8dfd0ef11df63be88770fd1217e430885e9ccf19e41ce4e65875e0a8c0a787a910c21dfa731c6a106f539860b580969cbf12c457047818e761e0272ec4b118f5396e1a886b10db21a0272cc34f06ed0dee1a7837a9caf059404b4e55899a0252729c845111e1e8a18acc35096230ca189c31307220c52728c161039608d2727c243051d39363fa877390b21dca725c577032939260f981ef0332391e1a883db0cde0e721bac34f06e9273e4e78a3907d62902722c3510da60f7a721c35107b139060e38e3f813a01140594e3d88fe11b41ce4e3b813a0b8427b8047016938e64278e3790de1fca71ac4f5008a075405944a9890e12a2719c2d3016938c604f80ca9c5f00d4716c0a7064e38ae3a788810f7538a604f80c9019602540498139089a37861df8de09bcf02746f34e279c46389643f87ac9c471d343f7848f0a6202ac0ce85869c43029c398c7510e621fcc2484e1f8b7e12423dac5bf007a124239bc7370f6938760ae81169c37193c28a4e19807a124412b8e178fee1e7e418879e9c2b1c1434047af91021eba709c2fb017d384605f8deb9bd61eba707c4fb0a25379601a8de5014d383601e82970966382e02a80809c130bd41644e0780360054702c2c10129380e44488648ff721fc3fd4e018c7a181a6ffc36306fe1f0c6fec88f0f9537ee15980949bf31eb443f874c9bef016c05f4df5857602526f9c74d1be321fc3ac415782ae0e726f7c87f0f0537b63c28deb91021d6a6f4c85110621d526f3c4f10169379612a8de38ea21e6e437879a8d1f13ec065451989ae137c28845178a2e134428c410b8d1e1baa083c1070216009a6f0c6b305060e726efc431042a118a6eec6b11bb70a2c2f04dd98aa204c42b24dd78b52170a6eac2bf055a0e72132c3a107ca117a12dc25b04ca009a35bc6a90d6d) (q (ReplayFast.packedGroup 6 0x374431e886d1fc53f9e0b5822c9fcb013c7c34fe39b863f8624182309fbf013c7cd4fcf809e02fa125cc03180e3f3c693824b03e2361443f8d5b1fbe3b9c644815d1eca0abc76183bb1ca13f7e1258fcf1a4e07c47de8d849fbb1ddc3a64f578b321dda125c86d04963b9c0538c8900663d5c6ad424b849637443aa83d904121824303868d05ea3f6e42d87bf06520c9c319843307521afc23087eb8fd61baa7ecc4fd00da033a7e7cfd11f9e0774125874d1be23f327ebc0df02313f3e7e78fd58eb63dac7e84fcf9fa23f54125886d0eaa1efc7e7832908a63a227eac24b1fa721a46444fd1806e029a7e7c2f304953f3617980c09f830bcc1654fb3910637327d0c6d908960f6a7b1c1ed1d423c6e00380bc9deb0bec3194ec7898212a2724c4fd00da03223c1c19d0f0538ce3e985330cc538a62b687769bb30bcc447c0bf1113002416448879be2220e1798df691033eec6c2487f83ba21de2b682aa90df20e4375486d8396356c019819d1f8121ae6f88869809e384a433c02b1f4121961a88f6290c30284724485980c238a242ac0371c41210635a8dd8855700cc155483580823b1a35cc09d1c65176e35685da8d531aa435c454b8d5e152a1b1c34706c50d9e1a3836684cb10b4132480f83663bd23f6c3511e351d9e3f687668fb71fb43ed47ab8fda1eaa3f3c877101d1dae43b876a8e731f9c39c47b78fce1eda3d0c7e70f411e363f3878c8ec71f9c3b147cf91021f3a396c8810e591e6644087988ed320d43b44827906a209a403c835100d20fe430884090772224432473391121cca41cc889110d20c6444883e81b7223c06d480b9062202a3f2c8310fc91b2e42c86ca901321bc404412d90de04b2397c86f0e5d1ffe43787fe8eef21fc3bb472b90fe1caa41bc87f10a920b643f882c8d97220c365466390da198a408c86b0cc5203e4338662901b21a433145ab907616aa405c8390b55202641b85aa899f203c26747d1901a133a3e7c80b099d1f3640884ce8eef2024267437f8fa20dfa3b5c7cf06fd1d963e6837e825b1ddc09640db8eca036a3b4c76901b51d9e3b580da8e671d9c06d400d8e660032396c72d00191ce639c800c8e6b1cd4006472f8e5e0032395c72b00193a660da80b309aa0652725c0a11c95065e0508196832702840c94199814206620cdc0a1033512b624384ac894b121c25240c7813e031a067c09f019d0f861a883e087bf0d441ef47158d621c520cac0a1032914be244852e816f027405b40b9813a02e2058c09d0161039e1aa80e686f30d3c1bc4ddb8d66376a2f0c6b30bc112ae24384aa894f121c25345b5891616d2123c353048d032604f80c88d1f027c34740b5813a02d2059c09d0165154635a85509c6b13ec77947f3813a38d2125cdd10496338427a81cf1dd200a40238db70b7e181c425884f10fe21bc40487f3099e124c2b387578a621602125c7571b9a370c6038c030496027c03684fd1c62032418581dd03e23b0c6c2847d0ada3a6411a816902be32246ad802b055706941554e99833a072c6ad80330557035474c80aa84971d5c6e68dc3180e300c693824b033a3ecc7e68d5b034a0aac6c24fcd80ce05740208fcb8986024a7d9cfb31a4d3f261ce815f06da045a7dbc7f10e853ece64487598056013c053874d10fe1d647cdc305017d3e062ee868090a33ecc24747718aea3e023a7cf9b014d0ce67d4875a84971e0c428824a8557130c0b58099045a0af415581f303de0e72125cc89009e00ac052874d0e9e1d4443f888110de1cac3ac87430ee202f40ee8fb71b0a028472580130042034406f8d5b03ba242c006822d046204f419c833700fa03ec125835704da36da7dbcc89009e00ac0528f9b8e9a21fc3ac8f8783da02f2428c4c31f0d1e0e0e58d5b006606e46c280d5014a1d3443f87831d411d5e6e18dd11f3633847db8d271f6237447cd8ce1180e300c3ab819d10a2032c6ad4ef5813e3bd2065c09f1ca205842a0847d045a3b0c035830b01963f0e26884dd0b0121460ce8c07180606947e38d848eaf32247cd8ce1005612cc3ab48138616393a3abcf9b19c23f0c05587550eae20c43f388510ff2204c2478531099e18242b386e10b053f1e04f81f11c9608c400c80e308d611f40638fc586160e7242dc83110b53f0e7cd8ce11f8306e46c28fbf81563ef63ab87e71f77204c2b684ce9f73092c07d4f9b9dd23e547cd4fb79b8637447d88c01180a322401584b31f563ed67d68fa991023ea27d9c0f500fd3e6e01480471f3632227d8c4cd1f0d3ebe02482709f5b016c3a1875b0ffa01fc04080bd017e126c094843904f63e827d5c0370b7e38827d4c74f014d3e9e3a1875b00fe02f409e81dd04593e96031806507393ba604e84f51dd13e8e2668c889f433b6c03f8dfd875e37f27cfc6e11f3b159c2bf4f9b896636dc7ccc5bf1f2f124471c86069f2b027427a81cf007e02ca7c9c4b11f1b00dc7c685089f2301fc3a5c7e70e953e3e2a2813d0ab93e3640b8f6b01493e2e25a85089f1320c4428860c9f0f05ac04dc2c101330264007809a9f0b015476d4e0386fe198c70187cc84ef0ae41ce426f84ee00541374f8383f20e727c0c5730d013dfe26680929efb0b0c1ce4f4b9efa06bc7a54f7d999206a46b64f7b85963de639b878a8fa70dfc3f687d29eef04f42b247859102) (ReplayFast.packedGroup 6 0x4643518e58a1171a841be507781aa0694750506783ba392a800c64d0dfe18823c1c783014d3c4e11d900082a33384644907702a2419a70ac531091a3c4c090487fa11609420a8c09f0282092c6018c0709e6054424384fd00da12a425385dd0a9a21fc3b887050a7e162243fc4f309d616142ff8e1482d31dc434085ff09d5054612581511b8600ac0a08c03180e373402a84b320d236dc2e6887f0ace3f747734151980e300c125814102d213f4036908f1c9238c46db81dd03ee07d40f882f1061608ec1ce8d85059211f42b687b30f123b7c0a88d5a82d3373402a84b302d142662db8490a10f1f3c417506799c2349c83b8c8920ce42648438dc2a133092c2798c89009e05046018c070c9241f4773874d1be23e1c2c085850a7214fc37a8681212f17742f84f878aee3e1c6c25095848a17742da509381c214ba848c02104e1419e6708d2720ce3732847c649211b173415a85fa9f5f3ebc1bc5077898241da845c35702430484009811aa1133b9c7b68edaa10f013c179904d017d42160b68234a0ff1bd4340507799c2322483b907f1a4d420e42388310b853da6279861b0e0a1bd43b88f690d0141fe6e68055095e00ac0b48dc320fe41a46db507f980e300c125814120fa3734257887f0ae615dc6c2907f1ab601242a0816102320374840c5510abd41fe27981a51d2e14c437f858890ff13cc2c285810e0a1bd42988539091e1a043f785fd048a1fec83985b482d3301c601824b028200ac0658fc71ab6361406a81a502d236dc43f80ab045a1d343a8813d0e561d1471b8083049a124283ec4f30b9617143b885850b021bd4743507b888e1fb27c8cfef1b09200e7c8880282d30b540b450799eda029283bcdcd20ce3382834ce0d1eda3b9a833cc8920aa41363ad90479ed63b9a3c1c8870e9905060e787831a4e33840ce803701561d543a88f030e6e38dc0a080610496180c6008c051d6e419c17882c9047636dc021904d1b86411c83450678282018406381f10ada36123c1c78319c1419627990618dfe186a6ffc7550e9a1cdc6f8888e910300d411d90608d2b1cac74d4141839e22046448ce120ce41940ce802b01561d4471b8f3f0eaa1cdc78184fd00da38c4178809f090e092c6008c0505960b24005823b047e13cc0e581b91ab636141e6907709d618542bf8531092603f4081814102921a546ff50778ace3ada832cc8919c206748328d26a0e7175424e50679912373402a888119c200ac0ce824b0c06300460284b301561d543a88f030e6e1d1471b848f092241cc6e18e0d20cd41ce12582d51b6e08ec83950758f62035439750738eaa1d3439b872b059a1ddc0be81b91b0941be6f980aaa0d71ca439386cd0e29112e22586d90e2922066448ce11102370c837906b1a4d3a3e2e58e8ea0d733848358dcd039606e46ad8d8510fe3922838c6ff0e5141be6448ce11102370c0ce802b015641b6435874ca0d7067401580ab0ea238dc3a287550e6e3c0c1258603180230142598e0d20d3123c24890678d260bd47048eb70596090428e86c920b7170c41f880c91030674644802b01563c0c82d8dcd20ce349c72481f11101419e0ce8c8920cb00ac055874d1be23f7a82dc19d191200ac05587511c6e1d346f8824b1806301c25984910b6e4154693864920b6212626884df0c3d0dfe424837ea0c737e4164506181561d5482fc7371c11416e324905b057e0ab476180c9019a01a482ec30d0739416e1a1833d08d6089c23e830b20b30324034839ca0af37c482ac3051bed414e3fa87730205414602a84b30e721fe4247504f9f6e123a826c04300c20acc0b58090a09715b475b878d030105a62798649056a1734312834304de1c1473b415782d2055a824c7f91e060292823c4af1d15411624787fb0fdd410e32485cd0c3d41062aa84aaa07f14c407e503d808e0b4c058503b85760242814c5bf0476182c78782c89fb705842b2424b9ba2092c67090291a4e3f6c0f88d850ada077477587f30052011c6ad8db7207316fc06a823b099e3adc3e887890f4238dc0c0825701f2124a81bc789099d40d636e83dca06704cc09b8026a06337c405e50299ba2092c6708f95191200c402781cf09ea3f6c0ee87f30166356c0238db70b7e08ec814902f8eb602f2816c1f310ca0662815c6e10c1540a63cc87f10e5a095c0788492a04f030c6f582c8a04b0a44193502384760b22250c593094140860338026a03f039c013501d8c72181a80dc7cf0eb602fa80cc23b0e723ada80bcfb709213f061798e111f81405626880b2a02712cc247501182d60262807c777109540362ca86329fc7003c0644fdb849633847ed8d271ba23e547f18eeb1df2322431e8029008e13f46db8dcd0b7e12cc7cb500b859240263db8eb6a00f120c1194fdb849633846e882091f2a32247f182fb10d21d6c3b08ea50c7a1824303868d1fb53f8e1258ce1039e3f8a802c4cd0ac9400e41d8846836706cc7f75001860a0b227ffc4fd00da0bc40674ffd8486009a7fdc1b31fad3fe673786629f9301247e44ff790b618c27fac63110b620027f9c043056602427f8c3c305993fbe06f81949fdb32247f5c02b0149092e1258fd082a3054411a424b84961d346f88feb1a4e07c47148d849fd707747f48fb11f9a370a7f4cc8910db013c05e415182a2057c1ce424b8496))) (q (ReplayFast.packedGroup 6 0x38dc24886930b763c0475b823b059a0b242b4856b086a0f443ed86629e0305046d190e70aca001c78047c78526373408d8d2700da13f4253854f090e027c67081411b46300c6038db70f8e06740d081ab1b0a356c2bb85410092037c7f78119004e07ec0b3824307391f1e6708db70526373408d8d2700da13f4253854f095200ac0a08da3180630046028c071d2e0294298874d0ea21d4c2ef8def0e8a3cfc71b879309221a4c871800700a2014c8738d850f8e356c02481bf01be392c08c81fb02ce0e723e3c14501f602141d183630f861f1c73587a903d60a7422b821ca1cf0794872c56d0301438e7bb807e852712cc14950dd8c163ee6370857e86e73ee439542938282368c670811b1a4e0dcc8348fab1b86374432484f30526015401580a50e9a1d443fd87451c6e3e1424882910b6e41cc2fa43738236349c04f8ce10282368c6018c071b6e43746c2857721c606740d58d5b0a82012406f8fef0232066408f81fb03f2059c1b9839d00d6090c01384890916134c34086d30b0d438e02a802b0282368c74b80a50a621d443a28f9100fe356c09e80491fad43766708055005605046d18c01180a068474b80a50e9a1d4478187fb0e8a38dc7c884910d2643746e885b921be3ada83cc1ab20f23e42788c1671e213e8e2f085f29f0707ec7c141e383c63e8a870c19903f61fb286fc56f0ae2436e29b90b3904e20421e7d09f09d5078e644811b1a4e33840a08da321b613cc0f18293833a06840d58d851ab615dc06f8fef0a8206640fd90b283c7322486d8055095e338401581411b4630046028e97014a1d343a88def0ff61d1471b8f911f0a01fc24883af02861a4c86e85bb05260934395851f0a6e208443180db1cd615c40f183cf0305437634986030936127428d85a90a6e170c41f8824a1b712bc0a08da319c2046c693809f1806301c6e890db033a06840d58d851ab615dc06f8fef0a8207ec0fc8fab1b6e012408c8167073a1604035824309a6009a86dcce11ba20154257802b0282368c6008c05014a1d343a88f030ff61d1471b8f911d2e124434985b90936146c29b882110c615ac75b50d79be24302799cf33043d43560278fd2a197066c1e190c9859a37e405443a19bd6030208dc14101760e84864819d19c2368c0d58d5b034236142bb80df1c9642d40cc84490a8208141c381550232046c0248e58a193435467050c39be207a485b48059fa6087c3c9875e87433384865804f191205046d183a10e6b06740d081ab219236121d0cce10e6a430c6e890d70282368c865804d03d2013c644805700b2001c01b8c01180a02943a687510ea637c479f8793018212e440282fb0612370c73582c10742356c86cc0411cad0e860a3821d074203ea7ebc1bf1fad435e865804f191205046d18fab1b6e010c86a819d034206ac6c28d5b01be431286ac1411b4607a4869c037014a1d34868cdf1216d432e01b90cb014d433e038839ca19b078405e50cb8e9a37c40a08fd31b4543266ad90c781be0104862c54102ca0462861cce1006e0ce40a08da32183016c7e950bf80b607840d0906fa0de02f285ec6290c0d42ee2ea85f6a1730aec2fb4fd59faa3b1285bc305018142d627987050a86161a859c7ed0b0d1cd639a8ce0a163161c0cc90a188921fb2849c14511c13fb684986809fab3f543a64fe9833a02a27eacdf11fa707a405e47358e6a3e8e2608dcc9f0f013c03f4ef98e62029239ac05b0e6a3e1c7d18d5b1faa3be27d1c4af0282368c01984cd19123e460a2807e9f0f05046d187430e823dac6f88ec51ab63be60a08da31f0e02f40ee81e11f211cd62578fa3033a016c0a08da300ea00ac7f6874d0ea237c43a28fe900fe07840a28d85037e356a125c7cf0eb5054601f80b28283092c0a0815110c23f4c6938eeb001e3be439a8dcd20eb13f47248e31095207dc2ef83108e6b092c0a08151215236dc27b823b1c82356c77580131f2a322485088611b86015425987351c96361483a8e089df3130425781511f2a322412584f70282373402a87351df208b426e85590b011cd6125814102a242a46db84f7047639046ad88611b860a5c85081dd03e2361406a856d0e6a1cb4397879f0e861e1c128808301e60602075c23b04a203ac3974fd3849605040a890a91b6e3f4c857c75b215b1ebc78950a989ee0b8402380b8a143092c0a884f7028200a401780b905c236da7e9c24b028205444308dc31f2a3f4a430c4f705b602da0a8c15102d621827d9c7730ea521860a890a90282300c60388611a4e026416182af214121860a8886119c200dc7d982bb014e1d346f887550f3e0b0c1488541049613cc6db814102420d5c72c82510e0a00247c3858690c305447d982af0586356c8568dcd19c200dc053874d1bde092c2798ce10282300c603907d20ee36142bb85810b0a14fc29c86f50d02427c2ee85b50042218472550ad82a242a404d8dc319c240b601b87829f670544854809b1b86338401b80a70e9a37c481680411f66025a816cce102a242a404d8dc3006e029c3a68df1205a3ece0338fb2a05b05448548d5b012e004c6708037014e1d346f7824b09e633840a090771b0a15dc8168e4aa15707b415550a9899a054281dc0432075429e0f680c0a14b097401350a3822e1a8c08c50a19d8608b284fc5ff213b17f4340509b822e) (q (ReplayFast.packedGroup 6 0x44c6148833ca25f38342df9016a25b43fc0c0512b807a16fc249512980b602f2893c54f094d4496018848f00fe14c478e4f0782361fcc7835123899a0262890c56d0f9d447e1cb8204a23b09a472c511b9de211347985119833242840ca5117857609ca88ac4c310b313f403384a910b2129a87ec03f21f943fe00582c89e0f046c783803f21fd442e27a90fca2130e9c35450f9872e0c42783cf072216005c007811b09ea43e4644809d1806301c25784b31b9a13f425484a70bba15348848d85221f070c2bb9107a21e13aa783c11b2216005c00984f521f202748838dcd09fa3c1c6c281c30aee30066008e4a9e0f43e48838dcd09fa442c00781411b46356c6448145007643c43c587870e6e1d1403f80091e0d441e08d84f50282368c6ad8c89007601547c887430fe2441c3a18c8900aa046c88580471b6e356c01d80d5222708ec396510da21a03f2888c4a9094e17742a6910f8b0a160434d86cf0d014436003807ea217046c87fc4f521fe44266ad81411b4643c47ddc78d1f753c1e7838e30a20f36140e18577220b1604880c531091d43e664491010026003c69391051b9a046c27a804f0282368c6ad81450076300c60390f91b0a070c2bb8e4b03320774224886d0eba1d1403f84af0b02161410285390a7e1b4c2a786810bba12aa882c04f0282368c6ad803b023612cc7e28f911b0a1d040e18df11c9607744365101823613d4880510388920662880cc891a4e046c87c90ff9b0a43f60e180b2a1f70c14708ce111e2543e60a08da31ab603540f0886d21eb1d6c3c28ea08dd320e437450f385b602d2875cf131bd637da817c63110b61d827e2c02d009e3e443a08df121993df60f0886c9caf03c412b4df980b60784396902e99c30a1c2d982468e6b16fc70041e38476382208dcce103c605046d1873502351f6671b848e82371f6408d80df03c601047e2411b9b0a395c6708035014a1d346f787550f3e08ec72b8ce103c600d408d8d2700c205046d18df901a2439a6fcc04102ca15042668097023a0a441ab82508fb31f6472b823b19c2395c01a811b1a4e078c0308e31015637e478347d99ab643d467090f31cae43ac3aa874d0ea6216c39b879311021f626e8c2af1ef9370e0b7815b07391f660f184cd1ba2046c69381731cae01840a08da31806301c6e182c10c92381c04c813d02de056c11d82cd05923c1c3bb84350d92031c1a083d103ba07ec22987d9073a088442f828f0b1a190c2ea862ea1eb338426e84d11cae00d42df80ab0eaa1d441ec8e37092614c486e50eb99c205047628da29f8b06fc8624f6981923f147184f2587720de272bc1e31b6e010c08d8d2700c243ac87a8e570282368c6708d5b1d8a1d4479f87550e6e06ac08d8d2703c636dc6fd8dc3006e010c030809f1806301c15d8097027a056c0b78f250b9a43dc87d90f9091613943228f68a1f3046c69381e300c2027c87c50fb83c6010c08d8d2700c2027c26d90f9804e432e11b8e089e4b078c15d85770282368c6708d5b1d8a1d4479f81ab0086432c87b8f24a197078c15d8ce10282368c6ad81ab0086173c1bc90f921963bba87cc0211ddd3c9679290cb8236349c6708c03180e08dc121839d03f6432a87bc02101a209cc1ab80faa1eb36dc87590f303c6010c08d8d2700c2395e15d8e56a1e705046d18d8519c2068401b80a50e9a37bc6ad90f181aa439a877c6ff0b0943b629e909e9fe701847f950eb899a078a874c54509313f162268fc49bf7010c0308dfa9e0306fc602c0df033130060fd82b989d6066436d83da85271d0c7b58fea84c3098401341e383c6322408d8d2719c205046d18c03180e0a4c6e684fd00da129c254854f057206740d081ab1b0a356c2bb85411fde07ec2ef839d02ce159215ccc8903c60a4c6e684870236349c03684fd094e15342a784a919c200ac04f8c03180e02943aa8f030bbe0f643cf8fbb1b0a15dc15c8c011ba213cc275909f047622042e587050a7e1a946e183570c92094414885fa9803300c60385bf0c0e182c31c863d0dc2370c2f1ce3d0e510ae6670811b1a4e32240f182931b9a01b427e802b014a3c0c7dd8d850952177c6db82b91ba2423c7248e3103f60c4215ccc8919c200ac0a08da3014a1d4471b8f3f0e8a1d346008c050eee15a42b582b90a6215042498d5b0b7216f40a280fd020a218c00387c300fa0f3e1d18362857336dc670811b1a4e32240f182931b9a01b427e84a7005602947818fbb1b0a15dc25485df0a9e300c60382b91ab606fc06f80491fde047c0fd8f20857336dc670811b1a4e32240f182931b9a01b427e84a7079e00ac0a08da3014a1d4479f87450a9e03a40a28f0100fa001c07e848d0bc6159415c81709e0305046d18c89028a33841e7802b014a1d343bb856b0ad236dc3a88f3f1802301414885e3091a16e42de810510c60e8c3edc7c306c5178e64481e30526373408d8d2700da338427e84a7005602943aa83d9095217742a6854f0bc640742fd45e3828203a46018c070b9e178c340856502e20ef437887288f8f07942b68ed8879f32240f182931b9a046c693806d09fa129c2a684870282368c670809f1806301c3e387db033a06840d58d851ab615dc7d58dd109e642d41e747db9912078c3e38ce1005630046028e97014a14c43aa874d0ea23c0c39b8def0e8a) (ReplayFast.packedGroup 6 0x29a3a7d13f1f15032e257811b01961d3c63f8cab005200ec01e8c5318ee075470fc2d3017132ae63f8cab1c6e2064881916718d932ae24885b70d7231dc70f8cab1915440e0e78ee90d7221840148c772206322a8a9c4510e2942768a184e720c12ffe297909c8e9f12bc618803702361d3c3308c6c8e9f00dc3a785310a82123c8bf8c528e9f029c3a687770ace16040dc856d18c1032e0658031095e1d3c6e0915317fa2ffc01886b91b6a375c6e782db0c9232ac2e585c50ee21bfc31091570afd32ae3248caa9baf375c70f51539b82368435c8db5039e21846e791039c3e16fc3fb87ef07b21ddc305856722b941460e180b69f8f011c7754fa98b0216242b386e1104f1ddc42586088d73011c35c474f895e1d3c4138dd79c6e45b2413c05500621244247869322ce205c40a88190ff61d1424e849b1f2201fc04086ad0b52146c29b814b04fa209441387a9053a1f3c11d856b0e560d344084cab85b61bfc3124b73847e09fc164474f80aa12bc3a78d99039e32ac018848f0a6216042c4856716e61bfc6e24b738f9e2dca3a7c031095e375c3a780451c82075405c82db05a6369470f8d909baf01542578cab8fde38dc3fd8819093645f4283474f80aa00c4248848f0e9e205c40a88190ff61d1424e849b00fe020435685a904fa375c6558fa89baf0ebc247851b09221a4c70f87cf053a1e9441185370ad603b441d834b0e591d3e018848f0a6212447c591751bae1d3a7d4cd3f22c635726ebc7cf0ace15fc2c081cf22a532ae349807f01020ebc0768b778e5a2c8611d8b1d848208fc290474f8c7216dc02a87430ffa02048c1849c8197032c257874f19be01545908b1d006245bc7c8807f195604f42a08b770fe21244247869322ce20543fd849d093616a428d85371042218c6acc56b0f9d2dde3fe849b10a315142af4831a2063fba3a7c031095e19867d480da8a430a7441885c281b7205c8b340cb8196370466b84af16ee015406d8d5110a23e2c8c086391b8a01545f58be7006212bc3a187fd1f0a01fc24e8291029217546eb819d20fa17ca065c4af0a42337c6d086611ab22ff45ff80310396150406585811a4a15dc027874f1b0532e619c80bc8cc32ff45ff80310cc2205c4288f6b009e0294692819d034a3f1c6c146618a1218ec3bc8dce8a4312bc3308520993b072c06546618a82015406d8b23163e33140e580cb0b0232742b38577197207b432dc24b0179036e07480311f52015401887430ffa01fc040849d093604a41d7814d0d5a1dec06d88230696196c1a686610a6e41425bbc031014e3dac5b9c81722e91dfe0dc8fc68ef319248bc4521806212bc8bb8b7719562dcc7d480da879b139c30f40db80aa1d0c3fe807f0102127424d8129075e053413e87790efe1ea414e823b014e1d341e6872b0a42036a8bbc055006245dc8bd8817102a206442887f10ff61d146718491093a020432491898b6e460e2ea82910be545ee8bb8055006245ec3f88491091e1a4c2988533230233148c18cb9230f06e48c2c5770b01460e5908b1d01aa1cb411d82410b8620f443185710f9d46067b58c88a2f73e2c02a80310e861ff403f8081093a05248bd8dd701ea123c8bfc7f91e0632228bec58b0eed45ee31c8cc519c645e624190709baf09f40528e970ea214d40768e3722b2124414e8dd7106320c43d2517780aa00c48ba8817102a206442887f10f9e1fec3a28b1d1642331470f8491091e159c24e807f010216e42de85310a66052413e8581053a06e43d18cb90ae2218a8bac63b1f1545ce273858090a300c440b88191ed61fc43a28851014945c62d28fd3229a141a7c8c02d1f2145be3a2916d9032459a8b5c5390a7e427a8b4c1bb1fdd459e2d28506a2cb451c2835163839e21828b0c5770331457e0b68159073945763708584a06340c43a04ff19fe206621e6c02b00aa1d543a687510e6e1fec3a2849b093a3e141e6807ea13b189430f86cf21390f36094827d075e05343bc877f1cd61ea41e6829d22b708ec166515984761a528abc539213d455637f858509ce186a8a9c6ff1b4945462418234a29f40c440a514d8ec6207a8a5c777102937e606a8df8a29345043d0c7a110a5451e3a5881e8e671ccc3b2514580aa41e60159078a2871bfc2bf51418476095289fc7ff103144f640e8508a277181c89ccde9014d412e75680a69e0f03548254c898066029a0a0cdf10f71046e08d84f50282322408d803f1e0e06740594dcd9b9a3c4a888c2f31be238944448e12a20b00f43d68e1e9d3b1ebc7044dcd8e6e1d840f480c09b47006404b4d85870e0e0c1024d5b8b6e3b720a0c11b09ea0502693c56d2269050608d8f07033a38fc0a04c0785ea0b2a601c5410b0105060a08da31e0e356c0cf8d851a4e37342bb84fd00da121c08d809d09d63c1c0ce8c03180e13048884dcd9ab605046d18dcd00aa12cc0188f910e861fc4783819f1b0a15dc0ce91049b6f00c4259886d1d3a1242693cd27023644e43d7913b008e36dc7898d26a2773c1c0ce80b3023544e602781411b461d6c7e9511d8d42447289bc0dd073944d611d90091c1144ce11d84910f5a0b227fbcff70f9944be3fb87f90f3e1d2c12a80090101061681b81849eff12cc018912e9ebf05947bf46d38da63d7a896d00f0e691e3675b878d0f6e44b270bce1704a9)))) (q (q (ReplayFast.packedGroup 6 0xdd41be83b50d3a27641f489e4830b0f1c0c252ed81be064a7fec48700e23ff2975c6a302263c92974c3b10d514b9e36186eaa5cb1b8439152e388861df609c8206875704941d5877d22e94b863aa80a6a5bf0f84223833aa5bb111c18752db8d0a1aa296cc69106c94b5e1da92d58d3a3962969c10d03b51f563ea83d0a5a30acc13852cf911a3faa966ce2505950e861d08f129bc7378c12b47e98d0a1fa2965c7030b090a4e015804f0526020273bc3b70d42099c1bd44638752118c14e4127824e39da964c41b0b0d0ffe0d483c701560ffc3f187529cef049405e41158d46045473b52c78dfe0baa8d3c74500f90b1e384862082eb0bcc70980c1001205d416348ad915e22b40134e9983e206d474c80b3003213440644ea1889a469a748c5410ab938ae0208e9086570cac71580a8818707b47508ded018543160208da321894b160ae92c38a8215920a0c0c102820ca2960c32707520ca2806d00d01814afe2d2850aa57b070c05c52bb8a4a154295cc0a7256f001470452b585524ace2ef8e4ea447014491152b180da009a957cdf11c254ab60dd8e3ea54721a417d92a2a083177482051eb9c2637c48f552ab81aa43d2954c3c7180d4a9e17992a59c264a8e0a08326a543011c16e80b4a53f07ec06f82b8a53b1694286529b8de21a0293cc055096a49e47c552998c72479e8f380a6a52f0ee41ba5295852e4a5287cc39321f14a5611d83270f761ebc1645293903a216c3175287a50e02fa948c0670129415e82b8814a51f13f47b4528d82fe08441fc528b82ca0262818d03100fd4a2622982229e9b003c7a652878ec2216c3194ff59fea490a942c63125071edc42e44bf89f212fc940c067095149fe0fb8dd4a4fb013c93dc50924f3451c040527780c21a3a93ac03f1bcd49ce76180c69dc311dc77052718f1649be39b82cca4db13d487e41ef81c607bc0ca526b876e0dd2934c36f04d9499e153824304d917462e885c90d0149961828ebc879b13541e6526384fa49862d485daa4bf18ec2854f8f8ea21d143a687fb00aa01fc7c7849a86e309c4137824506e21a0292ec3c71ea7133c3e687890e6e3d4a92dc4f705c602da92cc45b0655495e27886b8a47b13e491e5255835e02aa929c6410a1649464268606a49f00c425b848ea49b3cc488dd11b234d492e01b848ea49313b4287524789e6139c3078586a48b13e425d8510a487015424e5241833a1d5a7a2c6e11e8948fe2e6861ca47b13c425f8510a4771c0430e514389e6450a867c06f219d46160e19184a4733d8c3a6523789f2154291ac545027a157a919c63923cd380e1e48e02a4630d744ea522f836206ac6d2522d896e013c3a687511be21d1405f80bd010247e4092843904f60ebc734522b83523d8a8b2d16500fd48a60b28564a44f21042ad522580aa12cc03f522380a639aa910c2b504dd45de14e8e790d510d9e1b387c522ed487e28d8536a2ef21cc8bb521d9d5e02924d6c35d13591cfe14a873e9d77013c4368ebb23f1486e03684fd094d48663df8f16a42f12dc2835215898217ea909c63f0a1148462bb917aa41f012408e802104e548362d2917ca41706c4052520989ea073c05b520783ae0482902c4f503b202e2900c94b0a062522536c04f20620202101c34f06aa080a4ebc34f13ae480453683ef13a9480e0368ec6a403275c1f683eb13c929c65b7835d1799275e1a8834f14e229841fb89d6a3ff2c040f68af8a3db0d441a791eca3fb1bec39451fb83a2109a80bd01700fd476608991d8a3f312dc018807e9d7b013c75e80bea3ef013c02a8b52a3eb2d2c0278ad4a3e71c0c17751f183a247be3818582a3db074423d84258e0610928f5c8150a113d8e6f78df11ec547a63c4881aa3cf3dac8f2c8170a11478e2e28770a3c3013c02d8c329df300dc77c51df826a009a8eec04304e5476e3c4875301554766351837a93db0d740d389ec8187016c06151d79d6a14228eac03b091d474e284803b231d44263459108a3a313342b151cf806e3a5424751cd809e02028e5c049022d47263209156a38f138c274838f00e63b428e2c32923871efc89e51bf81aa46fa8e0c0d5034e46fe87a90a6a26f01240908119069e44da8decfa5012d46ee2a884a3894615928dcc6410a152236027888ca36f07742a285a0a36b18f43044f1b9e3606028d9c03f012546c63a88e37091e46be29885828b13016c24e45838b0613542c451ad889a0c428d5c4f1016546a60d080a8a34f024c04a82811b85469601f87a6a34713ec28851a183b20b5c05b519f9bde05fa767cecf015546760dc8e4aa337016c24d519988f608d28cbc3c71d6e1edc16551959d5a142a8c9c7550ec2029c00080bca323015424d518f9d6a123a8c6c0370149462e00780190aee070c0cc8e4b01721614224840d0fd91e362b6878ca02b00fc80a8f30a303180c17450f38f5220323d3c4f721e51b4613e82a08c4b1a1c35b461d8c3a135c312407b80f639ea142c0271da20a141ce44638f4e118a0a7c1250426053a367c6cf0da213aa8bfc1e7027e087a8bec4b10a0d45ee27a81cf0b0145e625b8854a2ef1a2c354446180da13f47184433886611828bac43108c1107620e8ebe87bb062c1ee47e9875a1aa43f48460a2db19047c551578a12453405f51038c8e13bc287465b83da15b432d4cab806a) (q (ReplayFast.packedGroup 6 0x67479782bb00c212c47af941d0f1a366c6a994111af91e36258878d1b5235846c585a50c7e4d7c8784255807a16fc39a87a104a94e7671488148f1b12c49fe8d93273a0bd40f2878ca83b0704173541b896212dc9fc8e8319ce336432092bf103a1efc40b85a519b219045948b2524a61f3c2de85b90ad215ac41d884705ea0a849318326a8330db413653fd85ea4ff2a0bcf0f20453d6e0a290f1033e03547ad541583460f1c6038f792749504e0f2856d0b3d50462b6903721e1503e63d940d98ca502e39a8e29109550260d1925ca80f116c1e38329259a1ee2544c45b078e2a2242ec63d05ea21743188ff710ae15b475287351aed217617a863110ba1f049b58329280b116c08d540381be06f48e554018aee065a887c4f5221d4ffe03a806d0952175415053fda0463c3c39a42a185ea18f47fb86310ad215ac42b885d1d4a1ebc3e087350c0e382496083270b7a16e411f90f305414fee2df8606a7f313f4257806d27ef12a49fac5df23594fce27a81c327b146b672491ad08c14fc637d8680a7df18ec928c5bf24a14fb640e92bea7d716fc2d29252a7d33a9439a53e7903a4f9642d93e385ea18c29f0c2010312009a0c7c449031e0802926c061007e49329efc04319a5494692892bea6db18c49b692bea7bb4f642c087070ee14f6e9ec86fb0ee14f662c285830a7e1dc29ebc1af04453ff62bb8ffc9e0315dc78053d5835e06c46a153d3813e01840218ed0a7a30c340668443067d09861358260a79f09bc7408342a123004c84853cd869e0d4c13a53cb88ee10aa9e4c4d509ce18829e3c06b1ed14f160368e4903ea3da29e1c6b30d6a01b425653c183e2065a93fc2d50c92173415a937304de0d3c93f524789e618749238622a77f06a40d88c4aa77b07c42bb81b91c96065c00c93bb10c94cf601b81a9078e4cf29ddc30d03ee031a93fc84924fe0c2c1869059277311f415f8342a4ff38c4066833d00d249fa7b2c15d1ec948ee16c923aa76f00dc8f353b5896e12c463753b38d6612b20b4c4f302d146de27e82f10c5601b425391b71fb14ec6279861b09ce15fa84ec4f321394da62689368a1c3037c8708feea6af4d5c8b353af98ae43c463253ad827a0a4404253ab98ae4e2c63253a9828a3e4400380faa74f192491f537f85624dfa9d2c56d03ca060a9d1c061008238129d0c34f06a210a29cfc35506a206629cecb91095e12c442c8d74a73704cc09791caa73303240fc8f689e571bfc79553978fda066299ed33d01554e562588508a68f07149a35393a362029a9c8c1b903e2392c00c80c8a71f13ec984538d833207ec432538b81be06f4024836f023d4e2629893879d2a124a75ac531228514362478eb50a194e1626a84e70c454a7e2d291949ffb027c77b81bf253d3f260f98ffd1f914e0e3db881ea7034654052537f86d209ba9bec4d109be188a9bdc4db004d4de63508e58a0b33b0c82c53778a72161a9bac6b502720e729b9c6b30be54dc637f861ca6df2074282536d906e205292ac4fb0996440a4b9c9550c5a25ca8acc36f04dd385e01e8e16875700d48ac421184220eaa1d0c3050741462e27a918aa15715b4855515589e645527e0c05b1f813bd631e8ef4868f00b41a3520b8076482a8e3c02b24a9410e1c691c68ed30b54821434d869a1da23b3c34d0ecd4c7627b931ca4cf010c93351a189ea46829b5c4f5254104562098114a5af105496b51d98772476220ec69d08394da626f8620a6cf0b64163536585b24d8e324923aa6c337b40c3535fa3d2142a9aed3570a110b1e27982c6a6b71cac3a08080a6b312bc9094faf9f5e09ba9abceb509214d5625e93429b9b0c146e65353858219242e69351899a17ea1a5c037014e1d5439b834986920d2c166534f837e431a9a6c12f04094d1e2799346a69715dc0dc8584a6931b842c353478aee1c242c2534589f249229a1c4f922054d063849320a67f00dc8259212a67b49bc3aa533b8c7a18c299cc2bb01313d7e0208f5e8d2b0d341a580370d294b4602192d0a66f07cc2358230a66b06748635269809249a2920d24b24824632999c34d0696013c25b80310a121ce440f400d8ee60032998c31d07f14cbe02281d501610d1e1a68347265b051407d4ef7837e3bda970c73725c14cae22d83f8a65301548fc5327896a490a992c4ed23454c8e279870904024c862bb81c50b0d4c7e0db83d303e6064a98ec2e301694c6e27692448c9f13bc32785129e1b0104786531985f638ba98bc5e10be94c566e18096a18b05948624e8b80c23a2a88dc061007e02cc80a84d122354c4e8b391e921e1221e4438814a6230024704530f89621ed26ecc8151be2205c3d78dd8a61b065426e80c8a6171e6c3d85309898e440a70dc4ef1c3537ce6f98fe4a60f013c7d353058212009a790cffd1e414c0e2b4916990c622143754f1989123c62600c013002e3002858c4f503aa037c2bb90b122d143c60cf90f0a603013489252ff80aa3e4297ed2511f154bee03e800904a94be62db8e00a5ef18ec284513185e244c297ac6190afd46163f787f91c6e37c43a58819017e020418f8508a06b13d48c24191832240d270bce1709214bce14b927ca55f12cc8cd5277808a02e2750d2af0e8120160f488049c6b018471a8ea124ed4bc606a80c2a5df103483d49e589ee02e24ecc3e313aa) (ReplayFast.packedGroup 6 0x51d63038f971096001471282c8a8c351bca3054738b7e385aa38c443082e12120c2c56d030951be26682bb1e5d041e2698106a8db0fcc73a546b9ef605faa34c34f06a609caa33c5590afd51962b69408a8c713347975461807e13d40a880b503b20b9a772cee5064d51560e980b091b7236c12a945519aa3374a2fd21328bb205ca2dc7af03c5516617484cd1291515e31c9350a8ab0aec46d8cdd04aa484c40e885b102e1fc431f8061099a4364658803b09222c962db93f8856f0adc153839c825b034c02e813f0a9204b246dc255164a330c46d8ccd28a716fc01e9356a1b3133486c544d962e3e0c7148cb691b718ec59282bb00c2133486c8ca90076236c66c8255289a4e52592c255164a19049ca8817103a20543fd89b385ea26caa28c6071c1216dc11b944f84e209cc1b782eaa89b205c40e88150fe2216c3fd84910b6e17dc2ea9425893218bca0ec5970eed26ce42d87af059226cc3e754198b6e181a9fcc5f70baa4f8a9f3c36d23952c9632088db04aa2c949268cd0a62b133498a4b258492236c6638b29164a01d412a9213103a394e3df85a51ca5063e099818e97af07945eb4a278e061bf24d9c6330012165c24d48db80c2027c24388db007e3b4488a48db89fa018412a88db19ba1314254863f242617549f348db91b609545138ccd13661ed29e1c6411982493601e8f98944f13f403084c50952175446d807504aa26cc3da8b11161a0a8246dc4fd090e4f4c46d84c32499236e46d8cdd04aa330c31d929d102a38a465b85a5090e4f4c02184fd00c2131415d84a9012e17542ef816f25263e0c51391498b361dda46dc8db199613f40308255098612a42ea9167103a216c31f93e2a27b010c15b94189e5307747ff4f2186de481a5ebc1a31e512dee04f81bf1dee037c08f81f903f63c8246dc64104aa44f432083d9090e4f4c02184c309fa018425486090dc20aec2ef80971b861e363c68fd908861144391478d889e1104391425584aa1e343de88db15da12cc60948db896e12c457247bd89fa4f0a3c6c2550d6a12bc030878d1666308c5fb803f1e5e024c0b282bb17062f7c01d942f0fee44ac298855a8f1b1ad435984af00c212ac2588b2b18362fbc7978f5f0c820a4415d8b7b17ae00ec2df91490c0d0956a0e82550f1a236c3f787f727f250dc97d87bd28494cae1ae932aa88f507c25987351b7550963cf9447096650946dd544798f650f601e942f8b7e4fae1ec93ea8f7b4bec3de84b3285d1ef63de943ca85f31c4714936b18ca50d4a238c56a84b00c414b9424a83f1cd463d541d84aa1e349fc942a84ab1e342578061283e00fc797809305220aeca0e8c1f04a95076257941f1e5e1e3415d829111b61fdc3cf941d17b600f4a12c5bf2281446e049829104ab493412a911aa83f1e3466d8ce911b61fdc1ec942519a600f42df93eba7f61cdc3cf9141063e408a3c6c8db1c6e206425b84b10f1a4fe49da8c8f283e32023c6d3eb0f19507e32092be936738dc40c89b319864b2631d92be936738dc40c87f707b2190495f87351981236e04f92c9071e0e041c6866d0cfa4fac60f8b2f17e62efc46d8ae90966303c243806d1da2011c0228bdb0ba60b145bf8171052e16fc0a289b291b7307c33e866d069e12bc04f8061007e3cbc0498ed11da605440b282bb16fe2f6c2e985bf285e236a9f5c4af013e12dc25893eb15e22b5c5688ab315c21904243806d1da2011c95f8ad527d2205a9f5c67d0cda027c03093eb164e305c01f8f2f1da20aec5e985d30b7e22c29f5c061013e121c9e98ed1007e2cdc58b8b0727d62c3a964d3f9283e5074a1592c925f51e863d0860aa8830bd4319540d8c7a209a97dcdd309663242964d43728824b2497d84b3281a397297dcda7191a36246dd8031052e44ac2df853125f6357c0ea85bf22821e6c427944b8c1651263708582a5f70514878878b0f0e1e7c3a292faa593512c25994491cb942c67a881bb09ea15dc99792c92161512e6dd9449a86244aaa20d43728821ef42598c71288e510c62b5447807618f49b5811b08b606b417a83290f763a9404387af1c0218246038e09091a0fb4a22c00b02051ef66d38c8d0c7a1ef46af94438a824dac85847bd828a4dac3de811aa88350f42598c71287f50ec632543d9b4e3624a1dc56d26d6502408d54399f063bdaa1bcc830966371a9f9d3f30de21bec7439034a86b15048585433825e038c72552bd89ea4af2a18c531206950ae61a84b319c95076a0f84af00c250ac01f8f2f2236493404982910576095626880b5027a06740308f5f283a09546d58dbf1ac6363401e80d521e21e1c79f80fb285f0d740ec811a84ab50b412a8d9d1aaa50446bf425584760952a16cd771b2a50446a642858b6e0bac142542ba83e50946698cdb27fa33a2a14c531284f07148f7542580c212bca11c0431be91ef617a845b035a0ca43dd87b90f7a1f3c41b87930c66166c10e49e38aee18f41f181c5032e0f0c60387371c4a1f3442585690ad6181c30485bd22d10aa64ea8e7513c509de1548276a843038c0cd4285a12209c40cd8025088e0a12a0bd41727f5507e25884b727f21e349da8c8f1902190495f881d0f7e16945718adf27d6394e32082f50542494c19392c124c6394c368541b83864d7e2bb85868f1b4fe4a0d803f095e493426880b52236))) (q (ReplayFast.packedGroup 6 0x205c40a8ea50fe2493c2988f9ea82713d4887c1c30aee443a7cfc63b09ea18247cf8776a69331ac31d929d102a38a462f929d102e1fc475287b518ea13d42bb9443038631448ea8531221f4d2430450838db60f7a7cec4551b3e3e746e4916709fa01b4243809f102a20b426084a7095216942a2854d0bba504c6c08bf917f6443a7cec4551b3e3214729d167162b205c40a88190fe21fec3a2924f23224ca429892349367068c4c5c3c72749115622a89b313162c5422a4c05a3221abc219c34908652c5627a8f9d102d115658a898b08aa365c90988190e8a00c414b80810012021440b87f1249e1e6409e8531052e00c443f8d4501ee094222acb15131611549098495049200c440b881d0fe21efc42d924f09221a4c31f82f527c60c9c93185a9210511569b58da51b52484c02a8249178a2f240188817103a205440c87f10f7e1fec3a2924f09224644921932901021a4c2d48129075e0a542e1863f107a39ac22a870e97c318e439340f181e2094258ad1671316394c6028b15131521fe0ea887e962b459c0188817103a20643f887bf10b61d1492784910a621a4c31f82f527c618cc3e786c50ace147458a8495064e16a4356829724c62f848014b15a90204f40a29461265e075458a82e708360482a40d329010a0a5c6de54619a9e38346b052598c824962892c055224930166029166a89b09142da4c05980a394c4c55311a32248d49944f9d8c823a9430486e10fe2493c2988f9d0f9d3ca622d8f59035a3ca410e52b79d4a18243e786e10ace2c52602d1670c7e262c40b87f1249e14c440f879510321d1440e87bf0f5e2054988936b0b4a4adc39f8c04a6234c447c853e185ea501a9e1c29104e54ade6ae8bd7206a34e2859c531241d375e37d857e980b42c4577ce291b0d262e4c58c7315de3fe46344b2394d239d45414aef98e619049b58c6d0a12205c40e8ea50f5e1efc3048c0707d21c3a4d9c6410a11262e4c589b31ff2459c5778c4f1ff2459c40a88170fe21ebc6028531091e001416683c31e022c8a602d0b1164738a462e4aef80763fe440b87850fe2123c29890f1206a31724d9d16718fa00f440b87f1091e12442e085bb136614c462c90b115de319a579c51b2166487a577caf315de276686f87ce936731f401e88170fe2123c29887df0f0a26cc63e80e919160b9c22d81ad06ba0fe41e389d90386319a4d9d0f1284e319a4c5c98b22ce205c3f887af136614c495b848e9367205c3e785670c82205c75286090dc226ca58cc4f503861612553caa704e52c5627a81d50b0d2a9e010811e936713d42bf498ba42620743df863f26d6322c39fc45b0e1f0bd419446cb823e008413a450d81da1caa0ddc1bb180910ee46d82550a1a0e241ca86a70d621ef455b8b0b16762c6c5538b2b006219048b680551efe49e440b881d102a2064589829105361fc43df87fb0e8a493c248919126523e4429886930b6e04a409e8aff241e0dbc591848508b63d644c5898708761cfa286c8db04aa4f844d98c2f1986143466680311bad143646d89b3185e00c46618b19162a4f8412a8249278613f466c80550b4a459c9ab863b0a1a207440a8819103616f42dc92791c5214c442d87fb0e8a32dc921919126523e4413e870f0a3604a40a58ca90c660a749c587a319ae39ac43184350dc615ac36553c38492236c4d98c2f0062330c58c8b1527c2095431d8509102e207440a88190fe2216c3fd8745249e124429885b70b724f0c026806b00da47e40408f9119b204f41488ca924861c3c907863306da0bc4a2680cca787142440e885b16322c5471882f10c6218cc2ea870f1d8e3362387c0310a12205c3f88491249e1a4c40c8745102a1fec93c91912652176428d812902960a743d18e6b0e1e218a4d9d3e104aa26cc9e189b327c2236c12a8ff928c230b27fcc641249926ce4d9825511b630ac9f08641160a2c249098815102e3a943d7881d0f7e216c3f8924f0062124434985b908670bd460387770c120ca496086330d860fa428e8ff90865480e27e9202a8ff13f48d6828b1d8d26ce9f08255136651869098e538062205c3f884910b72493c34988190e8a207442d87bf0fe2493c3d78ea50c820bd41a482c905964f8c3e7860925820ca45b980090d8610b4356851d23f220ec0a18764936709249f088db04aa2ad45589213102a1fec40e88170c8226cc729544f8092513a9f0c25519ba4f84a2f8cd4a7c3236c61b803119ba0954124863f2426205c40e88150fe2216c24784910d26337459a8b3905ea4f8c3bb913f8c6616a428e86c520b5405689f916691b7095446d90151666308c5fb946f287a2f7a80ac8db28c219c41cc8395073651fc01f8061013e0c4412390151e62031c26d93e0a8ff0c4401f8061013e405479880c709a2136c05a82010312096ca31546191b6095459d8b1b0f7a2cac3209395102e1fc43da8b131d4a1acc30385b7057637d626685f691b7095446d8df519b6372ca378db10f6a1fbc714926d1afd37d6a308df4a8fb50f46ca547b8ada4972a3cc3970722090c9f0547780c23d7a9f3d3eb0fed44168829022a23750bc3fb416382c64f9a843c56d210e504a6fac8db1bea334c88d8255287b1ed4a1e87f69beb010c03084cd1be9446e46d8ce9007e307c030946f099a446c79748dba8c2236a7c4cf890fed) (q (ReplayFast.packedGroup 6 0x443465d511b8c82142440b87f1249e14c440a907b1c5244342308cbaa21b2c5428450818e8a1fec988507b83e206e47e180ce9e3f3a9478f86090372512278fd1211975214642891909d8f13f4763480f901e006458c8cbf0ada18fc78f4a738fe21fec92791910a622142407c63f0a12205c3f8924f0a6220544078e29197e06e42bb93c1284e41ec2c1480f902e1fc49278531102a29cc0678fc30372203a539c81503e2203e7148cbe829f053c61b864101ba29cc4078c291ebf15b478fc7cf23c92c660f8919c94f33a94972860894e703740a78a73186d29d62c6850494e7309c01d86410a12205c3f884910b724754349881d10b61efc3d78ea5102a2ad4104843291b70ba42154781a5d60de434e85828d0f1c0c394414f81ba05ac78f864100c2236c84082ef1ebe133458c809914ee29cc4dc83a505860abc2f6856314f229d435a86870d5216fc43d8b0f0f023b0c0a78a10a10327cc06e4f65855e13349ba85629e3f236c06e816b13e60bbc78f81cb1eca39442a083bb20bf160c96a81209e3f33546718cb106ba2c66266809914c60b0c1ba49f382d607448cc48db81ba1d26030816b207510ee220831084ab010c030816b045a02440fb81f5056d037612a88db08761d2458c80dd13e6372c6d88f1d1e3e35fa79ac031028a0d740d690671c313c7e0e1857709ea16fc018915d13153c763da8e9d9c521fba726c1a3028a0d7478f49f381ba2c649b5811b09ea3674018943b1afe15dca2181c31aaa05142c08531091e27cc3fc80070e963e4222cc83b08b21d924f9c48f1c9a50fa4c5c49110ff38e4305485d846e3b7206ecb1901ba36ac88d887f1a8636ac9b59443023635b42b6885d0f9e1eec1e583f5281921fe9b5804710fe442c6b6487f8236069c42ec56d24ba046a3edc1e527151d1e0d1898a81bb2c64018887f1f761f6c06e8e9d0236116c022854103aa50d46bb89f30e861d1c3c2879310b93a767dd80310a8242c46bb856d1e3a3a7409e807f0f9e1d0a74ed32f0a82074c903841b0b0503763ed8b1910fe037474e8742879718f438740d98346439c9d283cb01b2436a74ec0310fe2123c298863d256d21760f281a31d3a439a06ecb1910fe1f6c9b5811b008a00c42a081d5288627cc79a807f027a046400c80dd01c2217424a90809e6b013402a885c93e7116c0f2856d0346443409e812102320d5c06881810f161f94a2484008fb72c6443f8fbb00621f6c08d845b20be35340a281ad1e6a35dc0e189f30e861fc4a1849f39a9a05147c8804d00aa36ec27e84c1094e27cc4d7854f077a05c282fc11b10fe00c482f87430e821d1c3c287f10ff61e4c247853128c2488c81a8d36a8c3116c0a281ad21e2089410e8593206a46446c4806d10b9417e43f804720be488c8858d36a86350c42475223a82a046a886c1e500fe087400387910f0a439a82fc11b08b600c40a281ad1f223cd4026805510ba40d4298848f1c9a443242ecd8909fa130442e84a88fb73eec01883e326d62f645ee8d4d0fb635dc78e8f910e861fc4a14848e9e3b002402680551b7613f426084a90c7a382417a85d525091f6e0a280311eb643c40cf85350f0e3cd43a28f3f08ba115c7c893a924461f6a43fd05f10fe36fa74ec21d01a23c7243fc23b10fe3a743a1487fa8c2358c11d8541052e00c4042813d10fe1e5c7128e08a8c30a5c0a2808528a3516c3a15067801603ea82fd05f20ce358a4c5cbd70f221e144c550678a8207549b594430236363422d81e503460f1c4c5878b1bde1f943c783f9043a0d5c09e8120a0bf00c40a2936b0236116c0d68f351b1a070c81a853120be1d0c3a380870f2650fc10e80d120cd417e0a28f91221a002482f87749e6b079479a90f0a23700c46ca911b0f6950fe0d680fca717068c10e512f8042472a7ddc0310f6a16fc14b912e96333eec3fb83d90fde32446418e2918ca18f430487770dc2159c58c4fbb990632446388fbb0f6a00ec62b8c7b26d61504858811b28ca31927ddcc910f6a31ec638848f0a623eea42ec5d510b93eee648936b0236116ca1f863d2826214c3e0870e9e5331947dd93ae8e9310ec12a8ce919b618f49268cd311b630d40188b33165e1d243fb87ef0ff20f6439b8e290e9632f47948caf00924e2c02a8ce516f715045bd538b8092336c674863d28a13ca661a8cc929023e423a4c43b11b6336c61a825519d218f49268031091e1d246578cd3009214c466d8cc928c23ca43a187410fbe38a465e81bf2716037c78085830236047c1e186e108b60d5c1fd546180922ccc597804d00aa339427e84611c9213045bd844d094e159409882009e53334c024853119b633a431e807f010204f4148855f0aca1514260946119c91d2612a843b11b630d40188ce9091e14c46648cdb0c7a49340a294811f221d243a087470f7e1fec7148793197a509c08d845b035a3ca410e822519ca164c8c85481999230d40a280e919b6013402a8ce509fa130425388eb0a9e05c41de83b9130225ac4ca845b1ce95146040829128a1483e03f8081027a0a449075461a3221ff475287af28a13c862a08f20a69301245bd4455a8ca32f221dc8db04aa115421d51d78c763e627cfd431249d3e768eb87b488ab11547ce93491f3e18ec2848817102a3a943f88e29249e359c29894129f3f459c7ce84552692) (ReplayFast.packedGroup 6 0x37401b8b25014e3dac40b875510b60f643a68e53095e0aec28587771c0216342db90bb0c5d400e01b8f1da53e029a60cc16525852c9672984b1096e12bc5928c8f18e6118403684fd09520bc42ea936c964b03747298037014e2c9425784fd00c212a42ea8c15a7ca1d525b9c54123752c9606e8037014e1d5439b8e5309622c940f18dbc964b394c25880dd006e029c60c8c150ea238dc3aa873710b61d34030903b02ca358459284930a6614d470493e3180e2dcc3bb82410bb61b248014b2585761d5442d84af1649394e06e90751e3a394c926940ea75b15949d685faa81f32149db863917f22fec8408dc900da13f4a075081806e029c8e7874d0ea214c48404e539e3a41d4729924d8c764932729cd9f190a394c9e08dc8a8b30fa4194543f83a2160aa1dc1cb024150c60dc8c66a85714247568caaa81f3b1c26085df094e153c9fbced50e521c9c366871522a6113c7ec53df88f61a1a9e0c4c10b4a26329c5c3b507394c468b38c72a61b37445ca887716dd4bbe0ce822ca0eb037483a80a30e925162926d3b701b941d606e8f1d23ca41d2911c2450bc1479601b9199814e3dac40b92f6a21b16dc42a5075806e367c83a90c7833a06840d58d81218e355a880c03720eb278c0524ff58c82479a78ed33f01b93a767b588172425278e7b580da829f16dc2fd40e38b4a3aca06ec0dd13c6038c257814f1d3a3c747fb94369e3b3c7406e80e3095e278c74e814f1fe93fde0368ff69feb09dc2578eeb001e011ca0784b31fea3fde27e93f69feb4ff46dd4f1d81ba038c25789e31d3a053c88d92fa9d3314c489549e381c6053c06e8ce919b63a6465e81f10c7a12bc78e942b00da3b1c7ec85d50bbe0bc44f14f1d83e23a2c009919c9d3318f474c940b19a53a662578285285601b48cc428580863a2a13bd2231d31038e0a780dd01c60a1478e8277008e488c6bb943d1afd3c760718277008e00a406e8285029e3c740e784f50c7a38a47d487ef22013c7678e8db08e230584386c1c7022d0a160a780dd01c609dc9118d8d001e01146b180d5008e36fc01f8c910052372c17a823b20461ec43978055221a374a13bc0dd1dd6038e0a780dd19d2336c071801304ee0bc4386863d249a334c0218c35050a41d2386c27705e207c465e856d050a44b49ef8c3484ef003c063800f005207c465e856d1c621ddc7fa40e3829e336c67480dd02ae30d413b82f1050a32f40f880e300324672071c14f01ba33a466d8157186a09dc1788285197a07c472480e2850b18f40188b2d166215b471482850fa21f3c7fb87410fde33943ff88570bb2175c247849100aa464431985310b7a15142a385490e221c34331855f0fa604f414d808284ef03740a78ce919b6055c61a803104ee0334063801920ea15b47148ff58fde123c29884dd09a215fc370940c84ef053c66d8ce901ba055c61a803108c2339431e924d19a62ccc59781f703ea07c413b8cbd0ada38a43e787ef0ffa123c8c892430a6215142ea8ff500d6393a7fac1f722be157a4f1c63110ae0c443e784470ace06e40cb428580da15b47fb85d51d8d038e0a78ce519d2336c31e80dd02ae30d41788ff50bae49346698b33165e027c58c81b90aee038c9e0844704ee15dc1788ce919b618f49268cd316662cb4598831128ea278c1c28284a0eb467465e4255a2be07c458c81b90042038c117839d04ee11cc1da8eee829f03740a78255096e12c483a8eeb001e00fc9118c81190a317c76384610ada1754178863b1fed41d625884b7095e3bac007803f008e488c8f2907518c6502c63c51e5896e12c46338c8f0c7e46662b68ec708c217541788ff69d3b00fc745425581ba053c12a919923ca3bac02392230c7600c474e52e5852242ea95bc56722f546668f28eeb008e488c6c08e290fde466274fc1a71d3d479631f91e4a447003c00981f1036a4c328f2ceeb008e142440b87f12333493c298920923e20b9a74ec4f5039e3e5c7d485bf0a6235c474e924ea24314c42af507b86da04827ccc3c711fd095606e814f20f6448412a863b1dd600a40238f9918e9095606e8255029d448612a8c84a23701b4886d47f08c141ee83d82551dd6004c014804709ea073c58c86411f5249342988c5d1d3a123a83dc2551dd6004c0238b1918fa349c6334f1f8476402a428c1c70469095601f8157899a3a2a0a7c0dd029e12bc25b84b110a2095458d8b17185e336403084fd095239242ef81f703ea37440ab809884ab12dc25884af1e3e01b427e84a90baa09545588ab505413c7e257831500c205ac745903b0026334439a884b1c522c6465d4851986e339c12ac16b01320abc8d6414f829e037412a8cdd0c76443466c806d0a12205c40e88150fe2216c7148ec7249e32dc2ea85310c620bc483d480f83723f0c9c84255829e337431d80dd029e33746178509162e2c6c40b88150fe238a43da8cb7199a06e412a4433839604620a7c14f01ba203c219804d00da190428488190e8a47e409e88170fe2493c29888150ff6214478f4433a2363fe45888641006208242848817103a205475287af0fe21efc42d924f09221a4c2dc8432a23719040188509102e20743f8885b249e124429885b722360bc431885d51d8e44840f881b90aee4e7c0f793c1233a160c22392ef21220a4413b92791655448628488151c52))))) (q (q (q (ReplayFast.packedGroup 6 0x369c31e8e0105ea38242db83270012002c11b829115c6513c6af4ae3806e05140d59079091a03f2514c0dd050a04b415088c9096600dc053874d0ff61d5442d91910eee18f417a85970c6523261248037014e1d343aa83d915d62b9c368c7771c0246d436085bd0b7218f442d87bf05ea4f8c19392c10da215a4879488582c2072c2c1822f25ae0482219c1610a8210ca421c4b31f091436286807e907b0ed44a3476b8c721b84394473b80923c4222bc6e10e3d0f462ea9242854304b414280dd25f632446e9803720d2308460e8ee7239e0a843a687510a6614d43fd8e37248612442d485c30eee20f4161c56b10c50a8601b90691dce473c3a687510ff638dc9219191092216a434981f78b861cec421412d825a05ac030828501ba0a8426694231d160264009845703ee07d40f882c307a2502c5cf445782d600dc97780ab0eaa1d341ec873516321daa161c2c302d63d92150c12d02d601841428c1f18461334a118e8b013236fc00982af05863b0c77980c709ba0c4489a84470ada066c6c6412d850a04b41508dab17822ef426184fd27fd106689c8e00854304b426184fd00c212a42ea8075050a037401b8457014e1d54150812d09fa130c03080dd050a115c4428037014e1d5442d83d90952175431e8e010c6210647ff4885806e029c3aa84c309fa018425485d500ea40ec150476b9c5235da150d42f17b22f741504457825a130c27e80610952177c06e87bd050a307c3b5813d02de05946b181ab1d8a1d343a98def0f2643c46c68f8308ad1dae14280dd00c240ec8db41eb8342476c56f412d850a037401b812d03d6029c31e84cd0eaa0f6442d8e010e6a16dc6ca82bb27f111767818caa83d703740968285006e029c3aa83d908ba07ac06e8037050a04b4053875508ba22140ad8165099a0f64030804305764be405387530f261d5442d874d0bee1dac3bb85f70baa04f446485fb0c7203942a8862f0b2e16342cd8a28943306ac87b476b813e28642f08ddb04861daa50cc48b048a009a464c5fb0c7223244f8ce291a6d23260d587770c5e16342cd821e910b03740308285207600dc053875507b207ae7008037014e1d4c3c9875510b60f643a680a30b7e16f42dc8bd917ba18f43bb924d236a38a42b488631aee20ec43888851dee35340d581eb0dd61adc1f182ef1431117606e8037025a029c3aa83d91c020374142812d08ba00dc05387530f26077409e81650eaa0f643a685bf0b7a16e420c8bd917ba35343bb924d035646d42b48863043a221422d86ea883316dc0b284cd01ba01d414282bb0bee175420c81ab13e110662db84cd057617dc2ea806101ba00dc05387530f26077409e815b02ca1d4479f8075050a027c10e845308b6046c46481fb083227c65be8b810541232610084510e061c8a08ec34f023911762668ae283d707ac0f3859b0b1e18cc17b876508ba051c112476ba6f6033220cc5b700860aeca3482bb008604f426685b70bee43dc3598dc3048609cc138802706ae1064464848d02090f465ed8bdf1ba104b614280dd23760a1406e8dab00c243646b181ab1d8a1d543a687530fca37bc3c990f11b1a04b41e8813d08af1dac2bb84568ed736ac3b582250faf163c3bb476b8aee36ac10e845788a6116c08d8703038a1c8c225819687a315dc86c8d630356133481d80971b7e004c0cd8e4b07860714995811a825b03741428dd31b56018486c8d631d8a1d3492687531bde43c46c687930ea206ac6118c1f184230740ee81fb025a448c09e8dc3043a09e4229845d08b6115c08d876b1cd61c0c0e287d710e21c8c1e886bb089627c2926c56b0eed46ee15d91b79b7e439e65587550e6e078a863c5510ab5394e2bb819a95bf0684873428581ba00dc72984af096e12c456f82851902321403684fd20eb12a42ea8b258c76029c3aa874d1ed6216c3bb88170c5e1634285428595be394c25780dd00c20a1427e87bd094e153c5928f0d02d63bcc04c81dd03ee07c49864b2581ba394c2578adf050a00dc83a8fd11ed6205c3aa885b0e9a13f403084a90baa18ec59250bb9fa23dac40b92c8a0eb13f403084a90baa367c2d290c7014a1d543a687531ed6216c4168793102e4afc31c91b70eee18dc385859b25121c9a142c06115be394c25884af01ba37245f78bed0c7641d4786828502d6354c6d780990b7e0abc1618ec11d864bba83ac63b096200dc6cd92bf102e20547b58e291d8a02946be93351aa52b7e31f8ade982b173c94d4ae3a3a2159409c92ba95bf03747298ae315bd2c963bb907524bd2b8e257803709fa01b425485d5182a029a56fc0dd1ca612bc2588b25217612dc6478037014e3dac40b875510b60f643a68ae315be142c3bb8e010c121b042de85b90b1a15a4319862f10760bdc4239260a17700dc142816b01320a4485d846105e238b285dc29102d6018401b90bb014e1d541ec87bf064e0bc406381f705863d9439a8bd2a1770a440308dbd182e306c71782af05860bc49394b2581ba394c2578037014e1d5442d8b2500da13f425484610baa0bc43184b25964a037401b80a71ed6205c72992bf27692c9606e8037014e3dac40b875510b61d3472984af00c22c9427e84a90baa142c3bb90758b1a18ba801c1651e412c9606e8037164a029c3aa8e53096241d4801942f1b25400e80180dca0eb) (q (ReplayFast.packedGroup 6 0x4f962768584a063013c81853979a06069467a537ba2964bda897c36f225d4db60108015023d417e0b081cb0a82417a897d12f24d14d7e0099396a65713044c950c99dce3db47c341b38aee07bc0d94307860e3b9a7e4c2d122b106ce0e58049014215dc0d980df1f911a6623b86989c4316dc7105011895e0acc8084307809e1d343a88df10e8a02f405f830700fd30367d58d1897e30fcc4a14ae3836203dc1f2807f0012432221ccfb1181a10e4995865317e212bc28b8c7b0b7e120c01b80a70eaa0f64571533588a21c9a5f8c653266a145c5f853359f56131c63d532b8ca6120c01b80a70eaa0f6439493158dc24c3631d8608a60318ec30352ff89461ca2977c53123e130367d88c0d0872120c32982b5095e145c96192eea5f71c9c39492f98d9a113c38a52ef988e2afc55d91fd095e12c462287270e5217ec36685c70d0214e42a6855a9bff37fc05352e58a62463e8c78508981b3034961c037014e1d346f887550e6e0c144475291898a4a42606c6531e8610e401b8fb12332311a34cc2d10685128e93986990bf510e624191ef006e029c3aa83d9087212bc25b84a3009e12bc01b80a70ea21d143aa83d90ca6120c8fe8603181a1c9c39486cd24e60a4403e813d0aca15f4944d153045d49ce2fd85f90b5a174a606c4af0ca60ad439485fb0dc216dc30544a38ca61ca4370860b0b6e16fc2fd82b51a3110e601b80a710aa473c2db92730ea21d1401b804f00fe02042988fab23de194c18d8438893f07741174439852204f4027874d0ff6157c2f985450baa127c2518f6b102e4bdc02787510e8a1d346f88c0d182202f47e78307824a10e41838866a4e73eac01b80a71ed6205c8f7927310aa16dc32982b50bf60ad442a85b7006e029c7b588170e9a1fec8f78653098217cc2ea92f7248634aa939d2f71a313a6e1e381a9259a3a6a920cf6b0fe24902907c0d5030947be3298f42a3b7136c2698514a37715fc743c53f1d0d46de03684a6a237194428b50b38d561ab4317502b838a16127ffc36f2805202e120880a9ecb19449d64f4980c2508a788c1bf26bd3bce0d280a49d8718ec7cb4e8b806e124492585b721652fd611b933c97e33eac63d4be180324c025efc1a51f7d2dee6d585bf1b291d2677b8d888c6f0f0c7804285837e160a12ac1a903423692096c1d723dd037631b8749050a04b46e580dd006e028c05387550e9a1d4412a83d91c5238dc6d88d7f225616fc0dc8531289509560368ec70bbe2fdc5f9874d1c521ddc6bf856703e22c640dc8fd90026065c22382548c6f0a14096874909fa01b45fb8bf31b96037431b8d5516f636c47d584af094e12a42a7854d1c9211842ef844d073a2dce0b38b7296f72fdc5f980370092029c3a68e2916f635fa31bc285025a36743a48dcb01ba00dc0d580ab0eaa1d343a883d91bde38dc31b8db10b7e1ed489584af0a6243c46bf8ec10c1618e43708729284e1e3478a85648c6f00dc6ce81ab01561d4c3c9874d1bde1d5442d806d1d8e175487887771afe2f7c64181451c9211840ee82f10c6e087a5efc06d1d8e177c2ea8bf717e6010c15d931503f63f64178844f08822f84318474997be0a140968dcb01ba00dc053874d0e9236c47d584af286e3a2c0098e29163235fa3a4c0dd006e029c3a88745050a04b46e58dc70e9a2f7c1248749286e320c42a91cf00aa210c2de85b900fe0ebc3fd8bf117ea1ddc921851d0bb2393e14e87a3249a218a5efc285025a372c6ce80dd006e029c3a687510eee38dc7278bdf1aaa3bcc6aa8037014e1d443a28dc70e9a1fec1248e6b286e320c42a92432322473c7c280550b7a176490f807f180b20940a587a905392f7e06e8285025a372c6ce8037014e1d343bb8e4f180a0bc43aa873717be408c6d84bdf850a04b406e8dcb1b3a00dc05387510e8a2f7c3a6877716fa393e01b80a70ea21d145fb8bf317e22fd400c806b00c250dc5ef88551f56473c6aa85bd0b7236c429890df0e763b0a602c0dd006e029c3a88e37050a04b46e58c051aaa393c779cdb11f5644ac25794370a6248a2727cd55006e029c3a887451b8e1d343bb87fb17ee2fcc5f88bf51cd650dc64188552486473c7c280550b6e16f42dc85d50a620a4490790df1c9e0db4761d4391afd39ae0b2903a980b0a140968dcb01ba00dc053874d0eee159c3a987930ea238dc3a2875507b236740d58bdf099a2df46d885bf2256182c30385310dc218e439485650afe114c09e84d11e9208725efcdc7286e4bfc6414b7d899a508a571d02b0e5123262a08120902306e4a0041b788f606dc117477b82c24b0a096d11b025918de2c68636854315042c1412d81ba0a8401b80a70eaa0f64142812d1c0223243bd84af0b6e18f442d87bf05ea4f8c97283268ef700dc053875507b246d4370874d239e14c42c181b91c5236220a6c14d0ef6208c29b412d8542037409684b310aa16e42de8037239e232410480a70e9a1fec3aa873710b61efc1ec863d18090d361a688108da3072c2c1412d850a04b415080dd006e029c3aa83d90e6a2bac57386d10e99232606e80370542029c3a687fb0eaa0f6409682851192507ca23947d10aa473c7d585bd0b7236ec5ec8bdd00aa46443bb91b520f228a628d86c121b5232606e8285025a0a844648037014e1d4479f87550e6e1efc1ec80a31452) (ReplayFast.packedGroup 6 0x3bdc22487ed2361481e11d8f651a5e00dc0538f6b102e4e2c3a88e370922481c148824f25de34440d08343128634142018f00a40f00dc62480a70ea21d143aa879f239e14c40428251027a0d5c90352efa5de473aa4fc19d293b131c2a092499f8649225ffc3cd17fd526e2db9356a91f13cc79550db8a62436a253c4c5094d51fe37f93a6841f00dc1059217041e086610c9030a7ab130469646238e1213cc31153ab8e021ca29c5c6390a114dfe3248848a68b1c2492352b3899a17d2945c5b726a115c68cd85932251116643380651ee1077e60683c70ae2077c22c83f8a46b1334945522986160c346e1510d85da0cf25d0c5b7174143ce03390d8a1d34f5408d411d86aa047286dc4cd2451428626485129ecb017c76dc855182316dc608488985a22222608c2c11743194c9a84ae3837a3fba077c0ef01552ab6a2b91e6943313346fd4a0b869e0d4c136488988f251fa433c6b30bf11a1e23c86868d97124424785b70a621b2a2c4cdf70c521622365c04905a20dbc0eb86ca90671954409c4bd2689017e364805e8c6f4dcc31b47a39bb617ca39ecdd50bf51b26263911a8d4f12f427c85128cc73bdc78090a11e2118de109827287a3131c7b2435980be0c1e01b829f814e1d443a284c7239e14c442a85b71ec9084e1a7938a82cf43cc14e413f814e3dac40b874d1be2432443682130a0d017e20f8037060e47940b38c7115d62b9c1ac813f07a23f64646863718ae06ac055874d0ea21fec3bb8e370ad615a424885bd0b72218c3d188710b6e31ec15a831b0c4a194c2f985d5093a126402f8599053e282a31bc16723ca0f4420f8c7106b231ec15a8037221a046c0d780ab0e9a38a477b8c6487a304fc0b391e5083e31c41ac8c7b060e00dc1e88c57035602ac3a687511bde1fec71b93af091e14c40fd81f9056a18dc1c2806b10264acc0b885d5191a43a42af43d183ba059c8f2841f18e20d6463d82b5060e00dc886811b035e02ac3aa874d0ea21cdc6f78e37291e123c6328531037e15dc8708582827f059c8f2841f18e20d6463d82b515ce2bac183803705e20c2c18683d118ae3ca42bb81ab01561d543a687510e6e49343bb8f3f1c6e0b2c164856909220f0c120823f0b6e16f441d86370336065c00981c51432046c09f8147078a1d9231bcae915da07e4a4943d1856a2ba457680e907a202ac0d781a1023631949d58fc91e0214f42a185c707ae1a021e8c7550e9a1cdc71482cb079f18dc6324359806e1ed43fb87f90e6e3c0c05581a10356319462b8f010786456a0b3c037060e20cc42a80a70ea21d141e791e502ce0ad41e88fd91e7e1d5439b874d0b7216f48e78fab06361ddc28e83590356051483c834727520214004805500a60e8c1668c11053a1b248794359a39e00dc053874d0eee14743a88f3f0e8a1d5439b88550b7216f42db8fab069249341ac8b8121b50d6671487fb06363f2408d874924861ab41ac43d1806e21542de91cf1f560f4417880a70eaa1cdc444907887a30bc405387510e8a1d5439b874d06360b24004823f1db601fc0a5829d0f4a208c3bb85690a6d059e15a816707a2046c0ee8037014e1d4c3c987511e7e1d143aa87370e9a473c42a85b90b7a3eac18d873d06922b8c3fd85311f560c6c01b83590d4e1ab45568b812692490c60843d1856a0b441e8416783ba00dc05387511c6e1d143aa873710aa16e42de85b7239e3eac18d82f10616198c08d873d06920b241658009047e0f1403f814310ce1a9c5568f8302ce41e45c0473d835e029c3a88f3f0e8a1d346f787550e6e0d246068ba106b1198e18582f1014e1d5439b874d05a23f249bf826f05920d3c004907917063e0c4f843cf90663eac8f28bdd17b200dc05387511e7e1d143a688550b7216f48e7831b06b23eac5ee8bd9006e029c3a88f3f0e8a1d3442a85b90b7a473c3bb924d0ad2198c431873d104214dc0d5814527520f3c0424359835e1ddc92685691076218c3d288210a6e051483c93a9010a014c1ac829c87a3194c1e84833a3ca107c41992351b4d52661689268a92f194c2f9523580aa00dc8e780a70a621d343a887fb0e8a464491a807e9067479401b841f014e1d3442a85b90b7a473c3bb851d17822ef492687e710c620cc43885a70c4a130455254959c7a1c9a886d10d1f91524e32994919c7a41aa571c1ab028a4ea4571821c82cf0db40b38e8aa91f06a4606548d8b6e522e26094898ca617ea606c3c7059a002c0bf43d188f20cea183d1e5060e4b0c6234307a3ca0f440278ee70e9a37c47e98fab083e0c6c01b8bbd17820c1a1e8c037181a0ad442a80a70b6e1d343fd94891a56194c1e885f28417205c40a88191ed637c43a28feb10da082c7c3521585224852a44c653181a0ad442a85b7242910e60978170883f10e430180a30906194c1a082b509061c9c39486cd067e454c118841f05d9521e3fd9190a90b194c1a054838ace066a21cc439061a120c9dec65320d54e469c884d12779520633c8714a8ff0ad43298342a8fb15b4a3ac1a924b94dfe168937ea2ef0ec48bb54618b7e262aa27c6071c72124aa25d1390c19511e0b685fb24e61a841e05437800e040aa0fc5d30bed503e1ae8942a807006c00a80928e0f1a8479246f78dee1c1c3b886810a7215347e1852f27ff006425353f982d63b823ecc7d90f61))) (q (ReplayFast.packedGroup 6 0x37ec16093ff0c223d940308e3109ba13440638461013205bc04a8013027a381c9d1803706b606ac0558f6b102e15244ee87c9241a36fa4eec061035602ac7b5881713ba031c0b78dc31f06110c1a0863923ce2f7c6c649dda2ce307a3e4c037035602ac3a88e3709223cfc3a687fb051e175424e800701f6093c49c4549a2ce374a1adc037178e36a46cb8bc9178a08ec18182ff17be35bc7c1828f0baa0d6c0ce922f03320f0c16687b11c4a38dc711848f0f92103407c8a6286b700dc055874d0ea21fec92687771e7e38dc24c849d0ad212442478549000e1a4c2dd80fb10760d6c3b246118c2212bc16080991f6237ec030816f02b627743de84fd1c9211848db8f69089a1554991910ca40348044a749dd895e0b0430889dd05b2192443393d493bb12bc16080991bf62774185830d27fe370c336867d1bb6174c32985f4a7ff1acc3328671283d2776308847905825212308c4af058202646fd861113ba1ef47248461061611341608dc3221b19b432992729ccf19bc73349dfa32a029a4eec611095e37ec4ee86530582028c88649dd895e0b04185865310ce3dc24dec9df137a164c4ee4611895e01841608095002e02647d8809f0c924ffc27e8e4908c246dc226812f0aaa08042fd84f30aee13ac308857ea7ff192425782c1006e018427993cf1c62137437f914326a214c42c285b70926067482453cf8582192443393cea7ab0cf49e7c30b1ee14efe9df8c61034a314a0e4c1c927171c24150425584aa361c0d78d6ea623013c7c841b3839606ca917d22f1a8a06bc6ae52ef8a7214ba383c70704d90a9615882a507390f4e0f983d310214a2e08d81af1b55300e27685771805491e1be8942a45b124424785b70a62491a903d207014d485601b90c9814e1d4471b84910b6e2d52519ca33049e298a183c2d5060d2e86382861f213e13042a693ff17fd0f361e691428243473c01b80a70ea238dc24885b70a620484324909c80ef0944003807701f52e262db86f78c924dc2183c649056a17349e793a682431bdc5c281210dee0b047b28b8921920c1c6d581ab17423be2903c7511c6e4a2c24849e393c63b128d8c5b728ad43267b290c1806e35143308d6297133ec437b4b858caa3ce237bc1211eca1bdc5c28b8918b231cc762874d1ed637c440b91671922195440990c1191d2e2609086f7170a3d9401b831b009e432477391cf0e9a1d446f887451c6e020424883af0d262e240278fd31a892e167b28cf71892344483c80551d8a34b47b5881722ce20cc69746f7a3de048437b8f65006e0c6c05391cf0e9a1d443a28e3709221a4c5c28c911ac6432402791cd075e2e225c2d1cf0a6208247b2831b07fe2e1462c8c8f098246c448181b92156319a8d8c19d0362160c3818c8a970b00dc05391cf0ea238dc24886930e8a1d34864804f239a0ebc5c28b89964214325c2cb85171248b237bc1211eca33dc6248d2f0dee4e2c01b80a70ea21d1471b84910b6e46c49948085242a34b28d8d1cf0a6204f42b2908127a9436e241906a9ff71fc407a848e8def2d845af8037102e20647b587f10e8a482c052848f1a52067407a8531287e4ca48fc8d2d009a3f0c26084a90bba1bda7f6c4910b6e4d92090c1211f9300dc745ce210c922d568e7853121391bd627990b50b0e1bd47f64b1d84764cf24edc4f31e023bdc22489da955b079468149dba4760f6c3f685ff0c3526e65a98b550d0126be37f87248f53139c2c3449f8bba05a2090c12121b6473a1ffc037014e0f467b588170e9a1fec6f883578ae2141a183c037014e1d4471b84910b6e0b04556429f9be21fec2b8412182420a7c183849f060e0ad47b280371922029c3a88f6b239e38dc40b84910b6e3f2464585312622012401b81611ff61b447458c670dc20d5c1ff43079eca0c6c01b90c9239e3b9c3a6804f04921d443a291cd1c6e12441d78693163a1cac28f87550e6e03a429b83af163a20943d4829d04f60b2214fcf65006e312414f8f6502420ad401b8d2f014e1d447b58e37102e12442db8fc91a524bbc01b80a70ea238dc8e785310092072c0b082a11d163fec370835707fe341209fcee7006e04fc916412187a20484183849f8caa3d9401b80a70e9a52740ce81bf1ec6319a090c3d11eca048424f8c9101c631ca24fc0e91eca00dc773804f0e9a1d446f88e3709223f4c5e28b7b179248b2090cf6513b6324418d8f651372473c2988037014e1d346f887550f3e31f410481cb02c2221409081dd06ae127c894800900b2015c64782511cca13044d749b9a39e14c401b80a70e9a37c43aa879f23ce18e463e8209033a46c40b08885024207741ab849f25ae44a4004805900ae323c1288e6509820a44a2389b90836417a4edc03721923b9c02791cf0a6204f40e58121093f1d346f891b1017a4b5c24f43d19eca312490389db006e02ac3a88e37091e14c424885b70e8a0f424edc037240e02ac7b588171eca34bc4ed92efa2ce34424edc037240e02ac3a88e37091e14c405189db23e20bb24edcf651a5e00dc90380ab1ed6205c624938b0ea238dc247853109221d343fd91f10396276c97782bf20bd4bbe2db85f30baa4c9c9ea5207a40e1954a4f5207833a3d9401b80a3014e481c17692ef1a2206846828f01081a46c2903c0371eca029c0ce8d1b240e34a40d48d051e02) (q (ReplayFast.packedGroup 6 0xd748ad902307860f141e482ff01ad0036006849881af026c06880d701a6066c41d81f903f61d946ea839f05320dd40b889b0869b046c11d8055096643a41a583ab238e4cf477c8e97228a147c3aa874d0b8216ec5c087370ff6456c8c883c902560d32573cdab19d241e46b1405d807a026c6388c9118ae30d4279805d05b21c2476287511c6e4d8c2db84930a624c84794405d813631c40d58ae715d600f408d835d152e1d543a687510ea61e7c39b8f3f0f2608ec99e915b20461ddc15e825118ca0f0c1e283c905fe159c2e085bb1c0e0eac24c810300ba051c7194e0781a2035c069819b10761d940ee83a9075e08725bdc23b0f3e1cdc128913120451bf629886e38aee450a11ece23047a1b2404d8c7b09663d943f98cd2847b1b2411e45ab878e456a11ece2316f61fcc04d8e070b7e00f40748aeb186a2b9c05387550e9a0f643bb860b0ace1b8411e86fd023508f62df803d035e02ac3aa874d0ea23c0c1ec87771c6e182c89586e30dca147429b882110c6175c11e85aa9f6f175414885f89ed3128c38f4e239c461b245bdc09b18e212cc5bd4e238d92388c7b442cf80160b3a7b4c09b18f612cc7b28cd31a9a46847b48fb7180313d404f910b0aee070c6004fb7a82235da7b4c4f509ba50b488581c300263cd69c68e4a9c47026c79a8f6918ae12cc7114f699ed2381e2598e069ed3026c11d85bf007a468408d835d04ae1e5c3cf8e250fee0b3489583c70a6240d46324f3581363da479a84b300aa1ed47db8f909ed332bc62b84b300bd3cd62df8c350356017c7628ec1095e1d543a8863907b238dc305912b0dc214c4394855b0aca11fc09881709e6313c426386550a2537ee2639324829f194c0a7429d87620a725bdc603013631c46ca8b7b1bf539ee3da87f50ee616fc79a4e238136353462b8e078b7e37ee3da87f70fde44141ec87fb217a490a6f1c69d06f9304684f862297170fb41664b8583e2032426e819a954b06847df4a97806a02aa53ac64d135d108e384842294a31d543a68f6b10b61ddc40b8a750c5d28669429022909b137c268900090174a7c7624499807206b41ae80fa86bf15b40d383c7047649c479e435b86ba095a15ec1b106ba378c055428f909a4c02110c2d728a9026ea3b828f0442026c25782c11e5d026e5c284af1bf60d6c5878b1306be1184914809a84433ec45c282bd051e0d6c1108a1919a50886110849900c21f261608e5489330a3c1ad80290086330431d929d102e1fc4608849084430884147835b19aa2cdc6588b3b1fe648a40218ff31bf608841ad8ccb16762cdc030809f1c62031c26d855902de3f0ca0894791f0632fa1b0cb8b170e0e72147c28f057b0b04a31428f9f622e141608499095e02640b7815b00c2025400a801304420d6c15e8b2d19922ccc5978b31195e33a47b484dd282232f4914823b0b7e00f4124822100c2031c3e48f8307c6071414781990baa0f0c16687b10e6e38943cd88090f9a212c12b85690ad60d8430542bd893212c4257809902de056c124822127fe202c2df82bd05e2408c7879300857b1264257809902b605bc258824904424ffc40585bf06b6018404a80131c62118426e8e83057a1f2411d9411260232ec42581c51c4a3fc2405c22106b6018459b928f19cd1266110835b09322cb45988caf19d21ed43fb873707b21fbc2df803d047644149268777059a42f470c898b0ad20fb4405836186c245a224cc249044213349ff80991c0e056c0b7824904420d6c0308505166e3da427e84991961141601e91d689330d6c1108b371996339c2d29411197e1264185905c8933088403080c71f060a3c2ea8a510a0a205c40e88150f9e216c3fd862f0b2e1262528c63906820cf423c82ec84433ec411047ab96062c041ce418581aa069c0c2464f8086282a13cc4cd0bf10886a3b8279095e088427d864e8f3b38dc249422184f212bc8d2835b00c213cc1108f3101920c2c186879d0f7a0b0489991b702b6370c2aa8201165e19242fd857725ea48023cec4af279d088613c84af1bf646941ad84dd09be13f474182bd06be4f3c0308221018d18463b9879c844308ec0ee803b09e612bc160864901320d049b3813d08a61bfc8a193510b0a1c7c29885f90b6e067438584930baa1fdc3fa879f10b61e4c12b862f04420d74281811a86bf334c2588cd0857b32bc2588cac84f309e427d84c90c9d09e61838611234a0d6c03087ab19a62c4c587827927320af40b7912284f346941ad8cc109be16948d28b0f1626329c03a831b058219242668e2326ce026466792971b8609e45288a97154a0d7c73d47ab8f563cc417882c10c9213342fd85b7203d1eae11d8649058213f403a831b099a219c9a885b71ee2385c70c827907460a8c3d5887d22122652308c6111e620184064830d040204bc88651338986026a886c2c12245430694b8098a03f00f4899461189fa018416086491c4613349e780990c22031a711c061061a031c221834086b72e141ad4bc989924c925e2c55f0ae615424eec6b50abd24e62a091428f930bb4329833c8c2304bc100435b899a0d6a2a4c247203d0d6e7d882c11bf618447b2803706b60c2c18685490c9238842fd454981324ffc6e1834f0cda19f45f185d3131e24e4127896a86b70b04308803706b61924903435b8c223d949d190c112b6) (ReplayFast.packedGroup 6 0x2b245668b2c9663017c0068457100613d404d8b3125ee205c75287f10f9e4c348ea85671e892cc60e192f7102e1fc43da89d9a8223172401c05f09ea115c006880313b22cc488585770386004c05b819905b60f0c6a78b81a2b64e0c8b34b3180be003422b880313b246840188b83102e1ebc5c0864916612e0e8b3800c9703357469c85ab1a9d276627a863b25ee205c40a8ea50ff64c9c2ea89d9016600a4980927916d716dc573c291292d276697b88150ff64c9c2eb863b103a216c859881703861fc401887b5249e12446998b6b0b7a2762401cb8100190f3616d83cc8fc71784a4b400d801a115c6ca8bc3073d035e11d80d6801b00345c18457073e35323d1c09b18f62bb41cf400d80be13d422b823d001a0b6c05b805f08ae468408d823d001a06b40e1864909ea0b6c05a800f2342046c42693d1019208041cd839f241e35da006c45700be36fc611800c88af017c183c4f50d71017e02f809b060e30d4657802d00aa33240a284b30f4616dc80b40e581ca4bba1fec3c30896115c1fe47a38fc60c1c02f809b186a12cc3d18cc88f030ee43c047a3856a026c61a8caf028a00b402a94970baa200c92141678746059a183c05f0fc6125404d82b5060e2bb46388c570f46324457385b70f3b3d9425780370ca63dc41cb838502e2159476285310f3a1d42573cc051ec91e8e15a87a2860f1f8c02f809b096601541ac830715cd30162578801856a522202fc05f0fc6026c4008c271fe630dc01d82b509624bdc40b881d102a1fc442d84910b6e3014703c5d5292d30163fd863b2849200602f84b10fc6092418d8055006220047f98e070c764bdc93c8817102a20643f887fb0e8a493c248932723223e4499486930bb2301490f4ff3856a12543d1c2d50b9a19249d384f304de3a043b4833b0bfa1e8a400c7e300be26c47f98cca8c5f18ec32985f30baa4c9c3fe88011d4a216c304862f0dc21c2c38f4ff389623a2e58a92f693c71934575405f8962026c02f87e30ece278c4d88c5893c712c44f180370136017c7458c729fe3205c40c8f6b0fe21d147f5924f01ea4ca2719c4af2911388e40c8f8a93630b54a3f47e381361f8c4d88d4d1b2a31ec1e78cd29363026c25889b1185a329c6608b8180aa388a4d8c82901361d9c63447e381361f8c1cf8aed17862e0c1e78b328fc726c43f18b811c653ca632986869c6712c404d8505186e381e02a84b11c4632c25c0c649096200f404d8e070c9200f45c04e2780aa12c4711d16f1f21381e5598ab729362baa5c0c4b116f7459c598c0550962205c40a88190fe21fec3a28491264e462404049b18fc612c42828ccb047619245858ca5160e26c4662835d1c322cb62db8aeb8dfe13cc9d8916b0c3526c63248b0b160e147a3f1c7e3105312c407147e38ece026c258805f18e6192401e90c88ecf12c4840473386fa1a841be8375076e17cc33483850bc1148e32987288a3f0b64384936326ce4f242e5909f0a72450a1e7c4b322890eae8e38f6d1f210e7e11e805d001b0e7c02a803d0fe613d48d0811b001a36ac6a182db047602dc0e18d6d01af03541e3872f0f62456a006d1a1023613d43f9839f00aa12cc01e800d05b602dc05a81c30026035c1d584910fee0f2639b85aa8757046c2db83c70c921874722894481af12cc01e8d37173e0d74324823b1c322dec2db88010c3a4644382857d0a8a2ffa006d1a1023613d43f9803d183a307c6108d63028a06b41ae823b001a386406880d50b8216ec6c685770386392c06b819908921ec43f68f3f0b0e14c4082439f813631c464884f705b602dc05a804518ae06748d081c3023631941ae808381aa0f1c8ad87b10f663cfc3c487e3251a126202ec05d047a027c041812b03ae0e7c16c8709274203ba1cfc055007a33a41a6c0a704761d543a687370e561ddc8ad817d07863c046c6412b896603a401e811b069a13cc0958cc9163a35b42bb8f01037e0f0c8708e2722b504ae074811b01b22cc45968055096600f411d839f0922407c70b87f70fde0c0c17f82990e6e1fec395877722b646440be852302561cca1cfc64901d203645988b2d096600f42db85c10b76276c65e83c722b61ec439b8e370f9a437c24740d980aa12cc01e834b035e3a5c8c68ef90e9a1d442e085bb1bde1fec3a29243232201fc04086ad01b10d3608d8055096600f46d58c1d184233a49458a970e9a1d4474b8ef91bde1fec3a285c10b76464403f808101b3146c90f8143049a20a439580d90ecd020e02e823d0136027c5748c71192230d4041811b01df1c240eb82d909e619249b1936727924da42e285cb09ca161c29e81688107026c0d78a970eaa1cdc58e83cf22b5017601e823d00ba12cc02a8ae701060b641a68d4319924d8c2db84910ff208ec781873901de38621a6c70905b2027c1a68caf165e19249b1936726d217142e584e502d208ec02a84b3007a0e7c65e80d50e561d047c8439f8e1213cc29c9320869b1c2427984b3007a45148e780a70a621d3499089f081070154259803d0236020c6a18bbf177a2f0466481b1152e1d543a687510e6e1fec71b92430922123c2eb85c107562c743bb80ed1ada159c06b4083869a32bc01e8055023608ec0a2800d01aa32f42bb864906ba2cbc5988b2d096638642db85c10b76035c3d887450ffe020c8c1924281af)))) (q (q (ReplayFast.packedGroup 6 0x4ac083805d001a027c11e8767160e2c2c0778cca847b04ac083805d001a12d484084b501d212546628b09160a332c279823d1982115c06c8cb288af3c0433183c30a62456c3d6924e8257017408384b508aa14140958cc088ab00ac8cc412b856a18ec25a80311f2e16dc317410780ba12cc6648f651b562f0c5df800d092a027c077823d0256365202ec00d0fe6041c258810701c601720efc5310b6e427202ec05d01360034559810703be2adc324834d95d624e4181c5cb23c508f6279864900920ad416a87690b9a17f413882431f45077e0ef809b105230da0efc495013618ec0ef823d062a397401a8f1c847b026c7b285051859077e11e809b03be30c417fc4b11ec9077e15a84950136077c2578315035e02a43aa83d90587053c98041df81360d3455a8ab1056a012431d82c31852068c1e39409272a15bc40b88151d4a1e143d787df259a4c0416682ff060616dc2de85b9046e3b740ef434d8c7606bc7c642c38c763c041e1929d102e205475287af0ff64c0416685b7001241cca4b410780ba003404d8c350f46012404d8ae915da027c15a81071922192407782d50b9a046c4ed827117ea3192083c0371eca12bc2a081070236075c11041078a820ad404d8aed092a027c0d780ab0eaa1d341ec87770ace194ca448f710aca16dc03582430c161b842bf81070b05090631d92fc8443012416882b506de088211ec1d706de0b440248541056a088608f802124d1017e2db880080bb003402f805d03ef0114110405d80be003402e81f70fde1ddc2b38a2683ef493c298812c80bb003402f81f700ba00c425981d7047a0b643848e9524590176599805d19a508f601884b300aa003404d823d06b20d346df423d847a33a20fbc03109661b2c3fc874b006212cc02a807f027a3c8202fc00d0fe6017a06cc0310585017e02f8661001a017c06c81f70dea03a4120845519c5090601884b301d2115466a8b351672090465f82c3878e456c3d887371c6e1f3492785bb0921090678083c3170107de01884b301d2026c12481f706b2036c3f887cf249e1244349851d0a6e209441f85c30b52405499341f7809203a424a809b063611540fb8ce3056a19242e684f30c3e09c406585fd04864c5a0fbc4b303ee0b0c12043cd856a282a161d46516022c0c152c6490b9a2baa120c0e9096607dc22a9465197d07de0188ef71e0207e4224835107b619bc33382a51e020d4406f93570a821cec2db943904863eba02fc4b300aa0034074811b00be07dc0d786951d2e463477c874d0d261fec3bb92432322147435685d7243e0b0c41041f7801a334c11e812a80bf0f34124811b09660034074805f1e96090474b918d1df21d3434987fb248646442eb81f68483017c08d839f1979017e08d84b31dee3c040df84490fda017c0d791af1d2d0366006845701b2090417686f5806212cc3248b7a8483198416a8241197e5194671439f878e0e7a330c031096619821cfc56d206e4e92120c049013e037c77b8f01037e11241a883db0cde199c2a0873b0cc6047ca1c84d300d60dda06cc11b08ae003407486f51e96090416a873313b20034074839f01b22cca4ecccd31f7a471a399ccbd01b235da120c4b319d230746108d8d238e4cf474b8ef90e9a090434990df0eed1bd608d84570966003424a8ef71e0206fc2bb81f908920d441ed866f0cee19d409585510e66334c17681af1dc61bd2399cef703f21254780844907b619dc2a88fa1037e046c16a805f2516471c4888907283a1d3222bc00d01d2180c17683cd08ab00c4259863b1d864bdc2de85b9102e207440a8ea50f5e1fc43e7885b0ff64c341a4924f216628a48c843cd89663d94006811b08aa017e5978b330092037c77b81bf03f21504331811f09a20db49e39438801b026c02f800d08ae0f34560873318e60b6c25891a118d2313411d8c6d06ba2e2470c473395820f3422b800d00be27643998d4523420b6c32484f7016a004c05b8d3f09ee2d9c5b4802f096a070c69883c722b61ec471b87ff249e12448c885310b6e151430e870517fd2cc62758705213d1cce02f91a100be003422b83cd1582276402a8b31005e026c27a80b70386125418d87331b4a032c324920097071fbc84c4733892a0d7406b8d6f0c921ccc4a14b31805e015416d82d71b4a035c6b78a6589ea070c532910a90cb004c43249d99a76365c27b82db13b12b061e68457001a026c5608c6909621412560c00d079a115c560805e958b12d42824ac1896a14145604a6580262992560cd3b158213d44ecd1a1016e27646c84ac185ae364427a89d90166004c53281851ac929962bb88658332392c224886493b306740e1920f1ac9200e02a8f8b228e3e421e6c00d0962017c22b800d0136200c1e68c4f2342314c5608ac509ea00f42828c5905b602dc0e18c4b078e456c3d887371c6e1f34248848f0b7717042dd90de879b2cc4401805f234213d404d83cd016e02cc16d8013191606b44ec920f18cd27662bb8f34879b2cc4401805f08ae125404d81c314ca205c3f891d50a622e0c4ec803b0fe212442db91a10136194c1e6835d23421ccc4b749d9838627625c1c09b0c722e0a1e6c3cd1915299602f8b311006115c00693950386468424a809b0c721ccc4ec85a5282231841ae8c6705b629925c1c03b0f0a1fc4878849118ce) (q (ReplayFast.packedGroup 6 0x25d44b4870313121b0c34886eb111621d488489868b9f15bc1a8834f07c6173c4ba896907da251c96389888b9f2eb42d28351069e25e41f2896c8adf1fcc1c583810ade12145f38bad16de06b42d1889706a60e3c1a8834f06aa070c2e7896712f225d44518a71042a086c023891b11ce009c0fe806102e1173e1c583810ade12145f38bad16de06b42d181c3078e2e522d1c351069e23fc47e83e5120115be5d68381071e07643f984f50a922dbc0a88b9515ae05c40cf90928a9315dc9cf445783b21c2417193a087fb0d441a783fd08ae2a7c1f28a9888af0d441a783e907e62a421fec351069e2a5454e83ed15450f5e31f8ad686d7172c0b443598b9a17ea110ccab03f737a498040ef83f60884077800d2176026c619863b257e205c3f88ea5102a493c714853119764c340df944883f703bc11090bb03f6026c2d28ab300da13f43de8ec70982177c8db85450a9e15348438359185107ee077822121764b2431d881d10b601b476385d50c620bc47ec84fd098246dc2a788170fe21ef425b80310a0a12442db939d06d606fc2bb81fb273e3754a44436b960213043de866119690aa625b8f648443003411080ef19ca026c646802b0552046c2a080a70e9a38a4a138d888553026c646802b035e02943aa874d0fca38a46c487491e0207ec32983fd08a641aa110c0ef0136088461a806d09fa026c7b284af095217748db82a903ae2ba43de854d0a821bcc2c142a98236026c0d78f65006e12bc055874d1c52319432982a8848f1e3c10f4221844203bc03684fd0f7a3b1c26085df236e15142a7824706d632f2123cb2f03ca15b43e7882f048e168a1b5c4fd098246dc2a6854f00da3b1c2ef8b2f0f7a0d665b99438844303bc015854108ae0d640ce81af0342046c1b582211aee16fc89d436b814e3b5c3aa86e107b2181c2db857701ca3c041eb83510a8201b43de8ec70bbe1774a1c868106d61a921acc457005602942a484c10a823ddc1ac45498a82152222bc02b08ae029a1acc4fd098246dc2a7806d1d8e194c1ac4549837e160c3708ece88af15042608f770c7201b427e91b70952153c15483598bbe1d4c3c985410f7a04b40b3811b08a638f43ed8b9e8553150430181bf0b061ef42a08f0106a24d2477b81fb09fa46dc2a78dd50945059e8358727061a11447ec412b819e38f41c1906a81df03bc006812b0136059c62a8c2709fa01b401b8f65095e41d20b3c63b0136059c6198f65035612bc76085b70b7e522415a8c7882cf059c1ac809b15661ef428282a918590d6604d8ab300da13f43de863b0c0612bc8db84a90bbe153ca088c29019e0afc95f809b00da13f425485d515661ef4949870b0ca619847b441678c76202a095c0ef001a059c31d809b063612dc01883590a0a14245948cad102e1fc492784910a6214d429985b90f9e04ac0d6819f19be509c65d412b8c76142440c8745102e021c752812b0d824c321a3c38308fe4ef2123c70b0ca652520b3c63b013612dc01883590a0a142440b87f1092216dc0b3823d194d059e01884b70c76142440b87f110321d140a2808505225234248412b9f22014c0a2808527520d1c0b340ef801a026c077812b191a357c6728dbb035616fc7608ec50c721d4479f856f0d0e046a095c09b01de012c04f84870f7a13f40368ed10256315c61a8c7b03563b147b285bf1d821d54257863907b246dc254860b0bbe173a095c487013e026c077804b00da3b441238caf19a6115c08d85bf00da13f43de8ec70982177c8db854f282232f406783830256181c2a4884e88af334c03684fd0f7a180c73d84af236e12a42a785df282232f406782bf0ca638f497f4247813603bc02584570056091c6a680a70e9a1d444f885499c6e50a4895424780da13f404d8359095e12a42ee8487013e46dc2a6854f1d8a1d4479f85df0a921ef403684fd095e12a42ee8487013e3b448db854d0de606ac0a285df0056071412380270b06034481f4457890e027c0368ed1005643a4052875507b201b427e87bd01360d6425791b70952177c22b85bf0c0e182c31c85cf8dc2153c2f1456f805605142b7445780da13f43de854f08ae033ca16456f8b7e126400582bc88af0e0ca4940ef813603bc61a809b001a19ba077c0ef001a15bc67242a989821982077c457001a026c01580a70ea23cfc2e78d5f01de05146af81ab18260b4415a82a91b12035407e848d0f390aa61f18249038a26aca19817106d20aa22e7c45701360d6425786530e06173a22bc00d0136115c61a866f991a2bb45748f65095e198603684fd095217742ef8661236d03962a680e48adf13043374457856a003404d84570ade12bc08d866f238e1d543298694819f3e0c1ce830d019d1a561ec84af100216dc30586e10b9f01b427e84a90bba177c8db87bd0a9e15342e7871f0f1a5202337c06d09fa12a42ee85df236e1ef459786618a9e15342e7c2b50ca638f4a4485cf0c5f1c9c83587130d0116ee0a786068adf12bc6af8ce51826053c3ce445781360034077811b013600c41ac8caf035a08f42db849113161fdc3fa87f90e6e1dcc3a58f91275200245c5423d856a522a095cb2f0c725242077c35919c9003600687f300ba026c077812b18e630ac6388495276a3f22095c09b00ba03bc6158c71092a4ed47b24107a61a0f6440e8f8a81df) (ReplayFast.packedGroup 6 0x174132898706360e041c682c512ea2f3c14b86450c7e24ea4bac05d04ca261c1c0838d06360b141a8834f12ea116c5d3829712660f9449a497580ba09944c3831b07160e04242838d058a0d444ba8937078e0a5c2b78b90930f0c6c1c58381090a0e34162867d0cda0d3c5688ad515b6116c4a381490446260c30c85d292f70fc451b497985ea0172132ce3b00ba0c6c280838d07160374187809d008e25e4768805d063638ec28080dd009a0e2c1c0936b090a25ec25b8ad115b62aec22d826492f7017418d850101ba0e2c1c0848505ea0d441a7895512ae25641f28c0923922d424bcc05d06360e2c1c0936b090a0e3400e897905c2246c187848706a20d3c45188a1114a227c1f2831d06422b6c5fe803124f125e60238ed30169246e02e88ff8636239e28080dc90eb37ac8114803896a200a405c64124f11e8e25a8f9084cb0bcc4ac422386a20d3c0e0c96912ea0fb44c4417985e624c20a4c937049e25a202ec26500ba0524111817910ea070457c881b169619f433f866d0cf2202c4dc8b5f099a174c25885bf131d07060bc838b071e0d441aa81c10e9a1ddc2b38e290f462d020e0c875015206840e0480b96be200457c8067058218ec86c880b1679200604e880090eb05e45af887515f20f345a58abb112f12dca29487585522aea417c4b1024107060e08fe90fd507066558b9103820b447768b9882f34b0c0bc482586a20d54729481b85a607023d6c23b06b700e41ad41798f5a05e42b784f504062e945b1881b0f2e468435c8b991722208611d803906ba16fc12b481b8ade37c40f4809d225221b45cd880115911eb60bc838b071e0d441aa87ad1601200601f85ce82f30e2c1c7817303fa20040bc43cd85a6011c1e64801a34213d404e81e106a2200401f87f312361ae42e783c7179e2ff45ba823b007237e2400c81b078e200240dc1e106a2246a400cadb0e67013c32d417987160e3c0b981fd03c20d440bc8b1f078e246a327c81524bd05e61c5838f02e607f40f083510c9e1ccc559891b10da05e41254733833e047457e464f8c9e0e2c1c7817303fa078447a464f83ae504457e42238292017413282230c9e1ccc57c81e107160e3c0b981fd06a2246c1e38b1f05b22452399c7f50e661cec55d473383421ccc5a58035014a1d4c3c4811d21e22cf23fac1a1247202a23f5c38b071e0d441aa87e5840a064a327c26500ba0524111838b071e0d441aa864f0f5b15dc3d1c2050335193e327838d07160e041c787ab16823b143aa874d0e6e37c47ef8f1315922e44399c2d50381193e327873306a23c045a08aa907160e341c783810f560d1408e813f15911cce1a88f01096e0474564464f86a20d5457e8b3d16c615242bb819d03360774869422380ba052413282db234a1ccc3278381071e0d4411180e9028a05c43d18fc508ae2d441e389b68f470b6c8d2864f028a00c42b792651681088e111932f0ade2d8a111c38b071e05cc0fe932f06a22cf40f0845704462dd2327cabb06a20d3c22b932f15b62b0c0d687a30c9e2b523d1d32f158600ec22b8adb035a0d4c1a78047215209d40e185b7159212440f080d5078e467c3f7479d86ba298a399d1a505b60d441a784af096e192422b932f211a2b6c5618ad5035a193e1ae89d514c2070c1e38ac884470f1c50741498c9e09941118bc705b605249978b668293193c132805d04462f1c8d28ad1168e013c7cd8031096e013c3ad875d0fe21d14927849123f2473429a80ed02922dda111c20316ce088c3998ad1096e011c2828ba684471e740e181d9171a2ecc11187a3079a2e9a3d1c6030cfa19b41a7824906ba16fc2e98a668447180c33e866d06a20b4c5d385d3078e088a3cec4f50c0619f4336834f0172152416b82d3171a2ecc5d385d3034e0d742df89ea840701140ea82028e67047404e803f0b9e2edc258834f16ce13344b584f523421ae45d9835d174d193e02e8b0725862d1a0e0c2b30c9d0176132805d0e66026c56884b7013e14041c58353071e0d3c1aa879d160e00345db848708c2392401382f1040201140238b67174e44145e384c109ee0b6c4b580b706ba07045d9479d81362b4401884b71eca2f1c8e780a70a621dce3a687770ace450a3a4d0470ff91cce132805d0a0201b40068bb68d9712dc72f466f86a20d3c5648ad515b60ff61ae83c712cd088e2df897a80bb0994280838b071e088c10086cb1c921fcc1fe81e500ba2e6a1fece490cde026c1c0838f02e2238c0a283fc8d970e2c1c782010b4a026c04f850106a60d5439987490cde1b2c243806d0052009a3a4c5010e76392402e8b268e7700ac552473381362b2458086f5896e3aca365caa5156519be04d805d15c10ff602e8b788447099404d8381071e0d441aa8f010aee15240b8819b033a070c0e281dd0cde12bc3658223096e2b0a111c19d0b4a00cc05287530f26087c111814508a62b6c1fe857d0ac91b2e04d84b7156519be2d2866f0d2a2acc0a2821f0f26206c8b3469580664872337cac315fa3abc7f545cf86a60d5424390208adf070c2a4411d8a8201040b2811c84cb2eb42b782650b4a173a330c69125cd173e1c58381090a2c5c5d685cf082e252a2e7c909034215245ca4265975a173c3308be706a20d3c2d2897912da19bc36186910fd60992337c703134519865f38351069e))) (q (ReplayFast.packedGroup 6 0xd54182823b0742402c0ee948323fd0526210805d0fd6052445e8afd02d6133445f84b11fee2c9a45fcb0f00ba0d3c4b588eb06ba03cc58f81d1120522f605387550f7e017433f838f02d6133404c829104221184178863f064d08462a88562829319f433c838d07162c5c5b78b9510ee07742668e4917da1c542f084b10292479a0abc1230842017410889b902ae168e5a68b4b21ce2be2111c4b1136d0846108805d02ba0d541a781cb022d084605d812308420e341c585a3061e088c1088b0f162e0bcc05d88d509622c9c2e780a123fe0e82108c223071a02ec1c5830f07c6017401b80a70eaa1d343df87371be225e425789d905e602fc060804d02d601d404b8291064a084445e88bf1da1276e8538b9092f300dc0538f6b102e1d5439b921313b123564bc84c511aa173a4eccf131799088e1a782228b47048c2d189b986a60d3c2e6911692f301744bc8b27136f473c4d5c531134705ac8024979807a01746fb875b0eba1fc43ff848f233614c42a2885182d613342ae45a3817610841c6838b069e0b9418785a317ce29c44a1474b878e29822d1c2f3128110867ca805c87fb2ff45e98b7907fa2e6a091c05d02462bc42108f95166d115e7d8805c884314040918af106c24b0c5af436181360372091c123166e108402e84b702420d840ce918d0e9a37bc22b85a303ba089c2b68edf1ca22e1a2d1c123166e108425b812106c206748c687510e8a3be42db867d071a39242f08c1715ce3e1222bc05d06aa2c645d244218a022fe406e89a320da2d7a1b0c123166e12dc02e835106aa04841b0845717490d860918b3700ba0d441b08be3084230240d48f9888430d441a7847705a210821b0c123166e12dc018805d014e1d4471b849106c247b46044361869e06a447e85a311f2093c19a88f6824701744d58bf9079a2f8c0918b5f04ee2e941b0843518120ff43f98b86886b0d441a782d712f10d861c6838b07020e3c0e381cd06c20ff4604412380ba26ac5fc804f02461fbc3fc8df10e9602f48fc81dd027a401a091c04f13562fe402e83cd17c600c425b8aaf249e12444288123017a07740c981ed1749064e1a88355036a064a091c04f006212dc02e8209068a0d441a7875d0e8a47e48e6827b075e093c12689670e5e10d409180ed1cd1214625b80310922493c02789ab17f201741e68be3071a0e2c1c0838f069e3af405f813d0eba1d148e6824f049a250c4aa872f065e21440768360935700c425b850106a60d3c18d80dd16be013c17980bf0eb61d743f88745092247342db8291052e3dd45f149a39dce2cda4c8c1b90a91108e1a8834f05b2108a337c66f1585263e5f38b6f07fa2e524c1c35d078e2d8a4bcc4770841258e02790fa80ef002403b495b86a20d3c38481d10851246e17a8efb064d0ff61a8834f07f91fae1a883551709115e0f8819282932644313899880bb140402e831b08ae03740a4805d12361fac1798af88fd7256c5a38963102e3dac05491a9033a1fac5a0496380ba115c4ad8b5f0c824afc5a3495b80ba0bcc48dc05d0636115c0a4838d07160c3c1a7895512820bac1f182e9049239d44b146198e2a1c7a047c08f0112009a22bc05d0c7e115c322897912c1115e1c6805d06360e2c18842659bba17e2111c2df0b9a3dba09fc4b7027d05e62588ff8829305e4400805d063614040a4822304ca2e9c5db8b47110637c430c8815178e19049ca426584ca115c13284f700ba0c6c1c6838b0a0205e40a48223061e0e04242891b05e62d2c1708974923718645e7845b12b1186601f8353069e0b842e6827484cb140402e831b02f205241118801007e0e2c1c0861904ca121448d895a9303116c17981e90281256e18d838d07160c3c1a88b5317fa0bcc544856f1735246e1a9834f12362d7c5a88641272a205c40e8ea50f7e181c92c85b7278518665e98be3169612c402d898e84cb00fc1a9834f05ba3a8a111c03f013a0e041a8834f00c23b4c7688151016a136c45188a11de251c445283e501ba38ec98e8bce829305e4400803f013a017418d838b07020d441a7826502920184768931d1146228424288a507ca2ff425884cd114d052602e8179007a20040a48bb7168e12c4441875b0eba1fc43ff848f233614c42a284cd0ab5052602e831b071a0e2c187817904ca20041c08457090a0524179895908b62ff425884cd12b5052602e831b07160e04132817908ae121427b8801007e027433e86790cda0d4c33f834f06aa26e45a884b108b625d445282231302009c30c808d0292260a4bac03f016909960bc880100ba0c6c28080dd04ca2f1c60b8b5f123712c44418df1102a459a132c6411ff2505c25882f316a505e602e831b0a0209944ba891b05c605e456a8af101ba190455d898785e6505a0bcc05d04ca25d448d82e3063614044db826500ba25d448d82e307020e3418d82c504760a5c18d8501071a0e2c25b80dd28e60c3c0bc8b5e923725d41c0838d00ba0c6c13282c50cfa19b41a7891b15aa24bc4a1824f129a115c2e9491b92ea0e041c6805d063609941628987096e115c48d89ab17c5263e32091ea930f0a5c497497580ba09944c3831b07160e04242838d058a14044ba898f13460a5c4dbcbe3096e03744d5c641169647d48f549a386a20d3c499893507ca24da4c7cc09179e262625b8ff892eb) (q (ReplayFast.packedGroup 6 0x205492784910a1214c42db863909064eb40b384f501952bbe41a8aee8ae31d6c3fe857096e7010464588351b0e169425b939d0a0d20d60e18041191620d46d284b722ce010464588351b4a14045aa84b70062302c604881710321fc43a2924f0a622dec6948b811aba3e445b980551b9d2e0602280df1ea24ab45f0811909a20ee49cc4b7b902a37c402090d5191520d60208c8b04ee34a402781b5096e00c47d387f11f3d010641a88171ed601047e88ce2808314041b08d290082371441a88151be23e546d28b7783d23f32020c835102e1e14020850106c204846718f951b4a1fcc9368d5d21e2361a443c4c31c5520d628083610082459c6d285091f2a338c090863f1b89010628083611a5201046e28b771b4a07a441a875b216d20d62588dcf0082371416090f31aba2ddc6d28f6b0f0a3b148788ce324da361a020c50106c234a431f80411b4a05760f492bf229a3f32020c50106c234a42588dcf05f618fc03384af008205ac6ae903b1b7246cc6718cab1c5e42ac3a682911b0e37c404b8fcd002607748ce40418a020d847ca88350082338c0908dcf006e14041b088871a510106280836119c620d40908dc502ba010403384c5012e0aec31f942b1b7120d60e584af0962373c03382a104de20d473592d496f3013c8a7921696ef12dc7d88c8a96e72dcc9368c8a96e705145af8d2916cf07a48184b5f89fa3002443cdc516be221c8be4b5f96be16946d24b5f899a12c40b591d10aca1514298904523352d566e2811b01ba27646944b53823600c46058c091fe245f45a98d8716aa34a45af85930e924aba5afd04d22512d563bf80dc96a712d42b68ef305561d342c9948696a343c42d2819f028a3cca240c48121092d1e25883fe967300dc25891e6966f019ca114b35899a4ce2594ce3b06c10dae2e2836a963312dc1829156960f14248a38f8696071b84291c4830a452c063208dd90a112bc615480dc95cf12dc282480b852e202a570c4b522c92b467538882958314c47d44ab58996446a558c94f12a618144a64aaf8026006404a4aa98036005404a4aa392e60c4243dc44d26e9201e403887a953f00dc8248492953b13cc2bb81b921dd2a662398234952b15dc0df8580952306ac7388ec4951306d40a84a679ca2072c13792d70541298e25785608a1b00b42864a61a792161252cc2f31bfd28a60e98e3e944f18fc2854a0b8a623e3a4f5c3c7259a1f741fc498f83c244a213ac04906de09d24bcc5fd0b6925ce718844d0191086627e93c4841700ac967820b0432141a4adc52d026a039a475c0471c3d23260e1857709ea3ba42c2933726bd145627a84fb0a291d3e49d8937064224c2386c74f264d168e03684fd095109be0e581611191048e0208e1c81b3048c06c805d0716192486d40f785aa0ad42e6826e81b3036431f80f6829312dc5aa40f78246052406c80f70c721c342d18b1715ae12dc2e68b548e1b2b5c3868e3b162d1c362e68291006212dc05391cf1d521d4429880550e8a2fb41ebc4c1275903de1eb870d0c7e12dc02e816101ee0d3c58b8973239d1c361eb8381071a0b14386863f098218e401884b7071a0e2c2fd85b709221fbc6f883111fbe11845a6470d87ae00c425b8381071a0b1431c805d0cfa178431f8bcd17da17cc2db84910fde1fe46f887fb1e0616240538b4d162e09dc4f8898e83931c24a1f40f7869e0d54022870c81b30524091805d069e036407b85b70392256c56a803d11d62acc05381610ea238dc24989738a6250ea4adc1c901ee16dc25b803111d612444ad8e95161d07262e680f786a60d3c0e48049117a09d414882e101ee2b5c5598037014e1d543df82f5064d03de25b803124f203dc9db8b2681ef49f40ab80f71699072602e81c900ba0e0482f495ba3ce2acc58b829701ef0bd407b48eb80ba1c461a78355008a1c4245ec353069e0124139466f89ee39022d1c353069e011c170826c87fb0b7c4ad40f7a3860c9a06cc14911d61b2c06c897913d62c9c57c90570a1103660a488eb01b2168c3658ab3162e2c9c28482f5102e207440a87cf10b61fec3198597232103661c6838b0622052409188eb0d9622f402e8679069e09dc71d87150a12205c40a88190fe21fec3a2848f13e219bc1fe932726521ab406c80f712e503661a28b6d16c603645ba49f1839a496a475c38d11d646b44f584b715ae2aec17a89f10a16282c3e7875b10ae4032505ca0b0ec2216c2c686329417163c06049f1902e207440a87cf10b637c4319859b018127ae45e805d13b7142440b88150fe2123c29892b70eed23ae475897915662c5c57c89d9896e484c8a6886892f322f44bc89b9896e479a4bcd2c3157523ae45e805d071a0e2c1888fd903e223ac25b8ac315662f7c56448eba3ce01740f88f5f1601235602791ea917b00c401d8ac28b471b2c9db4157813e0d4c1aa8487256105260918157001e00a40208043029222f446a85a2917f13cc2db90608b47029c21085a3117e12bc3a88e370e9a37c43aa87370f7e01741c6838b069e0c5c4ec82f3064e030419481dd08a623ac298816b092608bc41281d113b60b941278a5891ab003c0148041008610840a485a311aa22f2475c05d02d6159246ac0290086029c3aa87370c7e276245fc0a70ea238dc8f384910b6e18e45aa48bd8842168c2108b0f06a2) (ReplayFast.packedGroup 6 0x10d466b420b80b2370424f811b0962032c10584bb1a3a01848808e2b0356354225dc037093e046c02c8dc10962032c85f8d7b269e35440d58146893f082c9928b7318fe127c64e8cd6893f2dcc63f84358fe649b46a894111af5082e257820b099212ec63f420b80b2370426680ca80b3082c63f84c300b1082e98d811b096e082c66b84351a3a2cc406e4435a636046c25b820b19ae1fcc6a88247828a00c45b34059a636046c0338e2b1aa2169402c8cd7007e49b421a80931af6347409e819f03c23d8c1234059a636046c2d2849517d62fa45f38be51d8a1d347b58def102e43c42858d7b0c7615dc07280590082347424f853f228534a66e88a7c99c712c43e94cdf83864c542c24cad8a62493c3f78e371be2206405e87d7242d2cc627e8487096e13d404e8beb17ce459c40b87f1249e14c460f8d7b0aee070c0728b310b0d2dce5b984ba993b347401b931b1b8242fc02d8d7b269e3f546a842b989aa0ae2645c6ff0541305e25b804f22e2366427991871af618ac60b8cd6984313047ca92c519ae354454e90ab1af5127e243809f01ba13f424f920283bf077c0ce81a5291e35ea0efc4b11f263a5c77c863903bd307666b8c8b183a30846bd4c8b9dce335a610cdf31a39307627687511c6e461c298924b16e712cc98d8dc0952313ec7824339806e0ce47e944bb80624c6c6e084c7097637ec68e44bba1aa07a43ae90310ffe04f40a2919116e63542105ca911b8212ec5488dc10236308468e804f041641e40ee81e11839308608d848701ba13f42799101034206ac6bd8ffd1aa12a468a28d5100ea032c01884ed098e150454a8d7b1f1e46a225dca911aa212ec01884ed0a822a546bd91a903d61d44003874521c52a46018907903563b140038e970e9a13b440985311bde18e456f8d7b0aee15fc54886e11dae010260ecd511dee35ea107cee91e12482206dc6c90197036c08d8c7f01963e2c31c820f19ae073c08d84b3006201545f58be7183a2b7468e80dd20fa455260ec639091e124429885b7206a42746bd80dd0cb63472065cc7f041e335c27a84b30062015424a8817102a20643f887fb0e8a123c8c8807f0a62151409e80cb0ab9083e3b3811a81b731fc6cc8c1d1aa2046c01884b30a82308466b80db1ed602948d4820f1af634742bb914301b9308660e8d51023612cca1a8d7b183f4e748b34c1d9c4e046a570c055028a16945704a918e9a430c68e84fb15211cc601887311dcd30266ec91b895bb1fbc71b8df10ff620641ab47cd857648d2267c64526a10afe3d885311c6e44aa0c4c6450c3d060604f8add15b6062402084f70f4e003c00b8c090302159c26787cd001a321c27e8e4908c2486c4b984eb06164dd415f86490bf6172c2a6909e8f9b0624289d1630081133e0c4804122c630240c4804109ee0c6c06587a7008a314c63684fd180250446304189899e13c492b84fb18ee16fc0c48c8708c20bc4811901f1c4a12bc425901d0a25133e2678189190d133e27e81810ada300463041898d92046c25883070a0a31da0c0c7770fde06040c4830718ed0626643818900824c3c08d4189a2c600320c0c4cf0f121f3439b809f090e01b4724846105e2077481182c918ee002c11b903d008e009c0ce81890302318260bc1cf181b1bfc2c141fb83f602a237cc4d722e51ba634591090dd221ca30fc61f213e1be42e5861c8c3f187c31085cb0b8a41fa12cc02f00f9094e12c800504a51a9e32386a698171e143d78c0c981313ec7984c05878e26cc11d927097ff07a46824bfd8476182c78782cc97eb01041e38d6e97c700f4a304be18cce19d42e94a7b89f63d1c347457b890e13e427541d383a629ea15cce4307b6037c2bd82b897670e441c182c4952312f48814a81806e2a92327c7770c9d20ae0f281a11ce246a23e9c05b22e11a567b58bb28c5741dc6f68fe48b430d744b5428f851e497a2a5c05515c108862df8220828f00ec05281470d290c263238f42828f0a7c3a640599d8a1d4c3c981ab0b4a45fc7b58817257e1d344168df11fa607a402c8a910182051c184862b0fa61ddc2d0882b0ad2152a53ec099012a01946e14a7b89ee0b8c93b46778cea19dc2a883970bc128761db92d490f70a0443d4a158d1639cc8844a13942629ec50a859d1501284e53e8a130b22287253ec5930b2a29f25e9c055096a4d6a5e3c02f052e382a5a8c1e516a12efe27890a0976f13cc877466187da1982464d1a111912ece0198ef2910b055c88a48598a822212418c02d1eb508663de8218886b055c42c41cd839a10d22bcc0df1061108e23c842281cb15e40724ba789963d22150c1cb05412e9616a93a697370ec496d4b9980ba2efa5c3c0d9183d0dce01c83728573028415c4b85807a38525c0c03b20710dc6a34837096ab004c87b40418082046c2638b5496f70c1478f4b738a8a3a425aac0412236046a5a9c30525e12bbe364811a92370a5c0158cab1bca1d4400491a6906b246c0f142ab8f720c9a061c3050185059e0f88e488083010464584b702ce338c15580e31b490aae280804119162d5425b816719c604846058c090efe361c64e856d1aba0aac5a981dd1c92373a0b3c1671a5214040208c8b16aa2dcc6d288351b0e12dc01881ed2062073c09e915082cf01046458031096e2dcc6d2850116aa0c6c57787410fde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fb2134c4b7206109862218204818f110c22080c684bf12cc7b242558c4a084e79d85a6832f00fc90240e78b7e2532044c08b082610541dc858302260224062c47b02e102260458413082a160c8ec84110086022415381468113022c23d808b082610542c191d90086044c20885390ab2031427484e30aee15d4073808904a903160458413082a160c08985590a72270c8ec80c50822100c2c284d709da1b7c1098199032e0084221820525a20372109c04301161044073821304ab26941b8421389a61364044c043011242920cdc95b01ce14a42ad418f9e9a508a09fc399278d031604584150822032a057c4b7276d022e1dc80c501160e4424280af02c23a02084c8b5113e0c7c44d40b5863e255a057c3b9018a022c1c8848504562dca045c0af011602d4109818f0886270c12140c780c2031a065c6450c3902d611592d2811702bc08492eb013a13d409f822b083a3afc08682b90cd64a5c021857f09c6022c065825f0169022e033808b218d04fe3f9878081730b9c05c40af831e110c062813f25d6095426a819703363afc08682b90d424a5c057914305d60982057c0af04c30aec8484255a5d6095420e825d8aee15fa12ac13f031e110ca004243921223d42ca8910842706740c784430426031409f92eb04860954976825d0b061bfc38e82eb03be09a41448261196e06bc6b34289834606a41308cc284d30164130c63d05ea297a0efc1df008109763f98255833a1e02121c46f031d08a64cd8229125a164449042298b2616544ce418f877203140c74213818a0ee4220818f890a0a7410940cb8772032c0139297008605c2088c5b309821782084c3b90212063a06dc22910ed031632980c525ae1c7c1dc8e5908da199c38a40c5849209a4088831b25d6142c06282b50a5d0316130825502c204fc084826910ee027c06283b9069e032c06d825d048638f4329937284c3031412a86650aae142c124810904d2044418d92eb056a14bc13083370196090c344426186660a2c2f9889304c1031615a825502c219942ab810904d2044409f86370512270c24f80c510ed18de975811104d2092431b46899386127a31bc31b120914be46188cd0a5e1a24145917704fa233a297c8c711862704466450b84aa09a408886650aae27f44fc850b13861644500450b822204fc134866511a623442ab89f913fa05840848243019601ac43b859313890cde46588d111822704462426984d208ac08681db060e4a5a15cc3b9057109a609f8f0104ab19941dc848316cd04463298110828f090c13841118772051c08893790d420de41348399021217344ff819d0cca12bc09f92eb1e021fcc241833704c2022c26384c100e6142c7b28254866f134c271858084d30d3c1dc814702224de42e386a10ee20de40848665033a4bac2ab85830a5e4a6a0efc25503bd051e0ce92eb056a28742c14111a6e60ee4088819d25d60d3c2c1869d25aa3ebc1218e3c82232cc426984d1066e0cbc19a89ff033a199497583b90b061e0496a811104d2097c065808b098217cc0a3863700e6110c0664b31966206745b9d2eb0b052d9e2668170966306741dc92d504be09a4740869d066e0cd44ff92eb069e4dcc2c086f909c61dc42da81471c7927fe27484d9033a4bac2c0490d84f645da482c8f7120a23ec48689c184f627024fdc00d18dd27de0068cc6934b1acc2fb46658ca619923d4c4d70f5119964d286a10cca0d3c2fd846d1ba926961dc8e59056a17ec2fc826905160cf24cdc9a51336167449149c78d621c7a43bc44310ed270e358844504250a2e22086b30516084a43bc7e503f90ae6115810d02e10a76332816106f1077e65f81a31995063e1bc866b01cd051e1438146827f0ee421f813f031e39620a3c28d019504fe21f8e7d07720ae40ef83db1cce04fc00e814683230a743428876827f39f41dc843f07b60ae40ef866706f21fb40c8813f25d6032c269858693831a248bb48779cf21ada285cb0b01de2cea15cc18f1d7d077e0ef843f05723fbc72142b989ba138c15c44bb887e0f6a24fc49f097627dc2ce89fe897716542c989fa893f270c4e08591138d077e1dc843f06f2063e33383da828f10fc09f8229040a063c242806b0136009c0248170827f090c72340db84c24de2065c1112609023602391aa80b302340658cd701b613d46e08059248a046a02cc13f1a3a032c66b80591b323ba40238dad0fe635440e7808d18fe00c425b93070fe2123c3da8531182e010209fc0cb19ae01646cc8ee9008e36b404680db1b82118413b82f11af615b478f40cb811a01646cc81470196370409f8d1d01ba392464581dd03e2077c6a8413f811a31fc0a3811b17d22f9424f8d7b0c5604fa24fc08d18fe051c08d84b7006201646cc81b9208e4c1a0a3c0a3011a31fc02c8d991bf63072046c08d00b2366407cc16b2245023615d84cd011a01646cc8f0d1aa2127c66b8ab5023603e46e081471a3a39240ee81f103bf21dc6bd41479b5a127c02c8d991842010417785bf240217b44a640f9811a01646cc8f0d24d6354424f8cd7156a046c25881df1a3a051c56e896b01f2492a0efc49f19ae2ad408d808d00b236647868d5103be0372046c06700c6022404685630aa214942b2449f80b23e546cc443582d6019c26191b284171334694405980b2370424f80cb0416) (q (ReplayFast.packedGroup 6 0x14a602d833889df0dcc12484ef17e6017406c860323da0b9a285c0a7162d13be1c6824907020b1426384ef268603e41c686731ee113be124837309de131c124838d07020b1407c867d0cda49142f085d30be913be27884ef05d10dce1b9823b0a162c5c294860301b22fcc27786a717da0e341c5867f071e132c92a9103169a0c3c155923700b6409c805859914b514a656b8759169a180c06c938f17e5142e1b9860301b22fcc6f3800f071a0e2c188868f0556250226cc04f1c210dce5fc82490cfa19b42e980e680f301e41b944d781de2e6221bcab315f2013c58c40f98ca603e2209c31101990d5601584b31416473a0c6c4f109f6027c33e8679071a0e2c02392a1062218048d58be7019a29ec0ce8567031a49745ca42278056089c05342ab85ea0c145a640f98ca203e212dcb4d02274b0c58b40f9882a044c5f980f9052218e45ac82fb254a0c9c000804f00b61eec5748c0f1ed620040538b2e844f3db4421411381f20a4431c838d070203642f485ef02260b14113835304b62b5c55d82fb22220aaa12dc031096e104c93e804d23ee2cf425484870092138476842278c7203e42f485ed0bde044c1c68381058a03643018291071e089c04e8047279a10dc365825b01ba01ca12dc09d06aa229c12d4437890e168c768804d086e00b4209443795ae4a9c55d4413896e49ea113c2270b46104c5598af9005a108625b927c882700cc644874d01b2466425b8ad722222aea113c0d90d96089c01d9198844f2acc593802d24f1044e08980d9057610841a98227179a088458b422781b2089c21b80d88227036415d860300ba03747ca80d902262c5c113caf9161e048e24f87348227036408984131fa1044e06c805d179a2dbc09185bf033a07ea07cc11301f2089a24fc84b106e0e6221bcc8908271d543a6885b0e6e0e640f18b4a873337c417d8ef52292030207cc0f900b90ae60219468844f044c2098399044e10dc24f8abb2222212c3a682b919122aca15cc0d9260216dc26b82b915a9135e39a80d8893f0a5c06c84b708aa4bdc40b88151d4a37c498088690b6e2be415c8b4a886f044c212c0d906a7180c06e41138732089c31c811315d20a5c5ed8353082b191406e435395d22d64434875b1ed63a947738b2f1c760ae4a0c8b868227044c5ac864506c1044e1cc84130c720d4c1a782fb0c8a2e1c0898bdb008609cc01d85b7082a38045688c0e822709240894415900237fc59744138732089c2098b7f082a04745744415852e2f6c45e85b70b9a2e1c06e8e0116b221ac42544138732089c31c8353069e017406c91ed132210540ce81cb039e2dd45b18afd08263bfc0fd8f6b0b6e205c28484b715864fec8ee8b6c882b017431c8227073247b41a7826f00ba03643018b750826182430386e10b6e275c1758f9505722b0c14b8b6c882701744c88b631096214c6f88f031dfe2bf47ca8ac310d20a5c59e8fc716d9048e1a783550245100e2db88bc87330e645b78bf300ba0d3c13743998c722fcc1cc840301d2036402e8549172a03540d3841309ea3e5456b802d082a4c344278f3f084a29c45608102884b036415c85b7096e262a20ac05d1f2a2b5c01684f50a922e540d380d501d2036437085830b0a14c42b3877710961db430381030b6e0ae453844138a922e540d383e301b2180c58b80331d9e1b8417589d688072fcc02e8991039e2e5458b83b980662f7a1cccbf307720172113c39917e6017411383b9a3da0162113c39907c60ee41138bf301b2180c02e81cf05d50e662018398844f0d441a78a2f145a0f941f682271461100e17a80d90c060e341c580dd062e24c21dcc351069e10544e7822707720fb41f789ca87730d441a78a3707ee27321ccc6390c8a0e641dc8403082610548f6811a882b0d441a7841507ce25ea20ac351069e272c1f289cc88272e1c0ce81cb039e104a201c3b9073219145c386391732116c08d8403033a07640eb8413965e2dfc0198ece8807046c2298351069e10921dcc39908a61b8433c838b0e2a1c8a1ccc39907720d441a7840314722904525910910e620e43304403869e1c6c4998351127a1a4488488731072198452386bf0dd50ee608d8351069e0ee423d871b0e3a2e6452b8a45147e28d452a86c7086e105c1d3910913a22854438819f0fa90ee608d870314990e663228b870732089c52687171492293c2c6940c844f0f8c1c5838106a20d3c38d871d090a295c5228a3f14a60fac4e882270b2a28321ccc3e307160e041a8834f0dca0e6438d848504120ee41f683f7148e290c4e682270b2a28121dcca3b147a084e10986b687330d441a78a3907da290215cc04728d109ae4b883e512fd05f61798875110505963aa833707b214c4a24860c82272e1c5f98bdb01ba505c1798b5881b71ebc11d87cf0e5a03160be82cc811712dc5834089896e124200cc0190116104c20a83b90b06044c062401982d600645be816480330ee4045816506de02241358267073211a42098403082a0d3c00c806500c23e944e180db0fca1ad415c849e8733022c2088196866f00dc9c342b98b06156404a8a7d00ca0cdc15c416581120ee40b28e6286e31b7c78c4337866e06840d28b68866f2d940d58b8e866719242e942b98f562c2c0cf8afe854f134c31085d2853b1ea4163428b97360ec43e542898f7e) (ReplayFast.packedGroup 6 0x13c4922417d87fa359c0be8d6d0c82103c659803f0846180c258873501ba35ac4298cf925221f0417d902482fb103c659803f084612bc1fe8d67171e2e3491e8e3502fa35aa211c3fd287a359a0bec17d19f1103e01a83fd1ace44e439a43fd881e32cc1fe8c5b01364b0c67c440f87fa316c160803f252235ac8f78d6d0962103c6b291a50a0a35ba207c3fd18b6026c67c830707ff4b0c65943fda3de35b41ff8d6f07fa2b9c6b243fd87fa0c1c65943ff87fa32cc1ff84039c7635921ffc3fd19660b6c27b91ef1ada12dc5c78b8d0c92258c67c800d1ad613f423082f12046407c3d885b71c6e1874927853117410ff601580a723de35b425b87511c6e00ac24885b707fa35bc3248b8f171a2baa1fed1ef055235b21e6c047016508361d6820d22e90e3e1b78049154d0d1632c865f0a6d0c660c58eaa855704ec8ef4203881e1b4a0e6c0050155064e160929082af076492d41138026065207bc5b7066d039e07380d9032601cc1a7811300621b245c380f717b608ec0e68203165e0aac08d831916fe012c0d881570156303c3a68055079e1cac5cc80d513222e7a18cc34f01ee2f6c1a88f01163a2e7a15cc4b324850aae07386c9170e108c039420381ce03643648b8700e60d3c07b8bdb05b61e9c0228b7f0ade2e7c10184230235080e1a8834f06ba1d2a0e6c6c901ce03640398113170e2d64027834f01ee43ec5ed418d83c20e8208ec2db1091044e07380d9032603e47a18ae8821f043c0b840e781ce03e47a140e78c0601cc33e866d023a044c08d818d165e3d9425780e705a2174c5ed85bf04763794148948881cf0474089811b00e6180c33e866d01ce22242e940e7869e48840738bda831b0474089811b031a180c33e866d0632174c5ed85bf00e60b5c0c9820317322ba41c0838f16fe05c40a289ba831b01cc0e6818c82270474301867d0cda0d441a782ab0632174c5ed85bf02261c445bf835d15260f1c2b78b9e82270aac08e807302260ae218cc3cd00e50ae61e6825b17b5044e1558193023a2ba4039838b071e12cc60783cd022639242b78200822704745ed81130557064c08e8ae9006201cc0c68b2f1732029c3a68df109ae2d644368f7d03ba20945cf425b847616fc3da8be31c321fdc1f6926e823b0174301819300e603e433e866d06a20d3c31d811d04b60f3413b81cd0e22174c1558ae70b7e2b6c54d898315410aae02e80f906a22e445e78b6d078e069c0e789ee84b701cc02e841f03262acc12d8ae7161d096e02e91ed00e6017420f811d03262acc25b80310c760e341c58381071e2c7c7cb82b50b6e51a445e800f15fa1fac0c287aa823b01cc02e841f03260e341c5831904b60f3408e8abb15ce2d2a08ec63b01f2047212dc63b086d064e12d834500e6026c1558193083e01749618b58855701cc12d809b068a03645ac92c3165d096e039867d0cda0e3440d91a51002174c2f080f905824aca0c9c34503262cba0fec305006a37fa0c9c45700e50636039841f165d05ee2db8252823b0c144b041138ade2d645cc838b071e0d441a78b9f03fa07841e38a2304060d745bf40db81aa08ec80c80db0e5e1d6c3d880bd02f60b32039c18d17e60364301807301ba2d32039c11300e602ec0c68bf315ae2fb425a805501b2064c08e8b16832712d41ff411380e62b5c0c68bf303262d3425b8112832706342128bf28227044c243818d17e6036412d8bcd013a011c7688157009a047631d818d17e62d340398ad700ba142440a8df11fca02f45ca81dd032501ce03982ab023a1314940411d97da096c5e6818d17e6017415d82b90b6e12c408e8b6f007612443fc8f031f2a142a155c18d17e6036430180dd04b62f3402180f90cfa0e341c583170bc218ec2e782ab11b101ce1fe8ad7031a2fcc06c807317da13f45a6804f0c760aac25b915680e706345f980d90c06037456b818d17e6125427084db00ba096c5e6838d071e2d340398ed1008e012458b8b6f0c5626445ca43fd89c2096c5e680430b9e2fb426d8ed1009a13440c68bf30962036430180dd169a017432d83ff172a2a2458b418d831a2b5c1a2c0f91e7106361a28bad04b62f340c68bf91c762c5c01880f9152226441fe8b4d172a2f9c0d48373a472029a1a2c25b179a06345fc8e3b162e0d441a28b6f1e022e540d091a90ea21d141b98bed09663e1477c829108050dce07c8812868b096c5e6818d17f238ec58b80f90995063612d8bcd01f2063458b834500922dbc1b98bad09970f3c4098bec86e7096c5e6834500922dbc0c68b1701f22a444c88b4d0c562e521a2c4c709da0dcc5f684b304b601d40c68b1700622aac07c83451c1e2d3482192411f590dce27684f901f2143a0c6c25b179a011c04e860300ea0e341c5838f06e62fb4259818d062e0aac0398ed1098e235a0c6c25b031a2f321b9c4f104b62f34023809d0c0619f433c848702ae3b445a682ab009a18042bd85672035096e27784cb0a5e20041b98bf924aa096a1b9c4ef099620041b98249230114be27784cb10020dcc124852f17e5132e2d986030a921d6c5f6838d0cfa178427782490cda174c2cc80f906c2132c2f845b38a921d6c5f684ef01b22fe45f992550b3341545a64549a15a2d345f687f10b322fcc27d8f6b1956152458b4599a61e03622a4c4ef01f22efa297d18101b1))) (q (ReplayFast.packedGroup 6 0xd562ba858685b32b34564819d0d960694625819d18ce1adc63385010636190401b80dd23ce12bc0b08e510a8208b4971855c834b067407481ab034a00cc0be83550a1e0e649df82d918be11dc52c80dd187511de5668ac90d950b6638182d9083e319a16cc47705b21a3a1ccc50f035606940be81b1033a0e6408d84e91afe2e8c5cf851909e61c2483e8585270a159c16f91351aed146606e874a87330e64274c1ab034a3ec40be43998a1e06ac0d2817d03620674274851901ba0e623acc4d109ba4b2a1ccc39900821d2e381847b02d613342b18e890e4611443be4399806619040538b390eaa1d343a8885b1c6e05ac26685650a6244ac3a5806720760e6467d474b94b23402388d19519551b4e09c85508c1b029c75691b88a3306942748d810c7606ac0d2817d006613a46c081b100b205ac05387511ed638dc40b93951afa019c8f8903b0a6244ac6b844e9835606940be81b1033a180c06c803309d2016430684af096214646be40f78a6203da274c4e902d613343698d8300ce40ec8738d728da712c47b391ce89d3180c06c84f300661c24266860d0b0a12c426e84e909c6139c2b38519173a1b4c16f91351ae9146627987090a2f161426e84a50d8d143e1aa81ab034a05f4019819d0a1e145c276924518c6131c8d187831875145e0b584c91fce2f2411a84430efa158a287c50f09da06ac0d2817d06aa06c40ce80e70d6e107c02c8b9702d6132438080992806146428b85e90bda16d235bc41f18bd143e55a84ed034a0d54074819d15924efc5668c670e121c04323907d0bfa186a1aac1ab034a05f401981b1033a1d6428783551bf633fa1aac4ed0e2237ec5a28b411a0a1c041aa841f19f90d5633480a70eaa0f645a08b45098e46d41aa8e010dc234042db86b727c91c7682c915f15311c4638493e509ba50fc29891cf095e440a287c7590a1e06ac0d2817d036203a40ce8b9f272e2e8c08d87110e1250fc298871d1b12473c25786c68e3b12cc8e747119b1a107c06e4701a7b24f7429c86f28dcb1dc488344a58d6a1acc25246df883e0102369c4f309d61a2431146a788f64eaa287c1a5006606c4353850f13711b2e83e864522a9143e365850f00811b2e15486411af5143e825850e8d4f12dc35346b789ba139c3b885dd0d6e16d2363c4f30e1241f49ec85850bba13744bc86b7803612a2353c1ab034a05f4019819d0d4e183638484f3287e161429884e70c1a18e48c746a78d4e069401981ab02fa067447380a71ed6205c983921319f91a9e0d581a502fa00cc38184770e5218e425b92e5287d1a3e9e591fb0c920b649b3923b0bfe39dc96f40cb8e02032a344c57309d213741b54673890e343426984db0ce509d616f8274874f0e9c50a467389623a3468746658242325a32fc25b1a0d19665d98f728c6f1a741bc462583b24d12306c0370e12388430d410d821a4a5a300c2c12469173e16d89e48b672bbc2e78d150c0236443f98d490c1a35cc93681c3221631dc0098029028a16ca306c7f31a921804a088d908c03173c68a8f9518ee013c464865b1ae5173e27a809b03021fcc6a4802d0d92046c2e78d9122c6073c13b80411ae612dc2b687d11c6e18ec560848e8b9f1b2408d809b030208242e78d73180213f40068db48b9f1fcc5a88d488b67392c0ee826881b700e406d4599860a43aa2bdce011096214c6f88f031c2600040534549837e15dc77b8579040914de03384c5012d14be14b840e8a1f12dc284850b8c724852278c04f006212dc8c244ef83da3f942b6936089c343d47f2411fa5563f92070c0e1023d132e5a487bd1775047e02481d706de14f408f440389ce42d487643ff92e608021fec2f514310b76170932e82fb100c6b582dd18b60ff46b38031096605f465980a71ed6205c9098d6d080635ac16e8c5b02fa32cc01880a7098e0d520bec3fd02fa33e41ff84379bf603720bec17d1aca011c2018d6b05ba316c259803100aa0ff46b384cb0eb61d746f887af0e8a20540408291086e35bc2e682e1219609c221bc2dd18b6100c6b583fd1ace45b46b684c7086d12fe5d380dc85bb05f46b284bf080635ac1fe8d6709c22e9c93a8cf91c760b742658d6f1ad21d6c3b0863d05ea3f0475287bf28b21822270c3fd1ace35b459484b119f2132c26bcdf1102a484a265c3fd1106359a25fc17d1aca0aec2018d6b07fa359c65984bf1ade173401b80a70e9a37c44418cf924aa35b4a2b8b38897f32cc2018d6b07fa359c01b80a70e9a37c425f8d6d0c822ce225fc17d1aca100c6b583fd1ace2e9c4418cf88807100c0be8d65097b010c15d92908807100c25e8c5b07fa359c6b68d6f0c82037425b88d519f112f61fe84bd097e3fdc67c44bf880635bc25e8c5b086f0ff46b3863d10d2103c17d875b0ec20a44752885b1c0218c42db85d50ca217d2201cc5b26aa35b41ff8cb3096e0ff46b38e9d1dcd0ffe201817d82fa35bc1fe8d67086e0a5c62d83ff19f249546b684251ad6115e2628ff687ff0ff46b381e30e6e1d841ff88831ad50ffe1fe8d67086e0a5c62d84570c7e0ffc6b6445787fa359c0f187af10ae1cdc40e82f5143218cc2ea84bf1ada0e842ca8a26886f0ff46b386c91ada18fc41a44258962517a1ffd23d07fd108e25b945e881f18f4951417d82fa316c211840f196612dc2598d6d1ad6) (q (ReplayFast.packedGroup 6 0xfb4115843f114503ce20585e7049222d445b88b9054e08cc44d807b11222e6c43e8e6f113a23141d882650916121c02c80f30bf20a2c39088a51bba143c44f428b89c6134c20b92ca81e708cc44d88b9116e2e6c4398823004a005c00e80230e5222b423a847b0aad01ee119889b11722e6c1a2828b10fa39bc43987c5113a0ec4450826500f6229c2f285e900b20e9c079814508ca22922f4c8a111720994245848907c60fb445182e70b96396c31345e78466226c45c88b7068a064224bc4b1190510be45c88a107ee2252205c233004a005c13984e509a6186c132842f081636ca217c2331136228412788b088170eec45c4283913622d419188a484c7007426d8262850322742698017081602cc17442338506099411984411e6d08ce119828305020994390844f06210eee458860511690a0e1198282875b0bd41828d208507227c45a88c30916121c14142a78d221a1446e421b804a005c00e8023114a22b410d889084ff508c177423384660eec38d88bb0bd203e40128017003a008c45988ad0c5a165444f8591113221ec455423384662272131caa3062508ce132801d09b608cc71889731e6d08ce45282630c8a17b42f785e904ca009400b801d00460a9c45c88b3114e22dc45888c7075a1aa443888450626227c13f842f24c20bec24b88ab115a0ab444c82150fd219cc1f183f304621f2c11942a78bde0a9c45344798b7e372a153c2a70c8a17b413285e708f222c22f3c8a50bd222cc1318645092e22e445b88ab118e0eb415686a9113221f47378ddf115d140e1408bb3062d11e624385bf1b910ab624484870da50a9e45288b904c6191413288b70bda17bc269946d11420edc41a86a306f6396451482e884c7227413188a511722284124946d116d09961328653055a11e428185e711660ad445a84e50916189c314889f065a113c38a8667054d140e24584870bc217c223cc2650ca622d42f588b30c52227c196889c868b122c243827b04fa227c6ed88b284cb22e444d8653116a22dc5cd868506361ca438f847908fe140c4488265114e190c8bb824910be1794458824f1142396435183451151217e329872910be227c45a88c38c5222ca43ccbe10e29217e197889c8c87122c243827b04fa227c6ee88b284cb22dc44d831b095e01ec132827b113d140e45c86530e3e1ca4241847f004a008c00b801d115a226c45a88b7173621cc4118685118a155c45382650a06227c13d8b9b10f2217c18d86430c061a148bb82491185155e2ac8557115222ac2c9921f113203a421c48c789161a0c34686850ba6237a462c017003a3952461c65309c6134c2bf94670a7e49ca101c3a9085a0fa4101445f885a0fa422f42bd80720af21b8c44506e123060189224883317fc20c48bd83a24b2a312c2e30c4912fe04d84be8303026c0c048638a02218a449c037092121de2e3909482230a1c088407180e24ad2075c79b01d501de000807689ab13549ed48758ae64dda1a6c6450699218e3018af0909300b499640ef841203ba0d9c99103651dfe0178e4c8adf15bc9f943a593221dfa132c48b090e0992079c3e3114222741d2841701e6225241ac8b1114e1234454482583da05f21b8c4e509c60e5421f83709037102c7d04809903a1efc38746cd8d621b3478c47f9805612d47da47eb858243623f2c98f03c21f56605875a8b1337c43fd858885070a0c2f046279166189c45d47d18d460df23e5c10d11411f0e45288b907e622823d5c63f27290f4625883d123191ea631f8b388783457c1e0478382d613348d9476d84760a5c5e9474b806e32e2253c067094d1bbe2d2925f0ddb434440a46e783622a5a35bc5390afd135e26b88828d2f253c497831f12810cd619a80988cbb18f495382fb000238b21a2c8731072208c43c883f0c72181439486ed0dce0ed41f1865d068a170c074824906e91a3e229863906461d3a325c49f2619157689e802102c5080e191845e8317062c22482028633102c18c451984c649aa115c22b1e2914461dd83350909143e217845e89f30ed4208848486cf05141b343b3876613e21d2c3a525b113e673f86a889db00f48c744e9837e300a23bc86905f640ba22ec64526e1106632286ef0c350cae22d81af065500161798a59000a00041648deb1c250e3e01e914086cb1ad42b142d9a5c2078a14ec19d034a312c16c8c65053a00dc1b28c5f071e319c05385410eaa1b441ec86e123690e3e3238a91258630ea1b2c41f18ce386c2a08fc2853b0b646328acd15920694625819d02fa06bc6308365071e319c16f864b0e120a721c7c38f006e106462f8f65095e4e242768fc30a21106601b8418871f15041c7439985be30421c7c5b709da2b34564838f293a1be438085e928990d966258c6109da05f45668ac918ba0d941cc85bf18ce191c384861b0807100c3d4439987324e2c633845d095e492431c80370b061b84a25445d8a620cda1b2cc6118ba16dc1cc845d187612bc01b8acb158e32ac19b87550e9a1d44781879f1be207a419c9129001201346318de504ae13e425483a30d2e17541b28eb7249a20243e1856910c5117625784ed08ba317c32a8e0e88bb16dc62e8cab066e1d5429883d908ba1cd4633445d8e12160a1ccc037092211743fc42d9834a312c16c817d035e3184096c54102590a7616384030539) (ReplayFast.packedGroup 6 0xd441808d9686a313d403f86410662140402380dd1a221fcc88580b31a8a0d3e0be819d023d01fe03f811c86630d4408e8331069e005c5d8802f09e612d402e83630c721bfc1b885b70d1212443f78585038638a40be437197620174575436380aa00bc25a8f8b0e1a49e49ae918f102a20642eb85c1049a1fec3a29191175e2eac286924d15e50d46198811d28a20a02198c11d06620cf41a7c76719850cf671d8d8e80ff00c403f4331823a00c431f807f896a3e2c40a87fb2322015440c874500fe04f42a29121231d0cbe06e8d10865b03749878add1a110c0601784b50a020a0414b87410e8a49e440c86410a0e037414f8d10829312d40a48f8a822304442f942fd84763a943cc87af0377182c5c58256823b06ec0448d0d009e047487d8d92837704746c984231b3504760dd84b7023a331c11fc089024106ee6cd84b7023a4cfc66341478aca06ec2b1411d806212dc08e8147063636a41248bb9176a4bdc04481491a19062e32d817c8293013c40a88191be21d1405f80bd239a3e1c092c30105fa04946fe41479b5212dc2808d9b01ba2c04686411d808e13dc2e682e1023a0ad43b481470bfa1f8a08ec60304922ee45da8d9b242618fc40b881d26ba463c42d869305ea4f8c89f87ce81130224280800d006212dc08e82d305b6364c5738da8823b062c280800d023a36a476185050b6e364c35c82b509a23d34718411d9c761e9c3248d93001e0cf411d8e310522385c2db811c811314044fb81491dce1d4471b808882931404006814910c636a20a4c6490291022601585b70111062e11f8501001a0d14178832d03160c1c6c9418b896e2b9c80f8da90b6e13dc32480b70c3a062c0ec81c31b423b2c0be432d8a02003425b8031065a364c71d86b91b52134476180c90b6e0ad47a6432d8a02003425b8ae7203e36a42db87a726fe3f8a11fc501001a0d141788331065a0cbc11f89f705a60b6c6c98da9204618ec71287af1096215c98686330dc21c2c392423f86363b9c3aa873720460b2c1648d93047e0b541688da91b4218ec1e2893b08c626121a2c09b13f50c8e17a929486433e8439343198632281c50f831f14490c6618c8a030642282218cc31d064628820ddc69f1ea9045e0ea932f013a15dc08b40c584761ed43fb87ef0e6e1ddc062872a83230d74a22835a826f00c42494117802e037c02281bb032a15e41028d85025e04dc8518377022d04160c88dc7096e320207fc63d08ed000e082800301fd0ab68a68b76854f13cc33187091e210a36172818885170fdc4a94267876e099c9bc4287891a3d92141c017050e0a340134281896a2f1a132c04d1fa9098e027917084671d1440c921284370764965420d896a0c52045c0310115080e018918e822b0e1c7a0410f8702039c18d84848217173420c41098d6a156a079c0f3096612c464840f3991e12dc6e9407ba25638e49fd4025840a04bc2b140238c721c7a00ec1e31ef243c200bc0f3114a01ec37f807b004a122c24486fb0de2008c450801707ca228c1a8818b1cb61a0444c88bb0d6a007200bc07b0df61c0c00b402580f6138c26988950b021a6c38186ff004622841f88017802e010407c80e723b622d4320811a804701ec37886fb0e06122c244834f0d020e2431b80230a822772011c4e309a61074742401d8b3a22aa00bc0250046005c00e88ad00f61b3408a40f380f6009400b801d00461c64084407b8466231403d80f30466226c45c8281113e22dc1d886850d5221cc43e88391cde080c452810b112a0fd41068899089a1c8c37586bd0e29042e119889b01e601ec45c8281113e080c452889d116e1a141d886a910e620e413287230506206c45288b711461b0c216810b0fd2098c87c88a90412086c1c2810e85070f8c1f48fa11145080e03d8025002e007401182028503009400b801d00460c7445282038e36042645d810911590646259849681e722e4119889b00f6009400b801d0046191445b83b10d7621f47378345032222b4079871b022b22ec084c5951132164415688aa81e700940118017003a22b41248233113622dc1d888b904ca22943918ddf1132117c45181090f8603cc44e410984920a0402c40f389a6005c36c840707ba02cc177407b846601ec44d88b9116a22941d48721116e1aec43e8e6f0406112c451407b80f603cc208889c81e703cc03d83b5069e08cc132848b090e12141c883710d423e8a079c89d046601ec08a83b5050603cc132810905de226c45c889f049209ec0c888b6821301ec08a83b501e6134c720837506f204241248683113e243445b411580f60ed408a428389ca134c30d911d0c410456079807b0466122c243889b11721c7c45b86431bba06442f9824926f10426119889a81e722e403d823305060ed413284e509c6134c0848441113a13e4208911d0c360eec079804111460fbc44a81150afd03ce26980171c860bac0da80b280f701ec45c82a704660a0c44d88b711424ba4439889d107203cc2028661114503ce119889b116e0ec403d88b9054e228497488730f8a03cc1b18249116a2274132828b11461b0c374864123b6046a145cfa111760b9c35f86030dd103ce03d8233113a042445088b904ca007426d842f07da228c18c80c9062501ee132840b0bce092445c88b5116e2284153807b112203cc1f1842f0f86)))) (q (q (ReplayFast.packedGroup 6 0x17b628085e88a1f00f4570419789624cbc28085570bd6143c2f48cf7189200fc2668197016204343ce80408a1f01fc2ab85010a1e17ae68d85e9801a03722f3c4b1007a4d722cec2f513d516662d28746880718542014591a1e233ea2abc07f0b4a01742a586ff0c8a1ca438f89c715d611142e2907d03b212141c285e1062226844cf862912bd152e37f84f505b619349e48621138e45ac2bf4511818e1442287c03d0b4a142e258917d0a96205c40a813d14e5035e01c80d689d70a44a3144e58f0a43c21bac3b506e9138e1b08cfa89b70d8468d44d5899a264a0c8c0390321134e2589170832306b40c84497801a3122249c0131b45122e018935689130514932448799c2009a23bd45b0eb5036e3df873e80ff047423b80db198e01fc637809b2586343223bc11d08ee343406d8cc7000a366a23bc07f023a31bc280836101b604746638bbb00ba11963228aeb0b6e0c0c75a833688c7069c0be445f8576269200bc0170dc9117600b90328557005c155408f802e023a1b5c01706d510be00b93d2885b005c7fe4169802e05a220ec0170d9d0d1600b84ea804f005c013411d823a0d1425891e4868b036c08e85011d0601fc1a28c2a80370acc0218b7d0c02443400d87071e990d16280860306c20fbc64b411d868a04721efc2df247d047608e80db00fe14046158e8319960f7c04d8c9726a64d9466085b7007a4d742c487ef1fd90f7e06d83df19820b7c2e680ca8833205c1f3cf6b0f5e4ae21abc5cd099d047608e834586ae12c403f8501068a04821abc501082203745a38d1082930bc474d411d823a036c665814901b601fc9a98c2a8293036c0a48ca500fe30ac6628cc300760ddc31f87ab192e205c40e8061010e1ebc3df903b027a0bd4603870f05920f941f390668293036c03f87cd1855047608e80db00fe10641ab411d8292036c280841d023a10441b0922f07a23442211d26b2181107666083df884a330a0a4c14900fe0f7c20cc411066231ca208c4b10817142c59c43df8292036c03f83579856330404d8599192d0cc62588eda8293036c1728149066215dc06f81bf1e0215e447c911907b60a2c4a9866712860fd441e8e58866305f41e3894507be3914721843f0cce254c1c189471cb22fc20a4ccc50f52016208ec0db00fe01745698c6918e630ac258803d23ce215431c8b2c818b00f406240db8292468427a86b90fe60cc403f811d18de34346d08d411b2600fc93691a502fa36a412d80db095e0134702411da34213d435c87f3081649b48d2817d06ae0fc468384b102390d5e6888d451b2e12c402d823b00760354396875b0ffa205c1ab440b987a166463443b1874e30f2170c63f23d5052627a840b02a207640a483b11b3505260a484f5081605440ec833105c20fc4684414989ea102c0a881d906620b8468485990291102e198807f187a31bc1bb8c6a880f4f6426a86f11d0e16021f8c4b107df41548a692f687bb0bcc27a83bb02fa070c79543bb878e15b41dbc1ed214e1d6c3c287af059e061a086c37d021a14fc2b243b18662343417d863f1b4213d401f8313074e05f40e18577257a4d3c81a85850a7e1b841d8864b1b510ec66a08da12152364c30b837d06ba2a1a1d3c2fb25521cdc3b090a6872317546fa42e186ee0b821c4c639117d0b86198838909620b841b18d1085c31eac40b87af071200fc95481e302fa341c17092bc8713342c1bbc883229a1eaa198c07f0a020d141984371878e0354a3543538dba0f7a198c50106a60cc219ec35d12dd0cc603f84f50fe60cc46378d9b1b52350401f926d02a238ec98e803b02fa06746c983771b4203541ae87b106e23cfc3cd9213020612343d643318a020cf459484f502a207640ce926d02fa1fcc1988d3d241e0162198c33106ef078c9548d9086e30f1c11d8817102a1e643ef92cd2662094219ecc6b18e638ec19e436385ea18fc90991c5102e3a943d78f2726190cf62128c6886631cdc40e87aa865f4aa40be423f8f421eb20a4c33d1b3d047612d8d0a80ff01fc0a48ac50239022616b920480ff08fc0a4802f00fe047425a8089065e3b9c8f3874d0b121992197c05521f6325a11fc14900fe047411f832e810300bc40b881510321fc43a28491091e0204126850c865f0154280800d21f63442138c1a7023d08fe03f82db0c9213d40a4802f023a12d4044823f04e214242c487ef21321172138c4b5102a37c43fd91291eae464211fc01700ba2d2422e86ff065e187a044c08900fd0526138803100fe0c6c08e84b50a0208fc0068121192e332c5848b050c76052211fc23f136201fa11fc27100fe047425a823f198109c603f830704e201fc08e8d970c760cc21a8d03502f90cb61969278866300c425a870d24f24d74196c5d516d509c603f832d0c720cc4088c04705b6423c15a85cd022209c2198c017175213dc16d805d13c61bfc0c4832f8d121ada196c07f0c060c6c08e8031060312d49ae918f272a1c3493c85a90d26206413e87450a420ebc460407f823a0cc403f832d00fe0c046618331023a2ebc5d5850101ba1fe46844301866201fc08e8301065b367c25a850106590c06198807f1b1e011c27a850101ba34243f983cd22160d3c69e407f8662047402a84b50a0201fc320830119964224773831f0e9a37c405f832e860301fc3208331023a) (q (ReplayFast.packedGroup 6 0x104414081970a0203745a38d12850310442588fab032e1404111cb4706c5065e0cb8425044600bc1408c2d006201543018b0d162212c431f87ab0e1a463c9ae88150bae1a4c3fd85c3093620fc2a3924d10190a0631f84b10c8a1352111c425032e00bc28080dd193212c40178b0119a9080e322909c832f2d1c0cb84b1006e3fd4280840b01ba346a0cbc203096200dc7fa8cab0ea2479c5a387450c7248540cb4203896212547e88f6b102e088c8b3807e832f140406e868882f30a442fb410785d24802061c2ef129d00be0178107008e0b4c95e80c2820f028c24a8557005e2324061c4b1018500be25880c324da030c0e1948f005e14040cb8685020e0d8a017c0c324da030c0e184f5079a030c12380c30146125401782770aad00be0cb80c3038615dc27a87f3005e1d5c101864102f1080e344803b209d05e61018178805f33dc61c802f19d9065e0cb80c3048f070ca474241a4321d820cbc0bb07de065c3f983771aad041e06181c309ea15dc2c286e1020d065e06181c30aee13d42c0853115ba4752088d2bb0ac503c67d88c58818713d40cb86b901e2030c12382810221065e1238111018603c414081970d7a3ba4014863b04820cb4386419781e2030c0888247032e0a06301850101ba33f2123c3ef0221065e24a81971f2a468462e825b18c1044627a85130d720444289828100aa030c3f980a3092a155c7749163001e35e46828d39277602049ca863921b5044624a829f00fe0a040618513048e1fcc0888d38853f144c1408055018613d43f981cf1dd2458c47580291af234e40408507260e1fc437291d5053e03b43a088c08a270a0402a80c301e21fcc24a8d350a2601fc8b787a28a27030c0788d81039e2e5c25fc0d90d950a0614084f50d7203c406182330d790a0607880c304660a046c042339f2a073c62f886118cd041e31d810681871b4c0618209092a028c2ab84f50d7208ca088c4950412028c0888556846703c4280823306c6030c1048281892a028c71d8556846703c40618209092a028c2ab936b0d7e0162061c49500fe08cc0e78f9501e213d43f9804711d642a47758c851aae030c6914233892a01fc078850104660fe402c84bf050227c41b142819f2a03c414080c319090a060e78f9501b203c40618280897f03c41fc80590fe627c46ab43f9a342144a119c18504650d8e06e8d2285032b643654233892a01fc3f980f10ada08cc8b18d4f201216aa119c1cf01b2355c5b886ca81e308cc3208509102a37c440e87bf102e1f7c3d78ea501e20d8c140807507f208cc320849501e201fc140880306361b3a1fcd36b008e190424a807f06361fcc4c7859908b649640d183f885030d8c9b582330c82142440a8df1103a1efc40b87df0f5e3a9430180f10a020a0425f866106c22c0467f466184661904284881d0f7e1254078873f00fd12fe330823285034dac3208603092a01fc18d87f30a020a0425f8c6101ba3d641798c3a897f4dac320849500fe0c6c3f9819f131e12fc2ccc6030a02037433244bf808e190422d925907f30a4430383c70b6e0b3442e83f88503312c4c780dd187108ce1b1828101e238ec11983631c7623fa119c055092a01fc1bb82330f450dde3f986cc85030d8c140849501e201fc71d8c67097e1f4c6824363892a03c40cb428181e21af49b5849500fe38ec2cc804081e303c47ca828106ee1a7c023936b1dd61adc1b18cfe8d6f0154170469f80aa180c18d850101ba0b843744377850203c43018f950636140406e8b0118750a0635d80f18d6e0c6c28080f101ba0ddc68240f18d3e073c85486b701b21c1c77580290e1e03c45c986ca81e30a0414b87430f321fc43b6823b01e2123a387c1cf21521adc3f984251a651c1e0e786b701b2135c5a286ca8d3f073c35b8f950d3d1bf60c08c428dd333ec61d802f1a091b9601c91128da74e7497b46cf8c061fcc28080dd1a6a2c0467546cd89ae33da134c1a701aa08ec1e3872f0f0e3cf2061c0d50062030c56e81ed249e03d4134441ba65e09bc150841b0d411afe0d187e48d7b12540cb46bb8c823d7a35bc56d22961eaa354c6ff138e1b2a350c8591d72417a34fc60301b22b34365469ba0f644da344cd2318920a0468d468581ba31020bcc179187d19ce66e83771945036e31f80da8cd7017430f41118c920442332cc43100633c2331c2df22b1009e11b80268cc319049ce93948c871cfc67f40db81b6207230bc66b0a7e489a2abc19700fe185c2ab46378a62000a30bcce30962180c28085e90a0a32622abc5570c2d18a632285f28c2f01fc0cb861700ba12c401e862926ae16dc316c61f194518a628085e900fe065c30b803d096201749ab86278b6e187e322850e8c2f01742808c99001a333466a84b10f56205c3c287f10c2e329c87891d50dfa32d230bcb130699180626682c1094517ce5758303228517be743914283233cfc3cd81908bdb517495f45918ace1f3a017c02f1015065e0cb807f19c612c430185010c764bdc28288171d4a1e143f887f30bd233b48ea8531282616422f5ce2919f5155e671807e832f01fc6718196843713d410d450f8dfe271c57541978aae01fc28781968b430754862450f896214042f5850f0bd2312426684251a46443416b8601252e01042d08cf68a1f12c42f6850f19ee15048588c1f1a09) (ReplayFast.packedGroup 6 0x198601884b726b9188e0e184f3016d15c62a085708c37130490d441988324afa308c09d09e60b1c38481d905c6137c43a836b0c3917de0d480ab0eaa1cdc95444d783c63342134c35d0ada09a41e381a71e7a1e2c26b8786890f256c243435b80120d6a290c52103c517a601e84b725e5179e18989608473073c27b870905c62982093c35d036232ac3a88f3f0e9a37c43aa879f007a035407d8103024e123412982bd047239922f0c88d1dcd1486941863287d7278453483eb14dd141e26085070a41158617a8960863b1d3c18e868f0ac10c764c2831d12c1176627984e70aea15cc2e8861a8b8725f44d483ed12dd13b62768e4301420d12245c4b70915052e345814a8a5b004c29643158aea0c522ccc6450d4d04fe1c6813e8b270bd4073411d892a04722c4c4c10d8d0d9e3578af28297052c1b345718f7a4d2209fc397027d158618f89588aaf1174103452b80fe369a293c6b10dae1a0429585270ac114b629682ab855615422a9c3ed12ed151e03384c31cc114d62088aad1a1d14ce03385070986148686791270739144e4a9894307da2512145c8f90516250a283c6b5276509ae03685070b4507060e0826b07d20fcc4b34427876a0e0c21f8e6308550ed62148427076a398a286ccf316a23402285d16723d226ca283c553095913b636e83da89af1e7c79f807689ab1de403f43ff87fe0322269cbd70f221e3c3c28df11e3512d60338886893b3384256406380c61e0a24dc2e50c39125e3088102892726cc69b449182fa31c41388d4288e740ec86c8f2488cf13cc1be86a30e0a161a212c3a71aed0b1e17182c6821f0e2c087441183d220921eac1a5035234da07bc4f30c3603dc2bf4341a05a2d62075c2971c263a84075875c85ff14cc29a883a81d703ac03e42418482384a078c4f712e901ce2ff8e86805f00bc3b3802f168e00bc01b84b100e603c428082ff07aa3d944178af5092e0ad459c86390d320e94020848318ce05241a043d5806e14041ea8ff50d090f5606e8c4887a3133460c43318de61a041ce83d50851088e379842a80e701cc198802e80e703c43e6807280cb0aec0b5806509264c7a076c2830bc101ce0398b47005d01ce1e882230c0600bc0788501092a12c401b80dd1fea01cc6778b4f034a06c40d580ed00b10fc60b5806503a2119c11743d1896200bc07882bb07e1088e0178331084a00bc280822307a2067407882bb082212442394411884a036401780f1092a0f442088d5717f606940d881ab008203b6076807e87a3109401785011f260f4431f8362892312bc8624473a67e00ba208c7a9005d0f7e32283de87e33e4c8d88ef8861b0b441864391954638c2076c3d300cb0aec02184cd02d640ec8de806508e60da41e0402f805e016c26980ec862b1bc42bf402f87e200bc07684b122ce20542088e29192a20643a288170fe203c41c88c9300924d3c06f81bf0629104601783f1194603c42e680ed041219aa1f8c50101da08242f4805d08210fbe2799340872303b401784b125ee20543fd863b01e200ec401935d184a16dc15d8b7d009a0e4424e43af8a8643b218ad12518490c3693481d706de4db2180c70903ae0b7c1b78429085610fc1f0429985be188a106c043057605ac266809700c7018c088c4cd02d604444d14197a5f20d02076c2ff092a01fc017850107e2083407684b51f620c52076c0ed0c764bdc40e885b216620643a28815102e1fc418d8fb105320fbc3fd91910e1a17642eb80f1049200bc57b8031249e4ca49ae92790d26146c1d78e4e81db00bc65184b1005e03c402d831b04923ec461b8031032e0c048e68f870b120ebc3f7850b249e12442b8869316421cb406880ed196201242194299805e0fbc612420d861a00bc04d820d25ee205414c802f01360834745429981362adc1d28298861b03c415a809b063609240178c3700620c0431c848306820c3486d43f185fe125403f802f11ce135c31d84d509360fc464d449b8962142440a8df10ff6220c07882bb008600bc0b584cd2076124c02684330936324c2a291d30a62214226ac02f09aa08362808495041913562848b1509a9135e017867289ab00bc61284d7185d109606c841181e2102e2e6861e85ff03c42e6860301b2187a14cce2918510a062798541152a1a82126c0d5034e040a0cbc4b50e821d142c48e22829b15d41a240f1832e125407885570ef20532101c779194505360cb80f1092a155c0178653050103c60cb831b05fe05340788fd109621d343a887fb0e8a38dc92188432652492c449827d075e16a4349852081e3065c25881210a0203c4006414d9052125403f80f11fa21d24258805509361d343a887451c6e210c994924b11260a6412681290a361704286814c81e3080c0cb82ff14ce1de407842039fa212c40cb812105fe3b6c3a687511ed638dc40b924b22fa4e54298880f034a102c06a86390ff637bc872859309360134101440b8ef2319a1bbc1d10e010cfe112813d23790cb624c8040853f0d740d880028503120c9ef872720d6113c176833e84074eec86d4197832e0a0424a8557005e333414f803d163601cc25882030c721b2c0ce81cb037207446548cb700b20d7406a861f0be616dc29890530921080e0178ccd053e12c42f384ed0b6e14c4101429f896200bc2808cdd01ba1ed456e8c9a8503))) (q (ReplayFast.packedGroup 6 0x6bc480821d037e051467a414b988e00c405387530f261d346878ef719ea05140d5814b0fae238c47a81c50321052e4848225038a5012099cc470062328405387511c6e1d543cf8d190b7e0a5c7dd912b123614f409e81bf1709001607580dd011e04cc002936b0fe6011c08d910b03fe14d4248821103224354471875b028a1e14249400581d6023c06e80050a6a098407fc56d0cd50016075808f01ba00140f48577026603fc6c2819b038a0b140a584390c7a100420e42c58af24d347ff419b81ba001408d8f5d1e4503fe00281e901fd064608d8f6108b624720a5cc570bc232ba099c0dd026604240ff8535124e066c3f984f5122a052c0ec8703016623d449580290c0a06446a6819f1aed052e08d845b123a19647b0891311c60c7c48b80c108821d6c49484f90f0a24649d782970295042627a910b0386004c05b91611c9636140848397058a0b9c20292dd0639066e638852f1b2904ce06e81330a6a066c13087f50cb6013c61a4261997a1784632419b98e21784664413381ba00140f4819b06323614084839702660b141748697038a4b748b04109840a09845d9810886330ba448a419b82360bbc22d89471eba2452002c0051991023e075808e83230bcc9f58e92811f037404781910a6a340c18c837b09ea066c5ae8b590642101a1bdc08f01ba34640c8940b1a050c662b680dd1a1e328476c83d119e9064606e808f1a1e0c6408b8cf5032234645ae83418ade0c8626682bb0b8e17ea0c8c5bf038613d42bb821b206a161408d85310dc206b40c84319811e0c6406e8ca1006e029c3a987930e9a1fec687934f19ea06ac19081c50236116c1a084bd1a550d0626682bb166a2df42fc813d009a175410e84a104490c8606e8d0f19424d3c67a81ab0c7a242a18cc0dd194200dc05387511c6e34647d5912b095e14c468c934f284e33d408d82ef0846503a187c56d0346134a133c2bb0a6d09562df93e722550426226831c811f03740478109099a0aec9a888670b8e15bc0ff853503364dac27a840707160e34087830f0631082e25d83208213023c25e808f01ba0f4426682bb166a185c08484cd05762cd40ad886700861c0c155820b165e0d0460741099552010c7928eee811f0374084808f0172066e0e1814783fe14d407fc63d124d02e6400837f0171023e01f809d099a0f4430b927304a606740e1808f01fe16fc6dd8d4d16a635da047cbe10ba619c433e85b1028e023c0ad819a84a713d40a84109899a0f44084849504a60954381843d0e3e0aac43c8ab084ab01d4177842312a225244a19109100e12e2129c3d104a61c0c2c187290e3e0aac29f847508961c541bd84290cf21292129c2ef0c7a253a084c4cd0c2e49cc12a85bf04a614c408485650ab6056c420867b0cfe174c6e8894d23e60aaa12acd9519a614a46dd42538b7e44ac19b87ef1992435c672421389ea15dc81a85850a621b847c4912a81ff070c0ff8535124902e601f84f5017103ae34a80eb01ba2d745ac82090426094c27a81cf080e171c18982f501fd094e06e8c470062082465080a70eaa0f6431e85a71c01084e9ef811b01ba311c5ae8b591a3216fc7dd82971efe12bc695821309ea073c20386690bba49cc2f8826704de094c67a4211874e3192075c683039e13d434a820901ba03ac12a8210881f101c1c0c5c7212d095602783130c7a092c17d92870b1a2a2a108caed15d2101c17985c7062603fe31e8a8f1516095454640eb8d061a5410880eb098203fc7db840e838f0e041c6866d058a49ca075c03127be046c0758fbb10d21d6c3f8848f0a6240d421240eb809e00c49ef84b31b7603ac0e34211a7be046c34181cf09ea1a545768ae918f6101c2df867b0cd2084426085dd24e617c4148826704de315c129c35d04a61e6c4278734842331ec10884af2879084663d85bf27be046c108927320be0a441628c57072e0d742a882530ce6156a341c695000a30d4027863d04960bec943858d1341169e4d08255134d084e10493df14ce0bbc2d3894b12a21a0c10946958d2a1a7e15d80430a8e083234acf9501ba1a54650812319a51a5631e8f9527be0bbc53f820913462a0c2988255066d1a3e4ec8c72855b0ab4513468b8a620f5a29dc4b72655092e1258868838f02746468d5f1f7601140e384af02c23f6c2b1853b0a5a084484d444584962dda155c729088a1c7a0a3c5630aca051c29282aa8d131a5440b465d8e4e41ac228822e8aab10440ff8926883b197461a42ab8b620aaa115c4fd2436168c2aa85ad083a051a063c0c704551a160d689ac892f0d7406a849704a519760028c4684230e1c0b682108b4f08249ef82ef06fa252c4a889430b4e3cec884453d9942311c6878d1919ea051448d452d804214b200bc5430a7a005a0acc4c102b2153c2b1457b80860aec2a3416f87a209241ae816f24d625ba0b7c4c50a6e09e493984a302de056c2ef91fd0e3e11141ce437f843613741bf4533898a17e2293c03f1109107620e871f0daa149c1a244a585de0dfc3ac843d8e06105c394437f8982129425392810a9a177c2ee86f30e5211a423a853284fb18f417d857b0cba384c77a88831f9a4b04318827d24c6015c21e837e8ce71e7c29887f7225510060a288f08323116c1ae840103221f82335c24b1f9911ae235813f20b1199617a83e71df9) (q (ReplayFast.packedGroup 6 0x6740dc824304ca38a467e42658202317c25b924f05263f3c2608fab1382265212ccfd10ea238dc3a28f6b006e00bc06e825904ca12dc8bc924f0b6e1a2a132c05909821dec62881b10c76242a130c4b7260d09666408105260e347a088c02f00b2044408382439a3e04046be4111837215dc0f78107022108c600280dd1a424b0c66d416582ca3f42117c3cd05cd084e3df885b1be209f2099c1c50aee04ca103c5770435066e2b6813583da19aa080d22b0e9a3bfa068c5a50de9001600280d1020204d406e8c49096e18fc017932b1a5904d60808135000a03440cd81b7828e31ca0cdc4b7009e45c43474135826a001406881010c7e073c5c3819b036e081c01884b7021219848c782910b6e14c49b9917b0df2160c2ba857310ee4fc2103c1cf09ea2bd40e341b7805e03cc46a8c8e833700bc0cd820727be06da103c031096e0424284918f052e20542988df1206a3f946bc41b78082073c27a80dd170e31f4105817b24d60cf462c419b991e17a46de4135800a0344080863f026a4f7c0204135805e04d426089930ef612dc62c8c37241606c43a6890b1ec650c209acc8f015e339a084c03108410406068800501ba04040848d110b4a18fc5138817103a1ebc3df813503364dac39f80408337078c26d413581ba00bc696863f098a328c3888b3709b504265c380dd005e34b4083c06702d640ec0844101800a0374080810705760014068869f008600bc948807f19ce010c15d929107a22df41328d60820f001406880dd020e04d4080c63f020104d65c384c5094a4802083c00501a22e1c09a802f00fe1694083825303d207640e18041061e362a083c02f00fe16946de803d19ce3ac42578106828f1694156413582123e540178ce7006e029c3a6816b27be04448e88041027204d4915919d1b150426262816b134605641b2853f24e60abc6e88ed5055615f432e40d1800a037432080d1028e06dc0cd820702121fcc01781ff124e084425b89930982143403f4211987a079461d42078c82081c01884b713b5081e27a81cf005e037455d8abf188a071e260840e833706dc0a380050c8203740cd802f040e13044d089930b4a12dc61e419b81a203740028147036e00bc10381cf0c8213d49ef817b0982066c17381c714ee082c25b8bb324d6310c72183ea840f31144c48d16836f03440028641028e081c0e781b709ea0f320dbc0d1000a19040a381b7040f03740848554836f0014068814701ba073c27a864127be05ec0db81590982071c0cd820b176649ac10382e71c8629dc50b83eb096e07b4630420b898217e425188670bba4f620cdd3df02f6073c27a934b03361bec378837d05ce082c1f58b22836f073c0178641036e2c0425784b70c2e0df463c8c8718aa27b463141b7839e00bc27a8641230e14c40cd8c7909e2493a0cdc5bf042505eea1a86a0828f051c00280d10c8203740bd81751f2a01749b58f951a162d2427a83210ade101c0c8c17d033a51ea0bdc147000a034432080dd02ea3e54320807b9a0e1cd403d884b0a6238a41a8414781ba001432080d102033e54936855481a3037400280d10202051c32089a10b4a01fc29d8c2a828f190401b860d015e169452c8c3c8203001406e80d10c8204040a38c9702eb16944d04101800a03440a38641020226842d2814b824633020a3c05d0c8200dc4ef8ff5129e1694257807f166e1292080c9a10b4a12f403f40d1a7be034400240eb839615040b08e510abe08b4237877c81a319047854005800a034407581011b1a051c6d580dd1a5e324486a87f30eb613946b141478202363406e8d2f1b560bcc853875b0f0a43c41e88d62820303ac611810906820402084c0dd0211040607581c30aee00fc058821b05cd03ae06e8d2f1b5607a467487f51b1a03ac6df81470236178464880430201051e2bb8d2f1b56071417980c10eb63dac7628d6302670b1477b4101806e07a422d874b035e029c294804d0ea6374c3c9821d027a3f2a075cce919561d346f88b7681a303740028d2f01d63e5464880d11b1a15b40f68fe50eb61e14080936b05e60eec08d41019b1a4f7c350811b1d3e358a068c0dd000a03ac0e784f51a5e03441e68dbe81a313d42bb88bd02364d2c37090350a623e546488031039e308c14b80d110da29b43ad84af01e61e642a0856f1ac617741ae817b0be1034614b804f0062077477b919d1022358c06883c306ba040409e822f08a60fec43587dc820309643b7810081d703746978ce9006e03ac6c681ed014e464c3a687371be205d47b140eb99d2037469780eb192204cc0ee85e0826706e477b88110462358c23d811b0362112c12140eb837215dc0f78ce901ba34bc6118b87011e03ac0ee81f3056e010c3a5805b0a8e374a075c1b901d6010423d8e8881d7467406880211dee358c02180370362482c3a88f3f057626ac19b8d5b0205023e67480dd1a5e36fc655874d1be2023c0ee8fcc811f36fc0dc80a119d23bdc8ce8d63011e47c4381847b036e476446d408f8026046c17781b1246226f493585470a59001606e80eb011e00146238d0f02661fcc67a8145021207fc29a8d0311c6067c0c881d911e904268858047021104ce06e8147188e00c465080a70ea61e4c68785770266052c6c2819b038a0b1467a8439028a06ac470419b83ba343c08d8f5d08b6) (ReplayFast.packedGroup 6 0x120c3298523056a065c39340658e6a3a9c7e6406386de1574571857924ce4e6c1ce405b80c21444063809080af018c32283611f2a0954047805b00ae00bc0328cd90af60402032c08f00b600bc266816b06ca018c02b80f9006e040c81d900307e215ec032804d1aa607740d2906f0415040e0e880630c7204046d7816f1b910406174810080b7018c322805b011e015c031816b136e33740818ccd0086083a081c6391f39016e04784b1095e018c02b863902d6016c66e8cd900ce40ec6668565007a16fc298944e80b7015c257810305d6016a081c2ef1fa21d4471b84af02d6016410480750aca0f44298853f06fa040c6918db31aae0d7409381b113aa06e46c04103a2564b0c689408f80ae336c02b92c31a41015e02b80430576151c106805680b70aec0b5818f0b6e3d9c19b405780b63e54031845700ae023c1898103193209943228f9505d233540809111093e4c3466787b907960e9c1fa8cb50372274a081c0631f2a115c08193fd0c8a328a081c0630c8a115c7ca82f306260ba489a83a10b1e2972047c63919a632844c3864519d1015e0318645011e00dc02d8f9500c618e417480a70eaa0f6439b810100ae4b0c26d8d15261a19941f48c06820313140e8810123e211ec38184a7250214948fd842b0bba1a8c72d8722811f016c22b808e80b7018c20a81031f2a018c31c805b0c8a00bc64f8cd1130e339a02dc1031f2a32846698ce500b604b2081c28d011e09540bd408f80c6191404740d386ba06c407d4057806e029c3a88e371e7e082403a816b13460f4429f853106fa0cdc89585c10082015c13f835d03620a7c535810301a60eca02bc0a70e9a37c410493191c26093c02b89b5076629aa0bdc02f006e029c3a687511be238dc149817b03a247c423d8531225634b40e38fcc82f700bc01b80a705261d4471b8f3f0e9a37c44d183d10a6205ec13e429397aa2f4468b82131b7905ee01b912b1a5a0104709835d036250da047c4cd13461dec2988f951fa21d346f7817b011e34bc6b190771b190a3612a80dc84ff33b41108cf684fb00bc6a582211ac1099617d8c9884271d54109874c84b316dc54f417b8ea238dc895817b1a3109563228062846300bc668420f84ce090a105c361008605ac133802f1a3d071e0ee8e8882f71d346f8875510b61efc5ec8bdd04f905be2df816482b300f412a413b807e20046e89290820f0fd430440938ada2dea031c093086a018c0494099a6960692049c093098600240ac816b06ca1bfc38f82ab0e2a19e46e8809881270024301809301b205ac26685630aca166410683650a4a13cc1464093801205ac27986ff138e0a849a581070236133410685630aca0aac38f849b0a4a14c438a85b70b8a154433c8677080e04ec13c819d01260a440148a9f197a32bc24b8cd2820f13cc45e847b03a215d494489ae81d70aac30c4009800a002405c8dcb01d6367c0828c85005e372425a8d5724da50446c040eb9b96039c1b18f95190a073c27a8bfb080e4f7c02c80eb1aae041c1388d80820f013c656903481d700bc6e480bb039e15040bd86f910ed02e600280090172367c0758c85020b372c2d2829306c503ae6e58d9f0b4a039c0178dc900ce2df4252894a817300240028dcb19ba039c1b180bb017232140828d8101d618ac6ab410599ba00dc0dc904704c102e601781071b9100260028009022202e4082827f01ce099427a8bb1007e12d469e837f00b218ec0b78d8f0642071c2b781908173041406e8d2109ea36745fb80e70172320c018804f21aa1fcc3ad875d1aaa1e143a28145262243c403e84af1afe0a440e1856f0702082a05ccd9d096a355427a8bf701ce50446bf81c3038e02e2082c0dd020a01fc2d2802f17de347c0f48b79190209641078231064215b42b78d7c84b30764129423197de016410783210ade50246be420f80b20f446a984cd1b5e094c086835d12d904166ce80dd1a4207a46e391290eba1d141078c83020a1fcc9888d54841f03746908dc71b3a07a4894875b00b62fdc01f87cf0cb6159c6bf821b0ade4af419082e682230444004412d875a3842088d3df041d0026002823102220024096417584c6326a096c63b02ea330a004c11104620024002825902590a4e0f48b78825b04b4132827f8b4a18ec4d0426598d612dc260863b132504b6017807f1902169439d812c84b3001400482310222037412c84c300ce039c13285a51296508c25242658442508c6c74259805e01fc68f85a5005e1fd4096cd7d025a07146a981ab1211090e0178cd884630024002811119b6367406e8d210fea35fc0e28703025a509c6aa853103562a7c4858605121d04469ef80088203134426e88bc81871acc2554009800a03740888009005e04046618c9b19b216940f48b79185e019c262863b2846030a080c1011fa23dac40b8231096e1152118d2c918d504060178231098a019c08042319b36347c19c84cd009a040613f92008013037402c8cdb1a4236740f48101035e14a419c85e11afe371c004804d19061314a1182ef1b6223e423c82bd037e3552088c00504620374073802f0222326c66c8107185e12dc12186d3196d090e25b8031005e336458d81b904c21fc424787b50a6233342c186f90df61bc443b80e50d01044601780dd00b2039c7e8874d0ea237c471b811104b2))))) (q (q (q (ReplayFast.packedGroup 6 0x354a086c1cb018f00c425b86ff018e160c31c92e4819f027c0258031096e039c3de84fd00da033c4b986ff021a14c429c853f024a463a086c6ff08c201b427e84f304ba43e41ff409989e61bfc04c80e2819f012c06784fd0f7a027c01884b701ce1bfc08685310a7214fc8c7878d024b05a431c86750c31043627986ff269647c46068059033a038c65b920f1951038e25b80c724664632067c031096e039c00bc1cb09fa1ef404f84f30dfe2edc36884e704d614c400b918f0b5a18e4832409183aa100c9974051806212dc7f280d503da1d6c2708ffb1d75012e073804b09ea014416d80738c9a1bfc37b86212792271c2bf85af00e501460738051009602443f991a109ea1ae425b80e300fe00bc53280cf1ac204269898d8a819f01fc01784b7019e4bdc9ce8d7481c701440258ee90906003c9dd93bc819f00bc25b8505008209f46b0404b80a2039c02580cf010200bc32680c71656122c2db89e2819f020426a40c7896e4852040c6490f7a13cc04f84c10456278a025c051096e039c025802f0102031c0718ce6818f1404077408181ce0144040804a811f087c0d680408103122c25b803122ce205c3f8848f0a6220643a285b70ca60f5a025c04b00fe0204063808f005e306c6b083a50772362a047cce71962023c59d83a5197e03542b680550062406466a40c7809601fc04784b705520aba040c04b00fe072c533854102c209bc7288fc313ba0db4235404b818e012c27e806d0f7a12dc08481c71996351490184c10baa177c2ee921b0a9e15341dc817d019e0e0c08682d1038a0da4040410d808248bc9058e971df2059c5284109856a04242a08571061a05f40ef8bf501eb15b47a9404b818e13f403687bd006212dc086804b01ea049490184c10bbe177490d854f0a9a057c067838302da0714379939282db12dc9178e971df202bc0b3c5310b6e18e46f0415f80da027c243412580da00c425b821927760e1416281d109fa1ef438e40f581ea332a086c031096e04343de92030982177c2ee921b0a9e15348f386391c7a047e8fe862e822f08640e5815f08fa08d2086ca671995031e06382b5098218ec0a786608213150403687bd04324eec0e5815f070a1a6a07ac21908fa39240fa8461061601b427e89730f7a3754260816d07823b840868234818f0aa425b80c702ce141466040c7a5ee141440a8e2919690206238822280a3039c084808100a2031c16d8b890915031e8b182db09ea2d2432485f30a720622028c081021200c425b80c7005e014416b82d30916459c40b8819010e1fc43a2848f0d26045c07a814516a23e44042800700a6063a08bc209022e047c020850b1a0901460848081018e13d401884b7265e0494023936b11d64af40ce8191028a122c8b385a516a2205c40c881f1a0a2d0c59f87f11ab21d143ca85b9091e3e440428225043e0bfc0298051075210c43b24191896e33c42858cea824b4cbc063802f09ea00c425b8125028a122c8b38b51102e206404387f10e8a123c7c880850a621a4c00380530522063c04481d9002606446968d1b1a0a15dc99081990982102451941918b7e509c67d418f831e16fc196418f8b6633ec68b9177035a070c26089f4824b33dc44b8cec818f13d401884b7018e0b5c16982031c82232407a812507f2346c1348d04824b12dc464811fa5ee14142f5881481eb0c3c67b40c789ea4824063804726d623ac95e81911a15031e90484b705d1020608484b7009e02048b882db0c46458c16d81ff00fe12dc26084111421020602784b722e2013c084808105a603d404580c681eb13d401884b7039e0bb4092848f0a6216442c04081821213d49979209023e020402388eb257a0d3a040c109265e482408f804f096e03d40458d970102063c284411f8116351207ac10924124cbc11e811f02fa03d406a8bf509dd047e27a85770386219495e40f5806212dc0be84111d7621b43ad87f1091e1ed407a811e847b12dc6a28d3f04b634ea101cd110cbe342a092c03104c1042625b812101ce04240928c97091616dc3168c97091616dc0178c9f0b7e08f464c4125824a080a19cc56d232d049631d8031096e4bdc8c78817102a14c47528e29192a06e498a85828213042402784b701ce022c092804f096e45c458582a512c63302092d171199504263bc808b02f6130424185230ca61c9c9ef877b0de2112c0208cb122a620441388cbe811718ec25b92f7103a216c85988151be21414027810901164ccc8ab812510d90c764b98e4904020e1c283431980da13f472483ff0272127422e430f99da096c67842f382c24542176c0310fe20982174cd110a0a341a162c2ed25324ee215bc23b20c63f42157c02f0a0a334214fc3f704ad0a4e3228610851b07a4377422b8be6172c115412d825a309213fc04f034607843ea90cc84fb362c12ac2550efd02468d084fd1802024427e8461061601b44b987bd0432073c23e8265a2be08d212ac3c90ee9047e08f8d3a849f07845ff42118c9a147a107d21b041b15341b5861e8417074438e41c78906194c03693bb20d5065e0ce8bb6831f18e4343417b805e339a061c6b5018505be2808639001102e62808639017105ae0be80ef18cd04b661b80ef1855049e208821082074b0c621410187b61b6c27640c7a1f6365a048c61b09fa01b42a783fe811f) (q (ReplayFast.packedGroup 6 0x408c31d85bf1c4a012a056cb5f09ea070c4759435004602b405b93ef051a30fa080c821047e1e7c37087f71d32506a05bcc7d1b9a3122056cc3d18d2313463980819e26017e9858820804713d40e188eb0aee0b6c76481952232458422483db0202199c33a937d06664da200bc0930aee00bc0288015001e039c00b807f18662b949618c45021a450c29c8022802f024c2bb80a100a20054007850101ce040c00b8c31015a003c0498577002a039c0408c4303d242dc3ad8f6b032e463200bc0e7001e00540288093014215dc0818017016e017c095828d186d04ae0d7918d0ea63dac3c988170b4a07a495f93d70c72114c491933520d502de28080bb025a06bc8c68f6b102e01b427e87bd0ca6459c257921b0b46153c2ef812a802f02842bb810302be005c55b8c2503d242dc3ad87af1e2602da00bc4f30aee06bc8c68f6b102e4afc31c86ff0a1e005c039415f89e613f4216857701420d142ff85fd0f7a039474381690e0a2e9432484c106d617ec93586a4820730ac569810318e613cc0b384fd02930d142fe85ff0bdd040e7b282210c7612bc6348fd1056a1d541ec85ba815b0104077810280bf309462481af024208840fd84af00be30fa049c0e7001e00540288093015a31b463094110b4a15b4629864f008a07542e78040815b02b40ff814902fa30ec20885a50a96319c31d865314550526056814903461fcc08280f28293032461e40f3a82230e2056c7f309ea1ae40c0802f015a318c063cc7906be3152056c7f309ea1ae40c084fd00da39241ff8139243612b425785e5015a0b6c37b409380a203cc00a800f01ce024c0a4815f018e2a046304149985230ac61b856d0b4a193a063c15f016246347b5881715024b24633409381260524636409382d60b540638c2d1852024c612416b89e601ca082c3c703c204120b3d2c3187903ce0288015001e039c01780f300fe318c5408c3281e702ec2808081025a03cc0afcc6d28fa05f20a4cc61150230c2092c1e90dda4afa086c50101de323a082c305216e1d6c3c287af059e05fa079c501150205aa028c01500a2038e0dc84830ca6034686d872703e6112ca00408ba5863122042cab704c9014600a800f00a2073c81e87f3010a31841fc86fd18ee314c2b6808a810b00540288ee900521fcc0e7903d001e02140688c5d189616fc581823e81a315b41e3925d0eee069c3cb8c4f0b7e08ec14f8bfc81930f1c06440cfa01e4c02042c0150fe6073c81e9163001e021411940ad815a319c2828c5c815b02142828185189d021663e835f18b1014600a800f00a21de40424051802a003c02880ac819315b418283b6815b30a42b6925d015a026205bc2a51859014601b841f016202dc02880c918ce0dcc62440c9816e01444d880c7816200dc06380ab0eaa1cdc58e8f131875014620f80370a021de4633805101e502de09080b1083e02dc063927f28f6319a063c0b128f6317205bc41f0ef22c7463340b183520a72056c1cb05e502669df8c29034e309a042c6df186101460a48460802b003c00a84f5010a317c0e1805126d631d411d8099190a442c05b801322c20f0c20682cd057e506a04cc00f00a202149a38c5e80a30054007808518be070c27a8051045e02da028c00f00a231ac02c8015010a317c0e18577215231d4a1a8c5108ce06b41ae88fc80a3003c00a808518be09dc62084f526961b840288c8502de0c14986884b07b237c441b881d216e18cc2ca925e810b15b40078015010a4dac63a85010fe6055c62880dd190a3104045c1ed1701021600a800f010a31ac3f9941118a102160078059002a1fcc62884f5039e0f341af8c7480a7069c7834051801e00540e78ad901ce1b2a025c84b0c0d00560078c2f006e0054635804b02de3c72025c00f002a00bc6408c6b185e00dc56c80e7154a317c2bb80e5004713cc37f81890c3e191400bc61301ed00560078c2f002a003c28080dd002d00560078c2f002a005e9618c40802b003c0178c81185e2b64073809f09fa0054257820e802b003c0178c8109e600dc07386ff242a005c9a5863918a2317c3448508801f1404007804b0012014425b86390a1220643a28015004619842df8031231e1a4c29884c10aca265409e91f9010a014c8bb4023820a367a00ac04b0a02003c06e8031096e039c01181cf001218e48c785090cc214c440a85b723e240d48bd86f90b0637c437d80990ee201442ee808b0b6a00540584099969e3f945cb408b90ee0b9a011c04b0a02003c0048639006212dc8f3802280a3140406e802f1b92022c68f40238a02037466e808b1935003e0078051009600bc25b80230c8a026468f826300fd0266025805102ae016471d87f30dfe12dc07380990a1e14fc29c837d138e1304747871f132e25ac36c855281331bfc073850f2286271c18140238dfe00c425b80e7039e160c298918f0c721aa2007c051001e1914073802300fe122c2db850e80471bfc04e80e70f7a13f4011853f0a721e3438f81690cea1c52011c6ff181a070c3de809d09e615fc9e485d9015a0c62007c6ff00a200c425b81cf1dd62edc007858309ba15d4064853122a6008c8c74051809612dc04c8051018e05d46614051991613cc37f934b018e32a464d8051196d031e063819d01c50266025802f019e336404c80d100fd0266017810d0132) (ReplayFast.packedGroup 6 0x3e67d8800081e70c1406d884b0585036e6f88e25111d031e29f8dd6815f000428080999f62015a049c3130ac1022e789930b0f5901c6229846d08fe0cfa025c14f051d00861f98636802f18fc7728a26802b070c2bb8113221500460e58e510a8205845338049002204641168fd70042110c2ab400f8636140431c80048003005c280804b001e005418d863f01ba0004038808b05f613d43f980930386442c1e680131c9607746c2831300ca050421c88fb18d2085c4724093802a022c17d831b002e140406e8071001e07fc1898127122d022e28080150636005c038800101ba18fc007804b187a4afc27a87f3102e03cc7528c3b27f6070c1e68c3e810b44444254071802a0004038804b09ea4d2c370864b010901c600a8085001e012c038808b26d6066c630408b81160054007819b18b901c6042808b0096073c27a8071095e005401782fb0002005c280831b0c7e003c7d485410126044419c911101f22b3463187b9080e0c9c2ee85c702f1024e62791c118b9022e00a81230001021600b8501002a0c6c06e800f000218fc02584f5010a30ec9a586e1104e182442583d9106e2074a20858d24bd021618d80dd0ada44b475b8c3f0f6e4dac9548c4280e3000458080148003005c2808015063603740078c49036e005c007807118ce012c00a8501063603740178c8f189218fc0428531000212bc18d80dd18922bd42b7918b0bba12a426f887702be31f2042c00f002e01c46339211009501c60078017002a140418d80dd03363122000c63f05c200048c740518f9e159c10d400f8096005c25b8031001e484c31f8817231e3a94298807109ea443c0258501001e0c6c00b805101ba12dc31f9213103a1efc40b87af102a2764042936b011638a4321408b865e342a042c04b0a02003c18d801701ba01c44c484b7242620544ec85ea80e3014425b85010636037401789d91a5a4f046884051896e00c431f918f0a62484c280881513b201448bd856726f50146298831b01ba38a49088d048097014402580170a02005418d863f01ba01c4612815d185501c600b8501002a0c6c06e863f00a2012c01b8071014e18343aa874d0f7e216c6f890b3010a0bec1098fcd0652085456740858b4a30f2038c0170a02005418d80dd0116014602580170a0212dc00789d9063618fc01780dd015e327c9e08c968097005c280804b063603740178051012626442bb81b903de02646198c37156e30940918c2d018e0f4c18980711daa0212063c0170096140418d80510126026406e8c25186e00bc619863f156e048c61681b3037230c424f86090dc2160c240853f06f20bac1454099a58600dc0dc802f002e140418d80dd0c7e312455c8abd014e183476b87550e9a216c3bb81650d8216f42dc8569164a163441d8633108e0bdc2ed4093802e012c280831b00a203740498c2903363092049d2c3006e005c280831b01ba30ec7de80a680a300bc280831b01ba18fc25b803113b2463c29880930372014464f8ca30982160c4c9898d26f61c5c2c68998812712dc909881513b2140418d80dd00a238a464a4017802e4d1c00b8093013200bc572860301b20a4c049802f0132318c61980c7150201fa063c02f0132024c00b8ae5020102b60e886ca802f02b42bb809d002e18fc04c802f0126180c06c812d186502b604c802f0126318c0568c33002e18fc0178c87018e4f8403f40c78cde38ec06340ad812600bc04c8c63002e321c01b85f6813b070c5db40998132055c04c8a65013202b400b809d1c76024c31f80db18ee3184621818d18d9036e0b38c3b01b6317477d8f1282cf0bd4a0383b0813b13f43de809909ee027430180d902ce15dc31183450c2a17f42ff8e872835059e05680170132024c0b390a903aa0bd40b4833918a650446364169802e18fc06d828902f9059e0568093002e18fc17a816718d23174a038c7682cf18fc1fe81e30baa1cdc2d1881d26b102b604c81cf2152005c31f8093015a523c0b38c771a4e31820b3c2f5067230ec62e815f85ea44d4290859b074102b604c80170c7e0c6c3018eeb27ea00a42d184af0a1202b49ae410d88b6202495f40db98c21cfc0be4099802a0c6c04c809309e6057c615810d102a036c4168c310e1216941568c2509fa01b472493f5095a07742a281390b3e0ffc2b3902a821b024c04c815f1856043400a40db81b60052086c63f257d0266049860301b202640e8810d156e1622086c09903a21c2427980150c06036499f84af0a2d026600a809302be043461282fb02ce12bc3bd8a9d184e30c46148099237d043630180d902ce12bc90d810d0b45059e049815f002a30c42799213102e1ebc37f934b255230a20afc0150c7e180c06c812d8c3e19140958613129d04ae37f861f0c8a172c2e289c70ee203da086c54f0f7a177c32293f6820714c4314410183a2180c25f40b78c721bfc24d4093896e003c909881d10b618fc3308031231e205c3018092815b463c40b881d10b6024e3d781e30d26024c28e87ce81271ebc17a834901261f3c31986310d8a16a482d40938d561ab431a4051896e4cfa00ac0171e520052025c015002e008e3818522802f0054007802f0126005c27a81c311d6012c6438c79286a008c62a8c8f0b7e0402025c01709ea005404981c311d6014400780ad0dfa31dc01183050082))) (q (ReplayFast.packedGroup 6 0x19241608fb1099e0f443148f290dfe01cc83e81db0a72033c05084ff06d501c628080010136015c293807f24da51dc5948d47282235c200dc00100360aec1ab800e8037027431c800f00361bfc4e3804a8037003c04e80710dfe18e44e3860301b2143c00d8209017616940f4892320fa07fc39481c51eb901c6000800f234a027431c86ff00e202e4067c0010986271c007860301b20b0413c87290556177c6e183348173006c6e68230815f2fbc0254041801e1914020409d824a006a038c00f0c0603640b5401b800202bc03f806700361314026c0c30097003c30180d908c900860d880fa8037006c0108639015e01fc020c001001e469401f8067098a030c98e86ff0e520aac08a813a803700840578cc10c7e006c6614021815e0084020804d001e000401f931d02be016418283bb009501360078001007e4c746c783dd1b21012e5bd817d0ace0272020c0af004202ec0078cc305f619142f34021815e003c00091a51982006e000800f234a01fc30180d9058243cc652861f1e5216dc0458cc4801f0004280801b06c200bc0078d2d097a012a007c021001e01c4280800100420c6c02b804100360d84688807f1fa21d5439b84bd1e26365a020c01b000214041b0804b0082328c026802100360004280836100820c6c02b863f021a3442020c04b0172036c9b58021001e006c067804081b7012c000801b097a05ea067c981004102e6000804b0086006c28080210636015c5e5807f1996019c15d82671cd64dac02083a702fa070c2b78781048a171c139404b8096006c00085010172136c010800f0bd902e60258021001e01c60ae80208097008428080010636015c00d83611a22365c31f815e8043008400d8001009600bc25e8dc8809b4dac02040218002012c02180210a020d8400d80d90566013401b8121105e12bc05c8b611a5a099c879813d19ee16944158ec5035634143a993810f2618e4038832101ca047a05cd2c30099023e1b780e103ae0cc2026c04b000214041b0801b009a0c1c651404d8042000402582b30086006c183817b04ce43cc09e8cb1060a16940f480c10ebe3ca43c9808e80970084000801b009a028c01b802f0096372425a8d570356169405c938080970134000850106c20484257804a809b0084000850106c2006c02680db1a450136026802080bb00fc044404d9e520134000802f00ba12d4067404d80360104000850106c203fc26d8ca3007e442c68280d7009a1f2207fc01b008203fc0808001007e00bc8858193095e006c0008dbd1b160b0406b804d01290406000803f041214041b0801b2216040426181ff049e247a080c02f0036042207fc001003605ec261804b8ca6012a067c01b000232c401f819280bb006c0bd87f31ac10086000850106c2006c010805d0242033c07f92c31a2103fe8088000819f0004280836100ba006c0678d1103fa365a07dc35d006e000c07d848d00160af2067c0011f62008202ec0210002040400d802100023ec466540218036000428080571b3d001618d80048037006c85d801b00ba00042808361004201fc0678d091fa21d5425e83d90e6a341a067c0010036017403f803705822c942ea86530a6501760008501083e015a025c001058252243008be101d50086961801b819e017400d816f0a02000402b804b004203fc000803f04ce4dac08885a5257e205c40e8ea50f5e1efc42d90b30e7e494c3e78609069216f42dc856b2605044600085271a160bd419c817d0002131403380c3206a41042b740ff8042012c02e936b019e000400d816f0a02015c03f8361005e01ee0868d248043012c00d80cf00f614042d2805d26d6016400082bb02de00fc1b0802f257e347c40b8815103e13342d082671d4a021c714879519de04f467e81ad28260894010930c819f033c0a3804b019e006c0b785010002015c888884b0c121b8407980f9882203fc0be40f389ea3cb2067c01b019e036e0b78124819f017400d85010002015c02584f526d60164182833901b605f4425857719bd01ee280800100ae01fc2938d0880bb012c00d816f00ba01ec06784f50a02000495f8817102a3a94714873509c615dc0e1915d0c11033e025801b02de017403d80cf003605bc92840cf800214041b08d1280f71404000805700fe149c03d8d0880bb006c0b781250002140400d805700fe131403380c3009613d406781d900ba03e2067c01b02de049400d85010002015c06780f31812363a067c0010096006c2808057019e0f4408981111b21044e032858f2259044617d84f51a76192c8e086e10221033e000801b0a0205bc02b80591b1e16fc9fd83d1019e212c4278d3d0b1e37c43cd835b01790446796817c81f31c042ee928109ba086a00dc04b01f2222400082d3003503e6000804b007e02240258111000200fc0c9809b01f201fc936802f1a4a345c6028d0082230004025803f03260b0407c807f0b4a13348868095027a0134402819d04a5040601f819301f201fa025c0010a020d84025805702de00bc0808c971936327c95f84bd102e4fa464c41018a0200040258057020212f4121814700fd0406025816f02024afc0a38817199a3a949fd41018a02000402b814b198503ce2df828e809703cc2d28001099a0b040254063837a018a079c0010a020d8407c8c97000201fc16084c501e5) (q (ReplayFast.packedGroup 6 0x52a120cf95029e013c1204217842e13d4045863d0a5e0a3c62681cf15820562147c21701163e54936940b02f9085e04592c302962ad4613852f23de32a20d1d26d042d041627385fd0bfe183c8dd408b8d92041496181a303224b0c0458093051e11dc153428fa586022c049828f02f211dc5bb428fa58615dc0458249049e299c0dc934702f6052c233828f0235022e9618dcd02f201fc0c986ff13c6084415085b70236022c0a541a3820a068c15f82af0176066414e84d904490a7615f82af09ee1bfc9a5945b0eb60a7215fc2bf058a2e640b786ca857f0b14a478209057d0b160e181cf057f10441d042af85b60c6c073816a8347041485781a31fbe05a20d1cf9502be07a41d081058d920abc0d182bf02be4b0c0c8936b0236011c082910b02490afe36482af2586068c0c880471dd1068e71d92c309e601fc0c980bb057e0c4c0d1811b05860ddc9618179060a02ec0f48917268e07fa0d1c0bb057e0c4c71d92c3060a13cc37f81a300224d2c0a591c102e9068e96183e3012602ec0bc845b03d2068a15fce3b2586064c15f40c181760302161c67b0cd217241cc42bf85aa05aa157d2c301761b240578167055e073c7ca80cf040602e415f948f02450afe27a827101aa046c277870905c60f0c2c283b52709080e101841a855f4b0c05780c3057e03645bb875b0f0a0b0c15780b88587030c878824702450afe04e92c30a9602ba15ec1d50ca25272157c1d50a823032156c03b0966122207ec14501f90aa6226911f062d077e14b81de80df0e1c1c9806f0a0d0a9e961829d01250a3e1ae828e853b0bec4348fcd214e047402b8410852718e4191428fa58602bc05d809305f60a5c499850312a90a3602782fb250d0a2e2648c18851313cc0eb83010e120d52137c1b90aee3c0413782a10af210243f64003953e356c001413780161d4471b87550f3e395c09b427f8b32046a13ec56d078e3dec0c1426b801a0592134c17901de0642133c09b01de05a2088c09b001a0442132c00d0a55098e17180f084c32204091425d810e1ebc87f80fc84b73f5c0aa8548849f2ad402b413581b604d408e41bda1aa1d6c364803100ea4cbc16981bd0b7e0bf2121c4b3006221b46db8a6d0eba16dc14887ff0bea175415c423f8966096a046c1cf011908f6044811a84572324115811c846b061409142339e52046a118c1ad08c508be8418353068908b608a8271028108ae27a8f952342390408d8185029d089602b80da844702842bb8344844315dc0508345075e0a9a10fc577037e037c2bc88f91e2a13e48e582ee82a70f1c08d408f83ae0c341b782d1225e150c2ae926702a6023a10bc0b9180a04b210ace710151084e0d08122841f18f44c040c18332030205fcea7017d08362df887f2255001631c800480b7105c02d420383a650d209fc385027d007e00f852c83fb191435441fb8626257a0f9c1dd1dee10420f7cb1d0239078620f816881f71b9c7d980fa81a700d406941df88b60c920e8c1c302361a140e3c4f506fa1a74351941a837b048c13f80ce8347245c7ae8958820b068c08241b7852e030a0d9cf1301b106c6434876110b6092c2cb8ef4800300041ea41a980023d3a0ccc0010759065e0008ae8832b0004576411b8002046a0c9c001165d06460008ce8831f00045bf418d80022d6a0c4c001177905fe0008bc082f7000461a4179800233220bac001197905be0008bc282db00045ae4169800232420b3c0011b7d05960008dd282bf00046d5415d8002358a0a8c00117ed053e0008c568297000465741478002350a0a0c0011aa904ee0008d9c825b000469b41278002340a092c0011b19048e0008d76823f00045cf411d8002319208cc0011b1104560008d7e822700046af411180023232086c0011b7504260008ce4820300046e340ff8002304a070c00118e1036e0008c8281b300046d840cf800231ea061c0011b2902e60008d4c815f0004669409d80022f6a049c00119b501fe0008b3280f7000467a40738002343a038c0011a31019e0008b58809b00045ab404b800234aa020c001188d00be0008ca080370004697401780023482007c00100ae3672000c001001e018400b84cd009a005c00d802f0c7e1062017c017005e0004007809b015d006e2808001001e026c02b8017023a006c265804a801f00040078041098a019c061804b002d003e007864900020b0400b8121095e219c0254041805e006c0078d1f0c7e191404940178002005c0398501001e469402b8040802f1404000800f00e6469402b807f099a01ec797829100e2169417a801680e30004280800f00e6469402b807b099a3cbc01f931d09ee25d428880710c7241c2038c001001e01cc8d2807b28ee49b4280803f263a01642668f2f052213dc0a8819d00ae01fc038809d073e34d204ec03d04761404000805700fe16941af835d1afa0944258879f26dd01ee00d85010002003c03991a500ae01fc0178d1f0c7e00fc98e807a80e70004266809d00e6003c30180d900ce030c27e809f041d01ce280800100e60c6c02b809d0c7e006c64b92bf097a205ca2d8c98813b140400080730636015c03f863f005e003c30180d9257e205c3d7840b09ad01ce007860301b20004039809f01362c6c0178cd909fa08342534073801e13cc00d860301b214040008afb1936) (ReplayFast.packedGroup 6 0x50bc03880090046005c02b8073004e3f443a88f3f0e9a37bc05184cd00860aec3e69339155201ec09e815b0356000c2988019284e43c4093401982360bac22d8947003209b2013c0090046015c0398017004e046c22d804f005e06bc0cc888100e20f9c3dd832505220d5a027c0090046005c02b8073004e046ca0a8247024d009e011826300120c4c00b82f5005e0adc4a082df00e1008e004802300360b0401385b7099d009e004805d005e0484257802300361924160802700f61fac8798458804f0024011801b00ba00bc029816d00ce06ac0818a9e804700240118071004e1d54031805d015200ba013c009004601c4159805d005e009c2db8e331ec9009e004802700f60174017802300e2018c76083d90c161dac004802300e2010c159805d005e05b4033846d08fe3e9404a84af0241009e0048737004e049c011807100c60acc02e802f00a60204a4c811b078e013c9d2408180120acc0b68067046e0914166808f02a5009e004802300e2010c0b68067014215dc0df8f0101be15e41e181631f4a009c166406380120174017805302da019c0d581a1035e01ec093811b0aee0b44031402381021cdc01140818012017401787551955008e004805d005e00d43cf83d90b7e0194004805d005e00d418d80750f3e0f642df823b071e0b24166860b04ae0e8c13d86c30d22008c1514065847606ea02ec00900ba1fcc03d405d80120c1c038805d0236014c1ae81ad24da020c093405380123ec40394051801a0462027c78b0f121cdc3a981cd059900b601680fc804b1bfc26f84dd01ed008e43787a4801300243f98022803f10cc00f855e8047008c00480bb0d92004406440238046013c32d805100ca014c012802300124b0c27481f30caa20cc26382431975019601280230012022c96180bb02ea15040f9886d0a923bdc12d875b02aa04e402487f1015e298c3da4051804a0024961805100ca09bc0ba4065a3de014e0128023009e0024961809309d2196c65b402580120af4011804f0012150485880d100120114044811b0012011477485412162008c027808b037a062a011c0090fe600240128023258613a40298c2f1852195c40991e10cb5014e145800880a315b475b8763060a429a012c00925860f440bd402380124b0c012805109d2008c0cd8c2880a3009418d8009258605ec9a7824f02ea0abc0bc40258fe60022011c3d1001100568d08a6480131b24045802309ea009404680150012014408d90fd0109014601f936b0112030c9fe800e8013008c00a803f03d2002404480c100a21d6a004c08d023606b40f48023002a0094a08805300ca0024183926d04690026045811b0c0602ec08a81c30626066406089bf0eb63d7475287af12b20b2c00483e90c721822032c20f0115014e0458081023500560118025011a005402980e103d2504408e84f5038623ac1d080ce80a7014c119802309ea0094046808b010a070c03288eb01850216208817d04623c1a032d03501e614c4370820c80a7013c046803b0046051424490d5095e1d6c3ae875f0f9e1d143c9856700fa0a4407c81e9011a008c0d6821d08a613d404586030ca6031c93992fb05a60cea00ac02309ea0094046808b002a442c05981d90236014c1168271041e05f2029c08b01c2083c06d4015804a008c0458047002a038406d80cf03d2019200ac04f0046011c045865b002a04542978122802b013c01180470026009405d81c3002a45840ee82a9089202f4102875b02721ebc0d9808b03620bec4ae40258046014c042804f004a02fc068c65b022902fe0458023039e13d4012808d234223ac08d8081046902167ca822b01b5014e0458603000a009401184f5039e0214125856722ba014a042c31b049e04742b68134804b008c012808b0176232407986e100a608940278199017e1822029c08b010a1822012c1b50116180c31c800909060342011c6c9004a023402981b90046046c07192c30116024c127863d02f60a741258869051a1d6c2c68ea5020e2422011d2c3011602ec4f9817b0046024c17d863d04960a342c681fa80a74b0c0ba80530e6605ea029c1ed049e4fe4029811a804b4b0c364808d02f20094a088174804b4b0c36480c9012602340bc81e9074202bc050802502120ab40bd8653056a010c19084cd04f22abc0764025a5861b24064809302f207a41d080af00fe064c0728653056a1304a448381182a1c7c394847f08da15dc05d844b0e361c5415a84c10bf2177c733854f004a5082064d2c302f2022c17d863d16ee1d843df885b1eb23bd408d870b0e061c8c229829c811b023414792c301160234654863d029608f42298ab5184e085c146408d8d9202340a0821b017203240d18146843702341838140811b08f4229808b0c06023410d800510d20a343ad870b14f1086e046804f047a114c04582fb0c7a4a1c10bc70b0481023618d823d011a053c1278147088a116c2b380f98436046a046c0f904123e540468217189d03e61538c4d24da03e2153c23d01162ddc3b0885b1dea1c2c22982418ca21c9a11ed2c3054e1b240458603047a03240a08005048103268d088c902360324096423d8d9213d40a382bf0d7202e40d1c2c5007e068c11e42c592c6053a15fc6c9053a0502157c56d08890a9e1478ca9053b022c31e8f1722221ee2147d2c323de)))) (q (q (ReplayFast.packedGroup 6 0xfc990811d005a036c0bd81a109e61c24990811d1102033c14483b9029d00fe010811b005a00fc384804307be033a021c0db03c61cdc3aa80cb05c63f440bd403f8a6200fc2db80210236010c19b817a8087137c32282c6807f16dc2988021023600fc0a7804302ae05ea021c1ab153d00fe29884f3032a065c010811b03a608840bd811d03422a7a016c1950042046c0cb82108043008401680cf007e036c02189b102d1010e01680410042033c01f80db060e180c133403f805a010418d80dd0042033c0cb840a805b00840018361005a00fc22d804f0086000c007853100c2016c02e84af00ca052c0d6803b05ea0aec04b813d04ba1eec194863906b10196016800f000606bc2988a9f0b6e10bc30f405d80b6013c007853100ba052c01d803f000601841f187d91c1208dc02185cd057609cc975903a80bb06bc74b405b8a82003a025c7bd01fd00fe00785410006026c0a0804f0006026c04983e3007a00cc27981af02a2010c217800f0a62027c0308e97153e504425785b71d8a04543a88f3f0a7214fc84f822309fa40ec15d90b908e604f41398b550506488a01ec361000500b6001809b01b20204001809b01b2116c1f180af035e02bc001809b01b2003c2988361153e16dc05b8664804308240108541001e065c0208195005a05ec01e803f09e6044427e822103dd00fe0108541001e00b40bd81af02d200d405587550e6e1e7c1ec85bf00c900f60108541001e010406e8541001e06540cb834c805b1fcc010c02d007a036c22d8021029e0d740d68041007e167408e403f838615dc5db80dc807b008427a802d029e01041f18209007a00fc60084fd022100fe0d4835d0082027c1f18209022213f41178966807b053c12483e3038e0d7c08e402184120f8c010802d029e0d740d6824911fa0f8c6f187d10b0500b612483e30412000c007809b0fa200b41c5838d01ce063c2c9810f08b60d741888a84805b000c104836107c6092400787d1013600b49368253007e03c402d803d06ba25a422d8062807b000c04d805d028100b601681af035a052a016c20907c600b4010c02103b500b600183e30492026c172800306c20f8c124800f0fa214c44ea835d0296189c54f4021804206bc0d6817b269e052a010c0210006026c9a7803d06ba052c4408140804301040168021022100662bb8939003100f612483e305ca00b4007853f248d00b60bd888101b5008604f84fd00da1ef4724846101ca25cc0fc92030982177c010831106361924073836b0e79008613380dc800f0514010802d0dce41e43a880071e7e034a016c14506ba00f408488c10e86021c3cc800d0932024c0058ecc804312cc07d81088027000c0398041028a00b4009802f03560f3c8c6804b0eaa1d343a8879f1bde3cfc26080b300f2046c1ae802100ee0eaa03cd18d0ea23cfc3a680730076000c02081c511c2240ca19934702e2006c1df85bf11ee04dc03c401380e6004c0d6819f0236081c0454013805a0924001804100e6051403e81c30aee004c08d81d1038e0d74a198171077a0efc4f4845b002e2edc0638653206a1564939401380264d1c00d4013805a070c050910b2342004c00b916102b21034298932080fb00b4001804100e6022c03e87871e7e1dfc08d81d903fe079447a407da1e201ca016c06700e600b4054936b00fa01cc04580d5023608c40018041028a07fc87881e50f0e37bc79f878f10921f6c22d83f307ca005c1698a1b1c8a283a054c531005e06ac8c6874d1bde02a400d86e3016502a601781ab231a1d346f7875507b214c4059857701520a1c00b8fb9236902ce04580d515bd02a62bb90dc805b019c0018041005a01f4418808a80fb011c885402d800601040a2803b005e06ac8c68a9f1d2e1d543a885b7095e1cdc3a28f3f005a002c003807d052252247048016814b078c17a8e250f72077a050c4f520a102567ee80a4801300240c6408f801205b2046c0091881022e0048126810b002461e407b80123092039c00900f501c6004807280cf002403840578012019a026c0090099012e004804a80830024020402f801200ba00dc0090035005e004801680a7052c0df8174806f092491884671bc6422c9c2400f80a6000c04d8057001e024c1b08037010a0fbc5528114810b015c001809b06c2014c0498037001e046c0d787730155015e00183610dc6015a041cfd10eaa1cdc04281e30425015e0018361010613cc8a18c0d062a067402b8085a31a1d34714826080af15cc27380030136015c21780850006026c02980570f9a076a042c2df0532174435a839b072a1ac41008a128107014c001836100fe064c3144053809e014c00183610136036402b80c304c6046c040c03f22165054091405380060d84131811b007e026c029947722160504031c35f0229014e001836104c6046c01f809b00ae08ec0f187b10f3651dc8858053028e0176a0a812c80a700f4001836104c6046c1ae84eb04a1013ea378002804f009c0bc81a5028d009e0118175033e052a011c1a5034204b200cc1bf043e2402001c0090032000c01780270036008c00b936b27fa01c200cc009004e006c0118017000600bc31e811b00ae01cc0cc80190dc203cca0381268033002401180170c7a015c039845b0c12214c3e083ca800700240118017004e006c7e88755006e) (q (ReplayFast.packedGroup 6 0x4c295401780061b2400c80070136009400b801b079e03bc0b2401b82ba004c08940198a820a1200bc003000e1b241344007800615dc18d86c901ce05cc04d8025268e00ec32684f302d6450c37f850f176e046c9a582d50a6216dc309819d153e088c0298179015e13f400340138006026c12f80248023000c006804a801309ac0014005813e000e3648013004600140018057011e14e429f909f0255000e001801100e5000e00280030392002402b808f054a0a02008c003000a072408d84f3230e00fa004c00509e6000c0098023002e00440e4918700e6046c019808a800b000c0208013004600ac00d841f002e00140538ed70e9a1b84714808b0372160c02680130046006c020802b0006107c00b80a70e9a49343bb85690eaa0f6470085b90012001476b868d1076211c3df802d0ea238dc42d85312026176c0cc933a8007000c08d80191e52005a001c0130046000c0458071035e01040158fbe800701c40098023035e0104015857701561d3401a8073028a000c01c812f02625084225822880731ddc01c942111c6112c2cd88f28073077409c82150b1623b2001c0710082004c011802b035e00d4039814501561d34001877700720774102821508a21634479403980e2004c01181af008200ac01a8071008201cc0a2800311c6163c47740038032005c001834702e100d62a48ef71e0206fc09c844b012a241c2cb89108033004c0388023063600e400d84f3006a046c22d81af008e006401e404780e2004c0118035023601048e3874d1bde26cc04540358072006c27980130082008c0158047006a0b640334047802601c402080230056022c0ff81eb03ca068406a88f503ae01ca01cc01300e20104011802b009a002431e80a71dae1d543a683d91c021a342dc8777249a15a441d87e711161bac31e802b014e1d543df802d0ea61e4c22d832b035e3d6414d82f90eca079c0a1821c806b04cc01e402d85ee0a5419340258d9200b401280dd008100b6012802d0d9205ec00e81e1008d009601a8047004a007201ac02d006a00940bd811b09e61bfc9a5811d009e00e401982a1029d013e0128035005a05ec08d80412722047405881a901e900d601284f3032a065c01a80cf05860dda01ac025032a00740cb8047015a00940cb81950d96009408d802d02f600740238035032e06540ce81b9039602ac08e814f0ea20d7479f81030499009632384c7220613ec012804e80730164046402d80ba00b401c806309f601849848c8480c700e401d81688073017401c802d00b337ec06d4039805a01743f983072342016401c80618caa14540164039805a053c0678039104209dc3cb8e29023901660c0805880bb00b402e831b086d0176051804f271e0082020c003008100ce01985f680b70e5c0348390809f00b403d404781c237ec042403b8fe6003a010c02d001e19bc123802102fa010c95487b10f362e640b781d5012242a401d947701c100ee061831b0062013c191838922810086021800f048e008401d80a505ba048a01dd4150085003e71d800e80730084070400f848e010c023805b007205f40618231007616ac1ae80d70f623cfc3cd824d00ee14c400780e08073016c1238043046a016c01c804306ba091c0e78f9522c6018c11d8e090f621e6c1288297032e07f202dc047028e063c0e781fc808f010c123805b00ba0b6c104802100ea011c0b5405d8042036408a82550281016e021802108b6091c1f1805b00ba14641ba9297126e23a414b81450171017637f804308b6091c1f1805d0382390c22382f512b10176010831b00ea08241f186590dfe0194721848500c20e1421d805c80cb0824010807507c60c6c32c843f0882018402ec05d12660c7c4aa40618c8a170a02ec05d07da24fc18f896480bb02d449a405b87c6251c37f83751cda144a027c1b70275011e08f809d031e065c12a8b988087010c0ab811a808737ec0164037a2a61c5422780cc805f0e440348201082500b63648013805a006c27b801322c60b6c997803c802700b400d802f291e00b400d80171c7600bc27b80130406066403380030082022c01b8293047100de03980170006010471d8067052e046c1ae81a7006e0c4c4e4851913cd004e03887f3002500be016801b1c76019c00180410386073c0ec81d5011601c408d825500e500b6364802d00ce00bc27a81d526d623ac08d819928860ce4045403f830a022a017c6c9005a019c02384f51dd200f2016c6c9005a005c0178073007e022c8d0835f023500fe364802f005a005c27a88c9007b004c038402f8d9200b400b804501123ba408d943500e23014045402d8c7a00b43648323008100b655a800280471b24017401d8042046c0168003003a098c1b0401d805a000c00e802102364d1c1b0401d804600b4001809b001e150401e8093015e05d400e814a807b00b400785410006026c04181150f8e0502011c02d00060d84016803d001e14c4010811b20064d1c011803f1d2e2a7c25785b708bd00fe01680210236400c9a38023001e14fc29c8003085e14c412c8398807b00b4001842f001e008408d807f007a14e429f85cd073100f601e802d807e0104016802102364684133403f80820374016c02102361c24279803f264200b49b581d903a60b8c3128587076a109c2ba83e0805b13cc010811b0e12) (ReplayFast.packedGroup 5 0x30c2db86930eaa1d343a8829105360a5439b87fb0e8a198c8c882b91182046c60383c50a3604a42eb8e0280030004017800280470ffc001401b80023fdc00140198006000406e401780d6000a009c0010275004600082e480170004080400983ea000a003c00101250016001805b000347bc001800b002213f409f806d27761ef418d80e70416000c00580111c92077423082f10012001c08d80170002004c1b8920b0eaa3c0c39b902302463adc2b38005083e0492002c003000a0c6c073800b04320ac423e87bd09fa13cc16a8345020a0d0a00bc0030016004418d80e7022d004e0048007025a000413e401180161de432980110026002c0048007024a059c2b682b50d3251d408d40118026002c00380110ef20492008c0030136009400880550ada000c04d8025001200ac11d8eb71e061edc39c80ab02ee456a008c01300160024003816500220462009c00b083e0022008cb1d04fd002e0018009000e002c0be809b004a00367de8ee68017000c3648009014603bc04d80250056001c0058aa50249002e0058fd10011002e364801100161d34002800309fa0c6c07387770ace13cc0a4400b80060024364801901361cec01240098d92194c00b83070006004c00b80091dd64684022800702360034001800b0236011404d802500360614001800701360094091823f0231006e05c823f02250036092816706be0572005c00308c20bc472481dd0236011401480070016048c096805f2045002e1e3856d05961ec43d9879b0f12060c0c381a7001602e481485bf053d00260018009000e13f409f831b01ce01b418e4009860e0024001800d00320994003809b004a38a43f787b50966006ca08811b03ee044a006c003001a043200dc52b0232301408640198006001c0284017802e042400381750ada000c04d8025006212cc3bb8b830006026c01284b30026064402a800702ea03143e780af0ffa0ae415a8e06802f000c27e806d12e604fc7248003002609a403f831b01ce07d4a4840138c92000c00c84df09ba026c012803b002e042402a800702ea004c9b3811b109a2edc16a81cb015e035c0a54019800613cc009848314ea00dc3898014802f000c279831b0026039c27e806d04324eec23e8a75002b001438a86d50299004e18d803b02f2001c0ba807f01ce0844152811b180a02ba003c003002a001c0f881b91fc1001e00b86fb0de2001c18d86c901ce006c0bc816f02be004c00c852a8037001c36480170df61bc418d80e70022006400180ef0011006600180e51f02480a00bc6530d920c6c0738011002e000c27e92030bbe01bc2f140178d92001c00b817902be))) (q (ReplayFast.packedGroup 3 0x173405387550e6e38246038237078609d408d92a91e020462009c0070006002408490e70015003604c80250006001c004810904de003408c40098032000c00380210015001e260801a8007004c001800700760062001c0090006007c00e94511c19007e00c801f0032004c16e807f03260d3200fc013007602ba009c00901d2000c00e802b09660d2c00f874d0ea21fec71b82b92322404c44985a90d26004a00fcee70039004e92683668013002402484950a82058400f4009892a006427981cb0a82058442c858100122f12001c0130032000c010817880070f4401284b3003205fc009818920d21cc47738227239e) (q (ReplayFast.packedGroup 2 0x191418480032756000c234847b268e001c20b8bb709ba001400080170045001e00183e300864d1c0038709138e13cc9e486210c3a15fc2ff85fd0b6e14c47438a9f0325000e18484f30006003c37f82ab0e3e03ac00a810b00224da2003c027000700240068007000614ac00e81090056002c00c8013021a) (ReplayFast.packedGroup 0 0x436480188003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41537 : (runProg 6 (evenMask 217) (s41537,get4 s41537 0) p41537).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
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
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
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
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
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
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5891 := (m.poolC false [12] [24, 58] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  intro h8 h21 h22 h34 h38 h46 h47 h52 h55 h72 h85 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u98 := (R u34 Z1712 34)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u55 (R u47 (R u37 Z1972 37) 47) 55)
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u112 := (R u128 (R u110 (R u108 Z2473 108) 110) 128)
  have u53 := (R u55 (R u37 (R u21 Z2716 21) 37) 55)
  have u119 := (R u55 Z2806 55)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s41537 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z773 u111 111),(R Z5191 u124 124),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R Z1526 u22 22),Z6501,(R Z1526 u22 22),(R Z1526 u22 22)⟩,(R (R Z2748 u85 85) u119 119)⟩,⟨⟨(R Z164 u8 8),Z3868,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z967 91),(R (R Z5493 u22 22) u112 112),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u128 Z1651 128),Z6820,(R u128 Z1651 128),(R u128 Z1651 128)⟩,(R u121 Z2945 121)⟩,⟨⟨Z483,(R (R Z4757 u8 8) u72 72),Z483,Z483⟩,⟨(R u21 Z1162 21),Z6038,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2011,Z7059,Z2011,Z2011⟩,(R u128 Z3199 128)⟩,⟨⟨(R Z640 u5 5),(R (R Z4849 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1378 91),Z6203,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R u110 Z2377 110) u112 112),Z7340,(R (R u110 Z2377 110) u112 112),(R (R u110 Z2377 110) u112 112)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3707,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z800,Z5231,Z800,Z800⟩,⟨Z1547,Z6619,Z1547,Z1547⟩,Z2803⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4000 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1013 u52 52),Z5694,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6893,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,(R u121 Z2981 121)⟩,⟨⟨Z511,(R (R Z4776 u8 8) u72 72),Z511,Z511⟩,⟨Z1210,Z6059,Z1210,Z1210⟩,⟨(R u57 Z2080 57),Z7110,(R u57 Z2080 57),(R u57 Z2080 57)⟩,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨Z673,(R (R (R Z4885 u8 8) u72 72) u112 112),Z673,Z673⟩,⟨(R u27 Z1395 27),Z6263,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u47 (R Z2407 u39 39) 47),Z7435,(R u47 (R Z2407 u39 39) 47),(R u47 (R Z2407 u39 39) 47)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3780,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z5352,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1584 91),Z6736,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2875⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z4126,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u116 Z1034 116),Z5961,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6932,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u57 Z3111 57)⟩,⟨⟨Z567,(R (R (R Z4799 u8 8) u22 22) u72 72),Z567,Z567⟩,⟨(R Z1252 u72 72),Z6106,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u110 (R u108 Z2156 108) 110),Z7193,(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,Z3351⟩,⟨⟨Z705,Z5065,Z705,Z705⟩,⟨(R Z1446 u124 124),Z6319,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u34 Z2561 34),Z7634,(R u34 Z2561 34),(R u34 Z2561 34)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z918,(R Z5431 u22 22),Z918,Z918⟩,⟨(R Z1629 u64 64),Z6768,(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z441 65),(R (R Z4733 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1140,Z5994,Z1140,Z1140⟩,⟨(R u101 Z1897 101),Z6984,(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z3158⟩,⟨⟨(R u108 Z604 108),(R (R Z4822 u8 8) u72 72),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1327,Z6160,Z1327,Z1327⟩,⟨(R (R u108 Z2273 108) u124 124),Z7262,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,Z3388⟩,⟨⟨Z726,(R Z5098 u22 22),Z726,Z726⟩,⟨(R Z1499 u85 85),Z6389,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R Z2646 u119 119),Z3601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3661,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z777,Z5204,Z777,Z777⟩,⟨Z1533,Z6522,Z1533,Z1533⟩,(R (R (R Z2777 u22 22) u38 38) u53 53)⟩,⟨⟨Z175,Z3875,Z175,Z175⟩,⟨(R u91 Z979 91),Z5521,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6831,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u57 Z2949 57)⟩,⟨⟨Z488,(R (R (R Z4761 u8 8) u72 72) u112 112),Z488,Z488⟩,⟨(R u55 Z1168 55),Z6043,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u39 39),Z7070,(R (R (R Z2034 u8 8) u38 38) u39 39),(R (R (R Z2034 u8 8) u38 38) u39 39)⟩,(R u110 Z3204 110)⟩,⟨⟨Z645,(R (R Z4857 u8 8) u72 72),Z645,Z645⟩,⟨(R u91 Z1382 91),Z6223,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R u110 Z2381 110) u112 112),Z7362,(R (R u110 Z2381 110) u112 112),(R (R u110 Z2381 110) u112 112)⟩,Z3446⟩⟩,⟨⟨⟨Z35,Z3715,Z35,Z35⟩,⟨Z809,(R Z5285 u112 112),Z809,Z809⟩,⟨Z1551,Z6715,Z1551,Z1551⟩,(R u55 Z2813 55)⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R Z4016 u8 8) u72 72),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u116 Z1019 116),Z5891,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1814,Z6905,Z1814,Z1814⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u27 Z522 27),(R (R (R Z4781 u8 8) u72 72) u124 124),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1225 u8 8) u22 22),Z6067,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u121 Z2100 121),Z7125,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u128 (R (R Z3316 u112 112) u124 124) 128)⟩,⟨⟨Z679,(R (R Z4899 u8 8) u72 72),Z679,Z679⟩,⟨(R u27 Z1399 27),Z6296,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u57 Z2490 57),Z7458,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3789,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z883,(R Z5366 u112 112),Z883,Z883⟩,⟨(R u91 Z1591 91),Z6745,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u116 Z2898 116)⟩,⟨⟨(R Z348 u72 72),Z4152,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),Z5966,(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53)⟩,⟨(R u108 Z1862 108),Z6938,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u57 Z3124 57)⟩,⟨⟨Z579,(R (R (R Z4803 u8 8) u22 22) u72 72),Z579,Z579⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6112,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u47 Z2188 47),Z7204,(R u47 Z2188 47),(R u47 Z2188 47)⟩,Z3357⟩,⟨⟨Z709,Z5074,Z709,Z709⟩,⟨(R u21 Z1456 21),Z6339,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2574,Z7657,Z2574,Z2574⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3839,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z927,(R Z5439 u22 22),Z927,Z927⟩,⟨(R u128 Z1636 128),Z6779,(R u128 Z1636 128),(R u128 Z1636 128)⟩,(R u121 Z2932 121)⟩,⟨⟨Z459,(R (R Z4740 u8 8) u72 72),Z459,Z459⟩,⟨(R Z1144 u85 85),Z5998,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1902 101),Z7013,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R Z3180 u64 64)⟩,⟨⟨Z608,(R (R Z4827 u8 8) u72 72),Z608,Z608⟩,⟨Z1344,Z6176,Z1344,Z1344⟩,⟨(R u47 (R u37 Z2287 37) 47),Z7296,(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,Z3408⟩,⟨⟨(R u47 Z733 47),Z5116,(R u47 Z733 47),(R u47 Z733 47)⟩,⟨Z1504,Z6451,Z1504,Z1504⟩,(R u116 Z2680 116),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3668,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z783,(R Z5212 u22 22),Z783,Z783⟩,⟨Z1537,Z6571,Z1537,Z1537⟩,Z2784⟩,⟨⟨(R Z188 u72 72),(R (R Z3976 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z989,(R Z5591 u112 112),Z989,Z989⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u38 38),Z6860,(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R u34 (R Z1735 u33 33) 34) u38 38)⟩,(R u57 Z2953 57)⟩,⟨⟨Z499,(R (R Z4767 u8 8) u72 72),Z499,Z499⟩,⟨(R (R Z1196 u85 85) u119 119),Z6047,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R (R Z2059 u72 72) u112 112),Z7079,(R (R Z2059 u72 72) u112 112),(R (R Z2059 u72 72) u112 112)⟩,(R u55 (R u47 Z3231 47) 55)⟩,⟨⟨Z660,(R (R Z4863 u8 8) u72 72),Z660,Z660⟩,⟨(R u91 Z1387 91),Z6238,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u47 Z2388 47),Z7400,(R u47 Z2388 47),(R u47 Z2388 47)⟩,Z3470⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3756,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R (R Z827 u72 72) u112 112),(R Z5316 u22 22),(R (R Z827 u72 72) u112 112),(R (R Z827 u72 72) u112 112)⟩,⟨(R u27 Z1559 27),Z6720,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u55 (R (R Z2829 u39 39) u53 53) 55)⟩,⟨⟨(R Z294 u72 72),(R (R Z4028 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1026,Z5953,Z1026,Z1026⟩,⟨(R u34 Z1819 34),Z6914,(R u34 Z1819 34),(R u34 Z1819 34)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u91 Z548 91),(R (R Z4785 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1231,Z6071,Z1231,Z1231⟩,⟨Z2117,Z7173,Z2117,Z2117⟩,Z3322⟩,⟨⟨Z688,Z4939,Z688,Z688⟩,⟨(R u27 Z1403 27),Z6304,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u121 Z2523 121),Z7504,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3816,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z904 u22 22),(R Z5375 u112 112),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u91 Z1598 91),Z6752,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u128 (R u116 Z2902 116) 128)⟩,⟨⟨Z406,(R Z4178 u124 124),Z406,Z406⟩,⟨Z1132,Z5970,Z1132,Z1132⟩,⟨(R u101 Z1889 101),Z6950,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z3137 121)⟩,⟨⟨Z592,(R (R (R (R Z4810 u8 8) u22 22) u72 72) u124 124),Z592,Z592⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6126,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2222 u111 111),Z7227,(R Z2222 u111 111),(R Z2222 u111 111)⟩,Z3375⟩,⟨⟨(R u110 Z713 110),Z5086,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1470,Z6365,Z1470,Z1470⟩,⟨Z2585,Z7709,Z2585,Z2585⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3858,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z932,(R Z5452 u22 22),Z932,Z932⟩,⟨Z1643,Z6785,Z1643,Z1643⟩,(R u121 Z2936 121)⟩,⟨⟨Z469,(R (R Z4747 u8 8) u72 72),Z469,Z469⟩,⟨Z1148,Z6018,Z1148,Z1148⟩,⟨(R u101 Z1935 101),Z7042,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u128 (R u110 Z3187 110) 128)⟩,⟨⟨Z612,(R (R Z4836 u8 8) u72 72),Z612,Z612⟩,⟨Z1351,Z6188,Z1351,Z1351⟩,⟨(R u37 Z2296 37),Z7308,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3415⟩,⟨⟨Z752,(R Z5135 u124 124),Z752,Z752⟩,⟨Z1512,Z6461,Z1512,Z1512⟩,(R (R u116 Z2694 116) u124 124),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3691,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z790,(R (R Z5219 u22 22) u124 124),Z790,Z790⟩,⟨Z1543,Z6591,Z1543,Z1543⟩,Z2797⟩,⟨⟨(R Z192 u72 72),(R (R Z3984 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1003,(R Z5636 u112 112),Z1003,Z1003⟩,⟨(R (R Z1786 u33 33) u39 39),Z6887,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,(R u121 Z2977 121)⟩,⟨⟨Z507,(R (R Z4771 u8 8) u72 72),Z507,Z507⟩,⟨(R (R Z1200 u85 85) u119 119),Z6055,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R (R Z2063 u72 72) u112 112),Z7087,(R (R Z2063 u72 72) u112 112),(R (R Z2063 u72 72) u112 112)⟩,(R u128 Z3294 128)⟩,⟨⟨Z669,(R (R Z4867 u8 8) u72 72),Z669,Z669⟩,⟨(R u91 Z1391 91),Z6250,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u47 Z2395 47),Z7423,(R u47 Z2395 47),(R u47 Z2395 47)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z833 1),Z5341,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u27 Z1570 27),Z6731,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2859⟩,⟨⟨Z298,(R (R Z4044 u8 8) u72 72),Z298,Z298⟩,⟨(R u116 Z1030 116),Z5957,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6921,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u91 Z557 91),(R (R Z4789 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1245,Z6091,Z1245,Z1245⟩,⟨(R u110 (R u108 Z2144 108) 110),Z7185,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,Z3327⟩,⟨⟨(R u110 Z701 110),(R Z4956 u22 22),(R u110 Z701 110),(R u110 Z701 110)⟩,⟨(R u91 Z1423 91),Z6315,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u34 Z2547 34),Z7519,(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3823,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z909 u22 22),(R Z5418 u22 22),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1618,Z6761,Z1618,Z1618⟩,(R u57 Z2915 57)⟩,⟨⟨(R u1 Z424 1),Z4406,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1136,Z5984,Z1136,Z1136⟩,⟨(R u101 Z1893 101),Z6973,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u108 Z598 108),(R (R Z4815 u8 8) u72 72),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1319,Z6138,Z1319,Z1319⟩,⟨(R u108 Z2264 108),Z7239,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3382⟩,⟨⟨(R u110 Z717 110),(R Z5091 u22 22),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R Z1494 u85 85),Z6369,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u55 Z2613 55),Z3594⟩⟩,⟨⟨⟨Z151,Z3862,Z151,Z151⟩,⟨Z936,(R (R Z5470 u22 22) u124 124),Z936,Z936⟩,⟨(R u128 Z1647 128),Z6797,(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R u121 Z2941 121)⟩,⟨⟨Z478,(R (R (R Z4753 u8 8) u22 22) u72 72),Z478,Z478⟩,⟨(R u55 Z1157 55),Z6030,(R u55 Z1157 55),(R u55 Z1157 55)⟩,⟨(R u101 Z1985 101),Z7053,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u128 Z3195 128)⟩,⟨⟨Z628,(R (R (R Z4842 u8 8) u72 72) u112 112),Z628,Z628⟩,⟨Z1356,Z6198,Z1356,Z1356⟩,⟨(R u101 Z2320 101),Z7317,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3432⟩,⟨⟨Z761,(R Z5169 u124 124),Z761,Z761⟩,⟨(R Z1521 u22 22),Z6482,(R Z1521 u22 22),(R Z1521 u22 22)⟩,(R (R u116 Z2698 116) u124 124),Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z774 u111 111),Z5194,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1527,Z6502,Z1527,Z1527⟩,Z2753⟩,⟨⟨Z165,Z3870,Z165,Z165⟩,⟨(R u91 Z971 91),(R (R Z5503 u22 22) u124 124),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u128 Z1652 128),Z6821,(R u128 Z1652 128),(R u128 Z1652 128)⟩,Z2946⟩,⟨⟨Z484,(R (R Z4758 u8 8) u72 72),Z484,Z484⟩,⟨(R u55 (R u21 Z1163 21) 55),Z6040,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨Z2028,Z7060,Z2028,Z2028⟩,(R u128 (R u110 Z3200 110) 128)⟩,⟨⟨(R Z642 u5 5),(R (R Z4853 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1379 91),Z6204,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R u110 Z2378 110) u112 112),Z7344,(R (R u110 Z2378 110) u112 112),(R (R u110 Z2378 110) u112 112)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z801 u8 8),Z5235,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1548,Z6620,Z1548,Z1548⟩,Z2804⟩,⟨⟨Z247,(R (R Z4004 u8 8) u72 72),Z247,Z247⟩,⟨(R Z1014 u52 52),(R Z5736 u112 112),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1799,Z6898,Z1799,Z1799⟩,(R u121 Z2982 121)⟩,⟨⟨(R u27 Z515 27),(R (R (R Z4777 u8 8) u72 72) u112 112),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1219,Z6060,Z1219,Z1219⟩,⟨(R u57 Z2083 57),Z7115,(R u57 Z2083 57),(R u57 Z2083 57)⟩,(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩,⟨⟨Z674,(R (R (R Z4887 u8 8) u72 72) u112 112),Z674,Z674⟩,⟨(R u27 Z1396 27),Z6264,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u47 (R Z2408 u39 39) 47),Z7436,(R u47 (R Z2408 u39 39) 47),(R u47 (R Z2408 u39 39) 47)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3782,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z859 65),(R Z5356 u112 112),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1585 91),Z6737,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z4128,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R u116 Z1035 116),Z5962,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u108 Z1853 108),Z6934,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u57 Z3112 57)⟩,⟨⟨Z570,(R (R (R Z4800 u8 8) u22 22) u72 72),Z570,Z570⟩,⟨(R Z1253 u72 72),Z6107,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u110 Z2162 110),Z7194,(R u110 Z2162 110),(R u110 Z2162 110)⟩,Z3352⟩,⟨⟨(R u110 Z706 110),(R Z5066 u112 112),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1447,Z6320,Z1447,Z1447⟩,⟨(R Z2563 u52 52),Z7635,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3833,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z920,(R Z5433 u22 22),Z920,Z920⟩,⟨(R Z1631 u64 64),Z6770,(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u65 Z443 65),(R (R Z4734 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1141,Z5995,Z1141,Z1141⟩,⟨(R u101 Z1898 101),Z6989,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z3167⟩,⟨⟨Z605,(R (R (R Z4823 u8 8) u72 72) u124 124),Z605,Z605⟩,⟨Z1329,Z6170,Z1329,Z1329⟩,⟨(R (R (R u108 Z2274 108) u112 112) u124 124),Z7269,(R (R (R u108 Z2274 108) u112 112) u124 124),(R (R (R u108 Z2274 108) u112 112) u124 124)⟩,Z3390⟩,⟨⟨Z727,(R (R Z5099 u22 22) u124 124),Z727,Z727⟩,⟨Z1500,Z6390,Z1500,Z1500⟩,(R u116 Z2674 116),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3663,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z778,(R Z5205 u124 124),Z778,Z778⟩,⟨Z1534,Z6524,Z1534,Z1534⟩,(R (R (R Z2778 u22 22) u38 38) u53 53)⟩,⟨⟨Z176,Z3876,Z176,Z176⟩,⟨(R u91 Z980 91),(R Z5568 u112 112),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6836,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u57 Z2950 57)⟩,⟨⟨Z496,(R (R Z4764 u8 8) u72 72),Z496,Z496⟩,⟨Z1180,Z6044,Z1180,Z1180⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),Z7071,(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,Z3211⟩,⟨⟨Z647,(R (R Z4858 u8 8) u72 72),Z647,Z647⟩,⟨(R u91 Z1383 91),Z6224,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u47 Z2383 47),Z7367,(R u47 Z2383 47),(R u47 Z2383 47)⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3724,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z815,(R Z5294 u112 112),Z815,Z815⟩,⟨Z1552,Z6716,Z1552,Z1552⟩,(R u55 Z2815 55)⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R (R Z4020 u8 8) u72 72),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1021,Z5907,Z1021,Z1021⟩,⟨Z1815,Z6906,Z1815,Z1815⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u27 Z528 27),(R (R Z4782 u8 8) u72 72),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R (R Z1227 u8 8) u22 22),Z6068,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u121 Z2102 121),Z7137,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3317⟩,⟨⟨Z682,(R Z4906 u22 22),Z682,Z682⟩,⟨(R u27 Z1400 27),Z6301,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2511 u33 33) u53 53),Z7465,(R (R Z2511 u33 33) u53 53),(R (R Z2511 u33 33) u53 53)⟩,Z3515⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3810,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z885,(R Z5370 u124 124),Z885,Z885⟩,⟨(R u91 Z1592 91),Z6748,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u128 Z2899 128)⟩,⟨⟨(R Z349 u72 72),Z4154,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),Z5967,(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,⟨(R u116 Z1863 116),Z6943,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R Z3129 u53 53)⟩,⟨⟨Z582,(R (R (R (R Z4806 u8 8) u22 22) u72 72) u112 112),Z582,Z582⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6114,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2194 u44 44),Z7206,(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3359⟩,⟨⟨(R u110 Z710 110),Z5075,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1457,Z6340,Z1457,Z1457⟩,⟨(R u116 Z2578 116),Z7664,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3840,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z929,(R (R Z5440 u22 22) u124 124),Z929,Z929⟩,⟨Z1640,Z6781,Z1640,Z1640⟩,(R u121 Z2933 121)⟩,⟨⟨Z462,(R (R Z4741 u8 8) u72 72),Z462,Z462⟩,⟨(R Z1145 u85 85),Z5999,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1904 101),Z7037,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u108 Z609 108),(R (R Z4828 u8 8) u72 72),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1345,Z6177,Z1345,Z1345⟩,⟨(R u47 (R u37 Z2290 37) 47),Z7298,(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,Z3410⟩,⟨⟨(R u47 Z734 47),Z5121,(R u47 Z734 47),(R u47 Z734 47)⟩,⟨Z1506,Z6452,Z1506,Z1506⟩,(R u116 Z2683 116),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z784,(R Z5214 u22 22),Z784,Z784⟩,⟨Z1538,Z6572,Z1538,Z1538⟩,Z2786⟩,⟨⟨(R Z189 u72 72),(R (R Z3978 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z992,Z5592,Z992,Z992⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z6884,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,(R u57 Z2954 57)⟩,⟨⟨Z501,(R (R Z4768 u8 8) u72 72),Z501,Z501⟩,⟨(R (R Z1197 u85 85) u119 119),Z6048,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R Z2060 u72 72),Z7083,(R Z2060 u72 72),(R Z2060 u72 72)⟩,(R u128 Z3241 128)⟩,⟨⟨Z665,(R (R Z4864 u8 8) u72 72),Z665,Z665⟩,⟨(R u91 Z1388 91),Z6240,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u47 Z2389 47),Z7402,(R u47 Z2389 47),(R u47 Z2389 47)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z828 u72 72) u112 112),(R Z5317 u22 22),(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨(R u27 Z1560 27),Z6722,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u55 (R (R Z2830 u39 39) u53 53) 55)⟩,⟨⟨(R Z295 u72 72),(R (R Z4032 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1027,Z5954,Z1027,Z1027⟩,⟨(R u34 Z1822 34),Z6917,(R u34 Z1822 34),(R u34 Z1822 34)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u91 Z550 91),(R (R Z4786 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1236,Z6072,Z1236,Z1236⟩,⟨(R u34 Z2126 34),Z7174,(R u34 Z2126 34),(R u34 Z2126 34)⟩,Z3323⟩,⟨⟨Z698,Z4946,Z698,Z698⟩,⟨(R u27 Z1404 27),Z6306,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u121 Z2529 121),Z7509,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3817,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z905 u22 22),(R Z5401 u112 112),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1606,Z6753,Z1606,Z1606⟩,(R u128 (R u116 Z2903 116) 128)⟩,⟨⟨(R u1 Z408 1),(R Z4180 u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1133,Z5972,Z1133,Z1133⟩,⟨(R u101 Z1890 101),Z6951,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z3138 121)⟩,⟨⟨Z593,(R (R (R Z4811 u8 8) u22 22) u72 72),Z593,Z593⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6134,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2251 108),Z7229,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3376⟩,⟨⟨Z714,(R Z5088 u22 22),Z714,Z714⟩,⟨Z1476,Z6366,Z1476,Z1476⟩,⟨(R Z2592 u98 98),Z7773,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3579⟩⟩,⟨⟨⟨Z139,Z3859,Z139,Z139⟩,⟨Z933,(R (R Z5466 u22 22) u112 112),Z933,Z933⟩,⟨Z1644,Z6790,Z1644,Z1644⟩,(R u121 Z2938 121)⟩,⟨⟨Z471,(R (R Z4750 u8 8) u72 72),Z471,Z471⟩,⟨(R u21 Z1151 21),Z6019,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u110 (R u101 Z1939 101) 110),Z7044,(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,(R u128 Z3188 128)⟩,⟨⟨Z618,(R (R Z4837 u8 8) u72 72),Z618,Z618⟩,⟨Z1353,Z6189,Z1353,Z1353⟩,⟨(R u110 (R u101 Z2307 101) 110),Z7309,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,Z3417⟩,⟨⟨Z753,Z5138,Z753,Z753⟩,⟨Z1513,Z6462,Z1513,Z1513⟩,(R (R u116 Z2695 116) u124 124),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3692,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z796,(R Z5220 u22 22),Z796,Z796⟩,⟨Z1544,Z6592,Z1544,Z1544⟩,Z2800⟩,⟨⟨(R Z193 u72 72),(R (R Z3988 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1006,Z5639,Z1006,Z1006⟩,⟨(R (R Z1787 u33 33) u39 39),Z6889,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R u121 Z2978 121)⟩,⟨⟨Z508,(R (R Z4772 u8 8) u72 72),Z508,Z508⟩,⟨Z1201,Z6056,Z1201,Z1201⟩,⟨(R u57 Z2067 57),Z7092,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u128 Z3299 128)⟩,⟨⟨Z670,(R (R (R Z4876 u8 8) u72 72) u112 112),Z670,Z670⟩,⟨(R u91 Z1392 91),Z6258,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u47 Z2398 47),Z7425,(R u47 Z2398 47),(R u47 Z2398 47)⟩,Z3491⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3774,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z5345 u112 112),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1571 27),Z6732,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u55 Z2862 55)⟩,⟨⟨Z300,(R (R Z4048 u8 8) u72 72),Z300,Z300⟩,⟨(R u116 Z1031 116),Z5958,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u108 Z1849 108),Z6923,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨(R u91 Z558 91),(R (R Z4795 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1249,Z6092,Z1249,Z1249⟩,⟨(R u108 Z2147 108),Z7188,(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3337⟩,⟨⟨Z702,(R Z4960 u22 22),Z702,Z702⟩,⟨(R u91 Z1425 91),Z6316,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u34 Z2551 34),Z7531,(R u34 Z2551 34),(R u34 Z2551 34)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3824,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z910,(R Z5423 u22 22),Z910,Z910⟩,⟨Z1620,Z6764,Z1620,Z1620⟩,(R u57 Z2918 57)⟩,⟨⟨Z429,Z4448,Z429,Z429⟩,⟨Z1137,Z5986,Z1137,Z1137⟩,⟨(R u101 Z1894 101),Z6974,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u108 Z600 108),(R (R Z4816 u8 8) u72 72),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1321,Z6139,Z1321,Z1321⟩,⟨(R (R (R u108 Z2270 108) u112 112) u124 124),Z7240,(R (R (R u108 Z2270 108) u112 112) u124 124),(R (R (R u108 Z2270 108) u112 112) u124 124)⟩,Z3384⟩,⟨⟨Z718,(R Z5092 u22 22),Z718,Z718⟩,⟨(R Z1495 u85 85),Z6370,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R Z2618 u52 52),Z3596⟩⟩,⟨⟨⟨Z161,Z3863,Z161,Z161⟩,⟨(R u27 Z941 27),(R (R Z5481 u22 22) u112 112),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u128 Z1648 128),Z6798,(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R u121 Z2942 121)⟩,⟨⟨Z480,(R (R Z4754 u8 8) u72 72),Z480,Z480⟩,⟨(R u55 Z1158 55),Z6032,(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R u101 Z1988 101),Z7054,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u128 (R u110 Z3196 110) 128)⟩,⟨⟨Z634,(R (R Z4843 u8 8) u72 72),Z634,Z634⟩,⟨Z1357,Z6200,Z1357,Z1357⟩,⟨(R u101 Z2322 101),Z7332,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3433⟩,⟨⟨Z764,Z5171,Z764,Z764⟩,⟨(R Z1522 u22 22),Z6484,(R Z1522 u22 22),(R Z1522 u22 22)⟩,(R (R u116 Z2699 116) u124 124),Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3652,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z775 u111 111),Z5196,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1528,Z6503,Z1528,Z1528⟩,Z2764⟩,⟨⟨(R Z166 u8 8),Z3873,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u91 Z973 91),Z5510,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1653,Z6826,Z1653,Z1653⟩,(R u57 Z2947 57)⟩,⟨⟨Z485,(R (R Z4759 u8 8) u72 72),Z485,Z485⟩,⟨(R u55 (R u21 Z1164 21) 55),Z6041,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R (R Z2032 u38 38) u39 39),Z7065,(R (R Z2032 u38 38) u39 39),(R (R Z2032 u38 38) u39 39)⟩,(R u110 Z3201 110)⟩,⟨⟨(R Z643 u5 5),(R (R Z4855 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1380 91),Z6221,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R u110 Z2379 110) u112 112),Z7345,(R (R u110 Z2379 110) u112 112),(R (R u110 Z2379 110) u112 112)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3712,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z803 u8 8),Z5264,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1549,Z6713,Z1549,Z1549⟩,Z2805⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4008 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1016,(R (R Z5771 u112 112) u124 124),Z1016,Z1016⟩,⟨Z1812,Z6902,Z1812,Z1812⟩,(R Z2998 u124 124)⟩,⟨⟨(R u27 Z518 27),(R (R Z4778 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1222 u8 8) u22 22),Z6065,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u121 Z2093 121),Z7119,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u128 (R Z3314 u112 112) 128)⟩,⟨⟨Z676,(R (R (R Z4888 u8 8) u72 72) u112 112),Z676,Z676⟩,⟨(R u27 Z1397 27),Z6282,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u47 Z2444 47),Z7441,(R u47 Z2444 47),(R u47 Z2444 47)⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3784,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z866 65),Z5361,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1586 91),Z6739,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u128 (R u116 Z2896 116) 128)⟩,⟨⟨Z343,Z4134,Z343,Z343⟩,⟨Z1036,Z5963,Z1036,Z1036⟩,⟨(R u116 Z1854 116),Z6935,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u57 Z3117 57)⟩,⟨⟨Z576,(R (R (R Z4801 u8 8) u22 22) u72 72),Z576,Z576⟩,⟨Z1254,Z6108,Z1254,Z1254⟩,⟨Z2170,Z7199,Z2170,Z2170⟩,Z3353⟩,⟨⟨(R u110 Z707 110),(R Z5070 u124 124),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u21 Z1449 21),Z6337,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u116 Z2568 116),Z7640,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3835,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z921,(R (R Z5436 u22 22) u112 112),Z921,Z921⟩,⟨(R Z1632 u64 64),Z6771,(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u65 Z450 65),(R (R Z4737 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1142 u85 85),Z5996,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1899 101),Z7001,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z3176⟩,⟨⟨(R u108 Z606 108),(R (R Z4824 u8 8) u72 72),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1330,Z6172,Z1330,Z1330⟩,⟨(R (R (R u108 Z2275 108) u112 112) u124 124),Z7293,(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R (R u108 Z2275 108) u112 112) u124 124)⟩,Z3401⟩,⟨⟨(R u47 Z728 47),(R Z5100 u22 22),(R u47 Z728 47),(R u47 Z728 47)⟩,⟨Z1501,Z6449,Z1501,Z1501⟩,(R u116 Z2676 116),Z3603⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3665,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z780,Z5206,Z780,Z780⟩,⟨Z1535,Z6569,Z1535,Z1535⟩,(R (R Z2779 u22 22) u38 38)⟩,⟨⟨Z177,Z3879,Z177,Z177⟩,⟨(R u91 Z982 91),Z5573,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u34 Z1726 34),Z6848,(R u34 Z1726 34),(R u34 Z1726 34)⟩,(R u57 Z2951 57)⟩,⟨⟨Z497,(R (R (R Z4765 u8 8) u72 72) u124 124),Z497,Z497⟩,⟨Z1182,Z6045,Z1182,Z1182⟩,⟨(R (R Z2037 u8 8) u38 38),Z7073,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u55 (R u47 Z3225 47) 55)⟩,⟨⟨Z648,(R (R (R Z4861 u8 8) u72 72) u112 112),Z648,Z648⟩,⟨(R u91 Z1384 91),Z6234,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u47 Z2385 47),Z7374,(R u47 Z2385 47),(R u47 Z2385 47)⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3750,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z825 u72 72) u112 112),(R Z5314 u22 22),(R (R Z825 u72 72) u112 112),(R (R Z825 u72 72) u112 112)⟩,⟨(R u27 Z1554 27),Z6717,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u55 Z2824 55)⟩,⟨⟨Z290,(R (R (R Z4022 u8 8) u72 72) u112 112),Z290,Z290⟩,⟨(R u116 Z1022 116),Z5923,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1817,Z6908,Z1817,Z1817⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z534,(R (R Z4783 u8 8) u72 72),Z534,Z534⟩,⟨Z1228,Z6069,Z1228,Z1228⟩,⟨(R u121 Z2106 121),Z7142,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3319⟩,⟨⟨Z683,Z4908,Z683,Z683⟩,⟨(R u27 Z1401 27),Z6302,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u121 Z2516 121),Z7501,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3517⟩⟩,⟨⟨⟨Z88,Z3811,Z88,Z88⟩,⟨Z887,Z5371,Z887,Z887⟩,⟨(R u91 Z1596 91),Z6749,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u128 Z2900 128)⟩,⟨⟨(R Z350 u72 72),Z4156,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),Z5968,(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6947,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z588 u44 44),(R (R (R Z4807 u8 8) u22 22) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6122,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2198 108),Z7207,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3372⟩,⟨⟨Z711,Z5076,Z711,Z711⟩,⟨(R u21 Z1461 21),Z6354,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u116 Z2580 116),Z7697,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3841,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z930,(R Z5441 u22 22),Z930,Z930⟩,⟨(R u128 Z1641 128),Z6782,(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R u121 Z2934 121)⟩,⟨⟨Z463,(R (R Z4743 u8 8) u72 72),Z463,Z463⟩,⟨(R Z1146 u85 85),Z6000,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u110 (R u101 Z1933 101) 110),Z7039,(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R u108 Z610 108),(R (R (R Z4831 u8 8) u72 72) u112 112),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1347,Z6178,Z1347,Z1347⟩,⟨(R u47 (R u37 Z2291 37) 47),Z7299,(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,Z3412⟩,⟨⟨(R u47 Z739 47),Z5123,(R u47 Z739 47),(R u47 Z739 47)⟩,⟨Z1507,Z6458,Z1507,Z1507⟩,(R u116 Z2686 116),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3689,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z787,(R (R Z5215 u22 22) u112 112),Z787,Z787⟩,⟨Z1539,Z6589,Z1539,Z1539⟩,Z2788⟩,⟨⟨(R Z190 u72 72),(R (R Z3980 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z995,(R Z5601 u112 112),Z995,Z995⟩,⟨Z1765,Z6885,Z1765,Z1765⟩,(R u57 Z2955 57)⟩,⟨⟨Z504,(R (R (R Z4769 u8 8) u22 22) u72 72),Z504,Z504⟩,⟨(R (R Z1198 u85 85) u119 119),Z6053,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R (R Z2061 u72 72) u112 112),Z7084,(R (R Z2061 u72 72) u112 112),(R (R Z2061 u72 72) u112 112)⟩,(R (R Z3263 u111 111) u119 119)⟩,⟨⟨Z666,(R (R (R Z4865 u8 8) u72 72) u124 124),Z666,Z666⟩,⟨(R u91 Z1389 91),Z6246,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u47 Z2392 47),Z7403,(R u47 Z2392 47),(R u47 Z2392 47)⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z829 u72 72) u112 112),(R Z5325 u22 22),(R (R Z829 u72 72) u112 112),(R (R Z829 u72 72) u112 112)⟩,⟨(R u27 Z1564 27),Z6723,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u55 (R Z2831 u39 39) 55)⟩,⟨⟨(R Z296 u72 72),(R (R Z4036 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u116 Z1028 116),Z5955,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1825,Z6918,Z1825,Z1825⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z554 91),(R (R Z4787 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1238,Z6089,Z1238,Z1238⟩,⟨(R u34 Z2137 34),Z7176,(R u34 Z2137 34),(R u34 Z2137 34)⟩,Z3325⟩,⟨⟨Z699,(R Z4953 u22 22),Z699,Z699⟩,⟨(R u91 Z1421 91),Z6313,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2537,Z7513,Z2537,Z2537⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3818,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z906 u22 22),(R Z5415 u124 124),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1608,Z6755,Z1608,Z1608⟩,(R u116 Z2904 116)⟩,⟨⟨(R u1 Z411 1),Z4382,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1134,Z5974,Z1134,Z1134⟩,⟨(R u101 Z1891 101),Z6956,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u108 Z595 108),(R (R Z4813 u8 8) u72 72),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6136,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2253 108),Z7230,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3378⟩,⟨⟨(R u110 Z715 110),(R Z5089 u22 22),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1477,Z6367,Z1477,Z1477⟩,Z2594,Z3589⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,⟨Z934,(R Z5467 u22 22),Z934,Z934⟩,⟨(R u128 Z1645 128),Z6794,(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u121 Z2939 121)⟩,⟨⟨Z472,(R (R Z4751 u8 8) u72 72),Z472,Z472⟩,⟨(R u55 (R u21 Z1152 21) 55),Z6020,(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R u110 (R u101 Z1940 101) 110),Z7045,(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,(R u110 Z3192 110)⟩,⟨⟨Z621,(R (R Z4838 u8 8) u72 72),Z621,Z621⟩,⟨Z1354,Z6190,Z1354,Z1354⟩,⟨(R u110 (R u101 Z2310 101) 110),Z7311,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,Z3418⟩,⟨⟨Z755,(R Z5154 u124 124),Z755,Z755⟩,⟨Z1516,Z6463,Z1516,Z1516⟩,(R u116 Z2696 116),Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3694,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z798 u8 8),(R Z5221 u22 22),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1545,Z6617,Z1545,Z1545⟩,Z2801⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R (R Z3992 u8 8) u22 22) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1011 u52 52),(R Z5656 u112 112),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6890,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u121 Z2979 121)⟩,⟨⟨Z509,(R (R Z4773 u8 8) u72 72),Z509,Z509⟩,⟨Z1206,Z6057,Z1206,Z1206⟩,⟨(R u57 Z2070 57),Z7107,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u128 Z3305 128)⟩,⟨⟨Z671,(R (R Z4882 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1393 91),Z6260,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u47 Z2401 47),Z7426,(R u47 Z2401 47),(R u47 Z2401 47)⟩,Z3493⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3775,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u1 Z840 1),(R Z5349 u124 124),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1572 27),Z6733,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u55 Z2863 55)⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z4066,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1032,Z5959,Z1032,Z1032⟩,⟨(R u116 Z1850 116),Z6924,(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z3105⟩,⟨⟨Z565,(R (R (R Z4796 u8 8) u72 72) u124 124),Z565,Z565⟩,⟨(R Z1250 u72 72),Z6102,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u110 Z2150 110),Z7190,(R u110 Z2150 110),(R u110 Z2150 110)⟩,Z3339⟩,⟨⟨Z703,(R Z5058 u22 22),Z703,Z703⟩,⟨(R u91 Z1426 91),Z6317,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u34 Z2558 34),Z7536,(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3548⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3825,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z911,(R (R Z5424 u22 22) u112 112),Z911,Z911⟩,⟨Z1623,Z6765,Z1623,Z1623⟩,(R u57 Z2923 57)⟩,⟨⟨(R u65 Z434 65),(R Z4460 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1138,Z5988,Z1138,Z1138⟩,⟨(R u101 Z1895 101),Z6979,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z602,(R (R Z4818 u8 8) u72 72),Z602,Z602⟩,⟨Z1324,Z6140,Z1324,Z1324⟩,⟨(R (R u108 Z2271 108) u112 112),Z7245,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,Z3385⟩,⟨⟨Z724,(R Z5094 u22 22),Z724,Z724⟩,⟨Z1496,Z6371,Z1496,Z1496⟩,(R u116 Z2623 116),Z3598⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3864,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u27 Z945 27),(R Z5487 u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1649,Z6803,Z1649,Z1649⟩,(R u121 Z2943 121)⟩,⟨⟨Z481,(R (R Z4755 u8 8) u72 72),Z481,Z481⟩,⟨(R u21 Z1160 21),Z6034,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1997 101),Z7056,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u128 Z3197 128)⟩,⟨⟨Z637,(R (R Z4845 u8 8) u72 72),Z637,Z637⟩,⟨Z1358,Z6201,Z1358,Z1358⟩,⟨(R u110 Z2374 110),Z7334,(R u110 Z2374 110),(R u110 Z2374 110)⟩,Z3434⟩,⟨⟨Z771,(R (R Z5175 u112 112) u124 124),Z771,Z771⟩,⟨(R Z1524 u22 22),Z6498,(R Z1524 u22 22),(R Z1524 u22 22)⟩,(R u101 Z2732 101),Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3658,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z776 u111 111),Z5197,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1531,Z6504,Z1531,Z1531⟩,(R (R (R Z2776 u22 22) u38 38) u53 53)⟩,⟨⟨(R Z167 u8 8),Z3874,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u91 Z977 91),Z5517,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6830,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u57 Z2948 57)⟩,⟨⟨Z486,(R (R Z4760 u8 8) u72 72),Z486,Z486⟩,⟨(R u55 Z1167 55),Z6042,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),Z7068,(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,(R u110 Z3203 110)⟩,⟨⟨(R Z644 u5 5),(R (R (R Z4856 u8 8) u72 72) u124 124),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1381 91),Z6222,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u110 Z2380 110),Z7350,(R u110 Z2380 110),(R u110 Z2380 110)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z806,(R Z5270 u112 112),Z806,Z806⟩,⟨Z1550,Z6714,Z1550,Z1550⟩,(R u55 Z2811 55)⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R Z4012 u8 8) u72 72),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1018,Z5878,Z1018,Z1018⟩,⟨Z1813,Z6903,Z1813,Z1813⟩,Z2999⟩,⟨⟨(R u27 Z520 27),(R (R Z4780 u8 8) u72 72),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R (R Z1224 u8 8) u22 22),Z6066,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u121 Z2096 121),Z7120,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u128 (R (R Z3315 u112 112) u124 124) 128)⟩,⟨⟨Z677,(R (R (R Z4898 u8 8) u72 72) u124 124),Z677,Z677⟩,⟨(R u27 Z1398 27),Z6294,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R (R Z2461 u44 44) u46 46) u64 64),Z7453,(R (R (R Z2461 u44 44) u46 46) u64 64),(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3786,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z878 u85 85),Z5362,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1590 91),Z6740,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u116 Z2897 116)⟩,⟨⟨(R Z347 u72 72),Z4136,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z5965,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6937,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u57 Z3118 57)⟩,⟨⟨Z577,(R (R (R Z4802 u8 8) u22 22) u72 72),Z577,Z577⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6110,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u47 Z2181 47),Z7203,(R u47 Z2181 47),(R u47 Z2181 47)⟩,Z3355⟩,⟨⟨Z708,Z5072,Z708,Z708⟩,⟨(R u21 Z1455 21),Z6338,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u116 Z2571 116),Z7652,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3837,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z924,(R Z5437 u22 22),Z924,Z924⟩,⟨Z1635,Z6776,Z1635,Z1635⟩,(R u121 Z2931 121)⟩,⟨⟨Z455,(R (R Z4739 u8 8) u72 72),Z455,Z455⟩,⟨(R Z1143 u85 85),Z5997,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1901 101),Z7006,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u108 Z607 108),(R (R Z4826 u8 8) u72 72),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1331,Z6174,Z1331,Z1331⟩,⟨Z2276,Z7295,Z2276,Z2276⟩,Z3403⟩,⟨⟨(R u47 Z731 47),Z5102,(R u47 Z731 47),(R u47 Z731 47)⟩,⟨Z1503,Z6450,Z1503,Z1503⟩,(R u116 Z2677 116),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3666,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z781,(R Z5210 u22 22),Z781,Z781⟩,⟨Z1536,Z6570,Z1536,Z1536⟩,Z2781⟩,⟨⟨Z181,Z3881,Z181,Z181⟩,⟨Z985,(R Z5581 u124 124),Z985,Z985⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u38 38),Z6853,(R (R u34 (R Z1734 u33 33) 34) u38 38),(R (R u34 (R Z1734 u33 33) 34) u38 38)⟩,(R u57 Z2952 57)⟩,⟨⟨Z498,(R (R Z4766 u8 8) u72 72),Z498,Z498⟩,⟨(R Z1195 u85 85),Z6046,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2058 u112 112),Z7074,(R Z2058 u112 112),(R Z2058 u112 112)⟩,(R u55 Z3226 55)⟩,⟨⟨Z656,(R (R Z4862 u8 8) u72 72),Z656,Z656⟩,⟨(R u91 Z1385 91),Z6236,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u47 Z2386 47),Z7399,(R u47 Z2386 47),(R u47 Z2386 47)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3752,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z826 u112 112),(R Z5315 u22 22),(R Z826 u112 112),(R Z826 u112 112)⟩,⟨(R u27 Z1558 27),Z6719,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u55 (R (R Z2827 u39 39) u53 53) 55)⟩,⟨⟨Z293,(R (R (R Z4024 u8 8) u72 72) u112 112),Z293,Z293⟩,⟨(R u116 Z1025 116),Z5943,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1818,Z6909,Z1818,Z1818⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u91 Z544 91),(R (R (R Z4784 u8 8) u22 22) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1229,Z6070,Z1229,Z1229⟩,⟨Z2112,Z7149,Z2112,Z2112⟩,Z3321⟩,⟨⟨Z685,Z4911,Z685,Z685⟩,⟨(R u27 Z1402 27),Z6303,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u121 Z2519 121),Z7503,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3813,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z898,Z5372,Z898,Z898⟩,⟨(R u91 Z1597 91),Z6750,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2901⟩,⟨⟨Z352,Z4172,Z352,Z352⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u53 53),Z5969,(R (R u21 (R Z1068 u5 5) 21) u53 53),(R (R u21 (R Z1068 u5 5) 21) u53 53)⟩,⟨(R (R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39) u53 53),Z6948,(R (R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39) u53 53),(R (R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39) u53 53)⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z590 u44 44),(R (R (R Z4809 u8 8) u22 22) u72 72),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6124,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2205 108),Z7212,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3373⟩,⟨⟨(R u110 Z712 110),Z5077,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1463,Z6358,Z1463,Z1463⟩,⟨(R u116 Z2582 116),Z7702,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z931,(R Z5450 u22 22),Z931,Z931⟩,⟨(R u128 Z1642 128),Z6784,(R u128 Z1642 128),(R u128 Z1642 128)⟩,(R u121 Z2935 121)⟩,⟨⟨Z465,(R (R (R Z4744 u8 8) u72 72) u112 112),Z465,Z465⟩,⟨Z1147,Z6017,Z1147,Z1147⟩,⟨(R u101 Z1934 101),Z7041,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u128 Z3186 128)⟩,⟨⟨(R u108 Z611 108),(R (R Z4834 u8 8) u72 72),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1350,Z6186,Z1350,Z1350⟩,⟨(R u37 Z2294 37),Z7304,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3413⟩,⟨⟨Z751,Z5134,Z751,Z751⟩,⟨Z1510,Z6460,Z1510,Z1510⟩,(R u116 Z2692 116),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3690,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z789,(R Z5218 u22 22),Z789,Z789⟩,⟨Z1540,Z6590,Z1540,Z1540⟩,Z2794⟩,⟨⟨Z191,(R (R Z3982 u8 8) u72 72),Z191,Z191⟩,⟨Z1001,(R Z5610 u112 112),Z1001,Z1001⟩,⟨Z1773,Z6886,Z1773,Z1773⟩,(R u57 Z2956 57)⟩,⟨⟨Z506,(R (R Z4770 u8 8) u72 72),Z506,Z506⟩,⟨(R Z1199 u119 119),Z6054,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R Z2062 u72 72) u112 112),Z7086,(R (R Z2062 u72 72) u112 112),(R (R Z2062 u72 72) u112 112)⟩,(R u128 Z3292 128)⟩,⟨⟨Z668,(R (R Z4866 u8 8) u72 72),Z668,Z668⟩,⟨(R u91 Z1390 91),Z6248,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u47 Z2394 47),Z7408,(R u47 Z2394 47),(R u47 Z2394 47)⟩,Z3488⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3769,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z830,Z5340,Z830,Z830⟩,⟨(R u27 Z1566 27),Z6728,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u55 (R (R Z2832 u39 39) u53 53) 55)⟩,⟨⟨(R Z297 u72 72),(R (R (R Z4040 u8 8) u72 72) u124 124),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1029,Z5956,Z1029,Z1029⟩,⟨(R u34 Z1831 34),Z6920,(R u34 Z1831 34),(R u34 Z1831 34)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R u91 Z555 91),(R (R Z4788 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1242,Z6090,Z1242,Z1242⟩,⟨(R (R Z2140 u44 44) u46 46),Z7180,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,Z3326⟩,⟨⟨Z700,(R Z4954 u22 22),Z700,Z700⟩,⟨(R u91 Z1422 91),Z6314,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2541,Z7514,Z2541,Z2541⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3820,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z908 u22 22),Z5417,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1614,Z6756,Z1614,Z1614⟩,(R u128 Z2905 128)⟩,⟨⟨(R u1 Z415 1),Z4384,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1135,Z5982,Z1135,Z1135⟩,⟨(R u101 Z1892 101),Z6971,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z3143 121)⟩,⟨⟨Z596,(R (R Z4814 u8 8) u72 72),Z596,Z596⟩,⟨Z1307,Z6137,Z1307,Z1307⟩,⟨(R u108 Z2258 108),Z7235,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3380⟩,⟨⟨(R u110 Z716 110),(R Z5090 u22 22),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1483,Z6368,Z1483,Z1483⟩,(R u55 Z2606 55),Z3593⟩⟩,⟨⟨⟨Z149,Z3861,Z149,Z149⟩,⟨Z935,(R Z5469 u22 22),Z935,Z935⟩,⟨Z1646,Z6795,Z1646,Z1646⟩,(R u121 Z2940 121)⟩,⟨⟨Z475,(R (R Z4752 u8 8) u72 72),Z475,Z475⟩,⟨(R u55 Z1155 55),Z6029,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u101 Z1941 101),Z7050,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u110 Z3194 110)⟩,⟨⟨Z624,(R (R Z4839 u8 8) u72 72),Z624,Z624⟩,⟨Z1355,Z6191,Z1355,Z1355⟩,⟨(R u110 (R u101 Z2311 101) 110),Z7312,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,Z3425⟩,⟨⟨Z758,(R Z5165 u112 112),Z758,Z758⟩,⟨Z1519,Z6464,Z1519,Z1519⟩,(R (R u116 Z2697 116) u124 124),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3696,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z799 u8 8),Z5224,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1546,Z6618,Z1546,Z1546⟩,Z2802⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z3996 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1012 u52 52),(R Z5691 u112 112),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R Z1789 u33 33),Z6892,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u121 Z2980 121)⟩,⟨⟨Z510,(R (R Z4774 u8 8) u72 72),Z510,Z510⟩,⟨Z1208,Z6058,Z1208,Z1208⟩,⟨(R u57 Z2074 57),Z7109,(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩,⟨⟨Z672,(R (R (R Z4884 u8 8) u72 72) u112 112),Z672,Z672⟩,⟨Z1394,Z6262,Z1394,Z1394⟩,⟨(R u47 (R Z2404 u39 39) 47),Z7431,(R u47 (R Z2404 u39 39) 47),(R u47 (R Z2404 u39 39) 47)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3776,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z5350,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1580 91),Z6734,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u55 Z2869 55)⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z4068,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u116 Z1033 116),Z5960,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1851,Z6929,Z1851,Z1851⟩,(R u57 Z3106 57)⟩,⟨⟨Z566,(R (R Z4797 u8 8) u72 72),Z566,Z566⟩,⟨(R Z1251 u72 72),Z6105,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u110 (R u108 Z2155 108) 110),Z7191,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,Z3341⟩,⟨⟨(R u110 Z704 110),Z5059,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u91 Z1428 91),Z6318,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u34 Z2560 34),Z7543,(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3829,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z914,(R Z5427 u22 22),Z914,Z914⟩,⟨(R Z1628 u64 64),Z6767,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u57 Z2924 57)⟩,⟨⟨(R u65 Z437 65),(R Z4684 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1139,Z5993,Z1139,Z1139⟩,⟨(R u101 Z1896 101),Z6983,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z3155⟩,⟨⟨Z603,(R (R (R Z4819 u8 8) u72 72) u112 112),Z603,Z603⟩,⟨Z1326,Z6158,Z1326,Z1326⟩,⟨(R (R (R u108 Z2272 108) u112 112) u124 124),Z7257,(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R (R u108 Z2272 108) u112 112) u124 124)⟩,Z3386⟩,⟨⟨Z725,(R (R Z5095 u22 22) u112 112),Z725,Z725⟩,⟨(R Z1498 u85 85),Z6372,(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u116 Z2630 116),Z3599⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3866,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u27 Z954 27),(R (R Z5490 u22 22) u112 112),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u128 Z1650 128),Z6818,(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R u121 Z2944 121)⟩,⟨⟨Z482,(R (R Z4756 u8 8) u72 72),Z482,Z482⟩,⟨(R u55 (R u21 Z1161 21) 55),Z6036,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R (R Z2009 u111 111) u119 119),Z7057,(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩,(R u128 (R u110 Z3198 110) 128)⟩,⟨⟨(R Z639 u5 5),(R (R Z4847 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1377 27),Z6202,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R u110 Z2376 110) u112 112),Z7335,(R (R u110 Z2376 110) u112 112),(R (R u110 Z2376 110) u112 112)⟩,Z3436⟩,⟨⟨(R Z772 u111 111),(R Z5177 u112 112),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R Z1525 u22 22),Z6500,(R Z1525 u22 22),(R Z1525 u22 22)⟩,(R u101 Z2734 101),Z3645⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41537 ok41537)
