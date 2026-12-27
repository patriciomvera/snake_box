import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s41547 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211553) (lf 120959567364166) (lf 57349)) (node (lf 10805829783) (lf 1135014320561684532) (lf 10805829783) (lf 10805829783)) (node (lf 12953526441) (lf 1134993975838441502) (lf 12953526441) (lf 12953526441)) (node (lf 1794139) (lf 936856486645727300) (lf 1794139) (lf 1794139))) (node (node (lf 9740205152083657170948) (lf 3408201) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 99517413531813) (lf 85771571232796) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808194401697948) (lf 1135001672419442732) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15369789605) (lf 7305757404690416893960) (lf 15369789605) (lf 15369789605))) (node (node (lf 6493974569610265067656) (lf 3408249) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3288703013) (lf 125353990226020) (lf 3288703013) (lf 3288703013)) (node (lf 55531042054213) (lf 138546787582048) (lf 55531042054213) (lf 55531042054213)) (node (lf 2023651) (lf 7674539167076483022862) (lf 2023651) (lf 2023651))) (node (node (lf 85231410240267290920763402) (lf 1026927927893983260) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8855234388183685070992) (lf 9371729701549977747484) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027448519) (lf 792718204798894106) (lf 14027448519) (lf 14027448519)) (node (lf 139104664395965) (lf 90170691190816) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1597575) (lf 3506473) (lf 1597575) (lf 1597575)) (node (lf 53328528793625) (lf 1080971125838446656) (lf 53328528793625) (lf 53328528793625)) (node (lf 16845889723) (lf 9297969753449839362088) (lf 16845889723) (lf 16845889723)) (node (lf 53332555817045) (lf 13959299123) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 1206980094170578948) (lf 3227987) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 6912598055) (lf 810740301567524904) (lf 6912598055) (lf 6912598055)) (node (lf 12953575583) (lf 864786794020339758) (lf 12953575583) (lf 12953575583)) (node (lf 15504023721) (lf 5903651734897633214476) (lf 15504023721) (lf 15504023721))) (node (node (lf 5704458259) (lf 3441023) (lf 5704458259) (lf 5704458259)) (node (lf 103915728511117) (lf 711652310450946072) (lf 103915728511117) (lf 103915728511117)) (node (lf 98531217821735768226848834) (lf 882803942382665736) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8389566517) (lf 7305703364793423233038) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537319477275) (lf 107212987891742) (lf 33537319477275) (lf 33537319477275)) (node (lf 7852171301) (lf 9298023790048298139676) (lf 7852171301) (lf 7852171301)) (node (lf 131955422773452) (lf 891811143248035872) (lf 131955422773452) (lf 131955422773452)) (node (lf 16913400000) (lf 8117504229121800667168) (lf 16913400000) (lf 16913400000)))) (node (node (node (lf 9463472261) (lf 3424567) (lf 9463472261) (lf 9463472261)) (node (lf 106113677893785) (lf 1135023667417153620) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723839311925) (lf 1134999473396187176) (lf 68723839311925) (lf 68723839311925)) (node (lf 1135028616763703452) (lf 6493893499862860808200) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 9961448981879698046982) (lf 3342685) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 10920724715757726105608) (lf 1135002773273673774) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 11806208975238779568176) (lf 864793389479493690) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7584178221) (lf 6493992581253686394892) (lf 7584178221) (lf 7584178221))) (node (node (lf 5838675991) (lf 116561319952468) (lf 5838675991) (lf 5838675991)) (node (lf 1450033) (lf 83570937561112) (lf 1450033) (lf 1450033)) (node (lf 1477224663142154248) (lf 720652909616037900) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 2023655) (lf 6936696432321592819738) (lf 2023655) (lf 2023655))) (node (node (lf 6241624093) (lf 1135014319756378152) (lf 6241624093) (lf 6241624093)) (node (lf 516119) (lf 1080949680529866780) (lf 516119) (lf 516119)) (node (lf 5704933445) (lf 936838890433151012) (lf 5704933445) (lf 5704933445)) (node (lf 3244301) (lf 108862657576996) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134560903) (lf 3375425) (lf 10134560903) (lf 10134560903)) (node (lf 1859747) (lf 126456924405862) (lf 1859747) (lf 1859747)) (node (lf 103916399665309) (lf 8855247897879028072492) (lf 103916399665309) (lf 103916399665309)) (node (lf 193520556703776) (lf 6936696422425988169736) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 88520417992841) (lf 3195245) (lf 88520417992841) (lf 88520417992841)) (node (lf 11879653513) (lf 1135012668878323776) (lf 11879653513) (lf 11879653513)) (node (lf 12953559201) (lf 105561170116672) (lf 12953559201) (lf 12953559201)) (node (lf 1974449) (lf 7305793435686459179020) (lf 1974449) (lf 1974449))) (node (node (lf 2214797321) (lf 107212584845336) (lf 2214797321) (lf 2214797321)) (node (lf 97318524526761) (lf 6641602571436743295004) (lf 97318524526761) (lf 97318524526761)) (node (lf 1925327) (lf 806232303759261710) (lf 1925327) (lf 1925327)) (node (lf 17114816747) (lf 7305757414586021543962) (lf 17114816747) (lf 17114816747))) (node (node (lf 990895282651873420) (lf 878307492130979886) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2023575) (lf 810734800788160542) (lf 2023575) (lf 2023575)) (node (lf 1761491) (lf 11812134960) (lf 1761491) (lf 1761491)) (node (lf 3375385) (lf 7305793462074738245692) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 155655) (lf 3391779) (lf 155655) (lf 155655)) (node (lf 10671579287) (lf 954870335869190202) (lf 10671579287) (lf 10671579287)) (node (lf 1531963) (lf 7084324435803647606824) (lf 1531963) (lf 1531963)) (node (lf 8255135771) (lf 13154803780) (lf 8255135771) (lf 8255135771))) (node (node (lf 92918464454789) (lf 3162443) (lf 92918464454789) (lf 92918464454789)) (node (lf 125906229502117) (lf 1080949682140479516) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592315) (lf 94566053838892) (lf 4362592315) (lf 4362592315)) (node (lf 15369543845) (lf 107761266884616) (lf 15369543845) (lf 15369543845))) (node (node (lf 7674638256168252850312) (lf 3506553) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 33538124849165) (lf 1135039057157390448) (lf 33538124849165) (lf 33538124849165)) (node (lf 11953940565910645915652) (lf 806221308240166920) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2056403) (lf 6936696425724523053070) (lf 2056403) (lf 2056403))) (node (node (lf 87421711769747) (lf 1135014318951071772) (lf 87421711769747) (lf 87421711769747)) (node (lf 1466419) (lf 8855247889082935050268) (lf 1466419) (lf 1466419)) (node (lf 13893165199) (lf 882803943590625306) (lf 13893165199) (lf 13893165199)) (node (lf 210015244697662) (lf 8117360113933724549152) (lf 210015244697662) (lf 210015244697662)))) (node (node (node (lf 873787397950718084) (lf 3522863) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 53330676293657) (lf 116561319460936) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738222026805) (lf 7822257249148155150376) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332555767837) (lf 14764703795) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 86321394720901) (lf 3359063) (lf 86321394720901) (lf 86321394720901)) (node (lf 11745419427) (lf 1080956279210246184) (lf 11745419427) (lf 11745419427)) (node (lf 17114325179) (lf 9298113871936450363438) (lf 17114325179) (lf 17114325179)) (node (lf 131956832239784) (lf 7305604284502109274124) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 5704491033) (lf 107212852920331) (lf 5704491033) (lf 5704491033)) (node (lf 26941189316623) (lf 9297870665461944008728) (lf 26941189316623) (lf 26941189316623)) (node (lf 98531217821735768159698950) (lf 1112497968739041288) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16980549861) (lf 7231970431693979353102) (lf 16980549861) (lf 16980549861))) (node (node (lf 6241361947) (lf 878297596123529256) (lf 6241361947) (lf 6241361947)) (node (lf 134702859460773) (lf 8412670146501176623132) (lf 134702859460773) (lf 134702859460773)) (node (lf 131955422773392) (lf 1112510064977739808) (lf 131955422773392) (lf 131955422773392)) (node (lf 3252619) (lf 7231916400593078714404) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221601413) (lf 3359035) (lf 13221601413) (lf 13221601413)) (node (lf 864779649745649816) (lf 117660831383638) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 68723570810909) (lf 1134999473396383784) (lf 68723570810909) (lf 68723570810909)) (node (lf 17114554583) (lf 7674485120582419595272) (lf 17114554583) (lf 17114554583))) (node (node (lf 87420906365063) (lf 3490145) (lf 87420906365063) (lf 87420906365063)) (node (lf 11342766245) (lf 1026919680751468596) (lf 11342766245) (lf 11342766245)) (node (lf 11806208974138999439392) (lf 954865383637680186) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 7584129069) (lf 7674584201973245181964) (lf 7584129069) (lf 7584129069))) (node (node (lf 10268893331) (lf 126456924602470) (lf 10268893331) (lf 10268893331)) (node (lf 35737416622121) (lf 6346436651858344083484) (lf 35737416622121) (lf 35737416622121)) (node (lf 876623) (lf 806241099718197260) (lf 876623) (lf 876623)) (node (lf 206716307161144) (lf 7231862351899992031258) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 121506840682651) (lf 878307491996762156) (lf 121506840682651) (lf 121506840682651)) (node (lf 1564857) (lf 9372080982320913285148) (lf 1564857) (lf 1564857)) (node (lf 12544308438262509879364) (lf 12013830180) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3162383) (lf 7305757426680649449520) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208351879) (lf 3522881) (lf 11208351879) (lf 11208351879)) (node (lf 29140078370853) (lf 138551552344184) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557138605) (lf 7084387488397454164012) (lf 106115557138605) (lf 106115557138605)) (node (lf 7181492323) (lf 6493992579054663139336) (lf 7181492323) (lf 7181492323))) (node (node (lf 114909770817679) (lf 3342701) (lf 114909770817679) (lf 114909770817679)) (node (lf 15772016813) (lf 138548129792072) (lf 15772016813) (lf 15772016813)) (node (lf 12953460897) (lf 131948912312392) (lf 12953460897) (lf 12953460897)) (node (lf 1007715) (lf 7674737324360576057356) (lf 1007715) (lf 1007715))) (node (node (lf 10330428900450345598984) (lf 1080971123154092056) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106114751783057) (lf 7822194192156302082076) (lf 106114751783057) (lf 106114751783057)) (node (lf 1053962173398220994) (lf 846775145766289422) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 2072701) (lf 7674728324857902694426) (lf 2072701) (lf 2072701))) (node (node (lf 18144022454287) (lf 1026927929101942830) (lf 18144022454287) (lf 18144022454287)) (node (lf 3825639465) (lf 864777994706092062) (lf 3825639465) (lf 3825639465)) (node (lf 1761431) (lf 891816092325429308) (lf 1761431) (lf 1761431)) (node (lf 3162395) (lf 8117459208518689669180) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548883) (lf 3195173) (lf 548883) (lf 548883)) (node (lf 10671546511) (lf 107214866939962) (lf 10671546511) (lf 10671546511)) (node (lf 94905178124558541550665754) (lf 6862972514117985091624) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16846135515) (lf 1112503470458011718) (lf 16846135515) (lf 16846135515))) (node (node (lf 756683911430455428) (lf 3342667) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8412490009117514285188) (lf 756691608480841758) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228341807) (lf 1080958476622889004) (lf 4228341807) (lf 4228341807)) (node (lf 1612353544697692198) (lf 114358336749576) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 221203) (lf 3375485) (lf 221203) (lf 221203)) (node (lf 11879686309) (lf 7084252369413516525592) (lf 11879686309) (lf 11879686309)) (node (lf 954875284410613892) (lf 806229004821676040) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9224480056518695862450) (lf 6493992582353198022670) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 837756402579759250) (lf 878300893987373086) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 417811) (lf 8412553052910864777244) (lf 417811) (lf 417811)) (node (lf 62128917192783) (lf 1112503467505221658) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114833137) (lf 8117414157129253093408) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 2483101701) (lf 3309873) (lf 2483101701) (lf 2483101701)) (node (lf 10625756967207516209176) (lf 131954482479176) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 33539064504365) (lf 9297996775047603634216) (lf 33539064504365) (lf 33539064504365)) (node (lf 12839366271999406669852) (lf 6051162634893771505672) (lf 12839366271999406669852) (lf 12839366271999406669852))) (node (node (lf 774704907479523460) (lf 3490135) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8486285992611741450374) (lf 864785696119324716) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9371810785588751483038) (lf 1135002771931463726) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16107995304) (lf 6051252709085342334988) (lf 16107995304) (lf 16107995304))) (node (node (lf 10182836931263069306884) (lf 107212988088350) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 11879702695) (lf 774702705234247704) (lf 11879702695) (lf 11879702695)) (node (lf 1035945575395639430) (lf 1112510063367127048) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547829) (lf 7305793436785970806798) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214830093) (lf 107213658587176) (lf 2214830093) (lf 2214830093)) (node (lf 1098979476296319140) (lf 9371900838335818137628) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 102157552558725185994768402) (lf 16577200160) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3383707) (lf 96768029491236) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1006706695) (lf 3522875) (lf 1006706695) (lf 1006706695)) (node (lf 1335331) (lf 131954482479200) (lf 1335331) (lf 1335331)) (node (lf 95509714830349899919622172) (lf 9372080988917983051816) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 119861130412190) (lf 6051225685288554807304) (lf 119861130412190) (lf 119861130412190))) (node (node (lf 927828394321764486) (lf 3457381) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 101716705222821) (lf 1144013271063314484) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115691323553) (lf 105559559307328) (lf 106115691323553) (lf 106115691323553)) (node (lf 1639371844128374828) (lf 7231916387398939181068) (lf 1639371844128374828) (lf 1639371844128374828))) (node (node (lf 14429642899) (lf 139651064135806) (lf 14429642899) (lf 14429642899)) (node (lf 62125695672361) (lf 756690504137375772) (lf 62125695672361) (lf 62125695672361)) (node (lf 876635) (lf 1112497969007476748) (lf 876635) (lf 876635)) (node (lf 8389615707) (lf 90170288537626) (lf 8389615707) (lf 8389615707))) (node (node (lf 103914654638221) (lf 1026927928967725100) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564851) (lf 756691603649003550) (lf 1564851) (lf 1564851)) (node (lf 14832804037) (lf 1112497971423395888) (lf 14832804037) (lf 14832804037)) (node (lf 3293455) (lf 8117450194722365145136) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7305658333200028598407) (lf 3227973) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 88253503491431971867082756) (lf 774702708455473176) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139101174472877) (lf 9297996777246626889772) (lf 139101174472877) (lf 139101174472877)) (node (lf 15772459235) (lf 90169080578056) (lf 15772459235) (lf 15772459235))) (node (node (lf 114908697043081) (lf 3359091) (lf 114908697043081) (lf 114908697043081)) (node (lf 102266259734690) (lf 116557897203796) (lf 102266259734690) (lf 102266259734690)) (node (lf 581699) (lf 138546787582024) (lf 581699) (lf 581699)) (node (lf 679987) (lf 114358605185036) (lf 679987) (lf 679987))) (node (node (lf 101715631349897) (lf 878294296783290396) (lf 101715631349897) (lf 101715631349897)) (node (lf 132503030833321) (lf 9297933718055750565916) (lf 132503030833321) (lf 132503030833321)) (node (lf 14832738501) (lf 1112510063769780238) (lf 14832738501) (lf 14832738501)) (node (lf 8389369917) (lf 8117459189826991996954) (lf 8389369917) (lf 8389369917))) (node (node (lf 34636696870927) (lf 878307492533633076) (lf 34636696870927) (lf 34636696870927)) (node (lf 4362543129) (lf 86867861635102) (lf 4362543129) (lf 4362543129)) (node (lf 14430036119) (lf 1112510066856788028) (lf 14430036119) (lf 14430036119)) (node (lf 3293467) (lf 7674737355146901635140) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 1335429) (lf 1335429)) (node (lf 18144022470681) (lf 954870336271843392) (lf 18144022470681) (lf 18144022470681)) (node (lf 105016045559963) (lf 6862999535715749363752) (lf 105016045559963) (lf 105016045559963)) (node (lf 1794203) (lf 13288529990) (lf 1794203) (lf 1794203))) (node (node (lf 106507) (lf 3260753) (lf 106507) (lf 106507)) (node (lf 1368103) (lf 1026907586123563038) (lf 1368103) (lf 1368103)) (node (lf 8523341871) (lf 810743595270570030) (lf 8523341871) (lf 8523341871)) (node (lf 15504007335) (lf 7231763265011608305676) (lf 15504007335) (lf 15504007335))) (node (node (lf 14161207443) (lf 3539325) (lf 14161207443) (lf 14161207443)) (node (lf 11611185293) (lf 6641539518842936737816) (lf 11611185293) (lf 11611185293)) (node (lf 1630279) (lf 806234502379896840) (lf 1630279) (lf 1630279)) (node (lf 8121131093) (lf 7674584203072756809742) (lf 8121131093) (lf 8121131093))) (node (node (lf 981886983952621714) (lf 107212987695134) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1466515) (lf 864776895194464284) (lf 1466515) (lf 1466515)) (node (lf 1513271052884099144) (lf 12013748250) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 17047716080) (lf 107762877497376) (lf 17047716080) (lf 17047716080)))) (node (node (node (lf 4630618117) (lf 3473717) (lf 4630618117) (lf 4630618117)) (node (lf 88521357598865) (lf 116561319559252) (lf 88521357598865) (lf 88521357598865)) (node (lf 68723570860077) (lf 9298023796645367906344) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103053717661) (lf 8117197971152999383048) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 918828892453707908) (lf 3195229) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 26940786647049) (lf 1080958478233501740) (lf 26940786647049) (lf 26940786647049)) (node (lf 35738356162593) (lf 1080962874132201524) (lf 35738356162593) (lf 35738356162593)) (node (lf 1925347) (lf 7305631306099873546252) (lf 1925347) (lf 1925347))) (node (node (lf 10182981059645553131524) (lf 107214464483380) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 105015240155279) (lf 864774697781821464) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535120453641) (lf 16577003528) (lf 44535120453641) (lf 44535120453641)) (node (lf 1040503) (lf 108861181181966) (lf 1040503) (lf 1040503))) (node (node (lf 51129505521677) (lf 1026927928699289640) (lf 51129505521677) (lf 51129505521677)) (node (lf 466967) (lf 1144000075715575836) (lf 466967) (lf 466967)) (node (lf 14430134419) (lf 891811143516471332) (lf 14430134419) (lf 14430134419)) (node (lf 3260681) (lf 7305793448880598712356) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1543626759) (lf 3277117) (lf 1543626759) (lf 1543626759)) (node (lf 11208532131) (lf 125357412778084) (lf 11208532131) (lf 11208532131)) (node (lf 106115557187757) (lf 810742495758942252) (lf 106115557187757) (lf 106115557187757)) (node (lf 1144034166482518174) (lf 7305604282303086018568) (lf 1144034166482518174) (lf 1144034166482518174))) (node (node (lf 79724190736521) (lf 3457383) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416524453) (lf 1080966174814896186) (lf 12416524453) (lf 12416524453)) (node (lf 106115557171361) (lf 105561169920064) (lf 106115557171361) (lf 106115557171361)) (node (lf 1974385) (lf 96766418878476) (lf 1974385) (lf 1974385))) (node (node (lf 1253401) (lf 878297595049787416) (lf 1253401) (lf 1253401)) (node (lf 91882494649641645491191848) (lf 756690507358601244) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1794253) (lf 9395658764) (lf 1794253) (lf 1794253)) (node (lf 8255135803) (lf 7674638252865355120666) (lf 8255135803) (lf 8255135803))) (node (node (lf 846764701413228684) (lf 1135014320024813612) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564823) (lf 6641602572536254922782) (lf 1564823) (lf 1564823)) (node (lf 1098999269653364932) (lf 990888683031461936) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3227925) (lf 108863462883376) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9740061028098481635332) (lf 3162439) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 88255274414894044227608580) (lf 774704907478728732) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 139100905971869) (lf 9298023798844391161900) (lf 139100905971869) (lf 139100905971869)) (node (lf 7852564549) (lf 7674638242969750470664) (lf 7852564549) (lf 7852564549))) (node (node (lf 97317584773257) (lf 3506547) (lf 97317584773257) (lf 97317584773257)) (node (lf 128655344124066) (lf 125353990062176) (lf 128655344124066) (lf 128655344124066)) (node (lf 1630403) (lf 1135023662652391508) (lf 1630403) (lf 1630403)) (node (lf 2007267) (lf 6493947546356924235790) (lf 2007267) (lf 2007267))) (node (node (lf 828750302635278472) (lf 878307490923020316) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 132503030800529) (lf 7822203199355556839452) (lf 132503030800529) (lf 132503030800529)) (node (lf 1695823) (lf 16577052686) (lf 1695823) (lf 1695823)) (node (lf 139105067049149) (lf 120956614574106) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 88521357615247) (lf 1026927929504596020) (lf 88521357615247) (lf 88521357615247)) (node (lf 8120639513) (lf 9298113863140357341214) (lf 8120639513) (lf 8120639513)) (node (lf 14363033752) (lf 16577429564) (lf 14363033752) (lf 14363033752)) (node (lf 3440927) (lf 114362363281476) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 155653) (lf 3244321) (lf 120960238452816) (lf 155653)) (node (lf 105014166282383) (lf 1144021519816441908) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953526425) (lf 6420241649148895789096) (lf 12953526425) (lf 12953526425)) (node (lf 6241869907) (lf 990899682174271556) (lf 6241869907) (lf 6241869907))) (node (node (lf 84122371432583) (lf 3424585) (lf 84122371432583) (lf 84122371432583)) (node (lf 125905692598437) (lf 954848892573876252) (lf 125905692598437) (lf 125905692598437)) (node (lf 9298023808194401632412) (lf 954857685445673004) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 125909316706469) (lf 8117414143935113560072) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7674566190327676371080) (lf 3424633) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 33538393350157) (lf 1135032460087623780) (lf 33538393350157) (lf 33538393350157)) (node (lf 55530236715013) (lf 1135032458745413732) (lf 55530236715013) (lf 55530236715013)) (node (lf 2023635) (lf 8117261024846317568014) (lf 2023635) (lf 2023635))) (node (node (lf 85232590831888008332066826) (lf 1035935127148740636) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8855301943827497320592) (lf 7084360458003596869660) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1712335) (lf 1112485875318915098) (lf 1712335) (lf 1712335)) (node (lf 1139548161054572732) (lf 6936768493214165762080) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1335443) (lf 3522857) (lf 1335443) (lf 1335443)) (node (lf 53330676293663) (lf 107215269593152) (lf 53330676293663) (lf 53330676293663)) (node (lf 16845856923) (lf 9371756729744811786280) (lf 16845856923) (lf 16845856923)) (node (lf 68725987057755) (lf 13960110160) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 1206988890263601156) (lf 3277139) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11745435815) (lf 837761899331797032) (lf 11745435815) (lf 11745435815)) (node (lf 17114341567) (lf 1080959575597318190) (lf 17114341567) (lf 17114341567)) (node (lf 16175128745) (lf 6493947545257412608012) (lf 16175128745) (lf 16175128745))) (node (node (lf 5704491027) (lf 3473791) (lf 5704491027) (lf 5704491027)) (node (lf 103915460010125) (lf 8412426949922274918424) (lf 103915460010125) (lf 103915460010125)) (node (lf 98530627489893313900199942) (lf 882780301741817864) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852564565) (lf 7674638246268285353998) (lf 7852564565) (lf 7852564565))) (node (node (lf 51129505521691) (lf 1135014319085289502) (lf 51129505521691) (lf 51129505521691)) (node (lf 93091568025198314593337380) (lf 954848888547246108) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912791199888) (lf 936847139521822752) (lf 114912791199888) (lf 114912791199888)) (node (lf 3162371) (lf 114359947362336) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074084997) (lf 3473719) (lf 11074084997) (lf 11074084997)) (node (lf 106113677893777) (lf 1144030866671910996) (lf 106113677893777) (lf 106113677893777)) (node (lf 68723839311917) (lf 954855486422417448) (lf 68723839311917) (lf 68723839311917)) (node (lf 1135028616763637916) (lf 6936615357632695353352) (lf 1135028616763637916) (lf 1135028616763637916))) (node (node (lf 9961593097067773902854) (lf 3318163) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 10920724719606218145800) (lf 864790094165835828) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 11806208975238779568160) (lf 8412580091001303466042) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8389484645) (lf 6936714439023520940044) (lf 8389484645) (lf 8389484645))) (node (node (lf 2080563219) (lf 117660831580246) (lf 2080563219) (lf 2080563219)) (node (lf 26941189365801) (lf 6641539521041959993372) (lf 26941189365801) (lf 26941189365801)) (node (lf 1477224663142137864) (lf 806232303625043980) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 2023639) (lf 7231844337501482516506) (lf 2023639) (lf 2023639))) (node (node (lf 51131384569869) (lf 1144021519011135528) (lf 51131384569869) (lf 51131384569869)) (node (lf 319511) (lf 9298239962830412316700) (lf 319511) (lf 319511)) (node (lf 6241820741) (lf 1112503468176310308) (lf 6241820741) (lf 6241820741)) (node (lf 3260685) (lf 8117504231320823922724) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11208302727) (lf 3408193) (lf 11208302727) (lf 11208302727)) (node (lf 1351717) (lf 1135033563021803622) (lf 1351717) (lf 1351717)) (node (lf 139100906021045) (lf 810742498980167724) (lf 139100906021045) (lf 139100906021045)) (node (lf 1585320401323032608) (lf 7674566185375712411656) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 97316511015049) (lf 3244397) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416524425) (lf 116557896908872) (lf 12416524425) (lf 12416524425)) (node (lf 106115288670369) (lf 1144019866924875840) (lf 106115288670369) (lf 106115288670369)) (node (lf 16174948529) (lf 7674728317161321299980) (lf 16174948529) (lf 16174948529))) (node (node (lf 3825475609) (lf 954870333587488792) (lf 3825475609) (lf 3825475609)) (node (lf 106114751783081) (lf 6862963500321660567580) (lf 106114751783081) (lf 106114751783081)) (node (lf 1794243) (lf 1112477078420455438) (lf 1794243) (lf 1794243)) (node (lf 17114816731) (lf 8117414153830718210074) (lf 17114816731) (lf 17114816731))) (node (node (lf 990895282853224588) (lf 107214061240366) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 9076653869361316282518) (lf 810734802398773278) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430134471) (lf 16577331248) (lf 14430134471) (lf 14430134471)) (node (lf 3424537) (lf 8117450201319434911804) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 286727) (lf 3457315) (lf 286727) (lf 286727)) (node (lf 105014032031887) (lf 107214866743354) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638710399003) (lf 774711499716657192) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765696388745191374874) (lf 13154312260) (lf 12765696388745191374874) (lf 12765696388745191374874))) (node (node (lf 92919001391241) (lf 3195211) (lf 92919001391241) (lf 92919001391241)) (node (lf 125906229436549) (lf 85771571626012) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592303) (lf 1135001672419639340) (lf 4362592303) (lf 4362592303)) (node (lf 134705543946405) (lf 7674737322161552801800) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 7674638256168252833928) (lf 3539321) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094009381) (lf 138548129792120) (lf 4094009381) (lf 4094009381)) (node (lf 117111747289221) (lf 1112466082901360648) (lf 117111747289221) (lf 117111747289221)) (node (lf 2056371) (lf 7305631307199385174030) (lf 2056371) (lf 2056371))) (node (node (lf 102815008792731) (lf 878294296917508126) (lf 102815008792731) (lf 102815008792731)) (node (lf 434227) (lf 9297969746852769595420) (lf 434227) (lf 434227)) (node (lf 1695887) (lf 1112496870435356698) (lf 1695887) (lf 1695887)) (node (lf 2089211) (lf 96767761055776) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1089541) (lf 3178801) (lf 1089541) (lf 1089541)) (node (lf 10625612834976808796184) (lf 13087014984) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35738222026797) (lf 837761896110571560) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725987057693) (lf 14765416540) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 95118293082253) (lf 3408215) (lf 95118293082253) (lf 95118293082253)) (node (lf 15503515811) (lf 1134999474738790440) (lf 15503515811) (lf 15503515811)) (node (lf 12819226783) (lf 95665565466670) (lf 12819226783) (lf 12819226783)) (node (lf 131956832239784) (lf 7674539165976971395084) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 3556974597) (lf 107213926793227) (lf 3556974597) (lf 3556974597)) (node (lf 34637904994319) (lf 6346436649659320827928) (lf 34637904994319) (lf 34637904994319)) (node (lf 1035945575865442498) (lf 936847137911209992) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16980549845) (lf 7305757407988951777294) (lf 16980549845) (lf 16980549845))) (node (node (lf 33537051025421) (lf 878300894658461736) (lf 33537051025421) (lf 33537051025421)) (node (lf 846777897163571364) (lf 8855392004271011168284) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 131955422757008) (lf 10737836064) (lf 131955422757008) (lf 131955422757008)) (node (lf 3326211) (lf 7305703376888051138596) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221798021) (lf 3391803) (lf 13221798021) (lf 13221798021)) (node (lf 864779649745649808) (lf 1135024766928781398) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 68723570745373) (lf 9298185926231953539112) (lf 68723570745373) (lf 68723570745373)) (node (lf 17114521807) (lf 8117206978352254140424) (lf 17114521807) (lf 17114521807))) (node (node (lf 96216999387271) (lf 3514795) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318121824393) (lf 1035926880006225972) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115691421873) (lf 102262635233338) (lf 106115691421873) (lf 106115691421873)) (node (lf 8389533741) (lf 8117306059743079727116) (lf 8389533741) (lf 8389533741))) (node (node (lf 10671562903) (lf 131954482741360) (lf 10671562903) (lf 10671562903)) (node (lf 62125695688745) (lf 6641584557038233780252) (lf 62125695688745) (lf 62125695688745)) (node (lf 647179) (lf 846775145632071692) (lf 647179) (lf 647179)) (node (lf 2056315) (lf 7305649328194964455450) (lf 2056315) (lf 2056315))) (node (node (lf 103914386186381) (lf 107213927022636) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515687) (lf 6346436652957855711262) (lf 1515687) (lf 1515687)) (node (lf 14832804051) (lf 16577232932) (lf 14832804051) (lf 14832804051)) (node (lf 3211535) (lf 103365904662576) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 13355835527) (lf 13355835527)) (node (lf 55528357437477) (lf 139651063988344) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557138589) (lf 7822257251347178405932) (lf 106115557138589) (lf 106115557138589)) (node (lf 6913024035) (lf 7231862342004387381256) (lf 6913024035) (lf 6913024035))) (node (node (lf 114910844559503) (lf 3285391) (lf 114910844559503) (lf 114910844559503)) (node (lf 15772115117) (lf 116557897007188) (lf 15772115117) (lf 15772115117)) (node (lf 7121298999747529801888) (lf 8053850184) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1007699) (lf 8117459182130410602508) (lf 1007699) (lf 1007699))) (node (node (lf 88520954929289) (lf 107212585238552) (lf 88520954929289) (lf 88520954929289)) (node (lf 132503030849681) (lf 774704904257503260) (lf 132503030849681) (lf 132503030849681)) (node (lf 14027432133) (lf 882803942785318926) (lf 14027432133) (lf 14027432133)) (node (lf 8389615709) (lf 8117450182627737239578) (lf 8389615709) (lf 8389615709))) (node (node (lf 18144022421519) (lf 107214061633582) (lf 18144022421519) (lf 18144022421519)) (node (lf 3825639449) (lf 864777996316704798) (lf 3825639449) (lf 3825639449)) (node (lf 14430036119) (lf 891816088298897468) (lf 14430036119) (lf 14430036119)) (node (lf 3195163) (lf 108864268189756) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819095695) (lf 1135014320964337722) (lf 12819095695) (lf 12819095695)) (node (lf 11585104750433446281242) (lf 7084333443002902364200) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 14832853147) (lf 990900781685899334) (lf 14832853147) (lf 14832853147))) (node (node (lf 756688309476966532) (lf 3178833) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8412526037914533249156) (lf 774706006990356510) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228341791) (lf 1135001672419835948) (lf 4228341791) (lf 4228341791)) (node (lf 13208400238163494748198) (lf 120955406614536) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 679955) (lf 3391869) (lf 679955) (lf 679955)) (node (lf 12685025453) (lf 702645109585575960) (lf 12685025453) (lf 12685025453)) (node (lf 1026932878448541828) (lf 1112473779482869768) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2007157) (lf 6936714440123032567822) (lf 2007157) (lf 2007157))) (node (node (lf 981871590655615122) (lf 878307491057238046) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1482931) (lf 837755300651417628) (lf 1482931) (lf 1482931)) (node (lf 62128917192777) (lf 990890334647713818) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114833089) (lf 103364830920736) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 4630585349) (lf 3375413) (lf 4630585349) (lf 4630585349)) (node (lf 88521357631641) (lf 13087211592) (lf 88521357631641) (lf 88521357631641)) (node (lf 33539064504349) (lf 9371783751342576058408) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839492374438441861148) (lf 7231754255613330292744) (lf 12839492374438441861148) (lf 12839492374438441861148))) (node (node (lf 918820095555379332) (lf 3539287) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1384489) (lf 94567664255020) (lf 1384489) (lf 1384489)) (node (lf 1581121) (lf 837768493180338228) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 6493974566855176880140) (lf 1925227) (lf 1925227))) (node (node (lf 10182981046451145162756) (lf 107213659177000) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 12819243183) (lf 774702706844860440) (lf 12819243183) (lf 12819243183)) (node (lf 8486466157489704943750) (lf 9127223304) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443416757) (lf 8117450176030667472910) (lf 16443416757) (lf 16443416757))) (node (node (lf 4093911069) (lf 954870334661230632) (lf 4093911069) (lf 4093911069)) (node (lf 1098981675319574692) (lf 1080949679992864796) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14430150867) (lf 806241101328810020) (lf 14430150867) (lf 14430150867)) (node (lf 3178761) (lf 7231970443788607258660) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543577607) (lf 3178813) (lf 1543577607) (lf 1543577607)) (node (lf 2617548835) (lf 13087211616) (lf 2617548835) (lf 2617548835)) (node (lf 95509714816837451367415836) (lf 783720897994670124) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 139652608213150) (lf 6493947543058389352456) (lf 139652608213150) (lf 139652608213150))) (node (node (lf 927837190414786694) (lf 3359079) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 97318121808009) (lf 954865385248292922) (lf 97318121808009) (lf 97318121808009)) (node (lf 12953575601) (lf 1026926274868215872) (lf 12953575601) (lf 12953575601)) (node (lf 1639378441600843820) (lf 7305703363693911605260) (lf 1639378441600843820) (lf 1639378441600843820))) (node (node (lf 10671546503) (lf 878287699444989976) (lf 10671546503) (lf 10671546503)) (node (lf 62126769446957) (lf 7822176177757792567324) (lf 62126769446957) (lf 62126769446957)) (node (lf 12175328519692063621130) (lf 936847138179645452) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 8389615675) (lf 6936768489915630878746) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506840682637) (lf 1035935128222482476) (lf 121506840682637) (lf 121506840682637)) (node (lf 1466535) (lf 7822176178857304195102) (lf 1466535) (lf 1466535)) (node (lf 16443482325) (lf 936847140595564592) (lf 16443482325) (lf 16443482325)) (node (lf 3326223) (lf 107763951239216) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1122313) (lf 3260741) (lf 1122313) (lf 1122313)) (node (lf 88255274414894044227608610) (lf 1134990678645768216) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 139101174472861) (lf 9371783753541599313964) (lf 139101174472861) (lf 139101174472861)) (node (lf 8634112179769926238370) (lf 6936768480020026228744) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 97317584773261) (lf 3391859) (lf 97317584773261) (lf 97317584773261)) (node (lf 128654538801314) (lf 1135023663994601556) (lf 128654538801314) (lf 128654538801314)) (node (lf 680003) (lf 1026937269984690260) (lf 680003) (lf 680003)) (node (lf 111830139851395718072385586) (lf 120955675049996) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805780617) (lf 878297595318222876) (lf 10805780617) (lf 10805780617)) (node (lf 106114751766673) (lf 9371720694350722990108) (lf 106114751766673) (lf 106114751766673)) (node (lf 13758931085) (lf 9529876494) (lf 13758931085) (lf 13758931085)) (node (lf 14020088513050675216444) (lf 108861986488346) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10551681742394114621454) (lf 107214463893556) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 8120705081) (lf 1080950779504295966) (lf 8120705081) (lf 8120705081)) (node (lf 14430150809) (lf 12616958003) (lf 14430150809) (lf 14430150809)) (node (lf 3326235) (lf 8117459212916736180292) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1597573) (lf 3375401) (lf 1597573) (lf 1597573)) (node (lf 35736342749213) (lf 107215269396544) (lf 35736342749213) (lf 35736342749213)) (node (lf 12685107355) (lf 7084360464600666636328) (lf 12685107355) (lf 12685107355)) (node (lf 14698569883) (lf 16577511494) (lf 14698569883) (lf 14698569883))) (node (node (lf 122891) (lf 3293521) (lf 122891) (lf 122891)) (node (lf 3154452519) (lf 1080950781652107294) (lf 3154452519) (lf 3154452519)) (node (lf 8523341855) (lf 8412553062806469427246) (lf 8523341855) (lf 8523341855)) (node (lf 15503777959) (lf 7305550241306580729868) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161240211) (lf 3359103) (lf 14161240211) (lf 14161240211)) (node (lf 12684992653) (lf 6862900447727854010392) (lf 12684992653) (lf 12684992653)) (node (lf 56630151028807) (lf 1112479277041090568) (lf 56630151028807) (lf 56630151028807)) (node (lf 8121131061) (lf 8117306060842591354894) (lf 8121131061) (lf 8121131061))) (node (node (lf 1286173) (lf 1026927928028200990) (lf 1286173) (lf 1286173)) (node (lf 1482805) (lf 864776896805077020) (lf 1482805) (lf 1482805)) (node (lf 1513271053890756686) (lf 16577151002) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 139654890127552) (lf 7674737335355692335136) (lf 139654890127552) (lf 139654890127552)))) (node (node (node (lf 303109) (lf 3522869) (lf 303109) (lf 303109)) (node (lf 106113677910169) (lf 1026937276360065108) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723570860061) (lf 9371810772940340330536) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053652125) (lf 76974940848136) (lf 139103053652125) (lf 139103053652125))) (node (node (lf 1171471) (lf 3244381) (lf 1171471) (lf 1171471)) (node (lf 31338833158153) (lf 94567664648236) (lf 31338833158153) (lf 31338833158153)) (node (lf 35738222010417) (lf 98964100350004) (lf 35738222010417) (lf 35738222010417)) (node (lf 2056427) (lf 7674566187574735667212) (lf 2056427) (lf 2056427))) (node (node (lf 10182981059645553180676) (lf 107214867136570) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 11745419407) (lf 864774699392434200) (lf 11745419407) (lf 11745419407)) (node (lf 44535120437257) (lf 806222408020246540) (lf 44535120437257) (lf 44535120437257)) (node (lf 974951) (lf 8117504219226196017166) (lf 974951) (lf 974951))) (node (node (lf 51131384602653) (lf 1035935127954047016) (lf 51131384602653) (lf 51131384602653)) (node (lf 417831) (lf 1026906485001322524) (lf 417831) (lf 417831)) (node (lf 8043744303020015894674) (lf 1112497970618089508) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3326217) (lf 107763145932836) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764852231) (lf 3309885) (lf 4764852231) (lf 4764852231)) (node (lf 1351843) (lf 1135032463510175844) (lf 1351843) (lf 1351843)) (node (lf 106115557187741) (lf 810742497369554988) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332555735073) (lf 7674539163777948139528) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 88520417992845) (lf 3506535) (lf 88520417992845) (lf 88520417992845)) (node (lf 11342749833) (lf 102264246042682) (lf 11342749833) (lf 11342749833)) (node (lf 12953559225) (lf 1135012667535720512) (lf 12953559225) (lf 12953559225)) (node (lf 7583965233) (lf 7305757406889440149516) (lf 7583965233) (lf 7583965233))) (node (node (lf 2214797335) (lf 878300893584719896) (lf 2214797335) (lf 2214797335)) (node (lf 11216124826914795126824) (lf 9297915703657241051164) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1925325) (lf 12013633548) (lf 1925325) (lf 1925325)) (node (lf 17114833147) (lf 8117360110635189665818) (lf 17114833147) (lf 17114833147))) (node (node (lf 990879889489084556) (lf 1144021519279570988) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 2023615) (lf 774706003769131038) (lf 2023615) (lf 2023615)) (node (lf 1761367) (lf 1112510066051481648) (lf 1761367) (lf 1761367)) (node (lf 3277077) (lf 8117504237917893689392) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740205143286557491204) (lf 3211591) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 99517145063587) (lf 810733704497758236) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100905906333) (lf 963864884029227052) (lf 139100905906333) (lf 139100905906333)) (node (lf 6778560549) (lf 8117360100739585015816) (lf 6778560549) (lf 6778560549))) (node (node (lf 114909770817673) (lf 3539315) (lf 114909770817673) (lf 114909770817673)) (node (lf 1417261) (lf 126453501706336) (lf 1417261) (lf 1417261)) (node (lf 1728707) (lf 1135032458745249888) (lf 1728707) (lf 1728707)) (node (lf 2007251) (lf 6936669404126758780942) (lf 2007251) (lf 2007251))) (node (node (lf 1269787) (lf 107212853280796) (lf 1269787) (lf 1269787)) (node (lf 132504104607889) (lf 8412499009715336232988) (lf 132504104607889) (lf 132504104607889)) (node (lf 5436465223) (lf 806232304564568090) (lf 5436465223) (lf 5436465223)) (node (lf 16980549853) (lf 6493992592248802672672) (lf 16980549853) (lf 16980549853))) (node (node (lf 105014166282395) (lf 1035935128759353396) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953526453) (lf 1026907583170740254) (lf 12953526453) (lf 12953526453)) (node (lf 14363033752) (lf 891820490371940420) (lf 14363033752) (lf 14363033752)) (node (lf 3490079) (lf 120959433146436) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 286725) (lf 3277089) (lf 286725) (lf 286725)) (node (lf 10805829775) (lf 878307492936286266) (lf 10805829775) (lf 10805829775)) (node (lf 12416524441) (lf 6641602578033813061672) (lf 12416524441) (lf 12416524441)) (node (lf 8255152219) (lf 1112510067393658948) (lf 8255152219) (lf 8255152219))) (node (node (lf 92918464454791) (lf 3457353) (lf 92918464454791) (lf 92918464454791)) (node (lf 125906229469349) (lf 85771571429404) (lf 125906229469349) (lf 125906229469349)) (node (lf 9298023808193998979228) (lf 8412670155297269645356) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16443547845) (lf 103363220307976) (lf 16443547845) (lf 16443547845))) (node (node (lf 7674638247921714299016) (lf 3449251) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 4094042157) (lf 1080990364070707302) (lf 4094042157) (lf 4094042157)) (node (lf 11953868501719538221060) (lf 1144039658134372452) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2023603) (lf 84671925010446) (lf 2023603) (lf 2023603))) (node (node (lf 85232590957989897477251082) (lf 1080971123422527516) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8855301943827497287824) (lf 810733699665920028) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14027448463) (lf 846775146571595802) (lf 14027448463) (lf 14027448463)) (node (lf 210015244730486) (lf 7231916398394055458848) (lf 210015244730486) (lf 210015244730486)))) (node (node (node (lf 1597587) (lf 3359023) (lf 1597587) (lf 1597587)) (node (lf 53328528777241) (lf 1135014321366990912) (lf 53328528777241) (lf 53328528777241)) (node (lf 9224227824150620029082) (lf 7084387486198430908456) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555816989) (lf 13959618640) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 1206988891270258698) (lf 3342675) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11342766215) (lf 864783497096069160) (lf 11342766215) (lf 11342766215)) (node (lf 12819325103) (lf 95665565270062) (lf 12819325103) (lf 12819325103)) (node (lf 16175112361) (lf 6936669403027247153164) (lf 16175112361) (lf 16175112361))) (node (node (lf 5704687635) (lf 3506559) (lf 5704687635) (lf 5704687635)) (node (lf 846773498580074636) (lf 8855148807692109463576) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 98531217785703672605851654) (lf 1112496869227397128) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564533) (lf 8117360104038119899150) (lf 7852564533) (lf 7852564533))) (node (node (lf 1946378253) (lf 1144021518340046878) (lf 1946378253) (lf 1946378253)) (node (lf 103916265447589) (lf 1080949679992668188) (lf 103916265447589) (lf 103916265447589)) (node (lf 1080978823360118928) (lf 1112503467907874848) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3195139) (lf 120957017227296) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221568645) (lf 3506487) (lf 13221568645) (lf 13221568645)) (node (lf 106113677861009) (lf 117660831187030) (lf 106113677861009) (lf 106113677861009)) (node (lf 68723839311901) (lf 9298113868637915480104) (lf 68723839311901) (lf 68723839311901)) (node (lf 9298154428528259072156) (lf 7231763262812585050120) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 9961593105863866925062) (lf 3375457) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 97318121824421) (lf 98965710766132) (lf 97318121824421) (lf 97318121824421)) (node (lf 11806208975238779502624) (lf 864793391090106426) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 8389484589) (lf 7231862344203410636812) (lf 8389484589) (lf 8389484589))) (node (node (lf 2080563207) (lf 13087408224) (lf 2080563207) (lf 2080563207)) (node (lf 35737416622125) (lf 7084261378811794538524) (lf 35737416622125) (lf 35737416622125)) (node (lf 647235) (lf 720652914179440652) (lf 647235) (lf 647235)) (node (lf 206716307161204) (lf 8117288053041151606810) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 88521223397517) (lf 878300894926897196) (lf 88521223397517) (lf 88521223397517)) (node (lf 93696104730989123072213014) (lf 1134992876326813724) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 7852499029) (lf 990890335318802468) (lf 7852499029) (lf 7852499029)) (node (lf 3293453) (lf 114360215797796) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355786375) (lf 3440961) (lf 13355786375) (lf 13355786375)) (node (lf 24741763391523) (lf 131954482544752) (lf 24741763391523) (lf 24741763391523)) (node (lf 103916399599773) (lf 9297969755648862617644) (lf 103916399599773) (lf 103916399599773)) (node (lf 1859683) (lf 8117288043145546956808) (lf 1859683) (lf 1859683))) (node (node (lf 114908697059465) (lf 3260781) (lf 114908697059465) (lf 114908697059465)) (node (lf 6789194545579406164104) (lf 9664462920) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12953526449) (lf 9298239982621621616704) (lf 12953526449) (lf 12953526449)) (node (lf 16174948529) (lf 8117450174931155845132) (lf 16174948529) (lf 16174948529))) (node (node (lf 3825410057) (lf 107212585041944) (lf 3825410057) (lf 3825410057)) (node (lf 97318524493969) (lf 7084324429206577840156) (lf 97318524493969) (lf 97318524493969)) (node (lf 1925315) (lf 806234502782550030) (lf 1925315) (lf 1925315)) (node (lf 17114816699) (lf 103364428267546) (lf 17114816699) (lf 17114816699))) (node (node (lf 1302559) (lf 954870335063883822) (lf 1302559) (lf 1302559)) (node (lf 1515577) (lf 837756398552432670) (lf 1515577) (lf 1515577)) (node (lf 14430134423) (lf 882808893070671932) (lf 14430134423) (lf 14430134423)) (node (lf 3473689) (lf 107764756545596) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 548871) (lf 3522851) (lf 548871) (lf 548871)) (node (lf 10671579279) (lf 1026927929907249210) (lf 10671579279) (lf 10671579279)) (node (lf 67624059232283) (lf 8412490009113151242280) (lf 67624059232283) (lf 67624059232283)) (node (lf 1810651) (lf 16577495108) (lf 1810651) (lf 1810651))) (node (node (lf 6198790635083801870468) (lf 3260747) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6641602578041397330052) (lf 1134992877669023772) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592287) (lf 1026915281094344748) (lf 4362592287) (lf 4362592287)) (node (lf 1099004218327990436) (lf 108860778528776) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 3020201997) (lf 5829873772398985314328) (lf 3020201997) (lf 3020201997)) (node (lf 125908377182341) (lf 806222407751811080) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859795) (lf 8117288046444081840142) (lf 1859795) (lf 1859795))) (node (node (lf 102814874558611) (lf 878296495940796446) (lf 102814874558611) (lf 102814874558611)) (node (lf 483379) (lf 9371756723147742019612) (lf 483379) (lf 483379)) (node (lf 1712209) (lf 891811142845382682) (lf 1712209) (lf 1712209)) (node (lf 2089151) (lf 7231970441589584003104) (lf 2089151) (lf 2089151)))) (node (node (node (lf 872488965) (lf 3211569) (lf 872488965) (lf 872488965)) (node (lf 10625756950164884652056) (lf 125357412614216) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738222026781) (lf 8412553059507934543912) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718556701) (lf 14764925020) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 95118293049477) (lf 3424599) (lf 95118293049477) (lf 95118293049477)) (node (lf 15503581351) (lf 810742500590780460) (lf 15503581351) (lf 15503581351)) (node (lf 17114325167) (lf 1135002771931267118) (lf 17114325167) (lf 17114325167)) (node (lf 15436906664) (lf 8117261023746805940236) (lf 15436906664) (lf 15436906664))) (node (node (lf 5704687641) (lf 107212585435160) (lf 5704687641) (lf 5704687641)) (node (lf 1360121175547961382) (lf 756688306724732952) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 963883583311200390) (lf 1112503466297262088) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16980549813) (lf 8117414147233648443406) (lf 16980549813) (lf 16980549813))) (node (node (lf 51129237069837) (lf 878304193193394216) (lf 51129237069837) (lf 51129237069837)) (node (lf 9002857885867424759972) (lf 954848890963263516) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839167571) (lf 12013797408) (lf 5839167571) (lf 5839167571)) (node (lf 3514795) (lf 7674638258362913259556) (lf 3514795) (lf 3514795)))) (node (node (node (lf 882795696314450053) (lf 3440955) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 864779649745617040) (lf 125357412614240) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 95507501207548606221221916) (lf 1134999473396580392) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 17114521759) (lf 78074452492296) (lf 17114521759) (lf 17114521759))) (node (node (lf 96217938927759) (lf 3539297) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879653543) (lf 1080962876280012852) (lf 11879653543) (lf 11879653543)) (node (lf 106115691421857) (lf 1026922977675739194) (lf 106115691421857) (lf 106115691421857)) (node (lf 8389435437) (lf 90169349013516) (lf 8389435437) (lf 8389435437))) (node (node (lf 10268893319) (lf 13087408248) (lf 10268893319) (lf 10268893319)) (node (lf 62126769446959) (lf 6862945485923151052828) (lf 62126769446959) (lf 62126769446959)) (node (lf 745539) (lf 882803942651101196) (lf 745539) (lf 745539)) (node (lf 8523849851) (lf 7674584209669826576410) (lf 8523849851) (lf 8523849851))) (node (node (lf 121506572230797) (lf 954870334929666092) (lf 121506572230797) (lf 121506572230797)) (node (lf 1515671) (lf 6641584558137745408030) (lf 1515671) (lf 1515671)) (node (lf 14295916741) (lf 882803945067020336) (lf 14295916741) (lf 14295916741)) (node (lf 3244303) (lf 7305793455477668479024) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355901063) (lf 3178821) (lf 13355901063) (lf 13355901063)) (node (lf 55528894308389) (lf 702645114417414168) (lf 55528894308389) (lf 55528894308389)) (node (lf 139101174472885) (lf 8412553061706957799468) (lf 139101174472885) (lf 139101174472885)) (node (lf 106993846205060452603936802) (lf 7674584199774221926408) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 88520417976457) (lf 3457393) (lf 88520417976457) (lf 88520417976457)) (node (lf 12550791331) (lf 1026937272937513044) (lf 12550791331) (lf 12550791331)) (node (lf 1597507) (lf 131949449314376) (lf 1597507) (lf 1597507)) (node (lf 811091) (lf 108861046964236) (lf 811091) (lf 811091))) (node (node (lf 10805780631) (lf 1135014318682636312) (lf 10805780631) (lf 10805780631)) (node (lf 106114751766697) (lf 8412490002516081475612) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832771277) (lf 1112496869630050318) (lf 14832771277) (lf 14832771277)) (node (lf 8389615677) (lf 107762474844186) (lf 8389615677) (lf 8389615677))) (node (node (lf 34636831121423) (lf 1135014320159031342) (lf 34636831121423) (lf 34636831121423)) (node (lf 8120639541) (lf 8855301933377975222302) (lf 8120639541) (lf 8120639541)) (node (lf 14430134471) (lf 1112497972228702268) (lf 14430134471) (lf 14430134471)) (node (lf 3244315) (lf 114361826410556) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1106053) (lf 3260709) (lf 1106053) (lf 1106053)) (node (lf 7010483411371519295630) (lf 1144021520219095098) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11585104751532957909018) (lf 783718698971414568) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1794259) (lf 13288128563) (lf 1794259) (lf 1794259))) (node (node (lf 756688309946753158) (lf 3211601) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 8412526040113556504708) (lf 810734804009386014) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341883) (lf 1144008871808794668) (lf 8523341883) (lf 8523341883)) (node (lf 1612353544697462822) (lf 6051171644292049518604) (lf 1612353544697462822) (lf 1612353544697462822))) (node (node (lf 1812127763) (lf 3416479) (lf 1812127763) (lf 1812127763)) (node (lf 11879686285) (lf 6198817661073102192664) (lf 11879686285) (lf 11879686285)) (node (lf 1026937276495052932) (lf 806232303356608520) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8389599349) (lf 7231862345302922264590) (lf 8389599349) (lf 8389599349))) (node (node (lf 981886983952629915) (lf 107212987498526) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1532083) (lf 9297996768450533867548) (lf 1532083) (lf 1532083)) (node (lf 12396716473473078771784) (lf 1112510064575086618) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 17114734785) (lf 7305793446681575456800) (lf 17114734785) (lf 17114734785)))) (node (node (node (lf 106501) (lf 3391797) (lf 106501) (lf 106501)) (node (lf 88521357631633) (lf 138551552344136) (lf 88521357631633) (lf 88521357631633)) (node (lf 68723570860085) (lf 864783492264230952) (lf 68723570860085) (lf 68723570860085)) (node (lf 12839492372788973043740) (lf 7305541231908302716936) (lf 12839492372788973043740) (lf 12839492372788973043740))) (node (node (lf 918828891648401540) (lf 3359067) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 22542605918217) (lf 94567664451628) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738356260913) (lf 864790089333997620) (lf 35738356260913) (lf 35738356260913)) (node (lf 876643) (lf 6936696424625011425292) (lf 876643) (lf 876643))) (node (node (lf 10182981059645553180690) (lf 107213927612460) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 11879702671) (lf 783709902878392344) (lf 11879702671) (lf 11879702671)) (node (lf 44535120453701) (lf 12013600776) (lf 44535120453701) (lf 44535120453701)) (node (lf 1135041811574325428) (lf 107761669537806) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 6241394717) (lf 963877533915988008) (lf 6241394717) (lf 6241394717)) (node (lf 466995) (lf 85769960816668) (lf 466995) (lf 466995)) (node (lf 14698586323) (lf 846775147242684452) (lf 14698586323) (lf 14698586323)) (node (lf 3211529) (lf 7305757420083579682852) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617319431) (lf 3195197) (lf 2617319431) (lf 2617319431)) (node (lf 6644080675) (lf 138551552344160) (lf 6644080675) (lf 6644080675)) (node (lf 95509714830349899516968988) (lf 6862999537914772619308) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 139652608147614) (lf 6936669400828223897608) (lf 139652608147614) (lf 139652608147614))) (node (node (lf 927837191354318991) (lf 3408231) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11879653541) (lf 102264245846074) (lf 11879653541) (lf 11879653541)) (node (lf 12953575585) (lf 1035933474257174592) (lf 12953575585) (lf 12953575585)) (node (lf 1639378441198141484) (lf 7674638245168773726220) (lf 1639378441198141484) (lf 1639378441198141484))) (node (node (lf 14429708439) (lf 878288798956634136) (lf 14429708439) (lf 14429708439)) (node (lf 62126769446953) (lf 756690505747988508) (lf 62126769446953) (lf 62126769446953)) (node (lf 1695949) (lf 990890333708189708) (lf 1695949) (lf 1695949)) (node (lf 8523833403) (lf 7231916395095520575514) (lf 8523833403) (lf 8523833403))) (node (node (lf 121508719763613) (lf 1080971124496269356) (lf 121508719763613) (lf 121508719763613)) (node (lf 1466519) (lf 756691605259616286) (lf 1466519) (lf 1466519)) (node (lf 16443416773) (lf 1112503468981616688) (lf 16443416773) (lf 16443416773)) (node (lf 3178773) (lf 7674737344151785357360) (lf 3178773) (lf 3178773)))) (node (node (node (lf 40134925950983) (lf 3293509) (lf 40134925950983) (lf 40134925950983)) (node (lf 88255274378863047984037892) (lf 711654512695427100) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 103915996946589) (lf 864785691287486508) (lf 103915996946589) (lf 103915996946589)) (node (lf 1876069) (lf 7231916385199915925512) (lf 1876069) (lf 1876069))) (node (node (lf 114909770817677) (lf 3424627) (lf 114909770817677) (lf 114909770817677)) (node (lf 128655344124076) (lf 117657408634966) (lf 128655344124076) (lf 128655344124076)) (node (lf 811075) (lf 1026937271326900308) (lf 811075) (lf 811075)) (node (lf 2023669) (lf 5903651735997144842254) (lf 2023669) (lf 2023669))) (node (node (lf 12416458905) (lf 878300893853155356) (lf 12416458905) (lf 12416458905)) (node (lf 132503030833297) (lf 6862972507520915324956) (lf 132503030833297) (lf 132503030833297)) (node (lf 14832738445) (lf 12013649934) (lf 14832738445) (lf 14832738445)) (node (lf 16980599005) (lf 8117504225823265783834) (lf 16980599005) (lf 16980599005))) (node (node (lf 10551816850933027127318) (lf 954870335466537012) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 3825541145) (lf 86869472247838) (lf 3825541145) (lf 3825541145)) (node (lf 1753300) (lf 12617932860) (lf 1753300) (lf 1753300)) (node (lf 3359007) (lf 108864805060676) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204359) (lf 3424553) (lf 1204359) (lf 1204359)) (node (lf 53328528793629) (lf 1026927930309902400) (lf 53328528793629) (lf 53328528793629)) (node (lf 16845873339) (lf 810740298346299432) (lf 16845873339) (lf 16845873339)) (node (lf 16846119067) (lf 990906279244038224) (lf 16846119067) (lf 16846119067))) (node (node (lf 221195) (lf 3342673) (lf 221195) (lf 221195)) (node (lf 6912548903) (lf 86871083253790) (lf 6912548903) (lf 6912548903)) (node (lf 12953575611) (lf 864786790799114286) (lf 12953575611) (lf 12953575611)) (node (lf 1108012517094375590) (lf 8117206980551277395980) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 945853788618670227) (lf 3383707) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 103915728511141) (lf 7084261376612771282968) (lf 103915728511141) (lf 103915728511141)) (node (lf 56630687899719) (lf 806241099449761800) (lf 56630687899719) (lf 56630687899719)) (node (lf 8389566565) (lf 90169483231246) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214830107) (lf 1035935127282958366) (lf 2214830107) (lf 2214830107)) (node (lf 3825639461) (lf 8412580074508629049372) (lf 3825639461) (lf 3825639461)) (node (lf 1513271053890756680) (lf 806234503990509600) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 17047716032) (lf 8117459193125526880288) (lf 17047716032) (lf 17047716032)))) (node (node (node (lf 565253) (lf 3359031) (lf 565253) (lf 565253)) (node (lf 106113677910161) (lf 1080980471888609364) (lf 106113677910161) (lf 106113677910161)) (node (lf 35738221977645) (lf 92365419773992) (lf 35738221977645) (lf 35738221977645)) (node (lf 1135028616763703500) (lf 5682236760618164142088) (lf 1135028616763703500) (lf 1135028616763703500))) (node (node (lf 25840603750407) (lf 3277149) (lf 25840603750407) (lf 25840603750407)) (node (lf 31339370061833) (lf 1135001673762045996) (lf 31339370061833) (lf 31339370061833)) (node (lf 35738221944865) (lf 9298239976024551850036) (lf 35738221944865) (lf 35738221944865)) (node (lf 7584178277) (lf 8117288045344570212364) (lf 7584178277) (lf 7584178277))) (node (node (lf 1237015) (lf 107215269789760) (lf 1237015) (lf 1237015)) (node (lf 12819226767) (lf 83569326751768) (lf 12819226767) (lf 12819226767)) (node (lf 1477224663142154308) (lf 806229005090111500) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 974935) (lf 114358739402766) (lf 974935) (lf 974935))) (node (node (lf 4093878285) (lf 1080971124227833896) (lf 4093878285) (lf 4093878285)) (node (lf 417815) (lf 9298185919634883772444) (lf 417815) (lf 417815)) (node (lf 1744981) (lf 936838887815667748) (lf 1744981) (lf 1744981)) (node (lf 3178765) (lf 7674737337554715590692) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764917767) (lf 3326269) (lf 4764917767) (lf 4764917767)) (node (lf 15235063971) (lf 1144039662764933220) (lf 15235063971) (lf 15235063971)) (node (lf 139101174472891) (lf 8412526040109193527340) (lf 139101174472891) (lf 139101174472891)) (node (lf 193520556802128) (lf 8117261021547782684680) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 97316511015053) (lf 3539303) (lf 97316511015053) (lf 97316511015053)) (node (lf 101716705222793) (lf 1135009370343440442) (lf 101716705222793) (lf 101716705222793)) (node (lf 106115557105825) (lf 9298113881832055013440) (lf 106115557105825) (lf 106115557105825)) (node (lf 202317723467824) (lf 8117414146134136815628) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1677910025) (lf 878304192119652376) (lf 1677910025) (lf 1677910025)) (node (lf 11216124835161333678124) (lf 9371702679952213475356) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1695939) (lf 9396215820) (lf 1695939) (lf 1695939)) (node (lf 16980599019) (lf 96767358402586) (lf 16980599019) (lf 16980599019))) (node (node (lf 990895282853224602) (lf 878300895061114926) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1368215) (lf 8412490003615593103390) (lf 1368215) (lf 1368215)) (node (lf 1540295949585891350) (lf 11811577904) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3293461) (lf 114361021104176) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9740205152082650513412) (lf 3227975) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 99517413499043) (lf 837755302262030364) (lf 99517413499043) (lf 99517413499043)) (node (lf 7084401006900703232156) (lf 1080958476085690412) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 13134604253569890156580) (lf 96766150443016) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 114910844559497) (lf 3252619) (lf 114910844559497) (lf 114910844559497)) (node (lf 33538393350181) (lf 131951059927136) (lf 33538393350181) (lf 33538393350181)) (node (lf 1859779) (lf 126451891093600) (lf 1859779) (lf 1859779)) (node (lf 2007219) (lf 7231817309306648477710) (lf 2007219) (lf 2007219))) (node (node (lf 32437673631771) (lf 954870333855924252) (lf 32437673631771) (lf 32437673631771)) (node (lf 7084346957107568115856) (lf 783712105122873372) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 5436465167) (lf 806234503587856410) (lf 5436465167) (lf 5436465167)) (node (lf 16980549821) (lf 6936714450018637217824) (lf 16980549821) (lf 16980549821))) (node (node (lf 10805829787) (lf 1080971125033140276) (lf 10805829787) (lf 10805829787)) (node (lf 12416622761) (lf 86869472444446) (lf 12416622761) (lf 12416622761)) (node (lf 1753240) (lf 891820486345408580) (lf 1753240) (lf 1753240)) (node (lf 3522847) (lf 8117504250012521594950) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 548869) (lf 3326241) (lf 548869) (lf 548869)) (node (lf 12819112095) (lf 107214866546746) (lf 12819112095) (lf 12819112095)) (node (lf 864792845361676440) (lf 6862963506918730334248) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6241869851) (lf 13153894451) (lf 6241869851) (lf 6241869851))) (node (node (lf 84122371432581) (lf 3490121) (lf 84122371432581) (lf 84122371432581)) (node (lf 99517413499013) (lf 1026906486611935260) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564735) (lf 9298113870836938735660) (lf 1564735) (lf 1564735)) (node (lf 16443547813) (lf 8117450172732132589576) (lf 16443547813) (lf 16443547813))) (node (node (lf 7674638256168252850316) (lf 3473785) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3288702989) (lf 131951059992688) (lf 3288702989) (lf 3288702989)) (node (lf 11953940559313576148996) (lf 2023475) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2056419) (lf 6493974567954688507918) (lf 2056419) (lf 2056419))) (node (node (lf 85232590957988797898440714) (lf 107212853674012) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8855301943827363070096) (lf 8486313007608072929308) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1695943) (lf 1112492472388780058) (lf 1695943) (lf 1695943)) (node (lf 1720444884832141374) (lf 7305703374689027883040) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1597603) (lf 3440943) (lf 1597603) (lf 1597603)) (node (lf 53330676293661) (lf 1144021520621748288) (lf 53330676293661) (lf 53330676293661)) (node (lf 1548349) (lf 837761894499958824) (lf 1548349) (lf 1548349)) (node (lf 68725987057749) (lf 16577593424) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 9887652997285959254020) (lf 3391829) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15503532199) (lf 92368641196072) (lf 15503532199) (lf 15503532199)) (node (lf 12819325087) (lf 1135002771931070510) (lf 12819325087) (lf 12819325087)) (node (lf 16108011748) (lf 7231817308207136849932) (lf 16108011748) (lf 16108011748))) (node (node (lf 3557007385) (lf 3539327) (lf 3557007385) (lf 3557007385)) (node (lf 1433647) (lf 711652312061558808) (lf 1433647) (lf 1433647)) (node (lf 98531217821732469624815622) (lf 891811141637423112) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852433461) (lf 96766553096206) (lf 7852433461) (lf 7852433461))) (node (node (lf 4093878299) (lf 878296496611885096) (lf 4093878299) (lf 4093878299)) (node (lf 134702591025317) (lf 954848889352650780) (lf 134702591025317) (lf 134702591025317)) (node (lf 1080978823360118928) (lf 990890335050367008) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3227907) (lf 6936768495413189017636) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074117765) (lf 3522871) (lf 11074117765) (lf 11074117765)) (node (lf 725166411895472272) (lf 1080981571400237142) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 68723570810925) (lf 92367030583336) (lf 68723570810925) (lf 68723570810925)) (node (lf 1135028616360984732) (lf 7305550239107557474312) (lf 1135028616360984732) (lf 1135028616360984732))) (node (node (lf 9961593105864873598986) (lf 3440993) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 92919941079177) (lf 98965710962740) (lf 92919941079177) (lf 92919941079177)) (node (lf 11806208975238511067168) (lf 1080966172667084858) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 8389533797) (lf 7305649320498383061004) (lf 8389533797) (lf 8389533797))) (node (node (lf 5838725143) (lf 125357412974692) (lf 5838725143) (lf 5838725143)) (node (lf 62125695688749) (lf 9371657643955939688476) (lf 62125695688749) (lf 62125695688749)) (node (lf 745551) (lf 806234502648332300) (lf 745551) (lf 745551)) (node (lf 1693419988264583224) (lf 87971265249306) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 103914654638235) (lf 878304193461829676) (lf 103914654638235) (lf 103914654638235)) (node (lf 1515699) (lf 1144000075715772444) (lf 1515699) (lf 1515699)) (node (lf 7852433477) (lf 11006271524) (lf 7852433477) (lf 7852433477)) (node (lf 3326221) (lf 120957285662756) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10134610055) (lf 3506497) (lf 10134610055) (lf 10134610055)) (node (lf 29139809902627) (lf 1135039060579942512) (lf 29139809902627) (lf 29139809902627)) (node (lf 139100906021021) (lf 9371756731943835041836) (lf 139100906021021) (lf 139100906021021)) (node (lf 6913040483) (lf 87970057289736) (lf 6913040483) (lf 6913040483))) (node (node (lf 97317584773263) (lf 3309933) (lf 97317584773263) (lf 97317584773263)) (node (lf 12550791341) (lf 131951059927112) (lf 12550791341) (lf 12550791341)) (node (lf 12953526433) (lf 1144019866925072448) (lf 12953526433) (lf 12953526433)) (node (lf 1007733) (lf 107761535320076) (lf 1007733) (lf 1007733))) (node (node (lf 31338296188937) (lf 1026927927625547800) (lf 31338296188937) (lf 31338296188937)) (node (lf 132503030849705) (lf 774704902646890524) (lf 132503030849705) (lf 132503030849705)) (node (lf 1925339) (lf 1112485874513608718) (lf 1925339) (lf 1925339)) (node (lf 9372081034554964132026) (lf 7305793443383040573466) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 18144022454295) (lf 107214061436974) (lf 18144022454295) (lf 18144022454295)) (node (lf 4362543157) (lf 837756400163045406) (lf 4362543157) (lf 4362543157)) (node (lf 1761479) (lf 1112496872717058108) (lf 1761479) (lf 1761479)) (node (lf 3490073) (lf 7674737350748855124028) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 286739) (lf 3178789) (lf 286739) (lf 286739)) (node (lf 12819095707) (lf 1080971125435793466) (lf 12819095707) (lf 12819095707)) (node (lf 11585104751533025091634) (lf 6641611585233067819048) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14832853203) (lf 936857586157355078) (lf 14832853203) (lf 14832853203))) (node (node (lf 684626317392527492) (lf 3293515) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8412526040113757855906) (lf 1144000076923781148) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8523358271) (lf 9298185928430976794668) (lf 8523358271) (lf 8523358271)) (node (lf 1892455) (lf 8117504215927661133832) (lf 1892455) (lf 1892455))) (node (node (lf 188435) (lf 3219847) (lf 188435) (lf 188435)) (node (lf 4094009357) (lf 6198808653873847435288) (lf 4094009357) (lf 4094009357)) (node (lf 1026937276964839618) (lf 1112467182413004808) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1859763) (lf 87970459942926) (lf 1859763) (lf 1859763))) (node (node (lf 102815008776339) (lf 878297595452440606) (lf 102815008776339) (lf 102815008776339)) (node (lf 417827) (lf 7822257242551085383708) (lf 417827) (lf 417827)) (node (lf 53331750412361) (lf 936847139119169562) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114816703) (lf 7305757417884556427296) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 73733) (lf 3244337) (lf 73733) (lf 73733)) (node (lf 10625756967207516225564) (lf 126456924258376) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723839311931) (lf 837761897721184296) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492374438441861204) (lf 16577691740) (lf 12839492374438441861204) (lf 12839492374438441861204))) (node (node (lf 112711552966797) (lf 3473751) (lf 112711552966797) (lf 112711552966797)) (node (lf 15503515783) (lf 837764098355052588) (lf 15503515783) (lf 15503515783)) (node (lf 17114325151) (lf 9298185929530488422446) (lf 17114325151) (lf 17114325151)) (node (lf 16108011688) (lf 84671790792716) (lf 16108011688) (lf 16108011688))) (node (node (lf 5704687645) (lf 107212853870620) (lf 5704687645) (lf 5704687645)) (node (lf 1360121175480778766) (lf 6641602569237720039448) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 1035941177349128326) (lf 990890333439754248) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16443547861) (lf 103363622961166) (lf 16443547861) (lf 16443547861))) (node (node (lf 51131384569883) (lf 878307491728326696) (lf 51131384569883) (lf 51131384569883)) (node (lf 1098981675520925874) (lf 9298113862040845713436) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6107603027) (lf 10738393120) (lf 6107603027) (lf 6107603027)) (node (lf 3547567) (lf 8117360116132747804708) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3506491) (lf 1105927) (lf 1105927)) (node (lf 864779649611399312) (lf 126456924258400) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 95509714830349899919687724) (lf 1144006672785539112) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 139652608213198) (lf 5903651732698609958920) (lf 139652608213198) (lf 139652608213198))) (node (node (lf 783713206245908614) (lf 3228003) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11342766217) (lf 1135006071808557108) (lf 11342766217) (lf 11342766217)) (node (lf 12953575613) (lf 9298239979323086733370) (lf 12953575613) (lf 12953575613)) (node (lf 1639378441600843876) (lf 6936768482219049484300) (lf 1639378441600843876) (lf 1639378441600843876))) (node (node (lf 14429659287) (lf 138551552508028) (lf 14429659287) (lf 14429659287)) (node (lf 35737416605737) (lf 7084306414808068325404) (lf 35737416605737) (lf 35737416605737)) (node (lf 876611) (lf 891811141905858572) (lf 876611) (lf 876611)) (node (lf 8389615723) (lf 8117306067439661121562) (lf 8389615723) (lf 8389615723))) (node (node (lf 121508719730843) (lf 107213927219244) (lf 121508719730843) (lf 121508719730843)) (node (lf 2023609) (lf 7084306415907579953182) (lf 2023609) (lf 2023609)) (node (lf 121510330785989) (lf 1112496871911751728) (lf 121510330785989) (lf 121510330785989)) (node (lf 3260687) (lf 7674728336952530599984) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13356032135) (lf 3195205) (lf 13356032135) (lf 13356032135)) (node (lf 55528894341157) (lf 711652313672171544) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557073053) (lf 837764096744439852) (lf 106115557073053) (lf 106115557073053)) (node (lf 15504023779) (lf 8117306057544056471560) (lf 15504023779) (lf 15504023779))) (node (node (lf 97316510998665) (lf 3482023) (lf 97316510998665) (lf 97316510998665)) (node (lf 15772115119) (lf 1080980468466057300) (lf 15772115119) (lf 15772115119)) (node (lf 565315) (lf 1135039055815114824) (lf 565315) (lf 565315)) (node (lf 811059) (lf 8117504218126684389388) (lf 811059) (lf 811059))) (node (node (lf 10268893321) (lf 1144021517937393688) (lf 10268893321) (lf 10268893321)) (node (lf 97318390276241) (lf 774704905868115996) (lf 97318390276241) (lf 97318390276241)) (node (lf 14027432077) (lf 936847138313863182) (lf 14027432077) (lf 14027432077)) (node (lf 8389566557) (lf 7674737332057157451802) (lf 8389566557) (lf 8389566557))) (node (node (lf 17044242358287) (lf 878304193998700596) (lf 17044242358287) (lf 17044242358287)) (node (lf 4362543145) (lf 864777997927317534) (lf 4362543145) (lf 4362543145)) (node (lf 14430134423) (lf 990895284127760444) (lf 14430134423) (lf 14430134423)) (node (lf 3277083) (lf 120958896275516) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 1204357) (lf 1204357)) (node (lf 1318945) (lf 107215269199936) (lf 1318945) (lf 1318945)) (node (lf 12819341499) (lf 9297942731852075089960) (lf 12819341499) (lf 12819341499)) (node (lf 2056411) (lf 13289021510) (lf 2056411) (lf 2056411))) (node (node (lf 756688309946753156) (lf 3244369) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 8412526040113757855876) (lf 86871082860574) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4228243487) (lf 9372080991117006307372) (lf 4228243487) (lf 4228243487)) (node (lf 15504007367) (lf 6493893502061884063756) (lf 15504007367) (lf 15504007367))) (node (node (lf 10403111059) (lf 3441021) (lf 10403111059) (lf 10403111059)) (node (lf 12684992677) (lf 6346391613663047041048) (lf 12684992677) (lf 12684992677)) (node (lf 8412670172895966150788) (lf 1112477078017802248) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8121131109) (lf 7305649321597894688782) (lf 8121131109) (lf 8121131109))) (node (node (lf 981886983818403986) (lf 954870333990141982) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1466531) (lf 9371783744745506291740) (lf 1466531) (lf 1466531)) (node (lf 1513262256791076936) (lf 10335182874) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16980517057) (lf 8117450185926272122912) (lf 16980517057) (lf 16980517057)))) (node (node (node (lf 2483134469) (lf 3424565) (lf 2483134469) (lf 2483134469)) (node (lf 106113677910173) (lf 139651063988296) (lf 106113677910173) (lf 106113677910173)) (node (lf 33539064438813) (lf 864783495485456424) (lf 33539064438813) (lf 33539064438813)) (node (lf 12839492374438441811996) (lf 7674476113383164837896) (lf 12839492374438441811996) (lf 12839492374438441811996))) (node (node (lf 918828892453732493) (lf 3178845) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 26940786663433) (lf 1026915282704957484) (lf 26940786663433) (lf 26940786663433)) (node (lf 35738356260897) (lf 8412580087702768582708) (lf 35738356260897) (lf 35738356260897)) (node (lf 1007723) (lf 7231844329804901122060) (lf 1007723) (lf 1007723))) (node (node (lf 10182981059645284696068) (lf 107214061830190) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 97318524477583) (lf 864774696171208728) (lf 97318524477583) (lf 97318524477583)) (node (lf 40136939708425) (lf 9127780360) (lf 40136939708425) (lf 40136939708425)) (node (lf 991351) (lf 8117459183229922230286) (lf 991351) (lf 991351))) (node (node (lf 33537319477261) (lf 107213658783784) (lf 33537319477261) (lf 33537319477261)) (node (lf 516153) (lf 1134992876326617116) (lf 516153) (lf 516153)) (node (lf 14295916691) (lf 882803944261713956) (lf 14295916691) (lf 14295916691)) (node (lf 3227913) (lf 103365099356196) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764803079) (lf 3244349) (lf 4764803079) (lf 4764803079)) (node (lf 10699552943005363372067) (lf 139651063988320) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 106115557187765) (lf 7084360466799689891884) (lf 106115557187765) (lf 106115557187765)) (node (lf 139652339712158) (lf 7231817306008113594376) (lf 139652339712158) (lf 139652339712158))) (node (node (lf 927837191354310790) (lf 3424615) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 101716168319113) (lf 1026922979286351930) (lf 101716168319113) (lf 101716168319113)) (node (lf 106115557171377) (lf 1080969471201968192) (lf 106115557171377) (lf 106115557171377)) (node (lf 1639378441600794668) (lf 8117360102938608271372) (lf 1639378441600794668) (lf 1639378441600794668))) (node (node (lf 7895918115861830975622) (lf 878296495538143256) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11215908654132681343016) (lf 8412471988117571960860) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1679555) (lf 1112510063635562508) (lf 1679555) (lf 1679555)) (node (lf 8255266875) (lf 7305703371390492999706) (lf 8255266875) (lf 8255266875))) (node (node (lf 121508719730829) (lf 107213927415852) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564839) (lf 756691606870229022) (lf 1564839) (lf 1564839)) (node (lf 134705007206597) (lf 990888681219186736) (lf 134705007206597) (lf 134705007206597)) (node (lf 3195157) (lf 8117459201921619902512) (lf 3195157) (lf 3195157)))) (node (node (node (lf 40134926082057) (lf 3342661) (lf 40134926082057) (lf 40134926082057)) (node (lf 88255274414894044026257412) (lf 756690508969213980) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139100905971885) (lf 8855301941074556616748) (lf 139100905971885) (lf 139100905971885)) (node (lf 6778806341) (lf 7305703361494888349704) (lf 6778806341) (lf 6778806341))) (node (node (lf 114910844559501) (lf 3473779) (lf 114910844559501) (lf 114910844559501)) (node (lf 128655344107682) (lf 1080981567977685078) (lf 128655344107682) (lf 128655344107682)) (node (lf 1614019) (lf 9298185950421209350228) (lf 1614019) (lf 1614019)) (node (lf 2056437) (lf 6051225688587089690638) (lf 2056437) (lf 2056437))) (node (node (lf 12416393353) (lf 878304192388087836) (lf 12416393353) (lf 12416393353)) (node (lf 106114751733905) (lf 783712101901647900) (lf 106114751733905) (lf 106114751733905)) (node (lf 990906280989720716) (lf 9530433550) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16980598973) (lf 114359544709146) (lf 16980598973) (lf 16980598973))) (node (node (lf 10551816850933027094542) (lf 107214464090164) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 8120639529) (lf 954849990474891294) (lf 8120639529) (lf 8120639529)) (node (lf 14363033752) (lf 12617441340) (lf 14363033752) (lf 14363033752)) (node (lf 3408159) (lf 8117504248913009967172) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335431) (lf 3457321) (lf 1335431) (lf 1335431)) (node (lf 35736342749209) (lf 1035935129564659776) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819325083) (lf 810740299956912168) (lf 12819325083) (lf 12819325083)) (node (lf 1810525) (lf 1112510068198965328) (lf 1810525) (lf 1810525))) (node (node (lf 1155085) (lf 3195219) (lf 1155085) (lf 1155085)) (node (lf 6912532515) (lf 1134993977180651550) (lf 6912532515) (lf 6912532515)) (node (lf 12953575599) (lf 864786792409727022) (lf 12953575599) (lf 12953575599)) (node (lf 16175128805) (lf 78074720927756) (lf 16175128805) (lf 16175128805))) (node (node (lf 1946361875) (lf 3408255) (lf 1946361875) (lf 1946361875)) (node (lf 97318390243469) (lf 711652308840333336) (lf 97318390243469) (lf 97318390243469)) (node (lf 56630151012359) (lf 846775145363636232) (lf 56630151012359) (lf 56630151012359)) (node (lf 8389566549) (lf 7231916388498450808846) (lf 8389566549) (lf 8389566549))) (node (node (lf 18143888236557) (lf 1080971123556745246) (lf 18143888236557) (lf 18143888236557)) (node (lf 4094074917) (lf 8855301932278463594524) (lf 4094074917) (lf 4094074917)) (node (lf 132505178579089) (lf 882803943993278496) (lf 132505178579089) (lf 132505178579089)) (node (lf 17047617728) (lf 108862389141536) (lf 17047617728) (lf 17047617728)))) (node (node (node (lf 4630814725) (lf 3408183) (lf 4630814725) (lf 4630814725)) (node (lf 88521223381137) (lf 116561319755860) (lf 88521223381137) (lf 88521223381137)) (node (lf 35738221977629) (lf 1080956277062434856) (lf 35738221977629) (lf 35738221977629)) (node (lf 995415378645057692) (lf 6051171642093026263048) (lf 995415378645057692) (lf 995415378645057692))) (node (node (lf 43433863667727) (lf 3293533) (lf 43433863667727) (lf 43433863667727)) (node (lf 10920724719606218145828) (lf 95667175882798) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 35737953509409) (lf 864793387868880954) (lf 35737953509409) (lf 35737953509409)) (node (lf 8389533803) (lf 87970325725196) (lf 8389533803) (lf 8389533803))) (node (node (lf 2080579607) (lf 13087408200) (lf 2080579607) (lf 2080579607)) (node (lf 855780697969049742) (lf 1080947480969412632) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1477220814650114056) (lf 1112473779751305228) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 2089207) (lf 120955809267726) (lf 2089207) (lf 2089207))) (node (node (lf 6241361933) (lf 107213658980392) (lf 6241361933) (lf 6241361933)) (node (lf 516135) (lf 9371972895929856196636) (lf 516135) (lf 516135)) (node (lf 6241820755) (lf 936847139790258212) (lf 6241820755) (lf 6241820755)) (node (lf 3195149) (lf 8117459195324550135844) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 9597689991) (lf 9597689991)) (node (lf 1368227) (lf 1080990367493259366) (lf 1368227) (lf 1368227)) (node (lf 103916399665325) (lf 8486313016404165951532) (lf 103916399665325) (lf 103916399665325)) (node (lf 193520556802080) (lf 84671522357256) (lf 193520556802080) (lf 193520556802080))) (node (node (lf 114908697059469) (lf 3178861) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416589993) (lf 1026926277821235264) (lf 12416589993) (lf 12416589993)) (node (lf 12953559217) (lf 1080969471202164800) (lf 12953559217) (lf 12953559217)) (node (lf 1974481) (lf 103363488743436) (lf 1974481) (lf 1974481))) (node (node (lf 18143619768329) (lf 878307490654584856) (lf 18143619768329) (lf 18143619768329)) (node (lf 11216124835161333661736) (lf 6420241642551826022428) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1794255) (lf 16577036300) (lf 1794255) (lf 1794255)) (node (lf 16980598971) (lf 7231970438291049119770) (lf 16980598971) (lf 16980598971))) (node (node (lf 8117414157133615939724) (lf 878304193596047406) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2023591) (lf 774706005379743774) (lf 2023591) (lf 2023591)) (node (lf 12618104419007622332438) (lf 12013928496) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3326229) (lf 120958090969136) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9740205152083657170950) (lf 3375433) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 125906229436579) (lf 864776900026302492) (lf 125906229436579) (lf 125906229436579)) (node (lf 9298023808194401697964) (lf 94566053642284) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15369789637) (lf 7231970428395444469768) (lf 15369789637) (lf 15369789637))) (node (node (lf 114910844690577) (lf 3375481) (lf 114910844690577) (lf 114910844690577)) (node (lf 26941055082509) (lf 138548129792096) (lf 26941055082509) (lf 26941055082509)) (node (lf 1613893) (lf 131949449314400) (lf 1613893) (lf 1613893)) (node (lf 2056439) (lf 7305604285601620901902) (lf 2056439) (lf 2056439))) (node (node (lf 50029859659795) (lf 107212853477404) (lf 50029859659795) (lf 50029859659795)) (node (lf 8855301943827497320616) (lf 9297942725255005323292) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 5302181903) (lf 792718200235491354) (lf 5302181903) (lf 5302181903)) (node (lf 16980353213) (lf 7674584212968361459744) (lf 16980353213) (lf 16980353213))) (node (node (lf 88521357582479) (lf 107214464286772) (lf 88521357582479) (lf 88521357582479)) (node (lf 12416622745) (lf 1026907584512950302) (lf 12416622745) (lf 12416622745)) (node (lf 1736856) (lf 1112497972765573188) (lf 1736856) (lf 1736856)) (node (lf 3178785) (lf 114362497499206) (lf 3178785) (lf 3178785)))))))
set_option maxRecDepth 524288 in
private def p41547 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x243c475882d10b20d741af832705660ae406b8fc1002a007c8be839b036611528bec319051945ee2c683410af23e7c25e9157121e20b41ae832722f303548bbc0d700be042a8bac8e10da545ce3068654a2e30c147f5516f80be0364068516d837618ca8b4c4f70ae601248b4516b828e22a28b4c6890a25459e02f80e101a145960169152a2c706dc05251618c32064a8afcc7901562b828aec57501b6456e0e980b2a2b315247c783050da5455e47085490da54556016904ea2a7152488b51518e861cfc32c45918b1e152c2a286430c8216442de90d8a29f15642aa914d8e861cfc327514b860e451e1878fcaa28b096c014514383aa093a89fc39b052544be016807c8fef106c0ca4591a25e44fc2b887f7174615cc2bd90010af616442a58549224a3bb25d1c57b1fd51fde2b9857b0b22163c2be854b0a92151c2a291430cb63bb43fb81bf006a02823fbc1bf0f8223f43ec87bd121a1fa43e3885f114a1f1446188e70ab615642aa8e151f3e3ce470d8e171c32138410286550ca21e2c2ed85e1228a1b4c36886270ed61dbc33a914701c23a340168ba30be617541248711038e19947b98111030616c40c381330de6124c0ae88f303ee24543fb4ba39746452611f85fea28f155c2aa80d1049a00542f98514a28b0bec183830d1fb23f0419a908ca28715c48a0c57b200144fe897857b1fe944f60cf910b022243723f7c8eb0fdd44ee12d8324a0df06140c3814320de07da89cc25b05f144c62f3864ea25f15f48979130a26f011404951358eee1df4388513380ca14ba898c5570aaa44c40359076a2633cd42b88f3ea25f15f42ac85570aaa196c2f3864f0a5614b439f878d055e01ac0368f0f1aea0f8c0ba85fca25b0c5c895c25b052144a61839117a22e413a893c6350cea16f428a51258ee20c3c0e191238da6448681580a4a23f441445f511d89aa139c1f1511b8aae44661cc83970051445e81586d2a22b0ae4138511382b208a404982b306bd44464618830a21f0814328510d913a23042cb85470c61436601c90d8a217026401a81b1014107fe0ff820307c5401614e9004a213196c2ce5107806a029c81586d0a20b230c47351038ae602e2880c04b0a29194e32b855f0ca543fe2b085670ca143f60228514a1f71d343c3c7390f0d43e61c983ff075d1f263e4890d0f6543de36f85a6912322442a950f590de2252879c039209e165c878c7c710be2272862d04f0f8201f43dbc8fd0f6d246e862891aa1df243c4704411871a05f420850ed871a1042875c3cd07920852874c86121cf247448d50e58222060a871d0d7209d43863e5886f921e21ba86fc5d10a2143760c190dba05e1ef286cc0a10a0a435e3e3885f10ed435639d9004906f241441b4849923a2122869c1ad1c9d0eb63948401072611b414283aca1a305cc04750cf8bce1942866c1730491432e2e58710a1671cdc1f690b291531cdc38c90230e8e4314454503d857e0f1481e881aa19307d4837c3c520de1fe241dc1c11d591ebe3d7883a914f24544534f4383523d0a863c39308da0fec39683aea18b247447f50c387ee42ee39b90baa18342e4161481f91de207a85fc8651207241448150bd8f5a24221d9c393076542ee16187472173207c4778906a16f0e4c1fd83aea16b0fdc39b838b0e3609a4859c747074620d448050b1895e0852857c1a91d4142b611687bf2157243c40048698f5e21a2852d0a502d11f8e48287e291e322bc46cc8ef11b11ec63d888f10de542a64318835922a20d241ec7b1107a0f12853c865103b241440e48d3923a234a852c7e3120a2192476c8ef11d91f961fa82c302d2207c47787e4a1471d6c38850a18e620ec284fc17301251f9e29a8d268f5b1eb43f3509d872a1cfc3b28710a11f1cec333908ea1370e4c1d643b187260ec284cc753081f0e34207509784d60afa84ac8d3123a206a849c91d1151424671b8e330a6a38d2847c51d0d25423612d82f2a11714148438132a1130964158508790e6421647587daa107184c0c943ab87260eaa840cb4f183610cc612507f8e561e0a83ec1d320f70124059507989ca134c1f150778bce14b283ac8e320e723f4438501d80924072838c82720df2414420452f89f214ba836c0490ae602d2835c401080a0932834c31f0169419e01b82ff20cb413c831c35b20c31efc487882ca0bf101481047a9a09e1f043d488710a0d41763e1905b91d622f282cc4ef0cf6141a82bc4ef0cf600fc283505590ea205e4618816a0a718543885051883207ec0c8504f8132028a823c0f7208d413601f82b90a6e412e02b807ca093026c0625047862a40a2822c33501a5410e00f801920830b84048503f922a23ca43cc90d10f140f648e883ca0770c9c36c8380a0730584116503780b6031281ac2db012140ce3de9031921a1f220b5c16b07c540be48687e8a05b1fac48787caa057239c46187c4a05315bc05a50278f82204e47e88128b57161406945a98b5215542d550258c4e1c7c3b948c991962322811c5ad0bb940863a082a707c5407e2548765084918ee233863b03c540762b98512a037123411184c6a0331cfc80bc2ad0d394056150832ca0270fb41f98cb6a02302ac11f81e2a01f0dbc806c0ab0649402e1f3838b04de10f41d1500985be0b341f1500787ce10a426050058cce1a423a2c7370e89) (ReplayFast.packedGroup 6 0x163c06b804f00f512ee87b812b1d7212ec18287690a96151c30686430c7a066c0e485bd23663ba48d78f6ea36715f479c8305236546be052803502221ef43e0890d11fa1fa43ec91aea36715e410291670a963bb474680a5005a1ef43e0890d11fa1fa43ec854b0a8e3dcc8d8c111235f061c21a81389c8f44743d044bb9d723ffc2be8f390af208148b38eed037a15e41028e8d060a152c2a480a50f8a230c473883110b61b4433a84bb06ba0d7c19382b301ae005400f8e4720df156c149839b089a164620482f889770c142a580a50f7e243c3da87bd121a1fa43e3885f113a15e4102812b0ed212ec21784b520de035c027802d0ae23fd42c8853b056e01f2837c54b014a1ef448687e90f8e217c44e87c5118620c4193835b056e16462be85710ab2085c2a585471c2a38647fa906f0a763dcc2ce81c90b21455e27b80450a253ae67ff857d235e3ce475c860d060a04ac3b485791f3e3bb425e91630f8a1efc461890f106220041ae832722ae03528d7c12b060a1da41a081070216017c7cf8eed097a3ae4306857922c61f143df88c3121e20c4400835d064e035c8abc1e5041a08bc0ec85909e6f079406b487183fa4582095cfeb060a21c40958f3701ea455a095c12b1ffd46b620482f6a35718640ca51a584c20be28cfc40905e945b637c87070f053cde0958f3722da15e487b91958ada168a8b6c87102563cdc07d916c9e6f3ba40de8f3690e321c40d98f9ea31b011c8ca517589fa1c42438c305233e21c409591571ffd391e74682b91f8121c68cf8871025615247cf84bd231a03c48d283271c8e02fc8ba84bd100208ac0b08e8ca3530c648464e478a92391c36988e111ca243c475882d10b20d7c22882b908123c5c18c91a784b60bc28d2c4bd0a920d744169175921e45d28c6c4bd0a921b4c47088e5121e23ac416885906be1154159839b073e46328d1c16100f1468612d828ca33f3ae4182854b0a921b4c47388c30f8a0294776517b838a45ec0594855921e21528c1cc3108523082890c40309d53f9e2a5854711be239c48688c30fd21f140c18003014d2ae688e824c90e344844388ab902563f9c06d9156a24321c455c80db025615e4890819b230615bc0598015233b08140685183a30607e40d38f6ea307066c06d917f01a23ff400e8015035e02cc7b7917b8ab2064a890c871040a04ac55c887101b644848abc56f22f544862bc916f060a036c2a585490a8e448474586d30966237c471890d11fa1fa43ec824b049a07140ac8f6f022200bc0c3842902612ae655c8edb060e00d48a94ab990e204ac55c819b060a15e4102915722ce243c416918301d203541258327233712cc1ae51839dd2459474550f78a961524776912520012ae6438812b060a3cdc0748579040a455c06a890f064e20b41ae84b304962ae487b516da3063a3255cc0e9040a034400e80d50ab215b432a81e103320b9c55c87911579448e00b8196a2430c148b64f8f8ace0be279bc54b0a92448c7744871825615e44388f37033644847c78fe701be15bc0598015033a03441068f60a2433cdc0d99120a333034400a80b29e6f3cdc438812b1fce46462b780df22f715e487b4f3790e204ac2bc917b03ca08348c88f371edd46461829190a32716f431a518d9f7a4626023917d84b645f28bdc871060a448425e812b22db45b48bd51858c3206628bdc57922de152474580df0da603548c988e0a2db15e42a486d311c2239448788eb105a21641ae835f08a20c9c15c840901aa035c06f801f1f7a456618c82f0a24321c409585791f363cde06f856f21ed21c64388eb91f1e06c476d4eb9837a06cc75c48718a9615244388edb060e448a438c54b0a92151c182887103ca083479b8ea9230a1b4a79bc3051e57152c2a4912290e30c144384ec791d62162438c5790a9615248ab890f105a3cac25e835d064e035c02f8871224638d2438c57922ae243c416835d064e035c010801f002a00741af82b30a92151415c91651a9e354476386d311c6239447e88eb10e2216422a84510736102414986750d021a1c34482f91dc2159c35d80330a121c442de85e10b753cae2a5915922423ae2785c85f0f8d04ae2a4857d22e245ec8c48f2b0da6237c48687e90afa04ac78581fd1dfe069c2be81fd1dfe0794872412b836615f447288eb117a45b479b88e711861f148b18e9b0aea183425e885911c623f443888e1121e20040f28545045608bc22a858f025a04ac8c685051dfe3cc40e691978ba218fa8b1c54b22c546268bd820522f607948b891891f1e08347b085490da6237c48687e9033a43962a5854721c9465618c80b8900b23ac4025193921e0c9c416835ca32315248c686d2a31f2434415518d8a96151c8c2513b85f244ec17a5189a2e245ec0f2820d2311462e48788b8a313152c2a485471f3e3dcc36981a1230b237c48687e921c945ee2be917b1e7145b62a3916ca2f73fac2bc917b22ce4614746518791ae24144905185a2e245ec2bc918301b6034406a806900ce0c9c2a585490a8e386c70b911d0da6093412588df11c2238c0ac819b038a243448788fd1ee61fa441687d9022200bc098835d0852061a8c1d1651dd945fe06d915d002a03428bdd1710af245ec8b7917f1d1945b632d916ca303416c319517f9f3e45c48bd8579097a152436988e111ca)) (q (ReplayFast.packedGroup 6 0x31de2bc85491dbe3fbc1838c770f8a1f1c461885f11ce21dc36991af0ad63f9401c86df23aa14dc2d480e51d09466609583a7065e18342bc91bd0ada15e42a48f931dbe0c1c63b87c50f7e230c48788e70f6a1b4c3b491991d0a03942d151998c7a015c8cc85370ba23f928ccc02d0fb3058403d432fa3320cbc1d3812b0afe1f640cd91b10ade03d40598017033607040d38f3f1e0a07f484151b18fb24664095857f2361407e1ca901ea36306f474f48bd917a23ac43947d9874e04ac2bf832f23321f628cac60d0c7d1f662bc87d91d3e15bc07a85a28fb31f648d88f3f0af246528d8c3050a9615242a387710da6239447388eb118622f43e28635014e16f4015803910b23cd23ecc3050a9615242a380fb224a02947268f3f0f7a1f048b2802d0ada183448688fd0ed218f43f487d91d7216f40e491b11e09475e0c991cf803a03428e6c0e9040a092c2d185590caa1e542d451cb8ee21b4a830d06106bd0ba61748568a3330e9c36f9198a36b0cf41f15199874e0cbc07485a8a0df100c8e781789fcf0e542538424865f0e9c095857f0af20cbc7f3906e9d433a840db81a103763ab2750d199038606bc75051999d7a06ac7a2506f833641bc8da91991e1e06ec79f51998ade037c1069198a36b46d40d081bb1ef146d67d281af1e8d41be8378fa503863afa837c1b703763bca7f3c1b31e1e06f48eb8ebe91c30e54212485989ee15ac288432f874e04ac42c91cd0afe0cbc2b791ca865f07942a58549060a3f9c197820d11c10cbe1828549065e1dc436988df11ce243446187e90f8a31dc8728eae865f38b47148ef3065e3de27f3c1e50a923c3c75f8fa5041a1dc47a38fe70da521661d3857910b215bc8d74f2b897a0d7242cd1cd025615fc2a5854910b2238674f91251e7d21668e683a720de0c142bc91b50a921b4c79588e111ca3afc6af8e3b121e23ac25e882d10b20d741af8455064e0acc15c839b01ae3b3400a801f00d21b7c14986af0d021a72837c3050af246d42a585490ee23e947798e93097a02943e288c311ce20c442d86d106ba0d7c33a832705660ae406b8fc7002a007c36f906f0b4147368e683a6a3af15b406f85a2a3371aec38843a7825615ec7f6812b0afe15ec1d38f3ca31f0c64400c25b05ed0e9e400820510020e9c095857b231d235e48288d6a31f15e406d80d101aa0c9c033806922fe15247118e2720060c143b886d311c2243c416833d07c6466c0ba824c874f04ac1d38800a2bf06f40e08eeea2b3043479dc15902650e9e2bd8ef1037a15242bd83051de215e410291671d2200b482787c51186239c36886750f8223f43ec87bd121a1fa442d883122ca152c892900322e61e2c3c6860d0ca21da47138e231e760d741af832705660ae406b8fc5002a007c0348067052641bc1f183a70c7a46e4838c5b30e213cee2bd854b0a8e12cc21784411e7604440c34f3b9eee07248418249021a05640984801825620042bd8fec91e723cc3794b9fa2be2e82400d1d7173e04ac2bf857b0a92151c1829071097a45640f2918f1e761dc40dd86d311c2239448788eb1002216445e84550c6a04b4115518fa2b215ec106918f034206ec7ba518fa2b208340f283050af6152480187710da6237c48687e919bd45662bf857b03663cf42bd857922de12f4182854920063a443b886d311c2239448788eb105a21641ae835f08a20c9c15c840901ae3f1400f9158a2c7007c1485071a3be04aa3fdc8cb0ff5337e2bd90e51eed31de2a580a4865f068425e854b0a8e0c0c8b187c50f7a1efc461890d121e20c43f4880106ba0d7c0c1818504560a6c248811507ea0f14838832e973f04ac2bf857b23b247745cf8f3c97db46e43884b9f8a920c1436988e1121e20b42bd918f23be12f42bc835d064e1f6c7488b9f03ca08347bb81a122e12e7e8b980d50f221e4c66f8bed18ee08740558b9ea3bf15ec7d151dd82560c142a491d90da6239c46187c523b715ec7d191631de14766095857f0af63cf48eb87690256463e2ba83050af61834321863d1f46066c0e684bd1eee04442de857b231e3a44845d08b0ba23fe28c7c57922de1f6c0f2832721ca0d748c787e8a11700f42a281610a6e422a8ebc12b0afe15ec79e857b1de215ec18283410af2152c2a38fa3097a458c3e288c310620d74193917903ca083489e8f76a3ab1514282862719d143de318918b112912ee0ee80b282573fac09584bb21ed1f5e48787d681030794068407f8102000403f51d382b209328e8c6df0ad616828e7c3d909d512ee25d91cd8ada472e2bc91aea3931f0c40282309107241444151c78272471647e87d8a3871e5412651c19206231a8dfc7e9121a21b2456c905115946f60749194a377096c14951b989fa1ae42b451b78d7646ca8dac05f01ca03428d9c6b90e2146be36f85a0897712ec7ff517182c2439411587e9121a1ffa25dc12b097643de3b890008fb7017c06c80d2897712ec09587690aea1f6c0e98eb98c1a190a403c05f00820364048480390be201a3edc57d1e7245c425d87db03ca08347cf8f73097a068487287e9121a20ac3ff835f04560acc0ac81611d1a017c02080d901191f6e0958769097645c42bc916f1d1a18342ba8f9f097a190c31e819b039a16f47b98161022200bc09987d90fb623f4475882f10061ee41ae8231064e) (q (ReplayFast.packedGroup 6 0x21bc3da51f986220a428fbc6e10f3d47d616a8290a3e7184c8cb40a98c2202a28a2c0432289465e2b89196a3e307948f7c60d23db161c86751eb8aaa157c31f51e9866e0f8a8f3c311051d443e2c5910ea3cb05642fc51e38cfe1a1438851e186220cd412d82f1211a158435d8fe701a9477e2c5860d221d476e1338130a0d703cc2ba906aa2e3138c81f515b81f212ea062c05b013613c43da87cb10f601ec03e80c3018a148c0a084970536391a893c039061a19ec3d450958ebe0bda845c09b0f6a1f2c03d80c302b20794123503f80c240fa841c4f10a4601ec2ed81590ba217da83ec0f30aea074c835c315016d211e04c884691cf03b4473503f80c60f8a81ec0f30aea456a723d12f00f60fd481e4cdf8cea1b5a63bc57101e641f25a2c3c510822414413832c96231da4300863c95c3425415f4a73a0ea1b42473c57503a6214e02080b28f8f14d401c87c70b31211e01688468f77217c3dd48478f8e152a3f4c1c921051f1e44a91990141152e29c8598897705cc04bc2e1012b025400a8096884b13dc2b885d100961442095c057225d028e051812b1fd90cbe1e286f3207e20fa095c6db02550a5e16c83e2851f0a5c00c828e815f1ca43c140a98c1e1c42051c579015202bc10280d100ce01a406a812b18ee028c09586d91c46389c88e879f0f1a1e2c1f18e4720d61e0c37c8729202e1aa2051c579040a0344033806922ce1b642a5860d22fe45cc8a8878d1d22388c778802d07c60c14051906b0f8e391c42f8769224d068688f86d4815f31dc0d080a902560cbc8018fa3037612f421284bb015d1efe17183e2897708347bb8211042607947d18e231c4e15e425d91711d2112ee02f80410fb60cec1f182e3011a100c0ee8a7e815f400c3b883051f4612f40dd8e231c4e15e4068801d00d2019c25d86190332195425480af0f7e0f8a25dd0031f461dc40dd857901a2019c034801501aa388c713833d07c61efc05786550ab212ea057c57901a2008406a878b20fe1e4c8f18ab114fe02bc17447bf95fe2b8454f8403044229ca212d0030ee20c147d181bb1c461b642bc85490a8e476c3e287c71186217c47388c10daa18d433a85bd0f7e017c06885ff0d621a9c109821102ee40820d0cb4518ee02a409585791f4610940cd81a123ae3dda212c3051f4612f421281e5041a3ddc58888470aea337c8b887e91d2224340208853016a115418c839f1f892c46212820d1eee07947d1860d0ed2211c2ba908b19be18f474881110fd216f4020890d016a1f5418c8fc500760e7c09c48479f46152c2a3913d1de120c61e2886b108d10961828fa3097a183436c857901aa0344193801500422c4421291db0aea0ba405a44258f8a1f1c461885f106210948934b118af245cc06a84ad01a2019c7118e2700d20f8c36c876923c21e82054cb1101c2036c054812b18ee457c19787bf8a9615242a390031de23a441828771014a00b43e287c70f7e230c42f890f11ce216c46087b50daa18d433a85bd23be0acc1aa82b908aa3f141cd91bb0096170c7fc51df80ae01e48eec1590bfd31de095857b065d1fae48787ea96232d142bd812b0152400c7d181bb097a31dc06c8e91162247728d2c6b9234947765a2857b015204ac71386d923be185c8ee87830df21ca435886a7054e1a728f1c6490be942ae1f180690676035a45cd0ab117147762bd8e270db20d043d08799094647728f0c4012399477e2bd812b1c461b642bc86550ca21e343c591df0f0641fc39485e920bf17fc358905f0d4d477e2bd8e270db20d043d091dd89d610041e591cd8d621abc337869ca24f152447491cc98ef15ec1828fa3037612f43b883410a92151c08591db18ee1f143e38ff91186217c27b804511ce230489386d4968b0cbc095442585660d5a054c0a901c2036c09586d90a961524197857b1d223bc4016830301461f143df88c3121e239c3da8b4505660ae47e284250ed2473636a8b9b8cea1ac2212c5790c1a15ec711820522a210940e48193003a045c06b833b1c8d10962bc860d0af6388c10286550f161e34212825b17363ae486fc2430f412e6e2bc860d0af6388c102865122a2156c17c833b0bd2391a5a2c05700fa01e429b81591ff217442ff40a9a1be04ac197857b1f460c140d9857b1f4612f406c8e910af2422c0548b1183ca08348b88f7681533a447d1857522e61e4c5888b65139202a431c8c750a2214dc7fc4b118c1a19442ba80ab0c7e2e6c5a282210be62c42845c57b0aea183431e86430b7a07347bb81112115437e1a0810b02560cbc2bd8ef11f460c0c25e81b71f2231dc7fc4f9189ee15c402290de98ef15ec778810b0a96152405287c50f8e230c42f88e710b621dc63b84550daa0e6c33a867b1f8a010c16d91ba98ef00e436c85450ed21b1c28485bd0f421e642ff878d02ee13aa197c6db1ffd04ae197812b0afe3cbc63b819b065e0e9c2bc91cd1f22475c7c9819d1ec9475e30c820d23ad3e462bc83a718ee066c8e6832f01be47748ef4f419e823ad475281a31db93d067a0819f03723d8a7a0cf91035a3d028efcedf1fde06e47c951dd874e039406f8c7703360cbc2b6860d0c861da41a08edf1d0a452c8b251d98f6a466648787bea32337bc6f883e298ef0e9c8c89199065e0e9c63b812aa3ab05648dec5bd0bfd46c627b804b0a25) (ReplayFast.packedGroup 6 0x17be2f785ba9e6f0c9c79b822a84ff09fc01453018d12405a97fc8510de54bf63b4863ca3b7476c3d152d183624b4297dc5dd0a4d4be6033806907c54bde20f8198a5a34b4405052f5853a2b8446752f38bce161c30c8650a5e320c445985dd1186180c31852ef83ca1942976c60703d249840c152eb821a04ca974c01f05254b9e0f280c2a5cb01bc1f152e383d2439687280c2a5c3044409952df8bc216ea96ec05b0afe07a40cf92db818640cc05052d98ca24b5e2ed85290d1e1ab28fcc25b23f14b56028807aa5a74afc05052d18f821edc3ec52cf85e60bdc15184a5067d4b3602080ed01654b2e86b9212a59342143e152c78d3614c2962c2ff209d4b0e1308672a57b4af481b52c186620bca95fd0d70a0d4af63e59199209d4aee39883b2a57307f40c952b789660d7a951c53725454ad633a8506a56718742118196a563402435752af84ba1a5c33952ad80460a4294ec2ff05724a7409552ab85aa1ac2954d15523b244ba953c2fb209d4a6e277929aa54b186c38852a389e24a6a950c1a524754a6694c80a0a53f0bfc826929da3b2455294dc1bf0b8623ea94cc7c10f6e01ea2dac5b50c2e1c4294bc20512294a560ac92938b8604ca948d033206d499e0229266a51f1f2c8cc80a4a51b1ccc1d7528b89660932944c4f900d6232a943c4f911954a16068806707c54a0e40987c1014d4a068428138a4ff13bc02b85370f5621dc282527d8b16195293dc5cd0baa1c420b8c607030d05ae0b8816aa4f321dc93bcf0b014149d643c886ca4e717ac0ab5271894a2382937c5bd026549b62e18504a4d7011c18f80b0a4d3156432a526780ca023a932c1110352060a931d031018549863f787cf0185497e36c82b3070949762e88510a4b71cbc2ec52598cee401292bc72f0d1949563618634a4a7007404752518e1a1a32927c86d249b181c420524b8a261444924c5cd0e5e19fc3885247807609e409c86750b7a145a922c0650051490e2f3852aa35b0444303809b24820c9c82487cb0fd6004c90382512359490617982f504a210243d387ed030d48fe8c7908d064e1024824902d030d16461288590a47b47ec283523b8222060a91ccf3b049948de29b8504a46b05cc04a522f808e48ba919c0f3245948c62de8510a45f0c64058507b8ae641ea916c31520d948ae2ed85fca45305cc2ff52278bb617d2912c8a511a9488e07c82e107094886261884b10c5487e34785db0a51487619391fc830b181c0c2521b90a2249a90cc6d3242f1544319521580320bca345c6830d161c42909c5c30a1148463478528a41340bc30392090305483e0df80a4a41b16f4318520ba05e181c0c3920980222102903c607240b04440c352038de6214420751d78bce43fa8b8c4d122e1459e01680a0a2cb0cd41c2514580a2030a89ec30722a9449e1839076a20f014482451018ac20bca86ec58900d6035a86cd19920ed42ce0b985fca0ef00d48275023a09e0004824500785b6024a802c257107d391e00480c2923b0b2c16e83e29227039c1028912922b162403580d092270cd42c580d4921f01443de903120912436102858b22cd241603284f9228923f60168e4691f7026486c48f9813a44f247bc099220d1ea601c87a891eb00d486e48478af6211a2a5c57b0a9523ce183916491df1c6c85948eb8622480a468c4ef224d233e39d90049197161c83b46578b06195a349c73b0d251a5639d86948d231cec348450589de1412284c4ef0a11141e2778506882b0e3420a45dd8e7a1772461c73d20451d2639b87488e8f1cdc3a345df8e7a177a3c4c7390f111e1639c87848a5313c42944413871a104a0c0c09d0301061e04e8186830b02740c2452189e21482293c4f10a4d14962788524830702740c140c78136031a1d1c38b0745030604d80c08187026c061452389e2148a44fc489200d028604c80a0814b026405240a78132029a435c58b23ad2026435880890a321ac428482990d620a2411c86b10451ff643587fc90bf241444f480d920a20323d5c85f0f55217642f885c9033217c40c47f390be1fca3efc85f0fbd1f4e42f87d2911b243c4464845921e2112009c90f0025204648788109163232c45848879196221a12bc8ef04ad22d647788d0910b23bc44248a5922a23ca3d2c9150f49228e48a891290972454425460b923a182a412c91d10491fd648e87f490b7230c42d488b91d6222a336c8fd0cd9222647e88888f4f23f43d3487d91fa21f2420c90d10811e8e48687a28de723ec37948a191f21bca44fc8f50de5223e47b86f28cdb233c336460b916a182a2d8c8a50b61223644f85b09117228c2d84889914216c22a9c88d0aa5211644585529087223c2a948419112154a1e2c845078920fe42183c4901b21041e2480b907e0f1212bc80b04ad202640682568f4b202412b40138f4a004a3d5c7ab00251e9e3d380128f471e8c00950378afe026c81b50fd89ee43f280bc4f7220114ce27c85328a5713e429545bb89f616ea288c4f70a2104761cc811c875f0e4c1d7500b8e82405a34ec7410d391c96392900a8a6313e4298452d89f214b2339c4fd0ce5143e27b850e8a2f13dc28b451589ee1452289c4f70a25407627b901ca407039c19a81f901aa158484652018b7a18fa8ffc0e700d6162482250dd8132069408890dd014d47f6188908ca3f7)))) (q (q (ReplayFast.packedGroup 6 0x529e2b78852a58f01bc96352e580da4b92a52c5730a21528e01a80a121e250ca9cbc1cd272d5286045840502f1527e1068198a3cb176c8f2549d8db2514aa4dc60d0b0e193a28bc0490a2d4e1e9c3807aa933015c29b807aa92f015441e549585aa0a3aa49c2bf292342e43a3548fa3760c92a46c6e30b41522e8cc92a6a9130da417947c980a215f48a287c928bd521e03585890a5952161b282f0a90714ec2cb5481873e29eaa3fc01525d151f62c185a2a8f71b8c35854798afe4ff2a3bc57d0b2d51d618c80b4a8e715c4287547195022a0c2808a8695f32b94575850115f151be2c280d0a8db1c643a3546b8aea075c05c5469956a164c55954678d16012c28b546580a24e0c03e544b822200d4a258186a8af0e541c9945698f31dec3d04c6983aa120a62acc5518f231942148c7098ab3154634843518ad3156217844118a9518e019923d28bd5186270824a905320a446e4149829a0524014545f8a7600cc03d545d8072413aa2dc57d209151660ea877f0c81515e0ea84e10efe1202a2ac8930b31514e8cc88950b3151463438324a89f435c05350bda17a05a2969c03925a5513612d80430525512e3f787c3014d512639983b09f4f0c3c1868fa6a88f02a43bd85d30c81511602880c0923f228c48f50a789160d2414d90a6a887174c0545441a1ce2312a1fc57d0b3150f687a8598a87700f428254398b3200f49f04ec3860e0c041828ec2a6731c6c99c543790922442a1ac03921c61412a19c57b0b3150c6028807ca85f159c2ac80b900320bdaa16c06d0a5d1ea627787a8a6cb0d741d3911126c950ae35382e505060bdaa14d03f0125509e00b801502ad509627c933b119601ac08054238db6166aa10c6bf1081507e0289263a4c61ef2a0ec6d10cea1452a0dc6c1108150660d686070305505e02080ed011d50560df93e5282741743185411a7d614d4a07c89510de49b2412c32d104a206a323c05b0a49190632085590c8d4c7e0ce931ea81b067c18380a4a81715bc2d254098ab60be20a9c1530296023aa03c03927115016047809105464c42a01c5850b4550060eb8321016d4ffe00b80b2a7fb016c29153fb8c3207f432853f9a40e04e421a8634a7ef1dc431a52658c0e49929fac8bd0c694fce42e88c0a7e31fcc46053ef8a0a22f431853eda1e2166a47ec02d00a2441c061912f00f6125c09f8343053623f29f5c53526dd4fa63e287d1209e000406153e78ab6156420d819700460bda9f2c035037e02829f1c0570a454f8687a8504a7bf06b49eec03901414c860b0819d022204cc3ea9031205e4c829edc015003a184c0e68569032e0bac05c50a787de429a9ecc41b032d4f5e38b8744a7ab01dc86142a98052446415483e2a14f0b0c85384c6a7a704fc1108168a7a312643c353cf8a6a165a9e6c4f70ae215a29e5c4ef0a761ea29e4c75521d94f1e24e88e0a78b1c7c3168772a78701ac2c480d2a17b42f43a353c1891e130a9dfc48d09854ef62b59156a77711e487c53b983163f9a9dbc48d276b0fcc3a393b3a17e130a9d8c549112e16629d7c6db0a954eb62be85990fa641229cec0f3016d41663e0919920e641649ce8506a3eb012c12d868923e94eae01b91e1861a413a475c8eb23c14ea69b4854aa74f0c7c05c53a5a44a1a42834c04720d14e8e46b88ad27431a4437685dca73f4dfc148539d80ae1ed443d807b00fa14941fa92f49073207c41c539b81ce081412653998c1a4d9a9cbc6130c7d4e561939036a727159c31f53918e8e42fc260538f805e1f629c6d38b21e24dba9c5c02d271306e40505387a6da165a9c2c17502da0f8a9c1d2630f654e060d686070c6118be2a9905b0c5d4dfe1288012a6fb1e9c3e0519d8b1646729bdc4e926f307f4125537789d2093a9bac4e9070d1f4e3e9889ca6e7224c8189144a6e307a4061536f8cb6165a40cc81911d14db63dd889ca6d7015c968c02d25a14da643e8896a6cf162c328536591361662815d02b209d4d8e878904ea6c3181c422527d840a49f29afc35b018e4d76818882aa6b740c49a25359803a024a89fc675227d4d5e019857f0a6e4514870d0e10a0d4d0e3989342a6ab002c03e504d8a6e00cc82650558ebe238213ad05504e94d3606e934ca6a70acc1c0534d862a4d329a8c7bb00f949d693a8506a69f0844068534d866a02d4069855b003e0bca826d04d0cf648f2991c61726454d2e368910510854d2630b8568a68f00fc33d8508a68b016c2bf80c2a6870a2484d5341842645ba99fc0ab05e54cf62b2918ea62b010498a533b80ca4a1a99cc3ed0e8d4cde06c805f0082023a99ac015250d4cce4398877210a1eec998d331026547ee01e80570a6e47ea3aec6430c7e1cac3ae8710a663002403d532f919222828fdc7d923f649b2996c5bd2657179c2fa526d807a49b257dd32903b92bd65728af50a3a2bea994c58b041a45ba993c6bb24f54c963e988c0a6471aec2b4532180a24b8a98fc02f00a21f643da87b30fd640c4971531d83d2451298dc57323194c663448292a62f01242b9931581de0c5405a5313809215cc92e530780be4c1a3dfc2cf0f7d4c460bb816f07c547a606891e901a54c3e3ef88c0a61b140450e530b80460434149839b026146d619d91b4a613084410983e2a3d312ac8f4530781c64112982c60d0c794c0e3da919922cd) (q (ReplayFast.packedGroup 6 0x13bc2a784f11c0e38542b9901d0cea1b4436c86db1c4257962c085a0a1a30bec04d8d5921a234cc02895e50f8a4552af2c02d05f6205c42d91151b8e0c5c6f995df2bca38a427784251c0d44561c7838b222943466ac82fb07220e3c1c590d11be60c5c6e38037258a555c3e287c11c2a205c8e2806504ee09c433a867b0566381c02291370a2a05642de8136a1a30bec86887c520ed434617d90d12bc7385401a9556abbf0e341c581c32acb1dc4229555780b613c404d8391071e5592aa4c38f0716555a868c2fb2a92205c1c7838b00ca4344703804501260acc16d8dc72aaf00dc138554987220e2c0ac8035037a555a868c06505f6216caef8dab102e4344710857d07220e341c7838b0072413c3e09199238a2254aa48dc704ee09c40de8139089a14041aa8598aa93010caa450d185f6578c6e38043062e37ccaf38e1500ca57a47038039297a1f1442d95df1b5603ec86855df871a0e2c0db95deabd301942c0852d008621649de82830be644daaf3c09b09e2016c01a95e587220e3c9be94bcabc700dc1c7838b209e1f1440b82770cea4ef433d8e06abc3365c9038e28abbf12f422655dd80ae517aaedd40f26dd57662bd85392981500e2b694028b2b43d42ca5051838e4142aebc1fd2bad105e189841706660bc2aebc619038e064a460c8c11e164f92aeac56d2985574e30c92f6aba3160ca6355cf83c629e2ae6d0d7241d572e9888092ab930c1cae3d52721e25532ae2c05f01c24342ae1c6bd108157062c38568ab7f14d482b54a781e2529aadec041062a03bc05855bb8326157c06855b980a2422aadbc7b112221dca8bac4fb22e902060278080ab6b1ec4488510d8cb614ec01985c302c206d488687bb0fbe4cc2ad9c16125c3067497055b180ae4e3aad7c031057253daad6c5810b4956ae8c590ef0c621544368532789ee15a48dc9326a6a70c9c9a955a98cea143aad3c6130392465aad2c161161d568e0228510a4bb15c492e53738afa4dcc9b755a190da21dc83990310f76225c824959f80fa0d2c2cc53978aea4e5a13ac2750a0d56760fe8194a7fb14dc9fe559b8bce17daaccc6e30201565e2be936ea6a34d4443b5595a4c24992a8ac0f12a29486e24a8755081e486c3c355938bd219427a0c7530ee53a867508f40ab231ccc87c558f85424352ac6c3f70e8d562e223826f074556261fc946cab0f0fdc3a45561892a5582852c13f07e242949df5585909242629c8c71b2721560e03b82c2ab031c543a3557f85360afaabec721074555ee38d83a2aaf31cb484d557782960852abac2d3052155ce3a990ecaae315f4a0fd41f22cd55be43090e70f0d55b641a83a2aad71d1cab4c7732acf228c48051e18072478486b9346a04f409c13b53b58e2a4ed2ab2d37d209d558e3bf8642a60700b4028930300f955863aa8786aabf0b6c080555d822204e2aadcec70f85556639990b6aaaf04c496480a6928b2514014555583f207148bd80b3003a15540685405895650120a9c09102a61efaa7ac0f129e9554e156833eaaa31e341038654aa9f4d34449535d818e4d741ae554d83720292aa5c043074a0b5c146554985b6427aaa3c31b28d5548e0eb9522aa8b073405c55438606070c0525541873e2b1a962c037258954fe34d9088a7b3184c9ec553d8f021c423fbc613039e1fdaa9dc4630c8554e618b828eaa6f0ae417f835e822b045409f8182a92f014ca4b553580a601e2a99c06b005154c61d282d9051954be0749402aa5b15bc07a947caa574d741ad552981ea0c6c05b5523808e548aa93c65b0b35549602383230169548e19180b8aa4310248d3551f80ae547629c938ea07306d481c4b1182221f5c3f588550266061c22885bd1621546e20282e4aa331dd438854f780ae14e4a7b551787ba0b92a8ac56f28f953dea7b854aa2ff162c8bf55138b1201ac9e180d7040a042a8bfc20522fd54461ff83aaa487161c921550f81f248d2a86c0650121542e20f82f0aa13156c17b55078812463aa82c31514f1440618a910080b301640f580c2aa07092c028815903ca4e0e9c1807aaa0312cc1175163802a458aa7fc04323f153f61788023032d474e0f291d2a9f70e7c56754f98afa01442cc94f7a6da01f2a7ac041205153ce0cc802305e1418e83180a4a28713748a154f183a20c8405854ef87fa0eaa91fc319247d53b618d94eb83a202c2a74c3172119539e16382590519539616980f9070d538e33a828ea9c34fb49f254df871a124c41854dd853a199aa6dc49b0f11199e3338692a9b307b48a254c988360bd29a6c57f2991440606e8335269a02d400a80192202034a9a6c3350aaa156c90a934c87530a44147825d07521c42a6bc4bd06bd535630381a30305534e02094a4a9a300cc29d8504a6831f6c9a09404a99f00e428254cd8ba251caa65c6670d6e489486a54c990f240c402d93fd0186176c97754c78ada1682a62c25b08360bdaa61c5810b45530602b85248d9f1da436754bf847217f2a5ec307209d52ee054863ca973066c9005153860e454aa5bc56d235d52d6068824d00ce01a488e54b38dbe16a2a58c6f90bb149de3199277118152be07f85a8a95b1c3437c94ad0ad61762a56c70d0df219bc28985d8a95718642f6811b0b754a5e06d929689af135c1688386a827504c05254a9828e230a3c2c74d0f09) (ReplayFast.packedGroup 6 0xe3c3d245b189e616c2445c4f3111522262798888a42700f490948ef871623ba96fc56b2b594b2e1f6957aa587010ca73528381b65552918c48f21f5481e07994f08c8f15fc32351f5862e53128e3c5752801449e18891f4a22b12549e450f58c2a4b7a820c1a9240d29ce5398506a05315d4a914e2988d65562710c0492949145e2b985168d731ae49614df387fe51226e3c72d277535ce05b8d729b2f1664683d0f50a0d31fe07e85a898f707ec3fb480f8b02531a3efc49f067d1bc616d80948ddf03f4821454d835a05c21dec0fd208105c61c8838d02e10ed61c8838f00724df49ee4137808655d205bc3bd1c0e02dc6ac8039026e4f743e091c507220e2c2a64389a3aa04c209bc19b016e35641de8e07007213bc1da8e21101e026c1c8838f071606fc0d881bd034a38a46d58df31b2e15b4309863f0b7a0e2482787bd0f821e8c8e29073009e014409b93471a6605646e380fb0086023a1c4c6130c7e341c1c4830d1b8e531435c841b0eba16dc0cb43bd877a34cc1da8e210ad602dc8e38d58877b02dc6ac8391071600b41de8e2927ca06fc3e091c50a9b04c48ea8138877b02dc6ac854d1b5618341de454d805a06c495390850f86442a1dec0b71ab200b48cb819b03aa37cc2e8842528e6371c33a8309250648c21dac0b71ab20ed41de8e290a9a381c212830d1b8d15363ef8dab016e356401a83b50a9a37742be86f10dde21b444988cb8a0e1b242cc46ef8a9a37743ef8dab09de02dc6ac803501360e441c787a300a21bba3efc0b71ab200d41de8e2901360e441c7910b03621ef43e091c5254e34cc7c88e0709de40a43d146f18a761bbe8ad8d32877b02dc6ac83bd1c0e00e41c8838b27ca170c88a45df80724b2c9f243bd8a9a377440783bd23ea371a1dec3b5016e0c346ac43b5816e356486c83b487771da436b43b5876a0eec703853b0fbd0eee05b8d592bc602dc6ac84f71196179c00a85f524ba449c71443b590f615f440786f1077a0ed41dd86ef18fe1d2447f88d321261a443238e150bbe179c63d54b98cea4aaa918c38f071600dc13b51c79f2201147148511224f0e441c585bd27ca00d488ac1bf238e1f02881d4cf29724f723ecc4ef11f5153636d854d23322254a1f87d91c0e15143efc5350fbe34ca3ecc0b71ab215343e091c50f8a205c18387d91c5202dc6ac8391071600d40df9557026204e470a908b82b216f4acd47d9806a3e442128d33222a371a2a6c0b7224e35622a2c57d09de026c1c8838f00a214ec01985990f56227205bc7d91bba203c1c880b71c4215f42a28001005600bc01e8d331c0e440c836819b01da36ac7c88e2925da365c0e58df329a616f480e8675060a579a2a2c0b71c4215f41c8838d0a8a066ca7a854d1c5207340e98d971b5607a493081808a9b53d42a2819b016e38842be87d9101e026c05d8391071a0e2cacf8e070ae641b42a680491a66042484581c50a9e365c90592308a9b567c2a68e06a4631f549188138ab3f0e441c784ef2bd115361c8838f071615cc83695a301da16f46d581390cb61f548e287a31176153431854f580a234cc814c05b0fbf4cec70a4545816e38842be87d91bba203caf08e070a8a01446998041017202c42ba80ed1c5236ac36d81b52a4e577c3ef889c8a8b02dc710880f2bc2381c277857d0fb2377404d8391071e1e8c3d387b310da224c3e69049064e151469980410172156c2ba91a91c52371c3eec5c3268d151629d959e816f1f646ee880f01360e441c794f50ade34cc028802f0a8a578405b80b91c0e03d402384ef1b56371c3d1816105721ecc03c4545901e53d4699802f00a21f646ee809b07220e341c5819b211613bc2a28e07009241b442c80f50b7a36ac09c932102c21f743ea90851b2e216c81887b90396412403c8df306920d0c22647d9901e026c3ec8e2129ea03dc2b78d33205241b405b80510056381c277908a8fb31f64017803b007a34cc6e38e0701de15cc83447d98fb2013c0288d3301de010482047d9901e026c1c8838f0fb234cc077804120da02d40588e070aea066c2778e292bd31e8c3ea95df87220e2c2e181388fb315f4407809b0fb2066c84584ef0a9a381c024906d01e636ac95387d5238a40c445d931d1b2e0734a528e290b7a196c318508b87220e3c3d187a70faa1fb4aef47d98afa203c04d8391071e578470384ef0a761e8c00987b30fb236ac079908aabc3012488155df871a066c9538dab03a60714af052a787220e2c868c1610261203e04d880f1bba43446998051254e0bec1c8838f071600b482787c50f7a205c42d87a309de381c18883131b8e37cc13b95df0cea533471452a7862a3562868c80f1bba43441888dc6a1a3203c6ee83151ab200dc8688e2905f60e3c1c592a70f8a205c13b86750cf6381c2b89156a54f203c6ee83151ab200dc95350d1901e377418a8d590622371c0df880f1bba0c546ac82fb006e029c3e2885b05f6577c1898df2901f434418c8dc70076203aaf3c771071a0e2c22988e590b63b1c45f88e50c6a154436a480fa1a20c646e382fb063637cc4078d332bce0e341c7838b04ee205476395e90ee238a44738dab097a06cc22655e99026238c40a8ec7071a0e2c36b84530db6066ca538e20abcf19d433d8e070ae6455a407c09b07220e3c0288031222a203c40987a311c6))) (q (ReplayFast.packedGroup 6 0x530418286d30b5a233c3b69224a21319d4b224f37a5125924b298f3727621b6cb3393af22123efab33d6492ca63cdcb334fb59f6a448c7a551e590f24792b34c5db0bf1599e9d886db2cce44347df566780662254437850729a2225c3db889310f215eca7b95dd27c653040af9663918623c44674f378db63cdc2cc92890aea028c0eb96629e6f4a24b249653112a21bca6885bd113a200c44b87b7113644449d886db02c24e3caee804f0b160b247da84bd03663cdc7955665857223bab31c77f1d7159861cf8270aca7592436d963f2ca64ebc88492892001597e2ad91a8a9af1b6c18294d6acbb156c179565b84ba19cab2cc7690c81595eb2294f6acab00cc99994d0a66f015c99b54cb80ae532ab29c033112a21bc2838675112e1edc0b0964500fd59469cb960eac9f1dec31e52fd8b7a4bf2b26c60d24015926b2493b11ce1592e2048450ac931b6cb248599251257c2b24c8952c7e21bc9368e92ac8f19d48955645856644ae02383192255590e35991a8a5fb183497e5641860a1dc490cc1bb243158fe2ba918d039a583a090c1210f4558f6b1e8ed8a99715ec01988951126225c43788790f6e534428394c127c601f4391829d0b5a532a9d8c6db276158f6b1e8ebea3cb4f8c8f295dcac7b3544b1992892c7a225c3db95b11dd958f69d78eecac67062471d52b585b20e94a98828f00564ad2b08c25b062e0e9414a53378a961c0e44b87b7271d062699b8e27266e3544b088de30db61c0c1f081892c6615245398dcaac671b6c2cc889510de415c6e541898082036402f831904b648bc05a85550aae45bc0148189023958466af9337ac223544b1e93370b16010402f84ff26821bf438791192c6636fab1ed6111de158ee23a8292a00f010c8035631a20a1b5a99bd3372c76017c06c804102ee05bc19e9630ac771f6c2b091a8ac731104477563186760f8c18c963094e700fc33d830114e558de85c82c0ac6b0e4c1cb8292ac671a3433d8a2cac63446c05a562f85020ff423a83aaac431acc369528190e60e7c0889280ac233544b08858b2c4158b685c8748ac43010406c805f268224fc88c42d78bd217ea163c2d7058e0f8ab08ced91aa2584436d96210af6566c44a886f20ae3b32b15c33b067a572ab14c8b111855886b08857b0db6566c4498879112a21bc16d8d510af600f4a1d85070b7a19d4356868f244e1482795c3051e55584699d8eecac0f00f428353b1a0ae00fc33d830120e64ec45394e118c9a1e726f6c20d0fed3546b038d510a6634a66948d2d0a6e3842694c53b0a6a34a2299c5890a653546b038d511c4d36ee2de85f49aa31d0c3a0805f0a621c0437a83cf09fe14d46a88dd101b2201c16d868d1b760ec433d830115922adc1cf831b1bd9581eb08960725125882b13c1a3006605840889292a3970c148e551cf8b1608348e78198ac23581c7119610a477067491d56078a7614d4b039625a5123a32b0bc6072c2d581eb03853b0a6a58949448d26ac4b1c3c37e84ff00be4cec6a780d90082201c88c82db1b721a34b11c67b128d588674885371ffd3dbe11888b9917218da42bc0330aea18340b096211ede0674088960f1f7a4d1c18085bd059218f47f68769097a0e7c22a8131238a215ab10d3972c3616f49a38fbc91d3217447444198c32072c19191ab0326106408b961f852e4ab2b0ec00f0271586e2ba9619839a4632b0bc1a30c615806b0087750ef6432c9cb55458aea5512b0ac5371dd15846b0996111de1581612d9604ac27162c9a05611a51214ec29a96071d19583e30685750b16011c12d83192052463405a960f27321954ac985e1203e04748c7856505e2032c014560f8632096c06691a905e21aec9dc42c98aea18340eb863e852f0b2414b560d8a6a582e29d8e8cac13045c0cc56078b1614d494493411dd9581620d831705e1580e8b98e8ea85f170c31853e7a20a1b52891c31b0836072c9f3942f224602e2b00c575039a510aaffc67b06021b42afec4a109d54d0602f80d900824d02afdd4430c7e1e0405454438c86510c3204f45867203542508382851706940d881bf1e8909fe145827ea55b005c95655f987260e5c14a55f782c201fa9a7c067269d57d630381ad0c65196639f8743040a19628f4c06923d114ce3a0874300d614caaf9c0e70672080c06751bfa4da46fc93255f18af63a32af7ce652b9b573493655ed807257ae9b185989f3b49b47ce55e98af63e7aaf3cdad1b624c42af1c159056601faaefc161271e002409855ad8c6618dc2a385010b2d567e1cc8395032d566e29a8598ab1714d4a19557b8d662102abac5bd2825556e053955b089952ee3b494baaab31cc487c52a58c3a4a92aabc1a5014149c617b927105e555560118190aa474fb405054f58bc61c42a78c58b040a0352a73c58b01ad5316398909aa50b07fc94254a58e8605541f154638e821aa2a25c1b125a5512601c85351a0e50ca13ac03f04e94b8e0ce92e2a4ff00cc93f52ed83464bb2905c09d2415482604e9208a04715f481150a5843e42929edc57527b54fae2bd93eaa80314eca3153fd834a512a9dbc715276d449604c9124a54f00bc95353c98afe4ff29ddc71d2b154df638b8746a64300bc9904fa7860e3e9a475c0e711d549ce03692728cdb13d4336488d89e62232404c38f1011095e1c782568f4b) (q (ReplayFast.packedGroup 6 0xc9c067820305c6385c2d64e15a5123854b0680809cd314d47464e15a67601fc01c94bd0f8241cc8e287bd205e1f148828307010214d473493470b7a3e7c040853500fe17fc0ac817702de3852734c0810a6a167404085351f3e017c803816f02ee056403f80810a6a00e4a5e87c5220a1f048e287bd205e0c1c70ac58b0072027c70d8e17236a06c48bc81e5041a3dcc91d81110aa204cc28086d0810301fc70a80812cd239a436c8e7d11a23ec497a830f0d923f2c96995b509c23d743d081ad0efe3f7a97ac0392796413ca1a86750f8216f47bdc7b71e6f17fcaf186b09cd301fc04096691cd23cdc9448f7a9f9308e42ff4f7b861e2344b1e8599112a225c8cc886f0f6e459ca678f7b1f563f24ada81a51ead3cde79b95eca06b211ca24943325ea225cb2494ce9cd34a2470a808100fe59a473b95dd061a0c3c7348e732b6a394c2bd9034abbb00e49b1d36328654bd6436887710f21eecaec812b2bba0fd413592f4acd3020470a807f1cfa3e2c944936b1fb141662bd90588b3b4a247e0408180fe1b6c01c94bd233222542ce8307286a16648a986270ed250cc2de80812512028c800966783aa1902040c07f0db600e4a5e9199112a167418394350b32454c3138769286616f470a809f02164a242bc85472be2028caf490010c82073c7b992d1010223e2b31c6bb05e5595e2cc889510de533c01c91990142225cb24c7b71ef556d60fc9652a9170fec1f14f7b8252577270ac90d267601fc70a8fd929163dec364944b1f153dee2bd88d101321f1cada81b11ef556d6a24867500860b6c356929704b2097434e548b91a200e482787a9233219d444a94330db23ec48a0c2db0d61385603f80390db60c1ca5e87a9286a466433c86770b7a2254a1985990b3a151c8a980a30ed2189c2138e151c32450432081cf1ee617049fe8f410ea656d294bc039289250cc33a889529160a4281ac099034a1f1a70fc0432069045604585fe80ff01fc08a96571c3e3d347488537252e3ffaa75c04729d55466a8c85d8ab77010cae25283ab764a0a08ace1f00fe595c08a96492b763ddab24c11500fe595c70f92831eed045603f965701b6592408a515d9c46389c8da411580fe595c70f82170176457401e8114a2bb457480148a191424102b2bce1f1de159562c5820501ad594e8fa841b28c3071c2b381949c3f01fc70f946101b6592429a853b2b8a4a5c746511fa23e1b5aa30c07f28c2387ab1ec57b1fb15186a3080db1bbe378cb29546181b65924a3093b122ba3f1c18c963cab77005400b80db03f20714add56538b1608148ce934f29e201a419e93851571518636d80db040a4a5ca07859901460744a3056518c0e170c0d48630a9d70c8ca755649802a4672b1ec0db016a1554a769283040a467400f80b50ab2156c32a82f70eca49c2b19c6270a09541e3a1873f0ca54d5618293338ee21b5a7a6c0412b89387e03f84ff1c3e14ec7a651e58f7e05ac04a4f4da51224348484e1f9db2387c2bd8f4c9c3f387cb1950878ee206bc3194e1f8db6387c7a6d2891dd9387e70f85989b7b015c6de4dc182b2225443794d10b7a224c43c8dc09b7b00cc6de807c9c3f224c44a886f29a216f444b87b723c93706b3493e29b7b4f8c29295dd0282598a242c48505ce12026a8c731075d2c4eac883af0e5a1902474c77f0f4116b61678189a94a17f203fcd51031216b4474807f1fb92c46259845090bb141c42bd0750da91ee622a885d10ed01fe03f8fa2822b49b4439905b210a21b481785c30352044430391bf208204cc3188115092607dc33084198ffa233213ad6470a0d01fe74882750b1601fc20c8f4d041a18640b092251f8607349cb86510be62c7c59e821d16251066748807f2c7e106443b87bb244a215a20cd63f251200cc28386750832028c912858b1eea3ff4106861900ae4e3c3d988790a46176c3284419a44a011c19195f91c3e3dd4106841880ff3a4413a807f0f7248947e147b99d2201fc3dc48a18d66541a3dcd0870f7221dc3dd8857a71e015c9448ffc8f73421c088819d02c2011c04e803309de141c33a92891ffa015c9c787b50fae004c098825107360c6414a407fa66601fa13ac03320ae19ec18082b910ee09d43dd935480ff05843dc88770f764e3c03f805705724a247de47b9833a05842ba803320ae14142838dbd1b8216f42e385c10cee4a2416480a310ae3fb402b8305097a4e3c3da87b30f722c4443c8805081a148c11588a1116252a2999c17b2c1d4896019816124da170c0da9332a10f49b484396269d8f3b1c22a48e98b5a3bc23b6c8e908a916b60c48d512c7a16b43b68f378af648923b6c5ad0eda3cdc7c5543da87a415a79bce7d1f62415c43b87bb02c24e3caee804f250e3f623b6c5ad0eda3cdc7c55645a81e1662a65c5db27c53cde73e8f3726de3f7a79bc8970f6e4a2479b5225a5123f623b6cf8b1cfa40a43b68fca9f3b19ec02b816128012b86019889510de141c44b87b7112621e402b94c12bba01f40b3c8cf053a059c5704f37a21a0584aee8fd68edb06cc0b096550b7a59422d6c5ad1e6e4ec47c045adac923cdc94485ad275e3e7a2d6c89510de16b47ce80330ed916b681480a30b591db628386750db6595a2d6c033112a21bc28386770cf25344449887921de1b6c6d78dab1f3e3e4ca6594f727c6) (ReplayFast.packedGroup 6 0x27c271810300723c64028967722aa1ea43e086750f6e01f415986b0acef027c271810321c23c64747d6d51d1d3c663708f1905aa59dcb6ac2fb061e5b3c26f8feca1c31b8404f84e3020643844688e7105aa59dc4688e7105f60c3cb6784df1d094386370832709c6243c87082d50d6219d4a258f0ea1c32344193890f1e393a3e468805109c64b447bf490f807215f4870890f209d138e74784e301ce53c2911c4e90dc2488ab69c8d11b915b461ca839705f106ae0e181ab1ee95b3e16a86e1070d138e19a8e8e8673039ca788339040a541c8ce80690b16138aa49c3f72925138e9c2928509c64e6ab66c3350701217633d885cad97039c47584dd066a0df286bd20f21ae484ab64c1fd23d940ae81586d6ad8f36646cd83e2ad8b0c741bf56c390e6421409d5631ac621f12b60c68d0d595afe1cf8b60ad7b007c00c808e8a63019429856b98d025ae2b5dc7790f0202a438885cb0bc647ac2dd801d0a595ae634b86b8a9ff0b4ca7f524fa49e49b2b5bc1bd1fd94e0e02893829e03069478056b583ca0602b59c30d061e3c4ab58c7b711f919163da87cb11f9118e12d908d05e2156c2318644ac5358a446d56af87260e5423e47b9873e1ee2b56c31107015aae18882f6ad5318349a656a791a23f12b52d15523b24b52b51c73f0f3d5a862be95eaad3f07f40e3841b235540ae01c902aa65b4cb412754f5a5ca4a1a78cc8d11e314cb60a5824aa43b19d42ef4e8fa2b6487474786e1295e3a42747ce8f243a53d4996830d1ce14cb629a8039209e1f048398e711d1a4cb49a35687ad2e1e82a7ace8f243a53964688e709d1f1b8427496870dc2539474794af243a53d47485693837a029aa7ac6e109d231e416a853529ea0bec187837f0f3e1e84357873f095a1dfc1568d1f1d02179cb3dd3850bf953d616a86e10072413c3e090730f3e1e84358873f0eb619d434085090b7a34d474694f50be93a3e37084e92d0e3a3a952d2a50331570e02792869d1f539416a921d0dc259ec07f95c31d1e2e6c2ef55c38a6a34d469c96931d19539690e86e109d2570cb4282fb061e53944748e84a7c34f842cc569589d21b84b43567797361ea2ae1d21d0dc213a4ae182fb29ca4a6c74955c3ad2a0b5490e86e109d259dc37084e92d0e570cb4dd5cd1d1d570e01c809909de15f482787a9286a43ccaf587bd1d261884ae1567781fe59dab4ad21d2d1b456c72656878622539290ed67d2d0e5a3429d9695243a5a6c1868fc4ad3b07948f6569ba43a014437084e9007213fc8aa87c10f6e1e84b4b82b300f205642ff85fd0e565a662d985d8ad2f5a2c39486b0a43b1b8427482d5243a0bec1bf879f0d621abc39f866f055a1a749439693002a007c1c9828ca43b13a48aa87c50f7a4414818921cad2b5a3429d967d1e795a4e37084e90f421e7c3ad82d50d621abc33786870d361c443c185e3063a17f41bf84ad27095a3e4688f1cad1b5a1cb3e86e109d25a34b4796912536400ab47d68d00a200e48aa94350f8216f43db91dd00f55a36b43929b1e7d5a1eb3e86e109d25a1c187968d0a765a3ab46d687061e59f437084e92d1a5a3cb48c05105f600e4870832706fe0acca7c807d0d9248f2b47c8e91fd9438602880390afa4eb488386c921c15a36b43830f0dc213a43d0877f1e5d5a1eb3e96870a763cf40288039209e1f043db87bd20621f1488286e109d231e427f921d0f3e1e84b4582b300f205642ff85fd0c721934124568b8d621abc337868cad13094417c521d8dc20b543d086b10ed219d436a85490d66487488356878072413ca1a96870f821edc01c805123aa01ea82cc03920b15a1e4688f1d2d0b1ea4b41c67525571b84955568186220dfab3dc6e109d259eab3fd19910de440ab3ec6e1295d59ee16a9676acf315742ab85a6acef0c441c350cb8ba6432ab3ac6df0d6159ce2e18e92ace31da431387a1096608c2b37c4cf2cdb1e343cf566b8dbe3cdab24c05f01ca387a8cdc2f9234a466a97dc56d2609457616d912c81030c9c833407f810201fc7ee47a589c2071c124407fa51202047ff807f060e457429b87a90cee00e4a5e87c10f6e582c15b904d0f7a01fc29b94350072015c03d8879013213bc09085c102ba095c3d288af11aa1a4497d515d810245747484fbda6d63ef2b05c5370255578e23882488243048403d515d921a02048ae8fa2a2f313f412e8028a2bb01fc04095e32c1605bc0bb809f0b1645748bc560b807252f43e0907300be401cb058fc4ac7b17a42fe55e380fe00e4a5e87c3100a0794b1e8159036208ac25984bd01023fb403f805f042600e4a5e87c1238a578cb2496698cf63f12b24c67500860b6cb1a9648abc700e4a5e87c120e614242ef85bd2bc6400ab24c2db0086056433a86ad26161d04988825905260a44014839b08ea25ec280813aac7b01fc02f900701023f1401c94bd0f8241ccb05560d9b7e370c3df560ba37a4d1aaf1c77f2bbb38442fa54498c260662a13c5e9284d03861068fe68103020429d853501c251249448e76a8934cec07080810a6a3f62a10d4210c65038636d80e0a8831ca434652f58e92419648d878681c34a240704e158f0e510432f4203874a101a070c07f010214d470a960b007203840b980950566080c9e18327060e4192101c2b302e6038402f8039060e52f43e2911106b6))))) (q (q (q (ReplayFast.packedGroup 6 0x2254a1f48fba1e2501a310d03708f30c9c2ce405d96ce017423c80eb05aa1b8c19a96ac8a8b073c9ec447988f22d9c02e86e30072151405387c120e652e428345458a8a138c31081b12bdd18860d88b670622151402e84e30c4206f4730447988f223ec17d805d0dc62d9c16a837f061e1514271809f04b60bc468b92d30cea1b24366828f08ae431c0f18bc29a2f06c47308e652c0a434a47dc4e300ba15145b382fb061e345c2b686e305aa0dfc27791fd0ace06c496988fb0cea16f414790c70c79345e37182d506fe398412d82f10c42115ca7192d288f3345c69681b116ce0b5402e86e3061e0bec2a292d30cea1b24366828f253611e47414d2d80ba1b8c1938545007206c405087bd2062393481b880f1d19345e27185451ccd188668a8d1703360694727862123ea184c20d86870d021aec0cb811b0e212d9e2a294e495c34a6c0d28fa50fee3d1a465d0090d6116ae1c9948a8a8b01742a28039209e1f043db94350b7a1ea433a966a8a8b01742a285aa8c4315b430982d5051e4ab4a9d81968a8b0b542a282fb0072232c05092d30f8219d43db91c50c41232e0d885448b57017417d88cb0b0a03ac19a85ab003e0bcc2ad85a58dc61692465c6e30a8a2344465805125a1232e968922500ae3c6c4078f168c8b0accb3a454585f63a3c2a280eb0dc60b54b66454589c60c3c74785450c8a232c7c9464580a21b8c46884e30072026427783b5014246646d78645253615e4a638fa491973a3c37184e3253606947d28f4723ea1584a63454585aa1b8c18782fb09c63c2494d8f0d0a4e4b4c33a86c90d9a0a3c23ccba508f233ba293c25b082e35846b1819b034a3bd4b02841b0c260cc40cb8017022e54c41f14463a09e466444a87bd206215f4b528211a28a0884a3b405d919601741088d2b1a5a138c73185450072162c4688e6d05aa34cc23190dd01aa035c745804f00d2019c57087a9286a413c1cd86750b7a1f143de916310b621e418e837506e63fb40db8b6707c60ffc354868f0bf2176c2934b678f1a12c4b0184092ac9118e699821100ba15142718e631196234473682d50072084c1068e5b033e029c3e090730a0e141433a85bd062247f412d82f1051e159c35d88e108c2118cb4d4ae1803e005401c828d05260c7433a8fed0a0e06dca2748cb80ba08442a282fb061a0c3c7368fed05aa232a108c21116ce370c16a8039209e1f048e287b715c21ea2310c28f073618826e1c8d100ba3f125b3c21111a201742a28b6705aa0b3416f83351b8643747de4dc39b8636fc9844b678a8a01745b350358cea512a699c3350a892d9e1878fed05f6232e19a859c8c1321e43de459d8dc2243a108c05d09c63e8a070c33521b901762a280e1042216744658039209e466444a87bd10f21ea433b86790cea50d4468809909de57c47388e8d1a6e34ccaf5936f05aa1b842c586bd1d26210430686a90b5e1a3c29085250bb6017432888c3041a22ac72f860911491676070859c9197167401c95f122161f048cc9073112a232a2cec4e31ccd0846944854481c3038446880390682413c82c82110b3a2d9c7e04ae18cea2b822cec21100720384827834120b2138c7cf421181c208442ce8b67a79619d45b34f198dc21ac25b3c2d50072413c3e091c50f6e2b860d895df0736479a310c1b12bbd167601c80e1209e15141a0905911a21672108c54501c223442718f81066a437418891fd04b60bc478c86bb27723e4c0de8b6681c315141a082fb061e18840708211066a2b848fe825b1fd61584178960508123dcc88581b125a204443de804f205e5ad406b4211861e0cd427183411f263e7cb0290591e8e06948b340e18c42151481a833521ba0bec10891fd04b61aec07082f084230cd486e806b05aa54fc29982fb04b60bc420b839522161f0483992b504220f8a81ac5450c420c3c17d84e3066a3e4c78cd0dd03ca096cb0282f11e8e102408881a50302436c8b346218a8a0cd446883410c423a3c7e08ae191a215ec02b8ae120b240d4a4191670d920894a004e8f91a22b062718f808c430c3c46886211f6d243e26f837e8c43151486e853305f65b4c37084df0422084c804837e8a8b151448784e3013e040c87088d11cda0b54310490f8a8a027c271810321c23c6474796a7007201448aa87c10f6e01f415986218dc25ab22a2d0e1013e138c08180390a8a2344310890f0f52413cb5086750f7a1b6443c8e7105aa0e1456086a90d1e191c7464ac18f5219d401c96a10db2234473882d528c613942698d3529e9243e468834100720bec73882d507020df436c943f112a21bc28386750cf21b3414790c715822aac14d90c3161518867268545868200e404c84ef11a25a3c2be8051121e15149e596a522aa50d4b5090f3218a0fd43de8f0b0d7a0a6c15f90311122208406186211192088432f4545ad1e15f446890e1013e138c081803905f6519416a83810db250fc2a28893112e5b5481887b71b5e23f2a32c30f05f615f446884e300721b84b48838109be0acc7be930328ca5b5410e9476adab15f444a8893112e466481887b722ce451410c92d4ad1f438404f84e302060d0401c96d5209e416479c96d5279619d4b4782d50dc2518c1c284e509a635d4a7a56d585f65b5417d96b30dc2137c1c156d585aa59de3708380a1c3438474890e10dc2) (q (ReplayFast.packedGroup 6 0x196ca0885c3297237a25a1c3970726384c701803d0a6a141c82b867505c20a4c6e24b1780764dd2537c041248a03bc6c98d8d27d6362444cd06d20f60c840ee47ef9ab60034b798d988aa715d498a400d94de356c1e883d502f608540f4857d013606740888b430cb6181c97694d5001a1fbc81788990aa622dc58b9526968707a42be8b4320624c749a28d2f1c26471e0209244968706740f4817b0f6621b45a18d2f01de01049228a751c260774190906d1a86380cadf8dc4968701440b0932128be16f47108e029637462c2be809b0cb6068c3039527108a2c5e35f8632961b15f40f491452062224c3e5918b00a2026c32d81a30c0e4bb4a93863300221afc4224a6f87a20f540bd82151ab615d48e381e9161a41a498a83c707aa0e4c0bc8a6f02c2347c68c831516852c360ce81e9078e0e5c1ea839501de05e4586831f008e52145704b0d81de0e541c98b0d015637d45a18d1902c22c6c58b843116312d0e1cf830b17b12c361c98b43161a058468f839f1a31471e1cb83950726471c0eb832108fa0da417856f58c32567a9add35b0f7953ee1ca839903ca07a48c28d88a6d70e541cc91851b254d4e38786fd0726098c1cf830b0cf61a3462e53198ee253ea6d3c39707264c626bdc13f16892d9e016857d0f7a1f048cc90310f6e22545b34d4385a64d4a286cddf26d614348808d428a1b135c68a850d2dae367a286d10109ae34546a1850d009e01ac6d085390af635eca5191670d571b643de87c110f21edc292953b225d14366a184f709ae34541e3839707aa0e6401481791af6459c3de87c110f21edc9438da10af614e442395d927c604ac36c868f0bb60acc28686aa9af7066c0df81a51b4e5b7c6bd536b9bbe5bdc9b540e181c240e29b5d28926d65bd429c8e16a53305640cd9298a6d7385cb7a936b1ab51f9e3f38d210a7237ea3f3c53b0fcd5be6b6b87e700b95bde8808ddeadeb135c69a5245872e0e6427c9244ade70734b6f51cf8c32473ab78c05f27d95bbe0f29184addb01949f656eb8e423d02b74c3b7081d5b9e0bd81daadcb0c6455856e382224bb2b70c6190396567ab6fc6132b3d5b760eb85752ac55b6e041802899670e541c9842f088232cab6cc78d20bd5b5e29d805cada719d42de8514a97306eca5c5473a0125a5a367c5710ba24c143679472911f221444756cf8e621c42070c1e501c15b360da8ee49f7b0cd41898fbca4df043493756cb866a083486e56c18a6a0172b5ac22900f1484690886aead670b5457056ad8b7a38821ded00907792c4e1ff8b12ad53083432a56a7841a035a983d3070f810cde19b9078a6cf18641069366ad37046c87a56918cb65382b47c6890d615a1637088e8acef1a3c15986a88d9f19d436752158a1e14542ad92148bf71a1433f8017015218f43ba90f50e21143628685faacd71e2c3885603802e43d2af8c6e10f4157be98290f50ef1577e2048198aacb14e49b5555d861a4d8aa9fc53726d554f630c820d032529c6556951114e154ee34782b30d5d542e18690d6a9fb106c0f154e58dc22e6aa71c3f7057d52e63b886369f7b184c0e78fbca9171cb41d9546586225b2aa31c67511ed513e02295c4a897440477653ed89ee011488c53d9938a09b44e853cf807606cc9e5c39f02614dd61cf8276a04f06f41cf9027014d4d3e2b091fc9a7f162c9a74d3d9a7e34f41f1535380862b82983d0730a114ad6a8880949ec706947b148fb91f64faa956c00f04ed1de63bc953c8e031d0437a87012d8148e618982f2a44b18348a651e7a7da413a8dfc19903c146ce0de81a51ca9440e028938ea1e718647369287041e4b92870c619032d3c262b68f090f7a21b488142d1aab20a32162c2d1058a0f8a869c3332a15391e0f48e4729a9433e00f8416a18b49b443990850b8646fc08881e52471416612887a2a0770e6caae50358af64f3a6b0c6751ac13ef620d94fc9efb1b8c63f4f0d88360662407c6e3101d1e0630981d5083631a40cb87790f02008c08d91b305ed3c262c196a89deb0dc41b382f29d1f00e482787c120e6141c3de88792062038ca1a4e8ba06221e40714e6d8b02433a732c25f05f1398e16a93749cc347aca634e4f843a08949c14d17a062345a5b3d43f0db250c49a9910695830144a18857d287e4124159903a91e30c9c159837e877b41e41c340e38c8e51e49a290370542435447894a880bb038cb42830f01c60ef402e84e329fe19d496981b11f25038e07187a90cea358c02e40e380ba0b8417d8ac101c60cd4b3b4ac189c60ef4187805d05c213fc5b38fed01fa1b8c5604b67861a0c3c7be8b672d65370e36c8384877b01741de87a90cea358a293c31d0a4d358e1708f189ac31b643584d3389be0e1a570c393072e0a32377c58b041a0342293c4df2d9d0ef602e83bd09af162c98343bd85f601742938ae105a6010c07e86e30dde0ef41c384d7051a018c03084cb07260f8c696c7410d5d2b8602e852701fa13fc37182e115835a5c57386cb15d1149e5608ae10a4d23a626f88e895c3017481a94fe8a4f2b0417d852709c63e8c01c805d29fe19d4283886d20624b4c16984e30afa2b842ce81e51a2f0c9c063452785f6017427194ff253619d4786852725a52b065608d17061a3f145b3c1b116cd345e1868f1c95830c345604b678072028496991990d92) (ReplayFast.packedGroup 6 0x3240058705238e20ac54f82630d1a0d042c6807f07a20f1c154831b09d629bc550c535276129be1ca83931bd219ec25e8cb7198629bc56f4a9f8682163403f8ba11b9120ae00583410b1a01fc38291c71b420aa429a8319276236723f7c57b28211c16382831b0fdd1c1638287ef80160d0459582a88e0b002c064882b15861c141a083d1078e13ac1e982e505f62e7454f839507262a8455184290fdd2e766f28db5161f14ec9d8470586820f441e384eb07a60b9438786fd0726345468c8d1f097a1c143468ade9587002c2c680c910560d040848b0f015601fc5614b8b887e3062587c00b06821634595810895870f541e3817907a60d041728d9f1b6e348415c8ac302c2380c58796f3033a3622595c3c707a6002c1a0882b05ca03242c683d500fe367c6db8d2106020ae40bc8161165520ae0238b9d22322e2c18c882a9717002c1a083d1078e2e2c27580c91796367c6f284bd060a5b925e5c00b0682163403f8ba186320aa25cec39526792e2e023826301920e5c1c98399084e2e2c01484f90fce27cc4778a329717011c191839510562d9e05a8a758ab6463a415c00b068216341cb8395105503262c6800b068229d40644b4f8a724cda592c6db29ed2b0e0da95a494eb09dc18d8a7500be0aa61e983d1072e0e5419f82f08193002c6d6834107a20f1c27582770ae616341e98397072a03243598df51586471c02f833f05e20bec36d83a7164a225487782a90da12c96a9393131c552b0e00584bd068216341e983c714ea0bec18c82e50fde2a9669a8a9f8572372254acd27057236e253ac277072e0e54836882b85e2032c08440c9801636b41a083d1078e13ac13b804f0b1a0e5c1ca918f05ee0be417d832710561b6c06491c700be0e9c6b490492062224ca938f911bdd03266da800b009e0d042c683d3078e347c17282b9006203241ad94f7105e37a43db806b00f235a410f857d26bd20ae1cb839505f20c9c17b82fb231e09dc027834107a60f1c25e8a7505ca1fbc5498d190db63cac41591112062226c9d78db900d6516c6b24a93857234d253ac27706820f4c1e8805f067d03261e883c709d60e541cc8c09154a3094055810901922d3c0c88bcf02fa3612537c43301562e723f7c3950726302484080ab15491c16552826d158514362a88634855319d48ab400b9bbe14340058dac84ef13dc02491188017002c6ba400d863e011cb59400b8afa003415481e9033e002c13b87ef0e0a442a3f7c2fb072e0e546a1837100ca1fbc17893ed064e36dc063903327b91fbe17d8397072a00dc05087bd1a2e0bc21b8c30d1b7109de2be800d055207a400582fb07a20f540bd8215013e163428c805b25ba5b04001802b006e4bb413b8d431b6e3e446e2427787a60f54081807114dd002e1e883d5055205ec10a800d033e07a42be80a50f7a40c481780c3268a391c00481830c021c14005805d04ee47b46fd4277adda3e44709400b801a0aa40cf80a50e0a15f40f487bd2062030c000804f00164d143e188050f8241cc9f4881707a20f540bd8215013e1fbc02287ef00861c3c37e868d04ee02245498a7515320dc40ec8a9b08f61b1c54f42778e1e1bf43f780430d1a0e4c13b8a9515322c9454842778e1e1bf43f780430d1a0e4c13b8bdd17b22f2c592c26d16cd09de3f7808700860dd45928b6704ee38225b3d2871b7109de33d9347025a09da592c22d0b262c923f7c39707321fbc537837506de024c0ac822d0b26267c0144a6f926244623f7c98d22311c1615481e9001a067c3de857d2062030c02793452ae24a1c69342a9801a1fbc154805b09e218c66cc857d01360e541cc96f5033602943de87c3233240c482d889501860794318819914de4daa154c7ef0a32003417d87ff05f60c341548d431b910aa61e983d1078e0e5c38283d5072a0e6403896f91a323484178804b09ee0aa23ffc09f0afa1634039802d0a72040cb6a8b670b2e393c8b347ef9b321fbc006857d2dea066c88587bd20621ffc69395c3171529be300865b2842549a3ffc39507325bbcab847efa676385a318c39507325122056c2e1243a3c62006c70f0dfa00346ad87ef0c6202b40778041248a2b3c3ff804f00b64fb488c8db90d1a588c6fd47ff80824914818857d072a0e6406181e50ffe46146c647ff8afa40c406181e5159e1ffc537889510de35f4adf93171b112b3e18f8d428fff0e541cc81990ab24c52056c00d1ab61fbc3ff86310afa0e5c1cc8acf03962e84027805b00a2349c68f84f90052012402380ad1a424d4c68c4ba1a0622e2e1cb83950732030c82481e5064e2d0e7c78198959f00346ad87ef0ffe18c4818857d072e0e54688805120920c9c0ee832105e11ffeb7a8d931a221ffc8868d888fff364c38586fd072a0e4c83d95e106420dcc3c18d850ee206ec5ca8b8b08522e82318c7ef1ab600343d987d50ffe22dc56786312dea3662318c19b0c62364c69781cb00a237bc9c78161005e14ec7018e2122d216f46e2839f027518c66cc865b03360e541cc81cb168638842de86310c6e18040cc81e5045a08bc65981611a3d2d0e32d8b4329f640e46904b438cb644342e194b91a3d2b3e449886d0fde356c006870b0dfa03bc020924514de5bd40cd81cb0f064c5c5a1865b116e1ffc2be839326ea53ec6f2822d0ee252e40968acea6eb))) (q (ReplayFast.packedGroup 6 0xf5c1e482e495571dc455557198afa391cacb47d3a68a1f4c81a5717909240e2b44c6b32d115b2630c96c8ae2b15aca3e538780ae4e1ab89c5830b415c3e01e80a10fb25c3c96940f181e25be2b88c30d260d5c3e74587bcae1b15649a4570b85f2008c0cc5709812a02440319310a69313dc9a4924a8c3b09e403b81308c37187430d91e2a50306bc01f926d0b864a02b83c1e524c95c16a1b90eca12f0a6c1a19096aaf30ff4abc53a985464ea2b81c39307fa0f8a264c4932131131626483b709895c06211919aadff157c2b08766a4cf42fc99c4c11891612246084ecf8db63f2a761cec31f4e3b3a298c065008a499c04885f30d4214c2b7ec5732df70364429504b80620ae482556eb886a5baa9edc02127b5570606f95c0954f03b455346cf83a21b3a6d3c04b1b4d40e624a9038adf315b4a3e56ab84b65aaa32cc58b0cb156061fb95809b47002c6d151ad835246b2062c57f01894d962c69364a483027492051db8076476a998c02f26610ea6b1a83a8a617005c985475d8ace1d72b7bc58329195bd62c191ae83f307e40738914adcb13a43d056df8b6a17f29f6d3ed05f15b568f18f18ad6b49ec2ff56b3a2ce1ef43e088790f6e420ab4ac0f7296559367a984d71df5504ea0987c50b7a4414a0e4e8f8a6a3a3ab20c0390a6a4d8ab1dc0651c3d588e07681730de1391e44a8e47112557c601882b900f9432624b83f50536057486455db83a64632ae0c0dd00fd569632d802f02c24e1aabac68922554db62cc936d25a9555e3b4953389d257c2a95c327235153eeb6b807e964b0ae459253878af614e49c354e7a2ae011433a85110daa16f428654d58ada54baa52c581296d5216022808ea87f03eca5950c5807a4312929c01724a5200618b8800a84306fc8315411ac760a42a06c017003a02429f7c67b21ad4fb624f84ab04994fa6255833ea75312aca52530780724c1c05353a7861a0c1c7d45279807249e42844ec59da20c04762538daa564122950c31b2bc1436e01a92a121b6555a856c1b1215a442a9bac1c525994dae880807e824300bc090535f80fe041299ec1e323554cde30c84f92b81391e3f590311c8d1bbe02f86eea5d300e427780990c0e21043de9022a56307f43f45245a50e005492e521d8cb61b6ca938895231643bcb205217835a459a555cb5b01562aaa8eec05f29cd47560f49344a30b02943e287c3220a416c886d2170da93b76076907a829b052c0a680d09d4b3b740d48ea4a1b3010c9748092a0731d542075033869e1302811c1ad01411ffe25492b088c700b429c87ff05f6118a2dcc5390af64e320a8c5b902a204726cfc047274d367618a939c8b4f16142d34d7d801638026b4d3a92bb116d69c282070b6a47b223ec00b09c635f46b48d9f1a4200b46ce87cb2332413c8b3830f033611f46f24d9d9ad2002c2718d9f1a4215f46ce91069b4316f480b4d9fad2a002a6bec00b09c635a46b54d658016138c6b28d7c9b3b0c9c1cb839506220bc26becdc91c1235a602582d51b4d35966b286d91aea0c3401b904f0f86416c00584e31c1213a46b494571c5603248ad8d991a6a1e8430381ad2d4a1da48ea86349ad30c3401b904f0f824714005870b0dfa37d46b487a10f0615c465b8d99037a0e7c088964d027135a63d0819b1bea002c38586fd0f0618e465b8d99073e04448ee81309acb0c3401b96a11ae901ae03585890a5d350e3f581829a2f15f488340c98c320e541cc80c89a2b0ae48334cc3872e0e6427c9532996f0724b6f4cb3a86a2f762de92288bef05cc2fb4bcfa2b6002a5e5c4d700fd11f61ca839309ba0c7423e4b9da92e2182367c39507260c843674b2b8ab247b256fc0c303ca41241938397072a179c87f82f8954f15cc0e28852953f1accb684a958af614e482787bd0f8221e43db8a938a4601ec2ed890582b217f2367c4dd08f903260fe8198818f0cfcb68400b80160d042c680c700fe2a4c0058a9f060e032486c88948193032400583410b1a042c54f83070db6031c03f86cf09f201ac9e19119064e00ac82787c522220d6c552804b1c111b3e064800b0682163408586cf153e0c1c36d80c7072a2cac4828da11b72473c21286891b1a384c80b819f0cb6181caba49058d9e002c36d857b275e166c68c8d150cb6109469746cf80161b6c54f80c701920d042c692c50f8a46648828895120a2b7c08593c316562a542bd93af0b36345432d8d2f0c1a1b3c2c586b327992a5648280c70192002c1a0858d15be042c9e183c704c60f4c1728a9f258a1f043db87c5222200dc18386db1b422a54693835f0b16034c553804f2d692cae00583410b1a031c03f87e7286637ea56fc00b068216340638ac380fe2a4a482c00b06821634063807f120a2a4eb788e08920b002c54f86db064e2a4c833463180961a2414a40c78192356c6ba80c7064e002c36d83072da236b4359855b0ace2414827940d0002001c31849058afa02641cc87c52332441444a86d10da650fca9387691c56190c31e819b0ba238243e3853b0cf6385c69a89051b91031e6d6800b06820aa417d86db153e35d42be8ac32046031c3e29199222222541ae82230b352b0e3e587d1206246648888893014a0d74113859a953f03246ad4a6f92021d1a415d0190d5d1c1632d803d2bb6170c2a393ee81930324704870f0dfa) (q (ReplayFast.packedGroup 6 0xa6c5bd8b7f0d9a2d7a13ec3ff02f201cc1d787132a22011c1319269017202cc13e8083232625cc4c3897105361d141fb963699f716ac25080012b2233ec2ad8567032a06641208dc721f2005c39895110c7a078c976d26922554afe01182f8a4d30a04a5080b4a42f1d14905c91b2ac133ee8e4800122725442679ccf30c5218ac67b4cf399e618b467d4b6781161ab20c8c1910b561284719800107fe54440bc804316ce020c0cd8b132a2246ac9018aa9107602e413e80291f1f15742b1865496cf54441ff81790086066c58991ab240602cc41d4191833616ac25091c9000209145b38191032a008c7c74b6783362c4ca88883b1503011c5b342eb83362a041754c43988618b462452038aaa49a22d5c3ff0b5547261ff849f0b5716ac37a83aea3270ffc0149511008605e2554c3ff155138e611d8e3895df0ffc5774f63a34e531212cc25905213a962ab85630c7d20ee41d8ea5037e3d8a752c83b1d49438614d9492a1730a6ca7183f70e32524274ec69d0d593a6e3708e9a971f2da45c78439175d3a6e87c87310dea0e4c35884d3201138e62508af09c671cfc25185aa96db127c3a082ad0b552c1e532827e95e3438410a4aef848205e2571d0fd02f12afe0f1944903b120ee0de81a710752aa61d786fb02392a6e5de8b9108722db2000c0012a212a5e316862b147121760dd830b0ee22172540c62d0c562baa09bd4e30e2a42e43a2400187fe127400084eb04b60c4409b48a9861e1dc45b8464b861e1dc48c242b180d251ba000c241048a0ffcac883af0e6248bc8c982810002405c15845af85d62a143138a8285d72a34579862915fd0ac61208b130aee0ffc1d787312ce90006122823b093a0ffc1d786f50b561bdc8c982e704820c4414382eb05020bec91793c70e621bec8638b132b220e6c1c99467000259d415887990d8618644a585690c9616ba361cfd30c171b6c7fc42b1848a08ec120825b09661e54158806f0c150ac6158869b0c171b643054623805e5a92305c40902b21ab434782af012217d42ed86190caa064c2bc860b0d86188c7e946c39dc638cc6b48ee08c47188c73f8035037a556a311c02d22aa1f143de87c1222221e48e2835f00ea14a47f081bd2615182e5728ae915c6189c7fd4001ab220ffc1d786f70dea1bec1c99467093a0914120919305ce0bac14082fb245e4f1c2d587310e26431c589839b02e6091411d824102f6085c20484b302b2472415780cf29661a6c30c8193004a15a42bc80010d6116be5778aa915362bdc583814707ee22a2000c68f0db217d457c85db000215443618039222e188c3a8865f118e2314481860b0e8a16bc57846c39c723a6c5408abf152e189474e4001a40600043618e9b15d22afc54b8ae30c4e3a7605e8e9c9d37424402885371d351b0e82786c3233222549058fed2d6e556a905c53b2b363a32901ce390072413c36187bd10f214a4746853b1ffd38e671c90910a76585271cce391dbd4726844801d22c138e67788599112a225c42a87b7089e1dc4a2f8e388d8713bc04c8039209e57ac3e287bd0f523fb442d88410d86113a8c9c49d07fe0ebc37a87310726587c11d824107fe0ebc37b9161278d3e365b58b710c4e2da209bc3ff075e05e439881369f070a8c06693e89e131014a50808b2a2d222630688889ce74d343d94df783c62a126f5c7bf2e112e8eb80842300464a9258dc58323a12a4e2b796f49113179c8f6820709e91fce04d90311082030c30092ee8b6b160ca5b454f8c1a3c222a6c033257e455229fd38b0372472227ad2c72cf500462be81e925da030c00887cb2062224c58d44f38082036405a4007a7ca1f043db87bd10f2001c01684f31fd615ec29c8057152513ce0169199112a1f0c82d87c10f6e06b43038519250e179c02785fd0bea05642de807b0c6a163c27940078cb6001c27a8e8522b63e4a003ce85060e1b6c8cc88950f86416c3e291050f7a196c2c681ad0c0e4cec1d380070b3218d436b85bd0cea14042ff90fd02e63e3227ad199112a1f0c82d87bd0cb606b43038e731f064cec0b98ba30bfe464c003c4f3000e189c32d81ad0c0e0274818902f2a1e21042a688470f8e1ad436280a50f8247143b5876f035a181c6fb8f931d0a3f94aab944f02e63f2c79785fd206e4d142ed8111006a04e40998497065207bc44483eb065d13ce00386270cb606b4303809d09e61ef44208df51fd63e4c6fc86c50d864a1c2f39243260e01bc2fe85f50d2e3f942ea85b489e706b4303809d014a02849ee92170d8a1b2c00188910b321fcc29f9419030e21fc42484c8800f06b427780070a9e13c427a84f301421ef48179209241615340f284932a0e37ac94385e723da161c00a90ff0ab23f946fa93489bd71dac3b78deb2405543e36d865b1f96555c7c95059a0b20be2a13c2812af14e4e24c874712361e225b3c31916cd4ab633d9710a303170ca0a5171873e00ec862d2ad02711346151833e85bb1a2ca3387110e660a52165c1a92189093630685e7250e47b4a4d806d216106260b9950f05ba0b2c126820703110936a87817301f2541c126917109a2023ca13891c89571e34255865484f3156c9c94273806201e2002c279000a09ca886d18b21de443242ed05710ba21cc2a8918090bb00fc42e571d8dee1c1c34649238f0e1b744768922ae37) (ReplayFast.packedGroup 6 0x1cc57194a1153a0004234846b08ae11b421386ad0d622db41bd879504b20a1c0f38cf315ba1b34135827b0e2e4bbc585427b9a0218a467c41e785820ec413d8cf5199a341438f81e684f71c5413d8c2d0e8a19f6ab38f4084f71c541fb87471202228c13d8a8319350ec667b8d03189632bc38c827a85831b341608cf1189a32c467c83430a023f42160c717058230c462887452e2e23fa160c71704d60fdc97787471952329c280867c850f0ec414386cd16b609ac16043b196ae2eec5de8b7b0e2a09ee14d83432185096635887950d5a1d04234846b08ae11b4213839315b6133cae5825907621c4c5b1827b155e31bc6498c950ea62a0c24a891e955f1c5c3a2890111461c5c5578c87150631aa557c8ff10921c5c5578c8118e2325c2809115033a3e5a557c90111462a0c9e2874d18e509ee6478c8518da3234606871f0c5a1d4c1fb956a83232a74000846908d6115c236842704f609140c894a1155d2b5e0df81b11f2d2abe3588795169206fc0d88fa48997042c5e5810683232abc13d824507fe2b8c12283ff02f2021c00094a102b20e6c183830d099644b401a8fa90b86064256ac0350321132e1c984ca955f09ec1228a9d00020ffca508179010e027c358837b15de44b457444cb89960dec55140cf8942127c067491d861a4fba45ac4690726132c45a83b10dea2474b8446ed8a6e017213dc00108d211ac22b846d084e09ec56d8aae84f70004235846d04f61bb245ac2d307bd1bb60008a9d15aa0c3418383ff0dda137c58946eda02e2b8c26e8fae8cfb241c48088b5114e19f437685c895ab0004235845708da109ca388ad50d9a2c045768ad70e2a1d4c54189171222240c42496e928d92c4e1838fd0858f0b1c1ef4abb87fe10541d84aaf956e2af455d8aaf0e3a245c4818744961732b43148ca8960701cc0bc4aff89c20002579c57d26d92bbe186912d1f5d2bae235846d04f52b6e7c68aeb15b6322a575c62d0c56320a56ecaeb15ba18ac3138b5295d73114624862916b52ba618383011d952b766218b5495b718a46434aaf957a2abc55d87151e812a8e55186b095ab2bcc581850115d12b4e020946a954740843534a9d800211ac23686411be611ac2368457153a190c2ad8800953b159c400491f923e1e1a547c1070106035a2d7c151023a16dc2fa441585b60f7e8b18e1e85d70f7c8f4427b85d616ba0c8c1bf27ca4b2409d40018002064420a82a304f6544220ad0c7082929f64a58937069624ca20ac3ff1d3606441eb84eb048a000453e8a8f15ba0ffc74d819107ae13ac122800115b610541ff8e9b03220f5c275824500022a745514aa98e9a126c70a4a9d87fe3a6c0c883d709d609140008ad51d360ffc0c883d709d6085c316872324d12a46464865e951f29f41ff8e9b03220f5c275841504760914547862d0e3e10ec3a98a83122e2444481884908222a4474d83ff03220f5c275823b048a2a72208c49308212a46934946d076e43b40be8a90951f0ffc74d819107ae13ac1228aff082a29f474d83ff03220f5c2758245042e0ebc3898629124a2c2a53ec3ff1d3606441eb84eb048a564457983ff1d3606441eb84eb2b220914575841507fe3a6c0c883d709d608ec00095910c5629f45fb8cc9092605f421d875321da214448c83af0e262a0a53ec4150c560ffc74d819107ae13ac11d80012b221c5453e8245151d2a6e24d90fa951f18ac38a958d1202228c5698a8388763d0253ecbd31852124c0be843b0ea65c147a0441587fe3a6c0c883d709d60904122959115060ffc74d819107ae13ac1208415048a2a143b48b13042e189c54589258e8a1c8e8e0865e882b3a6c0c8800107fe0f5c2758245048256445468793082a29f22d5c97b00511056541871915150646863819084fb480cb8940cf80be033a0f3d71712223d020c8d591000238cc0c88cfb04fa2bbc1ff8a9b2686079c5c88bbf17522eec589921683cf56440c88cfb04fa2bbc0f382878e2e1c8c5d641e7ab22000474d8e330b56121c250819119f609f45778a9b23920ffc9a18b6916de2aa454781e705020c920f3d59103ce564420a898717262f14ab089250b1a0c94545825b050e5b6c08544158e8a485c47f8b7f1729079e5e38bb1172e2f245a38b5d0e6e1d141fb8627071a1d4c14d88ff1212212441e88c90cbe079c20a4a8f800238cc0c88cfb04fa2bbc1228a7d94fa2a2c90b8a8e96df2e9c5da8bb717721c8c8c9874496d32de45ba8b8116f61c8c90b8b7c953733ec13e8aef032247247198e9b00022a6c5b49591171e1c8c5b886cd16c72dcc5b1921716dd2dc65ca8bc9242e2f125b4d5911d862dc45b48b7316c61d4cb8b8911204a2daa761d1a71d852a6e67d827d15de06448e48e3300022a6c1ff8f631722486c5df4b4996e22da45b98b6316de2d2438f971711fe563254dccfb04fa2bbc0c891c900020ffc7b18a9a96271c6438f8bc49237246c3a24aef8482076213ec27d0aea2c4c12090f915de1cc4a88804325d94f1e1fb9096a5df0d0c8704b13962609f2934c3f728d9464e47f8b7fa1ce43ea13dc27b05020bc25afcfed1cfe14e47f049259242249448188c90e8a19743138bac94eb482c9eb427d99f60e4c2d583db223a0774554819123920004a888a7504f90b061608bbb178a1b345b742c18e8a0fdc483881f0582)))) (q (q (ReplayFast.packedGroup 6 0x14641e983d50c622f3c038463189ee4462040c30b18a901ae36f86e100d6020417d87551b6618c46e6807f055118c604082fb072e0e4c318475580d61b846e9800b01020bec186830b1a923f2c0e884e12d5d01ae3aa806b0dc2020417d8301060a351c6da82a90dbe01fc6df8db700160744af04755860e0202035c081060e1d54370808105f60e5c1ea83950726214415986a50d460a540158047009634246a682a905ee01fc035855b1a9e015c29b8aa50a0a49b42de8d55280654bca5085fe954b4d4468448518dc2020417d839707260a346d380471a9a0aa436f807e8eab020417d804305b62b8238dc71b061a0c3c6da471b9a8e0c2c6a5447f862611fa369c32705f102063708080890311f45678d5a88270744a9443598be61442040c6df0102388a063d07723b2582a040c6d901021a8c3528359018e0f4c1e382e50566104c02383192bf1104e209806b0902342469d8d4d005e14eca7c4481806a41dc3e087b71c1234d46ba853b2861104e56b84812c82385a063c3d301020f1c35186a506b20b9480b804b0a2615542ac855b2236031c20980cb2da112066848d4f005e53da209c00b040a194432a85f32385031e1e983d1018d0d6616d8dc907a60f441ac8e092de2455c19f855b2da10d666ef83d307a20e5c1ca807f067e4ec417c85350ac244cc70b40818db2377c711808115860f4c1e88397072a0cfc2098d5b006a413c3e2910505f21acc2ad86d10cea0d648ab8dc92bfe3822209c00b01da48d21acc0432c6902067118ddf01021b641ac8d35057237246ba8da70afa382429d95ed1742356a1accddf01022a9403f87548103377c36c870b0dfa0e4c711800b042e0d6404084270826098c240832503a61e0c57586d315da1dc43ca8237073e308c60e8aa917991b4e5758aef187112061ca8393180e3014214843515de3022209c4270336002c38586fd07a60f446e48da71c1201fc19f84131ab6074c02387831c562aac5704413953e02943e2910522221b4c571835e8103002c2098df5038e0744a2b83270102066c38783d307a20f1c1ea8d5b1c565b1c47b860721b619d40f296d10ace47b474e44139bea104c005821707a60f44a2b81d109c2120419f807f0e361d566d38e088e373714a108d4689030e541c98c131806304460783e708f6130c60b88650e4220dc1d144139bea419c00581d11ab502060058397072a1acc6fa81d110020be46ad80811b910d6636c8397072a104c1ac86b31bea200417c82f71b920c9c18d90671ab5104e1ca8393160242045778413086a10ec5a54413872a0e4c60c844916990d661ca839309020d646128c19169a1e543cb8c33185e30c4615874d0e364ce4315956886b3120436c875510a22be45a98491092612541ac882d21de1fac3698413186e1e5462744138ea64ce448088a308264994b754af98f2e2be25a9c4810eaa21445a9909918712d4e3ca903921323142428c84d10a2240c48c9339186e1e5c5ac8c4d2dd618ac62347558726306c5a587950f2e308c60f8c21183a1d5424a87150c56103ca1b87728903002c10b83950726120460c8489183e0fcc5a4c4c3168f2194589c9030e911206005821707ce120424484c310ca2184481884921ce4ce45a3879116252d1e84c8c4c890312cc005821707a60f441e383d5072a0e4c6038b4d168e30c42408b53169246425a9c4b3072a002c10b8b47072a0e4c2408c2f11de098c75c857506492d261ca862b18552d1e1f38791186630bc93393c0962755846274b0ba78243a4ab04b01872a0e4c580842d17152c061ca8393169610a45a64aff8c561dca57ccc370f221c6c90b8c3a95df0e541c987950f2e31446188c21189a482c99c4aed872a0e4c60d843518492bae1ca839323062b8e1ca8393085e110460c4add83a241ea56dc57d27192b5e6908d4d1c0237ec29c802d26c529ce29a8a7295771f1455791050b7a596436b4ab78a7600cc028857d0d9216649d68af329f2224c14d83f52062425c061881b150f125c09f883c899f14ec579445780a25002000c00107fe2bfc0bc40838ab61aec925400182e6133c1ff8001150e020c55b84df08d2115c14286891c3e469c1c98b6d0d5e1b7c08384cb1c1a46d2267c3ff0002133c23584570726007402f903f1c72541a55bc08307fe4284000846908d6010405c855b08ae2002557c03921c6142254ec01d1c3d2a6627d84f70aae190c2ec4a8787fe4284041491f89ee1a3245ad58107ee43023b1c7190e891c7e01e92130b865b0a236cbab1766189c5e1428b95ae5b3475b427b851609ec756819d1d790ec63b19052858f3a9c0d48ee4850f1d04356408380020ffc163800108d2020c143873315750b1e27081788583011c0584287810637cc00083ff048a52840bc8087225906460da8f428107064454e800108d211ac1ff808315fe05e457181e7050e3b941d882c1000211ac234808307fe2bfc0bc81e7153a06441438ae31dca3af457c8a99043a2a1a160c46d000211ac234808307fe2bfc0bc81e7153a06441438d57072612841608ed7058e2ba2236caff153a0004235846901060ffc0bc8191050e2b8c55b81e71dca0ec633d84151d950b06000846b08ae0ffc45a84d7002e38e2143c08315d6000213dc1b5215d09660d48ea283cf0104058408387fe09140bc8083010e) (q (ReplayFast.packedGroup 6 0x397c07d96f881ff06c40d28f4716ba03fc0ff94d51e0907fe07f8b5d083a06c40d28f47037a066c7808fed1b22363c30780e709ba138c8a1824b265a3da40ba919703fe157c175460f9b22363c03f860e81ff10740d280ff1eed183e3858f6881ff06940de8f65033606945ae856d01fe366c6cc8579a88657ec2e5877881ff2d740d285790c1e10945c881a516ba183c34084251eda066c0d28b5d0c1e15e407f856d16e6596c3478b970c1a59fa5cbc87b0c8e3dca5b9c2790b7a0c1ca1a457983362d742b685810a5657940358b972d72183a07fc19b034a00d40d88f4716ba183c212847f0af22e842b68b7301fe51f25b9cf550a6e3d5a2bcc56d174215e45b98f5c974315b42c0852b2d722e5eb5d944296e703fc26e9503228515e62bc857f0b4603fc7ab460f96ba066c5b991970ba2183c3088e6100d62e565c78b938e8617d25b9c19b037a06940d88f4716ba3d445b98f6d034a3d4456181a50f8a1f0440b90731eba0bfc15c867b268e04bc0024b7381fe2dcc26e824b03ca57542718ac326b63d9a5c8cf6d0a6e3dca295c7430e8214aa5b9c4e31ebd107620e8b5d834a06fc7bc441d834a00d40de819b083a2e4c5c88f5f0a762d74b6b8efb16e63d4a5c9cb911ebe5b5c36d8f52972336146c3870ba32e183c3088b8e883b06c40d28f470e1610725c7d1e3299919ce2b8860f0c22478c28785d70ce510760d881a51e8e107429d85391b12362c4448f668ce7157c2b380a90d2e19cc00f852e96e70c1cb50441d883a1634039809f034a00d40d88f47171e04140cd8b73060e36046bf8f551df215f4adc886f156e141a5b9c58d00e6027c5c78105209e46645b98f04971f163403f8f6c883b06c40d28f47068211fc189877f09ba31a420e805d1ed9107629d85391b163d9cb3385d30b961074388869724852e2e31396ea970342543884b7f8222181c2e1926d10da21cc817908520b64fe25bec57b0a724dba453c1cb06425782375c29b0696538a2e4c8a711461bac2e44b7b85360d2415f4b7989164ed25bac24d250e161c9ed4ac1a0e6225c43b87bb10da40c45604b738afa56e25b8c5bd2b512dbe032809296db0c047e54b698a724a725b1d1d304e52d762c694fa968701442be80330a76568220fc41f06662d0a5adc3ef206510463a9841096b3100415182e496af43dca114b558c2e1e2cb7f865485b302d416d8108852b0a5416c928c96a7350c3e54b4d8a6a4d344364b4b85e60bd4130841d24f52c06021915c95f31aec20e880095e71cb41d74aef806648f4a184aed863213ca575d64900fd2b8e08094b295bf0a0c353489981de226256bd4f9275a166457982b50576224c81880c3092e35ea561c30d22a90e06a0280d080cf034c03383811e8a0b12555c7152ad5086e10d93be951f2a3c085485187e6089c9d9946c902b1c8422083a28fcb08a426147559e12098c477471b88ce41520c6c5b7031a0472375c6eb0ee51b3e06e90688c3b0b84a8645159d8e20520b5c16b00c601848f2416b811e0244167816a890315f474f447f801a001c704436f8a6e530207bc0f7281500361b7800d00d60e5c1ca95092e250dbe6ef80070e1e1bf41b783110d190dbe6ef847f06de59d4006447f801a01ac2d4400d9c46377c00584e31ab6002c0038ddf001a1b3c18a8dc926a637d223ec0071c12377c0358c7f1bbe135c711800b090203242718dc91b32356c02091c70d9e40f470b8df51c5614d494040079bbe0204003446d8b7a43f2040c08109ae11b48ad8f91072a0e640058da31ade387401a93890f7a40c499d8e0f25ba4d14b778d8e88db01ac63f400790a2377c00387551c450dc61ca83990c32527a003cac30192377c56180811c46001c1e983d1078e0f540d296c6800f377c1b8800708da377c0408d6506e2001c23e8d2f0a72384a23ecddf0102027c23e8d65155602843de83710e361f048e290310f8a205c10b809908fe34346888d191a3e349c278805b268a04441cf87a303de04c412994cd0fca19d4002447f8a7237a46dc8d8d299a04441cf86750c390dc60408d6506e2145429c847f1c261c2e2e8857103aa465228ad4571a5d11fe1b8846da48a38aa1b8c4dd072a0e4c1b8876908fd0dc6040847d155602843e1905b0f8a44146b283d307a20f1c1ea8d350a725b1c04086072bea18d42c985bd08da4cac1b8446d8dae19d428a8015250e385a003c08108fa2aac0408d6507a60f441e383d52d8e181c385861f0dfa1e0c05087c320b601ac1ca83932aae49dc31a8593000e16f42368b09197a333c214824319c92b3e8de86349587002c7114aab805a00dc68c463189d24592040c6310102354c428c56b00d65c4a040d101010209dc2b983d307aa4c54038408180920e5c1ca8393238e330c4288315245a411c1788d2b1ade368c1b4836522fa36fc0408aa91b1d020638586fd072a0e4cb7996e10f0602047f64aa9ad5a4c82428c06b0e161bf41c980f30d9e31dc00692df0f0638747f693191b7d18c600592330c62002c6a791ff0c62353cb768d091a7615f43188d4f00a221443e58ade90a318c46a78851248a3552428c7eb0fae0f1c1e883d507a6214469e86311a9e4a1c2f38015005e04440d4926503ca47b42ac85110b7a2a9679d85fc90a3032400546318c6201246ad46318c621d56489800a8c63) (ReplayFast.packedGroup 6 0x155c00d86df06da346405a89350aca13dc0138b5d00fe4b3a68cc36d0042157449e8d1901a60b9c4a78d0517d934be3a98489085e103a5f6c94d12760fcc3a38489085e2fb268cc93d06da1a943518361129e25244a689471a0a0fcc3a388ff11a6212468c958f126d34661518367067e12944a88d191275349e33d8fce9a3f0fcc263886512061d1c38a871714b5347627b84f91f5a3eac29a8fa89a3310bc81c436d86da0a0449e894f1272098cb1c894c8b4b296c50e8a592c7227e21b6c6a5129e251c366893486c316941a084fd09ee253c68c894b05aa253438a8745121621a468886cb0d1a24d4398836d06c224e449e893707ce11045e34d119a22252a68cc565004e3bd2689c3bf1a1a43ec4a84d118d8e251a686c4fd09f20a6c14e8937203225222d2c94f0dc21e8426f8027004a006c01089451266252c4a685570aba169449f85932b0224244648fed0ee21972682c4fd09ee1c4c38e87150d1a2962681c2630d193406220842f13dd33ee244842f098133e64d58441135d33de75e87711d69248e24c892288c7085c2314cb7807632da3e3c0990f8d33d6019949895d7135c5754b7b87de2dea1d8c73f076133ce01c850699e31a04957443b8d1246c2208c43b082133962b69194999f0d947c14ccd801a3732256c47d1a390d9e1b384ac8fff1cfc3ff40c5805a0312664c535252d16b617185ac88c702ec2314cb78612409a3c0ccb70f01330e16d960c876b13bc1da475d8ab61d7265ecd2d23991f1e2bd87c68e0b06d43824cb1805e4342657d6f32c0132b603f810899531594013826f86e60bca135c26b137226ac13789a6868726cc4f289cd068627d2647cc8f14710d0e1f48342994f158c2ae82018402564a64dc02700360084012897f0486251264bc61f0bb13256520850114b5290e51b8a5d0a02290a4f4c9e90a022792649c99b0a02265a647c5011499323627b84fb19171ccc2ec496393ee04bc51c4129825227d40938962990f28f409789fc990b00940cd8563032e284c52a817d134512b625684d094bf147452f4c8388f6009c6274c818e621a32628c02700361ca46284c7f8aae006c63f4b5da74e3b1241dc83b125d0b1e5ae82c698ff02e412180b498ef1cac2ec4c7389fa13e4805426ba7b209a413589f898e3006c010909e88bb117423882f698df127417c4c6d8e7e1d6c8ba481587ce2052635c9d714d2110c51142338ac6009411991be98d31cbc4a04381803600842ae80cd0701310e62189990452264a62ac2a70d3931463968292989f119c17b4c4d8e660eca625c9f1086a2812624d30d143110e621c842b085e276221cc9c908722892622c42b08522712621c221043e286a218c431138e111c5094431886210d44ec4c3b8aae006c05a846f01652dce32d8b72987324f44a7844112712d0e0198b430a0a141c2be93af1126225c43c87b71b7930ce9a2829b150e206c15f4c31801e09c2617c5352e1d30b623290cc880f4e142034c2b82e6505a046c2b302b202325bfc1a7007a2dfa614c57f25b5309601c830324c6413a611c979140a10ec5124c2180ae14dc019926d10da21dc81888790f7640dc9a2864700fa01ec24b813f053a05945a24c1f9d5606a477745d78c1a13dc2eb85cf172d30763c6865298370f2c1d792c29183230431a4c19a7ea484a2ddc015002e178c2dd855f0a591b9e3738786982f388480e85bd0cea447c31a425996ba096476b4aff8e2a1d3457f4237894208dc2754c1387e64df485f8bc69823127c1b48c0c981f0d5415f83bf098d303612291209813096c18b954a980f1d7c3c14c058c32162cb544c038942127c06a4839827e123441e43438e4209a41d1883906852fde23590b696b30d8c5ac4bedab0a23fa5d9cbb32dd52f4e1f987488e3718e483f44a78316129c38d447788ee509a5e7c28129dd09061209120979b10041b684ea9793085cb734bc7891613025e2c3fb08d213aa5e1d121084e23ba5dfc3f3098e42fc9be4bbd853a0b0a1a1c3432afd2eeea2980a497734be406b4129825e04a44ad417d82fa08747a3419184f657040c88f97033a3daa5dac73b05422a1a5d9c91712064ce25d8c13f29bd2eb647f933897571b6c7594ba9a1d657f25d3ccd719de10bc6634ba1806e0c248274b97a6462fb25c8c3e3058a4224155828c96e715f4723859a96030a0c8464859808a21623bcc71b05f11c2e3a185fc8c1f157c2ac85a2849b4a2412645a781d2169a20ec03929790bae102824883ff13843d040ff8afa479a07dc19b036206947a380ff01f62d740ff91b31cb61dfc1758035083a394c6898d110db60c1ca5e96410f82190472c90730b7a174c2e593471ca22be4b5c8710883b1dfc27182eb9cae1744b3341ff96ba03ec0d881a51e8e06f40cd81ff05d63fb20ffc1ff036206948ad8f4683ff06c40d28f47037a07fc307841c85d71dfc270817305d617f2307c0350db60c1ca5e96410f8241cc0b985ff0b7a14249a386750c1e3d845808f4a8c1f01948038f50883b2d740d881a51e8e06f40cd81731f2217f47af877f09c20bae70890cc848f52f4878942283ff06947ae40fb81fe06c40d28f47037e027c0cd81ff1076397407d8d951b2605cc04a8247049e16a415984b309ba136425086d91eb640fc04780431e9e0bfc83092c483ff03fc0d881a51e8e))) (q (ReplayFast.packedGroup 6 0x25341f989b926fa280c4a849b994ba26e451d92691407123c832496385ce279a4aec13708ee117423d832504c61c8c3c8883b12ba1d7c9dc8f8e92bb085c4b183f312ba27e45068a5d08524f0485492ca92c727fc5358a1107ce10a4585495d87e6085c9be88ff1216439c434896313de23b41198a09025a25724b1c489098610a4ab08a02926b24d41a9894a927f3f2c49a842b127520ee22e813703c61594641477d826e1cb449c4723846e24f222ec45d0ac613dc497872300d63334acf894b2cf21b6c07d8c1e8e47009c012801b004225143918237127a24bc213813718da25444a6848f10a20f6c4a047238efa04da22ec1370ac6009441d959f256624bc22e89390dba1cac09789408dbb158c27e84fb0aba2bc222ec1370ac613f427d855d0e5a2bc2120c90b0e9108de09b90c7004e009400d8021026e08dc4a0872b04820f6c4a2861f1272085c39186dc87b713dc27d85d8848304dc11b89410e5624fc4978aff0aae006c0598565004e117427e84fb12c60f6c38883c704810f6e1e783db09d52bfe2ab801b127e02cc11b81370ac613f427d855d068213a426f847f128224bc395896315e3453438849638ac600943af8775032e3a824a7c951127224ec90586dc92931cac636493f826e08dc4a088ed8e561aa236ed33912991aa627b84fb0c72176224cc96312fd08de11b813709fa13ec3cb8793129625444a683f70e324e4c90b893712760e543af82e7126a112c38887290d92251a225c5630aba453211bc5bd026e24cc200844b129659e44a687190e8a23fc48388d321ce23b424c89470e5204dc0138025003600844a2879309fa13dc27d893f0b26389c71186dd1ff217d42ff91350e220d047c7814f00fe1d7c250823b046e2bc224ccd4f129204dc3c9895121aa0efc3c4444b8f2e04da1b0c4a102962bc2120c3d109d5054e1fb829d217504de0a98933026e09044a78499126e0d8449e834f126a0b9c4a6871517d90d864a6894f0e2a054c49983f70e8e23fc873824106c2009c00d8021004a1e544a88945153624c4ab0893b05ce24d4354844b084e111c497823707f624e2354c74d0e2a0fdc3a38901114642d48128aff12722504714892e89330d2449e879512a2253424c83f70e2a464c3a3436d8a6e360209bc94f02a624cc120802700360084012894d07ee1d2447f89011216439c45188691a2604dc4a2836d0f2a254454d89310d52558449d46a9929e09043ca895106c21aa47e58aff1a311aa6131815309ee109c1d58c691af65c749dc43ab87f60eaa1b6c027004a006c010894504c6054c499894d07ee253c1b0893d0f3a406c4988cfb12761aa461c844306da24d2354cfcb098a2f1c1138937125e0b9c230893504d224e21b6c55700361d9422f93b901660c92120c2410f4109661448c808483090412c84691ade253a12cc2410d520fec12c83ab075e0db41318713126e43844a646a984820fec12c824102a613f427c8933129e1e644a68d0d203204dc354826329890db60a9893284b3054c499894f0482054c1b683fb12960d4449a846926863442120c241129e34f40a9836d0ac60094499894b129a24e4ac68351120224d44518259187613842378459125e065c49d827b0c3e5baa12cc24104b229f64a586db2cf23fb212cc24102a624cc4a58351126a29f449c894f086a0b9c49d424186c2253c4a689391a7a36244968259084e35ec61c84350482127449d42599b0a25344a78153126624e41349581121621a449a83f706c213f427c8fcb0d5e09643cd893d20322f1c49b42598ac6155c0128c3b08de116449781972ac609626c4c1531266253cac088ff21ce344c9ea893e9b0f01fc7934d8582a624cc4a7894d12724ce447f90e71a2604da6c0c5351cf135fe2328a0c9af7253c49c8449125d33e667c89c09aab296c4fc8441143931a6499893904da251a1b6c93312960d5449e415386da253c0a98c69129e0db46b74d3b93aa111c4fe4d05938a23bc4eb4c69850634420a9c94f18d2155c00d8d3b16b234140a98d550169054e1b6894f06c2054c6bd4d3b82a6253c1b683611a7635ee1928d6e9a77253c63483610aae006c01080b505ce34140478bed093e34ea6a9c489244234ba0a9c94f06da13f427b81530dfa1a3468841539af631a45ac8c3b09c2127c2b1855709fa13dc00d8021004a35fc346872f0dea054c31e8f0d03b6354a6bfc94f06da34426bdcd7b129e34145f64d7b98d20db44a782e71adf252c3658934990313f427b8c809acb13f427d83932d9d355e4e484411389312e6808c4a97db2fb449e4d55927a0b9c5f64d5384f624ba634c36d0f320db44a796790e7e0084013801b004a24dc4a58945129a1c546a789490f161d1447f890911a62324ac7894718d2164c49f4c6989fa13ec711865d0e22189c6344d4f89fa13e462a4d4baa4a07726a4c5630aba07f432a4d4787f21d1a6a1c3f907e2288a69ec7210e2a27fa69dc557003602cc61d82409a33116c4974b5d85461f7a53aca231a5e28421b6c36d14ea1e544a84a7586da253c53a849d0d4a1a8c1b0874d16ba13444a48947126e563c8c393d096bb0db4200806b0042157406980d12752158c2ae87950c9d29d61b686a50f2a25445ae8a6914b629d45094b5d8d4a0db43ca89510e9a25344a3893b092a41949eb436d86c2) (q (ReplayFast.packedGroup 6 0x28cc1f98791146a11cc354874911fe242c42488690e5a08e44ca93bf084e1104ac889f28473104450b8393085a28cc3c88a3508e60fcc3a488ff1092052c09b82390dd51cb609b8217044626540a586eba94226c41a783491396278c1738d2f140d1aa65198a35142e0fcc5158a290c4e51b448488c90d52088caee89948d53197c51544738bfe285c3c88a3509fa13ec2398441085e27cc5038733213911ce5158a33142e1e4451a871512c2351c4858869120e207c11483f3026e13f427d93b716f2130c4ca89e30912281c667909d05ce1cbc41d442d942e28ac51b848f14661e741f9842d08e625841148b4888e728ac51b85630aba11cc514849f8be6193a239c3f3091e009c00d8021004a51b442888ff121616ac43493c1044626542539717140d10b603585630aba11cc24f842d1b8e27cc2148a5d140d10b621385630aae009c00d8021004a16ac31f843f085a27cc503872d180d127e21380270036008401288ed2b2216ac21f89f288e713f4013801b09f6008401285ff0e561c2c388875f140e10b435485aa872710443cf839308221e821c9c3930822285c5158a3114660fccb51855d0aae168427e8027003613ec010802518da44d4394872d145a27cc99c8901121620d44348725139611cc50382e713c60d34609901b087e265425385aa88e74ce448588690852227c7f693b111dd0e4e2088a17146228cc27e84f709f20e4c1ca86fd001a27cc503834d0852278c80c88ef04c61a34353441188221e4c20887970f0a104409b8557004e006c010855d004a1684238847307260f1c1e889f3181a13ac4b08243125911ce2088a37146228cc375847313c60d2c1a389b11396353c23b8a2f13e60a8499c88ff11a6439c34886e927a111ce20887850aba155c2d084710e72100424f4471826e155c00d847308e2138445ac0b909951ce6208855d0aae16843c2813709fa006c27d802111691bae2088a370aba155c2d08785026e13f400d84fb00421bac39c88b59a5a44d403f8c11093e024c27381088e73100427e84fb093e378c89a449f893e28cc09b8c1109d6258411e83f90e92265447f90e729b51bae2088a370aba155c2d087390f0a13f427b84fb13c6378c6ee913500fe3c9c37582b31a9e1a9c33a872915de1a3416d8e7c8dd728cc518813709ee13e44d88cbd2d2e0a6c1fb83cb07ae098c2758c0d0dd608f44b0881b150e26523c2c785026d104609b84110f0b0da449844118f0a15742ab87950b4210444f184f909fa406445a82a30d5d22d603f87de882328d43c28a330e2a1e542518137116a30344b08d4711fe212420884eb0802246e48d86ae882304dc2b1802700360084012823d048626542d581930822407c503491b89fa13e41e5869c916b28d43c287951462128c27088b512c224bc36589ca916b246c51a878514661e54518855d0aae16842518a2b0ac613e40ac85f3029e249c514863d000226c431389f306960a6c7eb8fdb178609b445a80572801246e51a878514661e54518855d0aae168409b84fd09f2246c517901913c617f4122892713620d2c14d88b500e632b4498cca9026d246e3c287950aba155c2d0891b124e17f2497c027003600840128bc508de27cc496c1270b55249e09b837701160914656491b8d1e1e143ca86ae8f0b28d451b8a330e2a246c3c2483b946626c451689cb278e278c63986ac8efb0fcc38a874711fe439c9184743947e1b76519850114b11176141868c846f0fcc214939084670e4c3968710826f08dc49e8233026e1df431c894109fa13ec3bd877508ba24e41f386dd085224ec1ca84a70e2224c43a1894322d6253236ec13704661dd43bd877f09ee1b723bec233026e158c2ab84f7125e18fc395877f0eea117449c843f0dbb1b746f2806b14fa003222ec13704661dd43bd877f09fa13ec1c98711079e2bca119c1370036155c11980b30ac6157422e8791129e08cc22e81370aae006c05980b50f22254411b893d08f625343968dc70d521e0c49689410e96280cac4445d804e009400d8021128a08dc09b967908ba24e41c9872d18da1e7a22ec237127a252c22e81370036155c05a80b308f6249c21486db1fd908ce1198027004a006c0108945046e0d0409b845d12720e4c3968c6d23ed117611b893d129a0fcc09b9339121621a480d889f126224ec253892f044e10fc2624233846e24f4119967908ba04dc49a847b0efa3f2c7f686db12951df622e8935046620ec10b877d124e04dc23d893b0ebe129c0578931128e12345df894c924f24ec4a582e7069a24da3bec4290efa08cc09b845d126a11ec3c1875b129604dc22e893508f60c9413184291076085c4a889392ac2371c23b8921124e24b4499881d10d20fc46074935846e08ccb51813709fa13dc27d8935199a44d44c6872d180e24fa4c6c2331076085c22e893509f608dcb51813709fa13dc66691351f9631143cf8c6d0e522bfc58589d1131a12345df4b0b887a27f436489f8931b271c253898c95ff27fc21e89d695e323b499c87470e3227d24a7c94f14bb129c32a4a15942a10ac4ed49b9891e122450a423388ba08cc09b89b9004e159462749b988ba20ec09b87911a920782391c4fd123d08ce09b883b08ba11ec3918729180e08cc4aec6a90bfd1c8e09b845d08f60c94391879112ba31443c1874b0d52) (ReplayFast.packedGroup 6 0xdd450984890986085c1138223045226244d1896d1c22292c28e84111402121e3c58d6488230d0409b92cb04c63c244e0834f057227642a080ab0b1a132a1bac79106821cfc09b84fd09f61d9484e8d650e5e2804520812f025a26244b6823f0eaa27041a7834913b20b9c4f642c38f220d0439f81370aca109c1618a130eca3594500843d087e27644c482e7015627b4192834916022702161c42908720964500426b847201ac3c88a6914aa0fcc3a4890b10d2240441a88ff0e7e13f427d8a5b0a0229041358a0105031cccb35426b87e61e441a0872513b209ac965826d13820a04261848b091227b41738a12850304dc10b82290eaa25b2135c8d30852284c17389ed06922704351958f14c5050e0358239028628944a485ab1891050e50d823914461cdc0a981370ed21c541358a1d0a024f5c50c88ff12022424485883511461eb40a18a0505861b3439984871392109c61184c521f208d44af8bcf1326350c9e98bb1056e26ba0a1ca1d0a02286427e84fb0eca4274254873313e20fb49dd89c905ce0a044f089f1143a140c2808427089223844bc818b1326125c09b89c912f202ac4f883ed07161cdc1a086d90036523c15986a306be287c41682a1176a1f5c4188143026509ae50d87150ed20d0439f813709fa13ec3a28901106a228c2088765213a359439789f1143204bc4bc826b084e111c38b89c884d70d0409b92cb04c60c044e484652019054e03582390ac6155c27e84fb09f209ac50d8a2306ea1a7c50f85ab144a1c543a28901106a228c208909d0e5e286431e86270d4a1b844d78fd70a6e054a38bc0ab28a110465128715140a104424382590871121e3a990251e82286430f8c8c882327c450284fd09ee312c5c592cb1432098c92b437584d6286c11c8a2300d604dc27e84fb143a140438b8a19129228949eb89011212228c3d684110e661e1484e8a050d9a27241ba872d084e308cac882352c5e257c4c989af00ee350c9e94411943601ac2808a1912924f5c48488c9120220d4512873f026e27c4161848707da4eec25489c906ea10423c2c06b129228945118717143604dc27e84fb0e66427450286cd13920dd4262872d9e823f2c315847512f1131609b8025084e308cac880ab157e38442fe448780d625245128a1b0ac615744f882c30eca12a41408427089223844bc818b1326194411085f312bd0b0e4f88c4b050319ec965426b847213f427d8281042e1e441358a5314aa0fcc38a82c3149a1d1c2808901121628e441a886919f6282c84e873313ee11049dd8bc712c6273a161ca530f22295438a83f300d61cfc09b84870e8e28e4485886919f6282c3b284a91aca27dc220812d09822f1c24c8965091a279c4cc80cd031655da135c2390f220a0410b873f026e13f427c8223045209ac4d0896b095e38440a58a4905861a7c530851d0dc21b7c03f84cb1faa0854657865b1fad0b0e135828104462684114896b0296089c4c38217026e528409b856509fa009c27c86e10dbe1ab42659019267d09ae14082290446089c11c806b0f22085c39f813709fa13ec1f98749120e207c26286670e5a12bc3c587110e661cbc37086df00fe132c0848073026e009c00d85fd2622022c14c8293058634744b880ab04d51ce60a585fc8e5b158c2ae86508ccf38442f98954898b08e41f98749121621a448488c91202228c47f88d30502088c3c884c50d3e199c39885f51c22268c4cb899d1322189c220865d0982409429a83bf0dd21a4a333c06b0e7e13f427d966a898b08e43c8828104460d9eaee8c92850301ac11c828114a60fcc1b3848714721c643a3890b10d213122d5c72918d9131626284c70f22122c2448a5513ce282c22182e7139d121e52983f309fa13ec4a4872f14aa427438a8a0b0e8e42fc67d436794a60fcc0358a4d0a021c5c51c89491a3e1d1c1df848d091623fc4cc89e711a638446398a45211e293a140c79106ce0fbc1f98d4307ce26fc534896b13fe0de45088753085e131443188a3204a28fc6f98281050a275c3668a5886f31cfc27e84fb0eca42746b287330e850d9e3c88367098a406c2638427091612241bc89ed131e277c2228765277225ca1bcc2390f220d9c26284c7091612241bc874912122324243806b0e7e04dc1b5841189f2198429a853b1f0e39dc1c9cca70f7e31c21bccc6b06db27ac1738a1086cf08e443288d7120620743a483930472296427e84f709f20d9c53086a3203226fc37086df13d62dec853853b1a4d0d9e1b6853729ba0d9a1b6cbbd06cf26fc09b837909ee1b7c03f836713d60a84333853506da349c16d8d1c87271e4443289030e9229a443388c9103a13e434f8a61072610445de86a5137d104629d85370dbe3e6a1c9c1370d4a26fc14e9583058625ac29d823f0cc618ac4c342399456104450b8393047228cc1f986a908e61e4451a86eb168e009c00d8021004a33ec262901b140e109c22289950eca4ee42d546eb946a285c51983f3026e1594013801b0042009410b8227044616ac4ca84af02961d24485886919f6281c3b286e783164ee410a8465019a0bca354ca17145628cc1f9802700360084012879d0d52089c11182290b5626544b08dc7094e27cc5788a07217e227a354ca37091e28cc1f984c710c2439c432890314661b9c3a3423988220e4c2168a171456)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52c26f84e104d6116422d88b484d7050c390812504724ce4480883507da164c0a584270746098c45187a10aba155c2d08225124e09ac237821b051228244be862b2dd50a260978b8b12ed09ae213839b09fa13e448f872f0d5e40641a18b8b0d96271a112c7a10aca009c094846f05ed04a61cd821b025225f409689528437158c242414b824a1e84251855d0aae16840a18137003600847f68449086a111c0a58373181a086c1428976843713f427d909d0e5e17fa0a5c1370aca13f401384fb0862427439782f3139a304409689568287049411c85570aba050c0a584a30b420dd44fe8d3d13ee27fc2c987451202242445188c904d6086c09b801b00420dcc606895b044a25d4142c243050302ac5e680930215089631582250cc509ae135846f08b225d44f7862b150509ae4fe821b8d9627120a9c3cb07fa32f20a5c1250f41050e09284fd09f2299c5348a01028628941f9814b084e054c80c8d4f13da27041a68bc7217e561a0a5c14b02a71cc427e891f050a1aba0a5c73f1aca28943b28a1314ce13f427c90190d3a353c4f683cb069a4d0c1bf84391f95050e39f8d650eca284c398812514ce29a427e84f907f6050c213909b2686098c14289d913821abc21b8351203226244f68e29217229020a1c12514ce08e409b85570036157452a85a10b263fb426f84e108d211ac45a41258f2a050c1358125088210bc0a589ff06f228420a5c23904d6050c0928441085e11140a5844302a612f43c8821b1a0227141b682e711fe2774469834919f21a8c4fd82a121aa1a946aa421b80d61cfc27e84fb05120a0410d42898e7e13dc6b287652e3a0a244e3421b8e2a08e464784c50436189c492421b939a0b9c4f283492c5e26ca0a5c73f09fa13ec4ba89770eca42746b2873308210496135823902861e440a986d9058634f4092821b07e60d9c4bf89f702962a5c5378563106a205433d8a4d090b1cbc54c414ba67204bc48088351146052a1b3c1430472054c13582c3024a086c1f985630aae1e4432184f90e922424464836712ea089c31586630a6a40021b3c2390286054c13582c3024a086c1f98749120220d42b185570f22190c40a83670c56189c4be8a990e5e19ec4c043678e9224044518d3d0f2201ac36c873f09fa13b427d84f90ee61d2c3a787510e220d9caff85bd025e237c39a892910821a7c2c789830dbe146c7fe421b8ac6155c3c886431a7a1b6427c8a53130e27fc113862b07ce121c10d84c31342122c70889eb149231cc530851d090a3fa2243c86510c620dc451812f029720543b9874f06cd049613582c31a7a050c0a983410e7e13f427d81250a3e294c4ff83e70b4a28443b2909d09521cbc52c84870296219441b867c890f050c09b848d091626844f58c73199e1ab20a5c1370aca009c2618487042e088c4b589a102961b9a2d2c3e7026e12243a985a514b21a4c7a086cd0cf6187c4eb8815015620cc41a884910c643b45e484c28d270f9c09b8917123220dc43488150986121c131826d042e25ac78489be8b4b01ac27e84f709f61cbc388971d04c620543d78919192e3d0228fc26b058634f40a183f30e8e049413582c31a7a01ac39f84fd09ee13ec48088a30a3e1cbc388874b192e1dca28fc901028604942de826b0586054c2d286930dba27e430f88ff109204dc3b5867b0d9a3414055851f13de12248768bc92769147e3b2846505ce4ee44ee851f13211b76480883511fe21241a08137102a098c36e830113a234bc0558d7f06491b7648088350cf91a4e41a8a4d13ee19f633d88148b4b228c41a8d3d0f221b643b98f410e961d3c1b385a5102a1b344f78d0508ca0b9c9dc89dd132227dc28fc22316f10d9e9a390752bfd049613582c31a7a08e40a1879102a613f427d83670a02049439a8c8f0dba404c84e86270e9219f4262412582a6050c13582c306ce04dc092891712060db4096933912d608fc1a081370d4a1b7c4df834f13ae02ac265436d97a627fa092c23900d6050c13582c302a60d9c2e185010aae158c3c8863d1a7a1cfc27e84fb09f21dcc3a58711024a1b7c3438fc30a6a3efa092c69f1a7a1a9436f812513ee26ac313834f06923d044e289dd05ce27ba092c5570ac61e4431e86d907ce049452989bf0c4e0d3c1a496eb06da275a092c26303360d0409b84ed0e9223fc09685c3024a234cb7587730dd21d3c3a883012bfe23dc46f88e3205e4714902871713a6269c495829d23b6210428f86928e2f02ac19284cb038e3ab21b3cd3d068204dc00d8021147e27d41f98747120220d440a83670d4a1b7c4d9834f139a02ac265935f047e024a1b3c67b14750b0e135823900d6050c1ba83670586323c38e8a3f07e61c543a388ff121621244348d2f098a1d9438b471d84721b7438c83f30e8e23fc480890b1092228c4348d2f204a13143a5871788c24ee4649850384464efa262ca090a022832161c73f09fa13ec399909d0e2232343a5861f05860fcc55542c3991a187c52c871d0ee60b0c48844879a861f921b3c3750f22158c2ab864306ce1b746468a3e86cf050c3c8837504d60fcc38a8747121621a41f985630aae190c11c8c8d0822086c1b3441192fa14044c043758e7e121a161c84914e909ae11c81430f22054c39f8a6914aa0fcc3a489071202242c442883510d209ac34f8a630586) (q (ReplayFast.packedGroup 6 0x3034144c45906f109a6092879c8287289451189af13e22724134814311dd0a0609b81250252090c65682850036008404984cb00fe159401382f7024a04a4121813701561e7401283611f1d090e09b879d048a090c140428582aa1a94094424183160bda0aac1250f3205540138565048234b4094872909fa13ec00d828515c22e02142c24109ee5a5a120c1250f3204a427e824109ee5102120c24102aa049416d879f026e155c2ae85a100fe4d7c63f810884830d0400681550252049427e84fb06ce0a241428731190234b413187110e960da43cd875f06da0fdc12088691046538c1ba83bf144e276c50a8b5a86eb0fdca7183bf25e90db65358a2313ae28444dc842b0f0e43a45ad436982520a2414287310682003427e84fb024a0d9c69687110e96320413186af047204dc00d8021004a13e41b4869d07ba0a64000809306da2c1c53589eb12d6248c03b8e6886db0fdcb1694e2851304940948367068200340aa823909fa13ec14489a7137e270c4de87311a5a1c441b686cb13810db63a589bd068204dc3af89ad06da0da44db89a90b26248a1b6c495134e0d044d783f3085655bc2604367826e13f427b83770f361ca416a868c851313dc013801b051a5a5c144428582aa049409b856509ee009c00d82b3051a5a5ca44879a82ab04943cf812909fa0a1439484f70d1a0a0c696815509f232f409b837309fa13ec1e983d70e2230343ba83db0bfd0d0e0668ba882ab04940aa8798851327044d386cb13790556092879f0aae157426f85a108e104f601c92bc825304a436f855d0252155c2d041298512049411c84fd09ee13ec27c81290e5604f40aa879f00d634a4a8c415582521e5c135413d82aa04f409b415582aa0a2409482338e5613f427b84fb2a310556035826a827b1d045b3870a8253049414485630aba127c092879d027a0dd4092879d026e1e641bd807f027a15940138b5d18de04a209ec1370ac615741a14129824a1e7409b879906f601fc5ae84010d4601ac1b382890ac6155c00d836d099613ac03983d501722f1454c86f50e2617f43df8155027a04a41fd823312d6261c09389fe84671d1447f890911a6439c3d683ed04650fee4ac89dd024e25ca1eac0730f321a8c3ce806b09ee13ec0eb845b0bb21bd438985fd0f7e055409e812907aa1d1447f890911a6439c3d6823307da27b454d898e8467295c4b7823313490fb6ac78a63153626721eaca6b243628421bcc45b01710dd600d802101263c641b64367824a0d9c3cc81370f3a0dec1b684270aca009c1ba8c1118de30321bac5630f3204dc3ce837b003600842ae8093080213ac250865486db32b409b4367824a1e742b1855d024a04dc1a1c23d0ca90a261a1826b0dbe049414487430472325438a826b14861b843a2807f026e042447f884921ce0d9c3a682cf27a227a419f87df094a312469784c486cf049414487430472325438a874511fe439c521874d0d5a31cc9e889e886870494161c1370ac615747e4865485131d0c11c826b0f2e31240928a43091e0fcc3c48b13124109ae13586b0850b04943cc423387f24f4a094ca5912ce29344cd83f9044242f2092c125046604a4135cd4f0d4d08ce09481250d6108963df86b0832313f427d823282530494094822503221e4c5104191825216ac1ca8125044a283c39f875b1aca27f40c8842904d508960928191025216ac006873f0eb63594394855709fa13dc2ae822506aa0d4c2d086db050a271422e89aa850b08e427c83d107aa0e5470785371a5609ac214839f198626b2135c72909fa13dc68188ee844b089411c8125032204a42d583950e7e1d6c6b287290aae15744f88a05267224242d08a1b1192164c1358a190b861972135c4f709f61764476877f12f210cc7f642258f2604a20c8c1290b5600340928a650e5213f427b879314460d541a989bf08ba275a0a5c08b2a35050e1cd84471aad04a60a18125047204dc2b1855709ee157401285a10f42052c5338a550b2609ac270822508de11644c486430252065c642819106c1089653484270f42138426f855d0aae168409b801b13b2132c85a80b91382116c493822484d7128c09b856509fa009c27d8fed04d610c484e872f05e62904608812d12d909ae09b8373181a09ac140c21b0bfd09ae09b8373181a006c0108284829704943d084a30aba155c2d08143047204dc00d802102962944161828906e630344b2826b089225fc64d828084d70bec1cd8675026e13e47f6812d0a6a09ac55780ab1db50a261448a5085870e6c135846f05131b2c4e7426b843612620a5c1430e4204943d0855d0aae16841cd826b14ca0fb43a48901106a228c0a5842709be13841d18263051211bc4c2821b190d0a2609b855709fa006c48f84cb0e5e02e451e845b1716283a0a5c12504d6299411c814307da1d2448487ad0f420e6c27c814b0a6a14ec14489d51a7642d44778e81137a0c041708fca851308e429d8125094604dc1b98c0d12d24f4c4cf823d09d62f3448d426b824a1e84251855d0aae16840a18239026e006c010859304d60a247f68449086a111c4c38a1113ae090c055876505ce0dcc5e6810b27722a3c04942898b261e842b18557004a1384144846f08b2190c0cb89870c563e840ce8f7485131b2c4eb426b8472164c09287a10aba155c2d081370036) (ReplayFast.packedGroup 6 0x4ee1cf961d162d04d6a7085472829000e09d800302690a2614e8351057d0a068bb810684df1a34003857123c602a42e7863e84d7000415582af0051090629c904a847315c42c585d684674c442fe41c7833e071a10dc0010ada160c2b491b9229a1d720e3d28f23a904de20d82f8825f106c0e3812daaaa0be2094c56d19ca160c2eb412582025752013d5d90c124552012c3051f6500861858b6c8037116c3d040018586006c0128217000204dc2c680210dc2042a010c0210036009409281370ac6155c27b8027145604a432d82890c86075c05589cb060a3f92013c12509ee13e41638ff48043163400d800100421b8409640218b1a00940008a2b00421aa43c8812e80430004092813709ee0dec6e78027004104be515802500020dd43758472825300043c887970859009e10b800100d604dc2b2856309fa009c2ae8caf025204bc13785f30466075c05583610f3a19541a182f2828706dc18780a480370094000812509ee1b7c10d801b14563fe432d82888043049427b8fcf0cb63f4200dc26b004a086c09284f700021b7c3708217026e0a047fc814300360a242bd80210472041a10dc5630aba4534000806b043604a409786550be60d8211cc12509ee196c90e89cf06363f92010c001024a1b7c27b8ff90ac615748a680250db204dc01080d901ae3b9c10d82388037000409286df09ee3fe42bd85630aba4534370802500d61b6409b801b01b20e0477386550ca20d842f9812f04735a44144401b864e13dc0928ff90af6085c09b801b1e6a041c81b87d1206244444498f2b2a4e3f94aa38ffa8287049427b81370aca0c1c1808ee71f7603648d485630aba12ac37084d1067e0f7417d85630aba453436f86e1042e31cc25586ad048219543ca878b0f2208e46b2834f0285090609b85650aae009c00d80cd020e085412080b886eb28dc51a8a330efa285a1b0c0010f2a1e4432685ff1886199c4b2822312bd08e64db89af1376088c28e898b0c9a26d2097c55704724c12012c00100d604bc01285630aba4534aa88392804b0b0c09284f709f200947fa84f7024a0b1e29c8e88850b14e48484025824a13dc0008361025e0a1409b85630aae0094370810524fa08143ca879108e608fc4bd81931d720b1a1b6c57b269a51521b0c137025e036c16180010db204942b184f70aba13e47fa8e891e6a14e4aa7854a85870a1409284f71ff10a1636f80008503049427b8fd284df158c2ab864304663a92122c60721b5086e000806b0ac6155c094864d043618f411cc7750ef645d210dc00100d615942b184fd0036008486585f304661d9c0498e11093a16b2094c00100d613f42fa8129219506468918f46825f049427b8f98825b049427b84f91cea3f3c29c8fcc8003086c2ab8b930aba16840968001026e17d42ff87a1029e100c12281790436155c2ae85a1172604b4000879909f217d43c685ff0f42193409b84fd011620ac2ae8137048a100c2b28027025e137c547823905f104be09b8565004e09bc275412d825a086c09284f706c248a46be4001843600048ba87290bea17fc0a796d90ac615743cf865508061284551400189f613f489a86f70eb6086c09b84f7003600842fa85ff0f3e053c7c78403048a000460884a109d60ddc1b98b912d1504b610d85570aba28a4518844b025a28cc38c85a1050245d40978c6d0ebe28dc90b8a06825f28ac10d8a290ac6155c51a863d0c4e0a22096ca330e261d14518844b043628a414286f70dfa04dc27e84fb0ef61ca489a8191145a27cc097812d12f6258480886c913950a1610d8a29026e158c2ab8a350c7a0a1421382c313e604bc096844712f6258480889ca858728d4518873105850a16092821b146a24043898a290b92189c515421b843628c4142872b0e5e28d4161c6c714590a1610d8a3105860a0422584f709f645d464b828486d30fe43a442c38aae15742d04285850a0a2609284f71ff50a163ba821b146a158c54c84fd09f628cc3d0879917ee42744f98bb3140d09ae09284f709f23fd210dc28909f2049427b82850aae15748d78ff11bf6112c2de856309fa13ec8ba821b1f2a1e2c32a87990f3e07943b491350eea12cc7f08ff30376196c45c822e8437049427c84f7050a37ec225826b0466086a142c5570aba0b0c2d0812509ee0a141b48d7d18e20d821b4c6b10e5e17cc225812922e90a162ab855d058616842f9826b024a13f427b872f0d1a1a8416a86c305090b0e14485570aba16841618361089608cc22585570aba16841b0917506cf1e2c3cc4361824a13dc27c87e71c010b0e27e84f70042401c144868d04d50a26397826a843704dc86f821a850b297c5234281824a13dc70086db08fd09a62bd903526d2149212cc033099d090e01993e08473155c00d828882ab0fc4852813f061205a4aa488390fc104a62b1855d0f16193a092c1370aae006c010812902aa1b8412186a50dbe049412c8269012608e46e388b484d304a40aa86e10486049412c87290dbe04dc2ab801b26be02e46e3895c824b09a4092823982aa04a43528c70824b09a40aa81290dc2090c27e87290dbe01ac092823909f613e469487110eea0f6c161426982aa04a437082430e521a9439186df026e462426542438aae15748d781250252090c14281370aae006c01084cb195a024c1408269093a))) (q (ReplayFast.packedGroup 6 0x10e621c87bc86d70b841b583312399124688283bb0c7906460c88f8a87031a24896419188c20e042c68191020e3c3c23c80671cce01142488f811c3e1bc416d8689260251fc8969590892311e40338e671f223e940228db1060e002c96287c50f7a1f0c882903120b64d140f281bf06b201846f5878d2406492ca7384210ed22d521acc045290a02440b787bf0f1a194c9018358800300045cb41498002052213fc00104fd123e0009322890f00042b44029800200a21c0c3811f151216344915c8703019c23c84611cce3e4402f84850d124c0480391570be615542ac8fa527ca1ef481783810ca112167c886db00be01147c08fa5258a1ef4817858b0702035c19390670566024c19d833d2bcd11e6230847908c23e64242858d00fe590474786db1e0d12161838f8a88f35b047cc44738db657aa230c1911d7d0b4616980431c3e025c00f82d122c5116e4378cf2888353bc95a442d8642079c1698a8108c246220c8c191085a019c2ba93151ccd10b60c8842d1f2210da218c3b3158910b67cf81910aea10c421b885303ae11047c5419188620644916842c888f534c1eac3d5158910b6218819120da0c6c216444584a22c5a216cf8b032210dc2168446832310dc0c8845b088a3e7a20fc20f083d11167cc8fa50a6a4c541c8c5550ab20e420c8c437088a06447c54445886e11147a3842d1f1511c6a07958a88d719d4b034431886203bc21b443188623e2a224d443288e1dd4865863e88631124218858d02120104aa38449086216340848f9108d63e7a237c3b32a22174c2ff446b8862163408484490883010422d84410aa211ac18c95451f32096c18c86db00b614d49d6832705e6469cb318561203e3f9c8b9446b8db63e045398f9888933e2c22484310b1a04240c8c46f1f3e06447d2845b0db657a42b9916922ae19d4303805b09e2026c7c08301063611ac359934a88df3e9422d8f9f0882181c0c84441813657a4218844088d73e0401d91ac88d322fc45d8817238a45c2224cf8b089210c42c6842d0211112e3b891cb0aa20704225445d8db65912216c42d1f3e116c7d28f93060a15cc36d80410016455c71086750d0a19fc22e87cb268a40dc0f283271b62492c2e68ba288bb43bc999445b88623c3a216cfa51f3e1b6c7cc85352b162254437842c88671b6c219444b8af6112c2cc444f822248fa225c8951126462c87786351d161b5a224cf47088a3e2c223cf471f4a181c36d8f93035e10ce1828432888b3e2caf484311f3e02747d28607088313c436d8f0f1f32016c29a93b12b164eb47c08895064e590c4224185a4c20612218d101086110ce3b88c16886310dc2198f91086210cc836831b086e1bbc0ee907a886f019c73344338b1a01fc7cc42e9800215d4279858b0c1a0ba43ed443180ce0364733442b9176471400143d58baa0eca19bc30d004e54ec9544067866e019c0188f9f00ae15ec29c842b1d7d0efe018805709e2224c1ba8893086221e439d95d8866f019c7cf83bf066e187c9898f0f1b5e36ac01880570af614e47cc95bf0cf65004577886d07aa0ad415d90310b2e40dc9a2865f150e23121dfc067077e3e7c19b8433068214e40058fa51b6236ac6d78f0f071e1b6421b832109be1e7c3c584411f3215cc024924a888314e4adf867b15de21b41598439a062188221bc5391b5e36ac1a0838f0db2002c21b8c211f3110de7c98db104c615cc024924b0dee1e2c1cf83b30f3e31641b98ac488670c2c17d80310682015c2bd853909e23e946d58daf1e1e3e4c04d838f22461b047a38607108a1ed43e5807d206e0acc23c4431813600c402b857b0a7213c444a8893112e40c443c87b7206e4d14aec93e300fa0a8424b81470576203441887f911ba1a4433488450c0e07d21eac89510de0f52216d26d1f3110468148f92866f44041df406780ce0efc8938f8080cf3e6403383bf066e3e7a1edd30917710cdeb608ebe80cf3e647cf83bf1f020f6c16a80330db20d0402b8539001636c46d58daf00ce3c3c95586752802141c57783f510da40c4619945a80cf0c7c06e858b1a7e019c19b838687b73e0416a8f990a7215ec0198378877f3e2c36d8f9f2b5e3e7c1df83db082210b42128eb0877f14e401683be885b3e7c1ed9313082314e42c68f9900fe2d0c78743fb80ae15ec29c84f10a9653dc6cb8895056619d49cf43db9f3e015c2bd853907b60fec01884111d6610ae18692a92bd6009c15986d90d1e1aba208c03116d20ae45d594f687f73e2c9d78895233221bc89e8ebd1d620fec017804b275e22548cc913d1a8214e42bd889310f24f8c44b87b71136444442a90ef0db635a439d805729ee01ec15982b7057a0504344825b225a46ec1488eb519ee0e6c17d86d7119e237441884b506ba124422743fb8a7249b475b43db9f3e0fec7c58f9f005e0f6c36d94f7056655d47c043db87b60fee7c583ed80622c921edc3db1f150dee1bd94f687b700bc36d853929ee152c159889510de3e04895867507ab141c7cc43bf860e4d8a1c9c02d00663ada1c8cb4d24d90e3e028857d00622b5a1b2c33106ca0dac65e438183ca08349328f4686c317fc1b085fc86f70acc1bcd6471b2d0dde26b8e66851f0a44147825d0e661c421bac38f07221e8a1b0c72f20e10d0e30388f8858f0c6c83642c381b62b72157d3f12475) (q (ReplayFast.packedGroup 6 0x2edc337900b0d0a301c7324499843215ec2349527112640c49a2903703ca0c9c02d80110af638ec6af8eaf1db2011430c921d01063b7c20d970a88db19d423644698db63b62230c4991dcd1116189841b29e50dae0468ecc811f02340478e9e86cb106c18994c905ee0dac821408f86ca023404784d71db1023e1b28445011e0114005805f0b16186410691dd22a20cf419d8156811f019c1348365088a023432d857b2846226c88888950fd6462c36d805f09ae13c40058eaf0346181c14086331abe1b14047444584d2023403384451d2a126474c44458b1a02341b28bcb1dcd0d960338269011a196c71d84611d9909a60468ef283cf017c26b81e6845b16bc8da802923ba097c9844157ab964c443df85e9022e055a0f3c00b01a20834b1591dc811f034489b816f02ee49948da81e523b902360338365096a0234047822d0ae6196c020800b22ae388433a86850b7a079c1349315224600847e58771037652e488688bf0f96205c81b832722463f2c71085731bc6492c2e684452e0109a62de86750cb615ec13441e79c4215cc8ab867503ce22647ae85bd03ce196c2bd86db243a508c18088952b56066caf0831b1ec908b60f385731ea208b498a8fb0845b15ec90e91231f6d023e04684b506ca08b42b980670cb615ec8ab808f1c4219d427e84fb1c4216f42b9865b262a448c7e58021037611a4a5c44fb8b7a19d427d44fd9c4216f42b991570cea15ec27d88991e4d13ee32d82698db6508c1808895036a56aa116c57300ce196c2bd808f045a09a498a8f1084d3487427e422d9c4216f432d8ef70346181c5ab88991e21023603384b506ca023427d8269045a448c7f2857b0616147432d851b0b1a1b0a28ec7710cb6549c44a918b21de4862116c067045a023228dc0ef0a3513ee3f78fba845b019c02d80111ed9023604684fb0459072e07781ca8a370c5455a44fb893213ec24c8f3489f7135c7e944998cf61262116c7ef1e2a135c7d4408d8af6487427d8aa1011a4ca40b8d1231e51023627d8aa10602196c2bd9423113a200c44d9111112a1fac8c5921d0db613c40da808d0c0e49941409617208205c431986b50d6e16fc2e284c9109a382c42f408d9dfa162c02080d900be1f6c8b7832703ca0d6c046822c89fb448c78944fb8b1a3eec5e58f1c83cf196cb5691d5264a585a0e5c3210396079a134c05b0cb614d424c803f27d61f4c1348895112607ac437903110f2141481b94792c52563a1bbc2a1118622bc46c8690811f38842b991570082036402f8807011e1a841bb44b586ca019c27d84b483db2a840f644fb89f615cc98a8fdf1f8e002c36d83010ae6455c33a80411c5e13f47bc91230c363fbc25e91231fde38bc2b9924b0d76108c3c5876703660e7c3b4876d0dad13f636d91d503d21f2c87787eb0da2154491d44fb89e63f1c7fd81ed8af614d4adf886d206221e49a2903700b2191ca3c81ed054240549d1882689f315ec29a943c89e73f1c5508ffa827700ec17e813a89a7134cb3644c59d16224a25ac365096a15cc98a84f3098a3c92279c57322ae388436d84951e7d13b60078b16898b135c7ef44958082036402f8494896b3fec2c68bcb1e7d1256403808f0d421a942f98b0515ce147457b436580ce12d424a84c509da3a24279858d017613dc033857b00163a1490e80490ae634e41b28e7c83431dc402485731c42144c2de8675034252e227bc8a70396042483d44f380b6004472f4365862a48b492586bb08460d9417a44ed80b6569210ccb7d112640c481b88792bb20a8439d85390af64f8c44b87b7112a462c9b981eb03da016c04d865b09e200c4a1892d506ea0aec10c92f0898b019c24a84b5086e3a242628e7d099f440472644c58af6019c32d9423098a2252265c73b0e7a1482262d18b0af6487432d8e852246397cb5696168983440479a4495896a019c2608fc7092a3a4a09dc1b30275125602d857b001614e4262854b28ee1b640188ffb1c5e15cc024924b1c421e2c2de938f02c21e643da93830eee1f5c10e84951fdd131629c805b0062026c2bd84f11126225c818887906ea1edc81b805929b257649f194310e760a8415d883111ba22cc9d044c1896a1314033800b099634c47258e870ae6012426044cbaa3e1edc44b93af1fbd1306925858b091d12d603387ef0969059e29a805700664e1caec807d02ce141a25ac067096a13147e384c1206a19ec74993570442115a262d1011e7d12d63f78fc70a6a128402d84c1206a3a4cad884b50f6a1ecc11080e390de40c443c940101c65342260c89510de56fa25ac67b26ad12862c6807f15423c9224fc01726b1126629a93eb007e341a24ac39f000511e6829848688c300c40b09386886f14e402b870316f90dde2f98af4865b4bfc2644281813a4d82033c0671f3d03462c5805f0016163415982e3059e0d6c9848327050203420c3d02f0012061a14cc31d121d0646546948b14f5019e0c88479224e11e421b846101320644170804500ce0ddc1a0857b09e2002c787805b1f0200dc9d5830d0f8a1ef43e09105206221e41ba91c5268a40dc1938497092a36c46d784990db21abc65e868f05320f2c1eb826b0a520cb4a14810d028e209c0ac880d037e0e740984499886e06441708f190dc219d465e86d10dae097c359877124723e4a24acf911f49) (ReplayFast.packedGroup 6 0x2ab4a458abc848309041fd837922d23f4a1bcc37922d23db21bcc57b09e20de444a85fa86f31fac1bc4663a70a52d2223c80911ba1a4220ac65b00cd0f5601d81c105fa0e7c61882fd073e491a120c3fb013e146406e82411fa63d747d8841503520f547e582c31e4d0f5671085d5084e0e7c1d983d5170a02ac1858c58882b3ec420a8fcb086307449504415807606a40888427073e0f5471085bd0baa04e41d987d5170a21e411f922b28f10e261cf84468483027c28c80dd07f61054120866301da0e242b98add289e3bdc2188efa8cc7128431980db05863d4433183ed1ca918ce77b83ed1c790e267a68efc8483105404f851901ba0fec120838901da2b74a278f1d0ae6455c34283b3158a0e7c797438983520e2478e82c30c0e10cc7db43898712036c16186330cc70e7c1ea451787661754398851687ab0f54710463387da3a121c4c3ed1c9909062bd82411e9a3c5401d80ed008206a4088860729da1b6c79485990ee20e7c44a918b0fae0e2431a42419f7615ec12085fb8db61662120c8970f6e090474444c587da391220ac09f0a32037420a857b0db6166444988792062085c0fa4431a2ae0e7c34284308943395c1f68f48882b06a4303805b0af613c436d8599275a225444983290656462c3f5828110f2499482086b70d6a191ca3c869111aa236c42588b1081e52a49fb43fb813e146406e86330942198c26285fb013a03cc18f80470af600f408886671b2e0fec33a84151d25199e079831f0ccd1316250866301e60c7c2bd803d098a199e36c8e628cc7128431981ed8cc6588c0f6451f8af600f428f44a18c663de43198667094219a47e38057007a044404e821709e256fc436887720e621e43dd8897206a576403e87a3053a09543488a9111b519a674984d71e7d199e31984a1007a04441a08fc70c13016c04e84f12b7e21b481888790f464d1481b864704aa094c0f886088943163403f866309423c6a331c57b007a147c7ef4633842e15ec278866300ae00cc93685c310da21dc9f0903110f21eec36d863328be05647ae81f509d24e6c7824663842e15ec278803d24da170c43693e1206221e436d86331eba07d478284d71cbd07d69a290370c8e51e424b82a1028e07d49d187f88c67170c04e8607249e06a435f86bd1831188604e857b09e256fc436903110f221049a290370c8e1ad40f882a10c13405441486908bf7440478145cf89d20b2a2e4c8e70b6f14642d6c09f011916ae0e288708b4b1acc448458f9c8a2a8471f45698a6a14e47434565898239c22b1cf351c9a3c9c55080ed245e3c722aec0330a7215ec26244c1acbe46321bdc58b2d4d05461bd85750d9e011c18f954505aa40a412d91f923121a1caac83af079a0f2c038802902a204742db85f887bf19d41cd949486f7011c2ba858d2c7e0424a3a41678d1243f416d804300be059a1bcc8a1050107b62bd858d00fe392c79280330db60dea06ec08d00ce03741bc83df1de6019c046804b086e1a2471d82db21fa449c2c6810703da02521efcef30fde3b9a1bcc06722d2157402d8379002215ec1ef87ef1eda11847e9831f01de1302230c341224611821efc05b0fde569474443798aba15ec7fd853501c63a4c16d803d06f23f7c18f80ef20d215542ac8b4d0a0e19d41ef43798db60de22aecf3f0fde3cd22abc89510de11ae235912a8983072c168416783da44da06ec0670aae023406e81670d12012c21b84c11c75059e32d82630b1a3b9c9f5807f15d622544498897068238ec43788790f6e059a2abc08d01ba3bca260c05f05b643f404981eda25a56448dd40dd83da15cc06e91010b1a01fc2c5800b1d1238349a040dd83da019c21b85390ae6156c03380dd2202109c2c6807f0d863f4425e83052a564d9206ec573098203742938fee8983163403f84c083db019c8b4858d03da155c74480d92df64ca46a545578d9e16340f684c18d862d3a230cfd3243a3f920f6c07f2b8241a2046c461011a019c0f684c08a4b15c42e894cd0a222e4c2fd44c18af63b9c2e88f911c7614e402b951d0f6621e491393e283db13040f68ecc898316347668e9f2b7e2f2c43b84c11c75148617096968a3f1b6c262d58b1b2e13149f044c18f76547a25ac2fb28d60082230c08d096a019c23084c089f70ecc185839f03662d82230c57509f611849898e890082147c98a84fc8a3f00ec2ba86db0602551c3068fe5073e12f40d9851f1eda475408887cb0fae215409c92fd08a9147e2ba81cd272e190c2e983b30a372e243cb8b8288c3016c2bd853900624c4c30696dd1fca4e3c98f816103661ed47b693830fae079423044c18016130410c93131c1a584c74444c189f60fb427e9313098113f69898fd289f74c4c7dd44b5811a019c00584b503da372c01e80e31ce2010427d86d90db63ec407782e12e120f5c65e44fb8a6a15ecac593e1112616f4818939723aa3d42071c05b0a6a4e3c0b087b501c61eca25ac5750b1a12d45508d871f3a4c549b58e4c896b16349b58f1c89330c6c5694461839a18349cb926f03250dae306858b090d09a629a857b206a37049c342199c9a3e4479a408f864a0084ae7408d811e019c134808d00160dac230849900ce086402d80110af6019c32d800b1c76357c757804505c2020c1b281b51dbe078c18587710a3a1b643578f19197a)))) (q (q (ReplayFast.packedGroup 6 0x374012901d00920de4076906d05f6388439783b30ae615eca278fc702e630ac91a846b2d7a013c152806105660b8c1cf8fcb1e5a37c46f791910db64e34925808308421b4a235c0ed246a1a9456686db1fbd0de601281710a723a4a012c09f0a3205c406e8025246614d429c8379240e01047444379a2b60de21c4c31514e10de607985350a72163428c8e6b16be0e7c1858771062a0de20fdc78309d21b843ad879e804b00941c4809f0a3205c406e8535086603b402095c502e630ac91a8d6b1ada07ea22ec18502d507ee0fd816a804b0e2404f851902e2037429a853908ba01040768025095a373c615923502d605cc0fdc2a500c206161038ab8804b027c28c80dd08ba03b402094ed02e214d41c4845d004a027c28c817101ba03b429a81fb030900960108024830b48d415981732d7a1b6c02d809b0af613c49c683271eda181c0c2840905f21acc421910523963f920c2c1a9208206143f881e522224a2c1af41fb81da05cc9298041038a4dd48bd855903f6567c706816a88bb0e240b884338a7214d4744438988ba027c28c80dd071210cca278f268867027c28c80dd01da407436d8e210e5e15cc96681d107662a9c24a846b0c0e10cc797446b9dee3bec91a839f0d4a2b3222ec05b02e2027c28c80dd071214e42bd84f108ba12b42b992cd03a23f2c3b880ed20da026c17d819b154e38842de804908d6181c60b86350b2622dc3179031205e1acc8249041064e102417c801f185511ae6c1816b02e6492c04196bd08424fb222ec09f0a3203741c480ed20da0bec80e857b0db6016c2b992cd03a2066c024845d0c0e10cc60b87691bea37e491a924b02d61a943c7879888bb15cc96681d1154e3d9480e80ed20da0bec33a86db154e01243b886d711be40c406181e51b32541c0b583d907ae05cc55c438982e2027c28c80dd0a7210c473e838902e214e47428e5f0c0e10ce0e08432871305c429c809f0a3203740e28e21203a1cbc33f8d351a72186c2e68711084656720b8c17107120ba404f851901ba4a0c79f417189e61174235838905d2027c28c80dd038a56f407982e9038a4a0c0b895bf10ee1eec9bb815919ea39320b8c2e9250603cc0e2817106160704a8244f387120ba404f851901ba4a0c78e445d88d60e2422e82e9013e146406e81c500e64a0c2b1445d88ba0ba404f851901ba4a0c23583890b1a13146c38f1e898b2a84262445d85d2027c28c80dd250611ac1c4857b1e2a1174788446b8712027c28c80dd05d2071483d80f3154e4a0c78e8e4d07da3c9a1c4c09f0a3203741c482e9088f0714079937a8713085c174817b088e0e247ef8fd324da112e1c8886c8713111c1c482e9038a15cc0248fb108fe02ec6f08de31ae60e3c92586d90f1607f48d5875f0f31111e1c482e9275e224c8188879042e05ec0fa438985d2111c1c48aa71cf90e267ef82e91cfa0e247e9444785d207142258aa72bc23a4c17d9123088e3a12225c4f30af61b6c2cc889510de0ba4891844b24da3eea225caa106023f94223c57b0db6166444a90ef08950fee3d98391a06221e40fa438987224dd2174c389008e069c2ba851905d20546834903d02a10e261fd82e985d20e247ae43fb834e15d404f8519011a074c6ce42e985d2111c25082630483015c04e84f10222547401787b50f66004c43c82412bb10ba61748447042e069c2ba84a120d203bc1fd42e988d60e240d3851f05d2583c720451f888e128610b85b685d30ba4793446b888e085c1c481a70aea027c2bd851923aa1f34818887d1126023432385990d1e11ac36c82170a32027c0468e7d05b61aba223c1a70aea146403381d31b3a111c0d3851900ce0e248bf8f26888f111c1c48fd3094200bc08881a70a32019c0e983890aea18248c68fb08943069c28c806711ce0e2473e446ba0d205460778150879b1b643574389879a0e2428c809f22d202321e6c1a7079a40a42bd86db0b322254437838907f611ac28f84a11ebd147e1e68f6d0db615ec2cc889b222214641c4806729ae0acc2ab446b834e0e242bd86db0b3222544499031079a0fec814886f00161464033858d23aa11ac28f8bcb0b16379c9a0451fa0523ca4250c03d05b609d2235c57b0db6166444990310a320e2403391d5112a069c44d9111079a0fec437857529ae0acc576846b1e69111e98981a687f714640a843cd8a3216b41c4c1a72626069c0e988e70aea0f341c4918d06821634250807f168618ca1e6c389053f0fb414f4389834e074c4738575231a0e248bf858e8713147c74441a7813e146406e83cd034e03b48368319023a3f1c1e681a701da3b740e8811d1fde098c1c441a7879a48cc1e6811d034e3d6c72e83ed22d23d3a0d3c11d079a069c7498fdf053f00bc02b8111013a13c414f41a78862069c1f68fde834f00ec088857b1cf63a0c36d81a7073e166444a87d72d5a04e21e6c11d07f63fea14fd3af0db622546b48013048319ac14f8446823b027c28c80dd023a48cc120411d813e146406e83fb1eda09041fd85190bf601c607990690ab653ac18f80472202096c8fe927106621c2437b82d5231243e41d783cd023a00a437880708bf7456c7448057005e0c548808f3509e2181c08881a901e617ec90381d100324e742ad924105ee0c9c2049037205a41022fdcfe51f760c2c3b8839f06f3) (q (ReplayFast.packedGroup 6 0x9b62fe85ff0bb616f42948009026604e4114839f07420d7c13686d10dae154435a86b70b6256da1acc51900ce00942c680bb00b64d14971810703ca08847b687f7064a3f941cf8a7084333a2430f92c50f7a21e481887c5220a0bfc0b9890d0432016c8248329065b085c2fe865f0bb6231c29488d70d22435435a86d08553023c0098459258a1ef45b48e890af63fec7068e0910f240c428c843300ce05cc48685ff0bfa3cd42ed85e100b641249a28529064e079434782a524b61ab2152c1732c7a0b3c3df911d0f1a4334258879d08ce108483f4145885e354a047c01308b24b143e2910505fe2da40478f911a7234d42b886db0ba2533433a86850cfe52ec36b408f811e0512116c083257d023e28c82a500ce011496287bd205e40c43e2911105fe00942bd86db2b8e38bc0d8808f1e7e017c068913702ee05bc0f3c05f0016079c116408f9c5e002c28c8067004a163405d805b25c64d140838f7903ca0d640478619003a3c32152c045258a1ef481887c5102e1f0417f80250af613c41548e2f1c56571479f805b20924d1419381e5010605cc01b8099065a5a7c7bc81110f4e094417982a505f10cb61928fef05e60e7c128801f04e20acc89b42a9806e1b6c96287c30f7a3c2c17f8261808a57146b9817320b640bc04c857b09e209846bb85fd0bfe06fc2ed85bd07da3cbcb4f8f050c0e04448209265112218d444587570d6a1dbc1964261a06200942bd84f100b641249a2832703ca09840b980992d3e0efc2ff84e1055243321dfcd99153e4932154c70b008a020c5a5846508f646945aa96b484c305cc02295c5064a06fc385804501320aa4041824305ea0bcc13096b508461d7c0f088a91ec9051617f8b690af614647498145077e019a0a2c21716d215ec96287c320b61ef443c902f0f8a216c78582ff0132009427886db095a393425084272d3e397c303904124ca22443ab84930d6a103c426884f11ae1fec0fb83c3028a051c3488528894306fc69c8d351d0a12843b89125067a0cec2a89385159d12b604c9031006e00942bd84f100b6412419384a12d3e397c30385a5048512860df83251d0a1dc4892839f08a61acc8cf44599f76116400944958cb606e4a91446b9f2238fa22ccdcb1b9202642bd84f10a320c1c36d83791ce23e440228fc72b8e019ca2781730bfe3c742de8035037e4f9402d87bd0f8640c482d808320920c9c1218f512d3e3edc1f6c7710a1a4492009c39d002611647c883ed004a3424292401380260e760128ee68027004c22c8519011a00941f68169a89e38ea009c459004a11ac7798519011a009474f8173008a1c2c02d809b004a15ec2788d731ab635742ff85fd010616f42ea85db007605a475786070352044400987cb20924d1419381e524820c94270824908ca11ec8d28b5524f5004e08881a90c0e00ec8c587d70fd60a04009888d0c6a04e4099926520821ad435b82530ede0e745d886f282d3009402d83ed06021b6c10b857b2d3e07f41928edf07660e7c2398bd918c62cbc3e5887b07f204fc0b490490a522ed43f04473a1de462c3b891cb03821432235c3ed004a38ea22cc0251d9910ce9d383bf8db6571a171d56500cd00ae6ef85710ba2144401594cd0cfe1a1433a8b930152465c0cd81d501423e9c3e2910522920b8a1bcc57b0a7200b408e42e98efe07fa171c5d10ae22e4c05491970c7a07543b4832528d21b5a152c4591859090e30393fd022204b6204905880e304b4211927b008a144487e855900e2478a0f6c34b2521074e2dc802d0a72016c04d857b09e2152c6b495eb1126225c1df873b20620dd4b5841518cb62a1208ec30708e5009628c80250aea04740e9804702a1074e04f851903da009404f851903a602320f6c08d023a41ac012411d804a146404f811d11ce023481485752c362bb40d3c25b0632010416d829123121a1c1d78c1b07920cfcb3188e1234d04760d384330239069e9898024823b00940f6811d034e0ba428c84a100ce4a0c793411d804a0ba40e6811d11ce15d48c685b6823b009417481cd0aea463408e82e9013e146412192830119090e0d3802505d20734309857524021b6c2bd84c50b1e090c78a41a7804a0ba40e68575231a00942e481a683db15d4b0c82e8834f00942ba82e9039a46340d38519013e023410b802505d2073430985750c7e16f4174817b004a13f41c8886d2875069e08e805b004a0ba40e686130af61b6c9d68599064e2254449886f2062030c0f28193021a069c74490570ac9069e2bd805b0db616644499031018621e4a3c81470c8e225c3db8895275a0ca419584f107da1cec04d802f25aa0dd400981650cd6401208ec02505d207348f940718236064a012c11d00e2009404f851901ba588c8b48568823b009404f8519034e047406e817181e60714935411d813e146406e811d00e207b4012411d813e146406e80711ff6069c0e2931b004901c604f851901ba01c4b11802480e30474012809f0a32037428c80f324d60714038411d813e146406e81710239047e08f801282e305c4219411d804a04740e29283231a448c260855b231e1294268833f231244ac1e58d5082e345a4012c02505c605c429a8519013e037429c8e8701da380c7028c2b00c205cc91a82a500821172171c09f0a320374919809f0a3203742188519013e) (ReplayFast.packedGroup 6 0x4ee73782e100b6085c005857b006a06c488592db0f7a079443c86e104d904ae73884d71e39047e7c88e70804f001c09d826100260d0423f851900ce099408f85390a32019c04c8013068215ec278802705f63f1c0e9812b0db21b0415984e906fe0c9c81b87cb20624664422889322ce18942cb4265a2b639c2013c02d0a72016c04c84f122aa009c3de91990e760dd406242618276004c1a0847f0a32019c003915b1ce209841328339061e00b404c857b09e23c6c789969f1dee06b48118607108e506c3de4265805a015c54a411f8a72047a130c26104ca39c408fc02d023d099629c8e7084c301cc26b846a8277001c7dd40d18e7a14a2054c1b90ee252e42369184800f004c1a080d104c20c3400340718c321112003c13b00260344054826500e2004c00380250b1a085c05d8103006e413c3de903125ba4d140f29037064e196c0dc8217004a397c30c84451bed001e2bd95c70db20b8401b904f0f7a40c49a281e510f20d04003805b04db1abc90f8d2d0d6219fc32985f50f1649ea038ce93008a0b8401b904f0f7a40c496e8217268a079481b83270682001c01285190dc234b40418f7906ca1ac40f1867f00e10996068813b002602a413280130a3209b4033426f8e52232a136d15b006e413c3de9031206e0c9c02d80990af613c4370826d2d3e397c30388410d66090a136d15b1a7207ee1a0800709d25b943cf84d303f645b43c5872b0e525ad40b6905e84cb1464033915b1d2504ee06880130682098409d412ba60604ac0d683fa84c314e4130413b8026034402d93ab0f7a21e413640d181a204ec36c8264827714e409d426580ae14e419b40d181a202a4137801304ca09c401b81b90cb64e243de80370af6548c36c84d70682001c28c8d39066a0c342c584d305523c6465e867507ba0f2c8c290ab0d7e079410692091cbd0aa62c582cd05be0f6a138c01309ae3a4a137c013015203441328f3f1c9a00dc2bd81b90cb6548c36c82e11a5a01141a080070a32020c18686af1e3232f433a82ad0556461491c87711e5d099628c80670682001c19c968c81a302a4009826501a216e47fd426580261464033830d22b63a2402b8539006e15ec8279199112a4aa42cc82b30db23cd4073863081530c340544155893e577a054c0a9002605542e894cd0cea3e4401b904f0af609bc13287c10f6e1ef443c8057210509be2e894cd0cea3e4429c82658dc200dc82787c1238a146403388e90bfe3a140ac8cb7001e4f3a0aac037209e1ef443c80a90a32019c009857b02aa016c231826484db15ec132ce8905c21b8435886af2d161a3c39792270a510556054851900ce004cab280d19d12135c79a40a981a2004c0548154845f0e7c0de800282ab004c0688155068208bc7448261861a016c01b809909e2413c31192a90f7a0aec15a903110f20dd481b93450c8e125c09f873b168908be1868013006e413c3de9031206e0c9c911415582aa02a62b8834108fe00dca6685d12b4e1a1433f8b930a2202a400c91970c7a066c0ea80a10f8a1ef48829031206e0c9c18687690cea13a4370879f203e0be435986d482ab14e49d587c50f7a1f0440b885b206247149a2915b061a348c10b80370dc25b9417487691cfe5a5c1cf81bd05661154138800f04a6055409840d184c2034209dc0372ab9047e02b857b299a1744342867f172602a48cb819b2d650346009915b0276034408f80570db200dc1a084e92dca5a8c63c87751e6a53342e8867f04de4a642ff411f8db200dc72285d12b4e4eac71e87c101f604448e282e90bfe390c0ac93ca81a300dc04c857b09e250ccaf580d1112a225c02b94f7108e1edc132811f00f504ee29c8013027608bc130c913002508be2c986d9068211fc8ad8e451a1e15c4a6685d10cfe112417485ff08de390c11f9540827714e4009891301a30d0423f915b1c8a343c2b894cd0ba20c349d586750d0a19fc3e280a90921004e00980d102760094760802508d213e209dc13b01a23ec20abd45d0f8241cc67986750f7a21e40639677298104ee009853511a1034609d80d1002614d4012858d00fe3a540ab8b431c61055e36d8519011a14d42bd8173237a50e209dcaa1002503462bd80130a6a00e408e402b8362019a009c0130056009476c402b81a2004c0158fdf027609b473e413b9f624eac3e1905b100a0c347ef8de31bbe00942bd851904c2019c0dc865b2b8e1b6409d822f0b7a055cb0b8f5c845f43f42fa86850cfe178489a83670e21055eb3780450b7a173431b87690f421e6425984db0f1608bc81f91e324f60794353869902ad09867d893ab0f7a40c4a278f27268a07940b987c320b621e4785830d1fbe00dc2bd81bf0bfa17fc2ed85bd28f20984a7094150c6e181c3b88f5d0f4a3b3a130c59304c100ae00980d1004a14647c88e7d0a72015c968802b00cd09b602b85390af608660df93e50d56211a09dc1e3064a2daa068c0131fa5023e0ba816d2155004e36d808f002611645b48e890552187c7068e071c164b148cc88950f8247143de8879205e40c43e288172222441478582ff006e00942bd85190b36086403381b106b23cd4068835f0bfe09b42de868f0d5a19d4368813b0aa23f946f68f6d25c2088447a435fa58a38345b48e891c121f1488882ff004a05bc0bb858b00be46d40f3808701a5))) (q (ReplayFast.packedGroup 6 0x8cc0548007004a0c7404682d30872442a054c007004a449c0038025063a0d0423e808d2d82135c16980431ada167412d94ff082e2be460491a106621a04343903f07c61c4408c827e8057050c3e1905b061e196c0544025800e010c046802b004a04ac16d8689037a44b47e5417785b605cc091849f20a104ae012819b005602340038519060e109434491570ab206fc07d81bd036241dc03387bd2b7640c416d8173200e127c86c91630326065c0f2845f268a3cb2012c0250056001c34482db011a15ec0b9900722c60bec052812b0f79009601580070d120b6c2128025011a15ec28c80670d621b64b488fde804b00ac003808d0af60c1c05287bd206221e4012805b268a079416d868922ae15542ac92d882770c1c05287c320b61f14882817f07d9009601580250af6023418380a50f7a001c344812b85b621e40b99007009e079a012c57b011a00ac003868921fa16f416d8425060e02948cc889528461f048e287c522221b6c012851900ce196c01a813b0256017ca3f903b1e0504ae34482db008604aa09dc0670b1a1a248ab85590aaa0b6c1438da7008604ec08397090f1a083c32a413b85b6010c02f812ba2264c2c356917901c709ac34e402b811a001c28c813b01c600ac6ef8dcf037e03ec0de81b102ee3f42015c0e3025604ec04680070a320c1c01582db037e03ec0de90770f7a40c49a281e52ca63f8c0b9849f0fd1038e095805b0276001c021808d0a3214d4747802b042e0b6c0d280e30d92112c679412b83f604ec046800704ca09a4add8d6d1ad603ec0de812b1e5109a609d808d0a3200aa132c08d000e009414595bb037e3cca0fdc13b011a001c2bd858d0a3214d401c807f023a377c6b381bf01f606f40d88f2502ef07ec7e5413b811a05dc617813b1fa509160b98269024504ee0bb808d185e016c00382db008600942bd85190db60c1c05287c50f7a4664882903110f2225481b934528460ca4122861f04ca04ea134c1d5099a0922132c173065904ee0f280bb0b1a019c005810726e250347068f6d02765c22122c57b011a0c1c0529199112a508c0bb87bd20624d140f287c320b61b6c617800705b6010c28c824500ce38247fd8e0d02e6096c803963d0bfa17fc03185e10b7a44742ec83ed219a1a1ca088fe484c353a480f4245811a30bc32d8ffa82ef091429a8fd3048a14d4003826102ed079e96b85fc82ef02341228535000e009479a86db060e02943e291110086017c16d809302de05dc70681e6848b02342c68245011a001c16d87c71ac24b4a130d5bb1e69091636194a284831b6c1838bba8467456c03341fb8256019a0fac0fb2b6a019a09dc61325ed04ae63d812385b6010c0b990072852018c26c83a5080d038e04680390a6a0264003857b09e250cc9f08cc9112a048c9bf40dd860629e2046c12b004a3b9c046813b01ba038c71d40dd83ea023429a800705a6037436c8f190d5e19d43478647007a49d206ec1f501ba023402d85350c1a001c9d6836d064e4d3a0fac0251db2037409d808d00b614d430680070af611a4ac593ad06da07d444a83270aaa15848f5863d29d244e442a908d03361da476f840905f612f422841d38eea18f2046c08d025704ac06e408d811a009474f408d873a00942c6853500fe023402b813b000e098c012857b271e09043d98eaf10f2532c9b340dd8276085c28c80dc82ff11b49aa413b83f6187c003813b05aa009428c80670af610948ad8ee702fe38ec01981d31d3e157436c84e904d25a040198327206e1f2c3e6865f10de1edc43e88c70a0e50c4a6088d7119d074e01281d283f70094003813b05aa146403381fb0db25a3c77380251de6456c71d81d31d3e0d046ae8d59184107ee01280070a32019c09d915b1c76074c74f855d224e3b9a09dc51900ce04ec01284691db2001c2bd858d084a3b9c29a807f2b163a7c449805b10f2148c2ed81f50bee2d0c71d41f58b7a50e20b4c607210d04ee0128ef308d23b646af8d5b0a32019c003857b02d23a7c02d81f50a7214d471d8ee700860b6c0b98689260244b4803944d0b7a175476f8063075e11cc35683c910f604ea0fac0251db23bcc28c806702d23a7c02d8469000e15ec2cc93ad112a0c9c0fa84711dcd07d66af8d5b00964c0404185bd29d211cc76f4169804a11a476c80070b1a01fc773930102d216f49d78895053e11cc75795b51dbd074e6ad833882ff163428c82848277487c119412b884a001a08fd0fd0d7249ea046ce3b09ae3a7a013c1e50489004e5a99344800f00940038ecd0026001c28c808d004e047c10b834102fe074a08fc1f5004e1464003808d00260d040fd80251dce0d0410b802502561b6401880570a7215ec27884e92d46047c09d8ef30f6a1ecc8188391206e06a4303828102220c9c3598313248107ee23f8525073904ee03d81590e161b84274879f0f1604ea0fac0130a32001c04681d3804a0d0423f83391d3d05fe018853920ae21b48188879268a07d4310817f0c1104ee1a0847f00f601f40ac82b30bfe492478c412b813600c402b853909e235a42a5873b11260dd41c7411f8dc207ea013c0130a32001c046802522b638ea003c0070a6a01740094007804e55940098007004e3eec08f812b027639c417081b900b6085c005857b006a442cb4892db0f7a1b640f2887904d9) (q (ReplayFast.packedGroup 6 0x3bc4064830720063e447fc945d0f8241cc91485bd268e2abc2038fc481933f7421c819b26762434064969f1de200d404c8fff1e7a3ddc18380a709e215fc30382432af61ef2064cef11fda10e40cd861f26762434181920f03c21ef406481fd206221e47138fff1e7a40dc3b8805b0afe0c9c1528ff906b2155490193fb0f16176c2f085290d1e478c08f42a58c3e435c9148675054a1ac221cc4451fda10e42b086b30ace55447ee914d1de20c0c90787c5220a388c3b886d505561efc5cd44459de2138486681e52d3e4f943de902f24ca3dda21ccfdd1fda4cec4868ef10606070c90787c510b6090c3b881fd235643342048b108487483c3de9031006a02647ff8f3d1eee13c402d9395048510d600390008867001c776442fa6b602921ecc0071da5061623f836682d701140b583d707b205cc0c2440d95765172205c4e1062e1e0212ad63b00cd094e0b9801d200d056e3df86ae807f04440ce867b073e2c5c9e7844d04a609540b1815b081a102c01f880a885b0b6c5b742258bfa16cc63b83fb24b608920fdd21d16e607ec7f041699eda05a47f2431d80660c7429d910929f1108614b86ae881f096c18c918d0982156c8c792cf094a554c35744078cea45021fdc7a109461e621eec3651f8d0f6e0df85df0b8649521eac5d10ae2074c5ca43678ae20d9a1e4d01f22710e760e1839c87874adc3d043bf8d4e315435843b58e924ce43b183f900050e962e287b087430c041838ec8873b4d541f686751b4104ee36d81c302750db62b980ed06d905b60b685eb0bf90e469aa881900090e3e02182db00c90de627693ce86db455c29895a286cf53342e8925d0cfe1a140e98b930b761c421b2cbdd268d0d7e09c930f0c690d663e287c3220a416ca73433980720c1cb1894bc866f3f041cf8fea865b03ec77981a91d5d0c76019853b1b2d0bfe2998e1a84ff4a94011827e8287001c7e6403f807e0e7c088814302710b8e33a921283eb00dc0fa42dd8bfe5a6485942bf95b22c2421a8acc85771784887421b8c1a086a13fc70904fd06ae39f81aa856b161c89841d38c22074a155c16f2c790a7e077842c853b02641da41198c2a0462144c3950ffd0a1e02582dc850b15c42eb4281a5122dd213fc6ff2e0109c61fa9582823304642f7426581f60992136c0671f3509a626a84e702e650a2132ceeb03523aa2032c065213d08ce2d9925a8433457c7f6415782ae3fb20d5c72b2145055e0d581571ddd07ee8918f6683eb0bfc07f41eda42622f4a1741e78b8630620d7c30905fe3f2a0d2cb7f1f95065e87c900682ff08fc2fe4157835e3aaa0a9c0352d25050e2e085c7114905063df95ca8257408c9c48f46815311ecaf1408d8fae20441ea402580664d442834007800e02a4212808d004a0de409580a9000e449c7ef412b804a14e42bd808d00ae0862012c0a9004a001c2128e930152001c89380251cfa02a4003804b0d12144c2ad812b011a00949f287bd206240dc19394e9037e1f0c82d90170b7a1b6c1f68e84825704ac003802501521094749412b800e02a489380251cfa023401280070152012c344851327ca06fc2bd87c320b6405c2de85590aaa146436d969107da393469c8d3500ce3a1410295512c22564c85540c5a0ba0fb2054c08d018a050c0a09155061e3f9428c80a9018a14e4046837902824554187812b02a615ec2cc86d9005a459c2cb8e4f00ce055c00384dd02fe1ecc8189037064e0b54b62417f8a3202a40628539011a0de40a09155061e04ac0a9857b0b321b6401691670b2e393c033815705f6015c30f800704c644bc03d82b307ea0dfc19390370f9a21f4a6082890cbe2324410415785d23f2a0a0c08d018a0de401680570a72001c131857b028104ae2c6808d018a050c29c80a90af614648b39155061e04ac3d987b710f2225c9f185990bb61b0c0ab806723be3cd20abc19f1e6a3f947de8f6c825702340629155061e459c0a1800702ae04ac0bf88eb1e5105fe0958007011a03140a1916722aa14e402b912f0566055c17d80a909ba51946b6878101f504ae046812b0189055e187837900ae14e428c8f1f1f964b440fa4153811a455401680570a72026400382630af613c44498897206221e41ba87b7099623f20a1c08d2d8203141bc857b0a7202a428c8143112a54fc2cc80670db20ba48a381568287023429c857b233221bca2e8cf30d92595a095c51905c503160128e89004a02342bd853500725b0408e8e7c815302a409581431ff6054c04696c10a72001c1318dd91bae3a3c0628ab708b5054e29c8b4282870234054812b037e14e40469167108e054c0f6930282570094046812b1d0e15a402e808d007200942bd811d1cf504ae05480251d120234b60808d185e04ac818934503ca14d407d851911f6019c0e18039000e15ecb29811d1f9504ae29a808d10da224ca678629206902a60a18ffb011a04ac0548341037e054e046802d00ae14e400382630af6459c0a0c7bd0f8221e43db93e3298244bc03d829d07ea050415f881b11a6424c9d0412b8256050e05496c1011902a6012808d0152054c0df814282a73f441bc8e86828702a4046858d02561b0c423412b804a3a22054c08d0af6163429a803900fe047494d8f24804b02a401280070a320c44169804329fe4684370868702a60eba054c0250a32) (ReplayFast.packedGroup 6 0x3b9c0138e89000e3fd40df91670f7a40c40168f350afa014468b92db064e07948eb91fc804f3a24013938b0f86201432d800701c23fd2013c0071f32039c091802683933a2479a81738cb6058429f84b327ca466444a87c10f6e1ef4818803500a215f468b80792a4e0c9c92f4027800e3fd47b680271229048e0fc8ff4823f1dc4076c67b268e032443a855127cd03269fa9346818b01847c8806580c2031407680c900ca0ba2064c061018a01940768ef080cb047c06480650305047e7ee80c980c2031402284850246001c03080c501da019421380c90db20c1c08f8265014a1ef43e087c31f8240bc8e2905b2002243400392290b7a3ce401b800700e607d41f58f72824701840628045019201ac0b9870b03920b6c80386890246007c2668207282243320e4c061018a03b41d081730e1624340328045019201ac08f80830486400a076c0ed15b90316062806580c2011403280c8818b03147ee8183800e3f620bbc587091d04ee0e18303014a1f143e1910520b604ea0b5c7710f8a1f0c882905b0a1a472a09dc1c326aa5b4c1f640c580c2011406480c500cb019435186a5226615548ab40c58192018409d80c508663bc209dc0ed203a1a9491a40c580c203140038feb1f2204ec21a40c580c20c1c04f80c90db20e9c7c881731fda05ac16d90070d124c0402785bd043202943de8879018a17f496b8ffc82d701847c88fed013e032436c9229043216f41ed80c520050186486818300c23f3c003933b1f990186064806b00c205ac0c18007087205ac0e481fd000e05cc38580c9030601ac01c81d5200e09140bb804f03ca03ec1fd836c83ab075406486d926763eac1868224839305ac0c181c9000e10e20e4c17302d6060c0e48043085a001c1208fd6839305ac0c1800704ce001c99d891d1fad05ae0fe81831e463b540b581d50072060c6ea80c900d61b640b981c91f5a010c803824502ee10b402781e501f630a47ea41c99a4e07220b5c1831fb63b547918dd5019207f4035817304a63eb402181bf085a05dc9ee8fd51eb21f0c2bf92e920b605aa129c1831a4e542a0fec25303fa060c0648173071e0ebc760804307b10ebe74b857d0db250f21c7c1831f960c3c6594267a6763eaa129c1fd030614d421c81730a6a094c021842d1fb1094e0b98fa728ba1f0483985ff0b7a4d1c7d841fd83063f720e4c30d0819060e0c181c903fa0b6c021806507b907f67fc81c98392060c0fe825305b6010c03288e70865094e0e4826703f9072603f81c9030607f4064804304a60b6c0328269800e3ce2129c2db008609a40ea8317225a1dfca2c84e1090619d42de841b04a509a616d80430db2019401c830701fe00e482787bd206215f416d8007013213bc30f821702e648a4803849f0b7a174c958804f155e197c1ba945b018619d44638329065638647b981ef28fe20341f283ae839307241c7818283933cf418381c884a703ec93c41c9830607f4064806b28ba1ef48188fff027a4d14713832703ca0914a2e87bd2062032416d825b008601ac7138fff268a07940e48173245209a42e585d30492466c31c901f0f39072630981c904a6064a1b2c39f037a04c20c1c18306ca0b721eec0071fe90d960fe818306ca239c174436583064cec0038039060e413c7e087c120e60d920c1cff903fa060c133c8e71de1060e0fe92290b7a239c1d09669155d02f61838aae813b044404e81390306099c05e87aa83fb11640fe4359800e3fca0fec90d089207f416ec00726763fd20fec1fd1de611240fe800705ba010c16d806520010b76574945d0f8241cc1ee41fd83fa0ba422441fda67607f42248007037e177c2e192ad0cea112c78b42418bbe19d422541fd8892032499d86d9007201cc183945d01fe1ef43e087c3205e471482d81bf0b86090416e845b06b207f48ac95d688b7170c0df803907d5090618381c30ee2550c06280392056454c28082408893112422cc0c900d60186615806101da48d4167817300821c2c22e44499ff23bc491481730bfa16cc2de844924b6112e0b985fd05b6401c91485b3191651fa224c44903fa3f1419692ac889308649568fc487b700d496280a1037e3f0a1ecc42d07b10db65e5804302e610b40038f20854b15ec29a85952b7d089633d840c82d715441ed90028193032411282a506da05cc385816b000e385a222c4451e090a961528224888b2dfc7974225844a101c0644439a6763b4a203c00726763f62112c0c9044a0ba699d8432844b03241128007121a4cec79c8f912676001c800857d26760c1c36d8073027600d40df93e529c21f143de87c10f86441481791c520b60ba41f5800705ba047c7b943eb8c0e044493290410c6a04cc09c84c907d621343f193d285d316f43138cdf21f90b760038fea844b4cec06480071dda0324003933b1fea0b74174822485bb0c1c01c80c926761b6c16e8217074e091c32f88c7120648a42de8aaf0cea4f5c3588c9105b60c9216ec61f044907f60fe87a4844b05cc38582dd0dfa05cc91482ab04490fee2be92da86b3001c7b9416b81da05aa064c0c906b203b40b9870b1c4605aa1acc0c9054b05cc473804124520aac38582dd0dfa1cac3d083fb0f7e09a208fc1fd02e61e92064c0c9023e3b547ed82e91f223f3c7f6914b245216f40de9307255a19d48a08fac823f))))) (q (q (q (ReplayFast.packedGroup 6 0x22248f781f91f0a0794ab881b71f9507f611281fd02d2001c1338fd8844b07f40b48027000e4a247eb41fd83fa4c4c0b4802703fa001c7eb857302ee376c024857308fe492a0fec22502d2001c0fe92451e4107f60b48225084a001c146800708fe07f41b38faa83fb001c23f8ac30f7a40c468b8327030a37440fe428da48a3b4a112c169004e3f7a0b8c1cd1b3d05a60b881691d1105c60b481710149060602485730449054e187815282e305a401381851d2505a60b4910102d2009c0b8828d0302001c7984181800e15f41ac857520fa019c0c08f67039a4e5c6cf85d31f720c5489184fb1fc106060b081e9263a4c840ce81110f961f3c2de87d70fd620141648cb1030208ac2148fe0851b4c4c21a417182d2009c23f81711ff641f414041718ae601240b8925d1ae208920b8c573009214440b89233009249742b9828d15523654112428d809249742b98da9044907262e885712496580c5c74169839205a40e480271dce0a34154c0071ff63cd47fa8f9923e206c4ab841f9a50e07e4126428d88fe009c0e4828d1c1a001c4448ff4848b0914444428d800e3fcc702812284df4a1c2f3806f22c61a1cb6f85f48393009c23f81c904de10d414685d10dc20f542fa85ff0bca05e41e582df19790a36ad385d10ae2144419a80e7002a0064af990450abe15848f587790c7909be94481c884cf11fc2c485330ce64f34a4394cd0bc61a148db41c9804e11fc0e4843504ce09a20fec5d10ae24c140fe94cc84cf001c2198267224e3f02133c0071c3615c456187bd2062345c19394cd0ba24c140fec6850a22005c00c90f523361d7c5c741c9804e07249228f3e839349140e441f9803a15120e4d12700a215f40e48fc715861ef481880c303ca07f47d2931d25e63de20e4d2451de502ce186830f1f6d009e01380b31cf9070e8f1850e8167009c0c180271fa64a2405941a18d160ea2059c027034216340fe810920da15cc02480b303860c6c30f81dc838707e40d0c1fd01c206840e18f27005a04ac3de90311f164c747ae41c39d2e3a8c75980512dc5068676c8f2700a200b40df92f303ca0fea070c57d1e4d009e0708027014b001c7464027804e0384944847f014a39342c69169203a388473886850cfe16f49198e670cb6068474284f71cbe181c0f482af2c2d068669c8573061606842c3848f0d6611e2052c47f03fa38ec2c68103014a34e47268e6703221b642938e7127561ef4818858709be0c4c1338333039106462be9690814b16340b981031d0a38ec0e1830f014a1f0c82d87710c3e399c32d94b90b7a4c0473881e3032107e62b9847f03f1099e189837d07061a8ca16852f219e4022132c04f25cd094e0f48342848b1d0492141fd88fe05ce2c392870bce14ac037817302a3081cb3d40e181c24a2407080072896009c070891300ce105400381b927161b843e1880505fe11fc8938fc1061a0cd42c584d305523c6465e8675079646145dc876903ca54043d040e1804e07f40708151048a11fc0038eed1abe01442be85870bce05cc9fd81e52b2a3aba122d12708fe091401680510afa06fc96d81e50b0e14ac0b94245800e187c70d8fc127561f0c82d84e90dc254cc3cf87690eb606fc26982450b7a41fc31a969f0c0e3dca122c5f50bfe17840ba85e923c62a8a120d0ff2e19054601380e108fe001c79c8d79024503862c681fd020611fc07081511d7e019c0168db100a215f40df92db03ca05ce921932b0d2e47b430b927a82a3001c0a881731dd905460b98b0d1d5e357c94386192486179c037806d0d2e1b8415a90790f4217d42e681aa81c316340fe80e102f6040c30f81a903b6054478740e1800e3a7c7828f0f1e72196c0b080e1215907f691981fd08fe09045868067009215cc6d88587203a38842e691e32692185c3b082b484833c3c32d802f02c238842de9617261e4b820fec47f03fa0902121c6b323f909060038f73009215cc6cd82258106161c9a441fd809215cc23f81fd00ce36c4041933683fb00bc453847f0cb606d421b816103fa3fac3b88f3900a238842de94b91ede089445b88bb096e0e7c81887b728b601e414d882516f508960da842b297107f62b981f99c4205c630c85870a564c9a091c6e1024502c618a939d0162156400b92b882db0b548c440279d12009c0b8816d01e6098c0fc8fe506160c5437084e9070e0e7ca778aac83f3001c7fa9335240d0646131839f038206420b6c47f004e44040b882630c3e07d40038ff51c1a4a1c036806f0dc205b483c820f28e61e820b8c47f004e44040b880071c1a3eec0fa8ff5008e0c7c16a92870bce007c14690d325ca0ffc2fe4171a20203cc7dd8f35063e05c483482c10afa01447b6855b0336181c22741f59f323cd45868f6c83ab1b840b640279dce009c74441c98b0e0c9c198945b009e14b42f883bc82474a1c2f3812282db541c26985e723da53d42fa861509ca31dc3d0412380de17f42699384804f009c23f81690c3e16342bb80070c3e38347fa81231f32161c24786e109d21e7c3d0878d02da09bc3c140279d1205a42c68027042e040c0e44027800e3fd40b4802708fe383479a8fbb1f322b0c26e83130f7a40c468b86e1064e243c0b6879f0f1a40220b4c00725123fd2091d38b0f86416c0dc865b000e3cd47fa957102d203860f292f2804f) (q (ReplayFast.packedGroup 6 0xd049448105227a1f0c82d87bd20621f148828307005a038436d81230096109421d8559030615f4b4e9144830735d40b981828247161c295913d0f86416c3e087b70f7a40c43e29111220a0c1c01686db248a4a1c2f380150246002c0c1857d228a079412091ec83073cfc78781b9092a196c2a38549241a5072091c1731b9235d408ec2b92a6e12cc08e40e18032001c7fa80191dce4a2400c802701c200b436d818281c30064013928901c244f43de90311e6a15f48a28d170bce5b240f2832721fe194ca7483c881c300640038ff50032009c1a0858d01c2042c0918fbb0db600c40c1cf351dce3e642be84950551048e9e18fbb064e1b6c68a8ee681c3006401383410b1a03840828fbb1dce0ae436d913d0f8a1ef43e0911120621edca9b84b31e6a04762be805116c64512070c0191f7600647738019004e1b6c1a0858d1a2a0c9ca8940c981b64672058c619090d01be2be8e4c803301bc0038e8d0162048c00c82811c750066091806f01c200640038e8d016215f48f7928703f207940278c251d09006600c80b100de001c7468281019102c60378e9301621b6c091811d01c215f40378e67243a2dcc0ea8e84816302c408e81830a6a048c070806f1cce3a34943804f002207568918e5e8307048c03787051ccd048e003806f1a6a34e474692430bce1a6c2fe9385040e307208ec0e10afa01bc0528e3b1d26032436d8039060e52f412395c70f7a1f043e18e67205e471482d932b2d9216f472f832d02d60faa070c06f0b1a03841a0807f1c99038608e80e100de133a08ec06f01920292037c06f02461b6c0c1853b0db615f4019811d161e001c7e0831d0865060e2be82588247060c037858d0682048c03f80071e72001c0ea860d229a002c29d928704ce013c78792d11d3d060e037858d0682048c656858d068201fc29d8f3f1e1e196c572412380de048c2c6834100fe001c0ea860d229a3ce46ba8888824701bc2c6834100fe060c79f806f0b1a0d0403f8007161e1b6c29d8f391aea35e478e96c91e0a490c0918697035207441918ba50d4609ba0c1c58d00de0d0403f8f3f0a764a6c74f4169803a013c973916082475b24222411985462ee2064c0b101c25a1400c806f004e3a4c9449287009e032401e92f303ca38ec0df83fb1c99032671d803902561ef48188e671c9a15f49b88e5e803302c4070847f024603cc190920703a24e742ad801909ba093c125914f040e4b049c240b180de029405880c9050201bc0528119019202c4070806f004e3a1473396cb1c9a00f40d991ef03ca38ecae183fa823301bc05280b1049a03260378e93004e01bc07080b10192046473391011d0a39342be80071d1a196cb3994b9116e40c49798265250d04660378e93016201bc0138e851cce06ec32d8e3b280e0c3c3b887c32332461482d88952b59032603780b101c2009c064811922023a4c29a8e5f1d1a39347339287009e004208cd1011d26393472f97191ccd032605880e100de009c2c681df1d4205a408c810301921b845444119804e14d403796248193164c54240b18162038483e802701c202c4037847f09c6032408c84e31a162222064c4ff0b1a091484840b180de3a14070812301e603240e280b0819301bc01380e102463a4c3b880f30382397c2e18607019218d445b902f208210245408e708247009c03780e108fe05a429a812282d3017471d412389c6342c0918e348233001c02e8e3481c339f4037c1fd02d201bc07082810305038603781690b1a009c03f80330a76038476c81190b7a53443ec9073112e520c7938e4f1f1504660fe860d004e05a40c18587229a3b642c6807f01c201bc084853b02320a340cd822504e90a3623f82790c821dfc3bd87750e2233c414641198b0e18342f694ab0232526c8588650851b0c947d38ab284eb009c0b48ed90a76066c9ee92d30f8219d47bd4225a93a4f720fec06f02d2009c7ef853b0e0a3e2a037c169004e001c7ec81fd0b1a01fc070806e83fb16346c3406f8bce161c23f928704b201bc03686d90a5617f488e966d270906169c285f882e306b43ec416982d244040c2416982e205a40fe907d000e0a0479c41d58b0e3ce20b8c02702d207f4003907d0aea14ec140806703aa4c7c7e081711ee507f601396d71d3e009c00396d702d23bb48f785e703f905a60c2910102d108469448fea83ab15f429d867b20ae115c43690732062225c108416982d2061401381d50a7608943828f0e844b03cc2e784e91e0a07149bc41d5804e06140b4822508fe0a34157853b09fe09d42be81d484eb0b54019853b04e90abe29d87051f010a362be853b09fe415c0eac86d20e640c444b91452b2e07940ea8066844b03cc019853b062a2b049364169804e06140b484351e7e0b5418f80330a7611fc717928700de01b48b192430cea1a7c283886f20f208920b4cf3f1f8e001c33d816920010966019853b27c2422c12c422580a21ed43e5943111e2516a0fec5fd03ca05643e44185804e0614b6b8432830b4a2401396d7030a3a7c16a8f190cea05a20c2c0272dae10cc94480272dae3a7c766867b02d3115c2f38904804f05a40fe80071cee39d401381851cf507f61128169004e07f47e8814308fe373c133c88905010896112816903fa4a240a1422583fa05a40a180271fa23c7c7688dcf08fe) (ReplayFast.packedGroup 6 0x3b846ff9613000e009c79880ab03f5010600c933b004e050a008c019017203bc08e806f003202e40778041068211f426b802b004e0b8430e915b00ce410c0488701281a5c240278097082a048c33d81370a6a03b420f80111dfe06d430381ec8023013c00884171ec103b63b8830b0376170c07641378032456c07780410c3a10541a0847d05c25c24a06904300ce415c42e887320e6416c44b95972ca2107c09b41238032135c38285351e2e004420f8f4a812f0064077804105c2024402780270e020d0423e97092086025c0ac861d22b6019c09181770a6a05fc20b8fe882ff006407780410c3a048c04b8159084e0c2c1cf838882ef006407780410c3a415c436903102ee05fc0e580071fd105fe00c84d702fe105c796417f8afa001c9b88f7082ef415c439908510ea205c33d830b06f104de00c80ef0082187417084d70682593477f8321054a1b646994123800e3efa037c019017203bc037811d863e0a7c168406f803202e40778041068211f426b802705c21874055811d000e3ee46ff8f3122b65c240338091281a013c0088f6703961864107806f03320c2c252849d1b86147208ec019017203bc020861d0056038601383588157009c2bd857d1e6102968ad8018805700ac05280b90156163407080f88157163407c807f0032041499d86db01f215d400c80410016183403380071c363f0479c867b096a15f4aa383371fd606cc25e80610766048c0bb81cd1ee607a4055935d023a0cac1948695230e1e22055c1370156317434f8c6082ef146c321413795921a7c56641238aea01043068123026e02ac62b8c610f2a319a09bc64317121e445c64123855637ac3c68ad0823b317c5c380ab15950416203801881f3006401382dc81c301fc00c80d3a052010418c9545034d02e61748018814b00c405240af80ca17fa052c0190aa610ca037c027000e3f82032c15906f101862e9964e80570064013858d00c203e400c80270b1a12ec030402780323e440188435000e00c42c680190056135c062841500ce3f6436d802700ca3bb2013c6db060e009a032c0d90ae6017c022915701221a9457e402b806210d401580190b1a00c4033915b00c900ae0158031000e3f6479c86db0afa2dcc90e8f731fd6448cae48eec805700c400c80071e7200ac98b8eec805700c4003801900563fac0c886d905c20c4c48783311979009eaa69199112a196c2cd85470a92009a018d33b0031009e00c80452a9a06e4a094019803200c47448031017201bc01880a5006234d401381731ccd009e00c8027015e0c1c01886db2b8e491474940b98062001cb1240af815e001c0188e8c815f02bc0188e3a815f02bc0188d3502e502be2b9858702ee002c80e8e210a564922041c7692c4100c606980af0b0e00c4070852b24864a24240869701064c049228019004e356c779817324f63afc57c921d1dbd020e00c80270db6034c01880af251212040709287009e007c00a92450b0e14ac74f8d5b1d9a3bcc0b9808306020ae475f938d161a48741938eaf026e3b7a018c0af003200c405c82811c12091205cc0af248a00c60578031020a006401383410b1a179c92180b9023a04240bf840e823b0c640238a81016a156c8d484a52aa502e6943801f2486179c023869f0d464cac2fe829305220c8cac84031815e041408e9287009e007c00a81232d92179c00c80270db63cd47fd8fbb1eda0c0401882b90c0e2b6c19381a9022202e47f28771073e36ec1af415d86020e4205cc1d10636597405c4123823a041400c80271e6a3fec7cc857d08c207d208ec105015e00640138341009215cc2898685023a10c40bb87830bce490c0b992c70d3e0f442fe833f2da243fc11d87a0823b012405785730a2619fc2c3852b0a22002c0bb927a820b4a24057c0d3000e3bb400c80071fea4c4c00c80071fea02bc08291690032009c00386db20023f0418082b9203a10c419b867507223faa082c019004e001c2c6826d1e724004028857d002248747b984f71fd503fe24781c8815f034c0038eed0032001c7fa93130032001c7fa858b0032009c00386db009215cc8b4901d01fe081406d82c32a0e53c483692bb091e0b9c057924b00d60afc6f440ff800e002c2478e1b2495034e00c8027060e00b482787c5220a027c07086db01a615c4a6685d10cea0eec98240d38b1a027c00c80270682034c0828307005a413c3e1905b0f821edc3de90310f8a444488280e10246001c36d900104d20144a2d80ff064e057420a811d1f81057670b8e1b00960e740418135a9d23faa069c09f024603840698689202e012c28985590032009c1a0858d084a04d4085910f0be608142c5959324fa19642ea85cd060e00b482787c320b61f1488280070db6385c800839d042255443c584e1052e1c44124825d282104d62de8019004e0c1c016904f0f8a444436d813529e2081488783270be64a2c1ae41358032009c00386db0b1a09b400390010cb604d2069c09f01c2162c00c8027060e00b482787c10f6e048c00386db068216340ae826d02163f0468a82b9064e034c02791a282bb02ec89e87c10f6e1f1488880070db63f0415c8d152a6e0c9c2459655003a0054027827302ba4974800415d87e2085c89e87bd205e001c36d813b1fd6130caeb88611ee61fd40ae81f724c9048e2c68019004e))) (q (ReplayFast.packedGroup 6 0x3a242b58d35025a05cc746412d837e21e4818803509e215fc02d903728f20c9c2ed809b0b0604b43f941f1a87e08fc0f8856d1d1234e4013c58328fa009cb8941f1806a59f474981bf047e02dc7448d371cfa15aca5e83070f86416c0cb887f03e207fc88b86d92e2507fe2a886b50d6e18d42df83a483e31da43b88e850dbe07fa096d02f0aa21acc0588e5f022204b490241bd82a61f0c82d81bd0b86177c3b881f084f7102c07d423f847e0a648ad943f04f50a6611f81292cfa39f211fc34105960a64a1f8e93294a08fa168d1b90af108fe1a082cb053250fc01a94bd0f7a40c4749856d1a6a34e4746934503ca52cc2c1860d023a194424391b90bc2432c2ff823f0eb90a661a082cb27ca1f0c82d87c52222177c33a81bf0b8602dc10b943f1a6e0c1c33c8677053259d436f87690d8e0acc1e142cb818a04a2161c4d7025107d608581f481030314040818883eb08940f184bd14fe41bc53641b98372187c04f830f0ee2553421787c50f86079442d905b267a1024228822303e90b0683f8e20845f15ac7c881010b45029611285d10ae2109428780a5257619d4117839f000a01dc562406380c6069a15fc8d5222e21043a888a4857750fc06242b58b7a19d479b4021844a008418280aa855f079487242ab9ce6440a154c2092b2507c633c8677053107be10b809d8a6e49b443688792792176c2bf84cb10ee1eec43990850066014404d84ef06ea40bc81885c3269a4d1481b8cf528620a7c3f9860103e207bc14d8165022206a435a809d107e095c93f42a596fe0b2c26e8224853f4d1481b92d5219250c20f5c5370afe00cc0b0910327061ed43d981eb10de40c443c85070a0a40dc9e4836f0cee0dda14cc6370c6a07443028603265d0a5692d85fe833b02ec57141478a6e3baa090c033297a1f043db87bd10f240c41838051013615fc09e934527920cac1948147006613bc1ba8879060e14dc94f80c70a9a50d42658121057a4962009c111033a07a400942918bb64842147c56f01ea530a146c06f00960e02020c123044a010403742858ade104a13dc0c5015d09d637d925081e303c410742699ef24b7480041c79de609a47bc81c7200109be7b98307085d09b6779841d1ff509a61838ef284cb034c037425d820a4b7407641f58c9611b4a5c41a3834606e40fa40b18b0602c210dc00d1a41073e23381988237073c2a2811b043504762c1848e81df03bc08e409d8076027201fc30b007d096612f92c084ab185415d424f82f609ea126c70b06c10926b1a828e848f0a54148422f86122e843e287c1102e471401bc22f16e213b401b400b837a01745d092c9001500de01b8364848300346a64157994630541aa8c9c81ef160437180f6800f001c0ab4219800e086211dc007183d08d60038e24844b001c7f64211800e3bc2107c0071f4507f60038e2283f7001c71b41f9800e3aea0fac0071d5507b60038e2683bf001c6d241d5800e19720e8c0070cc1072e0038540834f001c29e4197800e150a0c8c0071fb9060e0038fda82ff001c7774177800e38720a1c0071fed04de0038e008263001c7fc4129800e3a42091c0072005047e0038fa0820b001c7bb40f9800e3d62076c0071ffd03860038ee88187001c7fe40b9800e3f52057c0071cf102ae0038fac814b001c7bf4097800e3f0a048c0071d9101be0038fc480cf001c7714065800e3b5201cc0071e7900c60038e48804f01ac01382350251009e0359173050a1e4497d4019837a002a008cc07231d002e1cf8039000604c4280800f196d001e018800701f200642c68bcb1e72004404f80190b1a02ec2be802706821b6c18380c5020e0194033841d0f7a40c403795c72c76006402180bb013e0d042c680c5020e002c003857d2002386c30682db1c3e5034b84804f01864dc40f292f71ee501be00c80bb013e0d042c680c5020e0952033c011004e0064032806f0176027c1a0858d0121019600c933b0022001c01386db0b1a00641a080c501f2019c2be8039048e105420e87c5220a205c3e091c520e60c1c05d8fc11c3235cc33d95ff268e0ce435a86b70b7a17042e385ff00ca56da048c0c5020e58ea031c8870789009e00c933b00220244031801905b602ec04f858d018a041c01380071f9a3e1c6e8804308fa15f404b945d0f7a40c470f9709281a013c9b880c31eae0794ae9409780320b6c05d809f0b1a03140838027000e3f347c38dd1008611f417d914b15f2468489687310cea1a040d892790e2216f454e90f480c7024400c82d300860c44a7f91a10d0e1a0416986e10d5e32f480580630532065a048c0071fb20044003806f00ba025c36c859301223f0433d80070bbe4002048c011000e009c00c8fc101220c34b4292bb066e14843d08ac706e6316a04bc0a500ce01bc01c80070afa125480080a500ce01bc0038fc1061a4eac33d8aaf0f8a1f042de8817238a5a140578fea8123358c00c406f800e009c7fa40418616170c0e0811e80570a844064011803216340158011008201fc99d80b9020a001c03780911e7200642c680c52676019c36d857d2a4e225443782db05c644aa048c58d00fe024400c933b04d102462c68019018a4cec03380070db615f45b9921d2a4e225443787dd1f6901be00c933b086901062c68019018a002c013933b00ce038402086db000e) (q (ReplayFast.packedGroup 6 0x10c33b86790c0618144474023a3fa156cb89401d80460cac19480b722161f0c40287c10f7a21e481887c510b613bc0d8800b006a027c04d8307003a15fc02d934500b20794059927923c219dc33c80d1014a02fc08980ad0a52177445588b3115a229441888c70d6e058c25f8841046218140ea40ad86560ca419380b70136435405688d511ba210445288310ea21d6430284bf08a2071c7e396051fdd034639d80d0817f0c1c43c81b1006a029408985832ba2183432886d90bb614a486a80ad057d02ce2e385c10b86442c3de9031003a4d140f2953f00b615fc1838023065202dc43c87c5220a002c04f858300ba071c71596731c5a38bc30c95930ca219549a685db0a0214a434780ad0da21b64357878d0f7d02b635a86b7274901762de92fb0a9e1da428095d10db20ce2021c1cb0a0900760138e1b1c2e0d0400580bb006e007480040378016160c01a856d298e183408e86d92372121c86586b3260a1da489440238682442c3de9031004e002c05d90370b060074a5b9000803b027c2e185df23c219d47e08019a966557cb3a400b80160c1c013820f004604c488587bd206200dc094809f0176002c1a081070032048c2e18253020a4cec076857f027a0c9c00e91e100dd0076b028e1f03c605a200cc027041e008c098910b0f82471401b812903da07f404f80bb00160d04083805d03ca07a408286130fee089400c806f0086387c16d9709003a4bda00cc263073e11045628ac70442006202ec027041e442c3de9031006e0174094400b806e009c107812922161ef4818800b00bb4d1499d80ec80170644011813100ba00dc09482e1017e0894013820f221602b409187bd10f240c43e2885b036207940f481050c264cec076857f00b640dc193810300de0c241cf80b30015040e17081b10486040ca72927882070894187933b01da16f428085f50bb614a434783cd11ed02fe01b8129004604c40c880ad2d0a048a059c159043e055422640a5a38a1e9c099825702c620fa01bc037032201440118027006a083c09881b12a7e058489e80ed0f7a1f043e19031205e1edc40292e300f2041497981e5288a0d241154037806e008c0984037804e083c05d805d0a6e009c04f80730206014401a81b102c2442c3de87c10f8640c481787b7100a4b8c03c82b301da041497981e5288a08ac19384b30dc20e12011c037037e187c013809f0176083c01181030252058405280b3044a078c536912700de5444a4040b3804e083c1298105004604a404e910b0f821edc0b0803500a201e415981ed03fa02cc17d830d00de012c57c81a0816702941898027041e442c3e087b7004604a40b0803500a201e4159809f0176040c3de903109be0df45588ab5064e088ca2240a5804e083c88587c10f6e008c0948161006a014403c82b3037e187c04f819103ea0ae41464023804e083c129810522161ef481881ed03fa0114052933b01da40dc9a2832703ca106c09a8619234a066493d802328121442052c027041e00d4112933b04ba06e4076403782463e4409494cd0cfe109403785710ba2144400b8027013e02ec7c88103061a2b0c3e287c1102e471401b81fd03da57ba01bc571044a02940b08036813b1734b4d4027813a07b4013803501664f940a98ac30142048c112827b00dd02ce04e802700a200d43de87c1206206f4278857f206e4d140f281ff026202cc09780bf020904be0c88307064e1f1442d81ed03fa027cad3812f026a048c11282190ee208042de927b02d646941a6964a84034c04b4d832523c64852059c09d037a07fc09880270f7a40c49a281e5206e0c9c2bf84f10f8a216c3e08051006a02fc08286192b4e048c0df81ed03fa449c097806f044a02cc3b8839f08a610240cc8017045902fe19381ed03fa026c08887a704a202fc09185710ba24c140e4875f0e121bdc8cd40bf864e40bc05f41ff813a009c2718121032106f63e091c5013a07f401a80ed037a04c4b6485e7048a03ec082812302224a542fe41bd813a05ce07681fd02e504d637b8707084609fa04ec09d0b0616d40138051006a027c04d8135068206f49f287c50f7a1f0440b9031205e21e458d8e091c1a1b7cb8985590ab6080418381ff1fea13c42bf9037268a0c9c0f292030ca2176c294868f047a3db4b4f8fe5047e094412d8fbb0572598211fc2f905e612a42108324847b044482085910f4d07feb6491ed2e0e3db20dec58323a23fea09ac09d0b0659f48e88fd2817f0444303904108121e9cb448840813b160c2da8027042e1b7cb8994af0ab202fc7ef93e5013a1ef47ec902f2d9247b4b838f5c817f1b7cb89855909fe16d40138051013e02fc13681210f7a4004818902f2d9247b407d82af1ef102fe0df85c30bbe19d409a8547025a02fc18386c70c8a418a05fc5c3004e04d42a3812d0ed24f943de902f20624a6c29b8051037e1b7cb8985590b5202fc87281bd23da08f43d041bd84de1dc4b4f8fea826b009c9f287bd20624a6c29b85c3037e1b7cb89855b0ab202dc10b941f220e07941938e6d1c3247840de81351f8103feae8806b0ada160c07f41f18b064892041c56d0b0657443069305090e1b64041412f88365184097412d837e2302013c0270596456c0944027acfa08fca1f8e890ad634e40f88e7d025a009c749412d806a52f43de823f287e) (ReplayFast.packedGroup 6 0x14402780bb041e096c18c804700760e6c8c492cf0ab60b6201dc25b0632448c02382470cea16f411281bb0ee200ec0c884bd060a239422a403b84b60c648918047048e19d43978225037607b40fe800b02621c7c07781610251002e2b9809d236e002a010c04f041e014489182250ee207b40fe861f00de0c2c020839f02624074710809d0302145c33a85bd0baa46dc010831518ca09648b68c0703561a7437082f50d5e0d8c3cf402180de08941cf803b061606ec3b88191004212f42a8845527e618d2005c6830015017637084d280b3083c0948aa9020901460008210809f00040278211000b0014028800d009e0644079805901da017422382a50209017629b818902510166027805103220014b648105035204442e18607267604a4019861f250e005490382250ee201040f3835f063e0f7a028c04f000a02ec1a080510bce5b2402c803303fa07b408285c303524a1c00f806d00ba484c33a934700de44ac18c8297259e081c87f405986820aec027812880a30d0415d804f000a04a40198051042e02dc11a80ed0afe14dc936886d10ee40c481787bb20920a7caf88327208201bc18c9520809f54b402780011abe356c00280330b06187c02c8eed0bce5b24963832d1d5e170c02e93470a123b3433a815124861a5c943801f002a179c73686570ab20ec4af286a326561ccc149405d822221cc8428aa480b307bc002404f800250fc71d4005809e2c6c027800100b20844919800480430894010877103820e7c36a88e3238a204c8624005809215cc0288173032215fc8b4806f203a0c0415c8675086208943b881c1011a0e7c3e5815d000a41241a6851480b3013c0408128809f0004773952d0261010e0e293ff0b55009e166825906e65a1a00ec00d1c11003e01b95992e29002e188825b2d56108c1434001813e02ec013800b0002026c02c800f0016000404d801d24864a1c00a8e890ad600dc34f8512803b018402e910b0f8241cc3de902f2062003c005800101364a1c02792e303624a1c027829d09fe0d0410d85810a56146469b8e932ce6397c02190f3025a13943b486e50f41003e030805d02c2014401a910b0f821edc03c82b30362471495387bd20621f0c40287c5220a002c00080ad03ca507c060822b0a8e1524193848b053612cc05e856d0ad61b8c1bf82fb24861a3c15991c5006a4cac35885bd0cea04cc93c86d5001e043c7fd8e0b0ed619b400e40bd8dc65792056c5811cda1564a4640618016009c0304043806a170c02185de81374cec0004083821a09aa001d279227e000a038cbd1187a088c61a405d801600042c091d1004e017400580618002027ca1294b280bb009c7cc80010016203c7d281bf0b86177c95686751f020b54b3a4059901e049200cc035037e4a4a000c02700023e7c0138001003201647cc40198032000401386ed02423e2a02cc00b00460064039805880b71b8cae840198002009c73380010016009c02d8f9f00c2009c00593bd1f32027c05d805d0cf600647c0405d804e3e642ef805c80c30b84a3d405b80c20004081805b0cea009c03885df1f3101c602d867500bb002c0138f8b1f323e9402e80bc80b7002c01388591f221cbc7d2805b0afe00d40df93e525b61f143de87c10f8607948829031205e416c81b8327037e002c42c85cd0ad6016c2788027006a026c6d68f8b1b620c1ca7391b7047a1dc47a38f93026a106c8d2927a80c3009c0008f9e806f15acb89401d806a2b54099812d07d2044c390832e8003002c00e856b2dee0002011c56b2ded0076000800b1efa00d401192dd0002007400580371cae349469080610ada184c2c1910b0f8a046c08e91b9220a39fc865830f0105018601a92dd1cae016c2bf81b10016009c04f8e872712160c30c92db0f7a0aa40f2903110f2194432a90370bb60c9c29480710d1e4cf43718288806f008c000800b0dc6058402d857f036200d42c197130ab2442ca0f87bd0f82079443c87b70ca201e42ed82b32421008e00e8ff48003008c00e800b004e00d404f80bb00024e243e29105006e3f647fa856b2e2a02c4b8981010d661b649de8675060e1b4201bc03500024e243de9031268a079443c857f00b6008c00e800b006e383470485830c32564c32886550bb61e34294868f00b21b7c0ad40598016009c04f819c806f00d49c487bd20624d140f2800b004e027c05d856b0b065c5405897130c32541c080806b0caa4ef442c87610ce249ea000c023000200740058027013e02ec7fd8e2b1c5e15ac2c197150c32040499388588047000401a8269003a002c013809f0176094c7b68d991b3615acb8a811d0202011492540018002002c2b685830c1a4534b89806b006d00066ef800b0ada00740138035013e02ec01192dd0b0618348a6822f00c23d5408e91b90002432cb4d4023803a002c7e68dd101fd007600585b5003a003401a80592a7e4b7405f802302063a4c00585c30bbe19d437191e11a3639442c18619015a3c62081cf7d0015008e05f805922161ef4818800b0dc640dc1938022817f00747ef80270016027c05d85df016719d4052d4b32cea1b7c08086a7059e0224045869d295a17fa02cc01d0016009c04f80bb00b23f5c2e185df23c219d400c8faa80b340042e18059014902b615484d3201102968f08fc080b34004b4185de8087)))) (q (q (ReplayFast.packedGroup 6 0x5c4c03580370b5200342ad808507a60f1c1cb8395011250ac008400d868203ac006809c811301ac2d4856f0ab21c3c1e9869d284a179ca5f8e6c810b01ac2c183d30b524cec2d08cbd0112021488d4093acfa017c23f80a5287e02b404991d1235e01442ac8537009e55442f384f481275bd494d802e80bf160c2c5800e806b2cdc668822117d100963038507004a061c43640318e1a52c2017c56b00b1005e01882250252003c00b80d917960b1c0984017825200c4112802f001e162c30c820d22a2017c1bd837108360cf419d96090332005c0a0402f825200bc0608122805f08440d1803501421f043e191c520b60414094802f0b7a4b849c08221068502461a0807e806304a4060800f0062024405f8167001d024600784d7084e085c0558097036a12f404a80d903c60244181920f0f8a4444057804501260c945b240938b16017c26b80bd0126304405b9120817b162c159840106ae035c27540af817e003a04ac00f09ae02ac25e8097036a109c10b80af03c6024453f80dd001e135c0679121179a0252057c00f084e085c57d80d2806303bc05e80af018a00c403f8060815f02bc05ec0ef017902be07780c5042e042c05740ef81820316062812281af0c9c05b40c5837604a4017800f09ae098c2138217018a036405d81e3189a0c94b5f40c58252109c10b80c5001e085c37780d681a7034c00740d7801e0774069cbcb2dfa04c2062c129018a098c21381e308825202062c1b7037605fa057c0af0183003c7c880bf979604c2057c0af017b0b0c01840af83f60c241318427015e12f41cf8325155a0eac55840bb884e06bc17e8064816f084c06b40018002393205ac00103e502ce00081f6815b000472040a58002359a04ec0011ad5026e0008f38811b0004782408b80023be2043c0011d3d020e0008f2681030004787405b80023cfa02cc0011e6901460008f1e809f0004790404180023c7201fc0011af100c60008030807300046ba402f801e2f2c09894d3007200bc02285110aaa156c108800f2de2011400784d7018a083c007805f03da00fc06b81e5009e050412f8e650052063c020404f83ca003c10580418686041201fc05f067a0cec0a040399f22048a017c16f05ad00761818090801f000401c4005805e003a000c00515260002002c01d000a048a000c01d000a0004779401d803a16d4028401d807e016400e804f044a1264094401daa5a0104140801c80830204a96805a803b18342ba8583090e1acc02c803f003a3fac0eb902905923ae40208fc0810318342ba8583090e1acca8a8059007e007474281d720520b2475c8e71008316f43b483010081016e02c803f003a41340f584111f01016601f860d0aea018498981f10b0638247f281d705a100fe2ba803f2dea018201fc5b5009e04a499d80ed003a0d0416580f1097a08d405b80bb00b2073408291d50f96034c3eb881110aa00fa02cc5b5009e04a400e8341059603c40d984bd060a18342ba80bb1d7218fc3b485bd04ca1ee49a3404f83da07f42ba801d04ce03b482681eb00de576c1074021852217d200ec04f0002007476c805b04210076027801d03224c4c30685832a2a54b47e98e7d05023e2c0108fd8803b0164027931301ee00740f6826680b3013c989969501da04c42ba8059262a04a202cc1eb00b10186989813080b341f4107404f800a00040918fdf2d2a3bca020c67b10ae4d1a01fc03f00dd00ee1e58cbc804f1b7c3cf40218a6e0aaa007c1610265002e30b8761090d00160058a930009002e0028b1b00160004773400b800a003ca1f800100163afa009c5c3007a4cec27f943f0c3e1b7ca5980a50cea00ec9098159010e022c4398011197a4214975826a8017003c99d8005001613fca1f861f017600f42e181b50026484c43990850dbe52cc052803b02b2021c04581330d5e020c65e4013801e4cec0058005287e187c05d80b28017002c00740118dbe1aba007c027001e00047738011000a0d0412086e32e26453c02e85830ab2011c46586750026187c909887510da441401085490081009e00880050dc65c4c8a78001001e0d04120805d0b06156402390090d5e232c337855b0b5259f405d82151cda09f43288cbd0f1617843888687004d011e2f487392b25010602e86e32e26453c2ac85832cfa0aa480488cb0cea00ec0bc840307961e843cf8cbd0ed25a5c394878b250e1b543c18015003e0beca98403b8bfa08cc2ff402180ba1b8cb89914f0ab2160cb3e9031228a0794736827d2b261e2c80488cb0d5e32f433783cb02f20932009c0011c75004600280bb009e2b8a007c0050176013c007400b9efa0016002800b020900163038001042200141078011041e07a4303923b0fda47140bd8001042204a402c96270261004699d801301d9002e010804f041e0144891822503761dc40f681fd0c3e02ec023831904b600ecb4d800b032212f41828011259e156c05a81150211004689591890e6242dc8db8011173d002e01d969b009e083c0289123044a06ec3b881ed03fa187c020912b231219d41cd8731216e002c8db81312d56170c38f8c0719ba2ebc10f818b17f1010602881fd03da096c18c90d300765a6c023804f041e186416982c50252082408b814924e65824076842323f604c42b9946680770144027820f008200ec1cd816c8083) (q (ReplayFast.packedGroup 6 0x399c00b85830dbe16842ac804700160004a598101005200348a78b1b1d1219d433d9675052e39c2014c58304261e3432a40198796100465e4001800200640038e67002e007607585a88033001c73386e3002d002e5498128800f001c005802b0032013c014828f010e024c00e4019801600ac0038029287e02b400c808b0096014400e8537007a021c14281a4807b002c0158007005250fc056804b00a214dc00e80190116170c0b84019803a00ac003800b009601440148043010e170c01e8019241e1f04839943f2d9202b491b804e8033001c021808700565a7c8a5400b800e002c0218019010d010e014856f01ea010a00cc00b00320c1c014801d000e50fc00095cd0a6e5b2404d400b8016001c046402f805e5c4a005c01d0c0e001c10b804d02220194043913d060e4ff447a87c10926471400580198096001c02c400ba3020064005841903a10196a968028809b00a4a1f80070001012e58d8028805759f4014401d803a16d4014c007001d0076003805a801704fc059400780160034003400b83fa001e032804b000e0814a83890d0b16085c2f48913001617cca5a80db003a00a40158749120e2404484890b110a20d4464886903a22fc4590806700fe065c03b8bd52e361a945fd806905d62fac04483fd17c21c945ed8325084e1194026408982320f8a033c065001617cc102801d042e162c4869507000e012c2f48913005200ac3a48909119207445908bf1121621a4483888500fe065c03b8bd52e36019c034c4e716b22ee2033c205042e0bac5f5879f0f421e2c38d842708ce0136261848917c900ae2c58205121a541c003804b00ca17a4489800b0be6007401494b501b6085c5fe8b2703a2231c4668837110621a4034911d05d62fbc01582e507fa2f8c026879f0f421e2c39586390f06109c23384c309122f9a026c2170d4a2ffc3928bdf064a02a42328c01028a2f9a015cbf517ae01dc03f81968053085c1f2802903a2231c481802b164e01a41fa83f1223a0b9461b402b87ee4ce49eb874507f20fcc5918715162a2c6458e83ad165100a659083f917f9007610295070b16019400585f30bd2085c00e83e5076e0ee405987fd119a074401484d5215500a60148ce107f22ce2014c3f107e62d0200ec02b040a541c2c58065001617cca5a80db0bd2244c0258007121a085c026874911fe242448587f5119221a40e8806700522ce424693bf098e109c04480bb003900a62f4858b027e02cc05a849b092612340bd8c9f19c633042d780cb0c9200a2026c02b040a541c2c58065001617cc2f48007042e0134655808f00ce3382047cb41027e123405987fb10ce4efc2138c4d197610a421e8ccb05ce3222026c2052a0e162c03285e900d24474026406987960f5c855404d80ca002c2f982eb042e074446287f500560814a83858b296a036c2f48007121a01a4059849b092612346508ce7198a032c324818d00530bb41778029090e142c026406980ca002c2f9821703a2233443482052a0e162ca5a80db1226001c1e0813f1676140c2638427060a0242015c2052a0e162c032800b0be652d406d85e91226001c4868217064e125cb2a8069223a00ac1dc813f011e1d245a08b3b03a223344348503098e109c1a28091864a2cca047c4971212242c464886903a22ce49df84c7084e0d14044c325166100ae24b80890ff21ff43fd8903103a233443381d10056023cac3829b16823384675834904e100ae481971b2e060b941f28749197633841c5802b098e33f41a686a319fd00ae39d802a811f311c1b48b2c8113125c059400b8016244c02580888017095410295070b1617fc04781c30c2e002c93e408f82ea095410295070b16156490195510f164e145dc91e305460ab435640658bfa0814329878d0b16541c047404b8b1603a4a78804b0c1e12aa025c0e9040a541c158858b0cc5001e10295070b16001c074800d296a183caa880e9040a0ac49c240078096001c23f8091026d001e03280070be6012c1029507121a162ca5a80db01ce4d7c098406789aa139c855404b80ca174402580070bce1a2403383990e1e01ac07186a680cf081421d92030f16162c2ac95510ab61a248b48065000e17cc48985e90bce2434094804b0b66176ca8396b5052e596cb4782490d1e1a6436c879505f60f8c1018225012a015c033887b23324554108409581c202e409d80c280cf14a4051819080cb4c044898088800f0814a83858b0ca2194c2ac86170c2a1e34489800700ca519c033919d01d2022603f813080cf01a40c2406580d6169c0fe400780ca08149cc891301124674074890d2caa0c9c064858b0ca21854300855927f6001c042935f0876019c92d85d90c160c1c3999063056654e2003c2110b7a04a4003809508764d7c0a14095805a089418180a70f86416c9fb4065840a4e644898089233a03a44868129019216f42c586510c024fec131821700ca060c07c802d035a02843e087c3238a416c9c0863503a2231c41b80950ee2089204ac427022204cc09c81652af90226102858b0ca21564329878d0112007c30b90ff27324feca83809504c20be204ac069003e0054065809505ee49c41ca95312509025618b80950b4e1e540f0824a812b01fc21d81308113005406d9474810b03ec11d40378ade161410691cf01620bbc06a400d80d6) (ReplayFast.packedGroup 6 0x1c7cf40258b3e50d415a854c80470f841e78b030e150076028947c8027073c0c9400f8ada167c2ac8051006e013c009801b00460104017801d001e009461a8be906a231d404482e7173232fc0ca817c804b0d541a98c0b17a202241738b51032a05f4613401d987a0d54668400f809e00bc028800f003600942cf8013004601042b68037163600d415e8355057231d466d801d173218ac7cb8ebd0d8e153200ec01d17d100d60398c40805f167c00980510036008c020856d0ab200dc0278ce919ae30fc5f983ef069e31f40178cef006a140c43289032b0233b201ac2e7174d00be63e8bf301120b9c5d2819502fa331a007c0130b3e003c6748cd7044608a41138bf3167e2e9402080231946122c67687a1094e371c66382371971003e027803700a2167c2b68013005e1e7c028800f011619340288b2b001d00be011804100e20af41aa82b906a233445f48c75043a2e640448cdb003b0b9c0f18cbf084e11d42498cb50e420e8c41988492dce55ca009cb1b009e00d47cc8b1b009e00dc028859f0566004c2ad856d0082020400e8035003601dc01783070a9901de3648ebf1f32031c9438f9e806b004c020855900a2013c01a8405008e2c0a01ac077006a2c7c1118b3c80ef056401a8229043e2fc2039c04f16361b1c01787a91f3100be01b804f1d7d00961a986cb19b5007619382b319d2335c5f9848d0446006c1c9807319de01dc2218307003a00bc75a8ebd23ea1b34400862b1e8e102401240778726006c1ad882d233221bc8aa8eb72c663af2039c39300360c9c159807318fa0d6c1738477105a20bc6638cb923321edc1c6842907ce455403e84c31a8a2e72039c01b05f60c1c017830504b63ad417b91f508ce3d1c1278ba48027167c2ad8051006e013c58d801319d2335c65187a100e60d1400d407398fa01cc1138223174a020c5f9407398fa11dc65c83e70716328c24582b3072633b439b8ebf22aa1f043db807d292e2eb2009c59f0f4201dc58d805119b232740438cd50d42334c00986c918e9004e03b8b1b006e01442ad856d19b232740438cd5054e11dc65a80730026109c23d88ef1732098c0938097166d004e603801280e701dc58d805119b232740438cd5054e1be434e859f00e5021e34782a12486003c1a38c7508ee32d499c88ff11a6563c3488cd30cca0a0ca2040778ada167c028804f163601dc0439243001e0d4c6298adf0d4e09d40498294810f01dc0288ca5054e15b42cf8037009e1e8400d835318a611dc64c808716ee022623d81e2810f10fc477812704c6025c59a4083894e11ec89c900e80ef167c028834d001e01ce04580870c9a1e7a011c15700e6008c66b407386960d3461a406d80fe04c2034c059002e07e2014c00700be29b40148a7e80b301cc041404580e60162000c04500010146028800080bb18b4b38405b8b6a01fa023c05f008d00fe02f848e807317fc35884050d4e17d40a79020805f00e41808eb08033017c8d7855900061b7c01e80070f161e6401387770032019200dc03d001f003c00d805d0b6a01ba00dc06f0122006c007806f005e00fca5b806c807f01bc033800f005e54fca5b806880372a4c037400f8112019c2e1861f006601bc017809500b605840da8077001e1864021803f27161f048e28133021a02640cc86df235e078c31d801a80ef022404a805b00de019c5498077007e589c96493de812b01bc03392a323f62a4c01c408980de013ca59806e80cf019c58d806e8097010c02f808905de012a048c04f296500a604a8090800700a40014013802644ea04dc36b00050266a9e8002812f004c0a540959806000a049c0131e1102460099120811f0534001408d9a7e000a045d487000501fe001801300fd02268e78002810f437400140838026042a040c0cb000501de0098f5680df004c0c8406d80263b5a034c0131f11019e0098fd280cb004c275405d80263f5a02dc0131f0d016600982e480a30394001404f81d2000a025c0d50005010e106800280830334001403f80263b4a01cc0131d6500de06f8002805f1614001401f8472000a00ec0131f0a0c1c75b4013800e007c107801f002600e40824013803a000c26b8001003e004c01e80ed00ae13c40cf802d01421f048e287b70f7a0264893806f008204448ed827280572a140158a6c803b000c944801d026200fc009401d800600743718003002604c401b928901d9004e01780130dc600be01782108083000c26b800102c2083a01fc03701d900f694480028073000c00f81ed005e0d0423f858b041a18649b38c050f16017494495930bc2084480480ed006e5b5409840378006135c3768000805f4404001402b845229fa00fc6e300270074001400f8006037c01b400b8006001c8e794fd10d5000e015805b001e000c00f800b005e52cc07e8012803f007c007402f801e066c0df94a7010d00ae2da800e80470d2461f401f8dbe00ba00ac15f2a69000e001808700172a4c00740038016020c00780010006008c02c4003800e020488587c120e647140b081b1001e160c01f80390dda026cb7b880f0bce4a1c2ac805b0ca2193c00a801f00da1f742e184af00820b14001400b813e0d0400381012966003a000c001001638ea000c00100560c1c73e402b800e399c00b8b1b1d1251743e090730b0652dc7499213000e))) (q (ReplayFast.packedGroup 5 0x140bf8069036a003a002c001000a006c1128013000e01b42b9803f009207b400f8771036601bc18282c1173e492c1e383d100c9006e03682c7063600840f6801a80430e541cb827701020bc200ec01d0025006e012806c8027001c107400b800e002c00b820e801f003c0ed801a8017000404f800700b2002c04281db00362a1454581610025006e0028a7f011a001c0148a6d09b62c0a009c001013e001c02c800b010a00b408f81d10256231c3e08903238a0ed2002c0050036005c10b801300b201b42b9803f009200f421d802324960f1c1e9806b005d004e02f8005003601bc25e822500da0b1c009401d82c2005a009c0010036001400b806f097a085c259808d001e02140ed802b160600741ff8a7714f65994545400f8002002a002c01b0966010454986df000a52ccb7a8027001e1e84000875b2dea1564a5986df1636085c01e878d008e002433a87290f06004c2de85ff2942005601d8b02802714dc019850910e621dc8428f0b02c256cc8858ea9006e010c00981b525d50026000800d163600e401883be800b00f40008b1b1ff600040258067006a0c1c00d8041005a413c3e087b7008a2c6c10b8a93051612fc25e84b9238a4a9c00a800900f60ae4010810f196200140d387272ada2202010c0010096019c01a830700360104016904f0f821edc3e180451636085c549828b097e12f425c91c5254e00540048355056620143de88790dbe043c00285bd00ba23cc010404b8002019c01a830700360104016904f0f821edc0228b1b042e2a4c14584bf097a12e48e292a7002a002403d82b706aa0acc3de88790096013406896750a92518a026c0010082019c01a8307003600b482787c10f6e011458d821715260a2c25f84bd097247149538015056e0d5436f84b3107a23fc1da8fe50f42324423d8bc080972c6c02540098002019c15b82b9254e002402b805300ea3fcc6fe883d266232c441985c50745005600a95f700f2015c02a804b9bfa018a022c01b02c2010201acb1b15263b9a00dc007041e010400d8a930069006e00d8b1b1f31006e020809f0035010602894b2804b15cc0248024806f00040a38ee4804b00fc925401f800205dc925401d811e101458140018002007458d85d10ae2074c5c980071b46072200ec05b003a15b4098401dadea04c2000c5b5003a000402d821702624c4c02c401d80b60074b7c81310ba215c410b809b260a09e43bf8024803b5be40304001809a00042b6801c800301fc09880010ae2005c0ef8da3003e144201acb1b00363ada017c0451979009602581d8803752cc0038ebf003610743e087b7060e5bd40128537007a) (q (ReplayFast.packedGroup 2 0xc023801d001e001c01e8005001600042ff8093002900160048004803f0144002401980320012001c0030009004600880048017002c13a400d801a0932000c00b0002496a00ed4b30009006eb3a8004802f003414b4013adea0012007c6df00090036006800480172c6c002c001000e002c0098017003a) (ReplayFast.packedGroup 1 0xe801f000e00f400780130ab2453c00c80470006000400b8011003632f433783cb16060032000c0130ab2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41547 : (runProg 6 (evenMask 217) (s41547,get4 s41547 0) p41547).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [4, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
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
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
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
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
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
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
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
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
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
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  intro h8 h10 h38 h47 h54 h55 h74 h85 h100 h108 h111 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u112 := (R u128 (R u111 (R u108 Z2467 108) 111) 128)
  have u52 := (R u116 Z2647 116)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s41547 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3470,(R (R Z7785 u55 55) u119 119),(R u1 Z3 1)⟩,⟨(R u111 Z757 111),Z4464,(R u111 Z757 111),(R u111 Z757 111)⟩,⟨(R u91 Z1425 91),(R Z5310 u124 124),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2276,Z6538,Z2276,Z2276⟩⟩,⟨⟨(R Z167 u8 8),Z3653,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z920,(R (R Z4758 u8 8) u100 100),Z920,Z920⟩,⟨Z1549,(R Z5471 u100 100),Z1549,Z1549⟩,⟨(R u116 Z2571 116),Z6830,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z400,Z3859,Z400,Z400⟩,⟨(R u54 Z1108 54),(R (R Z4891 u8 8) u124 124),(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨Z1726,(R (R Z5850 u112 112) u124 124),Z1726,Z1726⟩,⟨(R u121 Z2936 121),Z7060,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z639,Z4168,Z639,Z639⟩,⟨Z1250,Z5114,Z1250,Z1250⟩,⟨(R u101 Z1985 101),Z6247,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z3203,(R (R Z7409 u55 55) u119 119),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3514,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z784,Z4540,Z784,Z784⟩,⟨(R u85 Z1488 85),Z5350,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2330,(R (R Z6621 u55 55) u119 119),Z2330,Z2330⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3701,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u27 Z954 27),(R Z4786 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1585 91),(R Z5539 u124 124),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2677 116),Z6917,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u10 Z463 10),Z3883,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1135,(R Z4930 u112 112),Z1135,Z1135⟩,⟨Z1786,Z5990,Z1786,Z1786⟩,⟨(R u57 Z2953 57),Z7109,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z674,(R Z4244 u124 124),Z674,Z674⟩,⟨(R u10 Z1327 10),Z5146,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R (R Z2058 u100 100) u112 112),Z6314,(R (R Z2058 u100 100) u112 112),(R (R Z2058 u100 100) u112 112)⟩,⟨(R u128 (R (R Z3316 u112 112) u124 124) 128),Z7462,(R u128 (R (R Z3316 u112 112) u124 124) 128),(R u128 (R (R Z3316 u112 112) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3575,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z815,Z4616,Z815,Z815⟩,⟨Z1513,(R Z5380 u100 100),Z1513,Z1513⟩,⟨(R Z2378 u112 112),Z6736,(R Z2378 u112 112),(R Z2378 u112 112)⟩⟩,⟨⟨(R Z321 u8 8),Z3749,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1013 u52 52),(R Z4824 u8 8),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R Z1628 u64 64),(R Z5656 u112 112),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u54 Z2757 54),Z6947,(R u54 Z2757 54),(R u54 Z2757 54)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4016 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1201,(R (R Z5039 u112 112) u124 124),Z1201,Z1201⟩,⟨(R (R Z1843 u44 44) u52 52),Z6041,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7296,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u10 Z690 10),Z4308,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u27 Z1372 27),(R Z5187 u124 124),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u10 Z2126 10),Z6371,(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨Z3375,(R (R Z7537 u55 55) u119 119),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4700 u124 124),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1532,Z5439,Z1532,Z1532⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),Z6782,(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z384,Z3811,Z384,Z384⟩,⟨(R u116 Z1034 116),(R Z4857 u8 8),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u128 Z1648 128),(R (R Z5735 u112 112) u124 124),(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R u128 (R u116 Z2903 116) 128),Z6992,(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨(R u10 Z576 10),(R Z4084 u100 100),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1228,Z5089,Z1228,Z1228⟩,⟨(R u101 Z1896 101),Z6110,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z3142 121),Z7344,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z722 u74 74),Z4380,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1392 91),(R Z5240 u112 112),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u111 (R u108 Z2197 108) 111),(R (R Z6487 u55 55) u119 119),(R u111 (R u108 Z2197 108) 111),(R u111 (R u108 Z2197 108) 111)⟩,⟨Z3432,Z7688,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3479,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u111 Z763 111),Z4480,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨Z1447,Z5316,Z1447,Z1447⟩,⟨(R u37 Z2296 37),(R (R Z6562 u55 55) u119 119),(R u37 Z2296 37),(R u37 Z2296 37)⟩⟩,⟨⟨Z179,Z3661,Z179,Z179⟩,⟨Z927,(R Z4764 u8 8),Z927,Z927⟩,⟨(R u27 Z1554 27),(R (R Z5491 u112 112) u124 124),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2583 116),(R (R Z6846 u55 55) u119 119),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z404,Z3863,Z404,Z404⟩,⟨Z1112,(R Z4899 u8 8),Z1112,Z1112⟩,⟨(R Z1737 u38 38),Z5954,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2940 121),Z7071,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z645,Z4184,Z645,Z645⟩,⟨Z1254,Z5123,Z1254,Z1254⟩,⟨(R u101 Z1997 101),Z6254,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R (R (R Z3236 u47 47) u55 55) u64 64),Z7428,(R (R (R Z3236 u47 47) u55 55) u64 64),(R (R (R Z3236 u47 47) u55 55) u64 64)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3543,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z796,(R Z4556 u100 100),Z796,Z796⟩,⟨Z1501,Z5354,Z1501,Z1501⟩,⟨Z2342,(R (R Z6665 u55 55) u119 119),Z2342,Z2342⟩⟩,⟨⟨Z284,Z3716,Z284,Z284⟩,⟨(R u91 Z973 91),(R Z4795 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1592 91),Z5557,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R u116 Z2695 116) u124 124),Z6923,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨(R u10 Z472 10),Z3902,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1154,Z4935,Z1154,Z1154⟩,⟨Z1791,Z5996,Z1791,Z1791⟩,⟨(R u121 Z2977 121),Z7118,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u10 Z678 10),Z4260,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1351,Z5159,Z1351,Z1351⟩,⟨(R (R Z2062 u100 100) u112 112),Z6328,(R (R Z2062 u100 100) u112 112),(R (R Z2062 u100 100) u112 112)⟩,⟨Z3322,Z7502,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z826 u112 112),(R Z4640 u124 124),(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1519,(R Z5401 u112 112),Z1519,Z1519⟩,⟨(R u111 Z2420 111),Z6740,(R u111 Z2420 111),(R u111 Z2420 111)⟩⟩,⟨⟨Z331,Z3762,Z331,Z331⟩,⟨(R u116 Z1019 116),(R Z4832 u8 8),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1632 u64 64),(R Z5677 u124 124),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u54 Z2766 54),Z6951,(R u54 Z2766 54),(R u54 Z2766 54)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4032 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1206,Z5073,Z1206,Z1206⟩,⟨(R u37 Z1880 37),Z6054,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u64 64),Z7310,(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z701,Z4328,Z701,Z701⟩,⟨(R u91 Z1379 91),Z5192,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2138 u44 44),(R (R Z6394 u55 55) u119 119),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z3382,Z7634,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z894,(R Z4724 u124 124),Z894,Z894⟩,⟨Z1537,Z5443,Z1537,Z1537⟩,⟨(R u57 Z2499 57),Z6794,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨Z388,Z3817,Z388,Z388⟩,⟨(R u85 Z1072 85),(R (R Z4866 u8 8) u100 100),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u128 Z1652 128),(R (R Z5770 u100 100) u112 112),(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R u57 Z2923 57),Z7001,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z590 u44 44),Z4108,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1235,Z5093,Z1235,Z1235⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6126,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z3158,Z7354,Z3158,Z3158⟩⟩,⟨⟨Z726,Z4400,Z726,Z726⟩,⟨(R u27 Z1396 27),(R Z5258 u100 100),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u111 (R u108 Z2203 108) 111),Z6498,(R u111 (R u108 Z2203 108) 111),(R u111 (R u108 Z2203 108) 111)⟩,⟨Z3441,Z7699,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3489,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u111 Z768 111),(R Z4504 u124 124),(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1470,Z5328,Z1470,Z1470⟩,⟨(R u101 Z2310 101),Z6572,(R u101 Z2310 101),(R u101 Z2310 101)⟩⟩,⟨⟨(R Z190 u100 100),Z3670,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z932,(R Z4768 u8 8),Z932,Z932⟩,⟨(R u27 Z1564 27),(R Z5503 u124 124),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2616 u52 52) u55 55),(R (R Z6861 u55 55) u119 119),(R (R Z2616 u52 52) u55 55),(R (R Z2616 u52 52) u55 55)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3873,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u85 Z1122 85),Z4910,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z1760 u100 100),Z5966,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2945 121),Z7083,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4204,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5132,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2019,Z6264,Z2019,Z2019⟩,⟨(R u128 Z3292 128),Z7438,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3550,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z803 u8 8),(R Z4576 u100 100),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1505,Z5361,Z1505,Z1505⟩,⟨(R Z2351 u38 38),Z6717,(R Z2351 u38 38),(R Z2351 u38 38)⟩⟩,⟨⟨(R Z294 u69 69),Z3722,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z985,(R Z4802 u8 8),Z985,Z985⟩,⟨Z1603,(R Z5584 u124 124),Z1603,Z1603⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u124 124),Z6932,(R (R u116 (R Z2699 u100 100) 116) u124 124),(R (R u116 (R Z2699 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u10 Z480 10),(R Z3984 u8 8),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u85 Z1175 85),(R Z4959 u112 112),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z1815 u100 100),Z6008,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u121 Z2981 121),Z7128,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u10 Z682 10),(R Z4276 u100 100),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R Z1357 u74 74),Z5164,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2086,(R (R Z6344 u55 55) u119 119),Z2086,Z2086⟩,⟨Z3341,(R (R Z7510 u55 55) u119 119),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3596,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z830,(R Z4660 u112 112),Z830,Z830⟩,⟨Z1524,Z5417,Z1524,Z1524⟩,⟨(R (R u111 Z2430 111) u112 112),Z6765,(R (R u111 Z2430 111) u112 112),(R (R u111 Z2430 111) u112 112)⟩⟩,⟨⟨(R Z348 u69 69),Z3780,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1026,(R Z4837 u8 8),Z1026,Z1026⟩,⟨Z1640,(R (R Z5710 u100 100) u112 112),Z1640,Z1640⟩,⟨(R u54 (R Z2776 u38 38) 54),Z6972,(R u54 (R Z2776 u38 38) 54),(R u54 (R Z2776 u38 38) 54)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4048 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1214,(R Z5078 u100 100),Z1214,Z1214⟩,⟨(R u37 Z1885 37),Z6068,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z3111 57),(R (R Z7318 u55 55) u119 119),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z711,Z4348,Z711,Z711⟩,⟨(R u91 Z1383 91),(R Z5198 u100 100),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2154 108),Z6460,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z3388,Z7646,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z139,Z3635,Z139,Z139⟩,⟨Z904,(R Z4736 u8 8),Z904,Z904⟩,⟨Z1541,Z5452,Z1541,Z1541⟩,⟨(R u121 Z2519 121),(R (R Z6804 u55 55) u119 119),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z392,Z3833,Z392,Z392⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z4873 u8 8) u124 124),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z5786 u100 100) u124 124),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u57 Z2928 57),(R (R Z7014 u55 55) u119 119),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z608,Z4128,Z608,Z608⟩,⟨Z1240,Z5100,Z1240,Z1240⟩,⟨(R u101 Z1936 101),Z6148,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u54 Z3178 54),Z7364,(R u54 Z3178 54),(R u54 Z3178 54)⟩⟩,⟨⟨Z738,Z4428,Z738,Z738⟩,⟨(R u27 Z1400 27),(R (R Z5270 u100 100) u112 112),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u111 Z2214 111),Z6512,(R u111 Z2214 111),(R u111 Z2214 111)⟩,⟨Z3447,Z7733,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z778,Z4520,Z778,Z778⟩,⟨Z1476,Z5340,Z1476,Z1476⟩,⟨(R u111 (R u101 Z2317 101) 111),(R (R Z6595 u55 55) u119 119),(R u111 (R u101 Z2317 101) 111),(R u111 (R u101 Z2317 101) 111)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3692,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z936,(R Z4778 u8 8),Z936,Z936⟩,⟨(R u27 Z1571 27),(R Z5511 u100 100),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2624 116),Z6891,(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3879,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1127 85),Z4924,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1765,Z5974,Z1765,Z1765⟩,⟨(R u57 Z2949 57),Z7087,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4228 u112 112),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5138 u100 100),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z6286 u55 55) u119 119),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u128 (R (R Z3311 u112 112) u124 124) 128),(R (R Z7451 u55 55) u119 119),(R u128 (R (R Z3311 u112 112) u124 124) 128),(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3568,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z808,(R Z4596 u112 112),Z808,Z808⟩,⟨Z1509,Z5371,Z1509,Z1509⟩,⟨Z2374,Z6725,Z2374,Z2374⟩⟩,⟨⟨(R Z298 u69 69),Z3743,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1001,(R Z4809 u8 8),Z1001,Z1001⟩,⟨Z1614,(R Z5613 u100 100),Z1614,Z1614⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6937,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u10 Z484 10),(R Z4000 u8 8),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1182,(R Z5005 u112 112),Z1182,Z1182⟩,⟨Z1825,(R (R Z6024 u55 55) u119 119),Z1825,Z1825⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7143 u55 55) u119 119),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z686,Z4292,Z686,Z686⟩,⟨(R u27 Z1365 27),(R Z5177 u112 112),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u121 Z2106 121),Z6366,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3355,Z7522,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3602,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u65 Z859 65),(R Z4684 u124 124),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1528,(R Z5433 u100 100),Z1528,Z1528⟩,⟨(R u111 Z2434 111),Z6770,(R u111 Z2434 111),(R u111 Z2434 111)⟩⟩,⟨⟨Z380,Z3789,Z380,Z380⟩,⟨(R u116 Z1030 116),(R Z4845 u8 8),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1644,(R (R Z5714 u100 100) u124 124),Z1644,Z1644⟩,⟨Z2859,(R (R Z6980 u55 55) u119 119),Z2859,Z2859⟩⟩,⟨⟨Z565,Z4068,Z565,Z565⟩,⟨Z1223,(R Z5085 u124 124),Z1223,Z1223⟩,⟨(R u101 Z1891 101),(R (R Z6093 u55 55) u119 119),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z3124 57),Z7335,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R Z718 u74 74),Z4364,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1388 91),Z5209,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2168 u74 74),Z6471,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨Z3415,(R (R Z7658 u55 55) u119 119),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3642,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z909,(R Z4753 u8 8),Z909,Z909⟩,⟨Z1545,Z5462,Z1545,Z1545⟩,⟨(R u54 Z2558 54),Z6821,(R u54 Z2558 54),(R u54 Z2558 54)⟩⟩,⟨⟨Z396,Z3840,Z396,Z396⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z4883 u8 8) u112 112),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5814 u124 124),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u121 Z2932 121),Z7056,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z612 u74 74),Z4148,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1246,Z5106,Z1246,Z1246⟩,⟨Z1958,(R (R Z6164 u55 55) u119 119),Z1958,Z1958⟩,⟨Z3194,(R (R Z7386 u55 55) u119 119),Z3194,Z3194⟩⟩,⟨⟨Z752,Z4448,Z752,Z752⟩,⟨(R u27 Z1404 27),Z5283,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R Z6528 u55 55) u119 119),(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R (R u108 Z2272 108) u112 112) u124 124)⟩,⟨Z3463,(R (R Z7746 u55 55) u119 119),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3471,(R (R Z7806 u55 55) u119 119),(R u1 Z5 1)⟩,⟨Z758,Z4468,Z758,Z758⟩,⟨(R u91 Z1426 91),Z5313,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2281 37),Z6546,(R u37 Z2281 37),(R u37 Z2281 37)⟩⟩,⟨⟨Z172,Z3654,Z172,Z172⟩,⟨Z922,(R Z4759 u8 8),Z922,Z922⟩,⟨Z1550,(R Z5474 u112 112),Z1550,Z1550⟩,⟨Z2577,Z6833,Z2577,Z2577⟩⟩,⟨⟨Z401,Z3860,Z401,Z401⟩,⟨Z1109,(R Z4892 u8 8),Z1109,Z1109⟩,⟨Z1728,(R Z5860 u124 124),Z1728,Z1728⟩,⟨(R u121 Z2937 121),Z7062,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z640,Z4172,Z640,Z640⟩,⟨Z1251,Z5116,Z1251,Z1251⟩,⟨(R u111 (R u101 Z1986 101) 111),Z6248,(R u111 (R u101 Z1986 101) 111),(R u111 (R u101 Z1986 101) 111)⟩,⟨(R Z3209 u118 118),Z7423,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3515,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z787,(R Z4544 u124 124),Z787,Z787⟩,⟨(R u85 Z1493 85),Z5351,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2332,(R (R Z6622 u55 55) u119 119),Z2332,Z2332⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3703,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z967 91),(R Z4787 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1586 91),(R Z5547 u100 100),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2680 116),Z6920,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u10 Z466 10),Z3884,(R u10 Z466 10),(R u10 Z466 10)⟩,⟨Z1138,Z4931,Z1138,Z1138⟩,⟨Z1787,Z5991,Z1787,Z1787⟩,⟨(R u57 Z2954 57),Z7110,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z675,Z4248,Z675,Z675⟩,⟨Z1329,(R Z5148 u100 100),Z1329,Z1329⟩,⟨(R (R Z2059 u100 100) u112 112),Z6318,(R (R Z2059 u100 100) u112 112),(R (R Z2059 u100 100) u112 112)⟩,⟨Z3317,(R (R Z7466 u55 55) u119 119),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3577,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z817,Z4620,Z817,Z817⟩,⟨Z1515,(R Z5383 u112 112),Z1515,Z1515⟩,⟨(R Z2379 u112 112),Z6737,(R Z2379 u112 112),(R Z2379 u112 112)⟩⟩,⟨⟨(R Z322 u8 8),Z3756,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1014 u52 52),(R Z4827 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1629 u64 64),Z5657,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u54 Z2758 54),Z6948,(R u54 Z2758 54),(R u54 Z2758 54)⟩⟩,⟨⟨(R u27 Z524 27),(R Z4020 u8 8),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1202,Z5060,Z1202,Z1202⟩,⟨(R (R Z1844 u44 44) u52 52),Z6042,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7297,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z691,Z4312,Z691,Z691⟩,⟨(R u27 Z1374 27),Z5188,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u10 Z2135 10),Z6372,(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨Z3376,Z7540,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z883,Z4704,Z883,Z883⟩,⟨Z1533,(R Z5440 u124 124),Z1533,Z1533⟩,⟨(R (R Z2461 u44 44) u64 64),Z6785,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨Z385,Z3813,Z385,Z385⟩,⟨(R u116 Z1035 116),(R (R Z4859 u8 8) u100 100),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1649,(R Z5737 u112 112),Z1649,Z1649⟩,⟨(R u116 Z2904 116),Z6993,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u10 Z577 10),Z4088,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨Z1232,Z5090,Z1232,Z1232⟩,⟨(R u101 Z1898 101),Z6112,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z3143 121),Z7347,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z723 u74 74),(R Z4384 u100 100),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1393 91),(R Z5244 u124 124),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2198 108),(R (R Z6488 u55 55) u119 119),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3434,Z7691,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3483,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z764,(R Z4488 u112 112),Z764,Z764⟩,⟨Z1450,(R Z5317 u100 100),Z1450,Z1450⟩,⟨(R Z2299 u47 47),(R (R Z6563 u55 55) u119 119),(R Z2299 u47 47),(R Z2299 u47 47)⟩⟩,⟨⟨Z184,Z3663,Z184,Z184⟩,⟨Z929,(R (R Z4765 u8 8) u124 124),Z929,Z929⟩,⟨(R u27 Z1558 27),(R Z5492 u112 112),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2587,Z6848,Z2587,Z2587⟩⟩,⟨⟨Z405,Z3864,Z405,Z405⟩,⟨(R u54 Z1113 54),(R (R Z4901 u8 8) u124 124),(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z1756,Z5956,Z1756,Z1756⟩,⟨(R u121 Z2941 121),Z7073,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z647,Z4192,Z647,Z647⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5125,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u111 (R u101 Z1999 101) 111),Z6256,(R u111 (R u101 Z1999 101) 111),(R u111 (R u101 Z1999 101) 111)⟩,⟨(R u128 (R u111 Z3240 111) 128),(R (R Z7432 u55 55) u119 119),(R u128 (R u111 Z3240 111) 128),(R u128 (R u111 Z3240 111) 128)⟩⟩⟩,⟨⟨⟨Z35,Z3545,Z35,Z35⟩,⟨(R Z798 u8 8),(R (R Z4564 u100 100) u112 112),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1502,(R Z5356 u112 112),Z1502,Z1502⟩,⟨Z2345,(R (R Z6666 u55 55) u119 119),Z2345,Z2345⟩⟩,⟨⟨Z287,Z3718,Z287,Z287⟩,⟨(R u91 Z977 91),(R Z4797 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1596 91),(R (R Z5569 u112 112) u124 124),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 (R Z2696 u100 100) 116),Z6924,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨(R u10 Z473 10),Z3914,(R u10 Z473 10),(R u10 Z473 10)⟩,⟨Z1156,Z4937,Z1156,Z1156⟩,⟨(R Z1812 u100 100),Z5998,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u121 Z2978 121),Z7119,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z679,Z4264,Z679,Z679⟩,⟨(R Z1354 u74 74),Z5161,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R (R Z2063 u100 100) u112 112),(R (R Z6341 u55 55) u119 119),(R (R Z2063 u100 100) u112 112),(R (R Z2063 u100 100) u112 112)⟩,⟨Z3327,Z7503,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3591,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z827 u112 112),Z4644,(R Z827 u112 112),(R Z827 u112 112)⟩,⟨Z1520,Z5406,Z1520,Z1520⟩,⟨(R u111 Z2425 111),Z6742,(R u111 Z2425 111),(R u111 Z2425 111)⟩⟩,⟨⟨Z332,Z3763,Z332,Z332⟩,⟨Z1021,(R Z4833 u8 8),Z1021,Z1021⟩,⟨Z1634,(R (R Z5690 u112 112) u124 124),Z1634,Z1634⟩,⟨(R u54 Z2768 54),Z6953,(R u54 Z2768 54),(R u54 Z2768 54)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4036 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1208,Z5075,Z1208,Z1208⟩,⟨(R u37 Z1881 37),Z6058,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z3105,Z7311,Z3105,Z3105⟩⟩,⟨⟨Z705,(R Z4332 u100 100),Z705,Z705⟩,⟨(R u91 Z1380 91),Z5193,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2144 108),(R (R Z6396 u55 55) u119 119),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z3384,(R (R Z7641 u55 55) u119 119),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z896,(R Z4728 u124 124),Z896,Z896⟩,⟨Z1538,Z5445,Z1538,Z1538⟩,⟨(R u57 Z2503 57),Z6796,(R u57 Z2503 57),(R u57 Z2503 57)⟩⟩,⟨⟨Z389,Z3823,Z389,Z389⟩,⟨(R u85 Z1077 85),(R (R Z4869 u8 8) u112 112),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1653,(R (R (R Z5771 u100 100) u112 112) u124 124),Z1653,Z1653⟩,⟨(R u57 Z2924 57),Z7003,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z596,(R Z4112 u124 124),Z596,Z596⟩,⟨Z1237,(R Z5095 u112 112),Z1237,Z1237⟩,⟨(R u101 Z1932 101),Z6130,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u54 Z3166 54),Z7356,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z729,(R Z4412 u124 124),Z729,Z729⟩,⟨(R u27 Z1397 27),(R Z5261 u112 112),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2205 108),Z6499,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3443,(R (R Z7703 u55 55) u119 119),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3491,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u111 Z770 111),Z4508,(R u111 Z770 111),(R u111 Z770 111)⟩,⟨(R Z1472 u21 21),Z5329,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨(R u101 Z2311 101),Z6578,(R u101 Z2311 101),(R u101 Z2311 101)⟩⟩,⟨⟨(R Z191 u100 100),Z3689,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z933,(R Z4769 u8 8),Z933,Z933⟩,⟨(R u27 Z1565 27),(R Z5506 u124 124),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2618 u52 52),(R (R Z6872 u55 55) u119 119),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3874,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u85 Z1123 85),(R Z4911 u100 100),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R Z1761 u100 100),Z5968,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2946,Z7084,Z2946,Z2946⟩⟩,⟨⟨(R Z666 u69 69),Z4212,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5135 u124 124),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2028,Z6270,Z2028,Z2028⟩,⟨(R u128 Z3294 128),(R (R Z7442 u55 55) u119 119),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3563,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z804,(R (R Z4580 u100 100) u124 124),Z804,Z804⟩,⟨Z1506,Z5362,Z1506,Z1506⟩,⟨(R Z2353 u38 38),Z6721,(R Z2353 u38 38),(R Z2353 u38 38)⟩⟩,⟨⟨(R Z295 u69 69),Z3724,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z989,(R (R Z4803 u8 8) u100 100),Z989,Z989⟩,⟨Z1606,(R Z5591 u112 112),Z1606,Z1606⟩,⟨Z2700,Z6934,Z2700,Z2700⟩⟩,⟨⟨(R u10 Z481 10),(R Z3988 u8 8),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u85 Z1176 85),(R Z4963 u124 124),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z1817,(R (R Z6021 u55 55) u119 119),Z1817,Z1817⟩,⟨(R u121 Z2982 121),Z7131,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u10 Z683 10),Z4280,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R Z1358 u74 74),(R Z5174 u112 112),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u121 Z2093 121),Z6354,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3351,Z7512,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3598,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u1 Z833 1),(R (R Z4664 u112 112) u124 124),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1525,(R Z5421 u100 100),Z1525,Z1525⟩,⟨(R (R u111 Z2431 111) u112 112),Z6767,(R (R u111 Z2431 111) u112 112),(R (R u111 Z2431 111) u112 112)⟩⟩,⟨⟨(R Z349 u69 69),Z3784,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1027,(R Z4840 u8 8),Z1027,Z1027⟩,⟨(R u128 Z1641 128),(R Z5711 u100 100),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u54 (R Z2777 u38 38) 54),Z6973,(R u54 (R Z2777 u38 38) 54),(R u54 (R Z2777 u38 38) 54)⟩⟩,⟨⟨(R u91 Z555 91),Z4052,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1216,Z5079,Z1216,Z1216⟩,⟨(R (R u37 Z1888 37) u38 38),Z6070,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u57 Z3112 57),Z7332,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z712,Z4352,Z712,Z712⟩,⟨(R u91 Z1384 91),Z5199,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2155 108),Z6462,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z3390,(R (R Z7650 u55 55) u119 119),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z141,Z3637,Z141,Z141⟩,⟨Z905,(R Z4749 u8 8),Z905,Z905⟩,⟨Z1542,Z5453,Z1542,Z1542⟩,⟨Z2537,Z6818,Z2537,Z2537⟩⟩,⟨⟨Z393,Z3835,Z393,Z393⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4874 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5796 u112 112),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u57 Z2929 57),(R (R Z7025 u55 55) u119 119),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u108 Z609 108),Z4136,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1241,Z5101,Z1241,Z1241⟩,⟨(R u101 Z1938 101),(R (R Z6161 u55 55) u119 119),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z3181 u64 64),(R (R Z7368 u55 55) u119 119),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z746 u47 47),(R Z4432 u100 100),(R Z746 u47 47),(R Z746 u47 47)⟩,⟨(R u27 Z1401 27),(R Z5273 u100 100),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2253 108),(R (R Z6525 u55 55) u119 119),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3449,Z7735,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3508,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z780,(R Z4528 u112 112),Z780,Z780⟩,⟨(R u85 Z1481 85),Z5341,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u101 Z2320 101),(R (R Z6596 u55 55) u119 119),(R u101 Z2320 101),(R u101 Z2320 101)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3694,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z941 27),(R Z4780 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u27 Z1572 27),Z5526,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2630 116),Z6892,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3880,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1129 85),Z4925,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1771,Z5976,Z1771,Z1771⟩,⟨(R u57 Z2950 57),Z7089,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z671,Z4232,Z671,Z671⟩,⟨Z1307,(R Z5141 u112 112),Z1307,Z1307⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6288 u55 55) u119 119),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u128 (R Z3312 u124 124) 128),Z7453,(R u128 (R Z3312 u124 124) 128),(R u128 (R Z3312 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3570,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z809,Z4600,Z809,Z809⟩,⟨Z1510,Z5372,Z1510,Z1510⟩,⟨Z2375,(R (R Z6729 u55 55) u119 119),Z2375,Z2375⟩⟩,⟨⟨Z300,Z3745,Z300,Z300⟩,⟨Z1003,(R (R Z4810 u8 8) u124 124),Z1003,Z1003⟩,⟨Z1617,(R (R Z5635 u112 112) u124 124),Z1617,Z1617⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6938,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u10 Z485 10),(R Z4004 u8 8),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u85 Z1186 85),(R Z5009 u124 124),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1831,Z6030,Z1831,Z1831⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7146,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z687,Z4296,Z687,Z687⟩,⟨(R u27 Z1368 27),(R Z5180 u124 124),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2112,Z6368,Z2112,Z2112⟩,⟨Z3359,(R (R Z7529 u55 55) u119 119),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3603,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4688,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1529,(R Z5436 u112 112),Z1529,Z1529⟩,⟨Z2450,Z6771,Z2450,Z2450⟩⟩,⟨⟨Z381,Z3791,Z381,Z381⟩,⟨(R u116 Z1031 116),(R (R Z4846 u8 8) u124 124),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u128 Z1645 128),(R Z5715 u100 100),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u54 Z2875 54),Z6983,(R u54 Z2875 54),(R u54 Z2875 54)⟩⟩,⟨⟨(R u10 Z566 10),Z4072,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨(R Z1224 u8 8),Z5086,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z1892 101),(R (R Z6094 u55 55) u119 119),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z3132 121),Z7337,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z719 u74 74),Z4368,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1389 91),(R Z5215 u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2170,Z6472,Z2170,Z2170⟩,⟨Z3417,Z7661,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3644,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z911,(R Z4755 u8 8),Z911,Z911⟩,⟨Z1546,(R Z5465 u100 100),Z1546,Z1546⟩,⟨(R u54 Z2560 54),Z6823,(R u54 Z2560 54),(R u54 Z2560 54)⟩⟩,⟨⟨Z397,Z3841,Z397,Z397⟩,⟨Z1095,(R (R Z4884 u8 8) u112 112),Z1095,Z1095⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5841 u112 112),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2933 121),Z7057,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z618,(R Z4152 u100 100),Z618,Z618⟩,⟨Z1247,Z5109,Z1247,Z1247⟩,⟨(R u37 Z1959 37),Z6234,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u128 Z3196 128),Z7399,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z753,Z4452,Z753,Z753⟩,⟨(R u91 Z1421 91),(R Z5292 u112 112),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R u108 (R Z2273 u100 100) 108) u124 124),Z6534,(R (R u108 (R Z2273 u100 100) 108) u124 124),(R (R u108 (R Z2273 u100 100) 108) u124 124)⟩,⟨Z3465,(R (R Z7757 u55 55) u119 119),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3472,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u111 Z759 111),Z4472,(R u111 Z759 111),(R u111 Z759 111)⟩,⟨(R u91 Z1428 91),Z5314,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2284 37),Z6548,(R u37 Z2284 37),(R u37 Z2284 37)⟩⟩,⟨⟨Z173,Z3656,Z173,Z173⟩,⟨Z924,(R (R Z4761 u8 8) u112 112),Z924,Z924⟩,⟨Z1552,Z5475,Z1552,Z1552⟩,⟨(R u116 Z2581 116),(R (R Z6837 u55 55) u119 119),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z402,Z3861,Z402,Z402⟩,⟨(R u54 Z1110 54),(R Z4894 u8 8),(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨(R Z1734 u38 38),(R Z5861 u124 124),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2938 121),(R (R Z7066 u55 55) u119 119),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z642,Z4176,Z642,Z642⟩,⟨Z1252,(R Z5117 u100 100),Z1252,Z1252⟩,⟨(R u101 Z1988 101),Z6250,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R (R (R Z3232 u47 47) u55 55) u64 64),Z7424,(R (R (R Z3232 u47 47) u55 55) u64 64),(R (R (R Z3232 u47 47) u55 55) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3536,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z790,Z4548,Z790,Z790⟩,⟨Z1496,Z5352,Z1496,Z1496⟩,⟨Z2333,(R (R Z6623 u55 55) u119 119),Z2333,Z2333⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3706,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z970 91),(R Z4788 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1590 91),(R (R Z5548 u100 100) u124 124),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2686 116),Z6921,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u10 Z469 10),Z3885,(R u10 Z469 10),(R u10 Z469 10)⟩,⟨(R Z1147 u118 118),Z4933,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1788,Z5992,Z1788,Z1788⟩,⟨(R u57 Z2955 57),Z7112,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u10 Z676 10),Z4252,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1344,(R Z5153 u100 100),Z1344,Z1344⟩,⟨(R Z2060 u100 100),Z6320,(R Z2060 u100 100),(R Z2060 u100 100)⟩,⟨Z3319,(R (R Z7477 u55 55) u119 119),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3578,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z820,(R Z4624 u112 112),Z820,Z820⟩,⟨Z1516,Z5388,Z1516,Z1516⟩,⟨Z2380,Z6738,Z2380,Z2380⟩⟩,⟨⟨(R Z323 u8 8),Z3758,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1016,(R (R Z4828 u8 8) u100 100),Z1016,Z1016⟩,⟨(R Z1630 u64 64),(R Z5660 u124 124),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u54 Z2762 54),Z6949,(R u54 Z2762 54),(R u54 Z2762 54)⟩⟩,⟨⟨(R u27 Z529 27),(R (R Z4024 u8 8) u112 112),(R u27 Z529 27),(R u27 Z529 27)⟩,⟨Z1203,Z5062,Z1203,Z1203⟩,⟨(R u37 Z1878 37),Z6043,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u64 64),Z7301,(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z699,Z4320,Z699,Z699⟩,⟨(R u27 Z1377 27),(R Z5190 u124 124),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u10 Z2136 10),Z6378,(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨Z3378,(R (R Z7544 u55 55) u119 119),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3616,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z884,(R Z4712 u124 124),Z884,Z884⟩,⟨Z1534,Z5441,Z1534,Z1534⟩,⟨Z2488,Z6787,Z2488,Z2488⟩⟩,⟨⟨Z386,Z3814,Z386,Z386⟩,⟨Z1036,(R (R (R Z4861 u8 8) u100 100) u112 112),Z1036,Z1036⟩,⟨(R u128 Z1650 128),Z5748,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u128 Z2905 128),Z6995,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u10 Z579 10),(R Z4096 u112 112),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1233,Z5091,Z1233,Z1233⟩,⟨(R u101 Z1899 101),Z6114,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z3144 121),(R (R Z7351 u55 55) u119 119),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z724,Z4388,Z724,Z724⟩,⟨Z1394,(R Z5251 u112 112),Z1394,Z1394⟩,⟨(R u108 Z2200 108),Z6494,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨Z3436,(R (R Z7695 u55 55) u119 119),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3486,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u111 Z765 111),Z4492,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨Z1457,Z5321,Z1457,Z1457⟩,⟨(R u111 (R u101 Z2304 101) 111),(R (R Z6564 u55 55) u119 119),(R u111 (R u101 Z2304 101) 111),(R u111 (R u101 Z2304 101) 111)⟩⟩,⟨⟨Z188,Z3666,Z188,Z188⟩,⟨Z930,(R Z4766 u8 8),Z930,Z930⟩,⟨(R u27 Z1559 27),(R Z5496 u124 124),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2592 u118 118),(R (R Z6854 u55 55) u119 119),(R Z2592 u118 118),(R Z2592 u118 118)⟩⟩,⟨⟨Z406,Z3866,Z406,Z406⟩,⟨(R u54 Z1114 54),Z4904,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1758,Z5958,Z1758,Z1758⟩,⟨(R u121 Z2942 121),Z7076,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z650,Z4196,Z650,Z650⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5126,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2011,Z6258,Z2011,Z2011⟩,⟨(R u128 (R u111 Z3247 111) 128),Z7434,(R u128 (R u111 Z3247 111) 128),(R u128 (R u111 Z3247 111) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3546,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z799 u8 8),(R Z4568 u100 100),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1503,Z5357,Z1503,Z1503⟩,⟨Z2348,(R (R Z6667 u55 55) u119 119),Z2348,Z2348⟩⟩,⟨⟨Z290,Z3719,Z290,Z290⟩,⟨(R u91 Z980 91),(R Z4800 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1597 91),(R Z5570 u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R u116 (R Z2697 u100 100) 116) u124 124),Z6926,(R (R u116 (R Z2697 u100 100) 116) u124 124),(R (R u116 (R Z2697 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u10 Z475 10),(R Z3976 u8 8),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R (R Z1170 u21 21) u55 55),(R Z4945 u112 112),(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R Z1813 u100 100),Z6000,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u121 Z2979 121),Z7122,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z680,Z4268,Z680,Z680⟩,⟨Z1355,(R Z5162 u124 124),Z1355,Z1355⟩,⟨(R u57 Z2067 57),(R (R Z6342 u55 55) u119 119),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z3337,Z7504,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3593,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R Z828 u112 112),(R Z4652 u112 112),(R Z828 u112 112),(R Z828 u112 112)⟩,⟨Z1521,(R Z5415 u124 124),Z1521,Z1521⟩,⟨(R u111 Z2427 111),(R (R Z6746 u55 55) u119 119),(R u111 Z2427 111),(R u111 Z2427 111)⟩⟩,⟨⟨Z334,Z3764,Z334,Z334⟩,⟨(R u116 Z1022 116),(R Z4834 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1635,(R Z5695 u124 124),Z1635,Z1635⟩,⟨(R u54 Z2771 54),(R (R Z6957 u55 55) u119 119),(R u54 Z2771 54),(R u54 Z2771 54)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4040 u8 8) u124 124),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1210,Z5076,Z1210,Z1210⟩,⟨(R u37 Z1882 37),Z6062,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u57 Z3106 57),Z7312,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z706,Z4336,Z706,Z706⟩,⟨(R u91 Z1381 91),Z5195,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2145 108),Z6454,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z3385,Z7643,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3632,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z898,(R Z4733 u8 8),Z898,Z898⟩,⟨Z1539,Z5448,Z1539,Z1539⟩,⟨Z2511,Z6798,Z2511,Z2511⟩⟩,⟨⟨Z390,Z3829,Z390,Z390⟩,⟨(R u85 Z1079 85),(R Z4870 u8 8),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1659,(R (R Z5783 u100 100) u124 124),Z1659,Z1659⟩,⟨(R u57 Z2926 57),(R (R Z7007 u55 55) u119 119),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u108 Z598 108),Z4116,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1238,Z5096,Z1238,Z1238⟩,⟨(R u101 Z1933 101),Z6132,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u54 Z3167 54),(R (R Z7360 u55 55) u119 119),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨Z732,Z4416,Z732,Z732⟩,⟨(R u27 Z1398 27),Z5264,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u111 Z2207 111),Z6500,(R u111 Z2207 111),(R u111 Z2207 111)⟩,⟨Z3445,(R (R Z7710 u55 55) u119 119),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3493,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z771,Z4512,Z771,Z771⟩,⟨(R Z1473 u21 21),(R Z5330 u100 100),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u111 (R u101 Z2313 101) 111),(R (R Z6593 u55 55) u119 119),(R u111 (R u101 Z2313 101) 111),(R u111 (R u101 Z2313 101) 111)⟩⟩,⟨⟨(R Z192 u100 100),Z3690,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z934,(R Z4771 u8 8),Z934,Z934⟩,⟨(R u27 Z1566 27),(R Z5507 u124 124),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2619 u52 52) u55 55),Z6887,(R (R Z2619 u52 52) u55 55),(R (R Z2619 u52 52) u55 55)⟩⟩,⟨⟨(R u1 Z417 1),Z3875,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 Z1124 85),Z4921,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z1762 u100 100),Z5970,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2947 57),Z7085,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z668 u69 69),(R Z4216 u100 100),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5136,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2032 u38 38),Z6272,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u128 Z3299 128),Z7444,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3564,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z805,(R Z4584 u100 100),Z805,Z805⟩,⟨Z1507,(R Z5363 u100 100),Z1507,Z1507⟩,⟨(R Z2354 u38 38),Z6722,(R Z2354 u38 38),(R Z2354 u38 38)⟩⟩,⟨⟨(R Z296 u69 69),Z3733,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z992,(R (R Z4806 u8 8) u112 112),Z992,Z992⟩,⟨Z1608,(R Z5598 u100 100),Z1608,Z1608⟩,⟨(R u54 (R u37 Z2706 37) 54),Z6935,(R u54 (R u37 Z2706 37) 54),(R u54 (R u37 Z2706 37) 54)⟩⟩,⟨⟨(R u10 Z482 10),(R Z3992 u8 8),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u85 Z1177 85),(R Z4969 u100 100),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1819,(R (R Z6022 u55 55) u119 119),Z1819,Z1819⟩,⟨(R Z2998 u124 124),(R (R Z7135 u55 55) u119 119),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u10 Z684 10),Z4284,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u27 Z1362 27),(R (R Z5175 u112 112) u124 124),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u121 Z2096 121),Z6358,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z3352,Z7513,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3599,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u1 Z840 1),(R Z4668 u112 112),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1526,Z5431,Z1526,Z1526⟩,⟨(R (R u111 Z2432 111) u112 112),Z6768,(R (R u111 Z2432 111) u112 112),(R (R u111 Z2432 111) u112 112)⟩⟩,⟨⟨(R Z350 u69 69),Z3786,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u116 Z1028 116),(R (R Z4842 u8 8) u112 112),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u128 Z1642 128),(R Z5712 u100 100),(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u54 (R Z2778 u38 38) 54),Z6974,(R u54 (R Z2778 u38 38) 54),(R u54 (R Z2778 u38 38) 54)⟩⟩,⟨⟨(R u91 Z557 91),Z4056,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1219,(R Z5081 u112 112),Z1219,Z1219⟩,⟨(R u101 Z1889 101),Z6078,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 Z3118 57),Z7333,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z713,Z4356,Z713,Z713⟩,⟨(R u91 Z1385 91),(R Z5201 u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2157 108),Z6464,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z3412,Z7652,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z151,Z3639,Z151,Z151⟩,⟨Z906,(R Z4751 u8 8),Z906,Z906⟩,⟨Z1543,(R Z5454 u100 100),Z1543,Z1543⟩,⟨Z2541,Z6819,Z2541,Z2541⟩⟩,⟨⟨Z394,Z3837,Z394,Z394⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z4876 u8 8) u112 112),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5804 u124 124),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u121 Z2930 121),Z7053,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u108 Z610 108),Z4140,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1243,Z5103,Z1243,Z1243⟩,⟨(R u101 Z1940 101),(R (R Z6162 u55 55) u119 119),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u128 Z3187 128),Z7371,(R u128 Z3187 128),(R u128 Z3187 128)⟩⟩,⟨⟨(R Z747 u47 47),Z4436,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u27 Z1402 27),(R (R Z5274 u100 100) u124 124),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R (R u108 (R Z2270 u100 100) 108) u112 112) u124 124),(R (R Z6526 u55 55) u119 119),(R (R (R u108 (R Z2270 u100 100) 108) u112 112) u124 124),(R (R (R u108 (R Z2270 u100 100) 108) u112 112) u124 124)⟩,⟨Z3460,(R (R Z7739 u55 55) u119 119),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3510,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z781,Z4532,Z781,Z781⟩,⟨(R u85 Z1482 85),(R Z5345 u112 112),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u101 Z2322 101),Z6606,(R u101 Z2322 101),(R u101 Z2322 101)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3696,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z945 27),(R (R Z4781 u8 8) u124 124),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1580 91),(R Z5532 u100 100),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2646 u119 119),Z6895,(R Z2646 u119 119),(R Z2646 u119 119)⟩⟩,⟨⟨(R Z455 u74 74),Z3881,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1132,Z4926,Z1132,Z1132⟩,⟨Z1773,Z5982,Z1773,Z1773⟩,⟨(R u57 Z2951 57),(R (R Z7093 u55 55) u119 119),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u10 Z672 10),Z4236,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u10 Z1321 10),Z5142,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6294,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u128 (R (R Z3313 u112 112) u124 124) 128),Z7455,(R u128 (R (R Z3313 u112 112) u124 124) 128),(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3572,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z811,Z4608,Z811,Z811⟩,⟨Z1511,(R (R Z5375 u100 100) u112 112),Z1511,Z1511⟩,⟨(R Z2376 u112 112),Z6732,(R Z2376 u112 112),(R Z2376 u112 112)⟩⟩,⟨⟨Z317,Z3746,Z317,Z317⟩,⟨Z1006,(R Z4811 u8 8),Z1006,Z1006⟩,⟨Z1620,Z5648,Z1620,Z1620⟩,⟨(R u54 Z2754 54),Z6940,(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨Z512,(R Z4008 u8 8),Z512,Z512⟩,⟨(R u85 Z1188 85),(R (R Z5014 u100 100) u112 112),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6038,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7150 u55 55) u119 119),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u10 Z688 10),Z4300,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u27 Z1369 27),Z5181,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2117,Z6369,Z2117,Z2117⟩,⟨Z3372,Z7531,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3604,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u65 Z866 65),Z4692,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1530,Z5437,Z1530,Z1530⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z6773,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z382,Z3792,Z382,Z382⟩,⟨Z1032,(R Z4847 u8 8),Z1032,Z1032⟩,⟨Z1646,Z5723,Z1646,Z1646⟩,⟨(R (R (R Z2884 u52 52) u55 55) u64 64),Z6986,(R (R (R Z2884 u52 52) u55 55) u64 64),(R (R (R Z2884 u52 52) u55 55) u64 64)⟩⟩,⟨⟨(R u10 Z567 10),Z4076,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R Z1225 u8 8),Z5087,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z1894 101),(R (R Z6095 u55 55) u119 119),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z3136 121),(R (R Z7341 u55 55) u119 119),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z720 u74 74),Z4372,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1390 91),Z5216,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2193 u44 44) u47 47),(R (R Z6485 u55 55) u119 119),(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,⟨Z3418,(R (R Z7665 u55 55) u119 119),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3645,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z914,(R Z4756 u8 8),Z914,Z914⟩,⟨Z1547,(R Z5469 u100 100),Z1547,Z1547⟩,⟨(R Z2565 u52 52),(R (R Z6827 u55 55) u119 119),(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨Z398,Z3854,Z398,Z398⟩,⟨Z1106,(R (R Z4885 u8 8) u112 112),Z1106,Z1106⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z5844 u112 112) u124 124),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2934 121),Z7058,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z621,Z4156,Z621,Z621⟩,⟨Z1248,(R Z5112 u124 124),Z1248,Z1248⟩,⟨(R u37 Z1962 37),Z6238,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u128 Z3197 128),Z7400,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u111 Z754 111),Z4456,(R u111 Z754 111),(R u111 Z754 111)⟩,⟨(R u91 Z1422 91),(R (R Z5295 u112 112) u124 124),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R (R u108 (R Z2274 u100 100) 108) u112 112) u124 124),Z6535,(R (R (R u108 (R Z2274 u100 100) 108) u112 112) u124 124),(R (R (R u108 (R Z2274 u100 100) 108) u112 112) u124 124)⟩,⟨Z3467,Z7770,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3475,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u111 Z760 111),(R Z4476 u100 100),(R u111 Z760 111),(R u111 Z760 111)⟩,⟨(R Z1446 u124 124),Z5315,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u37 Z2285 37),(R (R Z6561 u55 55) u119 119),(R u37 Z2285 37),(R u37 Z2285 37)⟩⟩,⟨⟨Z178,Z3658,Z178,Z178⟩,⟨Z926,(R Z4762 u8 8),Z926,Z926⟩,⟨Z1553,Z5479,Z1553,Z1553⟩,⟨(R u116 Z2582 116),Z6842,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z403,Z3862,Z403,Z403⟩,⟨(R u54 Z1111 54),(R (R Z4898 u8 8) u124 124),(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R Z1735 u38 38),(R (R Z5946 u55 55) u119 119),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2939 121),Z7070,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z643,(R Z4180 u124 124),Z643,Z643⟩,⟨Z1253,Z5122,Z1253,Z1253⟩,⟨(R u111 (R u101 Z1995 101) 111),Z6252,(R u111 (R u101 Z1995 101) 111),(R u111 (R u101 Z1995 101) 111)⟩,⟨(R (R Z3233 u55 55) u64 64),Z7425,(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3539,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z793,Z4552,Z793,Z793⟩,⟨Z1500,(R Z5353 u100 100),Z1500,Z1500⟩,⟨Z2341,(R (R Z6624 u55 55) u119 119),Z2341,Z2341⟩⟩,⟨⟨(R Z272 u38 38),Z3708,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z971 91),(R (R Z4792 u8 8) u112 112),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1591 91),(R Z5549 u100 100),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u124 124),Z6922,(R (R u116 (R Z2694 u100 100) 116) u124 124),(R (R u116 (R Z2694 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u10 Z471 10),Z3886,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1148,(R Z4934 u124 124),Z1148,Z1148⟩,⟨Z1789,Z5994,Z1789,Z1789⟩,⟨(R u57 Z2956 57),(R (R Z7116 u55 55) u119 119),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u10 Z677 10),Z4256,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1348,(R Z5158 u112 112),Z1348,Z1348⟩,⟨(R Z2061 u112 112),Z6326,(R Z2061 u112 112),(R Z2061 u112 112)⟩,⟨Z3321,Z7501,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3579,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z825 u112 112),Z4636,(R Z825 u112 112),(R Z825 u112 112)⟩,⟨Z1518,(R (R Z5400 u112 112) u124 124),Z1518,Z1518⟩,⟨(R Z2381 u112 112),Z6739,(R Z2381 u112 112),(R Z2381 u112 112)⟩⟩,⟨⟨(R Z324 u8 8),Z3760,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1018,(R (R Z4831 u8 8) u112 112),Z1018,Z1018⟩,⟨(R Z1631 u64 64),(R Z5668 u100 100),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u54 Z2764 54),Z6950,(R u54 Z2764 54),(R u54 Z2764 54)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4028 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1205,Z5072,Z1205,Z1205⟩,⟨(R u37 Z1879 37),Z6046,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z7305 u55 55) u119 119),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z700,Z4324,Z700,Z700⟩,⟨(R u91 Z1378 91),(R Z5191 u124 124),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u10 Z2137 10),(R (R Z6393 u55 55) u119 119),(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨Z3380,(R (R Z7555 u55 55) u119 119),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3618,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z885,Z4716,Z885,Z885⟩,⟨Z1536,Z5442,Z1536,Z1536⟩,⟨(R u57 Z2490 57),(R (R Z6791 u55 55) u119 119),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z387,Z3816,Z387,Z387⟩,⟨(R u85 Z1070 85),(R (R Z4864 u8 8) u100 100),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u128 Z1651 128),(R Z5751 u124 124),(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R u57 Z2915 57),(R (R Z6999 u55 55) u119 119),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z582,Z4100,Z582,Z582⟩,⟨Z1234,(R Z5092 u100 100),Z1234,Z1234⟩,⟨(R u101 Z1901 101),Z6124,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z3155,Z7353,Z3155,Z3155⟩⟩,⟨⟨Z725,(R Z4396 u112 112),Z725,Z725⟩,⟨(R u27 Z1395 27),(R Z5255 u124 124),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u111 (R u108 Z2201 108) 111),Z6496,(R u111 (R u108 Z2201 108) 111),(R u111 (R u108 Z2201 108) 111)⟩,⟨Z3437,Z7697,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3488,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u111 Z766 111),Z4500,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨(R Z1469 u21 21),Z5327,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u101 Z2307 101),Z6570,(R u101 Z2307 101),(R u101 Z2307 101)⟩⟩,⟨⟨(R Z189 u100 100),Z3668,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z931,(R Z4767 u8 8),Z931,Z931⟩,⟨(R u27 Z1560 27),Z5497,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2594,Z6857,Z2594,Z2594⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3868,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u54 Z1115 54),Z4905,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R Z1759 u100 100),Z5960,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2943 121),(R (R Z7080 u55 55) u119 119),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z656,Z4200,Z656,Z656⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5129,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2016,Z6262,Z2016,Z2016⟩,⟨(R u111 Z3253 111),Z7435,(R u111 Z3253 111),(R u111 Z3253 111)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3547,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R Z801 u8 8),(R Z4572 u100 100),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1504,(R Z5360 u124 124),Z1504,Z1504⟩,⟨(R Z2350 u38 38),(R (R Z6668 u55 55) u119 119),(R Z2350 u38 38),(R Z2350 u38 38)⟩⟩,⟨⟨Z293,Z3721,Z293,Z293⟩,⟨(R u91 Z982 91),(R Z4801 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u91 Z1598 91),Z5575,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u124 124),(R (R Z6930 u55 55) u119 119),(R (R u116 (R Z2698 u100 100) 116) u124 124),(R (R u116 (R Z2698 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u10 Z478 10),(R Z3980 u8 8),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R (R Z1174 u21 21) u55 55),Z4953,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R Z1814 u100 100),Z6006,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2980 121),(R (R Z7126 u55 55) u119 119),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z681,Z4272,Z681,Z681⟩,⟨(R Z1356 u74 74),Z5163,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u57 Z2070 57),(R (R Z6343 u55 55) u119 119),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z3339,Z7506,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z88,Z3595,Z88,Z88⟩,⟨(R Z829 u112 112),(R Z4656 u112 112),(R Z829 u112 112),(R Z829 u112 112)⟩,⟨Z1522,(R Z5416 u124 124),Z1522,Z1522⟩,⟨(R (R u111 Z2429 111) u112 112),Z6764,(R (R u111 Z2429 111) u112 112),(R (R u111 Z2429 111) u112 112)⟩⟩,⟨⟨(R Z347 u69 69),Z3769,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u116 Z1025 116),(R Z4836 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u128 Z1636 128),Z5703,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u54 (R Z2774 u38 38) 54),Z6971,(R u54 (R Z2774 u38 38) 54),(R u54 (R Z2774 u38 38) 54)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4044 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1212,Z5077,Z1212,Z1212⟩,⟨(R u37 Z1883 37),Z6066,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u57 Z3110 57),Z7314,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z707,(R Z4344 u112 112),Z707,Z707⟩,⟨(R u91 Z1382 91),Z5197,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2148,Z6456,Z2148,Z2148⟩,⟨Z3386,Z7644,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z901,(R Z4734 u8 8),Z901,Z901⟩,⟨Z1540,(R Z5451 u124 124),Z1540,Z1540⟩,⟨(R u121 Z2516 121),Z6800,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z391,Z3830,Z391,Z391⟩,⟨(R u85 Z1083 85),(R Z4872 u8 8),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5784 u100 100),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u57 Z2927 57),Z7010,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4120,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1239,(R Z5099 u124 124),Z1239,Z1239⟩,⟨(R u101 Z1935 101),Z6138,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u54 Z3175 54),Z7362,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z735,Z4424,Z735,Z735⟩,⟨(R u27 Z1399 27),(R Z5265 u124 124),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u111 Z2209 111),Z6510,(R u111 Z2209 111),(R u111 Z2209 111)⟩,⟨Z3446,(R (R Z7721 u55 55) u119 119),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z777,(R Z4516 u100 100),Z777,Z777⟩,⟨(R u85 Z1475 85),Z5338,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u111 (R u101 Z2316 101) 111),(R (R Z6594 u55 55) u119 119),(R u111 (R u101 Z2316 101) 111),(R u111 (R u101 Z2316 101) 111)⟩⟩,⟨⟨(R Z193 u100 100),Z3691,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z935,(R (R Z4774 u8 8) u100 100),Z935,Z935⟩,⟨(R u27 Z1570 27),Z5508,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2623 116),Z6889,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3876,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1126 85),Z4922,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1763,Z5972,Z1763,Z1763⟩,⟨(R u57 Z2948 57),Z7086,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4220,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5137,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6285 u55 55) u119 119),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u128 Z3305 128),Z7447,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3566,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z806,(R Z4588 u100 100),Z806,Z806⟩,⟨Z1508,(R Z5370 u124 124),Z1508,Z1508⟩,⟨(R Z2355 u38 38),Z6723,(R Z2355 u38 38),(R Z2355 u38 38)⟩⟩,⟨⟨(R Z297 u69 69),Z3742,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z995,(R Z4807 u8 8),Z995,Z995⟩,⟨Z1609,Z5602,Z1609,Z1609⟩,⟨(R u54 (R u37 Z2708 37) 54),Z6936,(R u54 (R u37 Z2708 37) 54),(R u54 (R u37 Z2708 37) 54)⟩⟩,⟨⟨(R u10 Z483 10),(R Z3996 u8 8),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨Z1180,(R Z5002 u100 100),Z1180,Z1180⟩,⟨Z1822,(R (R Z6023 u55 55) u119 119),Z1822,Z1822⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7139,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z685,(R Z4288 u112 112),Z685,Z685⟩,⟨(R u27 Z1363 27),(R Z5176 u112 112),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u121 Z2100 121),Z6362,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z3353,(R (R Z7520 u55 55) u119 119),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3601,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z852 u21 21),(R Z4672 u112 112),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1527,Z5432,Z1527,Z1527⟩,⟨(R (R u111 Z2433 111) u112 112),Z6769,(R (R u111 Z2433 111) u112 112),(R (R u111 Z2433 111) u112 112)⟩⟩,⟨⟨(R Z352 u69 69),Z3787,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1029,(R Z4843 u8 8),Z1029,Z1029⟩,⟨Z1643,(R Z5713 u100 100),Z1643,Z1643⟩,⟨(R u54 (R Z2779 u38 38) 54),Z6976,(R u54 (R Z2779 u38 38) 54),(R u54 (R Z2779 u38 38) 54)⟩⟩,⟨⟨Z560,Z4064,Z560,Z560⟩,⟨(R Z1222 u8 8),Z5082,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1890 101),Z6080,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z3123 57),Z7334,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z717,(R Z4360 u124 124),Z717,Z717⟩,⟨(R u91 Z1387 91),(R Z5205 u124 124),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2160,Z6469,Z2160,Z2160⟩,⟨Z3413,Z7654,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z161,Z3641,Z161,Z161⟩,⟨Z908,(R Z4752 u8 8),Z908,Z908⟩,⟨Z1544,Z5460,Z1544,Z1544⟩,⟨(R u54 Z2547 54),Z6820,(R u54 Z2547 54),(R u54 Z2547 54)⟩⟩,⟨⟨Z395,Z3839,Z395,Z395⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4879 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5805,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u121 Z2931 121),Z7054,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4144,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1244,(R Z5105 u100 100),Z1244,Z1244⟩,⟨(R Z1957 u118 118),(R (R Z6163 u55 55) u119 119),(R Z1957 u118 118),(R Z1957 u118 118)⟩,⟨(R u128 Z3188 128),(R (R Z7375 u55 55) u119 119),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨(R Z749 u47 47),(R Z4444 u112 112),(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R u27 Z1403 27),(R Z5282 u124 124),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R u108 (R Z2271 u100 100) 108) u112 112),(R (R Z6527 u55 55) u119 119),(R (R u108 (R Z2271 u100 100) 108) u112 112),(R (R u108 (R Z2271 u100 100) 108) u112 112)⟩,⟨Z3462,Z7742,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3512,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z783,Z4536,Z783,Z783⟩,⟨(R u85 Z1487 85),(R Z5349 u124 124),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2329,Z6608,Z2329,Z2329⟩⟩,⟨⟨Z247,Z3699,Z247,Z247⟩,⟨(R u27 Z951 27),(R Z4782 u8 8),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u91 Z1584 91),(R Z5535 u112 112),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2674 116),(R (R Z6899 u55 55) u119 119),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u10 Z460 10),Z3882,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1133,(R Z4927 u100 100),Z1133,Z1133⟩,⟨Z1784,Z5986,Z1784,Z1784⟩,⟨(R u57 Z2952 57),Z7108,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z673,Z4240,Z673,Z673⟩,⟨(R u10 Z1324 10),Z5144,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2053,Z6310,Z2053,Z2053⟩,⟨(R u128 (R (R Z3315 u112 112) u124 124) 128),(R (R Z7459 u55 55) u119 119),(R u128 (R (R Z3315 u112 112) u124 124) 128),(R u128 (R (R Z3315 u112 112) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3574,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z814,(R Z4612 u124 124),Z814,Z814⟩,⟨Z1512,(R Z5378 u100 100),Z1512,Z1512⟩,⟨(R Z2377 u112 112),Z6734,(R Z2377 u112 112),(R Z2377 u112 112)⟩⟩,⟨⟨Z320,Z3747,Z320,Z320⟩,⟨(R Z1011 u52 52),(R (R Z4816 u8 8) u100 100),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1623,(R Z5653 u100 100),Z1623,Z1623⟩,⟨(R u54 Z2755 54),(R (R Z6944 u55 55) u119 119),(R u54 Z2755 54),(R u54 Z2755 54)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4012 u8 8) u100 100),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1199 u119 119),(R Z5017 u100 100),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6040,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7161 u55 55) u119 119),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u10 Z689 10),(R Z4304 u124 124),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u27 Z1371 27),Z5182,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u10 Z2124 10),Z6370,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨Z3373,Z7533,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4696,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1531,Z5438,Z1531,Z1531⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R Z6777 u55 55) u119 119),(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z383,Z3810,Z383,Z383⟩,⟨(R u116 Z1033 116),(R Z4853 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u128 Z1647 128),(R Z5734 u112 112),(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u128 (R u116 Z2902 116) 128),(R (R Z6990 u55 55) u119 119),(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨Z570,Z4080,Z570,Z570⟩,⟨(R Z1227 u8 8),Z5088,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z1895 101),(R (R Z6096 u55 55) u119 119),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z3138 121),Z7343,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z721,Z4376,Z721,Z721⟩,⟨(R u91 Z1391 91),(R Z5219 u124 124),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2194 u44 44),(R (R Z6486 u55 55) u119 119),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3420,(R (R Z7676 u55 55) u119 119),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3652,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z918,(R Z4757 u8 8),Z918,Z918⟩,⟨Z1548,(R (R Z5470 u100 100) u124 124),Z1548,Z1548⟩,⟨(R u116 Z2570 116),Z6829,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨Z399,Z3858,Z399,Z399⟩,⟨Z1107,(R (R Z4887 u8 8) u112 112),Z1107,Z1107⟩,⟨Z1712,(R (R Z5847 u112 112) u124 124),Z1712,Z1712⟩,⟨(R u121 Z2935 121),Z7059,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z631,(R Z4164 u112 112),Z631,Z631⟩,⟨Z1249,Z5113,Z1249,Z1249⟩,⟨(R u37 Z1971 37),Z6245,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u128 Z3200 128),Z7403,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z755,(R Z4460 u124 124),Z755,Z755⟩,⟨(R u91 Z1423 91),(R Z5300 u124 124),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R (R u108 (R Z2275 u100 100) 108) u112 112) u124 124),Z6536,(R (R (R u108 (R Z2275 u100 100) 108) u112 112) u124 124),(R (R (R u108 (R Z2275 u100 100) 108) u112 112) u124 124)⟩,⟨Z3469,(R (R Z7774 u55 55) u119 119),Z3469,Z3469⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41547 ok41547)
