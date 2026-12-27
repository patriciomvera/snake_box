import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s36411 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1008889888743620632) (lf 90119) (lf 90119)) (node (lf 128104447402149) (lf 1135023664531472408) (lf 128104447402149) (lf 128104447402149)) (node (lf 663630) (lf 1117018063457157220) (lf 663630) (lf 663630)) (node (lf 140203907735759) (lf 6936714436824497684488) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1879154698) (lf 107214062059566) (lf 1879154698) (lf 1879154698)) (node (lf 1515671) (lf 8486313007608072929308) (lf 1515671) (lf 1515671)) (node (lf 68176164135002) (lf 9298185936127558189114) (lf 68176164135002) (lf 68176164135002)) (node (lf 1040503) (lf 8560027917512914272268) (lf 1040503) (lf 1040503))) (node (node (lf 102814874558611) (lf 1116998270033264704) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916399665325) (lf 8264952079822667284510) (lf 103916399665325) (lf 103916399665325)) (node (lf 141302345490641) (lf 1144046262183510118) (lf 141302345490641) (lf 141302345490641)) (node (lf 9445872513900345000124) (lf 8191201123528620867598) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15100780697) (lf 139654083993726) (lf 15100780697) (lf 15100780697)) (node (lf 8486430125394151096454) (lf 1035937876733116456) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803303) (lf 936847139790258212) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457321) (lf 8560226089090658467876) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1597579) (lf 878307490923020316) (lf 1597579) (lf 1597579)) (node (lf 130303739076749) (lf 6862900449926877265948) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698602707) (lf 131954818531374) (lf 14698602707) (lf 14698602707)) (node (lf 132507192074449) (lf 8781496930589865377800) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7600842271574514024582) (lf 138550008963196) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4362543145) (lf 7896071240443822080028) (lf 4362543145) (lf 4362543145)) (node (lf 139103053717661) (lf 9371954901322555981888) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153058410315284664) (lf 8191201122429109239820) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51129237069837) (lf 136352864755832) (lf 51129237069837) (lf 51129237069837)) (node (lf 9298023808194401697948) (lf 9150620975343705309214) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 59930430971941) (lf 1062947927477813256) (lf 59930430971941) (lf 59930430971941)) (node (lf 9445881521099734106334) (lf 9445669792535699652622) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1017911383462019235) (lf 7895909108658213191704) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 876635) (lf 1080990365681238056) (lf 876635) (lf 876635)) (node (lf 9150666052579048063144) (lf 1112510067527876678) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3506491) (lf 7674737350748855124028) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4764917767) (lf 1134992877333479452) (lf 4764917767) (lf 4764917767)) (node (lf 130854635823270) (lf 8264898035527627112476) (lf 130854635823270) (lf 130854635823270)) (node (lf 118211661586583) (lf 8486340042399976734772) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056437) (lf 9445723832432693313544) (lf 2056437) (lf 2056437))) (node (node (lf 14161240211) (lf 878307492533633076) (lf 14161240211) (lf 14161240211)) (node (lf 9150449853405299277976) (lf 1117009266290393116) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123710025195735) (lf 1117015866312949856) (lf 123710025195735) (lf 123710025195735)) (node (lf 16846250171) (lf 8191345237617185357836) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719730829) (lf 1008923977362178134) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953575583) (lf 8412499016312405999656) (lf 12953575583) (lf 12953575583)) (node (lf 1099005867797004452) (lf 936825693676134412) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 141304359002361) (lf 936833390257455130) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 125905424130181) (lf 9297870665461944008728) (lf 125905424130181) (lf 125905424130181)) (node (lf 8634058124478226382986) (lf 109963243782196) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 7315734628) (lf 1153057309863182440) (lf 7315734628) (lf 7315734628)) (node (lf 3482023) (lf 8191345269503022563398) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2684551177) (lf 107213927809064) (lf 2684551177) (lf 2684551177)) (node (lf 1466515) (lf 6641611578635998052380) (lf 1466515) (lf 1466515)) (node (lf 6376104027) (lf 9298276004821570879540) (lf 6376104027) (lf 6376104027)) (node (lf 8121131109) (lf 8781289767206029213708) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429642887) (lf 131953878720570) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 9298185919634883772444) (lf 1548349) (lf 1548349)) (node (lf 9371950412022486253726) (lf 1117010369560117334) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224768189) (lf 7674539167076483022862) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 105014032031887) (lf 1144037463741677664) (lf 105014032031887) (lf 105014032031887)) (node (lf 17248559293) (lf 7896044225443127574568) (lf 17248559293) (lf 17248559293)) (node (lf 9076870068535266394310) (lf 806234502782550030) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141303956250817) (lf 8191345245313766752282) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 11342766243) (lf 954865385784950808) (lf 11342766243) (lf 11342766243)) (node (lf 6375989263) (lf 14228717740) (lf 6375989263) (lf 6375989263)) (node (lf 130307497500845) (lf 8781280757807751200776) (lf 130307497500845) (lf 130307497500845)) (node (lf 3408255) (lf 8781650092559614853200) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 18692905713670) (lf 131954482806808) (lf 18692905713670) (lf 18692905713670)) (node (lf 828755251310133384) (lf 8486511163792654336024) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14027448521) (lf 1135043457082949752) (lf 14027448521) (lf 14027448521)) (node (lf 140203773452463) (lf 9445471630853560107016) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11611119757) (lf 107214867365946) (lf 11611119757) (lf 11611119757)) (node (lf 1466519) (lf 7084387479601361141788) (lf 1466519) (lf 1466519)) (node (lf 68176164134940) (lf 1026930679088971840) (lf 68176164134940) (lf 68176164134940)) (node (lf 2089207) (lf 846753699786473484) (lf 2089207) (lf 2089207))) (node (node (lf 120409073901723) (lf 1144019867797536832) (lf 120409073901723) (lf 120409073901723)) (node (lf 139100906021037) (lf 9297969747952281223198) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101305041) (lf 806221308240166920) (lf 15101305041) (lf 15101305041)) (node (lf 2089087) (lf 7674737325460087685134) (lf 2089087) (lf 2089087))) (node (node (lf 1581209) (lf 1144050654123114616) (lf 1581209) (lf 1581209)) (node (lf 114912455614601) (lf 1144024267790204968) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835915945) (lf 135803645329450) (lf 136904835915945) (lf 136904835915945)) (node (lf 3424565) (lf 936857579513495594) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7158066364012550996100) (lf 116561320050716) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129753983254668) (lf 8412426952121298173980) (lf 129753983254668) (lf 129753983254668)) (node (lf 134155184283858) (lf 131955623837742) (lf 134155184283858) (lf 134155184283858)) (node (lf 141303419347153) (lf 8191246156226359771144) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1171593) (lf 109964250431534) (lf 1171593) (lf 1171593)) (node (lf 8120639529) (lf 9298023790048298139676) (lf 8120639529) (lf 8120639529)) (node (lf 9298167940976811278492) (lf 1135039060378615872) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8523849851) (lf 8117459182130410602508) (lf 8523849851) (lf 8523849851))) (node (node (lf 6241624093) (lf 139651400097918) (lf 6241624093) (lf 6241624093)) (node (lf 4362592315) (lf 837764099965665320) (lf 4362592315) (lf 4362592315)) (node (lf 7852564517) (lf 806222408020246540) (lf 7852564517) (lf 7852564517)) (node (lf 9408965512754617893054) (lf 8781641049076476379150) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 54979071377445) (lf 1080949682676662296) (lf 54979071377445) (lf 54979071377445)) (node (lf 1794253) (lf 9298275998224501112872) (lf 1794253) (lf 1794253)) (node (lf 9150666052578913616040) (lf 1153057307581481030) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3440961) (lf 8191291220809935880252) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208302727) (lf 810734803673841694) (lf 11208302727) (lf 11208302727)) (node (lf 4362461225) (lf 9150341751067296202780) (lf 4362461225) (lf 4362461225)) (node (lf 1108003719927611542) (lf 954868686198931508) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056439) (lf 9445777875628221857800) (lf 2056439) (lf 2056439))) (node (node (lf 3489857554) (lf 1026919680415924276) (lf 3489857554) (lf 3489857554)) (node (lf 67623924883483) (lf 8486466129995403804700) (lf 67623924883483) (lf 67623924883483)) (node (lf 140202833862863) (lf 131956697792612) (lf 140202833862863) (lf 140202833862863)) (node (lf 70926889492573) (lf 9445723834631716569100) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10551816850382935736334) (lf 1117010368419266646) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17114325179) (lf 9297942731852075089960) (lf 17114325179) (lf 17114325179)) (node (lf 61029942616135) (lf 990890333708189708) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304358969585) (lf 8117414153830718210074) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 125906229436549) (lf 116559776514072) (lf 125906229436549) (lf 125906229436549)) (node (lf 14832738445) (lf 864793394579767354) (lf 14832738445) (lf 14832738445)) (node (lf 139104396091627) (lf 1153052358504087662) (lf 139104396091627) (lf 139104396091627)) (node (lf 3375481) (lf 9445723866517553774662) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13490266249) (lf 109962438205480) (lf 13490266249) (lf 13490266249)) (node (lf 103916265447589) (lf 7895990175650529263644) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832853203) (lf 1008916280176803898) (lf 14832853203) (lf 14832853203)) (node (lf 16980582645) (lf 7674539165976971395084) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268893321) (lf 1135014320964337722) (lf 10268893321) (lf 10268893321)) (node (lf 33539064504349) (lf 1117024659453181980) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010329693) (lf 138554572963964) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224719085) (lf 8781343811501069385742) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8191210140077751713934) (lf 1117018061242564708) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1728707) (lf 9150422822457658785832) (lf 1728707) (lf 1728707)) (node (lf 9076870067985174806694) (lf 1112503466699915278) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 9482770506747171569856) (lf 9445777885523826507802) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 15503515811) (lf 8486340027006813945880) (lf 15503515811) (lf 15503515811)) (node (lf 16040730831) (lf 16107765932) (lf 16040730831) (lf 16040730831)) (node (lf 8855504637150434525356) (lf 7305550239107557474312) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 878287699444989976) (lf 8781650099156684619868) (lf 878287699444989976) (lf 878287699444989976))))) (node (node (node (node (lf 1335429) (lf 711654512359882780) (lf 1335429) (lf 1335429)) (node (lf 1044936279962452104) (lf 8486529178191163850776) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15101206729) (lf 8486313017503677579310) (lf 15101206729) (lf 15101206729)) (node (lf 8855513644349823500462) (lf 999873890375516168) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1171471) (lf 13423370412) (lf 1171471) (lf 1171471)) (node (lf 1368215) (lf 8412553052910864777244) (lf 1368215) (lf 1368215)) (node (lf 139103053766869) (lf 1135017070146060352) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658034793) (lf 999876089398771724) (lf 8658034793) (lf 8658034793))) (node (node (lf 8043618172539944263818) (lf 123158725222496) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557073053) (lf 9150449838557864919070) (lf 106115557073053) (lf 106115557073053)) (node (lf 6913040483) (lf 806234502379896840) (lf 6913040483) (lf 6913040483)) (node (lf 115457138711701987074490430) (lf 8707754993589701623822) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1008911880251736216) (lf 5829873772398985314328) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 114362699792520) (lf 1117009267095699496) (lf 114362699792520) (lf 114362699792520)) (node (lf 132506789388457) (lf 1112497972228702268) (lf 132506789388457) (lf 132506789388457)) (node (lf 3408183) (lf 990906273405468714) (lf 3408183) (lf 3408183)))) (node (node (node (lf 90169349832837) (lf 1026906486276390940) (lf 90169349832837) (lf 90169349832837)) (node (lf 3154468879) (lf 9297870667660967264284) (lf 3154468879) (lf 3154468879)) (node (lf 134155184283858) (lf 8486529190285791756334) (lf 134155184283858) (lf 134155184283858)) (node (lf 1153054011731837136) (lf 8191291192222633558024) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1712269) (lf 1035935128356700206) (lf 1712269) (lf 1712269)) (node (lf 12416622745) (lf 1035937875927810076) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701911) (lf 136353670561912) (lf 69825498701911) (lf 69825498701911)) (node (lf 8255135803) (lf 8781541968785162420236) (lf 8255135803) (lf 8255135803))) (node (node (lf 12684861595) (lf 125358553784420) (lf 12684861595) (lf 12684861595)) (node (lf 4228341807) (lf 1026915284315570216) (lf 4228341807) (lf 4228341807)) (node (lf 130307497681061) (lf 1112473779751305228) (lf 130307497681061) (lf 130307497681061)) (node (lf 70927023841345) (lf 8781650056275731136526) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 99517413499043) (lf 6420178589958019465240) (lf 99517413499043) (lf 99517413499043)) (node (lf 1794255) (lf 116559910895662) (lf 1794255) (lf 1794255)) (node (lf 7449960491) (lf 1112516665268830288) (lf 7449960491) (lf 7449960491)) (node (lf 3514795) (lf 9445669817824467091516) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355835527) (lf 116561320067102) (lf 13355835527) (lf 13355835527)) (node (lf 524334) (lf 864785696924631068) (lf 524334) (lf 524334)) (node (lf 6510272537) (lf 1135017069340753972) (lf 6510272537) (lf 6510272537)) (node (lf 2056403) (lf 639588115719241740) (lf 2056403) (lf 2056403))) (node (node (lf 5838675991) (lf 1116999922052169780) (lf 5838675991) (lf 5838675991)) (node (lf 138001528627387) (lf 8486511165991677591580) (lf 138001528627387) (lf 138001528627387)) (node (lf 140202699612319) (lf 1117019164847833190) (lf 140202699612319) (lf 140202699612319)) (node (lf 114852675792889672658419804) (lf 9445732841830971326476) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10671579279) (lf 1035951072684589152) (lf 10671579279) (lf 10671579279)) (node (lf 9371810785588751483038) (lf 8264952085320225423400) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 131407277777123) (lf 1044912086343639052) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304358772929) (lf 8191246166121964421146) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 8412526037914533249156) (lf 6862999526919656341528) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436465223) (lf 1135009372222488634) (lf 5436465223) (lf 5436465223)) (node (lf 139104396091621) (lf 630578717441228808) (lf 139104396091621) (lf 139104396091621)) (node (lf 3473785) (lf 9445732873716808532038) (lf 3473785) (lf 3473785)))) (node (node (node (lf 122891) (lf 1008913530189774888) (lf 122891) (lf 122891)) (node (lf 9002857885867424759972) (lf 9150368772665060474908) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16846151899) (lf 1144024268998164538) (lf 16846151899) (lf 16846151899)) (node (lf 16980549861) (lf 8707556834106585333772) (lf 16980549861) (lf 16980549861))) (node (node (lf 32437673631771) (lf 116561320345664) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723839311925) (lf 9372062967922403770396) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510321745) (lf 1144046261780856928) (lf 6510321745) (lf 6510321745)) (node (lf 141304224653501) (lf 8117306060842591354894) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1302681) (lf 1144039659006836836) (lf 1302681) (lf 1302681)) (node (lf 47284235067398) (lf 954868685393625128) (lf 47284235067398) (lf 47284235067398)) (node (lf 66527500754985) (lf 1062947927880466446) (lf 66527500754985) (lf 66527500754985)) (node (lf 3547567) (lf 7674692301558441803812) (lf 3547567) (lf 3547567))) (node (node (lf 8486285992611741450374) (lf 963880281621315608) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893165199) (lf 117661972660310) (lf 13893165199) (lf 13893165199)) (node (lf 1957999) (lf 8559928836122088685576) (lf 1957999) (lf 1957999)) (lf 878297595049787416)))) (node (node (node (node (lf 1335431) (lf 878297595318222876) (lf 1335431) (lf 1335431)) (node (lf 477406852154671114) (lf 9298194924635115274264) (lf 477406852154671114) (lf 477406852154671114)) (node (lf 49483795292178) (lf 1080969475362652206) (lf 49483795292178) (lf 49483795292178)) (node (lf 132507192107241) (lf 7674692286165279014920) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2877899257575230226438) (lf 125355869429860) (lf 2877899257575230226438) (lf 2877899257575230226438)) (node (lf 4362543157) (lf 9297996768450533867548) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218709) (lf 1135023667215827008) (lf 139103322218709) (lf 139103322218709)) (node (lf 136905641238713) (lf 1152998479011069964) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1946378253) (lf 126457260105830) (lf 1946378253) (lf 1946378253)) (node (lf 139100905971869) (lf 8486511167091189219358) (lf 139100905971869) (lf 139100905971869)) (node (lf 8634112179769926238370) (lf 1112503466297262088) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304358887615) (lf 8191291195521168441358) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 87650737709102135901454371) (lf 6862891440528599253016) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 127557309112456) (lf 9298167911833444024360) (lf 127557309112456) (lf 127557309112456)) (node (lf 136905372803241) (lf 1112510066856788028) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522871) (lf 1071971067906097194) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2617319431) (lf 131951865454620) (lf 2617319431) (lf 2617319431)) (node (lf 61026049810447) (lf 6641584557038233780252) (lf 61026049810447) (lf 61026049810447)) (node (lf 6376054855) (lf 1144046258425413678) (lf 6376054855) (lf 6376054855)) (node (lf 1007715) (lf 9445669789237164769288) (lf 1007715) (lf 1007715))) (node (node (lf 221203) (lf 1116999921649516590) (lf 221203) (lf 221203)) (node (lf 16711688377) (lf 1144024266984898588) (lf 16711688377) (lf 16711688377)) (node (lf 69825364418591) (lf 131955758268502) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980598971) (lf 8560226075896518934540) (lf 16980598971) (lf 16980598971))) (node (node (lf 121508719730843) (lf 16107864259) (lf 121508719730843) (lf 121508719730843)) (node (lf 8523341871) (lf 6641611585233067819048) (lf 8523341871) (lf 8523341871)) (node (lf 134706081079461) (lf 846775145632071692) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926889590881) (lf 9445795893325266255886) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 95119098552453) (lf 8264852997332330070040) (lf 95119098552453) (lf 95119098552453)) (node (lf 1925315) (lf 131953073684526) (lf 1925315) (lf 1925315)) (node (lf 16846266603) (lf 1071977669606621276) (lf 16846266603) (lf 16846266603)) (node (lf 3408231) (lf 8560226107782356140102) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1122313) (lf 1116999920575774750) (lf 1122313) (lf 1122313)) (node (lf 417827) (lf 1026915283510263836) (lf 417827) (lf 417827)) (node (lf 6443155480) (lf 9298167918430513791028) (lf 6443155480) (lf 6443155480)) (node (lf 1728691) (lf 8117206980551277395980) (lf 1728691) (lf 1728691))) (node (node (lf 10671546515) (lf 878307492936286266) (lf 10671546515) (lf 10671546515)) (node (lf 1126004373065261234) (lf 9371954881531346681884) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8265145767599913156766) (lf 139654084493438) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 114852565098911132447113276) (lf 9445795892225754628108) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14966579351) (lf 1117015865977405536) (lf 14966579351) (lf 14966579351)) (node (lf 12953575613) (lf 9297969753449839362088) (lf 12953575613) (lf 12953575613)) (node (lf 128108608413863) (lf 1062947927746248716) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304224686305) (lf 8191291202118238208026) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 3154452519) (lf 8486313005409049673752) (lf 3154452519) (lf 3154452519)) (node (lf 6375989319) (lf 131954281644096) (lf 6375989319) (lf 6375989319)) (node (lf 139104396091565) (lf 8117197971152999383048) (lf 139104396091565) (lf 139104396091565)) (node (lf 3416479) (lf 8191345275000580702288) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1171595) (lf 1116999921246863400) (lf 1171595) (lf 1171595)) (node (lf 93696104730989123072213014) (lf 900818891990007836) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9224371956933029675162) (lf 1080987068354265146) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16443547829) (lf 7305649320498383061004) (lf 16443547829) (lf 16443547829))) (node (node (lf 2139957435934103977994) (lf 1026926277485690944) (lf 2139957435934103977994) (lf 2139957435934103977994)) (node (lf 106115557187765) (lf 9150341752166807830558) (lf 106115557187765) (lf 106115557187765)) (node (lf 12987084341976450695248) (lf 1080990369707769956) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 139104664395965) (lf 936826793187688462) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1843359) (lf 136355549110392) (lf 1843359) (lf 1843359)) (node (lf 127008023109831) (lf 9298023796645367906344) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789404901) (lf 846775146571595802) (lf 132506789404901) (lf 132506789404901)) (node (lf 3359007) (lf 8191246171619522560036) (lf 3359007) (lf 3359007))) (node (node (lf 57727112224777) (lf 963886878691082264) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092566125265038) (lf 131956429127776) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735787) (lf 7305604282303086018568) (lf 140203907735787) (lf 140203907735787)) (lf 878307490654584856))))) (node (node (node (node (node (lf 155655) (lf 1008913529116033048) (lf 155655) (lf 155655)) (node (lf 101716168319113) (lf 8265105198911463276568) (lf 101716168319113) (lf 101716168319113)) (node (lf 6443114574) (lf 136355549380728) (lf 6443114574) (lf 6443114574)) (node (lf 140203907735727) (lf 7305649318299359805448) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1879154698) (lf 98967590363188) (lf 1879154698) (lf 1879154698)) (node (lf 2023609) (lf 1080962877084827676) (lf 2023609) (lf 2023609)) (node (lf 52782799994908) (lf 9150620990736868098106) (lf 52782799994908) (lf 52782799994908)) (node (lf 974951) (lf 8707601870102859120652) (lf 974951) (lf 974951))) (node (node (lf 120407060603027) (lf 1116999922857476160) (lf 120407060603027) (lf 120407060603027)) (node (lf 103916399665309) (lf 8412526032412612132894) (lf 103916399665309) (lf 103916399665309)) (node (lf 15101321425) (lf 1135043461646352504) (lf 15101321425) (lf 15101321425)) (node (lf 9445872513899808129212) (lf 8560136005003482988558) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1581213) (lf 139654084452478) (lf 1581213) (lf 1581213)) (node (lf 8486466154191170060422) (lf 131954818482216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404873) (lf 1062947929356861476) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522857) (lf 9445723847825856102436) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1335443) (lf 109961632899100) (lf 1335443) (lf 1335443)) (node (lf 130304812884109) (lf 900806797361922076) (lf 130304812884109) (lf 130304812884109)) (node (lf 14430134419) (lf 1117002670428586030) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363537) (lf 9445579717244617195528) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 9597722761) (lf 810743599766863918) (lf 9597722761) (lf 9597722761)) (node (lf 4362543129) (lf 8265006121918684200988) (lf 4362543129) (lf 4362543129)) (node (lf 9298167940976811344076) (lf 1080989267780206656) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1121531563521933496) (lf 8560136003903971360780) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51131384569883) (lf 136352865214584) (lf 51131384569883) (lf 51131384569883)) (node (lf 9298023808194401632412) (lf 9298194927933650157598) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7047258149) (lf 1071955126732570632) (lf 7047258149) (lf 7047258149)) (node (lf 9445881521099734106302) (lf 8191345238716696985614) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1351717) (lf 8264843990133075312664) (lf 1351717) (lf 1351717)) (node (lf 58280156708874) (lf 9150620980841263448104) (lf 58280156708874) (lf 58280156708874)) (node (lf 8855486620552901755048) (lf 1112511167039520838) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3522875) (lf 8117459208518689669180) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4765048839) (lf 1135014318951071772) (lf 4765048839) (lf 4765048839)) (node (lf 130853629116558) (lf 8412471988117571960860) (lf 130853629116558) (lf 130853629116558)) (node (lf 122609976533143) (lf 1080966177230372916) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007267) (lf 8560289124092278980616) (lf 2007267) (lf 2007267))) (node (node (lf 945853788618670227) (lf 109964250480692) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1531963) (lf 1135023664799907868) (lf 1531963) (lf 1531963)) (node (lf 140202833862875) (lf 1135030264822464608) (lf 140202833862875) (lf 140202833862875)) (node (lf 16846119099) (lf 8560280119092047478796) (lf 16846119099) (lf 16846119099))) (node (node (lf 990895282651873420) (lf 1026938372113596502) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17114341567) (lf 8486285992607378423848) (lf 17114341567) (lf 17114341567)) (node (lf 1099008066820260004) (lf 936847138179645452) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141304359002353) (lf 990876586591207450) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 99517413499013) (lf 6641584554839210524696) (lf 99517413499013) (lf 99517413499013)) (node (lf 14832771277) (lf 1008905284121002036) (lf 14832771277) (lf 14832771277)) (node (lf 8322392170) (lf 1071986465699643500) (lf 8322392170) (lf 8322392170)) (node (lf 3391859) (lf 8560280150977884684358) (lf 3391859) (lf 3391859)))) (node (node (node (lf 11342520455) (lf 783718703467708456) (lf 11342520455) (lf 11342520455)) (node (lf 1482805) (lf 6862972507520915324956) (lf 1482805) (lf 1482805)) (node (lf 6241869851) (lf 954868686601584698) (lf 6241869851) (lf 6241869851)) (node (lf 8121131061) (lf 9445372553860781031436) (lf 8121131061) (lf 8121131061))) (node (node (lf 7895918115861830975622) (lf 131954483085370) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738222026805) (lf 1080990364875931676) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843297) (lf 131956429455456) (lf 1843297) (lf 1843297)) (node (lf 139105067180253) (lf 8117261024846317568014) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 122606218076303) (lf 1035953267949748324) (lf 122606218076303) (lf 122606218076303)) (node (lf 17248559289) (lf 8264979106917989695528) (lf 17248559289) (lf 17248559289)) (node (lf 9076870068535266394278) (lf 98415820488718) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141303419248833) (lf 8560280126788628873242) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 11745435815) (lf 7896044216647034552344) (lf 11745435815) (lf 11745435815)) (node (lf 7449731087) (lf 123158725492832) (lf 7449731087) (lf 7449731087)) (node (lf 139104127393965) (lf 9445363544462503018504) (lf 139104127393965) (lf 139104127393965)) (node (lf 3506559) (lf 9445732879214366670928) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1106053) (lf 1116999920173121560) (lf 1106053) (lf 1106053)) (node (lf 1044936279962468516) (lf 9150593950447406153752) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16174948559) (lf 1144050656337707128) (lf 16174948559) (lf 16174948559)) (node (lf 140203773255855) (lf 846751500763217928) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 13758734477) (lf 105564660129856) (lf 13758734477) (lf 13758734477)) (node (lf 1564839) (lf 900822190524940316) (lf 1564839) (lf 1564839)) (node (lf 123709890978005) (lf 1035937878343729216) (lf 123709890978005) (lf 123709890978005)) (node (lf 2023655) (lf 891789696731267084) (lf 2023655) (lf 2023655))) (node (node (lf 120409073868947) (lf 1144021520621748288) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115557138605) (lf 900822190659158046) (lf 106115557138605) (lf 106115557138605)) (node (lf 17248821469) (lf 1112466082901360648) (lf 17248821469) (lf 17248821469)) (node (lf 70927023726687) (lf 8117459183229922230286) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1843353) (lf 1144050657881211000) (lf 1843353) (lf 1843353)) (node (lf 128106595147913) (lf 963886879764824104) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608430249) (lf 127555362160682) (lf 128108608430249) (lf 128108608430249)) (node (lf 3473717) (lf 990900775847247914) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9463472261) (lf 963856091493089308) (lf 9463472261) (lf 9463472261)) (node (lf 129754989961356) (lf 8486213928416270598172) (lf 129754989961356) (lf 129754989961356)) (node (lf 14765695186) (lf 1135023666007867438) (lf 14765695186) (lf 14765695186)) (node (lf 141303419314385) (lf 8781541966586139164680) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1712271) (lf 963865987097739310) (lf 1712271) (lf 1712271)) (node (lf 8120639513) (lf 116561655595036) (lf 8120639513) (lf 8120639513)) (node (lf 9298154428528259072156) (lf 1144046259633373248) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 8389615675) (lf 8191246158425383026700) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569869) (lf 117661972848726) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362592303) (lf 864785697729937448) (lf 4362592303) (lf 4362592303)) (node (lf 107598678076773038304280612) (lf 639588120886624268) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 2105473) (lf 9445723835731228196878) (lf 2105473) (lf 2105473))) (node (node (lf 95119098552483) (lf 9150287705672744402968) (lf 95119098552483) (lf 95119098552483)) (node (lf 1925325) (lf 9372062974519473537064) (lf 1925325) (lf 1925325)) (node (lf 1925227) (lf 990906279244038224) (lf 1925227) (lf 1925227)) (node (lf 3522881) (lf 8560226102284798001212) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355786375) (lf 864777999202385950) (lf 13355786375) (lf 13355786375)) (node (lf 4295344168) (lf 9297915703657241051164) (lf 4295344168) (lf 4295344168)) (node (lf 1108007568553853078) (lf 8265006135112823734324) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023635) (lf 9445804897225986129928) (lf 2023635) (lf 2023635))) (node (node (lf 3489890322) (lf 131953476067380) (lf 3489890322) (lf 3489890322)) (node (lf 94905178124558541550665770) (lf 9150548916650155622428) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 140202833862815) (lf 1117018065336205412) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889492541) (lf 8560289126291302236172) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10551960982613777399830) (lf 1144031966183538774) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819226783) (lf 9371729708147047514152) (lf 12819226783) (lf 12819226783)) (node (lf 108203214782563847118798886) (lf 1112510063635562508) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304358969537) (lf 8560136011600552755226) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 6641602578041397330052) (lf 6862972505321892069400) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15906480269) (lf 109963646435386) (lf 15906480269) (lf 15906480269)) (node (lf 132507057873069) (lf 5239505895649074839560) (lf 132507057873069) (lf 132507057873069)) (node (lf 3408249) (lf 8560289158177139441734) (lf 3408249) (lf 3408249)))) (node (node (node (lf 110512261243017) (lf 109964250382376) (lf 110512261243017) (lf 110512261243017)) (node (lf 134702591025317) (lf 8264925057125391384604) (lf 134702591025317) (lf 134702591025317)) (node (lf 16846135515) (lf 131954818629690) (lf 16846135515) (lf 16846135515)) (node (lf 16712114405) (lf 8117261023746805940236) (lf 16712114405) (lf 16712114405))) (node (node (lf 12416393353) (lf 1144021520219095098) (lf 12416393353) (lf 12416393353)) (node (lf 68723570860085) (lf 1135039057962696732) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338129) (lf 9150621011627589025888) (lf 6510338129) (lf 6510338129)) (node (lf 141304224719069) (lf 6936714440123032567822) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1302685) (lf 1117018065000661092) (lf 1302685) (lf 1302685)) (node (lf 1859779) (lf 9297996775047603634216) (lf 1859779) (lf 1859779)) (node (lf 1908841) (lf 990890333842407438) (lf 1908841) (lf 1908841)) (node (lf 9482770506746634698944) (lf 891802890870800420) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 11745419399) (lf 9150422813661565763608) (lf 11745419399) (lf 11745419399)) (node (lf 14027448463) (lf 136352865026168) (lf 14027448463) (lf 14027448463)) (node (lf 9298240007368015970476) (lf 7674485120582419595272) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 711652313336627224) (lf 9445732885811436437596) (lf 711652313336627224) (lf 711652313336627224))))) (node (node (node (node (lf 1597573) (lf 878294296783290396) (lf 1597573) (lf 1597573)) (node (lf 32438747488291) (lf 9150611964845915668504) (lf 32438747488291) (lf 32438747488291)) (node (lf 16174948553) (lf 8264979110216524578862) (lf 16174948553) (lf 16174948553)) (node (lf 9372026984762365821102) (lf 1044909887320309768) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 351297264616030214) (lf 14228676780) (lf 351297264616030214) (lf 351297264616030214)) (node (lf 2023591) (lf 8486340029205837201436) (lf 2023591) (lf 2023591)) (node (lf 121510733455517) (lf 1144024269400817728) (lf 121510733455517) (lf 121510733455517)) (node (lf 8121032761) (lf 1044912086343565324) (lf 8121032761) (lf 8121032761))) (node (node (lf 8043618171440365453450) (lf 123158725681248) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139101174472877) (lf 131954818400286) (lf 139101174472877) (lf 139101174472877)) (node (lf 7181492323) (lf 98415417835528) (lf 7181492323) (lf 7181492323)) (node (lf 141304358985967) (lf 8781541969884674048014) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1335331) (lf 6198808653873847435288) (lf 1335331) (lf 1335331)) (node (lf 1044949476249747592) (lf 8412724196293774934056) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136904835899593) (lf 936852088599216188) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424567) (lf 999913472794427434) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1105927) (lf 1026927927893983260) (lf 1105927) (lf 1105927)) (node (lf 7449468971) (lf 9371657643955939688476) (lf 7449468971) (lf 7449468971)) (node (lf 16376365269) (lf 1080990366083891246) (lf 16376365269) (lf 16376365269)) (node (lf 1153054011731804368) (lf 8560226073697495678984) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1712265) (lf 131953073414190) (lf 1712265) (lf 1712265)) (node (lf 16711622837) (lf 131954818383900) (lf 16711622837) (lf 16711622837)) (node (lf 53332690001951) (lf 138552693817468) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114833147) (lf 9445624755439914237964) (lf 17114833147) (lf 17114833147))) (node (node (lf 14832345243) (lf 125358554243172) (lf 14832345243) (lf 14832345243)) (node (lf 4228341791) (lf 131952939434024) (lf 4228341791) (lf 4228341791)) (node (lf 134706081112293) (lf 806234502648332300) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023808609) (lf 9445732842930482954254) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 125905692565667) (lf 6641539518842936737816) (lf 125905692565667) (lf 125905692565667)) (node (lf 1925327) (lf 1008901985586118702) (lf 1925327) (lf 1925327)) (node (lf 8255266859) (lf 1062963873282097232) (lf 8255266859) (lf 8255266859)) (node (lf 3457381) (lf 8560280145480326545468) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13355901063) (lf 1035935127282958366) (lf 13355901063) (lf 13355901063)) (node (lf 524328) (lf 109962706780188) (lf 524328) (lf 524328)) (node (lf 8120885273) (lf 1144024268595511348) (lf 8120885273) (lf 8120885273)) (node (lf 2056371) (lf 6936615359831718608908) (lf 2056371) (lf 2056371))) (node (node (lf 2080563207) (lf 1135014320561684532) (lf 2080563207) (lf 2080563207)) (node (lf 138001394393243) (lf 1080987066340999196) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699579599) (lf 1144040762612105318) (lf 140202699579599) (lf 140202699579599)) (node (lf 114852675792889672658419772) (lf 8781695091172493295628) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12819095707) (lf 131956428857440) (lf 12819095707) (lf 12819095707)) (node (lf 1581121) (lf 8486313014205142695976) (lf 1581121) (lf 1581121)) (node (lf 128108608643271) (lf 1044933529236733964) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304224751857) (lf 8560181047596826542106) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 8412526040113556504708) (lf 7084360455804573614104) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6376005711) (lf 109964049088576) (lf 6376005711) (lf 6376005711)) (node (lf 132507057823949) (lf 6936606350433440595976) (lf 132507057823949) (lf 132507057823949)) (node (lf 3539321) (lf 9445777909713082318918) (lf 3539321) (lf 3539321)))) (node (node (node (lf 221195) (lf 1026913083346157608) (lf 221195) (lf 221195)) (node (lf 1098981675520925874) (lf 9297942725255005323292) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14967070875) (lf 1008922877246570554) (lf 14967070875) (lf 14967070875)) (node (lf 16980549845) (lf 9445426597056309575692) (lf 16980549845) (lf 16980549845))) (node (node (lf 50031738724379) (lf 963877535526600768) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723839311901) (lf 9372080982320913285148) (lf 68723839311901) (lf 68723839311901)) (node (lf 8657838173) (lf 9298276029010826690656) (lf 8657838173) (lf 8657838173)) (node (lf 141304224522429) (lf 8191093037137563779086) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12953313433) (lf 1117019164512288870) (lf 12953313433) (lf 12953313433)) (node (lf 56080328089606) (lf 8265006128515753967656) (lf 56080328089606) (lf 56080328089606)) (node (lf 66527500738601) (lf 1112518859862933518) (lf 66527500738601) (lf 66527500738601)) (node (lf 3383707) (lf 8117414159328276348964) (lf 3383707) (lf 3383707))) (node (node (lf 1384489) (lf 1008916277895102488) (lf 1384489) (lf 1384489)) (node (lf 16040845519) (lf 123159530799200) (lf 16040845519) (lf 16040845519)) (node (lf 69826438291503) (lf 8707502788712033533960) (lf 69826438291503) (lf 69826438291503)) (lf 810731505138958360)))) (node (node (node (node (lf 1597575) (lf 810733704162213916) (lf 1597575) (lf 1597575)) (node (lf 477413449425838090) (lf 9298275989428408090648) (lf 477413449425838090) (lf 477413449425838090)) (node (lf 14430150867) (lf 1008916279371497518) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363565) (lf 8191201120230085984264) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671480967) (lf 125357413204068) (lf 10671480967) (lf 10671480967)) (node (lf 3825639465) (lf 9371783744745506291740) (lf 3825639465) (lf 3825639465)) (node (lf 123709890928797) (lf 1080987068756918336) (lf 123709890928797) (lf 123709890928797)) (node (lf 141303956185273) (lf 7305757406889440149516) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 4093878299) (lf 126457260564582) (lf 4093878299) (lf 4093878299)) (node (lf 139100905906333) (lf 9150593953745941037086) (lf 139100905906333) (lf 139100905906333)) (node (lf 1876069) (lf 990890333439754248) (lf 1876069) (lf 1876069)) (node (lf 141304358756543) (lf 8560226076996030562318) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 11208532131) (lf 7084252369413516525592) (lf 11208532131) (lf 11208532131)) (node (lf 745551) (lf 1080989266169593896) (lf 745551) (lf 745551)) (node (lf 132506789159081) (lf 1071960077420576828) (lf 132506789159081) (lf 132506789159081)) (node (lf 3359035) (lf 1153035862406725674) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764803079) (lf 131954482839580) (lf 4764803079) (lf 4764803079)) (node (lf 131403384938639) (lf 6862945485923151052828) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839052823) (lf 900822192135553076) (lf 5839052823) (lf 5839052823)) (node (lf 1007667) (lf 8191345235418162102280) (lf 1007667) (lf 1007667))) (node (node (lf 1812127763) (lf 1135002772938129454) (lf 1812127763) (lf 1812127763)) (node (lf 12416524441) (lf 963886878959517724) (lf 12416524441) (lf 12416524441)) (node (lf 4649011904371877396558) (lf 1117010368754810966) (lf 4649011904371877396558) (lf 4649011904371877396558)) (node (lf 17114816747) (lf 8707800028486463782924) (lf 17114816747) (lf 17114816747))) (node (node (lf 12684861581) (lf 136353670520952) (lf 12684861581) (lf 12684861581)) (node (lf 8523341855) (lf 6862972514117985091624) (lf 8523341855) (lf 8523341855)) (node (lf 1099008067021611234) (lf 1112492471449255948) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70926889590849) (lf 7305649328194964455450) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 125905692598437) (lf 8412426949922274918424) (lf 125905692598437) (lf 125905692598437)) (node (lf 1925339) (lf 1116988376643207214) (lf 1925339) (lf 1925339)) (node (lf 16040943843) (lf 1062977067421630568) (lf 16040943843) (lf 16040943843)) (node (lf 3424615) (lf 8707800060372300988486) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1610686470) (lf 1134993976845107230) (lf 1610686470) (lf 1610686470)) (node (lf 1482931) (lf 131952939335708) (lf 1482931) (lf 1482931)) (node (lf 8053768216) (lf 9298185932829023305780) (lf 8053768216) (lf 8053768216)) (node (lf 9224480056518695862450) (lf 8190993956846249820172) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429642899) (lf 109964250529850) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029082) (lf 8486529180390187106332) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9371954918371161194654) (lf 1144050658216755320) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 114852675792886373586534460) (lf 9445804899425009385484) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12819095695) (lf 1135030260728823904) (lf 12819095695) (lf 12819095695)) (node (lf 17248559295) (lf 9371756729744811786280) (lf 17248559295) (lf 17248559295)) (node (lf 131407143526599) (lf 1071955127001006092) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304224686273) (lf 8560226083593100328986) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 6912548903) (lf 9297969744653746339864) (lf 6912548903) (lf 6912548903)) (node (lf 7449731143) (lf 1116998272247857216) (lf 7449731143) (lf 7449731143)) (node (lf 132507057627309) (lf 8190984947447971807240) (lf 132507057627309) (lf 132507057627309)) (node (lf 3539325) (lf 8560280156475442823248) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1269899) (lf 1134999473395925003) (lf 1269899) (lf 1269899)) (node (lf 1515699) (lf 7896017197248293535772) (lf 1515699) (lf 1515699)) (node (lf 1810525) (lf 9150593969139103825978) (lf 1810525) (lf 1810525)) (node (lf 16443416757) (lf 7674584201973245181964) (lf 16443416757) (lf 16443416757))) (node (node (lf 3320549056651515281418) (lf 1035935129564659776) (lf 3320549056651515281418) (lf 3320549056651515281418)) (node (lf 106115557187757) (lf 9297915704756752678942) (lf 106115557187757) (lf 106115557187757)) (node (lf 123710025212113) (lf 9150621013826612281444) (lf 123710025212113) (lf 123710025212113)) (node (lf 139104127525053) (lf 999877188910399502) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15101075615) (lf 136355549569144) (lf 15101075615) (lf 15101075615)) (node (lf 127008023044231) (lf 9371810772940340330536) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835916005) (lf 936847139119169562) (lf 136904835916005) (lf 136904835916005)) (node (lf 3440927) (lf 9445624768634053771300) (lf 3440927) (lf 3440927))) (node (node (lf 7046766601) (lf 1008922874964869144) (lf 7046766601) (lf 7046766601)) (node (lf 1712209) (lf 1117015864433901664) (lf 1712209) (lf 1712209)) (node (lf 140203907735783) (lf 7674539163777948139528) (lf 140203907735783) (lf 140203907735783)) (lf 109964250251288))))) (node (node (node (node (node (lf 286727) (lf 1026904287253135384) (lf 286727) (lf 286727)) (node (lf 128105521160357) (lf 9298122867041077215256) (lf 128105521160357) (lf 128105521160357)) (node (lf 6443114574) (lf 138554572636284) (lf 6443114574) (lf 6443114574)) (node (lf 140203773485231) (lf 7674584199774221926408) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10537246853) (lf 107214464712756) (lf 10537246853) (lf 10537246853)) (node (lf 1564851) (lf 9150395794262824747036) (lf 1564851) (lf 1564851)) (node (lf 558499136593936412) (lf 1135039059975962682) (lf 558499136593936412) (lf 558499136593936412)) (node (lf 974935) (lf 8781388846397831544844) (lf 974935) (lf 974935))) (node (node (lf 120409073885339) (lf 1135012668542779456) (lf 120409073885339) (lf 120409073885339)) (node (lf 139100906021045) (lf 8486313008707584557086) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248821471) (lf 1144050660901109880) (lf 17248821471) (lf 17248821471)) (node (lf 9335178535360133824700) (lf 8707709957593427836942) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1843357) (lf 1135043454868357240) (lf 1843357) (lf 1843357)) (node (lf 8486466157489704943750) (lf 1117002670025932840) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789404841) (lf 1071955128611618852) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375413) (lf 936852081955274794) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597587) (lf 109964250284060) (lf 1597587) (lf 1597587)) (node (lf 103365704188044) (lf 7895918118056491204636) (lf 103365704188044) (lf 103365704188044)) (node (lf 14698569875) (lf 1144024268192858158) (lf 14698569875) (lf 14698569875)) (node (lf 141303419347177) (lf 7674737322161552801800) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1171597) (lf 864786795295408174) (lf 1171597) (lf 1171597)) (node (lf 8120705081) (lf 1080969474154692636) (lf 8120705081) (lf 8120705081)) (node (lf 8265136760400524181660) (lf 9298185939426093072448) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1153058410315186360) (lf 9445579719443640451084) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 4093878285) (lf 138551888011388) (lf 4093878285) (lf 4093878285)) (node (lf 9298010295745849426076) (lf 783720904437121064) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 7852630117) (lf 1153019920025387016) (lf 7852630117) (lf 7852630117)) (node (lf 9445881521099733975230) (lf 8560280120191559106574) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 55528894308389) (lf 8412417942723020161048) (lf 55528894308389) (lf 55528894308389)) (node (lf 1695949) (lf 1117024660258488360) (lf 1695949) (lf 1695949)) (node (lf 9150634525732254580904) (lf 1112516664597741638) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3375425) (lf 8560181066288524214332) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9597689991) (lf 1144000076588236828) (lf 9597689991) (lf 9597689991)) (node (lf 130854635823246) (lf 8486258964412544385052) (lf 130854635823246) (lf 130854635823246)) (node (lf 1108007568553951430) (lf 9150422829054728552500) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007251) (lf 8781650052977196253192) (lf 2007251) (lf 2007251))) (node (node (lf 3557007385) (lf 116561320247348) (lf 3557007385) (lf 3557007385)) (node (lf 33539064422427) (lf 8265105201110486532124) (lf 33539064422427) (lf 33539064422427)) (node (lf 140202833862871) (lf 1144037464077221984) (lf 140202833862871) (lf 140202833862871)) (node (lf 9372081034554964132026) (lf 8707854071681992327180) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1302559) (lf 131955757768790) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 1080959579355201576) (lf 12819325103) (lf 12819325103)) (node (lf 1099008067021611172) (lf 936825696293617676) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 141304359002337) (lf 7305757414586021543962) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 125906229502117) (lf 6862945483724127797272) (lf 125906229502117) (lf 125906229502117)) (node (lf 15906513101) (lf 131953476337716) (lf 15906513101) (lf 15906513101)) (node (lf 68177036656740) (lf 1112519965682810988) (lf 68177036656740) (lf 68177036656740)) (node (lf 3473779) (lf 8707854103567829532742) (lf 3473779) (lf 3473779)))) (node (node (node (lf 11342651529) (lf 878297596123529256) (lf 11342651529) (lf 11342651529)) (node (lf 4094074917) (lf 900815593455075356) (lf 4094074917) (lf 4094074917)) (node (lf 6376087579) (lf 8265006138411358617658) (lf 6376087579) (lf 6376087579)) (node (lf 8389566517) (lf 6936669403027247153164) (lf 8389566517) (lf 8389566517))) (node (node (lf 1253401) (lf 1116999922454822970) (lf 1253401) (lf 1253401)) (node (lf 35738222026781) (lf 9150620974244193681436) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510338141) (lf 1117015867118256224) (lf 6510338141) (lf 6510338141)) (node (lf 139105067180221) (lf 8191048001141289992206) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 122606218043535) (lf 131956697292900) (lf 122606218043535) (lf 122606218043535)) (node (lf 1153027620231151800) (lf 8412553059507934543912) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9076843046387410583718) (lf 891811142040076302) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 9482770506747171700960) (lf 9445723842328297963546) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 11342766215) (lf 8264979098121896673304) (lf 11342766215) (lf 11342766215)) (node (lf 14027448519) (lf 125357748748388) (lf 14027448519) (lf 14027448519)) (node (lf 9298240007368016167116) (lf 6051171642093026263048) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3539327) (lf 9445777915210640457808) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1138821) (lf 1134990678310223896) (lf 1138821) (lf 1138821)) (node (lf 1044928033423917192) (lf 9298167903037351002136) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16174948557) (lf 1144052855360962684) (lf 16174948557) (lf 16174948557)) (node (lf 9372026984762366017742) (lf 936823494652805128) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 95118293049477) (lf 107215270019136) (lf 95118293049477) (lf 95118293049477)) (node (lf 1564823) (lf 954865386053386268) (lf 1564823) (lf 1564823)) (node (lf 139103322218715) (lf 131954818678848) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023639) (lf 936825693676060684) (lf 2023639) (lf 2023639))) (node (node (lf 6862900449933387776138) (lf 14228717763) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557138589) (lf 8264979101420431556638) (lf 106115557138589) (lf 106115557138589)) (node (lf 17248821457) (lf 806222407751811080) (lf 17248821457) (lf 17248821457)) (node (lf 115457138711704186634747966) (lf 8191246159524894654478) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15101075609) (lf 1144052853146370172) (lf 15101075609) (lf 15101075609)) (node (lf 128107132035209) (lf 1008922876038610984) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803301) (lf 129754385449002) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522869) (lf 1044943972181000234) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074084997) (lf 1008892087766876188) (lf 11074084997) (lf 11074084997)) (node (lf 1062952877763625100) (lf 1080950782456741916) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 134155184283858) (lf 8486511175887282241582) (lf 134155184283858) (lf 134155184283858)) (node (lf 1153054011731837160) (lf 9445624753240890982408) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1155209) (lf 1008901983371526190) (lf 1155209) (lf 1155209)) (node (lf 12953526453) (lf 1008916278163537948) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976408625308) (lf 123159531028576) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8523833403) (lf 8560181039900245147660) (lf 8523833403) (lf 8523833403))) (node (node (lf 10478164998020038606860) (lf 123159530528864) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592287) (lf 109962706878504) (lf 4362592287) (lf 4362592287)) (node (lf 130307766132963) (lf 1112467182681440268) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023841401) (lf 8560289127390813863950) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 99517145063587) (lf 9297861658262689251352) (lf 99517145063587) (lf 99517145063587)) (node (lf 1679499) (lf 9372080988917983051816) (lf 1679499) (lf 1679499)) (node (lf 7449976939) (lf 999913478498795600) (lf 7449976939) (lf 7449976939)) (node (lf 3547567) (lf 8707800054874742849596) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134610055) (lf 878307491057238046) (lf 10134610055) (lf 10134610055)) (node (lf 4295344168) (lf 810742501396086812) (lf 4295344168) (lf 4295344168)) (node (lf 9076798001593970114710) (lf 1080969475765305396) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023603) (lf 5682236762817187397644) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 131954483036212) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 9371909845535072895004) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699612375) (lf 1144039663100477540) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926889361469) (lf 8707863078881247084556) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10551960982613777367054) (lf 1026943869671735392) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17114325167) (lf 6862999535715749363752) (lf 17114325167) (lf 17114325167)) (node (lf 108203214755541699262988326) (lf 999897532962947084) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304358904033) (lf 8781496940485470027802) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 8412526040113757855906) (lf 954858788715085848) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1062970472298815628) (lf 1008908582655885370) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 139104127639781) (lf 5682227753418909384712) (lf 139104127639781) (lf 139104127639781)) (node (lf 3424633) (lf 8707863110767084290118) (lf 3424633) (lf 3424633)))) (node (node (node (lf 7379454317793297612932) (lf 116559507972136) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 134702859460773) (lf 8486285986010308657180) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832853147) (lf 1117002671233892410) (lf 14832853147) (lf 14832853147)) (node (lf 16712114389) (lf 8191048000041778364428) (lf 16712114389) (lf 16712114389))) (node (node (lf 101165338640520) (lf 109964048818240) (lf 101165338640520) (lf 101165338640520)) (node (lf 68723570860061) (lf 1144046257217454108) (lf 68723570860061) (lf 68723570860061)) (node (lf 8657838175) (lf 1117024664016584800) (lf 8657838175) (lf 8657838175)) (node (lf 141304224719037) (lf 7305649321597894688782) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12953313437) (lf 1135032459752079460) (lf 12953313437) (lf 12953313437)) (node (lf 1630279) (lf 9371783751342576058408) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 999897533097164814) (lf 66527500755045) (lf 66527500755045)) (node (lf 9482770504547611443392) (lf 936838887815594020) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 15503581351) (lf 9297996766251510611992) (lf 15503581351) (lf 15503581351)) (node (lf 14966972615) (lf 138551888281724) (lf 14966972615) (lf 14966972615)) (node (lf 9298226494919463764140) (lf 8117206978352254140424) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 878288798956634136) (lf 9445777921807710224476) (lf 878288798956634136) (lf 878288798956634136))))) (node (node (node (node (lf 1138823) (lf 94568470110236) (lf 1138823) (lf 1138823)) (node (lf 58827831861283) (lf 9298185917435860516888) (lf 58827831861283) (lf 58827831861283)) (node (lf 16175079633) (lf 9150422825756193669166) (lf 16175079633) (lf 16175079633)) (node (lf 9372026984762097385646) (lf 1071931485487185928) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 351306060709052422) (lf 123156846174304) (lf 351306060709052422) (lf 351306060709052422)) (node (lf 9076653869361316282518) (lf 1080966175619760156) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103053766813) (lf 1008922877649223744) (lf 139103053766813) (lf 139103053766813)) (node (lf 113643749955258445950943288) (lf 1062926485121482764) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8043618172539877081226) (lf 125357748478052) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 103915996946589) (lf 1144024267119116318) (lf 103915996946589) (lf 103915996946589)) (node (lf 15504023779) (lf 846775145363636232) (lf 15504023779) (lf 15504023779)) (node (lf 141304358985951) (lf 9445624756539425865742) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 2885984291) (lf 6420169582758764707864) (lf 2885984291) (lf 2885984291)) (node (lf 127556839325832) (lf 8486511172588747358248) (lf 127556839325832) (lf 127556839325832)) (node (lf 136904835899561) (lf 1112503469786923068) (lf 136904835899561) (lf 136904835899561)) (node (lf 3473719) (lf 1044949469739221034) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1006706695) (lf 1035913685531148316) (lf 1006706695) (lf 1006706695)) (node (lf 7449468943) (lf 774711505353768988) (lf 7449468943) (lf 7449468943)) (node (lf 1761367) (lf 9298194936729743179822) (lf 1761367) (lf 1761367)) (node (lf 1153054011597586640) (lf 8707800026287440527368) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 114358739894408) (lf 131954482987054) (lf 114358739894408) (lf 114358739894408)) (node (lf 12953526441) (lf 1117002669220626460) (lf 12953526441) (lf 12953526441)) (node (lf 69825498701855) (lf 139652205445246) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980599019) (lf 8117504218126684389388) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914386186381) (lf 126458065870950) (lf 103914386186381) (lf 103914386186381)) (node (lf 8523341883) (lf 1135001675372658728) (lf 8523341883) (lf 8523341883)) (node (lf 130307766132901) (lf 98415686270988) (lf 130307766132901) (lf 130307766132901)) (node (lf 70927023808577) (lf 9445777878926756741134) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 125906229436579) (lf 6862900447727854010392) (lf 125906229436579) (lf 125906229436579)) (node (lf 1695883) (lf 1026916384095633454) (lf 1695883) (lf 1695883)) (node (lf 16040960235) (lf 1071971072536854608) (lf 16040960235) (lf 16040960235)) (node (lf 3539301) (lf 8117504250012521594950) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13356032135) (lf 131954482855966) (lf 13356032135) (lf 13356032135)) (node (lf 434227) (lf 116559776546844) (lf 434227) (lf 434227)) (node (lf 8120967193) (lf 1008922876843917364) (lf 8120967193) (lf 8120967193)) (node (lf 1859795) (lf 7305550241306580729868) (lf 1859795) (lf 1859795))) (node (node (lf 5838725143) (lf 1144021519816441908) (lf 5838725143) (lf 5838725143)) (node (lf 138001528610971) (lf 9150593952646429409308) (lf 138001528610971) (lf 138001528610971)) (node (lf 140202699579551) (lf 136355549610104) (lf 140202699579551) (lf 140202699579551)) (node (lf 114852675792889672658288700) (lf 9445777877827245113356) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14966579355) (lf 131956429316192) (lf 14966579355) (lf 14966579355)) (node (lf 8657575997) (lf 1080962877890134056) (lf 8657575997) (lf 8657575997)) (node (lf 131407277777095) (lf 1044912087350706188) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304224751841) (lf 9445624763136495632410) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 8412526040113757855876) (lf 7896017195049270280216) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7449747535) (lf 1008911881190768704) (lf 7449747535) (lf 7449747535)) (node (lf 132507057823917) (lf 7305541231908302716936) (lf 132507057823917) (lf 132507057823917)) (node (lf 3375485) (lf 8781713137456840015942) (lf 3375485) (lf 3375485)))) (node (node (node (lf 352267) (lf 1035935127954047016) (lf 352267) (lf 352267)) (node (lf 1098979476296319140) (lf 6862999529118679597084) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14698569883) (lf 8412724206189379584058) (lf 14698569883) (lf 14698569883)) (node (lf 16980549813) (lf 738667307521572876) (lf 16980549813) (lf 16980549813))) (node (node (lf 32437673615379) (lf 1008911878976176192) (lf 32437673615379) (lf 32437673615379)) (node (lf 68723570810909) (lf 6862945487022662680606) (lf 68723570810909) (lf 68723570810909)) (node (lf 70925010313297) (lf 9372063005305799114848) (lf 70925010313297) (lf 70925010313297)) (node (lf 139104664527069) (lf 8560027918612425900046) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15100797081) (lf 1135033559263707238) (lf 15100797081) (lf 15100797081)) (node (lf 127008023060679) (lf 1080969474959999016) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731206381608) (lf 1071955127135223822) (lf 57731206381608) (lf 57731206381608)) (node (lf 3375389) (lf 7674737337554715590692) (lf 3375389) (lf 3375389))) (node (node (lf 2751766537) (lf 1117002668952191000) (lf 2751766537) (lf 2751766537)) (node (lf 14966972559) (lf 136353670332536) (lf 14966972559) (lf 14966972559)) (node (lf 499957839600140334) (lf 8781289765007005958152) (lf 499957839600140334) (lf 499957839600140334)) (lf 837753102903230488)))) (node (node (node (node (lf 1204363) (lf 878300893853155356) (lf 1204363) (lf 1204363)) (node (lf 103915460010125) (lf 6420178592157042720796) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698586323) (lf 1026930677881012270) (lf 14698586323) (lf 14698586323)) (node (lf 132507192107217) (lf 8560136001704948105224) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11745222791) (lf 16107536523) (lf 11745222791) (lf 11745222791)) (node (lf 3825639449) (lf 900825489059872796) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218701) (lf 9150593972437638709312) (lf 139103322218701) (lf 139103322218701)) (node (lf 1153058410315284712) (lf 7674692288364302270476) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6241361947) (lf 16107765899) (lf 6241361947) (lf 6241361947)) (node (lf 7084401006900703232156) (lf 9298167906335885885470) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6778806309) (lf 1044933528968298504) (lf 6778806309) (lf 6778806309)) (node (lf 140204578824415) (lf 8707800029585975410702) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 15235063971) (lf 900805697581842456) (lf 15235063971) (lf 15235063971)) (node (lf 876623) (lf 9150611973642008690728) (lf 876623) (lf 876623)) (node (lf 136904835670185) (lf 936857586157355078) (lf 136904835670185) (lf 136904835670185)) (node (lf 3391803) (lf 1153042459476590634) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617368583) (lf 1116978478823964700) (lf 2617368583) (lf 2617368583)) (node (lf 131404458745999) (lf 7084306414808068325404) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609976631495) (lf 954865387663999028) (lf 122609976631495) (lf 122609976631495)) (node (lf 111830139851395718072385586) (lf 8560280116893024223240) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403111059) (lf 1135014320159031342) (lf 10403111059) (lf 10403111059)) (node (lf 16711622825) (lf 1008922875233304604) (lf 16711622825) (lf 16711622825)) (node (lf 3542202753600629358622) (lf 1144031966519083094) (lf 3542202753600629358622) (lf 3542202753600629358622)) (node (lf 17114816731) (lf 8781587004781436207116) (lf 17114816731) (lf 17114816731))) (node (node (lf 14832345229) (lf 138552693317756) (lf 14832345229) (lf 14832345229)) (node (lf 12953575611) (lf 7084333443002902364200) (lf 12953575611) (lf 12953575611)) (node (lf 9003074085041039229092) (lf 891811141905858572) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70926889394241) (lf 7674584209669826576410) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 99517145063557) (lf 8486213926217247342616) (lf 99517145063557) (lf 99517145063557)) (node (lf 1794187) (lf 837768498280611892) (lf 1794187) (lf 1794187)) (node (lf 16846282987) (lf 1071984266676387944) (lf 16846282987) (lf 16846282987)) (node (lf 3457383) (lf 8781587036667273412678) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2684428294) (lf 1144021518340046878) (lf 2684428294) (lf 2684428294)) (node (lf 1532083) (lf 1116987276057837596) (lf 1532083) (lf 1532083)) (node (lf 8053850136) (lf 9150620987438333214772) (lf 8053850136) (lf 8053850136)) (node (lf 2007157) (lf 8559928838321111941132) (lf 2007157) (lf 2007157))) (node (node (lf 10671546503) (lf 1008908580441292858) (lf 10671546503) (lf 10671546503)) (node (lf 1126003273486450842) (lf 1080989265364287516) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9371954918371161129118) (lf 1144052857240010876) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224768237) (lf 6936669404126758780942) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 14966579343) (lf 1135030264486920288) (lf 14966579343) (lf 14966579343)) (node (lf 12953559225) (lf 7084387486198430908456) (lf 12953559225) (lf 12953559225)) (node (lf 131407143526567) (lf 1153019920293822476) (lf 131407143526567) (lf 131407143526567)) (node (lf 141304224555201) (lf 8707800036183045177370) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 6912532515) (lf 7084387477402337886232) (lf 6912532515) (lf 6912532515)) (node (lf 5302181903) (lf 1135012670757371968) (lf 5302181903) (lf 5302181903)) (node (lf 139104127590605) (lf 8559919828922833928200) (lf 139104127590605) (lf 139104127590605)) (node (lf 3359103) (lf 9445723872015111913552) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1155085) (lf 1135014319756378152) (lf 1155085) (lf 1155085)) (node (lf 1564857) (lf 8264952078723155656732) (lf 1564857) (lf 1564857)) (node (lf 53332555816989) (lf 9298167921729048674362) (lf 53332555816989) (lf 53332555816989)) (node (lf 9298276040562678857908) (lf 8117306059743079727116) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 3320675157441081655306) (lf 131954281373760) (lf 3320675157441081655306) (lf 3320675157441081655306)) (node (lf 106115557187741) (lf 6862999530218191224862) (lf 106115557187741) (lf 106115557187741)) (node (lf 141302345490653) (lf 1117024664285020260) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445872513900345131228) (lf 7305757407988951777294) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1286297) (lf 138554572365948) (lf 1286297) (lf 1286297)) (node (lf 8486466157489772093634) (lf 116561655693352) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 128108608659657) (lf 846775147242684452) (lf 128108608659657) (lf 128108608659657)) (node (lf 3490079) (lf 8117504231320823922724) (lf 3490079) (lf 3490079))) (node (node (lf 89464347826474012186542088) (lf 131955623657496) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 6443114574) (lf 1135030262943416416) (lf 6443114574) (lf 6443114574)) (node (lf 132507192058063) (lf 8559982879317617229832) (lf 132507192058063) (lf 132507192058063)) (lf 116561320017944))))) (node (node (node (node (node (lf 286739) (lf 1035935126880305176) (lf 286739) (lf 286739)) (node (lf 128104447385737) (lf 8412724187497681911832) (lf 128104447385737) (lf 128104447385737)) (node (lf 786513) (lf 139654084264062) (lf 786513) (lf 786513)) (node (lf 140203773452495) (lf 8117306057544056471560) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11610988677) (lf 102266125246522) (lf 11610988677) (lf 11610988677)) (node (lf 1466535) (lf 9297969746852769595420) (lf 1466535) (lf 1466535)) (node (lf 68175962783772) (lf 1008916280579457088) (lf 68175962783772) (lf 68175962783772)) (node (lf 2040055) (lf 9445471633052583362572) (lf 2040055) (lf 2040055))) (node (node (lf 120407194820755) (lf 1135014321366990912) (lf 120407194820755) (lf 120407194820755)) (node (lf 103916399599773) (lf 9150395795362336374814) (lf 103916399599773) (lf 103916399599773)) (node (lf 141302345474257) (lf 1144052859924365436) (lf 141302345474257) (lf 141302345474257)) (node (lf 9445872510601273245884) (lf 9445579720543152078862) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 15101075613) (lf 1135043458626453624) (lf 15101075613) (lf 15101075613)) (node (lf 128107132035271) (lf 1135017068535447592) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835915977) (lf 114361222430762) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391797) (lf 999902477677985834) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597603) (lf 116558702665756) (lf 1597603) (lf 1597603)) (node (lf 129754989961380) (lf 8264852999531353325596) (lf 129754989961380) (lf 129754989961380)) (node (lf 8043744303020015894674) (lf 1008922876441264174) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507057856721) (lf 8117459179931387346952) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14026924173) (lf 878307492130979886) (lf 14026924173) (lf 14026924173)) (node (lf 3825541145) (lf 9150449837458353291292) (lf 3825541145) (lf 3825541145)) (node (lf 9298167940976811344028) (lf 1117024661869101120) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2056315) (lf 7674737324360576057356) (lf 2056315) (lf 2056315))) (node (node (lf 6241361933) (lf 138551888470140) (lf 6241361933) (lf 6241361933)) (node (lf 9298023808193998979228) (lf 810742502201393192) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7315693605) (lf 639588116323221516) (lf 7315693605) (lf 7315693605)) (node (lf 9445881518900173848766) (lf 8707854072781503954958) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 54978266046498) (lf 8486204919017992585240) (lf 54978266046498) (lf 54978266046498)) (node (lf 1679555) (lf 1135039058768003112) (lf 1679555) (lf 1679555)) (node (lf 9150666052579047833768) (lf 1062958375723958342) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3408193) (lf 8117504244514963456060) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10134560903) (lf 783713205909569566) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664227982) (lf 1080956280014962716) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108007568553951382) (lf 9297996781644673400884) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007219) (lf 9445732839631948070920) (lf 2007219) (lf 2007219))) (node (node (lf 1879244818) (lf 1008913530995081268) (lf 1879244818) (lf 1879244818)) (node (lf 34638576050203) (lf 8412679153700431380508) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025162911) (lf 1035953272043389028) (lf 123710025162911) (lf 123710025162911)) (node (lf 2072701) (lf 8781641047976964751372) (lf 2072701) (lf 2072701))) (node (node (lf 52228882915343) (lf 131955758227542) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325087) (lf 9150368779262130241576) (lf 12819325087) (lf 12819325087)) (node (lf 1892455) (lf 1112503466565697548) (lf 1892455) (lf 1892455)) (node (lf 141304359002305) (lf 7674692296060883664922) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 125905692565637) (lf 8486258962213521129496) (lf 125905692565637) (lf 125905692565637)) (node (lf 15906611405) (lf 1135006073687605300) (lf 15906611405) (lf 15906611405)) (node (lf 8322392164) (lf 1153051258992459884) (lf 8322392164) (lf 8322392164)) (node (lf 3539315) (lf 8781641079862801956934) (lf 3539315) (lf 3539315)))) (node (node (node (lf 13490135177) (lf 878307491728326696) (lf 13490135177) (lf 13490135177)) (node (lf 93091568025198314593337380) (lf 954858788983521308) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967087323) (lf 1080969476167958586) (lf 14967087323) (lf 14967087323)) (node (lf 7852564533) (lf 7305604284502109274124) (lf 7852564533) (lf 7852564533))) (node (node (lf 204809) (lf 1135009370007896122) (lf 204809) (lf 204809)) (node (lf 68723839311931) (lf 9298194926834138529820) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690051153) (lf 136355549708408) (lf 53332690051153) (lf 53332690051153)) (node (lf 139105067049149) (lf 8707556835206096961550) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 122608365592719) (lf 131956697751652) (lf 122608365592719) (lf 122608365592719)) (node (lf 1630403) (lf 1080966176425066536) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 936847138313863182) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 9482770506747171700928) (lf 9445732849527552720922) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 15503532199) (lf 8412553050711841521688) (lf 15503532199) (lf 15503532199)) (node (lf 14966989007) (lf 126457260376166) (lf 14966989007) (lf 14966989007)) (node (lf 9298240007368016167084) (lf 6936615357632695353352) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 702645114081869848) (lf 9445795929609149972560) (lf 702645114081869848) (lf 702645114081869848))))) (node (node (node (node (lf 1204357) (lf 1135014318682636312) (lf 1204357) (lf 1204357)) (node (lf 1044936279962468488) (lf 9371954879332323426328) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 132506252353737) (lf 6862999539014284247086) (lf 132506252353737) (lf 132506252353737)) (node (lf 9372026984762366017710) (lf 990866690986557448) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7527046286980775231620) (lf 13423181963) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 2023615) (lf 8264979100320919928860) (lf 2023615) (lf 2023615)) (node (lf 123709890977949) (lf 1117002671636545600) (lf 123709890977949) (lf 123709890977949)) (node (lf 2039929) (lf 990868890009813004) (lf 2039929) (lf 2039929))) (node (node (lf 8043492070650799079562) (lf 117661167542358) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139101174472885) (lf 9150422816960100646942) (lf 139101174472885) (lf 139101174472885)) (node (lf 1153045214564942032) (lf 806229004821676040) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 115457138711704186634616894) (lf 8560181040999756775438) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1843393) (lf 1144052856904466556) (lf 1843393) (lf 1843393)) (node (lf 127557309112518) (lf 131955623788584) (lf 127557309112518) (lf 127557309112518)) (node (lf 132506789388489) (lf 130853897093162) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359031) (lf 1062958370958917674) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074117765) (lf 1008913529384468508) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 9150296715071022415900) (lf 1433647) (lf 1433647)) (node (lf 16376307922) (lf 1080987067548958766) (lf 16376307922) (lf 16376307922)) (node (lf 1085498367919587536) (lf 8117504215927661133832) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14026907785) (lf 1026916381881040942) (lf 14026907785) (lf 14026907785)) (node (lf 12416622761) (lf 1026930676673052700) (lf 12416622761) (lf 12416622761)) (node (lf 1826911) (lf 16107864264) (lf 1826911) (lf 1826911)) (node (lf 8255266875) (lf 8707754992490189996044) (lf 8255266875) (lf 8255266875))) (node (node (lf 10537361549) (lf 123159530987616) (lf 10537361549) (lf 10537361549)) (node (lf 8523358271) (lf 1008900885806055464) (lf 8523358271) (lf 8523358271)) (node (lf 128108474425509) (lf 806229005090111500) (lf 128108474425509) (lf 128108474425509)) (node (lf 70927023841377) (lf 8707863079980758712334) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 125905424130211) (lf 6198817661073102192664) (lf 125905424130211) (lf 125905424130211)) (node (lf 1695939) (lf 109962841129006) (lf 1695939) (lf 1695939)) (node (lf 7315742763) (lf 1044949474772582480) (lf 7315742763) (lf 7315742763)) (node (lf 3440993) (lf 8781587031169715273788) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11208351879) (lf 109964250300446) (lf 11208351879) (lf 11208351879)) (node (lf 376872) (lf 837764099160358940) (lf 376872) (lf 376872)) (node (lf 8120967255) (lf 131954818580532) (lf 8120967255) (lf 8120967255)) (node (lf 2056419) (lf 6051171644292049518604) (lf 2056419) (lf 2056419))) (node (node (lf 2080579607) (lf 1116991672963498036) (lf 2080579607) (lf 2080579607)) (node (lf 105016045559963) (lf 8412724189696705167388) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245099679) (lf 131956832010342) (lf 122610245099679) (lf 122610245099679)) (node (lf 68726792364093) (lf 8781650055176219508748) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10671579287) (lf 1026943873429831776) (lf 10671579287) (lf 10671579287)) (node (lf 17114325151) (lf 7084360464600666636328) (lf 17114325151) (lf 17114325151)) (node (lf 108203214782563847118569510) (lf 1112511163147206668) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 141304358904001) (lf 7674737332057157451802) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 8412490009117514285188) (lf 9297942723055982067736) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1695823) (lf 131953878990906) (lf 1695823) (lf 1695823)) (node (lf 139104127639725) (lf 6051162634893771505672) (lf 139104127639725) (lf 139104127639725)) (node (lf 3449251) (lf 8781650087062056714310) (lf 3449251) (lf 3449251)))) (node (node (node (lf 106507) (lf 116561320149032) (lf 106507) (lf 106507)) (node (lf 846777897163571364) (lf 1080959578549895196) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14967070931) (lf 1135017069743407162) (lf 14967070931) (lf 14967070931)) (node (lf 16712114357) (lf 8559982881516640485388) (lf 16712114357) (lf 16712114357))) (node (node (lf 1269787) (lf 109964250579008) (lf 1269787) (lf 1269787)) (node (lf 35738221977629) (lf 9298275991627431346204) (lf 35738221977629) (lf 35738221977629)) (node (lf 70925010329681) (lf 1135039062526099552) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224653533) (lf 7674584203072756809742) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15100797085) (lf 1135032463510175844) (lf 15100797085) (lf 15100797085)) (node (lf 56080865017927) (lf 900825489865179176) (lf 56080865017927) (lf 56080865017927)) (node (lf 57731273498665) (lf 1044933529370951694) (lf 57731273498665) (lf 57731273498665)) (node (lf 9482761497348356702400) (lf 7305757420083579682852) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 15503515783) (lf 954868684319883288) (lf 15503515783) (lf 15503515783)) (node (lf 16040714439) (lf 139651399909502) (lf 16040714439) (lf 16040714439)) (node (lf 9298240007367613317292) (lf 8190993954647226564616) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 783709907374686232) (lf 9445777922907221852254) (lf 783709907374686232) (lf 783709907374686232))))) (node (node (node (node (lf 1204359) (lf 783712106397941788) (lf 1204359) (lf 1204359)) (node (lf 261234070040887306) (lf 9150620972045170425880) (lf 261234070040887306) (lf 261234070040887306)) (node (lf 8855446076609906966728) (lf 900825490267832366) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 9372022478413690945710) (lf 1152996279987814408) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 351306061715726346) (lf 123158389948512) (lf 351306061715726346) (lf 351306061715726346)) (node (lf 1515577) (lf 9150422815860589019164) (lf 1515577) (lf 1515577)) (node (lf 123709890928845) (lf 131955623985216) (lf 123709890928845) (lf 123709890928845)) (node (lf 141303956283625) (lf 1071933684510441484) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1286173) (lf 125357748936804) (lf 1286173) (lf 1286173)) (node (lf 139100905971885) (lf 8265105202209998159902) (lf 139100905971885) (lf 139100905971885)) (node (lf 15504007331) (lf 936847137911209992) (lf 15504007331) (lf 15504007331)) (node (lf 141304358887647) (lf 8117504219226196017166) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 2886000675) (lf 6641530511643681980440) (lf 2886000675) (lf 2886000675)) (node (lf 1044949476249747592) (lf 9150593959243499175976) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136905372803273) (lf 990895284127760444) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506487) (lf 1062963868517138474) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1543577607) (lf 1035935127148740636) (lf 1543577607) (lf 1543577607)) (node (lf 25841409253391) (lf 6420223628153316507676) (lf 25841409253391) (lf 25841409253391)) (node (lf 5839151175) (lf 1117024660661141550) (lf 5839151175) (lf 5839151175)) (node (lf 1007733) (lf 8781587002582412951560) (lf 1007733) (lf 1007733))) (node (node (lf 1204243) (lf 1116988374428614702) (lf 1204243) (lf 1204243)) (node (lf 12953526425) (lf 1135017067730141212) (lf 12953526425) (lf 12953526425)) (node (lf 69825364451359) (lf 1008923977697722454) (lf 69825364451359) (lf 69825364451359)) (node (lf 16980599003) (lf 8191291194421656813580) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506572230797) (lf 16107864203) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228243487) (lf 1144008874627416104) (lf 4228243487) (lf 4228243487)) (node (lf 134705812644005) (lf 135799081615372) (lf 134705812644005) (lf 134705812644005)) (node (lf 70927023611969) (lf 8781713106670514438158) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 99517413531813) (lf 954849992621932568) (lf 99517413531813) (lf 99517413531813)) (node (lf 1794243) (lf 1035923583350390830) (lf 1794243) (lf 1794243)) (node (lf 15906726115) (lf 1153035865829670992) (lf 15906726115) (lf 15906726115)) (node (lf 3359079) (lf 8191291226307494019142) (lf 3359079) (lf 3359079)))) (node (node (node (lf 7305658333200028598407) (lf 1116979578335592478) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 483379) (lf 1008900885000749084) (lf 483379) (lf 483379)) (node (lf 8053850198) (lf 1080987067951611956) (lf 8053850198) (lf 8053850198)) (node (lf 1859763) (lf 7674485122781442850828) (lf 1859763) (lf 1859763))) (node (node (lf 14429659287) (lf 864793392365174842) (lf 14429659287) (lf 14429659287)) (node (lf 855787295844221082) (lf 9298167905236374257692) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9371954918371161194702) (lf 138554572865660) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 114852675792889672121417788) (lf 8781713105571002810380) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10671546511) (lf 1117015862219309152) (lf 10671546511) (lf 10671546511)) (node (lf 11806492703664705601592) (lf 9150395800859894513704) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 131407277777063) (lf 1112516660705427468) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304224751809) (lf 8117504225823265783834) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1368103) (lf 8412526029114077249560) (lf 1368103) (lf 1368103)) (node (lf 5436465167) (lf 1035933478955040832) (lf 5436465167) (lf 5436465167)) (node (lf 139104396091597) (lf 7674476113383164837896) (lf 139104396091597) (lf 139104396091597)) (node (lf 3391869) (lf 9445795924111591833670) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1155211) (lf 131954482937896) (lf 1155211) (lf 1155211)) (node (lf 1098981675319574692) (lf 7084360458003596869660) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16846119067) (lf 8486511182484352008250) (lf 16846119067) (lf 16846119067)) (node (lf 16443547861) (lf 6936714439023520940044) (lf 16443547861) (lf 16443547861))) (node (node (lf 50031738740763) (lf 1008913531800387648) (lf 50031738740763) (lf 50031738740763)) (node (lf 558481542260146204) (lf 8264898036627138740254) (lf 558481542260146204) (lf 558481542260146204)) (node (lf 8657838161) (lf 9372081019704308629600) (lf 8657838161) (lf 8657838161)) (node (lf 139104664527037) (lf 9445471634152094990350) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1581215) (lf 1135033563021803622) (lf 1581215) (lf 1581215)) (node (lf 127007083520135) (lf 9150449844055423057960) (lf 127007083520135) (lf 127007083520135)) (node (lf 65977744916520) (lf 1153019920428040206) (lf 65977744916520) (lf 65977744916520)) (node (lf 3490077) (lf 8117459195324550135844) (lf 3490077) (lf 3490077))) (node (node (lf 7046766629) (lf 1144024266716463128) (lf 7046766629) (lf 7046766629)) (node (lf 16040714383) (lf 1026943871886327904) (lf 16040714383) (lf 16040714383)) (node (lf 567514583058202670) (lf 6936669400828223897608) (lf 567514583058202670) (lf 567514583058202670)) (lf 878304192119652376)))) (node (node (node (node (lf 1335435) (lf 864776899690758172) (lf 1335435) (lf 1335435)) (node (lf 130304812884133) (lf 6641539521041959993372) (lf 130304812884133) (lf 130304812884133)) (node (lf 14295916691) (lf 1035937877135769646) (lf 14295916691) (lf 14295916691)) (node (lf 141303419363561) (lf 8707709954294892953608) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 11745353871) (lf 16107724972) (lf 11745353871) (lf 11745353871)) (node (lf 8120639541) (lf 954868684588318748) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218653) (lf 9298167925027583557696) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445854497302812360888) (lf 8117414146134136815628) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 33537051025421) (lf 16107765955) (lf 33537051025421) (lf 33537051025421)) (node (lf 9298023808194401697964) (lf 9371954882630858309662) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7315726437) (lf 1112516660436992008) (lf 7315726437) (lf 7315726437)) (node (lf 140203773386943) (lf 8781587005880947834894) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 15235080355) (lf 954848893110288408) (lf 15235080355) (lf 15235080355)) (node (lf 647179) (lf 9371972902526925963304) (lf 647179) (lf 647179)) (node (lf 9150666052579048063176) (lf 1112503470458011718) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3440955) (lf 1153049056546455594) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4764852231) (lf 1116999920441557020) (lf 4764852231) (lf 4764852231)) (node (lf 104465350049934) (lf 900812294920142876) (lf 104465350049934) (lf 104465350049934)) (node (lf 122609976631447) (lf 8264979113515059462196) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023669) (lf 8781641045777941495816) (lf 2023669) (lf 2023669))) (node (node (lf 14161207443) (lf 837768496066019380) (lf 14161207443) (lf 14161207443)) (node (lf 16711622809) (lf 131955623690268) (lf 16711622809) (lf 16711622809)) (node (lf 4649011904371877330974) (lf 131956429357152) (lf 4649011904371877330974) (lf 4649011904371877330974)) (node (lf 17114816699) (lf 9445669791436188024844) (lf 17114816699) (lf 17114816699))) (node (node (lf 14832607389) (lf 138552693776508) (lf 14832607389) (lf 14832607389)) (node (lf 12953575599) (lf 8264925063722461151272) (lf 12953575599) (lf 12953575599)) (node (lf 1062977070778040484) (lf 1112497969007476748) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 70926620958785) (lf 891797393312661530) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 125906229469349) (lf 9150296712871999160344) (lf 125906229469349) (lf 125906229469349)) (node (lf 1925259) (lf 864790096044884020) (lf 1925259) (lf 1925259)) (node (lf 1941613) (lf 1112519965414375528) (lf 1941613) (lf 1941613)) (node (lf 3539303) (lf 9445669823322025230406) (lf 3539303) (lf 3539303)))) (node (node (node (lf 21991843241990) (lf 94569275416616) (lf 21991843241990) (lf 21991843241990)) (node (lf 1466531) (lf 1135001674567352348) (lf 1466531) (lf 1466531)) (node (lf 1794139) (lf 1135039059573309492) (lf 1794139) (lf 1794139)) (node (lf 8389599349) (lf 8707502790911056789516) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429708439) (lf 1026922978950807610) (lf 14429708439) (lf 14429708439)) (node (lf 1126004372998078618) (lf 9150611967044938924060) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9371954918370892693662) (lf 1008923978503028822) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224768221) (lf 7305604285601620901902) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 14966841503) (lf 1144037459983581280) (lf 14966841503) (lf 14966841503)) (node (lf 141300197728441) (lf 900822191330246696) (lf 141300197728441) (lf 141300197728441)) (node (lf 131407143297191) (lf 1153057303689166860) (lf 131407143297191) (lf 131407143297191)) (node (lf 141303956250849) (lf 9445669799132769419290) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 6912598055) (lf 900822190256504856) (lf 6912598055) (lf 6912598055)) (node (lf 7449862223) (lf 1144019870012129344) (lf 7449862223) (lf 7449862223)) (node (lf 139104127590573) (lf 8707493781512778776584) (lf 139104127590573) (lf 139104127590573)) (node (lf 3383707) (lf 8560289163674697580624) (lf 3383707) (lf 3383707)))) (node (node (node (lf 106506) (lf 95669055479854) (lf 106506) (lf 106506)) (node (lf 1515687) (lf 8412526031313100505116) (lf 1515687) (lf 1515687)) (node (lf 68725987057693) (lf 9150611983537613340730) (lf 68725987057693) (lf 68725987057693)) (node (lf 991351) (lf 8191093036038052151308) (lf 991351) (lf 991351))) (node (node (lf 102815008792731) (lf 131954483134528) (lf 102815008792731) (lf 102815008792731)) (node (lf 139101174472891) (lf 7896017198347805163550) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101321437) (lf 1117024664419237990) (lf 15101321437) (lf 15101321437)) (node (lf 9445872513900345131196) (lf 7674692289463813898254) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12953297049) (lf 138554572824700) (lf 12953297049) (lf 12953297049)) (node (lf 7896134315035445444742) (lf 1026930677478359080) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608659625) (lf 1112497970618089508) (lf 128108608659625) (lf 128108608659625)) (node (lf 3457315) (lf 8191291207615796346916) (lf 3457315) (lf 3457315))) (node (node (lf 92919941079177) (lf 1117009266021957656) (lf 92919941079177) (lf 92919941079177)) (node (lf 6443114574) (lf 1035953270164340836) (lf 6443114574) (lf 6443114574)) (node (lf 132507192058031) (lf 8781343808202534502408) (lf 132507192058031) (lf 132507192058031)) (lf 963877532842246168))))))
set_option maxRecDepth 524288 in
private def p36411 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c5c3095127a202443c88a912507c6442c1aa910d0c4608ac52d4c05830605ac6024f8f8c461c5c88491270ed53016880910f222a44941f091170a060f8c88583cf04563e3c1288355221a188c38b9109180a449e26e876d0d6e19a4382512580fe3952891c6b905b144861b5865aa23f09447c7c39d0b863c441188f8ea23b2dac1718b58a23713a42425119856a0d92716c39f073a38b27a8ceab023e3d427eac07f1d4d3f1e1ce8fd521d23f1a88bc07f1d5544561ce91138b863eea887c0a5221d44463468448a21f43fc1ce85c2a21b01fc759510b80fe3ac2716c2c5043538ae23384dc9c5338a47158e2d2213119c38b84fd09b9441e27a8406a20b13fc1e4813d08ce137425284a90e3a440e33986fea2030e742e183d71e22029487fc07f1d5d43f627b8406a1f71a3434484e0a1f30ea41d290f78d1a1a2426b50f5850e195c2b150f38bb6175c19346998d32196a376c71709b91b8637086ed0cb543c611f8616a1df27dc22a8cdaa1db068c11450eb87560e9430f85550c1943a636785c2a1cf0d6c1b18294a1cb0e9c1d690e384c2097c01450e189e23b0286fc6c70b8543760ae84d89fb33f6486e84eb09e23faa86ecfd91fba13947f14fd989da13dc2798fd8a1b70d9c804829507020e0c0f083b507da00a42118446a10b055c0ad829489bf076c7f944db89be0ec426d506587660eec26c498d8c0217e41e0498981b6111a3c7c68906921e3a392c6890e4925f615e820e9213096c158827285af097416b4905931225f4482872d121125f639a873b131924064be89789097212c42dc901210a41944ab4857850209f40b4484b82f2212c42d873b10ad212627f84a885af0d1c16b46a18d0e1a823f5c8490fd540ee343903aa143428441e46a58d0e0ae42cb86a4a1b31a1c35250138d0e404a86bc2bf202543563f5845510ad2116416872f1089434e2cc90cc859b095c07882cca1a3095c16650cf8f4a1f763ef87dc9203421448050cd8d0e0af434f50cb8cda417281dc59d2075432606f90c7883611227cecf2b04623e723d5c7ab0f5a1f6a862c07700f2104c03480b48f131f3c3c4479b8fbe1e6a861c1e3047e09f410550c1869608fa85fc585217b079c2b250bb867e42ca85cc52d0cb541ce34382bd20e542de34385950d3d42d63439072a07f095c19980f10cfe0aac067903ea167078c11f50b18d0e0af433485990d3d42be3288700a15b0d3430850ab92a625e439f88fca11319c484450a9856a40e61a1836491eb23d481c498192a61ccc4c0509b8cea09d281fc14b04f240fc3bd48f591ea426a853c1291cd54286416873910811e361a490a08ee31dc43c650a58d121acc3904849818a2122851c25b061e0ab433a827292fb25f439d88fc8f031f043c050a180f6427e12e86bf05bd427603b822b00ee007c00685d503a2089284dc9090e7e257a84cc7a90f9b1f3c3e6509180f2424284bc6710e0109de12d827691eb1ccc39a88f4a12b163c849c4130c6942463018242a11f01ec83ec25d20f9423635986fea117096c1568272a113174437f50878f0e1f2a842d08512b61cec47a50858e721cfc48250838cea1c02840c7710f5541fe08c8ec0a0fb0cf416b47bd8f821ef283dc6870cd641dc13f869ea0f31a1c33782b30d3d41de28a8564a0eb1e9c3c3c7d90f0d1e3e35f87248ee71dcc3c782788f6f1f7c3db456783da17fc2b350738cd21a7a838c653052941be33c8274a0db038c14a500784ba401a835c25d0d121afc32d427184b609c213ac25b04e941a603b801f001a07440e78317045526264c289890e622402833c6ab0597095c16550078d7e401a832c73d1309418e2d785c2848b1acc391424384860a2c12250618576417e06b80ec83e3066c0f8505d883610ba82dc46d021d1c1e0a9814f0226097416c8649052909be12d826e8e071c1c3208702a0b328f45a782e916b9415e12e86b905b94156152829f169d414e34680d70836111a828c6870cd627fa827c25d05ad412e343904aa09b19cc38250318d0e40c22a2c68b03d2145c2b1453f8a7e190c2a2504b857a19b43514d03994e340c3988d04a09319dc29d50478576083a822c2b5041e410e1458364a0830ae4352503f8f9e1e4a1c0c367070140f6343903b857a1a9281cc98912ae1cdc480421184220a3439344338d1a17e41e08421099a1af4223828d0e4910ae2158645086540de3208651085140d613080d92011084634484470ca21c82106c20d04fe08424ffc2bd0d4527ee4fd89fea0670afc3525031857e1a8a5c5cb91171a113c5c549fb93f627e622789f8a05f140c26f49198cd61a72434c8690ae22462816c0df09aa0d3c22386510e49086603a8218a057147c2e0502983f20172813c3c5004e007c1f490258b6a0f02811c46f0cb5408637a865aa03f18742da85e8a03b08d404a501b88e60f0203fc06f00fd40660fa90178076017280ac5b104660862809c6690d41025603880948f871f643e150118b5e1702807c2790f0a1f7c3c7500d807e0252805c0e90529402634581e70529401e1a482dea00b0d2435f82daa0070fdc0505001835e07040144fff8576035c2248ff501da0fb4025806b07013ff634486091ff707b42b44cff99fe15bc5d24ff983ce162c1ba85649fef02241164ff581ae111a7f9c5110a953fc60d581b90051) (ReplayFast.packedGroup 6 0x1a76343869c8e4f1a2439340c384c2030a139c25b04e5159634585649ff71a2c7fd45698d1615a22b0c68b0ac1158e345856287070d9c1c1437f86ce0dfa28cc36b0a31068612f81a09ff31a347fc4ff58d1a3fd2222c68d08891136346844c888f1a34223444b8d1a112a326c64d21e941463a990b08b2b1654828512d80de046404145778d2215da895c3ef07813bf62358efca22b0e941d884a4a2031c2c2fb50dd87ea119c27f90dc8093011c0248294a00b16b42fb4f8f87e6119c27f84d88f87039c02d41d584f218f43e18790839b081414a401183aa00440e64efd88d2196a6cbd10107b20f6c7f0479984f21eb43cc49d38d2e1dba1cfc02d040e0752040c0810162274c1ee839f228601fc7294a2d83f601824eecd971b320a524d4c1bb04191f8e1b483c0873f02044e983dd07b2450c1cf87e30162049472d47e387b20f7488a80b11cb50e7e04080b113a60f741ed9143073e28b404083cf073a26a44ee87e31df93d6612e90049dfb397c0958f2693bb0f3c4e983dd0102450c1cf83db145a26a428189dd06a605dc37683bb225608bc12849a9822e140c1e184671352212425281590ce644b2576c8f712161ccc4814a2d824a39821cfc08101620e7a388c46709490e7e4e983dd22860e7c03f8e5e873f02044e983dd07b6450c8a283d907ba0f6c388839e9353140c1e184671dfa21223f1cf590b850e7e1ce9115073e398a388c503079e0e7438b86230e2205dc86f876a8e23188c38b872b0a063e3c0c1818915da28b44d486810676033c38887e30299451688a80b11cc13d867b08ec1024639b27b0c11f02563d828a1c0ab010144e635e8724a2671c6411e861285b709741a382daa25b44b437f871d22652206430888d04922202896c71722652776311871713ba1a1c3b649dd8c461c5c7c7876b0eda19a4382865108e2277426b5127809a444426d511f8c9e16f42b2861688931a343228448a02f097416d4f598d961b3c795408193a60f4404083dd1dfe01fc0528e9c8103274c1ee83d907a2020478c8f1d1eb20554770811b07a20f741ce901707a20f741ec8f19223e0e741e4813d21be212288fd1151cad3d664e983dd07a2020478e83db1e3e0f647ac8f18a20b44248824f59873a3d6480bd0e91e2d3d661e7839d22120e7c7904081814a02023ddc7cf0f7502064e983d907a202040ae81511eb23adc08f91148103274c80b83d907a2020488f9125824a04a475a511fa23e049475b511fa24e0f3c8849125223d449e0928ebaa24b0e741cf511f824a3afa1cfc6cb0b8502064e983d1073e44944e98081073a170c1e8839f0d9e447a040c3d107b2444c1e89017079e0e7c8849125073a170c1e8839f0d96020475f512581023aea88fc0811d69444e03f8eb6a11b01fc75f501787a20f6c7ebc07f1d793f3620d865a9f8f07ec80b4fc59bf60b147064fbb8032073a7a8c01903951f8e3f1877d8f621df2550c45315413bf625286732119274e4e9911313a63e841eb8efd014a274c602c07f1d35274e6028fbb13a644b4058912707c244e41f18fc50d8e0e7c88f8fd71f8e140438b86230ed60d4c7a8812b01013d4612882311f15274e7dd80b113a63eec602912d1f9a1b2c7a885071e2a0f847e84fcd9e220f847e64f518d8e450c892846d228a3d4408f83e11dbd451688a9142a24b450c1e19124a28739541f08eaa93a73eec1e18c050d8e13ec23384a9027a274a864c68d2191274e8968c050d8e3eec27d83c308ce12a44e98eaf022e44528a0c621082d38a634689dd81be11224e9c4fb07861b1c23384a902d61b1c27d83c308ce128c1e784d90836137487d84a902661b2c224905d0512035c33d866d200a45041e784fb08ce136487d86c70786128c20d844901ae12a425780b30306274c0738de907c638a24e9c9d305d627728a0c2e705e230fc4e88455188944fe0f18240a27b07ec89bc0e700c144b60558fba85b3097416c50ff8c56105a7ddcc050d8e43fc89b8fbb225a1b2c89e8fb707c20294784513d9f7e13f41e48467027a12a289bd0ff180a0f5c89b80a5224d44ee15f8294a2733f043678fcca26f0f4c1eb90ff180a1b1c1e4813d10920294786484988ce212289ad131078144ce26b90c78d1a431a898c5bd0b76196a87fcc0521fe01fc88f512f82ba1bb27e2c6cb0d9a3f12896cfbb0d9e3ed2893cf110d9e3c2a88fceaf0d9e3aa287fcc0521fe447c7ea839f07a63aac7e686cb1fa2142c893846d1ea20202893c6c7224b0e7c25481170101447e363839f08ce13fc2548117223e0204753511f873e0f5c88f80811ca9447e1ea839f223e1b2c0408eaea23f0f3c0ae8467073e020488f50ffa1fe3f541e99116a1ff3f5487f83d507ae13fc87c83a9180a1b1c1e786cb224a3c4c78a86ed0e2e05ac0ac84d7218e129a892cc050d960f541d483cf02ba01fc88fceb30dda3ac288ac39f010144067e78fbd07be3eda7e7c3d507a63f3a602d101180a3e84889c07f01623a6a846c4672212423426e4c05a22602c46025113873a440488946ed8a0a1bb2887c28105061122885c71f09b93f5e1ce8fd721d23f22602d10f180a0944892823100fe3a2a602d101221e44548928c0507c2445c28183e322160f3c1a9835505ca44343118f8f02be0554115904f179d30168878c05224e447a895c6232253)) (q (ReplayFast.packedGroup 6 0x13f48bc521988da044a8bcc3f322f1485e34385a0a35717bc2f486b5235548568518010a4270dc422880c6a4231bbc28584a907761792907c6ef094548363e08114a41706540d3520987ea13628b5c15d22d5481e118901d000a47b289ac367226948161f68380a407090c6105201802e01b28ffc5b50c2547ce33c91f2a3fb069c002805ca3f708bc10d51f9887212f28fbc7990fa547d62d783a2a3e7071413851f18e2e183289ac3ef2269299e1218a66a3df08d404b51ed8b5e086274ec1131d3a043a80ec3e3203947ae14f8694a3d30a4412051e5a3ca031a8f3c4a9094a19cc35a865aa3cb000c02d51e38d7e47861a48722a3bf1e7436951dd807e451a8edc41b0859476629391d4a3af037c22551d58b5a17028e9c5af205547461ef83a2a39f0d1416c51cd847608f414a416582ca059c14a51cb884644428e4c3f50781471e23384a2a38b10f421351c3836a00a28e0c785013146fe026804f0529451e1ed9146a37b00640e851bb8882109a8d9c3672365458602a8294868f0d1c16c501b80f60f1c2da861907e63dc41b58faaa02b16d47b8c07b20353a761a387c09c330fbc80a4d9389d21202109ce9d22c2364c1098e9d236a3dc40568e19237307d48dbc03500b946d61e58221005e023a8d9c5b52255465e3379196a3630f840a38096a35f142c2544e9d80fe3a728d6c5b9235716dc32d51a383c6468a8d4c67b04e1469e2f583c10d8e117c24351a58cf209da8d1c1cb039e14e413940b7804602dc0e58263019146861b9822f0a8e18428cfc43906e145662d8819522b140861e383c1095216e4810519d9dfa196c2dc83c0a33701e41fb91918c3216d429a9190a33316d4899c3ef0c3244ca041c3e10105465e15986a0a32b008c0e75193856609ca8c8c52f1f5545ee0a880a09f5f11d432d4fab878e17943f1c6f50dc63bf43f1865a9f4f0d143e04083828e020a109c213015a46427d0c6e90cb53e161e38eff8dde1792109d191014a084a02fc1f501ce017a109d1911dfe084c7d083671c3200d46c983cb00ee3e148bd8faf0b6a0fbc1e091771f56155430c860d0c220d3411f829103d60e1421084cd088d084e7c283dd1c32464409e82131f4d46463ca8e9ca31f1dbc3b6918d8d661ca28c5c16b014146261a486bf0e5142e629990b8a30f14542b15185846240328c1c7410e0146061d283b30bd11e4e3de8792a2ff106c223515f87c6457a8bec5b50c3217a28bdc13d1f4e0f8c109517783f601728b5c3f509b9459633d8908a2bb1184241500b81d6402a8adc44301c53eb6230916a9f5319cc3804d939f5a01fc74e9165073a0f3c6c98fa7014a3bfc1f183dd07c23ebc7d08fa920563eac2aa91671f6214146ca817722ce170c7d886c70e2e187c3b550eb8e2e43aa6cac61f0dda1c5c8ad4d93a2ca0f3c03f8e9d00ee364c6ca83c9027a45dc8ae8faf02f2029477f83dd07c23e847d4836708ce212425283c10ce616f489886ff083645e638b84d6a2ef459403f8e9d014a3bfc1f183e11f5e44147d451758172047407d42db8d860b6a06ec0d901ba00a28b9c15302260b643e086510c8245c621784aaa2df19dc218516d832a08627a3c55506f9084e01a8075022e04bc7a380b90012452c1098094a2d71394241501b87e6406a8b4c04b0051459e36485c2a2cb01fc74e80ad1c32029477f80351f0a458e1188094a20b0fcc8825161814a3bfa8afc035203945761ef83e31f52057477f515b87761832297c19d0a5d456611c8218a2af1ea41ab5155833600a28a9c7a30fc9454623986eca29f1c5c3b5514d824e01ba8a5c463229302e407e51478a920dca8a2c4391ffd450e1f791338aaa1842897c0350105448e1f7837e8a5f14bc2a88518a23f00d404a510b87e2014405051098b5e08c410d50f589ba435e35f834905b140be11a900c8bef16b411a85f6a02b15541c04fff807e0dc23cac11700dd06660cc87948e0f01ec38344338c0210ca7f9c649223d3f3e20d8ffe9b2f0f4420049f987ee44ca376c3f30dd91f7e1fb912e8fb30fcc88544df8d06137a3ebc67b085d1f3e1f3902e84231a2410847c788aa27e210bc075042d1f163418ff28a9b1a0c2a6454f8d06153a2a5c6830a95086e03a821a8e1f01d480a46958cfe1a52340c6810e1d1c36340870c81f301cc07c40fd80e603f2133c56d19a903ee03980fa812f01c404b409984aa099a049c0710131020e038809280df01bc04147c184ba448a3d8cd9707a23f3a3d6c3f322111e8e3d687a28f071eb43c147918f9e1e423bbc7b10eed06663e081988f671f043d9479d8fb21f5a3cbc7d90f391de63ef87788c7b1f1c31e47958f8a18f213cc79704f11e4e3ca82788f231e4c13c477f8f2209e20ccc77f033140361ee8071201942fe34390d68d4b1d8435250bd8d1642f285bc68b217d26262118988848b1a2412250b1857a42da2b3c68b0acd41ee2bd907aa0ef1a2c83b50a98e9e42a282dc07b20b541561549054a05b1a2481650338d0e40ca48cc68712314106343904093ff1a1c4ff411180f60442086c07b0219044e03d8112822b01ec08a438586ce0e121bec36706f9400e03c9002814301e405047218d121c8216fc25d05bd0b7612e82dc8e531a2439447238d121c8a087c07b021d109e1b48426811f01dc04746a38d0e1a8a34fc6870d3d) (q (ReplayFast.packedGroup 6 0x22bc98f861f04854d4e8768098a69f232414c8665013101ae0358964928721cc0db88c880d71cac03c861b048622bc0358969269e250c46f935311f24d560c78189129a11544025353866216fc9a8896d0bb222629a8c2a50cbe0b9c35583570f561b4a4a1c96900f61e34847904f05ba415c3b4828d0ca2062c2828805088e114c4a1534f80f2186c12188af0c4a18a42df872b05c21bc496c896d11f2197c152832b06ae1e9c3ce86d30d561aa446f878d12e101ae03c861b048622bc03b8629016a18942df872b077e0eb43b0875f0e921d4c47c897112da17b419586a900d60b849a7865d0cde1b4c46487db053242041ab534f93fe0924439406b80ee007c006822500d64c7c4ff81d080d7253400f800d0cde01ac0e8534d8b3240f29a5c66301314d2615682718cea09c29a3c7570572404a9a2c2f111be239c4b6504b8f364342035c91500d6201422a8969209624c29a1c6690d394c4e03d9312a6831aac868533f869a1c9a99ec7310d031aa4340533b868a0b7a99cc66320eb026483a8356a66f0d143095335a06e4a92999c01f001a465c81e81d091cf01ec1849056917f22fc46b4847828e211a45fc8bf05e2239a07ec21b042e0e8400380fca6631b54997c79d0f954cb61f18094a65713fc0c853298de612a2993c6ad0d0126064c08978a64b19ec82e5323855e19e40df8274914b1ab425a8680902f22940c188169c330e1c70c53218cde4c7e15986a2a63b0acc3378270a3430f748d0531b8e4a183298cc077036e089298bc67b21154c5649e892ca6270d1482753118df617aa49ec82708fe24f2987c741202540e615c874b20714c363369030a61707b412353098e36057c26e52e788c64b9a983c1e7041547e623091f8a60b093c1508250a607050497c5301832a1c3a97fc2010ab207c237cc6f90cb54bf61eb83fc817702ec06780faa5f70144014512f87c244ba97cc02f043a023a974c35525d149262d89248a5ef0ac413752f58b6217d2979c34307ea1c9a978c737191d3eee0058fbaa5df0f941c492ed80960e02975c5150ac14ba636682f6a5cf0b1409180fca5cb02f40a7810ea5c70abc13752e183fe066c0e552df8a7214c432d52dd82f2028296dc4e724fd4b661b08632a4430ea491052d787320f941ca52d584ae0ccc3cc52d383b614442a652d186261c0a967c3f700a2156c1c052cd830a46d2965c5b5078e48a489c83c0a59314d41e5822122f9468601f91a1012940a601a9028a58f0f1c1dd85c909554b163218430a58714d42f352c18182109a95fc67308594af60fa8060a5771bc42f3520f88ce13f4907516180a6458290fc137243d2f261628bc8880b13dc2024cb18d2232c295cc46707da135a95bc089045527be54f89ef018a3122895c36722554ad602883f106fd3d1e1f78f46a567035c88852b1801646f21a3c113068e043a957c02303a14ab62cd820c9fff0f747ff43ff87ae0ffa897c147225d4aae0f98060a553049403752a78df61be429d52a5893219cc37e52a389960d3c39352a1879205040475205a2224814223529f888e1f1a5decbbd253e29341718a50a53f2ef417282e9177d2c2e0a382c516154a762aa8611047e01442238384977b293c5de82ef17914a4612e825b2521274e37589d2a53704fc1914bd1a5362f745e382e317a14a6e94d8bc905d62efa94dc2e705e22ef294cc3d701294a5e6b080351a214a569198d0ca52704fc37984a6a52304fc1b086f306414a3e0fb8b9aa51b186c918528b8a5a3bf2944c0db00514a1e2ad838499771a2c3448616996f19ec13a49f58dd619dc25349f38f3a1f824f8c9f1196e27cc22789f4996f114c2288cc093e332dc4f8845519754a16043822d005a02d2941c03f07ba024a637c2f505d231ba548cae114fe0bac548528189d649fe1e98404a4fb29f4547927b85d62b5a93cc3bb0752186c2f251eb8cc647aa3b8c7710fb52b8e2b88ae2a4ef1e6c3ea4ce18d161a243064cdf80a60e02589ca31143e0bac51049fb98d62acc0788b128f8f27ec3e38ce108a233923e3c7c708a6337a93ac57d20ed49ce024806ca4e3081c05a526f970633242b98cd4a4db0fa43118416a4d70e6c2015269814a496a933c3750c2d12b601f8372894f129c1d484aca4cb0d2c12052638462094282dc13320b54986239815509b1497e8a580cb05d6121a8bac46322e912f61f084bca2e745cc087525d89d60ffa92dc07f1d01496601d8370a4af13c41ff525583b615bc0fe52538396073c2c690788bdf16744ff45e78bce0eac2f7525185221592927c47302211ad635a86b707810ce619c870ca49b15b43e2524b801600640e952498466086a923c38b00963862922c3c9027a1292921c33d202d4906354870ca47f1d0c1a68603048948f6398923b865e0d5a91cc6410c8a1314223828d0e4948de2fd872699a30cb41ab4ccb931a1c8a31fc63f0c9610ba663c31912112e1633a89089703331c5c28b810ada2dfa663cccb0ae615c46634ccb99a215bc6655235873a1002919c3d7080148c62da85eaa45f1acc392522d8c4e48ae1e28416a237118488d522988ce489e1f983c0a44b0f5420051478076451a911c34f0e510ff627a83fca2bb139c8ae50658766419426b834f0e451e063c0878aa413119c9045221877617a290fc46d094948761dd84a4a437) (ReplayFast.packedGroup 6 0x116c8f281fb11be0bd42e14167a7aa10041ea83d107a60f3c7628ed700a211ec2e0839d00b24efc20390fd09c6059c4c493d31cda3b641178e912022418c982821b04a238b4292832911321eac1ab4ed9a006462c0ab84470836437c253416780a24efc9bc815d02ce119c21e844322161eb426e823b0c0618247438d5d0e3a3a641c090110732146c9eb4ed79d563ac40ae87ad21fa3aca762ced71d9a3b649da8ec49db305743d690fd1db11a6614a81cd0d314f5e14a81cd0a5e1a6634c85a0a7ab02a49da8dd92502376c0ae8407244a13dc6f087ad1bc54f4e0a8905aa7a308a419353cfa2ca09cc33a84a69a9f0cfc1b24d4d9a9e353484253cd8b5a0f6c1d153cb8a4e07d48fe53c98872243a9e3c3430e4d4f1611791ed1d194f0e01d87c2a7831b0416e53bf86fe0e142aa8398a77b157c1c253bb81ce11629dcc19d0a31474603a91d0a76f151c1c053b589e2101a9d9c55507094ec636793af8b5a170a9d6c71d0d891f4601181d28f7b1ef43e853a7832a4e9a9c6c52727194eae28f91d4a753112c3e351e9851a47a29d3c527034d4e9617888dea74702f401453a184b6097c0e8426f836e0abc18a826ea73f096c12f86470cae14ec0e8539d871e01b29cdc20303fe0a5291ac2331841170629392350b814e6601181ca82cf059c9cbc23d22154de61f89378a72b474c74653938b5a0e8a9c8c23d02ce400a9c7c5af27094e368088e8c839b08040e6538b817a04520f8c55703e14e263cb877ea70f11b4088536d80e64db29c2c5270b8145561e49154a70700b4114538180f2011401690e2a38707248e15195801e46529bfc25b04be074a9bec6890d1a0574270537b87520eec2f553798d161a340288384a6ef0544088537587aa10129b9c4e709ea391a9b8c68b070946761e3919ca4830e94920536f87b649629b6c4650745474623085b123a14dae130825d02254da633b842e9f5f11dc7d7536787524d961dd85eca6c71a4422e53618cea09ca9afc39907014d76009802703954d6e1348010a6b30e941d985eca6af04c416f53558c82193c2a05351870a0e529a7c68d01be0a529a5c6f1245d485e3459216a6930f1c37d813f109144061ef91009a0315243858d008c17429430553458e764d4299ec119229148461e3921087fb0f541fe4d9587e636527e7c68d1f9d237e14f88dea62b045c98a533392324cca984c505261145161ee9144a2b7014c8ad52e1805a4b8299cc32f267912b61ee84aca64f0cd499352d38ade4b4a943c3ef250d4a4e2859292a2a305548a8514b823a452a26fc56f09bd4c661fa8167069a0282981c3c926054c461879348996f0ac465b4cc78cea331a938c0d7218d14be2dd852e93131a344c450b18cd642c2920c3b30bd5487e1e39310a33f09cc008515786ce0f028aac46d2255454e23681330951450619f8246a243191435050ada15a1832847c3d724ad421e31485ea9f6300ec02d4f0782620b3c0a9810c9d4b05542398131021d388e7838fb11d4a02cc7114f079d4a388c91980a91e0d41d61f2837ea0d308d48d84fa787da0f02752cea5122a3c1a752c07f014a3a924f9c48d078125c61e0896d86d244824b4c3e92281259611085ec92c719b434e494d88c20f641d149438c22183c1a785bd09961c92498c03b11490b6e1e4921e8213042416d4915806a1f0a47cc46123a10c261848fa691cf0fb41f98560892f125c2154615866a1ab416591530e19183e30a83b30c1d237e9a5908723d523261e5808e915f0d9c02a9154914b0f648cf460b8e4e1e3c1a183228c0b181430583c091331aac36a48738cc215cc434c2a90d2920c619a88a4900b060c192406b9132201449888f9106225a415288e712da1cec48a907511be0ca48ab8079100a24c447c883112d2239c4b6873b00d601dc48a822920ea237c1948873115e090c0d1865f054a1e243e6934b0d2a2594464856b0bfe06dc31a841310d121ce0d182a5049221cc0db9339119124564188969126223e4473896d0e76197c40283bf075a16fc2f28943115e092448a494380f2090c84885f112e20cbc354924113e61b4a473c07711ce250c11448e791ce250e2ec896491cf2594035893111f220c44b48943036e201415281a311924d2c3c387a711ce237c194807700f20d5c39f894d082a49c431a494380ee25942ec9069045120c649888f900d6465c03b801f001a25949a681d10452250c418869c928721cc03c86190486250a498c06b26aa25a415c86a1106319b4498480580d60b8498c88f90306423c0c781891062237c4a6880505d223248cb8962a6330b849a288c926324d3c439534585c64d129a7c07705c208ac4b285d912da0b9c46f931312870924457406b8e5601ac4a188df113241d63c6897111ce25b403b822b04520b8417d8301034623e4464832f0532199483a531f868a08fa4a1c94311f201ac03b889906c208aa48ac91510e5431633685ee9287250c44c496388aa25a248ad0c51229250e194806b0e5601dc4b2822b04520b844b187a906ae0a64150894292c701dc0358229034608ac170872b00f21e243e6931f12d20a949a588c9062e06dc4b688730cbe092434a88af0ae2090c2ff8962a63f01dc0358229034608ac170875312da4c7c43981b7269d4c7e03b806b045208ac00f800d00f207cc0e8824904da)))) (q (q (ReplayFast.packedGroup 6 0xabc9cd8049274551fe1e386ef251951f621180db018551ee33686a0a8f301441f88380810b0a1c13d8d4d010a14d41075477827646d2a37c3f32251021612f825b044246d404281d2a8d310bc25154618df6086a899c6a10b4139b60fb8e6c9a5f51bca349133050e09ec2b5820f1a5e3534052946103ee39b49198d62a8c348cc6b04d4d84be096c0178221039534be697807f1ab634248a38d3d246635346944d2f80fe0a1c13d856b041e0a141448d091a6e07ec6cb92331a7a34a41f792fb00a200c46978d49845e093a697c25d2006462c0a281511a5e45d46a494771a72087ca305477858a51c608d8a3aa26751bc8999470a8eb01fca3a5471a8e20294a3b92251a4551de9128d7528b6363aa38c07f28e13536143828500a2090488593d500fe0a1c13d92811a9944cea3794690c8e09ec32c828900fe51dca3c91331aa6186421780ed01ce27f2899c5b5050e0a14052823f2266362e6c58d6f28b70f5ca2d54798b6a0a1c142827b0512347c68486192286029411f547780fe51d40528d9724663592a3acd971a794bee03c825f04c20d9c97d54738b6a0f1c9145471a44a356aa37c0ad246602a4a36c07f1a5151ae03f8d3ca8d30fec04092331ae1356603f8d58a8cf08c46c654658aca1842a31c07d0169518612e825b0df604fc192545da8ba08cc11a8d62a8bf087c18f545d9aea08c46c7545b806a458aa2cc39b09050e7e10f8535073d515e1778b4ca8ab348c0fa8d8498870bc41738c42805701dc0158aa8a2d30f1c8d94aa984be09841b3916895132aa41758a88a8a7199444c48c984462322a28c46d26d5513e299919ca89b1b843b7876b0d361c6c14a544b8cf2196aa24d1e309b9511e1a7910aa51714cc94553cf85624f3aa22c2df064533ae27b8ceaa88722140d2889aa883035c2254d379a6e34d414a4c0187aa0f4c7674bff97fe2cc42b88c008353148c0d4543f82323d226e2cdc31b8a0a52857c645215d1be608a810f02620b62373c6e70df150f65518ad70e622b62838c64920e150ee1788a5ea8730ec41d29115220612a2a1bccd5199e15c45c14df7824a04646fb54358cee10a432a8540a86711cc26b536389e64d8a182c011232a0c1283ac04b071241d2a18c0c1085d4b5e011810ea2af4b5c8ab8394a6e70bc453c4e3ba6e638ec2778e408e0f1c1c087542f825650b6366911aa8570e442d45429877612aa716c22f1c59509e1ea8f30a84b1b34244471189f61c42a11c46f09c150861c5837ea83f1bec1e385eca83b10fc26c541b8686184aa0cc2df063d505e12d825f039550568a68f7ca8270f8c04b54118226503e060865aa81b404c350866d0955059e12d8166a817013c0f854098eaa465a7abc12b023e3d5aa03d14d1fd9337e2aa8f4719be183485684470ca21c9284dc32321360c72a02c3e10745500e33c8908a803012c1c14d1f9a3e347414a53ffa2c2110c1c253fd8a120f0c25453fb824a3eca9fcc1251c454fde344860e860b0c1408953f584b6097418e53f38a4e171a9f8c3750f8d4fbe34386890ed94fb67d78114a7d70e9426c53e98f82435c3b553e7a29a38ba9f2c12b00dd4f8e29b867500214f86162811f01f94f7e13f80eca7bb0f0c283926ca7b71e5425450ff8786141c87f53d9a6f236828e3c3c309f6471a05bc00f016d4f4e0198380a79b0b1407e53c583c625f29dfc4ff1c55020603f808085ff04cc9c34259867a0bfc3e0419984b2066299ec46526794db618981909eb744b47ad4add86d6067401449ef8ae62b721efc6710a85086e09f84a682cf0ab414a40fb8b0a18ba040c0a501f602040b38ebb1cd23af474685ad02a208cc10d8eb50b5a474487492491d6e084c1618131249d086e099846d26ee0b0c10d40fb814a02040b38ebb1cd23a340a880a91bae03ec75a85af22ce3afc8a88eb712623a9c02883de81f705440548dd727a6005c1ef4081814a059c75d8081271a39ec01680fb1bae1f0c002803b1d4e4f1488543dfa00608bc4f740fb82ba3adc2328157028a002c0168dd7017245d475a80fb1262046c753821307e24f349df8ebd0b5a0f7c9b653cd9d6e10d422393bb083613b49498ebe9a8f118c9e640c981ce0474063408182ce020475e80a91bae3a341198d468103059c75d8081271a39ea04dc22b17d102060b3809b0152375c75d80731d1a16bc8e98eb901923ad423183a322ce3afc30f8d47045e442c8018391010200cc1b0805d049232326a3cebb13df3a348f680050f8503260548dd71db203220c9c4ff08ce1f62064c3f701523a348e98eb91a8e350c03c9003045e08ec11e819306ce4efc06485550a5e13fc2338443087a137438e86030cb614dc34c41938152375c9e18ea681932624014819323d9026e0b380a9013605c40bb816b02ba055c1fb8ebb1d1a375c07380b90f86001401d8ea723da032403093bf04c60924223841b13dd4f5e1629248a7ab0fd40ae80a0a60b180c30485a0a3eb16b42fa4167814a059a76cc0330f853b5e231811d09053b1688884e09d1f1a3434484da9cdb148c90543d180ea47d20b3c40107aa059c1e887aba76a3b1a1e8c40107a20f541e98ec502ce116c9da8ec102ba3a3c8e98ec30aaa365487e8ec888b74ed47544167a7aa10041ea83d31d8a0e740b38ecf21ba10d487e85c10f86039c00180610192) (ReplayFast.packedGroup 6 0x2e7605580808c2b2e745c98b9f0e66185262dc6530c8e0a1413d825d04b60b8436583650dfe329462d82e3190135ae6978d170c3a3482688d4a3050e0a1413d82891a3e07dc6884d37805e4e821cec6190c42187c69b94971b660e740528d6d2466170432986471aee358420384f51ad60f2409e93030dfe21226b6d2811ad9548627784069adb48cc6b6551f9f020e121cec6190c4234dca4b80a51a6e188468b8d671a7a00d404a86211a7a34dc30f8db70c32525c6d9839d04ba096c2e1916704a21b1c3658dab06a6084c0a083209a7b359c1188d869a6f02b492386190c4201fc143828504f60a2469e8d3701024614694551d80fe350aa8dc4d5069e037c39286510899545e19b80cf0ee53396a8b8ce4aa33133489c551799de1cb46784c7b98f603c458d551586d20e9c2548430a9ef2b4ca7b8ae8aa271b144b6551186861c92a87c6bd2045541e0169506996732cc55540978462025aa86c3ed072530ae615847f184d542e1de83b70051542623684690185541e0ff94869ec73d8c0938e730d2239ba08cc11d02323b22a82c3ad077e17b29b2d35929fa4d9426e4681822251f20f0c3ad074e0782166c333059912d625a833b0d0133fe17688989487208c41280288b0b161467f8ade8b0b1614521856d148916162b8857315b50aa60db8585041507f615481d903f92bc639c872f15e1539e2b5856517012abea738aaeaa072b5456785731481099e1338cc8aa030f2c2f24cb3995a11fc65954ff85da53ca7b1cf630d223d92a7ec3a5075213727b0cf611c3553ee7118e1b09de084a579c73315e553e656a8ad70e5a2b629dec05507de4ef2a7bc73915d553d63dd854aa9e71ce471154f19cde3a8c0918ec2a90f066c0e7543f874e0edc252519f8cde467c98e50a7a14e521c093943ea90f429ca4354ef823e04ac7b154ed9d46049c7d95429875650a2a75c6870d121d92a74c5350b51333e457856295c72ba45718a4682cf1a241a1816684cf099c66750a7824a046c85354e7947e15cc55a54e58ae62fea67fcae50ade292254dca8f152e1ccc54d4cfd949615cc5774b9b973633fc67e4acd867a0b62519ca33159a2b1425c8ad8959b12d42598acc9467289c51284b114652b0e139864105b107963678129158507860f281e0a4cb078c93254e38d5a1e6c3ee937d04660ce2a70c5cf0e05537e3018240a9bb16f41e051798bfe442a780c3dd1ffe3c0421a83bb22f1536e856922e86e700fc1ee837298371a7448c86690bc9305e60b8c1b0e6e309236bc1b70dad07860f08028a9b3126421554d7a3ae262422284210229516635d8720a4af516492b54d58c3a48aa843c3c5210d409603c83f72049534e38d834b09b948761d5921ca3bf198c8f591df0f955236a69948d1c0d534e0fb81f51c79534662c82e3193d533e32a864f08f14b1615c86a299f319549624ba186ce533a5cdccf9173615b45d04cf98ae615c467c54cf87ca0f02a66c98900520dec070844aa9970694740548f851609f410449718d9e523a2e4c6e30b921bd44b854c982b2057c9cd54c78c2618340f68564a98b03b40c854c389f653061f38416a97f19cc82e54bd817204640634bc7847a400a5dfcbc717ba0bd45df4bc785e60bbc5e346db8ae606949d246d7855e09c231bc6d70c6e1b6aa5dc25b055e0a528c6c34d231952e61999066a35f1d04852509987d6105a683d09923d52cee19583291675340e8d78d031a0e32aaa5bc13d236952d602893d49c033804a51c1f5291b07ec7404e019c3a07dc70054538a4e3a028d7c709235d426e39a909a9deb0f1c77a540b85d6514a100c201281507c610081f0a2ab01ec8aa534586524d122fbc3e30bed491627f92449f0f14c47c35483857252329bec335290549a61e592688327057c0c951cb87ea4df2263c0df098d036e06d91ca9b6734bc6d9529d87de4a7286dd16121b5479e1dd91e69e0b1aec1e04e1fa96a3c14a5189151c3d528ea5180b3042552d6a5180ab042552ce2788482a963435c26d524588ce4912a51c3fb010248cc782544f8966386a780c03f0e2e0fcc1b9c60d0a8e0dca750c3d724b9386e70d807f1d41386e0568e1b1e0201fca58452d8a5a513a7c3c19d0ab6521270dcf871c36528ca2d8212a963029475054af844217a2a56d0ad047d52ae2aa91b3295318348569138a94f143493643b387661792a52c38712d147be1f191eea94702cc70d80ab122a3c02263c4c722fd528613e823ea93f195406145f58a9216b41ed85f4a93b412433b86550851526e301834d0e4546be68191af1a0f1cd468351af8e5a32a2683c73b1a0d426e3968733193d3e061448659088d1abe15a8d4e842b09f41ac83452135066628982150d5e066277ac6ef235d3a0677a8e811f0152661f986170c221c5c31a5497810202d27c0c4011f013e9e239807b06ce3e9a740c07f01623a02a4ac15520b5524e0b184dca29f14148a752698446496e378928c9deb496c9348ef507ae02c47c054918a0249b2a47c089149504d609a92f8a41f0f1c907451783d2145c2b251db8cda476aa46c7610b1a1a7a9d2c73b27491e0604c878103f9522e2c68918a91319643238428a90f3a7c08e8e64a90b16dc28c53df85224f7a864c46722f243243d651bd805a46f403654838d5a0b2a264c4c909860f02a40c02d039e)) (q (ReplayFast.packedGroup 6 0xd5e05980f283fb197c0fe872d0f061f4c4344335983e2ebc61185d50ada307212fc07f1ab508b6053945d03e6093a07dc069041d03ce05380fb01e607cc6da824f0466361a07dc0a701e634bc2df86310c5e03ec2c885990b3608b42b5872b050e09ec10481f305120cd403b802f26fe0d5c12f80a500ad097e01780770346097c12e825b04c23fc446188db1246022446f82e914850d5e1b3947921c600cc02e8d231a1a0f54a2e8094866b51d4a3c807f1ab108b60f98207045a02b4697807f23b234ca116cd851a5e149c9058d8e81e7029c0798d2f0b7e489404092331ae905fe01693a081e703cc0538db502fe345c0fa8d81045a02046a6951c849b0d54128422d9a2e457c6b3417f815a5472079c39d014e194c323825b147a34bc2df862f0ad603cc19a82e1049a068c1ab822d027a1c145ce847d1a3a1d843b1817f04ca2d5c5a88455138511f65ce8d6b10622de21abc25d04b62ca459382e305d62cac6b58830849b0b8408b8d2f0b7e194c323824d1b0a01bc6ad813d005e1c146dc8971282d093617081171a5e16fc143828507aa01bc23e824d06ae020404a824700662c944328863250a438a126c2e10b7e194c323813d0e0a2e74126447d8b7e11f21abc0811a510cd66978357066911f611a82330102358a1abc5bf0102517219ac1171a5e16fc1438285066a02041238b2500de022469c4335866a1cac143828506c2090412e825b167a2c9459d8b3905320c6c1ab8b490f5219943c48098866b34bc2df8287050a068c19a813b048208a459243359a5e47646cd40f38ad634bc053833501e616bc2d68d8e866b097412d8b6f20b21d84418833505d60bb451c433584ba096c5a682f5147503ce2b5872b04ba096c079833516ba2d3451d874f0ec21d6c3b18b6d16d22dac5b186a90cc647ac23f9330866b34bc86f80f3014e0cd43d1856b1a5e16fc395825d04b611f4356829f23d6237c3e587870daa2cac5bc832116e11b5605383610e9e366c36a8bad16e22cda36ad30126f91ab63958b770d5a1d3c3ea8d35175511f639587610e921d7c5bd8b730daa11f43ea47a38ad61cac3cf87a30f9a1f6c8f586d50d5b2ddc3ad86ac8dab1cac3b0875f1ad62dcc278940a8d5b1cac5bb8a4917521d8ca05847f172d0cd6395825b169e28e41b0874f0ec21d6c3b18d9b16b62d5c5ac8b5113ba1ab419a865f08fe0b2c93b86d481e71cac053825d04b60d4c0798b4d065221ec5ac83210d56366c4ee82cb0f2e1f843d3835720aa2d5c3a4875f16b62d44275933893bb0a1c142825b0466090459c487b86521cac3ac87430ea62d445ad8b57054a0d5c3d2847d8fba13ac99340f386a615ac697872b05322cc419483570f521e943d387890f9a1e6c3ce91eb21be34bc39580a7050e0a1413d828904ba096c1908d9b07aa11f44ee940b28a221ec5258d7901e64e4a23ec5bf08fa1aac5b890d1023a28d223ec87b14962ea49c9875f08fa2e625b8c6650132068c1134b3186a615ac0538287050a09ec144825d04b62ca451d8b3116d60c845bf8d9b13ba0f545b84b7f86a609742b58b3116d60a6469785bf0e56142c5b18b7f0e922db42759339219e48ea5bfc50b04ba096c190872b0ca60a145b4876911be1ca40d18849079208b25b8c47f08052cc614c872b0e861d4c5b84a3d814e36d45988db30b5a28f42e14b7196da2da4683923a96df097412d8b6f05ca515a5b7c25d04b628e41718a3a947b28f41ce835304ba096c3638b7f04260c84948813b15f736ac8a68d42947b029c598862f073a2bec51e85970ec22dba51ec56b147a084c39586470cb2097412d8361169e2d745bb91eb0f961e74a05847b085a2dc269ad4e3049928f610983611ad6084c395825d04b62cac5a78b5d16f22ddc379831b0e8647ac6d58a3d16f61f2408e86ad066a412a57dc39d1a6a2bec6b5c7610ea62de257dc39d1662029c3178d3505c215ac329864704ba096c418905916f21c142508b7090631cac12e825b0e9e1d6c3b18bad16d62d645d48b9905d247ac52587c902da1f744188afa9a6b34743b0876304ba096c69a8b4d16a22d5c1768a3908aa05fc4e14d3585d60bd45b18b69147605fc22a89c49a3b097412d8b4f05d62d72598c0a71b6a0e743128daf1662361a5cec25d04b644745bfc25d04b60b9c1788b4c9663029c312864d0c8e0a1c142827b046609045928b430baa2d042b686a3168d0e760538287050a09ec31885bf1a5e36d46db82411b0e08cc9808b251b02087c1b28b7f0425029e053861d0b7e34bc5ce8d35010a36046b580a52372359a053cd35173a0e74143827b166236cc6b58dbb0c46083c6b681fb1b4e34746c18db3014e46e46b84d1d9b8e0a1c142827b04be096c01781cb25f6363410e823f1ae208c41b28e1f16ff0d5459e4b319a6a2e741ce9525166234746d780a51b152cc6a928d35073a2e7413d8287041e2cc4017939e966309ec143820f1a22191c32b853d16fe01dc1c9851f06ce2cc404390e325f600cc8bb92951a2d2dfe28f8b7eaa4b02c45ce4d6d850e0db413d86470d3e083c32b82870aca191c209853b170134d60568b9d9a6a2e7403f8d431ab348cc6944d358c3a0e746ac8d6d202201fc69a5523850e0a1413d82890a3e347a6b6c51f00fe354a652c13f09512e765ce861d190316fc5cfcd2f2a39) (q (ReplayFast.packedGroup 6 0x279c4e587f709be0cdc4c687bf099a1e6406a89e284f327145b1845516d1021e1a1874f061642a40c1909d031205dc86b8723137617c439284af06ca0a5c140818f20721a2405383530f72094c04385d90baa14dc4b6898d099a09e229bc72521ae1c8c4dd85d90baa17c43dc84af0cfa17c413c95190a6d09e60ed87830666095c34189d7140e033c13c877d029603c45638451159d14de8d990c6810f0d4c3a78343061640e48548183031e06241b282970e461c9484e817721ae17c43dc825313761a24053822b044e02c404391050c6a4b442978a13131a009c4b685371755284e0d181db0666095c34184af0d121334a8787830cba14dc4eb8a07019e1dcc3c28099018a2a42503ca15134a281c5098a118e720bd471149d793ae275619982570d06033c13c877d029603c453d845114f91e0e0ed868309be1efc96a80cf01a603543c189d49377022c2ed822a8f07137c3df8783034a1f0c92a47b98f722be457b8455135d1ee63dc8a11137626fc0628a2e937726ec51380c5137126ee4dd8a29211228c458994f293770ba4711873908aa26ec84489c094232c1c5808b03143e4224a7f8b088f73137c3dc8787142226cc58384551601284633381a501320ba45138a2f08aa26424e3c7230bf61c9492784af293631dc4e38b21137a115458c49c794222e545d18455138d28464ec8d6b19f628446188c8315b535ae6b58a1795ca031450b4d6b8ae6304450489a705d203c47118f4b09ee18841094c11982211545684c11a07e076422a8c2c93b3304462e8a8113b2320e0ec903e98ef27a4641845518ed0c2e156830b06c9359634581ed0529358e207858f071d358630681ed0c2531ae6468cd705ce31aa6adc5170aca0dac0144d59a11e3ae26a6c5b50c3218326a3c6290bd101ce0398d469a73189436e85e49a6f147ca294c0b85d62932604cc09181534d62da83c707ee33844b68efd204934ce5db90249a4726243e34d21843e179a68fc51f0b8d34766768cef0e76326a688c50b2651328677a86251941341e0c784a899ef062c0364cf586c2453a650d28b2421316e30c92309847148c2ba4c1fa6ce12a21bec68d0d160df260ec62707ca0e1c9154c1799ea33dc39d8ca0981b17342ee83c0981330245ee872d17b5302639a87311811302e6068bdf0e76302a5dbc469077a0ec42964bad88ea4b7a5d5c2ad056a07425d4c6dd0dd225b25cec6e50dee25b25cbc4610d92364a5bfc0b908c6497a5bdc6b522052de6145827d041d2dde2f586c709092dce1e4808e96e3077c2f987c496df0ccc868814b0efa1e825b6c5b5078a187460d4b6ba4d612025aec46112e12d6e239810e96b3012c1c5806c96af1084266847896a31aac1664b4f87ce10341e04b4b8cb603049f64b49887a0e125a3c3e708de0f025a1c42125bd2d061e2901e967b00d48bb4b3b8d222e9259cc0550abe0e0259bc61d0c252cc611992f4949716bc8744a3d8242118c24149f387324ad24eec6e50cb5270e1f9861b225125c6038940490f70954196900f0f45127624e89f290cb1d049174863854a3342418c2b90d3d1f6e1a191388f471994178809885670acc8cf46d588e2135a356c319210518be3a3830f06c91856337919281ff03fc16b40e181c24a222fac41b240914f6a2c90a50bd511f6007810e87ab0f941c48416873b0f5c1ea8e6086af12642144335a29a36aa015cd4300563672064c0b90191097e02883f126bd08b61fa84ff02ba38aa079c3f100a24ad42c18384815f15bca6540a781e602ac1438285014e091c079864704f60a241ce83570ad6517411680af0c2a3712057c0f3073a0d5c12f92ef066a02bc8ee946a815f03cc057825e845b029c116835704be51749d58287050a091c23e817f0a3640446c7447d8b7e15ac32b86470a7a36140fb852116810cd6079839d04be4bbc1ab822d050e0a1405382471aca51740538d750a922d0c5db81f71ac205fc2ea85f51ae1097e1ce83570ad608b41438285014e091c07986530c8e09ec12f847d1ae2343431481fb0e461a7c6bb945d16960cd45a3840f0e662cfa23ec25f073a0d5c2b58287050a029c12380f30c8e09ec144862f006a40746e286290d3e517423e462f84be0e741ab856b050e0a14053824701e6191c13d8d231a4208d430ac6290d3e11f6209833484bf0d5c2b580a708fa51b412f8d232a46475212fc035203a097a23ec3570ad6029c2df822d050e0a1412386570c8e11f429d8d3688fb029c23e86150a42361494b901c8c2b029c2df856b0c8e195c29e8d1128ba2d0223ed3ab1ae90e7611680a70c9a15e41ce8d7528da34dc6b193011ac10e7607980a7050e195c2b4864d0c4e151c1ce802b08fa370ca3383e325ea363223ec0a708fa097a1cec0f3014e19343138547073a348c690847d846a0f8c8fa439d814e03cc116915f04be19343158dc9050a189c144828704f6371432987230af2160412e8d3728aa36142938c5b16ca482c20a861486af03cc0538287050a09ec1448357073a18ac23e439d81e6104c14280a706ae0a1c13d8289073a11f66de8d6f22be347a1cec47d01e6189c14280a7050e091ca2e839d1a4634849038d12873b457c1288353050a194c0538723073a372223ec0a708fa0d4ca2e825088fb35dc05380f3050a194c3918287048e51741cec415182d) (ReplayFast.packedGroup 6 0xc4c06981770c760d740c781890eea20b44d18a2714fa14dc14e867f15791e0e19b87818f0a4d4a33fca6b105a51ec56a867f0efa1c8c66585f10bf6176c56881df138e1efc556924d212a2b3a3bec6510c8210ba3bac18f06861d3c185877d0eea031462a477d81a61df407883430e9e0c2c04382e105f60c4418981770c7604440c78189141a1aac5a887a10eee1ed403f808b025a1e043c147b590021d3c1a1898d19964f1c35d84af07822dbc26980d514051e0e04585db1ce11dd63a783430616021c170831301a6063c3be8775019e03c40628c590d562dbc25790372a211e063648e728eeb03c423d807f018a04b462c87750f362d423bec3430e9e0c2c0bb818f031226e40628b008a6f0d0c3a7830b010e0b8417d83110626034c0bb863b29361aec29b463b831e0d0c3a781890c764f1c39186410d4e5454257882910a21ff407888748c77006c08885f10bf6180c801863b0efa1fb4428951508aa19b442c477d8efa20dc3f4881d103220a434181df053a54544e3866d0cee1efc41f924d10651df61d384a901e21df440787f108fe3b8c1188f428efb0314462951508aa19b4468463b9006231c062882e8c5b07645224297902620740d2883284f3199c0d2878081a705dc043831105f60d0c3a7830b01a609e414b862d188914de3a78603278e2d3c31885db2392090a19bc6830a6d0a5e13c83430e9e021c17d830b052e19b461e808706220bec0628a8c852f1d3c15c86a084f3021c17d818901a627ac35289de81a70d0c3a78189010e0c4c18882fb05c20c2c069949b0e4617c42fd818f066e27444cc89ed139627a44f2829f0e72077c4ef8783138a09e42b88296866f0b8415583370f061df219bc67f0f6a2d3457e8a75188e303c6208c3f019e197c0ec83370ae209e439c863b0f7347dc34a47b58cfe09540628a99152628845478a3b14c6275c2b887392a2e1f248f5453783be545a14bc63923d61ef42a540d3810e0bec1a1874f0616034c14f82ab13a1034e0c780d284f3115413c89e881a7021c17d82970e9e034c29b8c690f0701a42cd92ad043e424a29bc6410ca2115421789e0852f237422a87f481a7021c189831105f60d0c3a7830b01a61ee435d86bd0c9e0a5c22a89e90fee27b42fd923710a61ce423f8b4f03da07bc31893d513964d247ce40d38d4e021c189831105f60b841a1874f0616034c13c829788aa266213cc455138a27444f685710cc61ce423f93310d29034e043831105f60d0c3a7830b0f71021e1a1874f06160d9481c90a90306063c0c4817704fe0a5c86b80870d6609e406987b50a6e1e0c3dccc3f151e03144f247838d061e0c53a8a99133228ec12a86630e72076c2b886950f92545ca6f8a628f0711543c189d08f6b31144f5862d818a2a5a069c279010e1acc35d86bd06861d3c18590a9030642740c4817721ae0d9414b818f2072034c3da93c70c0226ec1e084a912b218b47ec47b58d7a044435986bb0d4e12bc38e87b527fa02c45a790a7107d1ed634181110c6218cc2df85d50bb615ac25487b9149228bc56f8a851356076c0d285110cce271c3da852a8f73201c3dc8b1b18f6282c43ac0cf16dd201e17682e918c11ee64ec80f1160e1e4e06289be81a709e41a1874f21520c2c84e836504fe021c35e86bb0d661a9c3288183031205dc140818f20721e4c9e380d3081a1ee2069c4af21ae044440384d307ea091c43a89b513c6388c06989b90e722702069c0f116de3d3476e80d32039278e17682e913b52766711821309ea3d224dac9a1089e268a43ac87508aa26d24ebc1db03be28da4e3c0cf25a926d62298ac490eb21d481f845508a62c5a43ac1db03be115459f480789b20f041b391108f271acc35d86bd0c82194430089bb0e3a0f04a8a929e8c5b1874058822a84f30d0c3a790a9061642741b2827f010e193c35e86bb10a606240c7903904f218044dd862d078109e61a1874f061640e48548183031e06240bb8365213a435c13f80870c9e1af435d885318ee1e4c35993c7095e16942ed88070c5a0f041fa8247136a09e443a8e2319d6084a4dacb0513b22d4a43ac2791c4621d45048739143121d622a8b19172a30b46418ad0900f2d3c316c97312a2115440345a58c6218b420985a490a717ec91b856906ce0fb41e08b4f0f73176c318479386861d3c0c490d706ca09fc0c790390f2631dc2fd8579230d1e4e2ea80870d661aec35e83430e9e0c2c8548183213a06240bb90d706ca09fc0c790390f264f1c3168631095e15e40558b4f048e25cc42988751822201a3c9c1110bf626ec4c684a9106e25cc4bb82ed0f71021e1a1874f061642a40c1818902ee435c0c7903906a61c94a4d8723095e493c2fd89bb010e31dc4e385d5211221241298793142e31723c9c7930f720bb41758a808f73388c70f86c90e723d2458c80f115a11e4e5738b23186a320c50c427985d20bac573408786861d3c18590a9030642740c4817721ae526c39189bb0e4a0d9414b818f2072021c13c85d5211242546368c3b0efa27944cc8783942227b23bec45518d114de5878b0d08aa26d213cc2790a6e2bf451080c5136914de0ed86830be214dc63f8c4513d6305426f8255019e1df229bc537187e11544e8453783b61a0c2f882550a6e033c22a8c751826137c3bec3370f2514de0ed86830be2))))) (q (q (q (ReplayFast.packedGroup 6 0xccc2b5825705962b9c568845529722b943cf85990c5a1e42165c0cf0666095c0ef89c70efe1efc3cb854b0c720b2a068c257144a26445158a1f143a28c434280d1053a077c198938920cd025e04b8537023a3e4229bc11d24c63c5a04bc0f11b2e14dc1eb8097023a3e2a29bc11d1e15134e8b08384881b10346cb8df91dbe516c79f440d9e9e3b848c28f4088170d0c3a7806b0d7a1c8c3ed84cd031e06242098621019904b682089aa819b41044f8408b944e2894228899080d701ac848853680d71d3c043834306160b8417d83110626034c0bb863b011601ac1ae8189019a0cdc05a840d0816134c9fe812d0fd5134e7828cca866f1d3c1a18689014e1ed430092f28117088c058808b0c6104b603580d301e2033433f83430e9e0c2c04382e105f60c4418981770c7604441ae818f0312052c23f8337025a134c35383cd019e51ec50044d38d12029c39287230bf218043da84d9016a476c98a8b4e825b1d3c0bb808706220bec088867f00d6034c078814b08fe0d0c0c48313061604b450d80c518c104b633f806b02ee021c18882fb0222034c078814b08fe03341ae818f06861d3c0c4831305c20c2c34480a708aa276c269812d0c821c8c30086210f6a02d2269c0f11ec50cde274821b80fe39ca066c06b0cfe0d0c3a7830b010e0b8417d83110626034c0bb863b0222063c0c480b3015a033496c86350bf6176c254898d20824354078814b08fe0cdc4ba88bb03be086a19bc4e909ce3d7a10dc0f1029611fc4c2903f1019052e03f8e6a819b02b41a1808706ba02cc035867f0e9e0c2c17082fb06220c4c06981770c76063c0c480cd02961a84170812d066e086c0628a1a843703c423f8b5104361e8219bc2e10f2604b62b5829f0cc6115409689c108fe1ce467f932f0d2904b62b584550d12029c078812d16a20b3450086a70e4a1c8c30086190fda3f3426c412d8f3e1e843e6877723d601fc279812c82970d0c3a7830b05c20c4c1ae80cd0295086e3bb81f180fe04b20a5c31106ba0c4c1a1874f06161a840a585cb0bb6186425493c70e4640dc3e384d30782233c22a87f282971a2405380490c6218043f6814b052a07c4114414b82961c747ec877d0435052e3448725283a196a066c56b0d12191432e86410e4a1c8c25785f10bf6180430c924709b24e0c88880cd02960cdc35d84551366153c4ed46bb98c2153c5834337814e4d342cb92728297031435d878106620cdc0ef829f05361e0c07883cd029618e4a7a877a8f0726fc9a689ae8f0326c42a789ce8da71aac5b746bb943226f42a7c6ab079b03c45b743378662095c34181df0ee61e02035c67f06861d3c185808705c20bec188831301a605dc31d835d031e095c0c48689014e0d4c35d85fb0c0617e4300808b00d6191432e86410e4a13642a787b5066e1f9c4d68995134e2d3c4c683310d06077c05a85db293215ac1e692471356444414f8739019a1ee219bc0a70d12180c30087b50cba022c2fc85fb04ae0a743de8337016a18745a7881710221e0c41a43378bf2180c2fd8257016652642df85db131a210440b8811106a1aac19b87d50db213cc36947bd853a180c2fd85f10ad60f3422a8ae514e228bc34181df138e1efc3e28ac10cee2b7a3dad1bf01410f363108619011619b42538827079a26322a7c5f90c0617ec2f88a1f132e298440d8a8103be2d3c4c686830bb652642b582a7138e11543df8a850f8a163453f42a785560a9c542934d147101ae1a1874f0616021c17082fb06220c4c06981770c761aec04586030bf617c433f818f03121ed4a8886a700d61fa44c6840d0c6a15ac2a78a1f132e298454087bd05560a9c54290d314711ef634181df138e1efc3e28a7f08aa520c542454f8e9e18d42fd8189010e0c442a789a708aa2b942cb8ab08a9f021c18883130f7a1d3c31a95110ca2180c2f8817701a6062417090ed0a9d1fc63418257135a26544c889ab29720cc40ef829f2711153e2b582570fe226544c8833103be153c14f829b1356434c4c9454f8d0602643c287b70ee6153c06680d506da11344d047f18ad60a7404c87850f6e11543f881df066e1f14517948314511fc6538859714c91fa60bb80d304ae0d0c3a78189010e0c4c18882e106160d4c3f3881b102e204441a8229053a1ef40d18337238101ae2fd874f0b7e17542ed8619131a20c440d8841106a20f4850806b0ada477a3dac3430e9e0c2c04382e105f60c4418980d302ee18ec35d808b0c0217e430185fb031e1a24053871d09b21ed420d865b0fd217542ed9485003e26323f4c7e90451022e03b808b13191fa629793b929324ff4a4e47b582ee063c35d85f90c0617ec33f83430e9e0c2c04382e105f60c4418980d30c76129c3da87e90c42209c4c6808b07991fb629782288fd352644138b4e8f6b129c2fd874f0baa176c30c898d106201ac41a893d107a42842b68fec8d770d0c3a7830b010e0b8417d83110626034c0bb863b03124f1c39186510c821aec3da87e7169e18c49a48429133d1ef633386650cc62b84a418aee8f6b0d0c3a787230d7619049e3867f0616021c17082fb06220c4c06981770c760d743da877d104d1ed65a786310bb60f04269877588aa11443508aca846f033c19882570f361de419b82cb029a2b2411b86852a2d19fe1a1874f0616021c17082fb0622) (ReplayFast.packedGroup 6 0x19c42e88308866f0c1c35986890392070429885350b9a17742ef86710ba21c94142830986124b7a183c6b3005e004c00685310b9a177433885bf09920cdc1f9871f0e2e53545cf8306866f17342ee8013001a1acc344802d038200bc00585310a6a19c42e8840b081a50dc19b8245050a4c6496f8b47016910363a090b504fa0912205c6890026003432688e72a1e0f0219bc71b0e8e1bbc37885cd0bba004c00684c90d6600bc29a85d106664fa40e4802f001e177c5de814308e6055437c43339f66453475143098d661a24017800f03460c248d790a524461ca48c4872b0de21bbc3a393ed0552050c853943708190c26016802f002600341848333066e1cac37886ef0e8e1d042058607078211d426fc143098f429c559440b834650dc205860508ea050c7ac90a7081b2ad45de88df14f1102e30883cd87ee02d219bc6b300160c1c1a78bc701690cce009800d07d253541e0874522720cb6145856521590c26006800b07de0dfc21091b2860f48bc009800d0d121c8ca879226860317440fd81c10b9a177c90f842b171d0b2e02c827b050e0214107807f1aa607ec59942c98d1a1adc5a142b18a8a461c0e842a985161c642b1426f87c2458a131c6b30cd21d0437f4257939211545fa4237917a1cec45c420980f6011c9d141d788e60fd4a4941498cee417207fc6370ee20262067c0ff019e04b466d8c93029233740eb8c5319b21cec32f8ab9054a082434a825713ee114c65a8cbd098e2c5443187a50f362d4463883011c4608dc140850522fd08de11b91f31999095e15882cb046f21cc2b68b8919a6079c15442098e760a943e9908119a22c54104873b054a1f4c8408cd104ae2c520ebccdb1926052466e873b0cbe2ae4067812d054a075c34a87d3018a42044fb8cd102ea2c520ebc12d1572075c11b8b1484af114c1648cb4846f0314104c17513ed075e2b58cdb019e2ae40a48cdd19b2098c649873b0cbe0a9443187a90f1202640d180c513ee075c66682090ada2e2466982bb260d075e2b585d50a7d052666c812d0eb2176465a84992669033e0968c9319b603fc55c80cf19ba0b946388309184a0bbc62982a704922e2207fc185025903be04f823e819f0b8439d82f305e20b9c55c8c5318e206044fb80cf053e2e22067c2e1019e333433c81c504ed033e17088730f921de40eb827f04fa092461280ff162a413c19680cf01de0524048823e83af075c1708345158504b6649823718a60c1c5f7825705c204b466e82f305ce2ae4638890904de19045c48249239e3092096ccc7054e2ae45c482e50259095e5f7823718a60c1c12b831722ca32d212bcbef19b608dc62982570f961e746498cc50e7e33743b4865f1c460c0418a8c71157211fc44c40ff861203fc66e82f315710c1e8778cc484af331412b8c93198a1cfc1998b89060e2fba199c44f066632f211bc23719690cce0329060846f336c6498cc508aa27dc39f8337089e32f48f582370cc60a941e687870f4e0cca1e6c56b125202640d181f717120aec9838fce8667324c22a89f7046e1cfc1528332866f336c6498cc508aa27dc11b873f054a1f4c840833399a205c458a423785de0bc455c823719b90cc6250904c846f32d422784a10ce608da183c873059732d466681c5196d0b262638cbc854f0c5c36b40ff860e03fa14fc1b725c5095e22a89f6846f10b420d8cbc8413314c0d28cdb0ae61b6c66e820911be1cac39f8cc519b2034c1248cd3184a17fc5f785d9082a18c2104c6db19ba0b8c6388bef0612075e1248c24825b09246388309184903d6335948281a70a8428881db034a199c04c87850f161edc3d984df0a9a14ac12483db2009034623384a8812f060c0bb8a3281170d0c043835d00d61d3c3ed84cd02ee12bc188831307522124239818f01a60624170830b0816025c056808b01a203d44dc89c108fe052c08c8739137e51ec4db40f581e2052c07a8a0308fe281207ac0f1029603541e686ab141a01fc2798e7281a30314068807f01ea03c40a58e7309ea39a207ac45115fd03465808c5901e2033c369408b8e9e01ac35e949b0fb613340c78189010e0c440eb83430e9e01ac35e87230bf61f6c266818f0312021c188808b15a2269c2288ac88117034c198808706221d3c03587db099a0d0c35e87230bf6152c1ae818f02ee095c0c4831305c2077c04580d1135a268406a812d0efe1e5c9a080f5018d04b61a1874f0312021c188830b132e0a7c153812c81a303445628abd08a651ec56a40d188a211543ba8abb0cda2b2a04bc40b014e1a241a1808706ba01ac1d8874f0fb6133435e87230bf6134c2f8817729360cdc257831106260ea442484730776063c069818905c20c2c1a980b504460874a4c840d012e034404582c9058e152c0eb820915022b9c56889a7053a199411b84550f0a2b9404c858d0b322b6c0d28a44841315ac12b81df0412265c4d080d5054e1e643df87c5134a42544ce42a7853e0a6c4d58599132508260ef8209054e2752104c0cf03be095c14e87910ef608c40a641d794d626542288a6881a3152c12b80d106660b2c530899514e629b414e80cf29721e7c3c881d70412275a165c0d10a9615ac16589ad132e269c4d094b903be03543cf87f10f7616343e289a4859715ac29b8a81054e0b2a2a5c6830d0a2b2229bc29d019e)) (q (ReplayFast.packedGroup 6 0x5548ae8eca8a5714d475180f91d8604a429c8531060e39bc6ab82cb06120d2475c84091daa3a4c16182d921ae0a2c1a292491da616d430d86130c1e0fbc83b43499d26355c6a9816b0df24fb41a283490586102c9248ed2881716d41f48b36860f0c1c8a5440989ea50921a3c12908c250b424184871daa139c36390871d7103e629a8d571aa614c429c8efd01f204cc1848337878e1944371917086130b2c1a340fd9ffe3ab207cc0f90dc6194429a8ea31cde0c1c08d8d570a6214e46a98efd078e45242328ecb09fe51a207cc5351d4639bc183811b0a6214e474982dd01f214d40558e5d046203f207ccd531aae02e477e8eb9229203e41cd8465028a3b2c27f83371cba0c2482e90dc866f3ae4184905d09b20fb4756838f007e484c6344309a41e31cc27b8ed4860f0b147494301a162494a165c26101824b7a164c27f04e64b820a7c14f27150aa62238fa72221070619b818305520cdc3ab830906021bc416581c1005e1744164868b1a9634ec0948ae285930aa419b87570ba2177c2e685350596102c183800d0026177431d840907820b2420886dd25be1074288c1890f8d0cde2e885df0b9a14d4165840b060e003400985dd0c7610241e082c908be104415486dd0de2072401793ef25be181432e841d0286415c19b4309a29a01bc2e885df0a6a0b2c18382a90dba1bc4017800f024a366431c92de86030aa437882cb0a6a0c0418492a91f650c268a6830185521b7437882cb005e004c00685350b9a17743638d531d86355c75192df0252121c2308ecb168e18ea154c2cb005e14d436382a900fe354c7618d571daa19fc76586050c750aa603f863b0c9a0b2c0178013001a14d42e685dd0bbe174418382a907ce18141e08e8f1a9611cc0a291751a610aa633882cb05521adc380852b05520ec4009800d0b9a17742ef85d10602469a154c6670c76102c16582a9005a00bc009800d0a6a17342ee85d10d8e0f041848ba10a224bac35383010a951a9e7608ec71a023aa22a5d11b0a950c06333802d005e1b1c094867f1bb60c0470d467f88c2364a333c63b059600bc363807f1aba357c76486051da2198e23084e509011816009800d0b9a1774302465d8d6e2eb2326c40b005a14d41cc8411081518ee205802d0a6a0e6231cc117214e11d474e463787d218b66b090770c1918165a383e70d6a4b7a2fcc4610901158e23084868a9f45347ed454d8d161a1ca1b454b9d563b3c8ee8e5a891b1d5c418440b859617441bc43eb88de4b7a1c1c47125bd0de62158cae859717440e082cb08160de4a1b868b0a6219c401785dd0a6a12341f58c811dfa00342e680130782239c2a7838287d7105c1f283e925d50e0e2e881c10596102c1bc94370d161234016802f001a14c429a85cd0bba19c46408efd070644ac2b143838a9a15921bcc3eb059600b401785dd0ba20de4a6180b486f30e0c345848d059600bc009800d0a6217342ee86710ba20de41e0841719023bf21bcc54b0706102c24682cb005a14d41bc83ef0ac7461c2a6d3df13e1152e1c183eb055200b401785310a6a17342e8856525d635841f480b48707102c24686ef0df60aa429a85df0ba20e0c016802f07fe01bc29b93f887ff377476589311d590e0e24683eb05961b8c377802d005e002c29a85dd07020e0c1d883e50d1a320496f841b094a045c2a5806f1cba3b2c76a84ed07fd152e78d89151c65123637785350b9a17742e88c1b0ba214d429881c10dde0b2c009800d0b9a12742a5854d0a12126424686e3286e1a2c017800f0a6214d42a7842719024b7a2a7c37924a2112a2a6c8e7123250da2a5c4ff07d60b2c37d802d005e14d42a590570a9a05e403f8e5d1d9639bc5858e928a9b386c7a58f03225e38722a5c00f093e123437d8e9c87d70b2c009800d0b9a17742e8854b21320fac24e454b8dde14d448c82cb005a070401785d10a960f3c1fb83f507e24baca1b807f1d5a3b2c21c854c8a971bbc29a891905961b8c0e0802f0026003429885cd0bba19c42e883c1190234d477e868b286e152a2a6cead24b237722a5cdb11b824dd46df42cb8ba219c42ef85dd0b9a14d4006802d0596002c298915707620b2477e868b26a114de6018c070e662fe2288c3eb07e20e4a205c6ef0a6a17342ee85d118350cce1aa8bd885971bbc37d825d04f60a1419982cb06ca34546928d131a1e0d545e4433388da455a154c5350bbe174415483330dde0c1a199c2850d66004c0068725048a51cc183c02d005e0b2c684914d1a350aa618386b30d12072401681c1005e004c00685310a6a17342ee85df0ce2174496f833305520c2422f82c908ea107420591390fb63bf43c7827d0e0242d4288831c8a5700b401785351bb20c047614511830a10360be87c688171bc4377874702863d6419bcbbd1c36429c0378e9f1cca2ddc8ba84b317e10c261e0912b07d20e4a154c6b30d1200bc007840d214a488c39491890de21bbc3a393ed0552050c8538bbd15c60c2475143338d12543c5a3950d07810c2637786f10d661a24017800f244646249f690a700dd0c1e359868903920704017800f0a6214d42ef86710ba20c1c19b86f10dde1d143a387410612463c9119189050a0aa49f6943702862ef41994309866e1d1401785dd0b7e49b45cf85dd060e1acc34481c9038214c429a85cd0bbe) (q (ReplayFast.packedGroup 6 0x40ec469896f004e004c43e81d1015d0a662c0877482eb15bc0ed82e304f10356063873d02ea0a6406a84310f061fcca4d864121a6126a218c175053210c4407893881ab05d414c80c701aa199421886850c0a1ee44944685a54624341d781df0f72161c4a14665818e1cf4332449b8d0a126a06ac1750532031c39e80d50ccb1e0c3f9934d0d76126e332894f034b126c0d246bb818e1fcc342c5971225199628d8871004e004c83c877503a2231c057895088630da433684310f4e10a206ac1750cca03520d2d0b10b1a1aea06ac299018e181445a88550eae251c34280d5034a259c858824910ed069648f903b10ee465c15081d9119a069443d466582ea0a643dc81851049126e2ea87d288630da424d87a886570dac1b3891b216e21aa14cc0c70e7620fc3f480c684ab092433f41df86ce10441c7417582ea465c063873b03be24ec1b4867b0861077e08b83b7074e0da43f6417585e6045c063873b06a60edc1d3836b06d20d9c406847b095212ac3fa863b0efe234412a82990cca03143bc9271129210bc34286410cee526c4b582370656092433f90b70cce077c0ba87730f321e143ea87bf0db6149c29186d90f8a1aac2f891e111c905d606a817510b12036063873d101a10ac49c892f101f1ee4486480d8e7610ac49d4807918a03143fe48018f06242c483872f11ed1eee3dd88fe8fef09eca0647f5876e0e9c1b487a509551fce4bf873d12a91ef63de8aec8fe30da4217477f8efe1cec39a898e8fdb1f5c25547eb8ce60da421447e9830a1dea3e9c36b0cd6163429d47cb92aa1cfc4bd47bd8f7a258439a89588f7b1cfc39b898a8f77260c39b89548f730d9c2cb840f071d1ece2ce81d08eaf0da41b387568a8719e42a147a98cda10a23d3c0c7076e0e9c1b4884309561cec41f87a58cda10ba3d1c73312f51e7e1db866d2a2912f601380130ce212f23cdc33f28351e5e0c4806c8f2b0cfc11f4789874e004c3c4477586d60d9c3ba47938ce610ba3c8c18f0f171e2c3c889610e5a25723c8c7330e72263a3c5c98713161cbc4ac47898306023a3c3c36b06ce17fc7fd47838f06263c39b895c8f071cf439889608ef71dec4c3873f12b91e0601380130a6a07421abc67306ad1dfe4c58731130d1df60c283268ef71cec39e89588ef3202c39d87f88eeb17ec2b0477184fe410a3abc4c508891c5634486b312d91b6e14c87a28daf201485446d386ce01a41c94237846e229a33fc67f10f91aee1b580270026494c33585408d4f245c2b689228ccf199c4bb467f90ce1cec43c466792e61cec47d465d91de248c39d89268c9b260c4bd873511fd18ee4bf897b0e7623fa31bc95512fe1ce44bd460593061cc44bf45cd8e3a4b7a2a5c9230a57113c48744bf8ff6115449144bd8cea074213bc67b04ed12260fb8e08881322341718884868f1a2c14782930d1243c2063c489014a0d9c0638409068e3c52244c07f06ce031c75f8d971d65102691980c706ce3efc8c28f9a868f365c790433786ce0e3a063c0b306ce031c4868395066e0c242cb8938866f031c208890c860f046c5bf40c78162031c3ca8306818f0c1c0598de3022e10ac0998e730172039c0634309925e24ec1b4836708aa113c3fe92b312550c1e1db8369085610bc33993fc858f208446c82ed120d0a761fa807908e253720e1c1b1038600a20cbc04b2841058e734811d1d690536544813985c60bc454c40fd949a50ec52840f9851209ec07640cb80f611b48b440bb88c60474a59403d8a6a14e42988d531aae03e407e92df007a3b2c05d8ec308c210ac7d684e5022e047473782cb08ea043c213814502a210d425e8e5c817714d401e8ecb0a6203e410f83c7254e032c76992310c3a02ea065c0f90a6214d49538d570a72354c77e83c7194a142c76a850926ea3ae205dd2811d7100f629a803d1cde03e46ab85390a6203f41658ea4813310ac213403d807a0b0c07c853522964d24761403d895e03e417085351aaa35440d18e9300ea04e473780b926923b0c8a5917508c604741638487018e032c05d829d0cca02643c287790ee6053401e8197001104e629a8e931aae354c29c853101f203f496f846f12da0b2c08993ed027205140b18ec31cba0c1c7699015078a3562183ce5d0472504a07ec21f0b721b94749830701fa3b0c1848ecb08e21b1438a8ed5066e39bc0988155249d0cde2798ed6861316e48e88ed306121b141d48477251a39bc76a84e91dad0c2623087090d7a1c4c76a84e91dae120c737811726ee044472e814507c212fa07ecd571aa63bf407e430785861b0c1698e6f22963b0c07ec13f066d03e629a8d571aa614e475180f91d8604a41838e6f00f60c2432885b908ee102486b8e9301fa3b2c23091d1068e120c76985e10baa139c89a86371d7103f60aa80fd09c6141424486cd1da903f60eb84db29fa397421a8fa701f9102629a8ea301f23b0c1838e6f061211dc2dc807b0252355c6a985310a7214ac765815527da00942a586c50e2a3b542048eb9078a0f9c1e0454b8d8e303436e848907ce3b5427a8eb88a5714d47498ea301f23b0c1838e6f061211dc2dc812923a250b41a38ed31daa177c1a4c7130d890c2629a8ea301f23b0c1838e6f1aae354c96f84750a6a355c75180f91d860c1c73782cb0252354c298853906120d2475c852b27da) (ReplayFast.packedGroup 6 0xda41b386e10de60e4403394890ffa24ec22a892e897b0a5c35983b7074e12f433482630e2a1bf418d87f6897b031c14b86890d660a940ba852b00ce01a425e831306361b6441d92a5100d12f635986ff097a089a14bc17506ce0a5c0348390852f05d41b382970d060a2413d90c706724c3ca4484990be514ae0ba84bf86ce0e4219cc36703b50a5e0ba836703b60a5c2ef8892852f0ce434486b3054a16fc1dc83a706d600841d78173097e34bc3f18296897f1a2435982a5067205cc2ec83b906d600841d784bf1f561bbc37d827b050a031c109836504ca0d5446044bf8d121acc1528173052f12fc4038296897f176434483b7004a0c6c0448185028605ac0c18711022a1b6412e8ba9018d0ce634486b3054a0cdc3c085bf0d8e0ee41d3836b00420ebc19c8ba9173a1f8c06384bf1efa084c09483551052060c47844bf86ce11fc6cb8f7688ff13d45b54429a82a39ea19ccd2f1b010cde19b8174865f176431a432b8a6a181218ac6a513050a6e36c876d018d09e614d8278854b0dac1b4877285430c5495b4175923e029c152817505420cac3a48685015d0cae0ba832b12250a86477891312520a84195c923097e244c1b3890d24e214aa150c737018e1d4c49382a105c20bc430a88c285431cdc0638753124e0cac3f29081121a48f415082a310d61fec2cc930c86574ce423f84af0962213c31d890e854b05d4152832b123e029c34a871486570a940ba89131252247c3ad80c70e664d1c49142a5924e006c152874f123d0a96493801b02ea244c06f854b0ec2247a0bac91f02ea21ac1958543124615c439587630eb21d34477892712521aa4152859108520ce419788a88ae305d443585431246029c063801b124e063c477873512521c54339890c8a871d7c9a6442980361cac32f836b06d21f843ce890d0cee10a4824847b0b7e1b42197c32f0d52006c395836906ce4ce42a1870c854b0cbc35482a500361cac347836906ce245c35386610f921edc3ee8b7126721c344548543895e17c42229265121e12e4427417582ea248c2a18571124e1d64063877b0e6a0924494923f115115c60ba8923122e0da41b3801b0e561d8c3a6887311de24a43e482490f6e1f7445493390f0e12bc48d844527924b4a2a1c77f124e006c32f872b0ec61d34477892904921aa419788a911221e1c2ea891b0a8615c4461886905e2477c9d287c9270a1f742d6870c8eff029c3ac8671018e1c5449487350ef7063c47747798ba2163c29d47778e2a1dd613d930e8ee7096c39ec6750cb51c46359866923051b6e06f87eb0cc91b663e588fe8d2b19cc33483088cc319842b686948d771a1c34487bc8d57429c41446a58f462552342c6690e290d5e1b483568d0719cc38a4543838a0dac2a1467f8d0e1a243b341d983b2251a337c23504663be2333c2810522083a332c7fd12561144497465d81be17ce32e85f3128211544a4465d9006202c22787fe81bf0edc1b483af06ce111488880df09b918ee1b4836701be11322f9c45308a2256219cc5f3067118de1b483671c5102be057801b120d035600d80d5131d18be1dd906484ab0a2412a413985de04e2302c5b91a7112d609f8d1089370d0c317448d8796259223fc72f096910c615f905e881f0fa4a6a434187861c42100c23b04010c4602a92fe85f719a424642cd87de2ce200dc6c700350b1e12d948085330fbc66f41998d06066212ac28127fd07c61d591e683bf13f486441db80ce0e420ecc453101105cea218860818b07640ed88b08037006c05780c5053223c200dc0c50036061c14c818d232e03c640388288037031406a83b706d20ebc1b3801b051a0a141a18341067a077c1ac896111d6217426e866f089a23544a582eb289d006e06282b906ca0b1c0f8825506160c4406280d50026006c46480b1011618d42cb892880370c44062879f004a0bec1db8113058e009c009801b059a03c43528a4281e311fc0a586a5100e05cc42880f111b50b3606a808b12c10b1e1db83a719490956062889306d21ea20f8c89f018a0ae41b283110f3e24e2062c0c7018a1ce406a80af04aa242c47b81f10f1e1314479845303161fe20f8c0c7018a1ce4057825511ee05e40578255018e031439c88f7030a02bc42688d90d56208416382cd01e21e843bb81f108f610ac4784255818e031439c818f0f1618dc0458896846f0cf415682f906c9031606a80af1206262c1a180c5055a0c2c1b28789061a20fc01283b705f2044c47283a7031e05dc4ac84a910b211fc11b40c5815e240c4688255101603140c1883e84ab02bc0c48902846f03c40a540d5815e031c38480d50f1608dc396818f120508de38480c701aa02bc3c8890683bf0ee41db828f067a544a06ac0d5053224e206ac0d50d4a05d614c890c81ab1c2405780c7100223fc3dc88ee815f031c1a980af0e121cc4400877f0c0a1ee449340af81aa263c06380af0ef60d4c32e863b081e0d9c0ba8603046e0e3c2cd825482eb03544c780c7015e1dec1a98987054a077c4b7865d0c76103c1b4836723c623a41c8838f127e01642c1859b0fae199c33f817511a5077e0638353015e197405780c70ef60d4c31d83671ac502be06a80c7015e06943f989270b26077a057c0d5015e25fa14cc3690f4902be06a80af0b2e249a057c0d5131e0a644bb9079124e)))) (q (q (ReplayFast.packedGroup 6 0x1ed214bc467243509e6365906284e30894910426386aa094a123c0130b6a0fdc03c83c71a663eaa122c64508f1089e0ce81d283df04a455541e98c1246320edc5b1046644020ecc9311bad069686b876c82eb0c5c138417383ce15fc83b40f180f611dc89a40df8842108c8d98cce81ab19dc7e640d38026478ca39878e818f1dc48a040c58b124332057c01303d207bc014408f8e820912013c01322723c143924025a4de41dca1b4021824e377200dc3610edd004e01280210026006c05780270d2e1fc2012c0251271009e0128013003602bc062876680430cdc01083b9076e0e9c0ba80b322ad009601380250b2e05d2013c027066d00961b3817508260e3c1b48367004a023c069844502ea031c3fe893b08a624aa069c0250611023e0128309030a004c00d80af0a0a023c1db8369075e0d9c26c92b30321023e31b81710be5009621581750026006c05780250a161da2012c4130026006c0578625052e0edc1d383690e9a12a408b806f085e19ec012801b027e04cc09e8f59054d0096012808f0b1e05d2047c025011e0cbc062c013003602bc0ba876f12f6031c3ab81d8811f0094009801b015e0cbc3b3402582ea0cdc0128013003602bc1dc83b7074e0da401083670822104c8ab876f00ce19ac351828122221992012c36926d1006e009818f00360edc1d38183095210aa00dc0c5004a004c49f808f0035031e2088338818b004c012874b003624fa047c751061101ae0f18610804b004c06a80250ec624e2012c17500260edc1d384a3011e004c25f80d5076e0094056806a811f004c1db83a7094603541db8025016201ae1b0818302ee043c355401380d6004c0ba84110ae201ac00981750822104c1b48367011e0a6c38a8289222203141c680f90be503161b48367051244441dc83b7074e00848ab80670be5023e035801302ea1044047874701be06242f9408f80d6004c0ba841108260edc1b483af06ce031c36c83150d66544404782790e29023e047806b002605d42098411018e1b643398183287d023e035801302ea10440d24013a68e19a43bb806b0026009e20981748027004c063806b03b61eea009c0270cd21a1c078806b07720e9c1b5801306d20ebc3aa87530dc2105c13d8285050e034c2f786a32742161c30680b10156091c1148880804f023c3aa83af0ea603c413183b701be135c01380c51c3625544c184b1128d0316295883b11fe0b9447140278cd201ac1d3808f0eaa0ebc3a984170bde089c1db80f104c6037c26b80d30a56009c15082b2804f03c436380270026074425e8173018a386c3318f72844f19a4078806b074e023c3aa83af0ea6105c069852b0d0e004c36f8227054a09ec351859d27420d5c25e8173018a35f21abc669074e023c3aa83b706d2150a197c59302e90a9e013801303a208ac0b980c51ced023e03580f104c6031c04781db00d503c603580f103b710440ba40f181e21acc0ed8775044d076e0ed80c701e21acc035817508261b64a8882a70d0624e2153c3b706d20ebc1b38279851205dc88884d883b71bbc0788741034b1fac18440f181e21b7437481a5044e09ec35180f10dba069434382a500d60e9c1d78629082e1bc41dc859d0b261e046a380b10449069603580f10c521bc4377829b0fd601ac0588183054e1aaa078c06b018e03c40ba8413062903c6063806b011f05d4209840880d71b1c1db83a7004e004c01083af02ea01ac0788429011e031c3de87bb0d7641442cb81a50a56029c83c832f03a205cc06286350b922e747b9847f0425023e078806b02ea12fc033808f0dde1b6a047c17500d603c41ab8429053612fc034808f002619a406993a1044e1b7c13c40d386d6164c29d408f81e201ac2148357053614ac0ba84bf00d2023c0ed80d3263a3fdc0b9849f1fee0312295c25d0d72089a24fc213010248cc775408f885203c41ab93ef03b605d41b5836906361bc43708285050e0204047823f00d222021abc17506ce0e440ba80f100ce1d4c1ab44298306076a204d3470f750f7e01f826f1c19076e078836903b61e4ca1f435780d61972198c283051e0d920edc17506ce076c078806b0db50a9e1db802526d6044c08786b902ee089c14d427980ce1b6a078c175076e00941b380f10cea0d5c198831704f206141398283054a1ae436f8113072202b4355427981e20cc418b9361018e03c40ba940906620a9c33a806b07720ebc13f827d055a193419782790bb2160c04090f10b490cc61ab8892852f166c369427986d61de2078c18502ea0ce4a6c80f0844f1a1c334896c818b1024444408f874e004ca4b813b011d01ae03580c5113d034e1b583de818b0cdc0ba80a70b2e1a0c184806b0d121acc1528175066e166c2c7817326ba029c1b58369018a1b9c0c284e3074e004c04784070851031691f806b0d121acc1528175066e166c2c787430b060a5c2b580130e06435c24f8b73292e2184442889b111201640c780c5081209e2035c297066e15ac34486b3054a05d401380130662166c2c1858f03a2089c1db806b0e121a2435982a5014e1a0c1708935118a23c449980d310dd12f618d92b68663152c14b852b0d660cc425e87410e8a0c222a5c52b097a1d043a2854b0ae319cc184454b8e8a0a5c35983b7074e0da43828543885e1292295c4bd0e821d14344817506d6) (ReplayFast.packedGroup 6 0x7dc2bb41a98352099441992470f0620ee9408e7e8f0748cc3c18e5c835320cc9239233035120de8708406906b44b47a7483381463f54051807f104920be7538829a29a3ed2412d2331ca920869408fd0903b41dc30748198502111a05dc0bb1ccd205e1e983d71e19204e162880c9023087c2da87490c361bc43168327063e1c4c9ab480f84623a32406c12325d1202e9aa87790e4a18b206ec0dd0529202602480bf00511aae1e381330d55201e1b0850e84cb186c3788cf4835339747278e5303ee09940d44803843e4d6a400c5e30fff0f048414571874a0ec474e85e483b318642da813308da07642b88e9c8feb179c910920c8cc7108423c436d8eae07661e3813308da1fd42f240a38cc6028c8da92c9027a0db2051c1d900fe365c2da80a3078e0ee403c87a883b301fc6cb81d91d6d1ff60918e688ff71c4c3b241d980fe365c0ec807f1b2e02a48a28e568f531e9c72b46638f52198a3fbc5510f6d1fc62ce90b922f91ea63d4807f1b2e1fc43fb87fb014a3bba3fdc7f100fe1ea43fb80a51b2e40646f547f79b2e395c6eb8d4303863f1c75c47f18f5201fc0568d971cae39ec6a181c30efd1ea61e3807f1b2e1fc426487a90fee46146cb89311c191fc62da83c700fe1fec3fe80770772365c3f887f79c6246e47bf47f18ff61fc43fb47fd9b2e39ec8dc8dd68ff701fc3d4c0ad0f511fe6111921e8fef365c6fd90191e791fd637a86e3281e3a723f9c9f508d210ba3f8c03f01051fb61d887db0c251fae8cd81c28fd30f1c295846b0b32186c29885391a691f96809827d245d1f760af87d88cc7365c33187e50fba3c5a3f2cd970cc602a49e18e2e8cc74534051454b8b3a152a051c0a30fca198c1b692c91b2e1fa480c91851c191fa601f83dd1b2e458c7b646639b2e198c6eb47e5815a1ea405147e189d23afa051c36d1b2e1f8475a8f1725923df405190191c5d1f866cb87e10fca1fa40528deb01923b823f4c7e50fc2365c6eb80c91cd11f863f08d970fca1fa41e584c9014a37ac4988f188fd3365c73d90191bad1f966cb80a9015a395a3f0c36d1b2e4b2472b80a92786375a3c3ce69028e3ada2a7d0d723fd0db66cb87e50fc2153c1b6914d0f510db61b6854f007e365c05691770f0d0db61b6838f044210ac5f047e58a9e1f7601f83dd0fb91f866cb854f007e0f743ea47dda2c63e423ead1631f291dde2798cbe8a9f1ddc6cb854f0eee365c3ea87d7a29a3c5a3eacd9701523f1c9f347d394a6060c5e947cb8a2e159437380dd293d1f2618d936c8f8b18440f187b68f7f533c1b347bd897e009a3ddc6b30e8a1c023dcc745245d1edea5686108f53365c3d3d1851d191e8e3bc91388ef7022452047778f461ddc058877a848b0f0412287008ef7365c0568deb00761dea3d2c52303f247f23d1c7771cba1e8c7e38dca8f47365c0598e568f27528c3c98e328eff1dfc75c47a187ee01e41e090830e02190c334879f217a0e54133479f83a2145c5cd479d80d22f4a3bbc0a50eed1e4ea5181f71c091e4683b809d0c211e2e0148789884a030a3c3ce0d1cda38123bbc0ab0eed0586264872502c22f1c00b810c8eef365c75c8fc70eed1e1613d8287041e505a1f5c52b053a0faa3c1ce6d1ca11e067368ef88eff39b4746477ba2ee3c6a3bcc28b20ee42b23bbcd97015202946eb46e19d761b8475f47758a1e06423b9c21f22f91d8e1fb94a90a551d8609f835903211d7e09393fa8eb71bec6904759a3a639423abc21f283d1d4e2da861b0c191d3638e8ff28e93087c3704743886a498238ac18518f116661e3861b0b311c3693c86e90afd1bfe37f8e5e8e0b02a472846ff8152377a37ec00f255d16962dc85a48dcf02bc6ad46a5a69204cc35246e18c364aea36fc34f178d1b6e805906c8db33c0c9a48f2c8da74a0476746d18dba1d9a35dc5b513851ad61b082248d5711b48b9447d8c9a05e423e4571804615c2353d4311d391a96a4a84ff02aa493c06d94b08d2b0204793468581820452341c71f0c2519960528ef08cc700fc3e1466180ce32fa32ec5491661193609d88c88c774a0479146378dde53ac65046059c1e39b470345f387e616742bf87010aa247c22dec3a9074a1c7c0af84e08b3b0fcc2ce45a588e20d9a2cec4710b7a0d9a2cdc5891ca109c69128f2883870fdc1e385b50c3214ac67082712516070a2ccc5b51dfd091e2da8619048e0fdc6704591847e183a2c4c23323d9160e00792008aff0fcc1e0854a8ae31544a42454b87e633842a1d02306cd070e37d85e48027004c0e142098026082214ec013053914ee0098c0c8a5b004c5bd449d8026127206ec01301b9038600980e08a57004c81244d180265332264c013202912fe00984c8858f004c16344bd802651ca258c0130a59127e00991c288ff004c9c0443380264672214c0132595102600990e28783004c35a43b9802648a21dbc01320410ebe0098f70874f004c4c6436b802610ca1b4c01320010d9e00983c086af004c7f84029802600a219cc4d1004d0cde10f92c2865f488474e4271802618641e39025176e09c218bc5170c2d0c5611891b086130d545ea40078b6208cc973800704310ace36182dc854f109496f4247802616d41e590250c320fdc03b9473048e2edc2a895011f0a0a96a6d8d4c85431a2c9fb429b86861d1c917416582ca)) (q (ReplayFast.packedGroup 6 0x1f8c1768b8682c300dc03b83cb23660fbc0d485b5033e18642aa8d4d215a0584111926922fa1814a8c87bd0a661dec2378f47085a03e42c987c682c300dc0cf8077079646cc0b0824b00a207aa0b0c61907de16d42aa90ad00ee0f2c8d9847308ea05840eac289050e4a720cfc19f035205d47198e050a461e4c9058e0c833f05d40cf8e81042e2cf4777419f82ea085c0cf41a7818600a20cfd1b90f023c6a0bac0a3033e00dc03b8175097a085c40b8400833f00dc03b8175097a16fc69783cb0b6a0fbc8d98469033e18643028ce1096216620cfc03700ee05d410b819f097a4a040ea419f806e01dc2da817522aa06a40cf80a5097a218c2008e6d07a638420cfc03702ea16d41f7819f05c2088c950941f001602940d381f9080e308c271854728c205241c241a7a4661b620cfc7a5006e05d410b81a9041a16d48aa8077079646cc159813d033e0e640fa8a3f16be0b94129419fa3723c0a0bac217034e00dc0ba9269033e214a151c6f70bd905d60d385bf1a5e00dc1e58077014616d41518f771afe3dbc0ba861925b63de41f984c90b3a0d9c79d846f1ed642e41629501101a17cc3748f7a82eb028c0d382a31eee06a401b817524663bb20bace031ede0f2c2da852b041a528c8838f7b0c3627e40ba85298d860b62151c217034e214c0d38217006e0a8c2df8d2f0a52067e88392331ded05860b0819f03d5058603b83cb236601440b0824a854700dc0d382a324661992151c217034e4b6c0ead2331de5069e0d381d5006e49a40d493b521fa39020d3c5bf1a5e075415180370446069c3bdc3cb0b6a01dc1f9836708de186467087f0834f00dc0ea9269034d0a8e01b82a3014a48cc31d42a3806e075493480a5054518161f785b50c321554a5441d5842e07540d480a30c0a389c05181a9211e37a2302c21703aa028c30280370b7e34bc3bd83cb0b6a01dc1f9836708de167410b81d5014620cc30c8ce1217254042f986e92466441c78a48338146075410b91b90f4a3c3a3bdc21703aa028c30280a323724b6c7864605a3723c2a0f7d2331e1907560d48037079607bc264821703d607542df8d2f0c0a1dec294c61b0a511dee3bd91071cda385a3bdcdf125fa39220f7c1a9006e085c0f781eb041a075403b83cb23660fbc159883310c607dc0ba861b1c7609142878b63165e2e64176877a82eb2ccc5b38089148e0ba417282ed16aa2dd45d382ad02e920ce6f38e011066382a0f5c077079646cc1f785b5233218640f541ef842e00dc2df8d2f03de067e03b83cb236611d423b83ef0b6a18642aa8ce1295242e40cf950083df085c0ea81a9107606a401b8399025e18140f78e3b0a1e21845f186cd1986176465f41ef8c0a0fbc1be82cd00ee0f2c8d985bf1a5e16d430d87b70ab63ebc3749279286a07ba431cdf11c8637f418a8e1290c34b6c7234859a1ae4cdc16c419f8dd2067c7d746058c0a38f241dd2331bcd070e13f855b0f6d058603b83cb236611d423b937907de16d48cc86190aaa42e411e92212a02353416c808902c201dc1e591b30112186c2da85df0dd2070a2d9c0c32a1507560d481d50c320834a51842b07322df228cc15f0e3e136a0eac1d5042e00dc03b83cb23660fbc0d485b50a3216ca02ac0550f6d16ce106839929462e0a294c3ef0b6a338403b83cb236611bc2ce86bb0e2e18346b0855b047e196c19f86e90ece19aca80451d8732448a28cd19903d7155412581eb0f6d116e2ff825e84970fbc2aa8d4d070a1af45ab41d583aa186430d81a7842e069c291824b2466441c79a42a3880e100427384f507ae3cca0eac0370b7e34bc1f785b519c201dc1e591b308ea11dc0ea82a287431edc194c291088e4ef2151c0370b7e34bc1f785b519c201dc1e591b308e606a4a808217033e3ebc374867329560834a518b8e849748cc7924217814a00da0eac51b2172069a0cfc3ef0ab614640cf87b683870fbc67084770e023ebc4fc855b0a321f043088023013e04320d3d4a323f900de22d8037032b01fc73d4061869e48ba01cd3e5042500de22d803701463f5201bc45b0352070c6eb88591076116c0e18d411a8a06a46eb83ef0aaa46641178051070a3a3421a81f5032a069c294851d22da085c1d085b303ea017c1258061000600dc01c82a3065210640ea41c3835202d441d845b0352070c9f381f5226e4f9a0e1c55507de01e402881c3097a547a42ecfaf236521668dc8e5690a301448bd483b88b606a403f8eb90f4a375a22dc45b10a201fc9198e4f00f212f441d485586ea42b498d485188b616fc69781a910a2070c05a4851a502214403f845b00f212f47658079097a39b474844298b6a186467083c706ce10a4945859890a748cc778445b88b64ed403f8e7c88b701fc22d44d589aa0e1222dc45b03524ed46ec88531cb200d48148ec3233208bc94c4853a5024ed422d83ef1d82101c4298ec30aaa353427b87171d91214e9da8ec10352376422d81f91a9252d2428c1a90169116e03f80a308b506a605481a8909f3ae43488ebe906708c412741a9815a06a23ebcfdb1fca50bc7ef477f8fae395a0d4c1a90efe20ca2bbc07f1cf63ae42bb8ebe8eff491c03f877f1cf51b6694086d8909b05648ad48438cd61a8a0d4c07f035120fe9de8294835320cc92381a9107e48cc727483fa466397473185778a46) (q (ReplayFast.packedGroup 6 0x43c4c488590dfa4ef416a820320e1055e9cd86fc829b02d40a6861b00a20fbc46d88e91196055a474c2ad02ee353c88541578c2a02d40a68681006e01442df819102a2055c85382d711ce01e42ed80130f1214aa473ca5f149e29749a28a5091b702d40a6805107de232c05a814d0d02186c1f787fd10d705dc22dc45b22151ff603c819102ba056c0a890a705ae236471194fb287a009c2ed8a568d0301441f7845b25b9053601b80b526f2014403c8f8707de16d42f285e70752053412d8615002606dc3fe868110d6050c0c1918b017a040406091cd04d6196c36284710c122e6c4198d1d29f622c43eb486b8c2a21a4a7b90a702a24ddc11b81908d0318543b78765030605dc86b8681042d1ff602883ef030a063c0bc92dd0ffa21a468190d70c120444a3e838490d3388c0ea842910651ff602883ef25ba21ac3b3414d816a01441f788db029a05ac0c2918b0ffa07cc6a447fd87de01445e385b50bca0ea40a18117006e1bf408a86f921ae190430681d70d3a1ff2419d4071da91ff610b837524de20ca0a6c8db0b6a17941d48037016a1ff40a68177208a442c37e822f1a9e043c15c90a7085253dc434414d816a06440ae8151214e0b5c0a688dda9f62b4a0a6c14d15051ff646d85b50bca0ea42f38037016a014403c83ef0b7e063c0bc92dd178e23741ab93c511ce413ca3e87fd070a182468148e78b6a17941d4937721ae340c71181d50732238e55b93731539237637e810f0be5236e2da85e5075200dc05a805107de27e446d8143030605ac0c2918b0ede4fa49e286fd0229236e2da85e5075202d43ef89f90bce00dc028807907de236c46e83570cce06e413088710fce25f43b748dd806e02d42da85e5075227e43ef88db11ba05dc37e810f214e413c1cc88e311cb2adc54582eb14f1238e1cc82131c3613ac55648df9a5e35ec10983071b55237605a819102a217ce85385f291b702d40bc8399256a262408784c691b3053453a8a8705ce29da46ac0b502e24e5a469c37b13e1234659794e517ed233e5fe8bfb0e762f52466c3ef016a0144465c45b2315232602588c890970b5c0af815908e20a5432d843d277907f65208ad715aa2b64a8181fd14d510b67ec83ef05ae05dc42588c90e6210b456b8a8f05ce2a8a464c3ef0bf640b41c2484b828a388c45a884b069e009a463c72d192123161f7843d08de0e142fd84e091873f6443e489b8e62226a460d4f9117b2bc45798aee917349ec53e48b58426388c27b873088e311c49d648b189de13d403f8ec091530fbc2fd95190709229e8ad850e89ab0fbc2fd84d48e63305c84d8cf30e62327244fc68d26e1226e0d48e2291330fbc9bc8346912f318c62482eb1931224e47e82e31195224603f8ea2911b1b447d08766911313dc2788fec910b31ac1098e1b1c4613bc65f488180960fbc67087b706ea1b6a43ec87d29a231f243ec87d05e20bac632487d987e0b9c625487b8426386c8ae806f1d3d21e61a58ce127da21de16a885890eb17942f383ad002521c613f819b00d60742434c8691c4521be1aa8c8c90d7182412f48699ed23e7c9f08ed490cf358411f861290c71f8410947d78fae3ae2430cc4318be0b8c64247e18fc2386a429c76f0e263e8241ed4f129de3d2c0908fb2907710a4419c83300de3ae2419c06f1d96457476147818f02084a415c295102f0e64166406b8cce01ac107480d86b6353c1a191fe8ffb388c21687a48fe30fbc1a5871f065d0d2e1a7834b0c251f9e670911906c6439c035d00900d510b63f3842d1d911f9e095811f1ec91f863b78e2309de34723dec76f29ee388c3d2c14d150a29dc543934514e91e4e75f914d1fb91e067ab87fd1d691dee75a87e11d6d1b667d7810e8ccb17740e090970782007c0e5465794be302c52746058e2e14143b645f387322aca258c185197d114e6788ced0e6a326a216c1231ce510a652389ef15d10cbe1f7860d06ea1382125c83d1056114c3f3421787320dfa0f5ca5303ab04940948ec8834301bc76892db1d9105d60d0817500de3b020d4cbc317fa0bc45ea41a189de139c0cfc06f1d9105d627a8161a29a3b420a0c32f0bcd02269a79161224500de0ba80a3006e085c78481750352028c01b8e2523723dd201bc037079601dc2da83ef2366058425e8469011218642aa8d4d215a07542144089806e058403b83cb236611ac2da91550112088c0a086fb283e023604682df011a09f419e906f064d02361928323055a41ba044c175042606a4046803702c216d48aa8dfb0f26083403b83cb23660acc7e28088811b05d40d4803702c216d48aa8077079646cc04682b3033e1e4c8db8eee833f084c3c9820d0732067c5af82c5236e3be20cfd1b91dc102360ba8213035200dc0b08793041a16d48aa8077079646cc159808d1eda3cf4162808996520224a38408d806e01dc1e591b30b6a05848aa82b302ea084c0d48793041a0234594819f05ca0ba41768b2b164e4c4459a419f827a28d2046c03700ee0f2c8d985b502c245541598175042606a43c9820d011a191c32b8daf1af6361c2a08523058a2d92046c03700ee0f2c8d985b502c245541598175042606a43c9820d033e00dc0b085b522aa05d40d48793041a0e640288077059a4b3c95a8a3f034251f40468028833f0e649bc83ef079601dc2da92cf16be) (ReplayFast.packedGroup 6 0x1fc74f44db8bae186c1f780b5208a01e4340852b032205740a882448673050406283ef006e0ce426d820300d202a439e880d06c91cf601b802d04064d840ff83ef0b6a338455990a700f62aa443b890708e6064427188e9080e44922c2c75f02523b0a26dc0c502820ce405a85f316f21f04822937702a211cc3ba43af954a2a541718a82867b101c3eb42ef989e0bbc64643398282031401b8f87067200b403484c7053f0fbc03d8aa9053d0ce606283ef028200dc7c380b516f21f042f9829f02a209840864141818a0fbc01b81410c3617642eb801121060f040abc00d003e073a0a0c0c502824d0c0a080c502ae0fbc2da833d26c2420c13f827d0d660ce4309433d806e055c025802d00da03140bf80ef214e10a40a0883308560fbc2da81d1033602a43db83750f8e063c448835509b5050601b80c502ae00b40bf80ef07de1ba40a0861526c2428c13f827d0152181442b823f03221eec8ff4141806e055c0bf83ef0b6a03143748f87005a03bc00881d10bc6007c0cd854b02821c44351861304fa0ce6054823e8283429c41d40ef9f0e0fbc03d829f01de20048ca814081df01ec1f785b500221bf42f18e9d115e0f0442c810d06960ce40778612853f16d467086e90dba3ebc42c941082af02d406283ef0b6a00dc7c38ce10fce1f040a6c5f3021705449bb810d08ea1adc130873d0df903161f78037029a012c44f81570c3603140a1818302d6061414f820300d24bb42ff85fb02164d9419e90d905ad0cf603d802d035a0b1c014810106a10b5e7ec889a853f050c30d804b006e0a7c30a90d90d3a004413e86410bb60b6446d84c911850a7e21581430c360fbc44f803703d60a7c9b39195022a435c9b28fd90e622344419429f80f616d42ed80130207040c89541eb80f6029c7c385b5002219f42ed8faf225503160ab861b029a012c01b802d00b20fbc0d185b5018a18540f590a7053e01b419e818f02ee0ab41b28d4f0686185c16b81fc853f012c016829f035a01a4a82912328fa00a219ed0a70c36012c01b802d00da0cf446d83af06aa29421d7c83314b229742b98a34867b10ac853861b0b6a176c46d833d06aa2a7a19ed0a7106616142ff8375075e136c125833d056644aa26dc99b15422a9a19ec2e706790ebe67e8ae0867b28ec1248a6283d7031430a81570c3607ac0c78177262e0ab4845823706ca1914927828d253d07ae062861502ae186c1f7814d067a0a7c03492ed0bf630240f58e22867b031430a81570c3605340258037005a01b419e83af0322232439881551fb10ebe30d80370b6a143c0bc83af16b6176c8ca433d87de388c41981d50b0a17ec1ba833d2a0650cc7ec433d8a1e05e423984e0818b055c30d814d009600dc19e90a7018a063c0bb84db00d242a483e912328fa242c40f835726ca195ca7d8aac903f211442044db818a05dc0c7833d214e00dc0a6802d02ae186c02585b5002201b42ed909d011644ac82082b309b62a6c45e88b92a06224226dce23106649f42c282d79fb20dd426d40c5867a429c0a6803702ae186c05383ef0096227c486820300d207fc97691230bfe17eca3e82d70322229c9cd835105ba1904062881b120a0d5c604481b9c46206c1ab80fc9037210440d82f1103d0b5e0bc82d7011223640af8e2329f650f2486d0a7006e00b430d801103a2176c00f91b30566240e46c88db842643f4711433d829a00dc0ab861b014e0fbc025889f11b6080c03481ff25da448c2ff85fb120e240c88c833d021a493c4c448e591ca31bc61d82ed18a1242e71181d511c9241e0a98088920700b4085936725ae074a085c07b014e0fbc025889f0bb60d5c8d9810b017a0d449cd48db80f600dc30d80a707de012c44f8f870022176c8d984c908563f647d7850f0cfa41040c8810910fa2226203821282af05340258037005a0fbc2da85e50bce0eb41d490e502ae02a446d8143030605ac0c288fb120618540db806d120e34747ec84d906ea2e6c44484f31fb5241e215883327e22e6a481c143017a0fbc025889f0dfa01a49cd912311ff1f644c448fb87de22bc08a90d710b2184c16a823e91b7055c01b85e70b6a17941d4814d009600b446d861510ea06dc03688fb214e10a441994f7031e22441aa8aa491f7185406088f702ee08dc08848f7a5ca23dc0c881110a1e435c19748f7885605e40aa929e91b716d401b814d0bca0eb41d4802d009643940548877214e10ac55f487787de012c44f802d0b6a4b942a786fd27360d2c43b81108a9f0fbc0878113115e43042a747e787de0d2c9cb4157806e0534016804b0b6a179487283a907de227c3f38143030605ac0c2876f0ed6185438c90d70e261be40a781568fcf00dc2f3814d005a012c2da85e521ca0ea41d688db06b6063c0bb83630dda1f9c30a8875262e348a3f3c1770152012c1f787e711ee0d5c034947d224523de025802d00da1bf445788808fcf4b9408787e70df9236e01b85e70b6a17941d4814d009602a48a788db0c2a21d40db87670ede1c6486b81790222262485393bd047e23ce5528a47049229ba46dc14d229e00dc016804b0b6a179487283a907de236c478d0a711d62364477c2131c3613ac47448eba1ae4cdc82748e9842649fc70d48dba29e0fbc025889f25ca236c3b5871921ae4e6c37e811291b74b941f781790222)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23ac218454f805a14e47c383ef0b6a16fc2f085df0282429c47587bc853f18143b68f810e32402a077c0fd0152012c01b802d018a14e47c385b5053e03bc0a1816b030a01ec0a08aa90752178416a806906d2448c47f851c85ab01ec00788fa81df00dc21583ef0096227c05185b50b2a17cc2bf854f040601a41b492ed2246147421180ef131251f496f847305aa04422a7c037005a0fbc007866526f6153c8538abe8b2b00dc01685391f0e0fbc2da85e10bbe050485388eb12050a7e01b80fd005a031429c8f87053e050c0b5818502820ea42f085dd0ede1dac4ff87130e32003c37c429f81fa02a40258037018a028c342857f0be60a7c034859506d2448c30289888aff01ec1a4d0a710710a7e01b92e108560fbc025889f005a14e47c385b500da003c0e587b7003e0dd41a485dd0dba15fc14f82dd177a23ba1a4c3ef0b6a4dec2a7842711d60d22342c0fd006e00b406285391f0e0fbc2da85e10bbe05048a788f08be716fc2c2cd2f066a00aa28ec3ef0096227c016806d224606bc070939a885b143c216819089b7388c42d8351116910c6461886283532ef4109414187de012c44f807b155210c207ec037018a14e47c385b501fa029c2e988990862050c85381412116186c07a80371f0e14e42e980a7086217442ea80b5031e05dc028852b07d62f1c454904f0cae388ca7d94f88283031407e85d3006e14e40a08273036a072414080b500f201443c5852a8283031407e85d10c360fbc05a81410d021ff207ec0fd030606a222dc44101c506860d087928477435c43341a981fa045c1f785b519c200dc06285391f0e02d40c2807900a2462c11d824502863ebc29d81a90c2a127c06b8101059611c40bac1750f263474037877a82eb05d468e81a08353031405a807907de00dc7c385b519c2091429c80fd02863ebc29d84310fce06140b5845b09b606a45e890d727d253f47ec44db818a02d403c83ef006e3e1c2da8ce1048a14e407e81431f5e14ec2188051231606140b5845b022e084c26d90d729fa21ea26dc5391f5e16d49f6814f0596003c8e68471057a1f82007c00f27310d261a492de899f2de415a806a81fb00dc062845b016a09142f9807907de16d467085391f0e3ebc0a893770a764b9408790d702fe003c01180fd0c2a422c681876703aa296a07ec1cb057a0ad4681876703aa03f4711445b8b6a0fbc01b8f87018a14e467085e10b7e2e7c21881c7036602d403c8051005251f428e443180f621721a8c04b07de17ec1b5838485d7449410942a98dfa04320fec5d9242907560ea8e2283d717642eb87ff002105fe42c86bf05aa3584838414d90c2040e6338c4d05d632a2077c34b2069035e3b7876502da435c08a938b04c2439a044c2cd0111031601b80c501de050403280d70bb22e1400840d7818a040c07781410096019c891903303160fbc97685fb0bfe0b3401b8065113e0164053817d034606240b880eb201610ac1a880d7214e0acc0fe87d91fb1035e06b85b503d609cc3228ff529fa0aa20a0c0b502e2116a077c0c5029a019401b814102fa00b49d080ef214e019c559414d82820fbc2da8ce1018a05f401b8f87016a23540b887c1221608ec823814c82830fbc2da8ce10206031401b85e5075a0ea40a0802d0096019c55482cd2246062c0c4817120161f647fa865110b222120a0c103018a05f405a818b02e2442c11d904720660e64434926f29ee04162c294ec8207031401b8f8707de16d430d8ce10312040c37486dd12120414016804b00ca019c9d081d100224bb4891865b003e178c06f410582061b7437483ef0b6a186c67080371f0e02d4122818b02e201e4028910b0cb608ec82380112062178c3b6912b0c1210841c2410387de16d430d8ce1006e17941d68105005a012c5548067059a448c06b818b020504161f780b5031605c4028910b0ed61dbc30484310709040e3b5876f0e3244ea062c3ef0b6a03140a081430306061403d817f020617642eb84c922560f0408286ad0e7a13067ec8bcd17860b8c5ea4339a9f62222081c17f0282050c03d818502d6031401b85b5067200b402580a90982040c101922126c2074c01188fa8983012c01b802d028601ec1f7806d09824d84400827d232a1fd2260c42b006e050c03d83ef0b6a004437e85e3115e306c9f887b6867b1c5464d82e318ad0ce61f785b519c205fc0a0816b0286031401b80b510a201443f3823b0f820ce433394bb02061fd400787d0820701ec2da85e302060d5a19cc037048a0fbc2da8ce100f63e1c19c8675100246549f64339806e09141f785b519c23e1c00886fd0bc64fb408a84c90cd252a410b837524de3f6419e889082ff05040a1807b030a05ac0c180c5006e3e1c2da861b27de1ba436e9151067200b402580a902fe01a455491231f5e262447d417f9f0e0fbc2da817f1f5e196c42c8684867306140c1861b27de05ac0a180371f0e16d405a87e727d22d2c122c5bf1a5e2bea0a0c0c507de00dc0a083390c3617642eb84db005a080c9b081d30046007c1e08fa9048a09640bb810d214e2952122c5b5018a0ce42eb85d9006e050426d802d04064d840e9801f2256012c034912307de186c3af8245099e13040c8475f8672186c06285d707de00dc0a084db0406012c034889f03fe029c26489070ee91cf61098e1b25b6) (ReplayFast.packedGroup 6 0xbe48d984790c9610841cc91230016492c0298fbb04d22de486d42f9801a007c47a81cf16f248ba080c037018a087c077925b07de16d408086e5038217443c28ce105f24b7c8d9842113e600dc0e0864d01690c069a58866820303bc01b80c5043e496c91881e1236614e4180810118120c3683c869f063e09f436182de860300dca3b80b485f34ccc85541e1801a007c180885a8233078456940ef806e031410f83ef0b6a03bc37285dd0bae1bc408c830f2a2200446b082b5041d046606280ef0de2175c1e585b5023248bc3f380b483c32ba439f8aa4823303bc06286f10a1e04620dec3a9232a125c2134163a0f243340084119818a03bc1f785b50bae00dc1e582450de217741d4821f023242d40ba801106320c147ec816188a60b54569411981de177401b80c5043e09a492583ef0b6a175c40186f11f0e18347ec8cbf1ff2085a087c10f00fe058a087c2d509ea13bc83f814a81df00dc062821f07de16d407780a70c36174c0b08269021e22640de85fb0686544408c84d30ca2199c22341bd8b6a03bc01b80c502c2043c17c889904d209b42e980a707960ea410f8f8707de05d436291951f76196c0538189016a05dc885845b2399043e077861b02c2031401b82690ba6029c10f83ef021e1a242fd878f064604640de8b79041e134c0f0813128f904661f78fbb26bd043e01b80c5043e03bc30d816120f216d41f780a704d205d460485d3232a0f2c1d485bf119a0c8c16180b502320544087416181de174c01b80c5043e00440b082b5102e083a0bacb790cce083c80481e30c2d05860628037043e0c9c07785d324960f2c1f788cb0169046608c86e11ebe4cf47f1411988020f4c0b08fea81df0ea41d68037018a087c1f785b519c2179c077825b04d206d40e4811905f20c343cd91610052085ca3e81770221046601b80c5043e179c07781c9036a09a412d83ef0b6a33841e583a9075a04640ba84318e261c6496f9161005202fc211883e82eb16d40628037043e0ea41e580ef04d204643c790790646045c2878174853f3f6468e411987de33846b0861302324c843b3411984b641e4681829f022e04641918793068a0a54972814b25b63d9a0d0c1a105ab04640a5914d1ce503be01b80c5043e0fbc2da83cb048a03bc2678b7900d60c9c18f82bd022e0a7c3c781850edd0a7e3b3829e81df00dc062821f001e0f2c12285b501de0d641ae836105aa1e3c40242d587de33846b0829505aa05ec0c688a685ab0e647ec8cbe81df031401b821f064e04c418f80ef200e06143b540ef818a00dc1e580ee853f340c0d040ef843e0c9c0c2821f064e045c2f38fd9123234740d040c5818a02b406283cb00ee46cc01b91b50b6a16fc077812f11be226414f846f08610a7e1cc80ef05aa174430d8037018a08841e58077236646d409782b3259a060c14f861517a253ec5f1429f859a03bc16a85d10c3600dc2da80c504420f2c03b91b3236a04bc159817d014a4b340c1853907de10b4139828104fa0a7c11f913911a6185a216cbd11c4653ec46742d5806e16d40628221079601dc8d991b5025e02941f7802f0b7e03bc46f8539113217ac1e092df084a22bc20e842102fa4b343e387110c2608fc13e86a28203180ca23913881df03141e58077006e08848da83ef0b6a12342f483c10c3607ac0c1908316f21f04966839901ea03ba07ec73325e103d65e98bc105c62f2a077c2131c4613dc5f140c5806e03f401680c50a723e1c077908b0202186c2ea85d30ba203d40c181410312063c85382d500d2072c00f835123660acc32b82131c4613dca7c42d5806e3e1c29c802d0ba60504025912300da51f40d78a42820303bc01b80c50a724b1401b80c501fa14e4077908b0b6a0fbc3cd8189015205dc08090a7031e060c216877106ca446413d82d509b6199411d865729ee388a26dc5b507de1e6c29c8f870bc208fc2a587ed236510b601b80c501fa03bc2da83ef0f3606240c78539211602a40bb8101214e060c0518363085a07fc07d85f310461472216c04b005a16d403682d5155210b4970800f110110b60d985e10bbe1fec15342d58856209a153c3ef0096227c0168aa900520a9c8d94101805a14e47c385b500f6050455483a90bc2147403482d481df03f40258037005a031429c8f8701de09cc140842b0202174c0a08143214e209c14fc49f0f1246ca080c037009600b4a01842b0a7209cc140861507de227c7c385b5053e050c0c2807b0282127c2ee80c105960404238929e853f00dc0df804b005a500c036853904e609f414081c50c2a096c1f7889f0b7e15fc24f829f085a429c06186510e02405c473442d87de012c44f80370a723e1c2da8faf018223da14fc0370afe09f41408f8707de16fc14f90a70186194421290170a76239a14fc0c105961c4c44640ef81fa012c01b802d018a14e47c380ef0c3617542e985d10282050c853948b053e072c216801f031646cc26d82b317790a7e1f7802d0c36522c7c385390ba605042e8804b035e01a497691230bf651f414f442d8ba2174c2ea861b014e0fbc44f80370a723e1c2da82c1039610b400f884b118a10c62ce92de853f00a4482881a81df0fbc07e804b113e00dc06285391f0e028c2da80ef02fa40c40328067031605c41669123053e153c2f9800f0cca402c36c937b0fb2)) (q (ReplayFast.packedGroup 6 0x87c01187490a1e3f642158bf281bb2c7c58e872d1635008e01b8f87001614e401680230282031410f925b014616fc06e869f02ae037c1ac816f030234bc0158dab1af636dc2798a3c83030fbc025889f0b6a06241c1939b2256056400e915a82df087c1f7804b113e00b42da9417070644ac215818f02ee00748e285cd09b9037e01b80ad1f0e14e4016814107de012c44f80a30b7e085c122858503fe0fbc025889f015216d41c1912b003a037c37285d125be10f41a586db0996219a06fc5b507de012c44f8383225600740df821f24620c9c18f818102de456c46280de848b087c92d85b5282e0e0c895801d003e072c21591c525be1b94238871d0606241416a8814842f00dc10f80ad1f0e14e4016814107de012c44f85b5042e06fc0ff8245014e174426a8383063e4b7c3ee906b0daa110c8384245806e00b41f7804b113e3e1c29c8141043e02b410b81af037e496c2da85bf0bd61b94153801d077a42ac3ee82df063a1e4c032806902d634bc8ad90da842f087c92d85b5282e0e0c895801f039610ac10b85d109aa078496f82d508e20c0c41342178bd642ac18c82d5104d055e01b80c5043e008c92d85390016037434f81570a1e00dc1f780a906b209142e8821f24b6085c0df826506a21e3436b4265806e087c92d8fd9035e06fc1f78359015209142e880ad100a3e1c29c802d0282087c92d82fd04ca256c4ab895f105a1cb416a421786b200dc01683ef009602a410f925b0b6a06247ec842b030605dc12285d1042e24b40da8d230051085e0169417042e0fbc025889f01524b8400783250db608fc3c79266848b087c2da83010bd5055e01b80c5043e008c92d850f048a055a132d1b30d860a9a122c5d1006e031410f802324b6002c7ec853901ba1a7c056889506a21cc47ec84070f25085e1f7804b113e0b34805806c82af03140118037043e496c0ab40dd923206f2011c0370016012c01680c5075a0ea42e985dd21ca008c06e8539043e3e1c2da8265123206f40c78217037e1df210bc3ef0096227c0168185031605e4193832300da0cbc24f906b0fe2131405f883e837b080c134835d01d60b0206ec00b004600dc06e80c481bf4b7c168939a81bb00b402590e507520eb41f7889f04ca1f7406f89190e3a4b7c21e93bd09b2402c06e815927360a541ae82c0804703140118807018a174c01183611fb203be2158ce2804700dc005802d009643942ee85d307520eb429c83ef113e03bc35181bd0a1e1d9c21887130e3210ac011819b25be46ec14a41bd806e14e407780c50d46174c2ee876f02af3f6409ac21f17f103be2ee8037018a087c1348327030a00dc06285dd043e09a4193831f04fa174c077876b0d7e4d5a077c0370016031413482030ba63f6448c86610581002e01b80c5043e3e1c2da800b06d203bc2f485ed014e1bdc37281350a9e10f423793bd2256083c0ab41358b6a00dc10f85ed0dca1bdc2f480a71f0e0a0c32d846f026903be01b80c506d206f40e480ee837b085c077c3ef006e3e1c062821f06d20f2c122800b01de06f41bd868101690dee2da8ce10bce1bdc4ee41bd843e10f49de820f0379085e01b80c504d2085c879818501dd085e1b48037018a087c134924b05060f2c122800b1f0e0fbc2f386f70dca196c21e821686d3002c01b80c506d2136c122851c86d303bc00583ef0b6a0f2c2e985dd048a33841b4879b092e0dec22d449786ba03121b4c3ef0b6a174c67083cb048a17741d480ef00160da41bd834b08b7458410b434b86961c7c270437b87de16d46708037098a10f422d861325be0d142384369818a177401b821f04d20c9c18f85d307520eb429c80ef00163e1c1f785b504ca04c40c0816f12320e64160842b06d21384891906b002e109a1b4c3ef098a51f4306837b06d103be0058037018a087c7c385b501de125c2f485ed014e1bdc37284d50a9f226432d44d587de10f423784d92256135c00a84d48a3b153c05a44dba8ee00da24bc0c5006e51dc077800b0b6a091428e84db113200dc1c187dd092d153e9bc83ea89b700dc1f785b519c2136a28ec0370506136e1f580b4870711bc1c141c9856a200a077c3cb00160ea407781c90169125e1f7916108b6136426a84d688b7110c41542f9a0f240f400841c9a2d6180ca5a40ef806e031407783cb048a002c87c83a9043e3e1c1f785e70dee1b9432d843d277a136428c8159052a09a4925821681bb09a40da81c901b903be01b80c50796091400590f907520fbc06f871f0e3a4b7c21e93bd09b2056414a835d018a00dc00583cb048a037c38f90f90e3a4b7c21e93bd07de0ea426c8159052a09a493085dd043e506206fc5d307520fbc2da8d6129fa184c8b590c0801700dc0629477001600dc062821f01de496c1f785b5048a037c2f686e5061e5444151801081bf00dc06282450016087c077925b1f0e0fbc2da853905f21b940e085d1061e544467084cf0396183432d8019003e037c10b42f9806e0314077800b043e48c443580b485470ad40ba400b806e031410f80ef24b6143c00541358b6a44ac080c52b00a701dc05a400b818a00dca3b8037018a087c07780530016496c0d04053806e031410f8f870b6a01ec09a91b3113211d423b82451f5e4b7c151400b806e031410f80ef24b616d408085e90bda029c37b86e502c6) (q (ReplayFast.packedGroup 6 0x31ac01140dd830a27c206cc32322de05f40c284450f8d00ae00580370a72028c06c85d501ba46d4017869f04fa1934097904f0055037606c85d50ba600dc29c88310d0e002c29880a3016a14ac7d7830d056600ae015802281b300dc2da80d9079608842f540d9801641ec2da80d90bc21d8c05a40d9806e14e441890790016028c2da92410c5a1e3c015831f004500e6070844c805741e44188bd08047084c7d192db1c35002e01b85b50b7e0fbc00591990c32155496490ad004600ac1448659050e34bc6a1929d047e01e425e833480570fbc2aa8d4d0d6618642da90ad19c214d47c3802b04aa1c5c0e685a1232e19a49588b490cb500ae30c83ef0b6a15548568d4d19c214d48cc8f87245e1ee44328747260a214c10281cd0882134a011c00b0c3216d401b8535259216fc19b85e5078e008c6978d43007236aa011c00b0c3216d401b853507de15546a690ad19c24b249238f870046095438b871d039a16848cb92b1070a10f434c82010169008e00586190b6a00dc29a85e5075a4b0c1f785551a9a42b467092c9248e3e1c0118713016a15541f7805104020e144c483570b421a6c34b82950882196a011c3ef0aaa42b439286510c820e841f78555215a01441008385253a262414083572265002e05185bf0016032c01180d9097a01e406e86fb020234bc0158d7b1a7a361c9f08212820316d41f780d90046012c44f800b01ba1b8c37a80371f0e196c21e8467078e12f400e91c5093213541a584d909424ef437793330df601dc065900b02ee051c85580ff8302092a06ec00b01b212f403c8023006e032c23d81a3014616fc06e825b04f60a1414386471a5e00ac6bd8d3d1b0e08fc3518daf117622dc451869127c2197c34980fe81bb002c1e3803701b212f400f801d0046032c7c385b52692064c827847108ce13fc251884903260fbc025889f005a05f40b5884d1f1e4e6c13280d503a1036601b8023005a002c06585bf01b20a2414282871a5e11fc5548dad1af6359c69e8169047e211a06cc3ef0046012c44f803700160f1c7c385b501b2037437a86e30fc63bf432d801f009600b41e38183031e129420d90a306fe01a40e885df0395037606c83ef0046012c44f803700160f1c7c380dd0b3214e477e80de81bb002c06c83c701ba037e0c18d0681bb16d4005803708d60fbc011804b113e11a496f80d901961d5c92187db1f0e3bf405480ad0306063c0bb84a70cf6258c19c80dd02de057c0c0927c81bb230409c80dd21fa01fc3c38e5681b3008c080803701b2007c06f802d048a17442ec81d3039e0abc9b0424587de008c025889f0016040437a80371f0e1b8c32d80df01b21bbc1de801f003a01e42da9333048a09b424c818b084e0b34034891c859b012c01683ef03a201b49b08375054f09fc3db426da15609b448e806917360dd44a98979089e2512136cfef25023f92122c5df1139051e71190ab093224da080c00b0202186c01b859928fe07142da83ef01be032c06c88eb028e23ba080c0d902020912132d3250945091600580cb00fe01dc03c8e63043739cc76882172361040606c803700160f1c01185b50202179499983ef009624142fd8385006e4ccc42d890524720ef41e3818520ba12aa10bc07700f23a641188e62820300dc29c80d901be002c06583ef0b6a1a7408081c50baa23ac4808e23028f224c45f4101806e14e434e802300160f1c91883ef00a606fc03492ed0bf6241471188a111160bc444140538202014c71188a111160b9c4434053920a180c0294101a626014a06cc03700460fbc025889f0152002c1e385b51f0e1f8c895846b08d24b7c2cc8efd01be032c1e3846b0096227c23492df0bda0acc24685bf02020ce410b80132a1203640a3816f02be101a0a3c35521fa01fc4278e571cd23adc0a38b10842f19f4249848b0f4a21f409cc1390303046c10d413989ee01fc2768eb6820311ac025889f08d24b7c159848d20f2258c09c8e23112e05bc0af810082df4aa475f415f89d601fc768413992c641e419c8355112d040643e848f11b204e417282f3188d037e1f780230096227c01b800b078e3e1c2da821f0eae1bec90f85391dfa45a41f7804b027e0c9c25581bf20ba0e142ff80539116217c124887e8047002c0118053097902265d5819306c902163cd8866804702240118037050a0a340808221010a19140b74085810a037a044c0370046040411085bf173e00dc01181010442002c044866702be11a40b7c44707324ad405a415f806e08841e380c4811300dc0118101001616d41108085078e0fbc06f86f50bca0e640af9161011202d48bc838082bf1914140826b088e4ac41bf40df806e088400583c71f0e037a080c037001616d404283c71f0e0fbc2f485ed014e1f8c029c07900a50216147808481bf3bf4062c52b0169008e01b853900160f1c7c38023051e0a1477e80c4804700dc29c800b1f0e16fc04280df00463bf206fc00b078e03160809168810b0fbc2da829326f208fc65d4023810a2e7a005c037001600b4062821f00464dfc3a483ef0096227c7c380df08560be40de814102de0fbc38f815f0302196c21e9422830316d437282d108e105be016821f26fe541c1f7804b113e402c14a81590886456c1bf8069232903ee07d8157885632b20a0c26d0dee19f206fc037018a) (ReplayFast.packedGroup 6 0xe3c82081688207028c01b800b00a6087c08194fb2552027212dd079071e40f481991bc82df3aac7458e55062a399a081c0cd078e16d405180370016014c08185e5043e30141aa816f04b617ec1c78265191e32242b68c8a84b70e3c06788c7191d05be066802b001600dc83c825b10fa1e3c0b7425ba0f2062c1c7903d237905be83c821f10fa327c62582f50d3a50f4320813305b9040e10f81c50baa0c040b794fb06aa040c654878f0e5e32aa0b7c3011232340c3c781031111014e06683c7001600dc05185b50bda14c429c82f3019a014c01b83c70b6a17b429c853101be0ec41a38efc80a716d4051800b019a0f1c2f6910d00a6138c0b7825b29f60d545ee873917b5096e01b85390a620f1c00580a3027e0bc425440538b6a028c00580cd078e00dc2f6910d0a7214c4918816f05da061412d86890f1e3bf42208323074e06fc029425b8146002c12d42ed90b61cc43448efd074d05be2da83c7123217b2066c02b015a05bc06641518dfa05420e4cca9154a0bb4633416f8146002c01b821f060210c403f84071d4d0386602807f02523aa2066c02b0152033206ec07f1d52047473340cd82de16d4a8285e7006e00ac016800b01460724344878f0bf64ee406e818f03120d0c18f80690dae4e6c0d680e101990c7e0168fbb273903768869505005a0da4031844120f206b4014831f01ba10c428788ce81bb019403480dd064511065e8945f18090da68869507002241e41b482d7071e539a218c8b129f63a9c7db942f1f690da60089079221a0c8c0988185119e22c441a8ea68393028c01b800b005605bc88693592a0e54140168369031e10c4034831720f2072218bc5b503a642ec18b44318b6a46547dd86e70f2a185a1b4c16f06d2143c7ec873086d30be401b416f806e002c051816f06d2087c0e285d500460c043c78103030605dc3ed818f20720444a7b87811162101a081c355020510b61c783a086a341dc1a843a1805a49cc03682ad1ea10da6005838f02bd0d462da83a50ba61eda166c00b071d08de212865a834318b430783f7047d05be005838f001600dc051891902de087c2ea81bb06020b5c6818771004905be01b800b1232028c0d081bf02de063c7ec8169066905be11b802304aa2efc0b7818511c508de193818502de0cd20d0c0a3001600dc06c802b123214e4298802d03420b340c18177031e062415682370b0649cc9f6835914a609543c08f6109de05a2166c00b1232028c16683359f920cbe8a68eb2863f108c01c430d9d5a45347e141a1805a072c00c806d031205f419381a0860716d41d285d30c590bf67dc92811f9500ae015800b05fa028c03f8eab25023a9a180c8211f7d0bf6a5b803685e714ac178cefd02eb01fc69f402b80160e5c0154151821a429a04eceab09de3a9a043cfb909ea3f0a015c09d006e05442da802b091a002c05180b502ee05d41a182d1043e021c88c825524de0b5a168c3430d120fdc2f3860301421ed415a8fba82eb027401b85b5005612340c781510016028c0ba821f04aa07267ec816882eb027401b85b5005612340bb80b502a2179c0ba904500223eec1568bc706c905d60bb80b507ee00dc00580a30b6a07240ba8fbb2006159c5c0826580fe3ab204ec03702a216d4015848d0016028c13282d1043e095404e81b705ae2e042fd926e85af3ab47e18fcb285e3e9204ec0370b6a123405a83f700f2002c16b804f013a4ac45bc80270e4a176c327946485af00dc10f878f016a0fdc03c800b0146091416b85db0c06009c1a780a085af31ac43142d184ca1e3c34480370b6a00ac24680b507ee054400585e70bf6180c16882d705e22de415787b502f2546c0b889f085e33eec5c0917b231620f452942d787ee492c96e842c85a3517c134832302d6462c3da8b791f75099601b85b5005612340a8800b0146099412a82cd8a1e05ba136c2af02e9099601b85b5005612340a8800b0146087c12dcc09221909567e48eb327ca388a122c18511ca30120d0c50f05ad05460058397208200dc2da802b091a02d483c8151034244e45bc823d069e4ac480141a1806e06842da848d016a14ac2ed90790f1e517c00580a3034731ac60241a1a0f2058c008864116f21c920a8c5b5006e00ac24680b507ee068c17c9079043e002c08481390bb614ac05181a10c8a19040a8847883470af40ba4151816a054437e810d030a230c60241a1806e16d4015848d016a0fdc17c9079043e002c08481390bb614ac86692b103424ee4a67856722f5068634f82bf04fe00dc2da802b091a02d41fb82f920f2087c00581090272176c2958687014615947d78617013e0604271818511ca3d1476b8fa28303050c0c84139806e16d424680b507ee17946b08613075225f404f86fd022a137a084c21f0272176c29586c302120b645bc92b1178d04e61fb85b50bce18346b0821f0aca193c42c402b806e00ac966822100160e4c09c416f825a05a484d92f082d33314661872d198100ae005802b0baa0e4c0afc50f0271051e7df8fc925b63f4209ccfd917c503666cf8da125b6368a015c0a3001616d405a807907ee1de4316878f0e4a44e401386510bc2036401541019f723f0c96d8fca81b30e4c05a8183031e4ddc8b781a1196603bc2768fc08057002c2da92410ef218b439286510f1e028c015839301b2)))) (q (q (ReplayFast.packedGroup 6 0x68c03485b500560fcc01b81b7008a17b410f80a30016123488684c90212096c13481e0808b00dc051800b0b6a06dc24680450bb60be415942dd8092196a159cbed17a62fac39d910c828310ac0a0426da14e092a0d1c2cd034509160a188d8834716d40158037036e0424051800b091a096c0d1910d048a09a649288ed0e762482122c5b50bda087c264848d07e6078625e836705660b9a0d1c037001604240db85b5008a096c01583f3005a0d1c05183ad0bb6541c8ca8fbb03461b9c03686170e3e402a022c0370b6a06dc2468109005a00ac1f9800b014633842f285e7078e087c0f08045272209140d5939b041201a447582e6848b002c0db8109071e00dc2f3821f0b6a17941e3800b014609120f0c0a3001600dc2da81b7091a17942f3802b07e6042467083c7043e078438f90d7071e00b412281ab27360824173424584b649bc17841e18b6a17941d483f30016358430688670aca0a341a58655222106de005838f036e02a408441b7806e042400580a3036e174c2ea80ad221a05d40f090b1037e24143c6844083c306dc2ea85d3006e042400580a3221a07840bac03700560fcc00580a30b6a0d9c0ba838283c300b400a8cf703c1080e2da80770796152a0dbc03700560fcc2da8ce1001618b438e92df0ef2042402480ad036d012610181ff27365324024900b087e02fc07141b78146002c084803700560fcc2da8ce1070606dc2f08367221a246448041b787e616d4670862d0e3a4b7c1c18779246209a41d683c720f206dc13f8025061906de016804924e6127c0c5817108461362084c00b072e028c005803700560c7c03c84bd0b6a0cb42468109036e091410f85db09920a745bc901705cd0916015815d0cce2de41f985b526ce472c122826d055e180c3da42458b6a17b49b3815d006e123400583f30146492c9ea860322d613841a88185084619445ad90f305ba09120dbc02b02120c7c19681b70bb6132401b821f053a0b742da848d00f212f400580a305cf050c02790a715162adc1738a9c86b708bc2b38c0517023ab47c693e11ea506de01b800b014600447dd907927aa068e2b38603170230247e94109806e16d4196848d00560c7c03c84bd00160fcc05185e7043e0bc40848b79036e01ac0dc8871057a099c2b2864f05b2068a1a8c15d1d890426051800b006e01e425e85e7043e0bc4937907902110bc67e98fa51f861b3466b41098146002c01b85b5091a179c10f85e5075230141788037043e16d4246800b014645ac0848244865b00dc015831f00f212f400580a3065a174c19fc3eb1b3e4f648838da8865b0c7c2da80370a6201e401585390a9617845f4431f806e16d40b4848d016905a60b485d3006e00ac1f985b5016a01dc1b38347070505a601b8169044202d20b4d231018b0f2c05a404f9d3645347d1402b809e02a4005838f0055014e95886fd03a21b9c0cd87b680570c7c01585b50c3600dc02980c50bca0e943cd821f047608844778ce10b32013c0168169035606dc9cd82090286239218fc04f0152002c015861b0b6a03142f283a5065a0e3c18f432d84fa1c6419687670c861a8a18fc0a3001600dc0298221043e00ac30d85b5018a179447783a519c21664027802d04760c7c0d581b7273608240a190a711b10c7e19f8615063d0cfe9378264863f46f40be88e485eb0a2c1a1833f10390316015803700a6013c0dd80c500160e3c0b4c61b0016028c0b4854d1b4905a61b1835b02d200da062c00b071e0312179d50b084d0316051800b006e014c110802b0c36087c47781c5018a0bc43b540c591de142c0c280e111c5013e01b8053043e00ac30d85b5009e26a45bc81b70bca0e94267806b11de0af43b3876f21ae002c1c9818511c9013e01b800b00a6087c110802b0146013c062839311de02d42da861b0bca0e943cd8ce124f216641b1818302ee063c3da91cd25ca413c47293170c2a32cc9378fc2818b013c01b800b00a60884015861b014616d42988539038e17841c980b500f20fdc3f4852b19c218b408086bd1f5e11e4212874b286e02bc012404f8146002c015861b006e014c110804f07261664062932124de0c32062c0370016186c1c9821f0442028c06287670ede435c12240c5806e002c110821f0c3623bc1c980b50b320314178d0d718d5040e2258098818b002c1c98037043e042409c404f806e014c11080b507ee00dc02985e10442031401b802b0c3619fc00585b50c5a1c4c96f8053038e06cc1108425016a542c027879080a700ac30d800b006e179c946805302060bc429c80a9211609a2178c103006e00ac30d85e7251a0eb42da924119c2002c3bc83030e264b7c029811f28fe028c054810104d218543b7838f05db00b4012818b04fe49ca134d2e106a1040e01b802b0c36179c94683ad0b6a4904670800b0ef20c0c38992df00a6047c081835f036b0e3c0b4c02d031249ca08fc02d040606bc404939a820700dc029802d0056186c2da924119c2179c005928d06061c4c3bc83cb075a51fc0518811036a09a402480290596033408b9444819b01bc7558ea725b63aa2029c00b0056186c1c98be8805700ac0568053015200aa029c0a30016014c01b821f180a16d406683c70602040c015818f0306037c8a983b108d611a43ed834725be05a404e825b1182047c27b8f4e82d3) (ReplayFast.packedGroup 6 0x16fc051800b0056006437d8049020e176409641078146002c07e85bf0056006437d8049020e02d20b0c3c70b6a17a401b85bf0146002c01580190df623bc184816906aa1a2430085fb11164ee43f140fd8b7e028c005802b00320124011803701fa087c2ec85e303720c0416b812d01521e82096c30111de02d41aa8069191903f607e80a90b7e028c005802b00320c0402490730a1e05ca07ec0a30016012405a80fd020f0c0447783550f3903f62df80a3001600ac00c80fd0632058405a910d0a1e16fc051800b0056006401b85d7009241cc2da8069020e18047ec81a0820f07fc016907300c601940c890c100c2185c47a86e70f96041c1b340fd8a1e00dc0b080b5005a008c0e9819d003e16fc051800b0056006437286f70bae0124839910d02ea1804034812d01fa06866608c870e6a04b20bac5bf0146002c01585b5068e0d9c32d841d084201943e341618092008c2df80a3001600ac00c80370b6a460405a802d03fe04040b086750e02193c35985650c19058602480a3001616fc01580190dca1ab428780b520e644347ec845300c201940c84101a30216d40e985170f6d01260518037001616fc0158019004601242ec801120f205840179487232a3eec03b8add020105a61aa8bdb0e662f7a080d1b5015a04f41c994e70201058601b816107ee01e401185bf0146002c01580190092176400890790b6a05a40f58301093a02a40b9c39317c62fac39f8bd282d300dc1fb85bf0146002c01580190bb2004483c8fbb0b6a1d5c18c80a9072609945c08aaf0ace45ec06e4161806e008c2df80a3001600ac00c80490bb2004483c80b5005a073c28b8161060223bc1328bff06aa2f5c2b78b2a82c300dc00585bf014600ac00c80490bb2008c05a85b50eae0e3c0168fbb00da062c2158fd91959012601180370b6a027402441398e02143c7ec86b308a502761e594ae8093008c051800b00920274054839324de0bf204ec0490046002c01b80a3016a022c10f830111de09941aa8ca3194e15cc5ba408b805a16d48c085e9232a3eec1d695070dce1eda024c5bf0146002c01593430031008e2df80a3001600ac00c80370b6a14c429c85d10bba008c1f9854b00f201240b987c4809300dc2df80a3001600ac00c81c10bbe16d42e885dd0a6214e4011854b003e072c83c83f30c5a1c74264820300921c0427f90ab2219012637d831901ba20e2011c00b009205cc01b81bf0b7e028c0158019013a17442ef80ad0116008c3718139019a058403480f482c31e3c1a2860e81eb03d44774121825a048422941399b224aa469f408b8146002c2df802b003200dc04e80ad00921bec37280d9019a04e4783808a82730364165808a819b17442da922f019a0ed431640cd823e4b7a024c00b071e0122057d0770b21008e2e885df00460ccc12a408b81ba0332024c0490b6a00dc00585bf014600ac00c85df0ba2022c04e8539015e3f4c4378fa4815f0b2401240498b6a002c2df80a3005600642e8808b0df60124145802502010126051800b0b7e00ac00c85d1013a02b401b85b50382022c0de86e50df648bc31683b502020364012943705da49cc057817d00920b2c0b0409d801616fc051802b003217442ee8141013a2de40b9922f2166183a04ec5b5006e002c2df80a3005600642e8808b0bba050404e8138828316d41fb852b0f4618b209cc3930ba204e43c786b3245e0d3c84b828b05fe00947e58f8d1e1e3e945858f5282730e4c05a91b5259a04f409681470962048639b8c8c813b16d401b800b0b7e028c01580190382174404583930df619340808025051648bc1e6862c811742d483d827f04fa48bc0d04049866a0274414804589ea13bc7e0402b9a5e367200cc00b0b6a00ac1f980450032186c38b879b0c5a49e43ef886680330b3400c40479d363d140908fa28033002c01b85b502720124045802b008a17b410f80a907e61dc42f284c9005a00640d59119217642a414686170aca19540c787dd00c616ca00cc5b50016012401b8139011600ac02285ed043e02a41f983470ee200b43cb80150032011c1b38bab052a11bc0c791110a3104e604580a90092022c022802b07e616d40568175068e005401b85390a6200b400585b502120e3c3cb410987e607fc0b990bb0e9a185c38f82dc8093022c054800b071e04240458037001600ac1f98045005a0eb409c85db075241041e3816907e616d40bb818f21f64d943ee85fb0e3a42a402493b90282196a0b4c02d1f761e5a09cc5b50f36179c185821f2232014a084c3ad006e022c022802b00160c0c2f086890e3e1c7496f811f018b0624216408b808a00ac0058037014616d48208397018a1324084848d0bca17b410f904506b602d4295815d27aa11bc0c7808b224d0426062802b027205a2062c037008a00ac1d481b7018a04242ed815d05a2063c8b54109806e06dc1e3800b072e0114820802b07e6028c084926f0bce087c17841b782d200dc015800b06061c7434492df07e601142e981090e3e0f1c1d483972082028c0db827f06ba009417841b782ba0fcc3da818f283a47320d1c19d03a104e603c84bd001600dc051833e821316d4267404580560fcc00580370b6a011430d87170ed61d9c3168d610c1a13f499087490aca190c327838f206227fc42c91bd0271011608480a90212)) (q (ReplayFast.packedGroup 6 0x16fc015801900461bc42da80370c36014c04e806b007200b437786c711de012488b80650e8a0e3c48e826717d205e40c2851709a2033c65c84b901c2288a032c0a3001616fc015801900461bbc2da80370c36014c04e86f10d8e23bc024806b007200b403293ef0eda1c649cd838f123a099c5f48517217a181c2f182090f7d01ae03285bf0146002c015801900461ba44ff403980ca16fc051800b0056008c30d8019019a1814005839300ca16d45bc85bf014600ac011861b018a0fdc03582bb055e0064378803700a6027436e8859019a1bbc36388ef01ea06e40d58049072601e413390bd0caa00e41c989f111de061417783ae819b2de43338741057a25f480481e30c1d019606680230c36019430240cd8b7e028c005802b003200dc011861b00a616d404e80650de21bbc36388ef00920e3c93740c58b6a00dc011861b00a6027405a406580a616fc051800b0056006401186f10c3600dc2da874100ca00b406283f70c1a145c30a81d0818b00dc0298065005a16fc051800b0056006401187410c361ba499086a303a209fc13e85170b2102be0918e6680cb16fc051800b0056006401187410eaa16d401b861b00a6027437886ef016a27e43e08c050c2a0e4c03281d70286429c044ca8b14f20b8c54e4065905e0194043c07f1d51019696d914d1d55014e005838f0146002c2df802b0032008c30d85df17d101267dc8fcb1d5a3f0c23084e702561212011c037004601240c191b4809316fc051800b0056006401182fb00921bec0328079097a014c04385d901520e4c82282fd17d62f942b98b2c810f002c2df80a300560064032804900f212f4029802307ee0bec2da80a90726022c17e40658b7e028c005802b0032012437d8023006e019425e800d003e022425e85bf0146002c01580190bbe0e3c44740658b7e028c005802b0032012437180232a22021c0328301071e002c2df80a3005600642ec82fb015e17f40b08264815f16fc051800b0056006417d85b5111e2fac5f7849d0e662f8a032c5bf0146002c015801900921bec01180370ee21b8ca8882fb0b6a02bc04283cf018a42ec88c860f051a42f432a844d071e01940c789f0818b00b417d838f004a1e5c7878f8d0066458a057c771072641140128264810f16fc051800b0056006402486e30046544437d85d105ea1dc40574049809202a401b85bf0146002c0158019009201e407d80cd00460fdc17d85b50726021c04585d90bae0314295829d028e199c5bc816908de04b207dc0490152002c2df80a3005600640248053006e008c1fb807905f616d41c980870116175c29587db054603162ec8011061e07aa045c4cf24dd014e2e885dd0281012601185bf0146002c0158019006e01241f980b5005a03ec02981ff018a176407e830f062e1a2404540fd8bb21abc8548ff321060c5a045c02d0dee1b941878359044e0b72029c0fb005a0fcc02985d90bae0482029c02d0b6a1e6c045830b00a6007c0e840fb805a0fcc2da85310a72177c2e8862d019a338438e801f212e0c3c08481ca819b16d429885390ba217742a54049806e008c05a8049031e07fc15a8fd901f5031615a80c5043e1abc88c834302ea183a062c5b502024604187879b06c9012602480370146002c2df802b0032008c05a830103fa00b417d808b043e1dc416b8b9b0f3e159432790828093028c01b800b0b7e00ac00c8023016a174417a80d900920ad406686e506c901262df80a3001600ac00c85d100460bd406c85df006e031405a402f83120e82011c0fd014a03f4056803701fa00bc011804900ee12f42df80a3001600ac00c83cb07e616948da86ad0b6a08840e9851703360044839809d07262de4823823f259a185c1b589f081fb01242df80a3001600ac00c80fd097a0e3c44785d9123903f607e80a900160e3c2df80a3001600ac00c80370046012407e802d020e17642eb812120e60cd42eb85d90b6a2fac5e9888f0e7e1cd45f184bf17dd04861f985b50022073c33a8347003e06742d28542820f03f402483f30b7e028c005802b003200dc2da810703fe048410f87b702eb42f40b9c6430c9e1c02090c00b071e008c01b800b01fa041c0ff802d0202012401b81ad0b6a17a41d6922107e63384051800b005a16fc0158063299200a406d85bd09b20b1c0c280dd1565041e01b85bf0146002c0158019004601241f980fd020e00b4045910d00a60054855838f19ed014e10f85b51002014a083c5b5216a41cc13e88030e22219a07ec04907e6008c2df80a3001600ac00c80370b6a0e4c05a807901fa021c08385d90bae16941b3846f0242199c5bc8147025a05a62ec8643216e05865f28beb0ada2f9a0a3c2830526083a096c65b277215742b394bb24964f52090c39317023eec2b393d4820f00dc2df80a3001600ac00c8023009203f41f985b519c249bc133866716f2079c85e94bb0caa190c3278701043e488492583f327aa18241a840879f723f4c043840681fb41e485a90730cd2200c00887010bc60a72024c03701fa46d409e803701fa16fc051800b005600640248147020e02b407e4107a59a0884839817281fb16fc051800b005600640249073004616d407e810700f20fdc24e8301025a1764054907307262de49178120825b028c00585bf0056006403c85b507ee12740b0410781fa) (q (ReplayFast.packedGroup 6 0x14e02380a9008e006430c85b507ee002c2df80a300563384083805280cb01147da84e91f6d014e1c88fd90a1e32fa023c0470032186401b85350b6a01943ad8f8500a6064c25e8365001a007c5d540538b6a00dc00c86190a6a01941e385e5001616fc051802b00a61d6c0ec80c480cb006430c85b500ca0fcc023879b006e4b24051800b0b7e00ac29a80850e2e1c7404b823b20720d9414082b5055a0adc0338fa9215e063c88887c680cf060c0c78066812f18642da83f319c21e6c297853501fa087c19b837b07520384008924b039a10fc05f815909b206340714065803200dc96485350c32011c03280970016028c2da8259015e1d1c04285bf0056014c374852f0dba196c04e83b101820452057c065008e096400c8037259214d430c80970016028c2da812b010a0ec40578207013a428c37e8115822a05b42b8412b868648ba090c39129d1044e9e088ea82130ec4a544107848e1faa081c12f08f900962b580248203246417c40fd8a6a1dca06ac68d01a903ee5b6801881eb11bc8e240d38f1a034a070c2ad0935035e1e387e2819f01c49c940cd814e172205dc4f124ad02660ee8198812f16d410f87490dca4604035d511010901960238037003214d496486190146002c2da8337258617941d283a9010a1e6c670903921ae01943a8806b040e16842ab809d012e1bf406b8112812f00b40d8820902cd01ae02385b5006e006430c85350bca0e9404280a3001616fc01592c9066e0ea43cd8ce121ae01ac0e6814f013901ae01b80190016186429a8047066e16d42f283a5010a40e4a154065a1ae40e418591190dfa01940c1806782ee0cd40a894f680cb061c089809c80a70a4c04b4047806e006429a92c90c3216fc051800b005616d40578207242e011c1e385990eae1794371805307e612f480d885900fe30147598e8b1cce0d5416288d680a7028c0058037003202bc96480470b6a14d430c8207242e14bc2df802b06da0272023c019006e186405782070b6a011c02983f30e2e219c30286bb07e600dc00c85350c32485c29785bf0146002c015869700ca1d5436e902329a5019600c8619229d014e051800b006e006405792c90a6a011c3a48619040e485c29785bf0056019438990d700a61ba432d809d29ae3ebc0334053806e00640578535008e1d2403290d70e261c64103861900a616842ab92170a5e4b242df80a3001600ac93c900b013a535c0a7829508560b04135806a80cb028c0058019006e14d405782070c32014c96480470e92485c29785bf005616d43b386d1111a1ba40328099013a03040a993ec813300dc00c92c90c32028c00585b510ce0ec404e94d700cf030404c40538032186401b8535015e081c0238749242e14bc2df80a3001600ac2da869700a6161c03387190e261d0432d85e524f20e9405d861080cf006434b80a3001600dc29a87490c32081c90b852f0b7e00ac6a6860f074a0ec4195865b01760a3403340bb847e0a44033c44b0175014e02380190d2e1a6c30c80370a6a02bc1038749242e14bc2df80a3001600ac2d1855700ce0a3438c844b00a61b7432d80cd1f5e02ea066c0a3001600dc00c80c5a592027205dc61508561bf42134067840e00b4805927280a716d400c8619006e14d40238749015e1a6c2f283a500a649e434b80a300164b2410392170a5e16fc01588670d8a196c033809d80fe05ba033c0c110f1011e051800b006e006496485350c3202bc103802d0b6a011c2d4809d00ce0cd406280bb0d661c0484193e303a2178c00f84c9097e050c8538118817742bc1f980a3001600dc00c92c90c3216d4433828d22220d2c239807f01763a9a062c0a3001600dc00c92c9015e081c29a8619008e16a404e833500ce0fcc2da85e50752031486b871f0e3a03340aa86f90222036c0c284d8819b01fc7458ea91d36204c73340c5806e006430c80a300164b24681910c80cf3f64287910d08a6347403386b3245e04e47d4828d0c8a4a7a04ec019006e14d405782070c32028c00592c9043e0cdc1cf831924420c1406e8a5a808f006401b85350c3202bc1039217005a4b242df80a3001600ac2da80c5013a1c4486b85e5074a0ea48cb86fd03a2066c3db8587237a0afc0c5817d20161f7438388c3008d027601b8019015e14d430c809d0cd2081c8cb86a1217e09fc13e91bd047e161c3074047808e237204ec0370016006429a86190b6a17941d28d6123fe219c98f809d006e0064051800b259203148cb8fd90a1e21f460240c58a6a186410f8049066d02ee05d8ea8815f00dc00c92c90169027613e828d07e60ea41a584490d41025e147823f0541022e03d8faf06cd01ae960865a80cb1f0442c9057051a0ec4060810280a708ec475828d02fd01268cb9013040a004201cc6190b6a0a92011c047025602ba00cc5bf0146002c015801900461bc4377861b006e16d4029809d00723f0c7d293e51d5900e601b80a30016008c30d85bf00560064377803905f61d74032838f00a616d404e80b5005a1d1c024891d04ce07fc85d868b0a2e021435d84d10306439c1d89117012e4b9406e40658152002c01185bf014600ac00c80390e8e16d430d83f7006e18b404e82fb0dde0e4c045830c809300dc01680a30016008c30d85bf0056006401c82fb21461e7a01cc0230c3601ac30280a30016) (ReplayFast.packedGroup 6 0x8e7ec850f08a5006600c92c30442008c03680648047002c00c8535006e0f1c2f2945907764b0c110802b066e02d41038023012e037c1aa8d03078e17946548cab0e5e326c0c2919700a61bf435593c0806f0064961800b0442027401b80650f62090c0c78045008e19bc7ec8c2e813b00649618221066e002c036809d00cb0194886409d812e1ec41218355008a011c3378c18808f011c7de40459b2e011420140978426365c602406d803200de96182210a6a00ac05a80238716012c0cb802d040e01b4a7480eb22423fd200cc023296e00dc01183c700320cc406f8089878e0eec235846925be179201bc03700cf002c846807f244a3b6a032cd971f36461479040378046002c01b8d0312021a2439086510c82193c21983f9078e002c681853d28b217940d981c70e4e1c843289189069e0bfc1468901016a012c0d3405390c20722026c8910d22329c5d28249186d00de01b891904b602d201bc00b006e02d2023cf1f230a3e6201cc529209e01ec1b34037923200ac81e9079005a012c0e885450d3a43641c28645103100be393872104fa190434f402b874a0eca00cc21f003200ac017921f027e18fca14402f81b2365c6c491851ad100ae00c9477043e179c29c800b00560f1c90f813f285214f41df91ad12c60e3c01b8359016a047c0174037843e179c1c7800b25d60c9c68181bf286e3fbc7f28ea11e6900ae00c9477006e00ac1ac821f28ee02d4023939b005a179c0d78209037e14e4418835900164f1c2f38183064a0b7c328916f031e00e2023c02b06ba51dc00c80b506b206d201cd4f7021e3392015c21f28ee006400585e70a7200ac13e869f006e340c3058185053d00de01b8300805751dc00c800b0e4e00ac6818335006f365c3c9402b843e179c29c869c803351dc10f924100320df444f804b0731006610f85e70a724dec00c83c7243e04fca1483bf235a16e4254841f00560d741ac817b0df2458416f849f064900ae193849f009602d2011cfd90a1e03ba00ccfd90a1e04d2005c0a30016006401b85350c3214bc2df802b008e004c011871700f216d4282815d0fbe53f43864023803200dc00585bf014600ac02392c9004616d430c801307ee338408380a9009a00e42f184c9072203740a18ab28073013402380130152008c2da80190c3200e401b83f7001616fc051802b19c2041c964839100a6446403281cd017a019a029c00b014600dc00c804707ee16d42df802b0c3233840838013015214d42f283a907220574964802329d2168c8cb86fd25624f54304916b009e063c0c288e316b60372026c04701520064005861907222fa201cc3f7047a1a0a011c037003203f41d485350a5e002c2df80a30056186410f804707ee0dec19b80130b6a338410080a902ba0e4402494e90b3e0814011871f0c120592011c3f723fe138411e843f1ac9004e00585bf014600ac02980230dba006430c85b5008e0fdc67080370a5e1ba432d92c90a6a1d240098353020e0804054836321ce421402680bf0312038c21083910a56178c31c87d2804716d400c8619006e14d40299279001616fc051802b008e1d241fb80130f36338410080a906c6439c842804d0306063c05092e5209e008c81c86090722167a011c047009a006401b853524f2002c2df80a300564b243a4852f07ee16d430c8ce1020e1d943628391009e1a5c472865b017e21d2009c0470152002c2df80a30056025c01186e9003218642da804707ee338401b852f0dba196c29a874913f2041c96480130e2200e42f1852b084a022201cc71104020fdc2978039040a0734842804d01420e447fe859e80731c441fb91951f764c148c5863914b5004e011800b0b7e028c01580970dd2006430c85b5008e0fdc67080370a5e1b7432d85350e9221644fc810725921d4c8ff80390bc614ac212842100260226090806580f207340268356802701e434d8587009e35940268013013e038c0be8639011100e600c8037001616fc051802b008e4b2429a80230e9218641fb85b5012e1b7442c8ce1020e00e43b68391009e2f4c5e5818505ca294a01cc0190c32011c1fb80230ea6161c5f44023808e02a404b804707ee006401b85b5001616fc051802b0c32338408392c90a6a00e404e90af221a019401186b3245e435c03090830dbe005c9258c050bc614ac23c810d030a0cf2011c00b0146006402385bf005618642da83f719c2041c0328097006e01e4297853523fe114c11e809f030a1f0401185e30a560f0423c810b021a02f40e64023806e011c04b80190c320fdc8ff823d0f824b2400585bf014600ac2da8ce1020e01942298185013e14d49108a5b0222008c043409d808e0fdc00c80370b6a002c2df80a3005618646708107043e0e440af4039812e011c1fb8019007216d400585bf014600ac03c861919c2041c3348587013a1c041e085e317d1027600c8097006e14d410f8048812f011c05480190c32014c01b800b013a1dbc1c894e9040a025a04ec0190c32011c2da805313f200dc96183370a5e0fdc00585bf014600ac03c8ce1020e080496485350d361a5c1c8804f052a013404b876b27d21c4c32d80bf00260d5c47285a30c12462a04bc047001616fc051802b003218642da83f719c2014c4fc803704020a5429a85e507520cdc08392c9030a4b94033d04f05cd))))) (q (q (q (ReplayFast.packedGroup 6 0x38d4032912f1eb9019604180651fce027c1e4846d096a041a071ccb727a102be1038b5881372b340d24083813602040418e39122a3c82041c0af0136020403280230a16020c6f593cb1dde025403b83c9027a4c0c1098ef9020e3b844988f0901c64f5c78f40e38a5e15541f780e322561edc234832881c735a46b3921d03e2106c76c8384812b0204061408380ca026c01180e301de4c0c083810b006a0f8404a823101063d02085ce0d062a37ea083c13d0792142c23682db22a61bac35340ef922a38149c78e0c80af0a2414380570811038e04d807f01b324546eb40af8136008c04080d907c202ba06ccf1b23a63be2057c0ef167a00d43ea409b815a423405780650a1602b4040802301b200b4103807f1cae040c1c58b590312274c071809a820702b48a28ea681c74a4c829842f032e11a41d284b481b302bc05680e3015a020403f80c58f523a9a061c07f1cad02be056807f1d7202b49ca406580464a04011808100ca3c741f080af015a38d401a80c5012902be032809f80fe3aea046c3ef276501960508065015e020478b89151c5d01960118461010202bc032808d013e37ac7908ef90b5e474c78d89311e121394241848123a2045c36386cf1e3e084c10e836125f20c8c1d582c323f6450a04fc02308c202bc1f080c301b2040c706803522be3e644b8809f0129040e2d782310432001413740d9815e008c081803504de0362081c3df1c49030e0118081015e03bc59e80c281df38cc8e98e0c811b0204057808d1bd63bbc0fa93a71df1023601180af011a4e3c8dc8e0c811b38140468f6c81d7090c61440d9a28a3e22057c0ad00cb02840328023010201fc057406580ca0286940802280cb019406c80a101c7491c03f8e7b23b23af2050c06501b214fc69b807f1d7239ec0508069199103660328023005a038c1038b59031610ac03f8eb509ca338a067c0d9019d038e03f80e1a72a3ae2032c023010201fc0328dd6813f16ac04f40d98bee12dc8f740c78ede07a43b640c584623e5a061cf1b011a3e5205fcb5516ce0b8c5ba40659cae00d403240bd83f6093a00dc50b0de6006a01bc153059e00da057ce571d4e00fc032c0651cad028e03f8eb481431484947409d863a06a2046c03504dd01961378e8c8047019404680af0046019404e80a3014a02848e98b3d1df502be056809d80ca01fc04e40a3810248cc796409da466025a011c0650046023604092331e5d008e032809d00460294046409f845e450a046c09f011a48cc9128f30811b48cc2e083c9027a3ccc779850b2606386c77d85af0802170c36384a922a60eec7728e2d2285008e0328081016a0234923807f0045027604e8065276a48cc79140a1a46637ba04fcd9703dd0276052806500fe20da04bc0811cb502366cb911680cb02048898f19015a2454718402f8e1613b43958cf1278e42940178d1c809b08cc1284045a8b21c8435e8366804730042004019808a006401180a52225008e00c804500fe02940058022808b01fca908045003202940ed8e8c808b4a0400c800b014a3f5a00cc045009a1cac6d680191efe002c7f093011f2501360228065011a1c2c337872b001601341098355012e4cfc0638caa812f30e49e38c18809b1cac005804c811b0194022800b1e3e0f840568e37006a458c7cc4067a6023be2032c04500ca019c03f806da6023a32033c72b032a547400c4065808a002c7eb40458e56002c2df8d2f00320114a908067015a019470d806d06aa02347798def03ea094a046c235049901b69198f3080cf002ca9092251fd2423c7984065827a0f2c37d82230ff24dec2f385b90952040c046404d8796088c29e8c06808b002ca90937500fe3b3a011d3751d9d006600c802300ee0f2c8da92cd044251dc0c1812f027a415c0268e23008a14d48c083c10d5a1302022c019004646d409e9477215e088495f804d02fa045c966804500c7095c5f940458d8e185483980450cca0f3c2008fdd0ac63f8a026c02328ee00648da83cb001604f4857818304424b3485280530d0e19a402691aa8047008c033404d8a6a2462024ca5b178a0ba45e740238032008c37d83c7016a002c8528049009a01a4031802b04b2063c0c1817722324e1c4c0828d0a6e0d5ca8480c3083e1292026c0230092006437a86fb078e02d4016800b214a013429a94e90b420e2c1fc80650b9e025c1aa806d0ee2428c0d1856880db014c47e849c80cb0b242f485b70ad10136011804900321bec05a802d001642940268259031e060c0bb877121464e1c15885370bbe2e6c19c806509ee3d6c75c406595a631e41748c56809b002c00c90a50046012402984990df6090c0268355192d014e22980530e7e1cdc682405388a632ac3998ca68093006437d80b50c2a0124103907280931a1c05a802d0032002c0328535009207442e7801f033a014c7d540658dea1a72011c023031205dc0c1818f0032096403290af268e01b488c828d257e4a7a036d0a3268e3f64036815115a501b600590a50bbe14da032c00b00324294011818f043e0d7485180b5073e42d429b4023801600648528023016a00b400c800b0cd2019429a82070092087ca7085e30c2a1c040e886b7003e0d9c029c05307f101969a1801880a742fc5ac4047a7be411a022c66902c500de09881108057323466a873519b1) (ReplayFast.packedGroup 6 0x27e05681148133020c03f80ad026a02b402c800b24661bfc38291d31cb9020e032802d0026002405c80c3027e026492380af0716090c074818b00960c442bc809f01050266061807f002602b472b8e8d1d4e02649a491451d6d0266056807f1d4e0b8404c8eba818702e403f8013015a395c74680650012084c04a8ea701863af407791451d6e1a9407b40ef8012004c056807f1cae3a3405c821300ca02540618243040e08c423d822b0c622c94395850b176603bc5d784af0b1e165c27c8bb517761ebc3e688728187002c30f8ebb04f23afa05cc07f002602b47468065001202e475c81010426030c8e98eba8187002c06141018a1602b475c91d31d76002c1e386ef1d7a454c07bd3d71cd103be05681031d6d02561c58207005a02bc0c580e902fa012c2bc80ad279e004411583c70bb221242538095095103ae1e9810e81b7036c318809f878e027a06dc6f301de4a4c3b481970e36414a025c04b25da50042fa911481870f1c377850b014e087c9a492d9096a4a6c8c4846b08d24d9c3b4868725bd027e10f86fb183d020e01680af031205f40c58171040e012c0568009014e18c404180ef2526227c0cb900b20a6119c984408384564f3c008800f013a163482d90d720ae1da2032c065002602b400480a900fe027c06180db0106393c74280eb0c4a4dd474340eb815a39d474292071d05020e00480ad0152027c06180db010603ac9808e6081d7002405480ad013e030c06d8083046203ac980838b048602b407b9349044a2eba07bc0ad0da503ae00480a9015a027c06180db010608c41c5824304522eba041c0ad1d2e476474a862501063a6206dc783244a3a12061c00b248e030c9198e5d23a6397a061d2331ca102561d89053032d0196054806481074dd474b406580fe025405680090186020c31280ad00c9020e0418d971cf24e3c75740c380fe02b404fce8d1cae39ec9c78ebb0016456475e4095815a02a403f81151d1a395c73d8ea71d724e3c1ee865d1d76002c75e406580ca02b46cb80951d65004e05680a9013e004c03f80ea814748cc138409fa76a004e056801280db4ef44c488ae802702a400980a31cae01b4061800b101e090c04f821f08562ec2061c0a31cae0024009872b017218c4923812c80db028c061800b00da3af2061ce7b271a3aea051d14d014502e631a800b0c65004e054801300fe3afc00486251d76187c75e8e57240e3a32009c0a900fe3ae40098e571d7a013680e80050e1e3a32009c00b272a3aea004c01321fa01340258009002600641f6889f0152002c39580b9018602b41e3934909fe119c10982430cde0d544598c190b4a0d9c2db862f087a036c0168aa903060eda06dc2251771030e056807f1d6a01340048013003213cc05480b9018619bc1f6800b0e56027c10f80db032e0484992839e81b7213c0808c02813f3ad4279809e818702a4061804d0026002405c80db00fe00641f6838b25da151c1f18b311d19036e39585768173002400580ad1fad027e10982eb2849013602680ad015201fc08a409587ae1012026c0130012006404f934904260d54054800b012a3c7c0268ef8813f00240058013013e365c056807f1d520ff4758409f815a02a43bf8095801202b4005807f02623a9a004c00921fa004a004c0ad013e0254048800905c201fc74682310b5e40ac75c80991d4e0e2c9239202813316bc118807107ba3ffc8a2843b0746442494186b101ee2dba004c0130e56084c1aa86cb00fe04e468f8eb9028e3adc06d8e690172046c0a08071007e3ffc9f984370012171c2e182f7095a149404c40db89fe11b40998155270e036c92383ed2891036e0998155270e525423684ff0256036c35c943909b1051e68f8eb9228a05067539247275e3af209cc72b0e063ad465484f319de061c1758aea8143118c2434013815a004c050800b015201fc09ac39d0801047e9da8f288143004c05480a100fe48cc72f40a1802601fc0548115246610041ce9247014104566cb882481d748cc72c40c5a7de5132009c0ad018a004c03f8ebf01d6045c08a84671de9045617586f10a0a002c75e80a91cae08d475a842b048630aa075c01300fe3afc06280eb078e141437791531cd24d240058ebd0152395c11a8213279a3a32075c07f018a10ac054800b1d7a395c11a80ea81c31dac3b78f5926420532062c013015201fc75d8e571d7e141406280e11d7a08d409a8115023e119c1f681170426046c734815521ea4e1a08ac0a9022904d60548e57046a3a9c01f932c823f0d84379876b0e1217da062c0a91cae031402583ed01c23af411a8135023e119c949813f00364c24537930b21960e1208fc0a9023d04d605480e11d7a3aec2d680c507da084c9d88eb508ce4c2481593851d7239ec1c5802d015e081c976818902fa4c2c47940e19d76031492380e0826340bc75e40c581520312096c7a71d4d04ae2338155292a454c06d93ea802702b40094121805a02bc121818b184d01b60368e7a802702a403f81210046004c600925d2466396a090c07f00463afc05480131d7a3adc72b811f078e142c377915320d239a208fcebd1cae08d408ac42b01d5043e1eb942682171ad43b7410786420c8c10f827481df0e941d884b481431d6472e40839b2e3a2a032cd971ca9008e05080230102020c78e809f015a)) (q (ReplayFast.packedGroup 6 0x11d496041878816002a0bfcb41001505ee207800a82eb0264264416fa04e002a0b6c61d001505a6312863681e31924078416587ea05920b3c0972321058e2f8800508f608d4026802f0a06058c8af8243085630a4613862b09e6378a0b1c005009a00bc281823508f617c48af8ddd048637448e98ddf0856309c61484f30c52378a0b0cb93286a2e320afce81167a373a067c50d1bc502768148dda81330f14005409787d2002a049c8ab115a11443f7406589f60342017d15f02810016002802f01620304004915f01ed00be0028e59012e00140598130800b013401780b1027a019400291b50125001605d80af0f8600142c481068127030c980810680cb245409e8065012646d40514093825604cc1f180ce80cb053c2f8809302660194817810281270f2409e88490d8e418c087402f805e019c28483c3009a17c40498dcb013a396c4988e5507ca0e1c87f80991cc5027628483e7278639541c3922d1cbe1f0c002859a8127457c28483c30be2024c6ed902f1baa0f941c390ff1bc6026638584ed1222011466240938a120f9c0499349245a0e1c352809881270f9c11a83e31bbe40bc6ea838723ea151c9e980928047008c04e415980460baa0a8c0230cdd053e0118d16829b008c68c41478046084a0a2c0231d7905060118dd68273008c734413780463a3209ac0231d7d04ce0118e348263008c75a412d80463ada095c0231c6104860118e36823f008c770411b804637ea08ac0231c65043e0118e0c820f008c77c410380463892080c0231d4d03de0118e2e81df008c70240eb804639ea074c0231d7103660118f1e81ab008c78c40cd80463c6a061c0231ddd03060118f16817b008c6b340bb804637aa05cc0231cad02be0118f1c814f008c79040678046395c06c804d81660022017c02f009a019c0588e59012f24546ec402f809a02c40268067005e39748af8ddc805f00bc6e58e5100ef08cc05e402f846a029c1f28509078617c48af93ab1bbe025c0578ddb00ee00bc6f140778dde454c03b40af846a17c49a482431166027c5dc80990b9e454a04bd3ab1bbe342c11a85090786025c6e68099269246c46ed40a7814e397448a8ddc814f029c6e591471ca9029e8ee915f1ba9019e059804d804601340048e2f22be3c5a026c023009a02b40338f1b22be38ca033c023027a02b403391b50cde029c05e8dea814f0f8c88f8023015a38d49038e0c80cf008c05380671ddd028e01180a2814f457c01180ad014738149808e0c809b008c72b80230099027e1f6846706cd02662f88dd30176030204bc07b08da03348a9409387c6024c80281450e124efa011c02307f60022046c6ef0a16128a03bc0af1bb5008e9198022805b0fcc053402381460fec0408023005a030c200402d805a01dc051802307f602046f992251bea4ed46f683c9077216ac04693851bc9023601680a307f6020401193b51bda34349128df501074c0c04c402d8146008c1fd808100fe372a00bc0171312448c0468398804748cc051808307f602040119281227a3cb2011d22501460fec0408023005a020c04f80970026170420083d31de63ccc9818e1b04f23bea04bc3fb00fe4a0404b409fa5023cc2041c02d0046028c1fd8081244a027c05c84ff08ce01dc1e4813d01060ee205cc0a307f6525a04fc4ff08ce365c04f807f1cc201dc1e4813d06ce020e25485ab21bd00b601680a307f602049da863a805b489405183fb0102365c04f8023023e4ed4785802d0aaa10ac87e80e71e56187c6ca817113f900b6792839922ee147c0fd8033276e15d2011c0a307f6020401192811e5d008e05183fb244a4ed434a80811b2e008c79b8d731b66119c0168083079212d405c402d81460fec0408e5f244a3cdc06a802d01ce52f206ac3fb0102454405cd0fd1e71028e05c922501460fec00580eb1bea423c71f40b9a44a0fec00580a301724d2406a40b9a44a0fec00580a301d637d40748e21017203bc6ff846d026e38541188ef5049a392a077d22507f6002c0518e2101d637d408d8e1504624f3205cd22507f6002c0518e211c7e04a405c40eb814a03a61fd800b0146489406dc07f1bc103569408e44815f46c46e640a380fe028c05783fb1b2e48942df9233014a008a057c3fb0016365c9128eb081470fec00580af014603ac20040a381aa028c2df8d2f07f6002c032c3c700ee0fb423383670b6e169409e84ff1dea18bc87b806481ab02bc912807f07f6002c48a8e60815f02941fd800b244a01fc9bc80a30b7e34bc94080af1d9d028e1fd800b01aa4ed405140d5a44a01fc1fd800b014a1eaa061c3d707a637ba060cdcd1ba2378411c93cc817737dc08d8dcc817302ec71f40af845a437423383c707ea01e41b385b70b4a002ca5a843d069a46b4391913f0482483c0f6866d01aa097c31285a0814f1c5c30f860c813f0fcc1f68f1281330f2409e8849248a13fc233807707e643dc296808303bd02568e88e9481070f2403b83b90b760fbc09e924509fe21240f8852d087a0a5a032c43d03e1012e13e810680730b643608038805b3ba40058ee680473c4c0058f10801f2d6c92780c1001e4654169944a80271cac30f8022801302a403f8065005a004c00480a70106026404a813f013e491c057838b01d2062c0c4804b0d1616042bc855901b6402a04ac009012a) (q (ReplayFast.packedGroup 6 0x97408640ef81120e52070c07b01af050c1a4408986ce007c23b86c30d7a050c85380851a06073a01cc00f0166002a014c42b00160fa41e2816d0b6a1434a5380b3007214bc195853501fa179437480c7011200a41b3408999c201b40a18088818f1d042c381988113338403690a708f210843e393df03121edc063858b11e500e600583c50166529c286842b072a3e1c01c86e90dba1bc400580b30a1a0fa40b685b5015a02240148192811333840368143011102b6374800b07d205b42da87410d46061c6b094a08113338403690a708f210849de87c70f6e062482380c711e501b67d78475051203e494f40399f0e10ac00583e9078a05b42da81950bca06fc10f8539038e06cc389801f005301ec0a190a7104d007e670836700da1edc1bb8029081208da00bc00f00160fa40b685b50122069400b8071003e00e405686e3044a05fc2be8089033102b60b681b8807316d4005816d00e20fa405981a5072a00e437a80a180160fa40b685b5044a05fc0eb85410f6e19541944039801605b42da80710371007e00785b5001605b41f480b3034a0f142848091003e05f401c83870a6a179437184a1092a02b40b7800d01421f1c225828d05221c94051c23f030d00e6007816d00160fa400f817d0166069428485b5072a03ec01c86e3094221543e34089a15a1c9201cc00f01f6002c0b683e9034a02cc1ca801f0306045c2da83c503be142401c885b00de086a01cc16d032a002c1e285b50bca071c1f48ce106ce022408483770811007e007800b07d216d41e281df02da02cc0d28509012200e4371806b014614d4056800d003e028485580d6815b05b42da800b07d233841e2836702ce04242348491051203e42c3929e81470244007800b07d216d41e281df02da00e4371806b01660694284839501f63e1c05680a301af01fc10d40a382da16d400583e919c2028c06b40ad81f60e540b6808d2156028e07c81b0807314241e293fd0bca00e425340a1a32e1eca046c16d0b6a002c1f48ce1078a03ec04690ab01120d9a046c16d0b6a002c1f48ce1072a03ec7c390ab01ad01c628483c528c21bec09f93fd0bca00e62349368802f003c005816d07d2069405985b5078a077c2848ce1012206bc2cc86ef28fe04fc0c1817d037e08943b787130e3214d429c86a3072a09ec13f808925be08fc04681930836024c11880e127b63a22007c1e10162003c01c8133006a1f0c099400f83c202c448a8009001e03bc0048162801f005c0f0800f0012053c04180f7028e1b3c215812900e2028408d4071825e454438181e4801f00240f08017029e020c007403787e6187c38b86ed024251ba007c13b25f20ea410e800901ee053c0a6842b00e214bc007811b023a2952007c15525ca00dc0e6800e80e300241008114802f245400b4039815a078200bc1e1002e02b4038812b01ee0f8423080a30745005e0f080ad0256005c8a28102802f02b409580170072046c056846507c207fa01cc3ef015a0f2409e921920b6054c087803926064e3c0774201a3a6043a0ffc3d1021d07f63d6829702d601920f8cce92686339a0f0c91503c107be1e183b883c301fc0f041ed8c4252941d5805483d7429c47941e183c207ac6ef41e183c207ac6e885af0462474c6ee862103da37645ae91671bb6378c2818f011baa43aca5241ed8a120f0ca52900d1ba907ae05981e1922a01fc004814080ab0fa42aa80551c3100be03d802f0a75077e03d846d06cd077630683752571076e00583c502da16d40bf831b0bc9076600583e902da16d40db880b043e06520ebc6710a2a15020e9c4c3099a1f1a0e7c8d91c450726299907b054e1a820dfc00b07d216d40b6860d078a17943b587650afa0ae442141bd8a6a177c8d28bbc837308940ca41b78c5a1de491741b5870e0a620d8c00b07d20f140b685b506ce1274084849127e205ea0d7c00b078a1664377850709521fcc25341ad91e610545518a6b049229020d5cc2704922e320d4cc95082a325a0b1d38f021d04866b090c080cb0f0c1a094bf00c9033e00389150241028e2d7810e80b33ebc5d0402f88ea11dc96f9220800f01fc0d4800709ca0244051847b0be210ac1218235184e039c0c589cc800f00bc05880a300b2001c0d540a3805e02c401781a908f6001c04885f10856028c2728163046a090c6e88c2703b6033a0b1c0b3005d028e0598dda805f457c004802f000e05040958235014646d409791b10235028e00480a2812b039c9b1402f812a02c4017409580fe06a40b18007012a3b320b1c07f02c606a42d6800700e223e40d5d15f1bb506a6048807f0009069628483c3082d058e059802f805e00240b1915f0265058e048807d000a001c0b180710b5a23e20b1d15f025500be004807f005d001e0b180b1034a058c026915f000e051ca3b80a2800f02440b1807d000a457c11a847b009a17c42158129000e046c0978a66800f457c003810e834b058c058804d22be04cc026809102c601f4002915f23b203bc0d28147043a08d423d85f10856069e1218bb0834b02440b1807d276200120b1c09100fe058a0d1c00b002506861ec91f882d3142c0b440f18ca203c2046c3c7011904261dd81088133026492d40fd813203f204bc0970ea5067604c8c5a8333025c6a6419781324a320cac0992461064e04c91b2831b) (ReplayFast.packedGroup 6 0x70403586ad00d901ae1e2819109c622741b3845f090100f6014800f00160f14059801f01f6005c23d842b07d216d404889a9011201ac04d814300f60d9c01384750079026e048800f002e11ec00f8029001605b405989a901f60224035842b07d216d410f93550e4a0a3413e90ad01da156c2a08645005d022600583e9078a05b42da95110f364d54013821f01c101ae07d806b044a177c0b685b500160fa467083c51f0e14e40e281b3038e03841b3802701120a141a6817b1f5e138c85381ac80d7177c3c7821f06424d5433c827504fa1c9201ec28d04fa03b4017c185253d00a600f8029002e11ec01e90af001e00bc0bf816d0b6a002c1f48d61030e02cc07d842b0122089411f828d04fa2de422380ed26c24ac43e3841106fd00f6014800f030e00bc0bf816d0b6a002c1f48d610166007c07d80170122087c0ed820d218208fc146827d01da1f24208926f1d02025c8dc8020805f00a4007816d0b6a002c1f4860d1ac2061c059801f01f6005c23d8ce10122177c0eb81c10f0a00bc0358143010a00f2035c029001e007c00b800b07d205b42da80910dca0274035809a813b003c0b685b500160fa467080290c1a075c2ef80b303821e1437292df1ac2061c00f80fb002e11ec2158091063208fc146827d16f203b4036c1cb02de1084036409b82da16d400583e919c218340eb85df016607043c2802f1ac2061c07d803c812f11ec2158aaa807b11ec21590c1047e0a3413e80ed0322138c2088ab305aa339c6588f63147a00f2014c00f02da16d400583e90c1a156c00f80fb002e11ec04881950052025c1124099830a05ea04bc00f02da002c1e285b50bca0fa4306855b0122005c23d801f01f600a42a086790c8a35840c3842b263e021411f8321051a09f4223907501da01b60c287c6805305b400583c50b6a17940ca83e91ac2061c6708539038a087c070931f010a08fc1b38d03050a3ebc0ea82451c45007e007800b078a05b42da94a7003e00a42c980c70bc900a6007800b078a05b42da809702fe179437882250122003c2da816d00160f141f4801708f6143400f8c1d0052025c2f2829b0de21c4c04d806d23ae5104a6b818080db007c007800b078a529c048816d07d216d400b847b085614340598c1d010e025c3db858b0a5e179437486f100521c4c67087c701f2242432d86fd00da109a04bc01708f610ac007800b0a1a0f14059801f183a021c04885b502da0fa4a53857d0f6d021e14893df2751007e007800b078a05b42da8091003e1794056800f02da002c1e285b5003e179437486f1294e02cc1ca801708f60244050842b00160f14a5380b3072a00fc0b685b50bca1ba436e86f10a1a0fa46708f87010e18443db827f0336078c9de832904e60744210800d0325021e14d83950856157c1ba81e90f8e05f407c90470cb606340f5403f80160f14a53850d02da025c3b683750a21007e007800b078a529c05983950a1a005c23d842b02da024428d803f0e26021c3a0866b0bde1a8c0ca828104f609fc00f85410caa111c9438033229a057c04c805f1bb9026623d81f7013a13940b0401f82da16d400583e919c20f147c381b3038e4b7c00f87b7003a00541ba82f2810f0244007800b078a1434a5380b3007e0e5400b847b0856021c0cb80990dd2028404c819702da16d400583e919c207043c2802f0286429c06b86110f6e09fc0cd91a281af0a6c2af837503d21f1c82388f2810f1c4c00583c50a1a0fa40b685b50bbe1dbc1b081770312060c3e3898921ae043485388270cc60d9a01fc16d0b6a002c1f481bf007302b4014c0850ed9005e00b803f001e002c2da816d005206d41f491a1010d00a601f8029002e003c0b680fb00720834084948d16763e0c8148e40814710ac73e8dd903f22e4201fc029002e10ac007800b078a1434a5380b3007e028c37880c701ae08940bf406d8536162c2a881e900da050c0f540d7801e002c0b685b507d202442ef857d0f6e4f7c03140a3801614341e294a702da16d40ca85e50b26042a01fc029001e002c1e280b3294e02441ca803f0de21ba4050403f801e00a40b68091032a08940b6800b078a16d42f294a701660e5428683e906c21dbc335854103861a8a014c017001e002c0b685b5012200a401c80a3036a021c01f91850f86383a051c091001e005c014803901de05b42da800b07d233841e280fb021203dc06b817b030a03c4937826716f2079c91780a281e3177c84b8653078200bc853882281af005c048800f005200e407780fb021203dc857842b00160fa41e2816d0b6a0e5419480d70f6e0dd408190af01e2429c2148667208e104494f40f187d201ec1e0908310b210443e3904702e20aa206bc16d00160fa41e290970a72194c1e080f101ad042648a8e3c81ef003c00b842b012200a401c80fb01de1b9400583e902da16d410f817f036e070467086f70a621e1432d802f021203dc0bd8179030a063c087878f157e00ac16a410f93f6052a07bc0f706ea00741de84268213002c1f4816d0b6a1834856934a81ef003c10f817f00160fa41e2816d0b6a02441b38109084210941bb849f00d603dc18e81038822103207bc78f2676061a077c16d0b6a002c1f48ce1078a06542f2821f0a6a14e429881c7038a06cc48c80e106ce03bc0bd818502f2131c7d782611f5e)))) (q (q (ReplayFast.packedGroup 6 0x378a00fc00b078a05b40b5817d0a0616d40f780711f1e007c2f284a1126d007e29a8149044a018a00ec091001e005c00680150016140c60e816d078a53041f485b5003a1e6c0bb8189003e10ac3e380210aae49d40bf85e506260d94857910e8043003c0058503183a05b41e2817507d216d40cc861103a608bc1b38827201a037200fc0651f1d0076048800f002e003400a800b0a0630741e2816d016605d41f485b5003a179400f842b0042429c16a80fd0dee014c8558031004a015c9ef87f70a95008600780170122003400a801f0856007400583c502da02cc28194c107d216d408c8021004a4f7c013858b0f6d009e98288f2804302440078017001a00540058503183a05b40ba83e90b6a061c6b0837300523f2402783071ea9007e005816d0a0605d42da81ef00e201948558f8f1c4605c407f401d80160f140b680b30a0653041f485b50afa066430890ad003a10ac01293df047d0076005850302da0f14a60857d033216d40f7807101a6034485581bd1c450056005816d0b6a0fa438b80850c090036007801702ea003400e802f001e05b400583c50b6a00742f2817f001a10ac00b8503298202cc1ca802102ea00540c4831303a6429c4138192802b003c00e800d0856005c2da800b02da0f1428194c101660e54010871f0122007c0ba8015004a4f7c023802705aa13cc11f81ab0351009e08c8429004d00960c8902d0f8d0056007801d02fe003400b800b078a05b4059850329820e5400f81750212005485382d5043e1a44106948d17490076006842b002e003c2da800b02da0f1428194c101660e54010871d0122007c1f48ce1003a045c0be818303a61f1c0c9843d06ea42ac30887b7033e009c14381e325be21b4a518488803b00342158017001e16d4005816d078a140ca6080b3072a008438e8091003e05d41f48ce1003a06240e987c7032610f41ba8827125a18443db82d521760a1c279886d25be523200ec00d0856005c00785b5001605b41e28503298202cc1ca80210e3a007c0ba801d0bbe19c484b8025006a00ac16a84f319c500ae08c802b004d00d69fa800b078a05b42da820d26463e1c18e878d0a9500ae479860915c5009e8a68ed4804b003400b800f0b6a002c0b683c50a065304059839500421c7400f801d212e177c9fa842b0e3e05d41f48ce1002a0b54855836703a654641c193df208e52345c5401d801a10ac007801700160f140b680b30a0653041ca801f02ea06544d4801d157e0b542798d1c803b0034007801700160f140b680b30a0653041ca801f02ea042400a90a705aa087c348807f0145005608c819e801b005c00785b5001605b41e28503298202cc1ca80210e3a0fa4670809103de01c400e800d02fe179411286f51f0e00540b584a11f1e03d41ba865b050e1eda00ac00f0b6a002c0b6807103de0f1428194c100421c7c048801f00ca3e3c9de817702e208fc855824b0126388c0928216801b003c00580170a0600340be816b1f1e05248e385df00c50036007800b0b6a005c0f7800d002a05b41e28503298202cc1ca80210e3e024400f80d100ca1bd42ef8f8f250e4ef42a0878502ee05c411f808d012601fc10b40218a060fa430681dd06ea10ac3e381710f9d007e00581fd0e2e10ac01f4017801e002c1e2816d0b6a024400f8021002e009401387e50bc9009e00585b502da06d41f481c8804b002c1f483c502da16d40c381991ac215ec2f294a12025005e007816d002e11ec1bc801f004a1e3c007800b004202cc2da816d036a005c23d842b0122009c015800b07d205b42da808702fa1edc3e3927529ae00be0ed8142805702440078017003e00840128185004f002c2da816d08f610ac1f483c500561e6c49b80268057002c1e280b30b6a05b40da842b07d2104404387b724ea17949178061051a09f4a624025801e002c2da816d07d20244042800f004a00bc04c4025803e003c00585b502da0084012801708f602440c383e91ac200a4015802f801e002c010816d0b6a007c0da8017001e002c1f4816d0b6a10441b98053065d00ae017802b03a900be007816d156500a60b6800b078a16d42f2817f016603f4860823f051a09f4a4780ed0b5210443e440258042003c0cc801f001616d40b681b5002e11ec1f483c50a6a15f40bd8179030a062c0128225033a42bc84b84450d6e0f0435c811104d900960078021033215f40bd8185031e002c299853502da16d41f48d61030e02440128215047d00962ef931f009608fa010c01f002e11ec007800b07d20f140b685b501f60084014817f0bca00bc917829b051609f4856834d0aca05cc10f81db041602cc1ca817b004a138c1ff8127035900be007816d00160f142da801708f6007c07d8021005217940bf83e90122061c6b094c702e6087c86180b3072a00948a683fe8053002c1f483c502da16d40ec862d0ef203840134021801e007c07d801708f610ac00583c502da16d40598029007a1794917828d04fa03b401081db215e00ba010c00f0b6a05b40058029003e0f1401e85e5245e0a34059827d01da2de414d806102fe03ec00b847b0322104493780970042041401a821f00be3a0201ec029001e002c0b680b3003e03ec00b847b085616d41f48ce1007a065436386b3245e018414d8671051a0a1413e90ad16f203b42ad81d70cb6) (ReplayFast.packedGroup 6 0x19c0068085000e01840188091005e01ac01c806d0c56140487380c52762022201cc031012213cc9dd400f801a02140188091000e0184007806d0d924eba007c00f00b200760188091001a0104042400f80ce18ac83a806f07ca0e1c1bf8033005e01ac28084170752135c38d91610d36016c07289f0801b019c00380610062024400a801d00da1b24006808703da00c4048806709c6140c2fc8058801b019c0188091001e140c006400f800e01840188091003a01b43648067002a0fa401c838d00de0004279805909020e6c231800f24b100e600e8031002a019c310806d0eee024200ec067002a02cc037850d006202440f68087126201648a880c9011900560388099000f010c04285b502da019c0188091000e0154043804702ea0032003c043010a16d40b6806707d20f14003806500d205fc10f8089002a023408982c5003a23841b3401d800e010c042806902fe087c044803101220054046812302da019c1e283e9003a044c2da85e500e200e403d866900ea060c214407b808602140b685b500ce0f142f286b7077a001c0bf821f011200c4046806b005e0fa408987010cb6152c21080590a1a019c03282c50062024409180b300de07ec5b18a3b16c205ac2598af4807316d40b683e902e6533c2808717007100560038043010a01a40bf821f02da16d403383c50bca01ac01783e9003a01c4018809100f605d41b383c100b2005442c80751f5e3e1c000808680eb001c021808502fe087c044816d0b6a019c1e285e50dd219d4334806d06aa02fc6538573194501a602180850b6a019c1f483c5000e00bc03585310a72022c023c007008602140328031012205b40468047032a087c04482c52295011e0188091011a118c3638094803b001c03383c50086021403a86c702da00c4048804701360074043800100b252440348394803b001c03383c50086021403a816d0d8e011c018809101361bc404486e90b6a00bc0358f87003a0c1c046409b80e201b434881f0812b047424340758b6a05b40ca81bb0bc9011e018842a8087010c03885f100ce00c4048804700de07ec03a806d0c520194121823323a22d146148c2100b243142808c37185e1154516407580620244023806f008602540384047806202440218071000e019c03a8629008e01b42798691013501d6018804300e201d4043854900ca17c41198243185230cc67c856080eb17c4033838900bf090c91a8064808717c4033862700ca090c119804300de0e34610404380ce01942d88075006202448e8805907ce140c60e808707b64dbc1d1843508c649840464041a3a20192018c47b0062019c001805f00820fa402183950349026e20984151981011e990934d2066246420991bc8087010c026806e8087010403880e7008e01b4348804300b213b422e404780ce010403883c30c46141c1ea913d00dd010e03383e9005e01ac27d80430c464f7414b87ad0e2e10f40bb81dd22621bac3b5404380ce0194020807100da1a44021805f12f212f4023405f808201c4032816d008f474c030404392c64d0c8e3404180ce11ec00280850786000c03780e70a1252947d88086801f1d0c046400d80020162003c007010e000c037803b00be011a003c0410122011c001806f00ce0f94003838700860f143138c1d001a003c271818f00da0164230805f090200cc363837f1c3210d410884570d1e340a021c061008e4e3c0324007800e011a020c047008201c4021809980c2474c0324043808e0104001806700860834037807103f214240b6817b01960264377947f037e089438c909f003604fc1b09321064102660b6807100da03ec59d404388f600c2020c0670a120f0c1c38969010a4c040324031800a0212003c07103ee148c9058064800702cc03340018062001c21c83d909ca1184452836f034212ec22b845909020004001804100860cec354865f0556253420c87990a2618f204bc47b002d024e9078016800f001c6954091800e3962046c0071c9902260038e52810f001c72a4085800e3982038c0071cb901be0038dca80db001c731406b800e34b2032c0071ca101860038e5e80b3001c72d4057800e0362029c00701a9013e00380cc8097001c0614047800e393a01fc007018100f600380bc806b001c05d4031800e349a017c0071a5100b600380ae8057001c0534017800e005a014c291051a0a048f48164804f001c0834025800e11ec2f880168043149c2e2401d80f6016200bc01d002e03042158021023e0364004812f0176039c01280af276247640a380c3043a05440d34025a36a4af406140218012032405d401d802e03048a680b8802f007403f8016803b0074040401f926204b200ec01d229a007c05281450012050410f80e7019204e409b91d1025a3a9495580b6803f02940a280eb260204da00ec0a5003a0564004814101ce479200ec0a502b201ba00bc0a50261003e28194c0801b18a4286922a800f24540068007009a036c0588009019e0036007800b0162003200ac29b01090036007800b07d20f140b685b50122005c28194c1001a00542c38593005a17941539012802b05b400583c5298203ec38b80ad037d0036007800b002e140c0b683c5298202cc0ba83e90b6a02440068015003a045c0be8183003e10ac0a180fd03b615f40cc81d306ce42ac0378e872372)) (q (ReplayFast.packedGroup 5 0xc00c4027a55204d2002c0030009007600e876080430f1c8bf8447258e1084010400980120112000c0f300010096040800080474b74000402180120d9a00ec15b000100561f8800080270144000401181ce283a006c0ab0001002603c800180020072003c04d004100160be8ff520a611a425240018162000c004800100ae001c05a4001802a0004002803f001a00ac005802d0022004c0fa804b2606051c13c8026802700540008005007e003401580132606098c0a340138096002c01693a7004d00360d1804f001600b48e98026800b009c001800d005600140058013009e474c016400d8006014c002800b172e00b2002c00d000a01fc00080b100ad008603f8021000202ac0a04021814a02c4008c009006900368a680008007004400180b100220034001c001229a000a006c011004e00840158011001a00b42d7916700050086008800700ae0034016802700420ea41d5803723a6013a010c011001a00b4013802102764be49c7804a80430044013800d005a000c5258146803b01fc000400380fe0044001803f01620002001c01100fe0004058801108ce13fc1e4813d09521b1c006803d004e000c01685af00ae020c010804a802b0024a3140118156007403f8017003a02a405290dd028a050421a801126de0402008c0230022007403c80512632020439183c70029008e00e822d002d00460558025028e0fd400e80170a0a057471580a50022089486b80230312060c1b1874b0e9e018c8d4804880470fd400e80ab002e119c984815d014a00940a385051c56435c0088225004609dc0128011263a0294112850525ee018a011c02317a205f404784a100c500960ae801d0156005c0528011027e1bcc1b092932692038c995401181560044017905d004900460178025002205742828e8f003a191c01490c6802300bc012801d002e417486586770ce619ec04083f508ce4c240ae910b0a0a007403c83c7227e027c06f80110b961dba017c01d01260202012c50502ba482400e80ab002d0076055800b010100561fa85a4801f0294006c0050162002c02b40078be2025c001400580fa00140588024800701f40024001801a0214003806100024eac0384001801e01bc01880910006021c000805900ce0e3400a862b00da13cc2818156802b019c007806f071a003402f8084801f00c40488003010e000402c800d010a001c0308067007601cc046850300ce0f9c00680850006021c1ed9261086a0dc2001c015001e10d4033838707ca00bc035800300de007402c804100720e0403680330c56140420b83a900ba07cc98485a70d364582020c00f087a110c2a98559086a) (q (ReplayFast.packedGroup 3 0x92000c001001a0092000c00f00fe001c00c801b0c4e0004001801f0201000600c801b02da004c00a8001000a000c0c2802323d20082002c01b0032000400a86270c4a04d40b68145078e000c004812d0e16001427680108037006c00680e88037003409b801902da01dc0a24019801a0064007802900fe04d200cc00b00321bec1e380270006006c09f9293096a4a442858169261a11ac3b5801d0e51009e1b08019801a00640078147000600b200cc00d005612bc00781470032142c013402b805600340a3800f00160f1c03f814522a604e49eb8136805b4aa4096402b8dde00ac711800d001e009a015c00d0053) (ReplayFast.packedGroup 0 0x2003400b800d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36411 : (runProg 6 (evenMask 217) (s36411,get4 s36411 0) p36411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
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
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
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
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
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
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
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
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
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
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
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
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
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
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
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
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h8 h10 h22 h24 h34 h36 h38 h44 h56 h72 h74 h80 h85 h98 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u44 (R u34 (R u10 Z2132 10) 34) 44)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u162 := (R (R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38) u42 42)
  have u194 := (R u162 Z3632 162)
  have u195 := (R u162 Z3633 162)
  have u197 := (R u162 Z3635 162)
  have u199 := (R u162 Z3637 162)
  have u201 := (R u162 Z3639 162)
  have u202 := (R u201 Z3756 201)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u198 := (R u197 Z3854 197)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u134 := (R Z3375 u198 198)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3417 u200 200)
  have u141 := (R Z3441 u193 193)
  have u146 := (R Z3495 u202 202)
  have u149 := (R Z3517 u193 193)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3601 u198 198)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u168 := (R Z3690 u196 196)
  have u169 := (R Z3697 u193 193)
  have u172 := (R Z3726 u196 196)
  have u174 := (R Z3745 u198 198)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s36411 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4094,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1019,(R Z5027 u42 42),Z1019,Z1019⟩,⟨(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56) u168 168),(R Z5496 u22 22),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56) u168 168),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56) u168 168)⟩,⟨Z2840,Z6795,Z2840,Z2840⟩⟩,⟨⟨(R (R (R (R Z271 u8 8) u22 22) u38 38) u134 134),(R Z4316 u22 22),(R (R (R (R Z271 u8 8) u22 22) u38 38) u134 134),(R (R (R (R Z271 u8 8) u22 22) u38 38) u134 134)⟩,⟨(R u91 Z1381 91),Z5122,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R (R Z2350 u38 38) u42 42) u174 174),Z5696,(R (R (R Z2350 u38 38) u42 42) u174 174),(R (R (R Z2350 u38 38) u42 42) u174 174)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6955,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z650,Z4542,Z650,Z650⟩,⟨Z1531,Z5240,Z1531,Z1531⟩,⟨Z2469,(R Z5865 u56 56),Z2469,Z2469⟩,⟨Z3207,Z7123,Z3207,Z3207⟩⟩,⟨⟨(R u80 Z816 80),(R Z4718 u56 56),(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1814,(R Z5377 u36 36),Z1814,Z1814⟩,⟨Z2678,Z6370,Z2678,Z2678⟩,⟨Z3512,Z7542,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4148,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1140,Z5061,Z1140,Z1140⟩,⟨(R u121 Z2102 121),(R (R Z5547 u36 36) u56 56),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2891,Z6837,Z2891,Z2891⟩⟩,⟨⟨Z352,(R Z4362 u22 22),Z352,Z352⟩,⟨(R u27 Z1399 27),Z5140,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2374,Z5737,Z2374,Z2374⟩,⟨(R Z3101 u108 108),Z6987,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z680,(R Z4578 u36 36),Z680,Z680⟩,⟨Z1549,Z5304,Z1549,Z1549⟩,⟨Z2554,Z6018,Z2554,Z2554⟩,⟨Z3258,Z7151,Z3258,Z3258⟩⟩,⟨⟨(R Z878 u85 85),Z4913,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 Z1885 37),(R Z5408 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2695,Z6580,Z2695,Z2695⟩,⟨Z3595,Z7697,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4182,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5081,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2211,Z5593,Z2211,Z2211⟩,⟨(R u121 Z2931 121),Z6873,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4428,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1446,(R Z5162 u42 42),Z1446,Z1446⟩,⟨Z2409,(R Z5771 u36 36),Z2409,Z2409⟩,⟨(R u121 Z3149 121),Z7022,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z717,Z4624,Z717,Z717⟩,⟨(R u91 Z1585 91),Z5334,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2591 u98 98),Z6069,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3291,(R Z7324 u85 85),Z3291,Z3291⟩⟩,⟨⟨Z925,Z4935,Z925,Z925⟩,⟨(R u101 Z1904 101),(R (R Z5433 u22 22) u36 36),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R (R (R (R Z2776 u22 22) u38 38) u56 56) u182 182),Z6700,(R (R (R (R Z2776 u22 22) u38 38) u56 56) u182 182),(R (R (R (R Z2776 u22 22) u38 38) u56 56) u182 182)⟩,⟨Z3830,Z7782,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R Z4256 u22 22),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5102,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2278 37),Z5650,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2948 57),Z6899,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4498 u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1500,Z5181,Z1500,Z1500⟩,⟨Z2434,(R Z5793 u42 42),Z2434,Z2434⟩,⟨Z3188,Z7060,Z3188,Z3188⟩⟩,⟨⟨Z764,Z4672,Z764,Z764⟩,⟨(R u80 Z1648 80),Z5355,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2641,Z6114,Z2641,Z2641⟩,⟨Z3308,Z7383,Z3308,Z3308⟩⟩,⟨⟨(R u91 Z964 91),(R Z4993 u42 42),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1973 37),(R (R (R Z5464 u22 22) u36 36) u42 42),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2798,Z6729,Z2798,Z2798⟩,⟨Z3882,Z7810,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129),(R Z4108 u56 56),(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129),(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129)⟩,⟨(R Z1036 u88 88),Z5037,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u72 Z2044 72),(R Z5506 u22 22),(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨Z2850,Z6805,Z2850,Z2850⟩⟩,⟨⟨(R u72 Z287 72),(R Z4324 u22 22),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u91 Z1385 91),Z5127,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R (R Z2355 u38 38) u42 42) u174 174),(R Z5711 u36 36),(R (R (R Z2355 u38 38) u42 42) u174 174),(R (R (R Z2355 u38 38) u42 42) u174 174)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6960 u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z660,Z4550,Z660,Z660⟩,⟨Z1535,Z5245,Z1535,Z1535⟩,⟨(R u80 Z2476 80),Z5954,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3211,Z7137,Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4726,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1851,(R Z5381 u36 36),Z1851,Z1851⟩,⟨Z2682,(R Z6420 u85 85),Z2682,Z2682⟩,⟨Z3566,(R Z7597 u85 85),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4156 u42 42),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1144 u85 85) u88 88),Z5067,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z5555 u42 42) u56 56),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2899,Z6851,Z2899,Z2899⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4384 u36 36),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u27 Z1403 27),Z5146,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2379,(R Z5748 u56 56),Z2379,Z2379⟩,⟨(R u57 Z3106 57),Z7003,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u10 Z690 10),(R Z4588 u36 36),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u27 Z1554 27),(R Z5315 u22 22),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u34 Z2561 34),Z6030,(R u34 Z2561 34),(R u34 Z2561 34)⟩,⟨Z3263,Z7161,Z3263,Z3263⟩⟩,⟨⟨(R (R (R Z909 u2 2) u22 22) u146 146),(R Z4917 u56 56),(R (R (R Z909 u2 2) u22 22) u146 146),(R (R (R Z909 u2 2) u22 22) u146 146)⟩,⟨(R u101 Z1891 101),Z5415,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2699,Z6600,Z2699,Z2699⟩,⟨Z3616,Z7707,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4202,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1206 24),Z5085,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2220 u108 108),(R Z5599 u42 42),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2935 121),Z6880,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),Z4446,(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138)⟩,⟨Z1467,Z5167,Z1467,Z1467⟩,⟨Z2416,(R (R Z5775 u36 36) u56 56),Z2416,Z2416⟩,⟨Z3172,Z7026,Z3172,Z3172⟩⟩,⟨⟨(R Z745 u16 16),Z4640,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u91 Z1592 91),Z5338,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2600,Z6078,Z2600,Z2600⟩,⟨Z3295,Z7347,Z3295,Z3295⟩⟩,⟨⟨Z929,(R (R Z4957 u22 22) u42 42),Z929,Z929⟩,⟨(R u101 Z1940 101),(R Z5443 u22 22),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2781,Z6710,Z2781,Z2781⟩,⟨Z3858,Z7786,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z4274 u36 36),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1344,Z5107,Z1344,Z1344⟩,⟨(R u101 Z2307 101),(R Z5665 u36 36),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2973 121),Z6924,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u80 Z596 80),Z4508,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1506,(R Z5187 u56 56),Z1506,Z1506⟩,⟨Z2438,(R (R Z5812 u42 42) u56 56),Z2438,Z2438⟩,⟨Z3195,Z7066,Z3195,Z3195⟩⟩,⟨⟨Z776,Z4682,Z776,Z776⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5360,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2646,Z6140,Z2646,Z2646⟩,⟨Z3313,Z7394,Z3313,Z3313⟩⟩,⟨⟨(R u91 Z977 91),Z4997,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1987 101),(R (R (R Z5469 u22 22) u36 36) u56 56),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2802,Z6739,Z2802,Z2802⟩,⟨Z4052,Z7835,Z4052,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4122,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1041 u88 88),Z5042,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u72 Z2055 72),Z5516,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2855,(R Z6813 u85 85),Z2855,Z2855⟩⟩,⟨⟨Z300,(R (R Z4332 u22 22) u36 36),Z300,Z300⟩,⟨(R u91 Z1390 91),Z5132,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2361,(R Z5715 u36 36),Z2361,Z2361⟩,⟨(R u44 Z3069 44),(R Z6966 u85 85),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z668,(R Z4562 u36 36),Z668,Z668⟩,⟨Z1540,Z5265,Z1540,Z1540⟩,⟨(R u57 Z2490 57),Z5974,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3236,Z7142,Z3236,Z3236⟩⟩,⟨⟨(R u80 Z826 80),Z4904,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z5387 u42 42),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2686,Z6500,Z2686,Z2686⟩,⟨Z3574,(R Z7606 u85 85),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z4166,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R u24 Z1151 24),Z5071,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R (R Z2168 u74 74) u98 98),Z5572,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R Z2909 u88 88),Z6858,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4404,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u91 Z1423 91),(R Z5152 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2388,(R (R Z5758 u36 36) u42 42),Z2388,Z2388⟩,⟨(R u57 Z3124 57),Z7007,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u80 Z700 80),(R Z4598 u42 42),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u27 Z1564 27),(R Z5321 u22 22),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2574,Z6040,Z2574,Z2574⟩,⟨Z3268,Z7165,Z3268,Z3268⟩⟩,⟨⟨Z914,Z4923,Z914,Z914⟩,⟨(R u101 Z1895 101),(R (R Z5422 u22 22) u42 42),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u37 Z2716 37),Z6616,(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3763,Z7711,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4220 u42 42),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56) u152 152),(R Z5091 u22 22),(R (R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56) u152 152),(R (R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56) u152 152)⟩,⟨(R u44 Z2230 44),(R Z5615 u36 36),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2940 121),(R Z6888 u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4460,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1477,Z5173,Z1477,Z1477⟩,⟨Z2424,(R Z5780 u36 36),Z2424,Z2424⟩,⟨Z3179,Z7030,Z3179,Z3179⟩⟩,⟨⟨(R u80 Z752 80),Z4656,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1603,Z5345,Z1603,Z1603⟩,⟨Z2621,Z6085,Z2621,Z2621⟩,⟨Z3300,Z7365,Z3300,Z3300⟩⟩,⟨⟨Z933,Z4979,Z933,Z933⟩,⟨(R u37 Z1959 37),(R Z5452 u22 22),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2790,(R Z6718 u85 85),Z2790,Z2790⟩,⟨Z3862,Z7790,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4288,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1355,Z5112,Z1355,Z1355⟩,⟨(R u101 Z2316 101),(R Z5671 u36 36),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2977 121),Z6929,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z621,(R Z4520 u42 42),Z621,Z621⟩,⟨Z1513,Z5191,Z1513,Z1513⟩,⟨(R u44 Z2446 44),(R Z5849 u56 56),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3199,Z7089,Z3199,Z3199⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4690,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R (R (R Z1787 u33 33) u36 36) u163 163),(R Z5364 u42 42),(R (R (R Z1787 u33 33) u36 36) u163 163),(R (R (R Z1787 u33 33) u36 36) u163 163)⟩,⟨Z2656,Z6158,Z2656,Z2656⟩,⟨Z3339,Z7514,Z3339,Z3339⟩⟩,⟨⟨Z985,(R Z5013 u36 36),Z985,Z985⟩,⟨(R u101 Z1997 101),(R (R Z5473 u22 22) u42 42),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2806,Z6744,Z2806,Z2806⟩,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4136,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1065 u22 22) u149 149),Z5049,(R (R Z1065 u22 22) u149 149),(R (R Z1065 u22 22) u149 149)⟩,⟨(R (R (R Z2086 u33 33) u42 42) u169 169),(R Z5538 u56 56),(R (R (R Z2086 u33 33) u42 42) u169 169),(R (R (R Z2086 u33 33) u42 42) u169 169)⟩,⟨Z2886,Z6831,Z2886,Z2886⟩⟩,⟨⟨(R Z326 u135 135),(R Z4346 u22 22),(R Z326 u135 135),(R Z326 u135 135)⟩,⟨(R u27 Z1395 27),Z5136,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2367,(R Z5723 u42 42),Z2367,Z2367⟩,⟨Z3093,(R Z6970 u85 85),Z3093,Z3093⟩⟩,⟨⟨(R u10 Z676 10),(R Z4570 u36 36),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1545,Z5293,Z1545,Z1545⟩,⟨Z2537,Z6000,Z2537,Z2537⟩,⟨Z3246,Z7147,Z3246,Z3246⟩⟩,⟨⟨Z852,Z4909,Z852,Z852⟩,⟨(R (R Z1870 u98 98) u108 108),Z5401,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2691,Z6512,Z2691,Z2691⟩,⟨Z3579,(R Z7610 u85 85),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4174 u56 56),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1164,Z5075,Z1164,Z1164⟩,⟨(R u44 Z2175 44),(R Z5583 u56 56),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2923 57),Z6862,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4412,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1427 91),(R Z5156 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2401,(R (R Z5764 u36 36) u56 56),Z2401,Z2401⟩,⟨(R u121 Z3138 121),Z7012,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z707,(R (R Z4608 u42 42) u56 56),Z707,Z707⟩,⟨(R u27 Z1571 27),Z5327,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2585,Z6058,Z2585,Z2585⟩,⟨Z3276,Z7171,Z3276,Z3276⟩⟩,⟨⟨Z921,Z4930,Z921,Z921⟩,⟨(R u101 Z1899 101),(R (R Z5427 u22 22) u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2734 101),Z6666,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3786,Z7772,Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z141,Z4244,Z141,Z141⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5096 u22 22),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),Z5636,(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2944 121),Z6895,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4472,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1495 u85 85),Z5177,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2430,(R (R Z5785 u36 36) u56 56),Z2430,Z2430⟩,⟨Z3183,Z7035,Z3183,Z3183⟩⟩,⟨⟨(R u80 Z757 80),Z4664,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u80 Z1635 80),Z5350,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2630,Z6090,Z2630,Z2630⟩,⟨Z3304,Z7372,Z3304,Z3304⟩⟩,⟨⟨(R u27 Z941 27),Z4986,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1969 37),(R (R Z5460 u22 22) u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2794,Z6725,Z2794,Z2794⟩,⟨Z3875,Z7803,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4304,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1377 27),(R Z5117 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2325,(R Z5689 u56 56),Z2325,Z2325⟩,⟨(R u121 Z2981 121),Z6950,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z639 u141 141),Z4530,(R Z639 u141 141),(R Z639 u141 141)⟩,⟨Z1527,Z5205,Z1527,Z1527⟩,⟨(R Z2459 u16 16),(R Z5853 u56 56),(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3203,(R Z7099 u85 85),Z3203,Z3203⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4710 u56 56),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1808,Z5371,Z1808,Z1808⟩,⟨Z2674,Z6250,Z2674,Z2674⟩,⟨Z3460,Z7534,Z3460,Z3460⟩⟩,⟨⟨Z1005,(R Z5021 u42 42),Z1005,Z1005⟩,⟨Z2009,(R (R Z5490 u22 22) u56 56),Z2009,Z2009⟩,⟨Z2834,Z6770,Z2834,Z2834⟩,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4096,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1029,Z5029,Z1029,Z1029⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168),(R (R Z5503 u22 22) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168),(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168)⟩,⟨Z2841,Z6797,Z2841,Z2841⟩⟩,⟨⟨(R (R (R (R Z272 u2 2) u22 22) u38 38) u134 134),(R Z4318 u22 22),(R (R (R (R Z272 u2 2) u22 22) u38 38) u134 134),(R (R (R (R Z272 u2 2) u22 22) u38 38) u134 134)⟩,⟨(R u91 Z1382 91),(R Z5123 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R (R Z2351 u38 38) u42 42) u174 174),Z5699,(R (R (R Z2351 u38 38) u42 42) u174 174),(R (R (R Z2351 u38 38) u42 42) u174 174)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6956,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z651,Z4544,Z651,Z651⟩,⟨Z1532,Z5241,Z1532,Z1532⟩,⟨(R u80 Z2470 80),(R Z5869 u56 56),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3208,Z7124,Z3208,Z3208⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z4720 u56 56),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1815,(R (R Z5378 u36 36) u56 56),Z1815,Z1815⟩,⟨Z2679,Z6390,Z2679,Z2679⟩,⟨Z3515,Z7556,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4150 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1141,(R Z5063 u36 36),Z1141,Z1141⟩,⟨(R u121 Z2106 121),(R Z5548 u36 36),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2893,Z6838,Z2893,Z2893⟩⟩,⟨⟨(R u72 Z380 72),Z4370,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u27 Z1400 27),Z5141,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2376,(R Z5739 u56 56),Z2376,Z2376⟩,⟨(R Z3102 u108 108),Z6988,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z681,(R Z4580 u36 36),Z681,Z681⟩,⟨Z1550,Z5305,Z1550,Z1550⟩,⟨(R u34 Z2557 34),Z6022,(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3259,Z7158,Z3259,Z3259⟩⟩,⟨⟨Z883,Z4914,Z883,Z883⟩,⟨(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),Z5409,(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165)⟩,⟨Z2696,Z6584,Z2696,Z2696⟩,⟨Z3596,Z7699,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4184,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5082,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2214,(R Z5594 u56 56),Z2214,Z2214⟩,⟨(R u121 Z2932 121),Z6874,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4432 u36 36),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1447,(R Z5163 u42 42),Z1447,Z1447⟩,⟨Z2411,(R Z5772 u36 36),Z2411,Z2411⟩,⟨(R u121 Z3150 121),Z7023,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z722 u74 74),Z4626,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1586 91),Z5335,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2592 u98 98),Z6070,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3292,(R Z7326 u85 85),Z3292,Z3292⟩⟩,⟨⟨Z926,Z4939,Z926,Z926⟩,⟨(R u101 Z1933 101),(R Z5436 u22 22),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R (R (R (R Z2777 u22 22) u38 38) u56 56) u182 182),Z6702,(R (R (R (R Z2777 u22 22) u38 38) u56 56) u182 182),(R (R (R (R Z2777 u22 22) u38 38) u56 56) u182 182)⟩,⟨Z3835,Z7783,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4258,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1307,Z5103,Z1307,Z1307⟩,⟨(R u37 Z2285 37),(R Z5654 u42 42),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2950 57),Z6900,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z560,(R Z4500 u56 56),Z560,Z560⟩,⟨Z1501,(R Z5183 u56 56),Z1501,Z1501⟩,⟨Z2435,(R (R Z5798 u42 42) u56 56),Z2435,Z2435⟩,⟨Z3192,Z7062,Z3192,Z3192⟩⟩,⟨⟨Z765,Z4674,Z765,Z765⟩,⟨(R u80 Z1651 80),Z5356,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2642,(R Z6118 u85 85),Z2642,Z2642⟩,⟨Z3310,Z7384,Z3310,Z3310⟩⟩,⟨⟨(R u91 Z967 91),Z4994,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1974 37),(R (R Z5466 u22 22) u36 36),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2799,Z6730,Z2799,Z2799⟩,⟨Z3885,Z7811,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4112,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1037 u88 88),Z5039,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u72 Z2047 72),(R Z5507 u22 22),(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨Z2852,(R Z6807 u85 85),Z2852,Z2852⟩⟩,⟨⟨(R u72 Z289 72),(R Z4326 u22 22),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u91 Z1387 91),(R Z5128 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2356,(R Z5712 u36 36),Z2356,Z2356⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6962 u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z663,Z4552,Z663,Z663⟩,⟨Z1537,(R Z5248 u36 36),Z1537,Z1537⟩,⟨(R u80 Z2477 80),Z5956,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3219,Z7139,Z3219,Z3219⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4728,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨Z1854,(R Z5382 u42 42),Z1854,Z1854⟩,⟨Z2683,(R Z6434 u85 85),Z2683,Z2683⟩,⟨Z3568,(R Z7599 u85 85),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4158,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1145 u85 85) u88 88),Z5068,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R Z5557 u42 42),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨Z2902,Z6854,Z2902,Z2902⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4390,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u27 Z1404 27),(R (R Z5148 u36 36) u42 42),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2380,(R Z5749 u56 56),Z2380,Z2380⟩,⟨(R u57 Z3112 57),Z7004,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z691,(R Z4592 u42 42),Z691,Z691⟩,⟨(R u27 Z1558 27),(R Z5316 u22 22),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2563,Z6031,Z2563,Z2563⟩,⟨Z3264,Z7162,Z3264,Z3264⟩⟩,⟨⟨Z910,Z4918,Z910,Z910⟩,⟨(R u101 Z1892 101),Z5416,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2700,Z6606,Z2700,Z2700⟩,⟨Z3619,Z7708,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4210,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u24 (R (R Z1222 u8 8) u22 22) 24) u152 152),Z5086,(R (R u24 (R (R Z1222 u8 8) u22 22) 24) u152 152),(R (R u24 (R (R Z1222 u8 8) u22 22) 24) u152 152)⟩,⟨(R Z2221 u108 108),Z5601,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2937 121),Z6883,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R Z4454 u56 56),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138)⟩,⟨Z1469,Z5169,Z1469,Z1469⟩,⟨Z2418,(R Z5776 u36 36),Z2418,Z2418⟩,⟨Z3173,Z7027,Z3173,Z3173⟩⟩,⟨⟨(R Z747 u16 16),Z4648,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1596 91),Z5339,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2616,Z6080,Z2616,Z2616⟩,⟨Z3297,Z7349,Z3297,Z3297⟩⟩,⟨⟨Z930,Z4967,Z930,Z930⟩,⟨(R u101 Z1941 101),(R (R Z5444 u22 22) u36 36),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2783,Z6713,Z2783,Z2783⟩,⟨Z3859,Z7787,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z187,(R Z4276 u36 36),Z187,Z187⟩,⟨Z1348,Z5108,Z1348,Z1348⟩,⟨(R u101 Z2310 101),(R (R Z5668 u36 36) u56 56),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2974 121),Z6926,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u80 Z608 80),Z4512,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1507,(R Z5188 u56 56),Z1507,Z1507⟩,⟨(R u44 Z2440 44),Z5844,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3196,Z7084,Z3196,Z3196⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4684,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5361,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2647,Z6146,Z2647,Z2647⟩,⟨Z3314,(R Z7492 u85 85),Z3314,Z3314⟩⟩,⟨⟨(R u91 Z979 91),Z4999,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1988 101),(R (R Z5470 u22 22) u36 36),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2803,Z6740,Z2803,Z2803⟩,⟨Z4054,Z7836,Z4054,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4128,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1053,Z5044,Z1053,Z1053⟩,⟨(R u72 Z2056 72),Z5525,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨Z2856,(R Z6814 u85 85),Z2856,Z2856⟩⟩,⟨⟨(R (R Z322 u8 8) u135 135),(R (R Z4336 u22 22) u42 42),(R (R Z322 u8 8) u135 135),(R (R Z322 u8 8) u135 135)⟩,⟨(R u91 Z1391 91),Z5133,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2362,(R Z5716 u36 36),Z2362,Z2362⟩,⟨(R u44 Z3072 44),(R Z6967 u85 85),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z669,(R Z4564 u36 36),Z669,Z669⟩,⟨Z1541,(R (R Z5273 u36 36) u56 56),Z1541,Z1541⟩,⟨(R u57 Z2499 57),(R Z5978 u85 85),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3239,Z7143,Z3239,Z3239⟩⟩,⟨⟨Z830,Z4905,Z830,Z830⟩,⟨(R Z1867 u98 98),Z5397,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2687,Z6502,Z2687,Z2687⟩,⟨Z3575,(R Z7607 u85 85),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z88,Z4168,Z88,Z88⟩,⟨(R u24 Z1152 24),Z5072,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R Z5577 u56 56),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R Z2910 u88 88),Z6859,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z4406 u56 56),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u91 Z1424 91),(R (R Z5153 u36 36) u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2389,(R (R Z5759 u36 36) u42 42),Z2389,Z2389⟩,⟨(R u121 Z3132 121),Z7008,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u80 Z701 80),(R Z4600 u42 42),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u27 Z1565 27),(R (R Z5323 u22 22) u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2578,Z6046,Z2578,Z2578⟩,⟨Z3270,Z7166,Z3270,Z3270⟩⟩,⟨⟨Z916,Z4924,Z916,Z916⟩,⟨(R u101 Z1896 101),(R Z5424 u22 22),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u37 Z2720 37),Z6618,(R u37 Z2720 37),(R u37 Z2720 37)⟩,⟨Z3780,Z7719,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4236,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56) u152 152),(R (R Z5092 u22 22) u36 36),(R (R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56) u152 152),(R (R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56) u152 152)⟩,⟨(R u44 Z2233 44),(R Z5616 u36 36),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2941 121),Z6890,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u27 Z529 27),Z4464,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨Z1483,(R Z5174 u56 56),Z1483,Z1483⟩,⟨Z2425,(R Z5782 u36 36),Z2425,Z2425⟩,⟨Z3180,Z7032,Z3180,Z3180⟩⟩,⟨⟨(R u80 Z753 80),(R Z4658 u56 56),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1606,Z5347,Z1606,Z1606⟩,⟨Z2623,Z6086,Z2623,Z2623⟩,⟨Z3301,Z7366,Z3301,Z3301⟩⟩,⟨⟨Z934,Z4980,Z934,Z934⟩,⟨(R u37 Z1960 37),(R (R Z5454 u22 22) u36 36),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2791,Z6720,Z2791,Z2791⟩,⟨Z3864,Z7793,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4290,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1356 u74 74),Z5113,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u101 Z2317 101),(R Z5673 u42 42),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2978 121),Z6931,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z628,Z4524,Z628,Z628⟩,⟨Z1516,Z5192,Z1516,Z1516⟩,⟨(R u44 Z2447 44),Z5850,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3200,Z7090,Z3200,Z3200⟩⟩,⟨⟨(R u80 Z809 80),Z4700,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R (R (R Z1788 u33 33) u36 36) u163 163),Z5366,(R (R (R Z1788 u33 33) u36 36) u163 163),(R (R (R Z1788 u33 33) u36 36) u163 163)⟩,⟨Z2662,Z6160,Z2662,Z2662⟩,⟨Z3341,Z7516,Z3341,Z3341⟩⟩,⟨⟨Z989,(R Z5014 u36 36),Z989,Z989⟩,⟨(R u101 Z1998 101),(R (R Z5474 u22 22) u42 42),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2824,Z6745,Z2824,Z2824⟩,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4138,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1066 u22 22) u149 149),Z5054,(R (R Z1066 u22 22) u149 149),(R (R Z1066 u22 22) u149 149)⟩,⟨(R u121 Z2093 121),(R Z5544 u36 36),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2887,Z6834,Z2887,Z2887⟩⟩,⟨⟨(R u72 Z331 72),(R Z4348 u22 22),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u27 Z1396 27),Z5137,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2368,(R Z5734 u56 56),Z2368,Z2368⟩,⟨Z3096,Z6983,Z3096,Z3096⟩⟩,⟨⟨(R u10 Z677 10),(R Z4572 u36 36),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1546,Z5295,Z1546,Z1546⟩,⟨Z2541,Z6006,Z2541,Z2541⟩,⟨Z3247,Z7148,Z3247,Z3247⟩⟩,⟨⟨(R u65 Z859 65),Z4910,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1879 37),(R Z5404 u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2692,Z6526,Z2692,Z2692⟩,⟨Z3589,(R Z7611 u85 85),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4176 u56 56),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1193,Z5076,Z1193,Z1193⟩,⟨(R u44 Z2179 44),(R Z5588 u36 36),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u57 Z2925 57),Z6869,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u1 Z417 1),Z4414,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1428 91),(R Z5157 u42 42),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2403 u175 175),(R Z5765 u36 36),(R Z2403 u175 175),(R Z2403 u175 175)⟩,⟨(R u121 Z3142 121),Z7013,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u80 Z711 80),(R Z4612 u42 42),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u27 Z1572 27),Z5328,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2588 u98 98),Z6060,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3277,Z7311,Z3277,Z3277⟩⟩,⟨⟨Z922,Z4931,Z922,Z922⟩,⟨(R u101 Z1901 101),(R Z5428 u22 22),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2738 101),Z6690,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3787,Z7773,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),Z4246,(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5098 u22 22) u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),Z5641,(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2945 121),Z6896,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4476 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1496,Z5178,Z1496,Z1496⟩,⟨Z2431,(R Z5787 u36 36),Z2431,Z2431⟩,⟨Z3184,Z7036,Z3184,Z3184⟩⟩,⟨⟨(R u80 Z758 80),Z4666,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u80 Z1642 80),Z5351,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2632,Z6094,Z2632,Z2632⟩,⟨Z3305,Z7373,Z3305,Z3305⟩⟩,⟨⟨(R u27 Z945 27),Z4989,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1970 37),(R Z5461 u22 22),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2795,Z6726,Z2795,Z2795⟩,⟨Z3879,Z7804,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4305,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1378 91),Z5119,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2329,Z5690,Z2329,Z2329⟩,⟨(R u121 Z2982 121),Z6951,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z640 u141 141),Z4536,(R Z640 u141 141),(R Z640 u141 141)⟩,⟨Z1528,Z5206,Z1528,Z1528⟩,⟨Z2463,Z5854,Z2463,Z2463⟩,⟨Z3204,(R Z7102 u85 85),Z3204,Z3204⟩⟩,⟨⟨(R u80 Z813 80),(R Z4712 u56 56),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1811,Z5372,Z1811,Z1811⟩,⟨Z2675,Z6262,Z2675,Z2675⟩,⟨Z3463,Z7538,Z3463,Z3463⟩⟩,⟨⟨(R u24 Z1008 24),(R Z5022 u42 42),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z2011,(R Z5491 u22 22),Z2011,Z2011⟩,⟨Z2837,Z6771,Z2837,Z2837⟩,(R Z4084 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4098,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1030,Z5034,Z1030,Z1030⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u56 56) u168 168),(R (R Z5504 u22 22) u56 56),(R (R (R (R Z2036 u8 8) u36 36) u56 56) u168 168),(R (R (R (R Z2036 u8 8) u36 36) u56 56) u168 168)⟩,⟨Z2847,Z6798,Z2847,Z2847⟩⟩,⟨⟨(R u72 Z284 72),(R Z4320 u22 22),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u91 Z1383 91),Z5124,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2353 u38 38) u174 174),(R Z5703 u56 56),(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6957,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z654,Z4546,Z654,Z654⟩,⟨Z1533,Z5242,Z1533,Z1533⟩,⟨(R u80 Z2471 80),(R Z5870 u56 56),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3209,Z7125,Z3209,Z3209⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4722,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1817,(R Z5379 u36 36),Z1817,Z1817⟩,⟨Z2680,Z6394,Z2680,Z2680⟩,⟨Z3563,(R Z7580 u85 85),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4152 u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1142 u85 85) u88 88),Z5065,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u121 Z2109 121),(R Z5550 u36 36),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2896,Z6848,Z2896,Z2896⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4378,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u27 Z1401 27),(R Z5144 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2377,Z5741,Z2377,Z2377⟩,⟨(R Z3103 u108 108),Z6991,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u10 Z688 10),(R Z4582 u36 36),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1551,(R Z5313 u22 22),Z1551,Z1551⟩,⟨(R u34 Z2558 34),Z6026,(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3260,Z7159,Z3260,Z3260⟩⟩,⟨⟨Z898,Z4915,Z898,Z898⟩,⟨(R u101 Z1889 101),(R Z5412 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2697,Z6588,Z2697,Z2697⟩,⟨Z3614,Z7701,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4186,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5083,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R Z2217 u108 108),Z5595,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2933 121),Z6876,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u10 Z471 10),(R Z4436 u42 42),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1455,Z5165,Z1455,Z1455⟩,⟨Z2414,(R Z5773 u36 36),Z2414,Z2414⟩,⟨Z3155,Z7024,Z3155,Z3155⟩⟩,⟨⟨Z724,(R Z4634 u56 56),Z724,Z724⟩,⟨(R u91 Z1590 91),(R Z5336 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2593 u98 98),Z6071,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3293,Z7344,Z3293,Z3293⟩⟩,⟨⟨Z927,Z4940,Z927,Z927⟩,⟨(R u101 Z1934 101),(R (R Z5439 u22 22) u56 56),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R (R (R Z2778 u22 22) u38 38) u182 182),Z6704,(R (R (R Z2778 u22 22) u38 38) u182 182),(R (R (R Z2778 u22 22) u38 38) u182 182)⟩,⟨Z3839,Z7784,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4260,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u10 Z1324 10),(R Z5105 u36 36),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u37 Z2291 37),Z5656,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2953 57),Z6921,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z565,Z4504,Z565,Z565⟩,⟨Z1503,Z5184,Z1503,Z1503⟩,⟨(R u44 Z2436 44),(R Z5799 u42 42),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3193,Z7063,Z3193,Z3193⟩⟩,⟨⟨Z768,(R Z4678 u56 56),Z768,Z768⟩,⟨(R Z1654 u88 88),Z5357,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2644,Z6134,Z2644,Z2644⟩,⟨Z3311,Z7387,Z3311,Z3311⟩⟩,⟨⟨(R u91 Z970 91),Z4995,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1985 101),(R (R Z5467 u22 22) u36 36),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2800,Z6734,Z2800,Z2800⟩,⟨Z3886,Z7814,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4114,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1038 u88 88),Z5040,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u72 Z2053 72),(R Z5508 u22 22),(R u72 Z2053 72),(R u72 Z2053 72)⟩,⟨Z2853,(R Z6810 u85 85),Z2853,Z2853⟩⟩,⟨⟨Z290,(R Z4328 u22 22),Z290,Z290⟩,⟨(R u91 Z1388 91),(R Z5129 u42 42),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2358,(R (R Z5713 u36 36) u56 56),Z2358,Z2358⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6963 u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z665,(R (R Z4556 u36 36) u42 42),Z665,Z665⟩,⟨Z1538,Z5251,Z1538,Z1538⟩,⟨(R u80 Z2481 80),Z5958,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3233,Z7140,Z3233,Z3233⟩⟩,⟨⟨(R u80 Z822 80),Z4730,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1863,(R Z5383 u42 42),Z1863,Z1863⟩,⟨Z2684,(R Z6438 u85 85),Z2684,Z2684⟩,⟨Z3570,(R Z7601 u85 85),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4162,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1147 u88 88),(R Z5069 u56 56),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2166 u74 74) u108 108),Z5567,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R Z2907 u88 88),Z6855,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4394,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u91 Z1421 91),(R Z5150 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2381,(R (R Z5754 u36 36) u42 42),Z2381,Z2381⟩,⟨(R u57 Z3118 57),Z7005,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4594 u42 42),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u27 Z1559 27),(R (R Z5317 u22 22) u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2568,Z6032,Z2568,Z2568⟩,⟨Z3265,Z7163,Z3265,Z3265⟩⟩,⟨⟨Z911,Z4919,Z911,Z911⟩,⟨(R u101 Z1893 101),Z5417,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u37 Z2703 37),Z6610,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3620,Z7709,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4212,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R u24 (R Z1223 u22 22) 24) u56 56) u152 152),(R Z5089 u22 22),(R (R (R u24 (R Z1223 u22 22) 24) u56 56) u152 152),(R (R (R u24 (R Z1223 u22 22) 24) u56 56) u152 152)⟩,⟨Z2222,(R Z5604 u56 56),Z2222,Z2222⟩,⟨(R u121 Z2938 121),Z6885,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z512,(R Z4456 u56 56),Z512,Z512⟩,⟨Z1470,Z5171,Z1470,Z1470⟩,⟨Z2420,(R Z5778 u36 36),Z2420,Z2420⟩,⟨Z3174,Z7028,Z3174,Z3174⟩⟩,⟨⟨(R Z749 u16 16),Z4650,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u91 Z1597 91),Z5340,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2618,Z6082,Z2618,Z2618⟩,⟨Z3298,Z7351,Z3298,Z3298⟩⟩,⟨⟨Z931,(R Z4970 u42 42),Z931,Z931⟩,⟨(R Z1957 u98 98),(R Z5447 u22 22),(R Z1957 u98 98),(R Z1957 u98 98)⟩,⟨Z2784,Z6715,Z2784,Z2784⟩,⟨Z3860,Z7788,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z191,(R Z4278 u42 42),Z191,Z191⟩,⟨Z1351,Z5110,Z1351,Z1351⟩,⟨(R u101 Z2311 101),(R Z5669 u36 36),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2975 121),Z6927,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4514 u36 36),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1510,(R Z5189 u56 56),Z1510,Z1510⟩,⟨(R u44 Z2441 44),(R Z5847 u56 56),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3197,Z7086,Z3197,Z3197⟩⟩,⟨⟨(R u80 Z806 80),Z4686,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1765,Z5362,Z1765,Z1765⟩,⟨Z2649,Z6150,Z2649,Z2649⟩,⟨Z3315,(R Z7493 u85 85),Z3315,Z3315⟩⟩,⟨⟨(R u91 Z980 91),Z5000,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1995 101),(R (R Z5471 u22 22) u36 36),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2804,Z6742,Z2804,Z2804⟩,⟨Z4056,Z7839,Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4130 u22 22),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1060,Z5045,Z1060,Z1060⟩,⟨(R u72 Z2057 72),Z5529,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨Z2857,(R Z6816 u85 85),Z2857,Z2857⟩⟩,⟨⟨(R (R Z323 u8 8) u135 135),(R Z4342 u22 22),(R (R Z323 u8 8) u135 135),(R (R Z323 u8 8) u135 135)⟩,⟨(R u91 Z1393 91),(R Z5134 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2365,(R Z5718 u42 42),Z2365,Z2365⟩,⟨Z3074,(R Z6968 u85 85),Z3074,Z3074⟩⟩,⟨⟨Z670,(R Z4566 u36 36),Z670,Z670⟩,⟨Z1543,(R Z5276 u36 36),Z1543,Z1543⟩,⟨(R u121 Z2516 121),Z5986,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3240,Z7144,Z3240,Z3240⟩⟩,⟨⟨(R u1 Z836 1),Z4907,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5398,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2688,Z6504,Z2688,Z2688⟩,⟨Z3577,(R Z7608 u85 85),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4170,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1158 24),(R Z5073 u22 22),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2170,Z5579,Z2170,Z2170⟩,⟨(R Z2911 u88 88),Z6860,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4408 u56 56),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u91 Z1425 91),(R Z5154 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2392,(R (R Z5760 u36 36) u42 42),Z2392,Z2392⟩,⟨(R u121 Z3136 121),Z7010,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z705,(R Z4604 u42 42),Z705,Z705⟩,⟨(R u27 Z1566 27),(R Z5325 u22 22),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2580,(R Z6050 u85 85),Z2580,Z2580⟩,⟨Z3271,Z7169,Z3271,Z3271⟩⟩,⟨⟨Z918,Z4925,Z918,Z918⟩,⟨(R u101 Z1897 101),(R Z5425 u22 22),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u101 Z2729 101),Z6622,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3783,Z7770,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4240 u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z5093 u22 22) u42 42),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2242 44),(R Z5618 u42 42),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2942 121),Z6892,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4468,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1489,Z5175,Z1489,Z1489⟩,⟨Z2427,(R (R Z5783 u36 36) u56 56),Z2427,Z2427⟩,⟨Z3181,Z7033,Z3181,Z3181⟩⟩,⟨⟨(R u80 Z754 80),(R Z4660 u56 56),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u24 Z1621 24),(R Z5348 u56 56),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2626,Z6087,Z2626,Z2626⟩,⟨Z3302,Z7369,Z3302,Z3302⟩⟩,⟨⟨Z935,Z4983,Z935,Z935⟩,⟨(R u37 Z1961 37),(R Z5457 u22 22),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2792,Z6722,Z2792,Z2792⟩,⟨Z3873,Z7794,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z4296,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R Z1357 u74 74),Z5115,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u101 Z2320 101),Z5687,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2979 121),(R Z6946 u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z630,Z4526,Z630,Z630⟩,⟨Z1519,Z5196,Z1519,Z1519⟩,⟨Z2449,Z5851,Z2449,Z2449⟩,⟨Z3201,Z7091,Z3201,Z3201⟩⟩,⟨⟨(R u80 Z810 80),Z4702,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1799,(R Z5369 u56 56),Z1799,Z1799⟩,⟨(R (R (R Z2670 u36 36) u56 56) u180 180),Z6162,(R (R (R Z2670 u36 36) u56 56) u180 180),(R (R (R Z2670 u36 36) u56 56) u180 180)⟩,⟨Z3451,Z7531,Z3451,Z3451⟩⟩,⟨⟨(R u24 Z1001 24),(R Z5018 u36 36),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u101 Z1999 101),(R (R Z5478 u22 22) u42 42),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R (R Z2829 u56 56) u183 183),Z6746,(R (R Z2829 u56 56) u183 183),(R (R Z2829 u56 56) u183 183)⟩,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4140,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1138,Z5059,Z1138,Z1138⟩,⟨(R u121 Z2096 121),(R Z5545 u36 36),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2888,Z6835,Z2888,Z2888⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4354 u22 22) u56 56),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u27 Z1397 27),(R Z5138 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2369,Z5735,Z2369,Z2369⟩,⟨(R Z3099 u108 108),Z6984,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u10 Z678 10),(R (R Z4574 u36 36) u56 56),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1547,Z5296,Z1547,Z1547⟩,⟨(R u34 Z2551 34),Z6014,(R u34 Z2551 34),(R u34 Z2551 34)⟩,⟨Z3251,Z7149,Z3251,Z3251⟩⟩,⟨⟨(R u65 Z866 65),(R Z4911 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1880 37),Z5405,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2693,Z6570,Z2693,Z2693⟩,⟨Z3591,(R Z7622 u85 85),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4178,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1194,Z5077,Z1194,Z1194⟩,⟨Z2207,(R Z5589 u42 42),Z2207,Z2207⟩,⟨(R u57 Z2929 57),Z6870,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4416,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1429 91),(R Z5158 u42 42),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2404 u175 175),(R Z5767 u36 36),(R Z2404 u175 175),(R Z2404 u175 175)⟩,⟨(R u121 Z3143 121),Z7014,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4614 u42 42),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u91 Z1580 91),Z5329,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2589,Z6066,Z2589,Z2589⟩,⟨Z3280,Z7312,Z3280,Z3280⟩⟩,⟨⟨Z923,Z4932,Z923,Z923⟩,⟨(R u101 Z1902 101),(R Z5431 u22 22),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u101 Z2740 101),Z6694,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3789,Z7774,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),Z4252,(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5099 u22 22),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),Z5644,(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172)⟩,⟨Z2946,Z6897,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z555 91),Z4486,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1498 u85 85),(R Z5179 u56 56),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2432,(R Z5788 u36 36),Z2432,Z2432⟩,⟨Z3186,Z7057,Z3186,Z3186⟩⟩,⟨⟨(R u80 Z759 80),Z4668,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u80 Z1644 80),Z5352,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2633,Z6098,Z2633,Z2633⟩,⟨Z3306,Z7374,Z3306,Z3306⟩⟩,⟨⟨(R u27 Z951 27),Z4991,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u37 Z1971 37),(R Z5462 u22 22),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2796,Z6727,Z2796,Z2796⟩,⟨Z3880,Z7807,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z247,Z4308,Z247,Z247⟩,⟨(R u91 Z1379 91),Z5120,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2333,Z5691,Z2333,Z2333⟩,⟨Z2998,Z6953,Z2998,Z2998⟩⟩,⟨⟨(R Z643 u141 141),(R Z4538 u56 56),(R Z643 u141 141),(R Z643 u141 141)⟩,⟨Z1529,Z5235,Z1529,Z1529⟩,⟨Z2464,(R Z5857 u56 56),Z2464,Z2464⟩,⟨Z3205,Z7119,Z3205,Z3205⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),(R Z4714 u56 56),(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨Z1812,(R (R Z5373 u36 36) u42 42),Z1812,Z1812⟩,⟨Z2676,Z6358,Z2676,Z2676⟩,⟨Z3465,Z7540,Z3465,Z3465⟩⟩,⟨⟨Z1013,(R (R Z5025 u42 42) u56 56),Z1013,Z1013⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u56 56) u168 168),(R Z5492 u22 22),(R (R (R (R Z2032 u36 36) u38 38) u56 56) u168 168),(R (R (R (R Z2032 u36 36) u38 38) u56 56) u168 168)⟩,⟨Z2838,Z6775,Z2838,Z2838⟩,(R Z4088 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4104,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1031,Z5036,Z1031,Z1031⟩,⟨(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56) u168 168),(R (R Z5505 u22 22) u56 56),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56) u168 168),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56) u168 168)⟩,⟨Z2849,Z6800,Z2849,Z2849⟩⟩,⟨⟨(R u72 Z285 72),(R Z4322 u22 22),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u91 Z1384 91),Z5125,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R Z2354 u38 38) u42 42) u174 174),(R Z5710 u36 36),(R (R (R Z2354 u38 38) u42 42) u174 174),(R (R (R Z2354 u38 38) u42 42) u174 174)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6958,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z657,Z4548,Z657,Z657⟩,⟨Z1534,Z5244,Z1534,Z1534⟩,⟨Z2475,(R Z5871 u56 56),Z2475,Z2475⟩,⟨Z3210,Z7127,Z3210,Z3210⟩⟩,⟨⟨(R u80 Z819 80),Z4724,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1850,(R Z5380 u36 36),Z1850,Z1850⟩,⟨Z2681,(R Z6418 u85 85),Z2681,Z2681⟩,⟨Z3564,(R Z7583 u85 85),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4154 u42 42),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1143 u85 85) u88 88),Z5066,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨Z2112,(R Z5552 u42 42),Z2112,Z2112⟩,⟨Z2897,Z6850,Z2897,Z2897⟩⟩,⟨⟨(R u72 Z383 72),Z4380,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u27 Z1402 27),Z5145,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2378,(R Z5747 u56 56),Z2378,Z2378⟩,⟨Z3105,Z7001,Z3105,Z3105⟩⟩,⟨⟨(R u10 Z689 10),(R Z4584 u36 36),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1552,(R Z5314 u22 22),Z1552,Z1552⟩,⟨(R u34 Z2560 34),Z6029,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3262,Z7160,Z3262,Z3262⟩⟩,⟨⟨(R (R (R Z906 u2 2) u22 22) u146 146),Z4916,(R (R (R Z906 u2 2) u22 22) u146 146),(R (R (R Z906 u2 2) u22 22) u146 146)⟩,⟨(R u101 Z1890 101),(R Z5413 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2698,Z6590,Z2698,Z2698⟩,⟨Z3615,Z7706,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4198,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1199 u88 88),(R Z5084 u56 56),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2219 u108 108),Z5596,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2934 121),Z6877,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),Z4444,(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138)⟩,⟨Z1461,Z5166,Z1461,Z1461⟩,⟨Z2415,(R Z5774 u36 36),Z2415,Z2415⟩,⟨Z3158,Z7025,Z3158,Z3158⟩⟩,⟨⟨Z739,(R Z4636 u56 56),Z739,Z739⟩,⟨(R u91 Z1591 91),Z5337,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2594,Z6072,Z2594,Z2594⟩,⟨Z3294,Z7345,Z3294,Z3294⟩⟩,⟨⟨Z928,Z4947,Z928,Z928⟩,⟨(R u101 Z1939 101),(R Z5441 u22 22),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R (R (R (R Z2779 u22 22) u38 38) u56 56) u182 182),Z6706,(R (R (R (R Z2779 u22 22) u38 38) u56 56) u182 182),(R (R (R (R Z2779 u22 22) u38 38) u56 56) u182 182)⟩,⟨Z3841,Z7785,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4272,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1329,(R Z5106 u42 42),Z1329,Z1329⟩,⟨(R u101 Z2304 101),(R Z5659 u56 56),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2955 57),Z6923,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4506,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1504,Z5185,Z1504,Z1504⟩,⟨Z2437,(R (R Z5811 u42 42) u56 56),Z2437,Z2437⟩,⟨Z3194,Z7065,Z3194,Z3194⟩⟩,⟨⟨Z770,(R Z4680 u56 56),Z770,Z770⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5359 u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2645,Z6138,Z2645,Z2645⟩,⟨Z3312,Z7391,Z3312,Z3312⟩⟩,⟨⟨(R u91 Z971 91),Z4996,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1986 101),(R (R Z5468 u22 22) u36 36),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2801,Z6737,Z2801,Z2801⟩,⟨Z4050,Z7816,Z4050,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4116,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1040 u88 88),Z5041,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2054,Z5509,Z2054,Z2054⟩,⟨Z2854,(R Z6812 u85 85),Z2854,Z2854⟩⟩,⟨⟨Z298,(R (R Z4330 u22 22) u36 36),Z298,Z298⟩,⟨(R u91 Z1389 91),Z5131,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2359,(R Z5714 u36 36),Z2359,Z2359⟩,⟨Z3052,(R Z6965 u85 85),Z3052,Z3052⟩⟩,⟨⟨Z666,(R Z4560 u36 36),Z666,Z666⟩,⟨Z1539,Z5255,Z1539,Z1539⟩,⟨(R Z2482 u108 108),Z5966,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3234,Z7141,Z3234,Z3234⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4732,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R (R Z1865 u98 98) u108 108),(R (R Z5386 u42 42) u56 56),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2685,(R Z6442 u85 85),Z2685,Z2685⟩,⟨Z3572,(R Z7602 u85 85),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4164,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1148,Z5070,Z1148,Z1148⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R Z5568 u56 56),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R Z2908 u88 88),Z6857,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u72 Z392 72),Z4398,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u91 Z1422 91),(R Z5151 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2382,(R (R (R Z5757 u36 36) u42 42) u56 56),Z2382,Z2382⟩,⟨(R u57 Z3123 57),Z7006,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u80 Z699 80),(R Z4596 u42 42),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u27 Z1560 27),(R Z5320 u22 22),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2571,Z6038,Z2571,Z2571⟩,⟨Z3267,Z7164,Z3267,Z3267⟩⟩,⟨⟨Z913,Z4921,Z913,Z913⟩,⟨(R u101 Z1894 101),(R (R Z5421 u22 22) u36 36),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 Z2710 37),Z6614,(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3760,Z7710,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4216 u36 36),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56) u152 152),(R Z5090 u22 22),(R (R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56) u152 152),(R (R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56) u152 152)⟩,⟨(R u44 Z2229 44),(R (R Z5613 u36 36) u56 56),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2939 121),Z6887,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4458,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1476,Z5172,Z1476,Z1476⟩,⟨Z2421,(R (R Z5779 u36 36) u56 56),Z2421,Z2421⟩,⟨Z3178,Z7029,Z3178,Z3178⟩⟩,⟨⟨(R u80 Z751 80),Z4652,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u91 Z1598 91),Z5341,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2619,Z6084,Z2619,Z2619⟩,⟨Z3299,Z7362,Z3299,Z3299⟩⟩,⟨⟨Z932,Z4977,Z932,Z932⟩,⟨Z1958,(R (R Z5450 u22 22) u56 56),Z1958,Z1958⟩,⟨Z2788,Z6717,Z2788,Z2788⟩,⟨Z3861,Z7789,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4280 u42 42),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1354 u74 74),(R Z5111 u56 56),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u101 Z2313 101),(R Z5670 u36 36),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2976 121),Z6928,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z618,(R Z4516 u36 36),Z618,Z618⟩,⟨Z1512,Z5190,Z1512,Z1512⟩,⟨Z2443,(R Z5848 u56 56),Z2443,Z2443⟩,⟨Z3198,Z7087,Z3198,Z3198⟩⟩,⟨⟨(R u80 Z807 80),Z4688,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R (R (R Z1786 u33 33) u36 36) u163 163),(R Z5363 u36 36),(R (R (R Z1786 u33 33) u36 36) u163 163),(R (R (R Z1786 u33 33) u36 36) u163 163)⟩,⟨Z2651,Z6154,Z2651,Z2651⟩,⟨Z3316,Z7513,Z3316,Z3316⟩⟩,⟨⟨(R u91 Z982 91),(R Z5003 u42 42),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1996 101),(R (R Z5472 u22 22) u36 36),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2805,Z6743,Z2805,Z2805⟩,⟨Z4066,Z7845,Z4066,Z4066⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4134,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1063 u22 22) u149 149),Z5048,(R (R Z1063 u22 22) u149 149),(R (R Z1063 u22 22) u149 149)⟩,⟨Z2058,(R Z5532 u36 36),Z2058,Z2058⟩,⟨Z2858,(R Z6817 u85 85),Z2858,Z2858⟩⟩,⟨⟨(R (R Z324 u8 8) u135 135),(R Z4344 u22 22),(R (R Z324 u8 8) u135 135),(R (R Z324 u8 8) u135 135)⟩,⟨Z1394,Z5135,Z1394,Z1394⟩,⟨Z2366,(R (R Z5721 u42 42) u56 56),Z2366,Z2366⟩,⟨Z3089,(R Z6969 u85 85),Z3089,Z3089⟩⟩,⟨⟨Z671,(R Z4568 u36 36),Z671,Z671⟩,⟨Z1544,Z5285,Z1544,Z1544⟩,⟨(R u121 Z2529 121),Z5998,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3245,Z7146,Z3245,Z3245⟩⟩,⟨⟨(R u1 Z842 1),Z4908,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R Z1869 u108 108),Z5400,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2690,Z6510,Z2690,Z2690⟩,⟨Z3578,(R Z7609 u85 85),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4172,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1160,Z5074,Z1160,Z1160⟩,⟨(R u44 Z2172 44),(R Z5581 u56 56),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u57 Z2915 57),Z6861,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z406,Z4410,Z406,Z406⟩,⟨(R u91 Z1426 91),(R Z5155 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2398,(R Z5761 u36 36),Z2398,Z2398⟩,⟨(R u121 Z3137 121),Z7011,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z706,(R (R Z4606 u42 42) u56 56),Z706,Z706⟩,⟨(R u27 Z1570 27),(R Z5326 u22 22),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2582,(R Z6052 u85 85),Z2582,Z2582⟩,⟨Z3274,Z7170,Z3274,Z3274⟩⟩,⟨⟨Z920,(R Z4928 u42 42),Z920,Z920⟩,⟨(R u101 Z1898 101),(R Z5426 u22 22),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2732 101),Z6626,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3784,Z7771,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z139,Z4242,Z139,Z139⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5095 u22 22),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),(R Z5634 u56 56),(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2943 121),Z6893,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4470,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1494 u85 85),Z5176,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2429,(R (R Z5784 u36 36) u56 56),Z2429,Z2429⟩,⟨Z3182,Z7034,Z3182,Z3182⟩⟩,⟨⟨(R u80 Z755 80),Z4662,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1629 u16 16),Z5349,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2627,Z6088,Z2627,Z2627⟩,⟨Z3303,Z7371,Z3303,Z3303⟩⟩,⟨⟨Z936,Z4985,Z936,Z936⟩,⟨(R u37 Z1962 37),(R Z5459 u22 22),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2793,Z6723,Z2793,Z2793⟩,⟨Z3874,Z7795,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4300 u56 56),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1358 u74 74),Z5116,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u101 Z2322 101),Z5688,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2980 121),Z6948,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z634,Z4528,Z634,Z634⟩,⟨(R (R Z1524 u22 22) u158 158),Z5201,(R (R Z1524 u22 22) u158 158),(R (R Z1524 u22 22) u158 158)⟩,⟨(R u44 Z2452 44),Z5852,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3202,Z7094,Z3202,Z3202⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4704,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1801,Z5370,Z1801,Z1801⟩,⟨(R (R (R Z2673 u36 36) u56 56) u180 180),Z6166,(R (R (R Z2673 u36 36) u56 56) u180 180),(R (R (R Z2673 u36 36) u56 56) u180 180)⟩,⟨Z3456,Z7533,Z3456,Z3456⟩⟩,⟨⟨(R u24 Z1002 24),(R Z5020 u36 36),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u101 Z2000 101),(R Z5488 u22 22),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R (R Z2830 u56 56) u183 183),Z6768,(R (R Z2830 u56 56) u183 183),(R (R Z2830 u56 56) u183 183)⟩,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4146,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1139,Z5060,Z1139,Z1139⟩,⟨(R u121 Z2100 121),(R Z5546 u36 36),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2890,Z6836,Z2890,Z2890⟩⟩,⟨⟨(R u72 Z334 72),(R (R Z4356 u22 22) u56 56),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u27 Z1398 27),(R Z5139 u42 42),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2371,Z5736,Z2371,Z2371⟩,⟨Z3100,Z6986,Z3100,Z3100⟩⟩,⟨⟨Z679,(R (R Z4576 u36 36) u56 56),Z679,Z679⟩,⟨Z1548,Z5297,Z1548,Z1548⟩,⟨(R u34 Z2553 34),Z6016,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3257,Z7150,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z872 65),(R Z4912 u42 42),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u37 Z1881 37),Z5407,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2694,Z6572,Z2694,Z2694⟩,⟨Z3593,(R Z7629 u85 85),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4180,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z5078 u36 36),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2209,Z5591,Z2209,Z2209⟩,⟨(R u121 Z2930 121),Z6872,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4422,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1430 91),(R (R Z5161 u42 42) u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2406 u175 175),(R (R Z5770 u36 36) u56 56),(R Z2406 u175 175),(R Z2406 u175 175)⟩,⟨(R u121 Z3144 121),Z7015,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 Z713 80),(R Z4616 u42 42),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u91 Z1584 91),Z5333,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2590 u98 98),Z6068,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3283,(R Z7323 u85 85),Z3283,Z3283⟩⟩,⟨⟨Z924,Z4934,Z924,Z924⟩,⟨(R u101 Z1903 101),(R Z5432 u22 22),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2753,Z6696,Z2753,Z2753⟩,⟨Z3792,Z7775,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u36 36) u132 132),(R Z4254 u22 22),(R (R (R Z165 u2 2) u36 36) u132 132),(R (R (R Z165 u2 2) u36 36) u132 132)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5100 u22 22),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2276,(R Z5648 u56 56),Z2276,Z2276⟩,⟨(R u57 Z2947 57),Z6898,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4490,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1499 u85 85),Z5180,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2433,(R Z5789 u42 42),Z2433,Z2433⟩,⟨Z3187,Z7059,Z3187,Z3187⟩⟩,⟨⟨(R u80 Z760 80),Z4670,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1645,(R Z5353 u36 36),Z1645,Z1645⟩,⟨Z2639,Z6100,Z2639,Z2639⟩,⟨Z3307,Z7376,Z3307,Z3307⟩⟩,⟨⟨(R u27 Z954 27),(R Z4992 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1972 37),(R Z5463 u22 22),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2797,Z6728,Z2797,Z2797⟩,⟨Z3881,Z7808,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R (R (R (R (R Z270 u2 2) u8 8) u22 22) u38 38) u134 134),(R Z4314 u22 22),(R (R (R (R (R Z270 u2 2) u8 8) u22 22) u38 38) u134 134),(R (R (R (R (R Z270 u2 2) u8 8) u22 22) u38 38) u134 134)⟩,⟨(R u91 Z1380 91),Z5121,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2345,Z5695,Z2345,Z2345⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6954,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z647,(R Z4540 u56 56),Z647,Z647⟩,⟨Z1530,Z5239,Z1530,Z1530⟩,⟨(R u80 Z2465 80),(R Z5863 u56 56),(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3206,Z7120,Z3206,Z3206⟩⟩,⟨⟨(R u80 Z815 80),(R Z4716 u56 56),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1813,(R Z5376 u36 36),Z1813,Z1813⟩,⟨Z2677,Z6368,Z2677,Z2677⟩,⟨Z3483,Z7541,Z3483,Z3483⟩⟩,⟨⟨Z1018,(R Z5026 u42 42),Z1018,Z1018⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R Z5494 u22 22),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168)⟩,⟨Z2839,Z6777,Z2839,Z2839⟩,Z4092⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36411 ok36411)
