import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s22312 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080987066475216926) (lf 57349) (lf 57349)) (node (lf 131404458745999) (lf 8707502790911056789516) (lf 131404458745999) (lf 131404458745999)) (lf 53332555767837) (lf 3326221)) (node (node (lf 7379454317793767399556) (lf 131956832010342) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 4228341787) (lf 9530114062) (lf 4228341787) (lf 4228341787)) (lf 7449927779) (lf 3539287)) (node (node (lf 1286173) (lf 16577232932) (lf 1286173) (lf 1286173)) (node (lf 8657575997) (lf 140750642741316) (lf 8657575997) (lf 8657575997)) (lf 2023635) (lf 1026906486611935260)) (node (node (lf 99517145063557) (lf 7305541231908302716936) (lf 99517145063557) (lf 99517145063557)) (node (lf 5839167571) (lf 8117459212916736180292) (lf 5839167571) (lf 5839167571)) (lf 141304224719037) (lf 7895918118056491204636))) (node (node (node (lf 1335443) (lf 837768490630152236) (lf 1335443) (lf 1335443)) (node (lf 131954281611408) (lf 7231817308207136849932) (lf 131954281611408) (lf 131954281611408)) (lf 105785658228184424664121374) (lf 3178789)) (node (node (lf 95667176464518) (lf 9372081019704308629600) (lf 95667176464518) (lf 95667176464518)) (node (lf 33539064504365) (lf 7305793436785970806798) (lf 33539064504365) (lf 33539064504365)) (lf 197918938923048) (lf 3178861)) (node (node (lf 120958896808090) (lf 16577839214) (lf 120958896808090) (lf 120958896808090)) (node (lf 15369576645) (lf 130856782774366) (lf 15369576645) (lf 15369576645)) (lf 16712114405) (lf 109962438246440)) (node (node (lf 15503515811) (lf 90169080578056) (lf 15503515811) (lf 15503515811)) (node (lf 1098999269653364932) (lf 999907975236288582) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 115457138711704186634616894) (lf 109961632120860))) (node (node (node (lf 1105927) (lf 1117009263874179116) (lf 1105927) (lf 1105927)) (node (lf 93696104730989123072213014) (lf 7305793435686459179020) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 70925010313297) (lf 3391803)) (node (node (lf 5838725143) (lf 12013633548) (lf 5838725143) (lf 5838725143)) (node (lf 106115557187741) (lf 8781713106670514438158) (lf 106115557187741) (lf 106115557187741)) (lf 16980484325) (lf 3539315)) (node (node (lf 122606218043535) (lf 891820483057057843) (lf 122606218043535) (lf 122606218043535)) (node (lf 110514274869385) (lf 1062934181703188506) (lf 110514274869385) (lf 110514274869385)) (lf 2023639) (lf 1135009370343440442)) (node (node (lf 11342749833) (lf 8117306057544056471560) (lf 11342749833) (lf 11342749833)) (node (lf 15101255881) (lf 1071978764487606352) (lf 15101255881) (lf 15101255881)) (lf 70927023808609) (lf 9297996768450533867548))) (node (node (node (lf 1122313) (lf 9298023806540972556346) (lf 1122313) (lf 1122313)) (node (lf 3825639449) (lf 1071933684510752780) (lf 3825639449) (lf 3825639449)) (lf 7315693637) (lf 3195211)) (node (node (lf 101165338640520) (lf 1112510063635562508) (lf 101165338640520) (lf 101165338640520)) (node (lf 4228243487) (lf 129753378816036) (lf 4228243487) (lf 4228243487)) (lf 141303419363565) (lf 3309953)) (node (node (lf 10625756967207314882584) (lf 1062958375723958342) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 129757137633420) (lf 9445624768634053771300) (lf 129757137633420) (lf 129757137633420)) (lf 70926889607261) (lf 1026943870007279712)) (node (node (lf 7315365933) (lf 8707754990291166740488) (lf 7315365933) (lf 7315365933)) (lf 1117015867253227672) (lf 9482770506746634698944) (lf 8486529180390187106332)))) (node (node (node (node (lf 155655) (lf 131952669982760) (lf 155655) (lf 155655)) (node (lf 12953444497) (lf 90169349013516) (lf 12953444497) (lf 12953444497)) (lf 12839492374438441861148) (lf 3260687)) (node (node (lf 147337511141389) (lf 139654084493438) (lf 147337511141389) (lf 147337511141389)) (node (lf 138001528627387) (lf 130851414065166) (lf 138001528627387) (lf 138001528627387)) (lf 131407143526599) (lf 3195229)) (node (node (lf 33537051025421) (lf 13289021510) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953559225) (lf 130855172161606) (lf 12953559225) (lf 12953559225)) (lf 2056371) (lf 1134992877669023772)) (node (node (lf 810740302977712260) (lf 8781280757807751200776) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14430134419) (lf 9445624786226239815748) (lf 14430134419) (lf 14430134419)) (lf 139104664527069) (lf 756690502258327580))) (node (node (node (lf 2483101701) (lf 954865381221548076) (lf 2483101701) (lf 2483101701)) (node (lf 417811) (lf 6936714439023520940044) (lf 417811) (lf 417811)) (lf 139653010940118) (lf 3326245)) (node (node (lf 9731956877) (lf 1135043461646352504) (lf 9731956877) (lf 9731956877)) (node (lf 68723570860077) (lf 8707745986390446866446) (lf 68723570860077) (lf 68723570860077)) (lf 909419) (lf 3309933)) (node (node (lf 1302559) (lf 891811142845382682) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 8117306067439661121562) (lf 1630279) (lf 1630279)) (lf 16980549845) (lf 102264245534764)) (node (node (lf 8486285992611741450374) (lf 9127460872) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12618104422856248573974) (lf 8191345269503022563398) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 140204578824415) (lf 1134992876326191132))) (node (node (node (lf 1543626759) (lf 1026943867054456876) (lf 1543626759) (lf 1543626759)) (node (lf 1515671) (lf 8707745985290935238668) (lf 1515671) (lf 1515671)) (lf 15101321437) (lf 3350935)) (node (node (lf 14429659287) (lf 738667312688955404) (lf 14429659287) (lf 14429659287)) (node (lf 106115557138589) (lf 107762474844186) (lf 106115557138589) (lf 106115557138589)) (lf 13503584176538450182222) (lf 3449251)) (node (node (lf 999903581552459926) (lf 999906881429028932) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 745551) (lf 8117414159328276348964) (lf 745551) (lf 745551)) (lf 16712114361) (lf 131954281414720)) (node (node (lf 3959808045) (lf 8117414143935113560072) (lf 3959808045) (lf 3959808045)) (node (lf 14430052505) (lf 8707863122861712195676) (lf 14430052505) (lf 14430052505)) (lf 70926889394241) (lf 1026930676673052700))) (node (node (node (lf 84122371432583) (lf 1080987068756918336) (lf 84122371432583) (lf 84122371432583)) (node (lf 12953526453) (lf 8781641047976964751372) (lf 12953526453) (lf 12953526453)) (lf 59930162274341) (lf 3178833)) (node (node (lf 50031738740763) (lf 1062947927746248716) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953575583) (lf 12617121852) (lf 12953575583) (lf 12953575583)) (lf 140753663541484) (lf 109961364504600)) (node (node (lf 303139) (lf 135805658841168) (lf 303139) (lf 303139)) (node (lf 5436465167) (lf 1071946878650286116) (lf 5436465167) (lf 5436465167)) (lf 70926889361469) (lf 1135030261064368224)) (node (node (lf 59926403915789) (lf 8781641045777941495816) (lf 59926403915789) (lf 59926403915789)) (lf 6376104027) (lf 3252619) (lf 9150620974244193681436)))) (node (node (node (node (lf 548883) (lf 1117002670025932840) (lf 548883) (lf 548883)) (node (lf 16174817449) (lf 9395896332) (lf 16174817449) (lf 16174817449)) (lf 1826911) (lf 3195163)) (node (node (lf 1171471) (lf 9150612004428334268512) (lf 1171471) (lf 1171471)) (node (lf 1126004373065261234) (lf 7305649321597894688782) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1108016365720846502) (lf 3211615)) (node (node (lf 6241361933) (lf 2023504) (lf 6241361933) (lf 6241361933)) (node (lf 565315) (lf 15838576720) (lf 565315) (lf 565315)) (lf 9224480056518695862450) (lf 963857191340261406)) (node (node (lf 1026919682161262724) (lf 6936615357632695353352) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 64327672045637) (lf 8191345268403510935620) (lf 64327672045637) (lf 64327672045637)) (lf 9445872513900345131196) (lf 8264898035527627112476))) (node (node (node (lf 4630814725) (lf 1008911876090232876) (lf 4630814725) (lf 4630814725)) (node (lf 1466515) (lf 8117306059743079727116) (lf 1466515) (lf 1466515)) (lf 139652943757470) (lf 3244331)) (node (node (lf 1812127763) (lf 12013600776) (lf 1812127763) (lf 1812127763)) (node (lf 68723839311925) (lf 8707754993589701623822) (lf 68723839311925) (lf 68723839311925)) (lf 68726792429613) (lf 3244399)) (node (node (lf 4228112399) (lf 1112511164086730778) (lf 4228112399) (lf 4228112399)) (node (lf 12027736550504384708614) (lf 882790194729222170) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16443416757) (lf 136349106503724)) (node (node (lf 31338833158153) (lf 130851011411976) (lf 31338833158153) (lf 31338833158153)) (node (lf 14967038151) (lf 8781650087062056714310) (lf 14967038151) (lf 14967038151)) (lf 9445881521099734106302) (lf 6862999529118679597084))) (node (node (node (lf 10134560903) (lf 136355548954668) (lf 10134560903) (lf 10134560903)) (node (lf 1466519) (lf 8117459182130410602508) (lf 1466519) (lf 1466519)) (lf 140752589668572) (lf 3227973)) (node (node (lf 14429708439) (lf 891811141905858572) (lf 14429708439) (lf 14429708439)) (node (lf 1135012671898730676) (lf 129752707727386) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 110621361574202983892762670) (lf 3391869)) (node (node (lf 4362330141) (lf 1112519962998456388) (lf 4362330141) (lf 4362330141)) (node (lf 876635) (lf 8117450188125295378468) (lf 876635) (lf 876635)) (lf 8389615707) (lf 16107765904)) (node (node (lf 1342130966160048162) (lf 8117450172732132589576) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 16711852233) (lf 9445795936206219739228) (lf 16711852233) (lf 16711852233)) (lf 141304359002361) (lf 1080980469271134236))) (node (node (node (lf 110512261111941) (lf 1117024661869101120) (lf 110512261111941) (lf 110512261111941)) (node (lf 12953526441) (lf 9445732841830971326476) (lf 12953526441) (lf 12953526441)) (lf 130307497435301) (lf 3293521)) (node (node (lf 10404369013426366930962) (lf 1071933685114978316) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 17114325179) (lf 130854501072956) (lf 17114325179) (lf 17114325179)) (lf 111830139851395718072385586) (lf 85771571003420)) (node (node (lf 1351717) (lf 1153057309192093790) (lf 1351717) (lf 1351717)) (node (lf 7449862223) (lf 8781641061171104284708) (lf 7449862223) (lf 7449862223)) (lf 114852675792889672658288700) (lf 131956831551590)) (node (node (lf 7449468943) (lf 8781713103371979554824) (lf 7449468943) (lf 7449468943)) (lf 8255168603) (lf 3211529) (lf 109961766338590)))) (node (node (node (node (lf 1204357) (lf 1080989266169593896) (lf 1204357) (lf 1204357)) (node (lf 131954281660584) (lf 130851279847436) (lf 131954281660584) (lf 131954281660584)) (lf 69825364418591) (lf 3178785)) (node (node (lf 9961593105864873598982) (lf 1135039062526099552) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 35738222026805) (lf 8707601871202370748430) (lf 35738222026805) (lf 35738222026805)) (lf 6913040425) (lf 3342687)) (node (node (lf 121506572230797) (lf 15839158380) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613893) (lf 129757136912476) (lf 1613893) (lf 1613893)) (lf 8389566549) (lf 1144001176435408926)) (node (node (lf 6912548903) (lf 8707502788712033533960) (lf 6912548903) (lf 6912548903)) (node (lf 14295916741) (lf 8781650085962545086532) (lf 14295916741) (lf 14295916741)) (lf 9445872510601273245884) (lf 9150341751067296202780))) (node (node (node (lf 11074117765) (lf 117661166649388) (lf 11074117765) (lf 11074117765)) (node (lf 134702859460773) (lf 9445471633052583362572) (lf 134702859460773) (lf 134702859460773)) (lf 6510338141) (lf 3391797)) (node (node (lf 945853788618670227) (lf 999897532694511624) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 68723570810925) (lf 8781641049076476379150) (lf 68723570810925) (lf 68723570810925)) (lf 13429788191944845590572) (lf 3482023)) (node (node (lf 122606218076311) (lf 1112497970618089508) (lf 122606218076311) (lf 122606218076311)) (node (lf 126457260597382) (lf 891797393983979546) (lf 126457260597382) (lf 126457260597382)) (lf 974935) (lf 109963243552820)) (node (node (lf 11342766245) (lf 8117261021547782684680) (lf 11342766245) (lf 11342766245)) (node (lf 118211661586583) (lf 1062970465587003472) (lf 118211661586583) (lf 118211661586583)) (lf 2105473) (lf 7084387479601361141788))) (node (node (node (lf 11208351879) (lf 1144052852273938476) (lf 11208351879) (lf 11208351879)) (node (lf 1368215) (lf 9445624755439914237964) (lf 1368215) (lf 1368215)) (lf 126459139874978) (lf 3211591)) (node (node (lf 1677910025) (lf 135799081926668) (lf 1677910025) (lf 1677910025)) (node (lf 8523358271) (lf 108862657576996) (lf 8523358271) (lf 8523358271)) (lf 131957436235950) (lf 3359103)) (node (node (lf 4362313753) (lf 135802974240838) (lf 4362313753) (lf 4362313753)) (node (lf 1613965) (lf 9445615761434799013924) (lf 1613965) (lf 1613965)) (lf 16980598971) (lf 1008922874427998292)) (node (node (lf 4094009381) (lf 9445615746041636225032) (lf 4094009381) (lf 4094009381)) (lf 15101141145) (lf 141303956250817) (lf 9371909845535072895004))) (node (node (node (lf 7379382255801213173892) (lf 131956429357152) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16711622825) (lf 90169483231246) (lf 16711622825) (lf 16711622825)) (lf 1062975421309026468) (lf 3359063)) (node (node (lf 86871888846994) (lf 12013649934) (lf 86871888846994) (lf 86871888846994)) (node (lf 9371810785588751483038) (lf 120959433146436) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 2007251) (lf 109961632940060)) (node (node (lf 88255274414894044026257412) (lf 76974940848136) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 184724396580942) (lf 7305793462074738245692) (lf 184724396580942) (lf 184724396580942)) (lf 139105067180221) (lf 139654084034686)) (node (node (lf 12819226767) (lf 7231763265011608305676) (lf 12819226767) (lf 12819226767)) (lf 53332555817045) (lf 3195149) (lf 131951998894110))))) (node (node (node (node (node (lf 155653) (lf 1144046257351671838) (lf 155653) (lf 155653)) (node (lf 12953444521) (lf 8781289767206029213708) (lf 12953444521) (lf 12953444521)) (lf 68725987057693) (lf 3162383)) (node (node (lf 1155085) (lf 1117019164847833190) (lf 1155085) (lf 1155085)) (node (lf 8254873627) (lf 120955809267726) (lf 8254873627) (lf 8254873627)) (lf 6913024071) (lf 3391835)) (node (node (lf 1946378253) (lf 16577429564) (lf 1946378253) (lf 1946378253)) (node (lf 12953575613) (lf 13288210502) (lf 12953575613) (lf 12953575613)) (lf 2023603) (lf 1035913685866692636)) (node (node (lf 125906229469349) (lf 8117197971152999383048) (lf 125906229469349) (lf 125906229469349)) (node (lf 6107619411) (lf 8191246189211708604484) (lf 6107619411) (lf 6107619411)) (lf 141304224653533) (lf 8264852999531353325596))) (node (node (node (lf 89070240841860) (lf 864790088797028396) (lf 89070240841860) (lf 89070240841860)) (node (lf 434227) (lf 693631313797922828) (lf 434227) (lf 434227)) (lf 105785658228184424395685918) (lf 3195173)) (node (node (lf 95668115996815) (lf 1080990369707769956) (lf 95668115996815) (lf 95668115996815)) (node (lf 33539064504349) (lf 882783597659455502) (lf 33539064504349) (lf 33539064504349)) (lf 7449976939) (lf 3195245)) (node (node (lf 990895282651873420) (lf 806234503587856410) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 13490495621) (lf 130857722298476) (lf 13490495621) (lf 13490495621)) (lf 16712114389) (lf 1008898685172187176)) (node (node (lf 11745419399) (lf 103363220307976) (lf 11745419399) (lf 11745419399)) (node (lf 1761367) (lf 1062958370958999622) (lf 1761367) (lf 1761367)) (lf 141304358985967) (lf 1008892084880769052))) (node (node (node (lf 1006706695) (lf 1144030862041055276) (lf 1006706695) (lf 1006706695)) (node (lf 1515699) (lf 882782498147827724) (lf 1515699) (lf 1515699)) (lf 6510321745) (lf 3440955)) (node (node (lf 10268893331) (lf 16577036300) (lf 10268893331) (lf 10268893331)) (node (lf 103916399665309) (lf 9445795893325266255886) (lf 103916399665309) (lf 103916399665309)) (lf 138554573168868) (lf 3252619)) (node (node (lf 122608365592719) (lf 891820490371940420) (lf 122608365592719) (lf 122608365592719)) (node (lf 13490512009) (lf 1071941381092147226) (lf 13490512009) (lf 13490512009)) (lf 2039929) (lf 109964048859200)) (node (node (lf 101716168319113) (lf 8707601867903835865096) (lf 101716168319113) (lf 101716168319113)) (node (lf 16711950551) (lf 1071986461069115472) (lf 16711950551) (lf 16711950551)) (lf 70927023808577) (lf 9371783744745506291740))) (node (node (node (lf 22541666164743) (lf 131954818629690) (lf 22541666164743) (lf 22541666164743)) (node (lf 8120705081) (lf 1152998479011381260) (lf 8120705081) (lf 8120705081)) (lf 7315693605) (lf 3260747)) (node (node (lf 1269787) (lf 999876089398845452) (lf 1269787) (lf 1269787)) (node (lf 8523341871) (lf 130852890460196) (lf 8523341871) (lf 8523341871)) (lf 16175194349) (lf 13422952515)) (node (node (lf 1297089473536049180) (lf 1112519963132674118) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 5436465223) (lf 990882084149657636) (lf 5436465223) (lf 5436465223)) (lf 68727732019293) (lf 1035951069262037088)) (node (node (lf 7315234829) (lf 8781541966586139164680) (lf 7315234829) (lf 7315234829)) (lf 1117010369560772760) (lf 9482770504547611443392) (lf 1080989265364287516)))) (node (node (node (node (lf 286727) (lf 1026930677478359080) (lf 286727) (lf 286727)) (node (lf 16174817455) (lf 103363488743436) (lf 16174817455) (lf 16174817455)) (lf 12839492374438441811996) (lf 3293455)) (node (node (lf 1206988891270258692) (lf 1080987070099095636) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 138001394393243) (lf 6936669404126758780942) (lf 138001394393243) (lf 138001394393243)) (lf 131407143526567) (lf 3277149)) (node (node (lf 51129237069837) (lf 655411) (lf 51129237069837) (lf 51129237069837)) (node (lf 17248559293) (lf 140750776959046) (lf 17248559293) (lf 17248559293)) (lf 1859795) (lf 1144000076923781148)) (node (node (lf 1026919682362613922) (lf 9445363544462503018504) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 117661972979858) (lf 990899676335702084) (lf 117661972979858) (lf 117661972979858)) (lf 139104664527037) (lf 6420223628153316507676))) (node (node (node (lf 4630585349) (lf 131953878057004) (lf 4630585349) (lf 4630585349)) (node (lf 1482931) (lf 7231862344203410636812) (lf 1482931) (lf 1482931)) (lf 123160269340830) (lf 3457321)) (node (node (lf 9731956873) (lf 1144050660901109880) (lf 9731956873) (lf 9731956873)) (node (lf 68723570860061) (lf 8781532962685419290638) (lf 68723570860061) (lf 68723570860061)) (lf 1007723) (lf 3342701)) (node (node (lf 2080595983) (lf 1112497969947000858) (lf 2080595983) (lf 2080595983)) (node (lf 12027736550504854511682) (lf 8117414153830718210074) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16980549813) (lf 13422952492)) (node (node (lf 1384489) (lf 120955406614536) (lf 1384489) (lf 1384489)) (node (lf 14967038163) (lf 8707854103567829532742) (lf 14967038163) (lf 14967038163)) (lf 140204578824383) (lf 8486285986010308657180))) (node (node (node (lf 2617368583) (lf 131956428505132) (lf 2617368583) (lf 2617368583)) (node (lf 2023609) (lf 8781532961585907662860) (lf 2023609) (lf 2023609)) (lf 141302345490653) (lf 3547567)) (node (node (lf 10671546515) (lf 1112479277309526028) (lf 10671546515) (lf 10671546515)) (node (lf 139101174472885) (lf 108861986488346) (lf 139101174472885) (lf 139101174472885)) (lf 13503516619794991923246) (lf 3473785)) (node (node (lf 999903581552459918) (lf 1112511166905303108) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 876623) (lf 8707709969688055742500) (lf 876623) (lf 876623)) (lf 17249018041) (lf 123158725263456)) (node (node (lf 7181033517) (lf 8781496930589865377800) (lf 7181033517) (lf 7181033517)) (node (lf 16711868569) (lf 8781650099156684619868) (lf 16711868569) (lf 16711868569)) (lf 70926620958785) (lf 1035937875927810076))) (node (node (node (lf 92919001325703) (lf 9150593972437638709312) (lf 92919001325703) (lf 92919001325703)) (node (lf 12416622761) (lf 9445723834631716569100) (lf 12416622761) (lf 12416622761)) (lf 130307497681061) (lf 3211601)) (node (node (lf 10404224882845128286226) (lf 1062926485860220940) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 17114341567) (lf 120958896275516) (lf 17114341567) (lf 17114341567)) (lf 1007733) (lf 1026904287588679704)) (node (node (lf 11208532131) (lf 1112511168515915868) (lf 11208532131) (lf 11208532131)) (node (lf 6375989319) (lf 1153011673150914596) (lf 6375989319) (lf 6375989319)) (lf 68727329366109) (lf 1144037460319125600)) (node (node (lf 59927477723149) (lf 9445723832432693313544) (lf 59927477723149) (lf 59927477723149)) (lf 6241869907) (lf 3318163) (lf 1117024659453181980)))) (node (node (node (node (lf 548899) (lf 1080980470076440616) (lf 548899) (lf 548899)) (node (lf 16174620817) (lf 120955675049996) (lf 16174620817) (lf 16174620817)) (lf 69825498701911) (lf 3277083)) (node (node (lf 1216014782356905990) (lf 9371972933313251541088) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1126003273486450842) (lf 738668409583337486) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 1108012517094375590) (lf 3277151)) (node (node (lf 6241624093) (lf 14765416540) (lf 6241624093) (lf 6241624093)) (node (lf 581699) (lf 15972810832) (lf 581699) (lf 581699)) (lf 8389599349) (lf 1008893187614048286)) (node (node (lf 1026919682362613892) (lf 7231763262812585050120) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1531287651155091538) (lf 8707854102468317904964) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 9445872513900345000124) (lf 8412471988117571960860))) (node (node (node (lf 9463472261) (lf 1116998268757737516) (lf 9463472261) (lf 9463472261)) (node (lf 1482805) (lf 8191093036038052151308) (lf 1482805) (lf 1482805)) (lf 1843297) (lf 3309867)) (node (node (lf 10403111059) (lf 806229004821676040) (lf 10403111059) (lf 10403111059)) (node (lf 35738221912093) (lf 8781541969884674048014) (lf 35738221912093) (lf 35738221912093)) (lf 1639378441399517284) (lf 3285391)) (node (node (lf 6375596047) (lf 1062947928685772826) (lf 6375596047) (lf 6375596047)) (node (lf 127008023060679) (lf 8117450182627737239578) (lf 127008023060679) (lf 127008023060679)) (lf 991351) (lf 139647641436204)) (node (node (lf 2751766537) (lf 6936669400828223897608) (lf 2751766537) (lf 2751766537)) (node (lf 14967038103) (lf 9445732873716808532038) (lf 14967038103) (lf 14967038103)) (lf 9445881521099733975230) (lf 7084360458003596869660))) (node (node (node (lf 11208302727) (lf 139654083887148) (lf 11208302727) (lf 11208302727)) (node (lf 1564839) (lf 8191246158425383026700) (lf 1564839) (lf 1564839)) (lf 15504023779) (lf 3293509)) (node (node (lf 14429642887) (lf 891789700019830796) (lf 14429642887) (lf 14429642887)) (node (lf 1135012671898730652) (lf 130852219371546) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 140203907735783) (lf 3416479)) (node (node (lf 6509813789) (lf 1153029268759904324) (lf 6509813789) (lf 6509813789)) (node (lf 1486246157188972610) (lf 8191237164420267802660) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 8389615675) (lf 136352864796792)) (node (node (lf 1342130966965370924) (lf 8191237149027105013768) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14295834777) (lf 8781713150650979549278) (lf 14295834777) (lf 14295834777)) (lf 141304359002305) (lf 9298113862040845713436))) (node (node (node (lf 92919001391241) (lf 1135039060378615872) (lf 92919001391241) (lf 92919001391241)) (node (lf 12953526425) (lf 8781713105571002810380) (lf 12953526425) (lf 12953526425)) (lf 134705543946405) (lf 3342673)) (node (node (lf 87421711769747) (lf 1112519959240359948) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819226783) (lf 140750105870396) (lf 12819226783) (lf 12819226783)) (lf 2023669) (lf 783712106733486108)) (node (node (lf 29140078370853) (lf 1071986465699643500) (lf 29140078370853) (lf 29140078370853)) (node (lf 6375989263) (lf 9445723847825856102436) (lf 6375989263) (lf 6375989263)) (lf 141304224768237) (lf 1144040758854008934)) (node (node (lf 11142328850567594819598) (lf 78074720927756) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 6376087579) (lf 3227913) (lf 954849988058644510)))) (node (node (node (node (lf 1335429) (lf 1080990365681238056) (lf 1335429) (lf 1335429)) (node (lf 131953073651856) (lf 140746884644876) (lf 131953073651856) (lf 131953073651856)) (lf 105785658228184424664186958) (lf 3211553)) (node (node (lf 96217938927759) (lf 1144046261780856928) (lf 96217938927759) (lf 96217938927759)) (node (lf 35738222026797) (lf 7231970431693979353102) (lf 35738222026797) (lf 35738222026797)) (lf 8121016361) (lf 3514795)) (node (node (lf 121508719730843) (lf 15838666860) (lf 121508719730843) (lf 121508719730843)) (node (lf 1459221260487139394) (lf 130856648556636) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 7852564565) (lf 92368640770088)) (node (node (lf 6912598055) (lf 8781289765007005958152) (lf 6912598055) (lf 6912598055)) (node (lf 14832804037) (lf 9445732872617296904260) (lf 14832804037) (lf 14832804037)) (lf 2089087) (lf 810733698323677212))) (node (node (node (lf 13221601413) (lf 138551887888428) (lf 13221601413) (lf 13221601413)) (node (lf 846777897163571364) (lf 7231970430594467725324) (lf 846777897163571364) (lf 846777897163571364)) (lf 70925010329681) (lf 3408183)) (node (node (lf 1237015) (lf 1062947927477813256) (lf 1237015) (lf 1237015)) (node (lf 68723570745373) (lf 9445723835731228196878) (lf 68723570745373) (lf 68723570745373)) (lf 139104396091621) (lf 3359091)) (node (node (lf 105014032031887) (lf 98417297195044) (lf 105014032031887) (lf 105014032031887)) (node (lf 1035945575462789254) (lf 8117459189826991996954) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 2040055) (lf 109963646206010)) (node (node (lf 92919941079177) (lf 8707556831907562078216) (lf 92919941079177) (lf 92919941079177)) (node (lf 122609976533143) (lf 1071977664975962192) (lf 122609976533143) (lf 122609976533143)) (lf 70927023841401) (lf 8264979100320919928860))) (node (node (node (lf 13355835527) (lf 7084387492795500675124) (lf 13355835527) (lf 13355835527)) (node (lf 2023591) (lf 990868890010124300) (lf 2023591) (lf 2023591)) (lf 1876069) (lf 3227975)) (node (node (lf 3825410057) (lf 990868890009886732) (lf 3825410057) (lf 3825410057)) (node (lf 4228341807) (lf 11006509092) (lf 4228341807) (lf 4228341807)) (lf 139654084812974) (lf 3383707)) (node (node (lf 6509797401) (lf 990900781685899334) (lf 6509797401) (lf 6509797401)) (node (lf 1941725) (lf 891802891542118436) (lf 1941725) (lf 1941725)) (lf 17114816699) (lf 1135023663994601556)) (node (node (lf 3020201997) (lf 891787498379329544) (lf 3020201997) (lf 3020201997)) (lf 16711753881) (lf 141303419248833) (lf 1080987066340999196))) (node (node (node (lf 7379454313395251101828) (lf 1035953272043389028) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 9150449853405299277976) (lf 103363622961166) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1099004218327990436) (lf 3408215)) (node (node (lf 102265185861787) (lf 12013748250) (lf 102265185861787) (lf 102265185861787)) (node (lf 1581121) (lf 122058944790596) (lf 1581121) (lf 1581121)) (lf 2007219) (lf 954848892573876252)) (node (node (lf 99517145063587) (lf 5682227753418909384712) (lf 99517145063587) (lf 99517145063587)) (node (lf 22549241934) (lf 8781532987974186729532) (lf 22549241934) (lf 22549241934)) (lf 139105067049149) (lf 1080949682676662296)) (node (node (lf 16040583343) (lf 7305550241306580729868) (lf 16040583343) (lf 16040583343)) (lf 68725718605909) (lf 3244301) (lf 1144001175226777630))))) (node (node (node (node (node (lf 286725) (lf 954855485616783400) (lf 286725) (lf 286725)) (node (lf 11745435793) (lf 9445372553860781031436) (lf 11745435793) (lf 11745435793)) (lf 68725718556701) (lf 3211535)) (node (node (lf 147336437276676) (lf 136355549610104) (lf 147336437276676) (lf 147336437276676)) (node (lf 94905178124558541550665754) (lf 122055320911886) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7449927751) (lf 3490139)) (node (node (lf 4093878299) (lf 13154803780) (lf 4093878299) (lf 4093878299)) (node (lf 141300197744829) (lf 120959567364166) (lf 141300197744829) (lf 141300197744829)) (lf 2056419) (lf 131951865495580)) (node (node (lf 125905424130181) (lf 8190984947447971807240) (lf 125905424130181) (lf 125905424130181)) (node (lf 14430150867) (lf 8707755023276515573828) (lf 14430150867) (lf 14430150867)) (lf 141304224653501) (lf 1080950782456741916))) (node (node (node (lf 1089541) (lf 1135006070465789996) (lf 1089541) (lf 1089541)) (node (lf 483379) (lf 8117261023746805940236) (lf 483379) (lf 483379)) (lf 140202833862815) (lf 3227941)) (node (node (lf 95668115988614) (lf 1117024664285020260) (lf 95668115988614) (lf 95668115988614)) (node (lf 68723570860085) (lf 8117450176030667472910) (lf 68723570860085) (lf 68723570860085)) (lf 8255283307) (lf 3244397)) (node (node (lf 990895282651873420) (lf 882803943590625306) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 15369674949) (lf 140753327095916) (lf 15369674949) (lf 15369674949)) (lf 16712114357) (lf 1026913083681701928)) (node (node (lf 15503581351) (lf 107761266884616) (lf 15503581351) (lf 15503581351)) (node (lf 12618104422856248672278) (lf 1071965570347958342) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 141304358887647) (lf 131951864676380))) (node (node (node (lf 1543577607) (lf 1008923970718318636) (lf 1543577607) (lf 1543577607)) (node (lf 1564857) (lf 8117450174931155845132) (lf 1564857) (lf 1564857)) (lf 8657838173) (lf 3522875)) (node (node (lf 10671562903) (lf 738667308125552652) (lf 10671562903) (lf 10671562903)) (node (lf 139100906021045) (lf 90170288537626) (lf 139100906021045) (lf 139100906021045)) (lf 1957999) (lf 3375481)) (node (node (lf 855771350710796430) (lf 891820486345408580) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13490495625) (lf 8191345245313766752282) (lf 13490495625) (lf 13490495625)) (lf 8658034745) (lf 1008911879311720512)) (node (node (lf 12416524425) (lf 7231970428395444469768) (lf 12416524425) (lf 12416524425)) (node (lf 15101255833) (lf 1153051255569743952) (lf 15101255833) (lf 15101255833)) (lf 70926889590881) (lf 8265006121918684200988))) (node (node (node (lf 1188963496369373188) (lf 1080987068354265146) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8120639529) (lf 8191345237617185357836) (lf 8120639529) (lf 8120639529)) (lf 7852564549) (lf 3293515)) (node (node (lf 32437673631771) (lf 1112511163147206668) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953575611) (lf 107764756545596) (lf 12953575611) (lf 12953575611)) (lf 17248952559) (lf 131956428505155)) (node (node (lf 1297089473536032792) (lf 129754385449040) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 6376005711) (lf 999889283538616356) (lf 6376005711) (lf 6376005711)) (lf 70926889492573) (lf 131956428898400)) (node (node (lf 33538124849165) (lf 8191345235418162102280) (lf 33538124849165) (lf 33538124849165)) (lf 1117015867253129368) (lf 9482761497348356702400) (lf 9150611967044938924060)))) (node (node (node (node (lf 548871) (lf 1035937876733116456) (lf 548871) (lf 548871)) (node (lf 16174669969) (lf 107761535320076) (lf 16174669969) (lf 16174669969)) (lf 16980386013) (lf 3326223)) (node (node (lf 10537246853) (lf 1080987070233313366) (lf 10537246853) (lf 10537246853)) (node (lf 138001528610971) (lf 7231817309306648477710) (lf 138001528610971) (lf 138001528610971)) (lf 131407143297191) (lf 3342685)) (node (node (lf 51131384569883) (lf 1466448) (lf 51131384569883) (lf 51131384569883)) (node (lf 17248559289) (lf 14764703824) (lf 17248559289) (lf 17248559289)) (lf 1859763) (lf 86871082631198)) (node (node (lf 1026913085091496068) (lf 78074452492296) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1744981) (lf 999906875724660804) (lf 1744981) (lf 1744981)) (lf 139104664395965) (lf 6862945485923151052828))) (node (node (node (lf 2483134469) (lf 1135009369000722476) (lf 2483134469) (lf 2483134469)) (node (lf 1532083) (lf 7305649320498383061004) (lf 1532083) (lf 1532083)) (lf 139653010940062) (lf 3162411)) (node (node (lf 9731940489) (lf 1144052859924365436) (lf 9731940489) (lf 9731940489)) (node (lf 35738221977645) (lf 9445615749340171108366) (lf 35738221977645) (lf 35738221977645)) (lf 1941613) (lf 3162479)) (node (node (lf 6375596059) (lf 990890334647713818) (lf 6375596059) (lf 6375596059)) (node (lf 12027664488512300269574) (lf 8707709964190497603610) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16443547861) (lf 123154966773804)) (node (node (lf 22542605918217) (lf 122054918258696) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430134471) (lf 8781641079862801956934) (lf 14430134471) (lf 14430134471)) (lf 140203773386943) (lf 9150368772665060474908))) (node (node (node (lf 4764852231) (lf 1117015860944044076) (lf 4764852231) (lf 4764852231)) (node (lf 1564851) (lf 9445615748240659480588) (lf 1564851) (lf 1564851)) (lf 17248821471) (lf 3178821)) (node (node (lf 14429642899) (lf 1112496869495832588) (lf 14429642899) (lf 14429642899)) (node (lf 139100905971869) (lf 10335420442) (lf 139100905971869) (lf 139100905971869)) (lf 13503584176538449985582) (lf 3187075)) (node (node (lf 999903581552427150) (lf 1112518863486812228) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 745539) (lf 7305793448880598712356) (lf 745539) (lf 745539)) (lf 1153058410315284664) (lf 125357748519012)) (node (node (lf 7181131821) (lf 7305793433487435923464) (lf 7181131821) (lf 7181131821)) (node (lf 15101239497) (lf 9445732885811436437596) (lf 15101239497) (lf 15101239497)) (lf 14167680482238421467232) (lf 131954818383900))) (node (node (node (lf 84122371432581) (lf 9298167925027583557696) (lf 84122371432581) (lf 84122371432581)) (node (lf 12416622745) (lf 8707863078881247084556) (lf 12416622745) (lf 12416622745)) (lf 125909316706469) (lf 3244369)) (node (node (lf 10404368998033204142098) (lf 1071933684510515212) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12819325103) (lf 122058407919676) (lf 12819325103) (lf 12819325103)) (lf 958547) (lf 711654512695427100)) (node (node (lf 15235063971) (lf 1112519964609069148) (lf 15235063971) (lf 15235063971)) (node (lf 7449731143) (lf 8191345250811324891172) (lf 7449731143) (lf 7449731143)) (lf 68726792364093) (lf 1035953268285292644)) (node (node (lf 1433647) (lf 8707863076682223829000) (lf 1433647) (lf 1433647)) (lf 8255152219) (lf 3383707) (lf 1135039057962696732)))) (node (node (node (node (lf 9518817198302440767492) (lf 1080987067146305576) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 16174817425) (lf 122055186694156) (lf 16174817425) (lf 16174817425)) (lf 53332690001951) (lf 3293467)) (node (node (lf 1216014783430647814) (lf 1080990369439334496) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1126004372998078618) (lf 8117306060842591354894) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1108016365720617126) (lf 3293535)) (node (node (lf 51131384569869) (lf 14899634270) (lf 51131384569869) (lf 51131384569869)) (node (lf 680003) (lf 17180917840) (lf 680003) (lf 680003)) (lf 8121131093) (lf 1116979578671136798)) (node (node (lf 1368103) (lf 7305550239107557474312) (lf 1368103) (lf 1368103)) (node (lf 1531287650685304900) (lf 8781641078763290329156) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 9445872513899808129212) (lf 8486258964412544385052))) (node (node (node (lf 11074084997) (lf 1135012667535654956) (lf 11074084997) (lf 11074084997)) (node (lf 93091568025198314593337380) (lf 8707601870102859120652) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 53332690051153) (lf 3326251)) (node (node (lf 14161207443) (lf 891811141637423112) (lf 14161207443) (lf 14161207443)) (node (lf 68723839311917) (lf 8191345238716696985614) (lf 68723839311917) (lf 68723839311917)) (lf 1639370194860933164) (lf 3309935)) (node (node (lf 52228882915343) (lf 1112496871106445348) (lf 52228882915343) (lf 52228882915343)) (node (lf 126458200129735) (lf 8191237158922709663770) (lf 126458200129735) (lf 126458200129735)) (lf 1040503) (lf 109962840899630)) (node (node (lf 3825541129) (lf 7231817306008113594376) (lf 3825541129) (lf 3825541129)) (node (lf 14430036119) (lf 8781713137456840015942) (lf 14430036119) (lf 14430036119)) (lf 9445881518900173848766) (lf 8264952078723155656732))) (node (node (node (lf 13355786375) (lf 1135043453861691436) (lf 13355786375) (lf 13355786375)) (node (lf 1564823) (lf 8707754992490189996044) (lf 1564823) (lf 1564823)) (lf 15369789603) (lf 3342661)) (node (node (lf 7895918115861830975622) (lf 1112497969007476748) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1135011022429913244) (lf 103365099356196) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 140203773452463) (lf 3441021)) (node (node (lf 4362330137) (lf 1153057307447263300) (lf 4362330137) (lf 4362330137)) (node (lf 1810629) (lf 8707745998485074772004) (lf 1810629) (lf 1810629)) (lf 8523833403) (lf 138551888052348)) (node (node (lf 1342130966965354530) (lf 8707745983091911983112) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 16711852185) (lf 141304358969537) (lf 8265105201110486532124))) (node (node (node (lf 110511187435657) (lf 1144046259633373248) (lf 110511187435657) (lf 110511187435657)) (node (lf 16711688377) (lf 9445795892225754628108) (lf 16711688377) (lf 16711688377)) (lf 1099008066820260036) (lf 3375445)) (node (node (lf 102815008792731) (lf 1153019920293822476) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325167) (lf 108864805060676) (lf 17114325167) (lf 17114325167)) (lf 2056437) (lf 810733704497758236)) (node (node (lf 55528894341157) (lf 1112519965682810988) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449731087) (lf 8781713118765142343716) (lf 7449731087) (lf 7449731087)) (lf 141304224768221) (lf 136355549151352)) (node (node (lf 11745419407) (lf 6051171644292049518604) (lf 11745419407) (lf 11745419407)) (lf 104576584825608357357961242) (lf 3326217) (lf 963857187447603230)))) (node (node (node (node (lf 1204359) (lf 1117024660258488360) (lf 1204359) (lf 1204359)) (node (lf 131954281660560) (lf 6051225687487578062860) (lf 131954281660560) (lf 131954281660560)) (lf 105784551419033653416149022) (lf 3277089)) (node (node (lf 783713206245908614) (lf 9298276029010826690656) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 35738222026781) (lf 7305757407988951777294) (lf 35738222026781) (lf 35738222026781)) (lf 8120999977) (lf 3228009)) (node (node (lf 103364630364300) (lf 16577822828) (lf 103364630364300) (lf 103364630364300)) (node (lf 1459212463387459588) (lf 140752253354076) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 7852564533) (lf 783718703803252776)) (node (node (lf 15503532199) (lf 9445372551661757775880) (lf 15503532199) (lf 15503532199)) (node (lf 16443482325) (lf 8781713136357328388164) (lf 16443482325) (lf 16443482325)) (lf 70927023726687) (lf 837755296490553372))) (node (node (node (lf 13221798021) (lf 139651399532588) (lf 13221798021) (lf 13221798021)) (node (lf 1098981675520925874) (lf 7305757406889440149516) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 6510338129) (lf 3424567)) (node (node (lf 2080579607) (lf 1071955126732570632) (lf 2080579607) (lf 2080579607)) (node (lf 95509714830349899919622172) (lf 8707863079980758712334) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 16175177957) (lf 3391859)) (node (node (lf 122606218076303) (lf 1062947929356861476) (lf 122606218076303) (lf 122606218076303)) (node (lf 126458200121478) (lf 8707755000186771390490) (lf 126458200121478) (lf 126458200121478)) (lf 2089207) (lf 1008908580776837178)) (node (node (lf 11342766217) (lf 8781343808202534502408) (lf 11342766217) (lf 11342766217)) (node (lf 9076798001593970114710) (lf 1153042459476590672) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70927023841377) (lf 1080966175619760156))) (node (node (node (lf 13355901063) (lf 9297996781644673400884) (lf 13355901063) (lf 13355901063)) (node (lf 2023575) (lf 999876089399083020) (lf 2023575) (lf 2023575)) (lf 6778806341) (lf 3293511)) (node (node (lf 10268893321) (lf 990890333708189708) (lf 10268893321) (lf 10268893321)) (node (lf 4228341791) (lf 120957285662756) (lf 4228341791) (lf 4228341791)) (lf 1144046262788341934) (lf 3408255)) (node (node (lf 6510092317) (lf 1112510067527876678) (lf 6510092317) (lf 6510092317)) (node (lf 1810573) (lf 8117459195324550135844) (lf 1810573) (lf 1810573)) (lf 139654890217658) (lf 1008923973939626070)) (node (node (lf 7315234853) (lf 8117459179931387346952) (lf 7315234853) (lf 7315234853)) (lf 1117015867253227720) (lf 9482770506747171700960) (lf 9298167905236374257692))) (node (node (node (lf 7379454317793297612932) (lf 131956697792612) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1531963) (lf 107761669537806) (lf 1531963) (lf 1531963)) (lf 1099008066820014244) (lf 3424599)) (node (node (lf 102265051635858) (lf 16577151002) (lf 102265051635858) (lf 102265051635858)) (node (lf 8657575999) (lf 129755526299716) (lf 8657575999) (lf 8657575999)) (lf 2056439) (lf 963856091828633628)) (node (node (lf 125905424130211) (lf 6936606350433440595976) (lf 125905424130211) (lf 125905424130211)) (node (lf 184724396580942) (lf 8117459208518689669180) (lf 184724396580942) (lf 184724396580942)) (lf 141304224719085) (lf 109961363685400)) (node (node (lf 16040452239) (lf 8117206980551277395980) (lf 16040452239) (lf 16040452239)) (lf 51133398294557) (lf 3260685) (lf 8264925058224903012382))))) (node (node (node (node (node (lf 548869) (lf 1008898681950535720) (lf 548869) (lf 548869)) (node (lf 16174669993) (lf 84671790792716) (lf 16174669993) (lf 16174669993)) (lf 12839366271999406669852) (lf 3244303)) (node (node (lf 147337511018500) (lf 138554572865660) (lf 147337511018500) (lf 147337511018500)) (node (lf 105016045559963) (lf 129751902421006) (lf 105016045559963) (lf 105016045559963)) (lf 6912794663) (lf 3178845)) (node (node (lf 6241361947) (lf 16577495108) (lf 6241361947) (lf 6241361947)) (node (lf 17248559295) (lf 129755660517446) (lf 17248559295) (lf 17248559295)) (lf 2056403) (lf 1116978479159509020)) (node (node (lf 125906229436549) (lf 8707493781512778776584) (lf 125906229436549) (lf 125906229436549)) (node (lf 14295916691) (lf 8781541999571487998020) (lf 14295916691) (lf 14295916691)) (lf 141304224522429) (lf 9371657643955939688476))) (node (node (node (lf 872488965) (lf 864793387331960876) (lf 872488965) (lf 872488965)) (node (lf 417827) (lf 8707556834106585333772) (lf 417827) (lf 417827)) (lf 140202699579551) (lf 3309861)) (node (node (lf 79724190736521) (lf 1117024664419237990) (lf 79724190736521) (lf 79724190736521)) (node (lf 33539064438813) (lf 8191237152325639897102) (lf 33539064438813) (lf 33539064438813)) (lf 893035) (lf 3260781)) (node (node (lf 120958896808076) (lf 1112496870435356698) (lf 120958896808076) (lf 120958896808076)) (node (lf 1026937276696404100) (lf 738675006653104154) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 16980549861) (lf 131952670801960)) (node (node (lf 15503515783) (lf 108860778528776) (lf 15503515783) (lf 15503515783)) (node (lf 12618104419007622332438) (lf 1153030364848586822) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 141304358887615) (lf 1116978477548273692))) (node (node (node (lf 4764803079) (lf 1144031961552699436) (lf 4764803079) (lf 4764803079)) (node (lf 1515687) (lf 8191237151226128269324) (lf 1515687) (lf 1515687)) (lf 8657838161) (lf 3309885)) (node (node (lf 10268893319) (lf 806234502648332300) (lf 10268893319) (lf 10268893319)) (node (lf 139100906021021) (lf 103364428267546) (lf 139100906021021) (lf 139100906021021)) (lf 69826438324271) (lf 3424633)) (node (node (lf 999886538786652302) (lf 1112497972765573188) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 110514207752328) (lf 8707854079378573721626) (lf 110514207752328) (lf 110514207752328)) (lf 13872528070710259515448) (lf 1026926277821235264)) (node (node (lf 828755251310133384) (lf 7305757404690416893960) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16711868617) (lf 1153052355081388112) (lf 16711868617) (lf 16711868617)) (lf 70926889590849) (lf 1008916278163537948))) (node (node (node (lf 1188972292462395396) (lf 8412724209487914467392) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 8120639513) (lf 8707854071681992327180) (lf 8120639513) (lf 8120639513)) (lf 6778560549) (lf 3342667)) (node (node (lf 50031738724379) (lf 1062926485121556492) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575599) (lf 108864268189756) (lf 12953575599) (lf 12953575599)) (lf 17248952557) (lf 702645114417414168)) (node (node (lf 1335331) (lf 135805524607056) (lf 1335331) (lf 1335331)) (node (lf 7449747535) (lf 1062939679261327396) (lf 7449747535) (lf 7449747535)) (lf 70926889492541) (lf 1117015862554853472)) (node (node (lf 59927477723173) (lf 8707854069482969071624) (lf 59927477723173) (lf 59927477723173)) (lf 1117015867118911640) (lf 3162371) (lf 1080990364875931676)))) (node (node (node (node (lf 286739) (lf 131954818482216) (lf 286739) (lf 286739)) (node (lf 12953395345) (lf 108861046964236) (lf 12953395345) (lf 12953395345)) (lf 1135030266232471708) (lf 3162395)) (node (node (lf 85771571798148) (lf 1080989269927690336) (lf 85771571798148) (lf 85771571798148)) (node (lf 855787295844221082) (lf 7231862345302922264590) (lf 855787295844221082) (lf 855787295844221082)) (lf 1108016365720846534) (lf 3162463)) (node (node (lf 4093878285) (lf 974928) (lf 4093878285) (lf 4093878285)) (node (lf 1153027620231151800) (lf 14898937936) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1728691) (lf 109961767157790)) (node (node (lf 8412526037914533249156) (lf 5682236760618164142088) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 51132995625029) (lf 1062957271447371844) (lf 51132995625029) (lf 51132995625029)) (lf 9445872513900345131228) (lf 900812294920142876))) (node (node (node (lf 4630618117) (lf 109964048203820) (lf 4630618117) (lf 4630618117)) (node (lf 1466531) (lf 738667310071709708) (lf 1466531) (lf 1466531)) (lf 1144037465621446814) (lf 3195179)) (node (node (lf 79724123619464) (lf 806221308240166920) (lf 79724123619464) (lf 79724123619464)) (node (lf 35738221977629) (lf 8117459183229922230286) (lf 35738221977629) (lf 35738221977629)) (lf 68726792478765) (lf 3211631)) (node (node (lf 2080563215) (lf 999897533902471194) (lf 2080563215) (lf 2080563215)) (node (lf 12027736546106338197510) (lf 7305793443383040573466) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16443547829) (lf 16107307052)) (node (node (lf 2751782921) (lf 129751499767816) (lf 2751782921) (lf 2751782921)) (node (lf 14430134423) (lf 9445723866517553774662) (lf 14430134423) (lf 14430134423)) (lf 9445881521099734106334) (lf 9297942725255005323292))) (node (node (node (lf 9597689991) (lf 1144037459110920236) (lf 9597689991) (lf 9597689991)) (node (lf 1466535) (lf 891789697402585100) (lf 1466535) (lf 1466535)) (lf 17248821469) (lf 3195205)) (node (node (lf 10671546503) (lf 891789696731340812) (lf 10671546503) (lf 10671546503)) (node (lf 864795044787683484) (lf 120956614574106) (lf 864795044787683484) (lf 864795044787683484)) (lf 13503584176538181550126) (lf 3219847)) (node (node (lf 2080612377) (lf 1071964475467087940) (lf 2080612377) (lf 2080612377)) (node (lf 876611) (lf 882795692287361060) (lf 876611) (lf 876611)) (lf 2056315) (lf 126457260146790)) (node (node (lf 1342104577880981538) (lf 882780299124572168) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 15101239449) (lf 8781713149551467921500) (lf 15101239449) (lf 15101239449)) (lf 14167680482238421270592) (lf 1117002669220626460))) (node (node (node (lf 110511187370117) (lf 9371954901322555981888) (lf 110511187370117) (lf 110511187370117)) (node (lf 16711622837) (lf 8781650055176219508748) (lf 16711622837) (lf 16711622837)) (lf 134706081079461) (lf 3260753)) (node (node (lf 10404369013426501156891) (lf 1071955127001006092) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12819325087) (lf 129754989428796) (lf 12819325087) (lf 12819325087)) (lf 1007699) (lf 756690508969213980)) (node (node (lf 1017911383462019235) (lf 1153057309057876060) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 5302181903) (lf 8707854084876131860516) (lf 5302181903) (lf 5302181903)) (lf 114852675792889672658419772) (lf 1117018061578109028)) (node (node (lf 3154436111) (lf 8781650052977196253192) (lf 3154436111) (lf 3154436111)) (lf 6241869851) (lf 3178761) (lf 9298275991627431346204)))) (node (node (node (node (lf 1106053) (lf 9371954888128416448552) (lf 1106053) (lf 1106053)) (node (lf 105564794585232) (lf 129751768203276) (lf 105564794585232) (lf 105564794585232)) (lf 69825498701855) (lf 3326235)) (node (node (lf 1216014783430770703) (lf 1117024664016584800) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1548349) (lf 8191093037137563779086) (lf 1548349) (lf 1548349)) (lf 8121016421) (lf 3318163)) (node (node (lf 103914386186381) (lf 15838576691) (lf 103914386186381) (lf 103914386186381)) (node (lf 811075) (lf 122060555403356) (lf 811075) (lf 811075)) (lf 8389566565) (lf 1134993977180651550)) (node (node (lf 3154452519) (lf 8117206978352254140424) (lf 3154452519) (lf 3154452519)) (node (lf 14832804051) (lf 9445723865418042146884) (lf 14832804051) (lf 14832804051)) (lf 9335178535360133824700) (lf 1080956280014962716))) (node (node (node (lf 13221568645) (lf 1144019866924613676) (lf 13221568645) (lf 13221568645)) (node (lf 103916265447589) (lf 8781388846397831544844) (lf 103916265447589) (lf 103916265447589)) (lf 70925010329693) (lf 3440943)) (node (node (lf 14161240211) (lf 990890333439754248) (lf 14161240211) (lf 14161240211)) (node (lf 33538661785629) (lf 8707854072781503954958) (lf 33538661785629) (lf 33538661785629)) (lf 1639378441399517228) (lf 3342703)) (node (node (lf 87421577519247) (lf 891811143516471332) (lf 87421577519247) (lf 87421577519247)) (node (lf 117661167575174) (lf 8781532969282489057306) (lf 117661167575174) (lf 117661167575174)) (lf 974951) (lf 1116988374764159022)) (node (node (lf 10920724715757726105608) (lf 7305604282303086018568) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 122609976631495) (lf 999920069864292432) (lf 122609976631495) (lf 122609976631495)) (lf 9408965512754617893054) (lf 9297969746852769595420))) (node (node (node (lf 10134610055) (lf 1144050653250650156) (lf 10134610055) (lf 10134610055)) (node (lf 2023615) (lf 8781541968785162420236) (lf 2023615) (lf 2023615)) (lf 15504007331) (lf 3162439)) (node (node (lf 1253401) (lf 98415686582284) (lf 1253401) (lf 1253401)) (node (lf 1135012671898681500) (lf 107763145932836) (lf 1135012671898681500) (lf 1135012671898681500)) (lf 139654084813030) (lf 3539325)) (node (node (lf 6509813785) (lf 108863664291910) (lf 6509813785) (lf 6509813785)) (node (lf 1941701) (lf 8781532974780047196196) (lf 1941701) (lf 1941701)) (lf 17114833147) (lf 139651399680126)) (node (node (lf 1342130966965370914) (lf 8781532959386884407304) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 16711950537) (lf 141304224751809) (lf 1080981568782778396))) (node (node (node (lf 6198790635083801870468) (lf 1135023667752697940) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12416524441) (lf 84671925010446) (lf 12416524441) (lf 12416524441)) (lf 1099008066820260004) (lf 3391829)) (node (node (lf 837756402579759250) (lf 1153057303689166860) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 17114325151) (lf 13153992772) (lf 17114325151) (lf 17114325151)) (lf 2007267) (lf 837755302262030364)) (node (node (lf 88255274378863047984037892) (lf 5239505895649074839560) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 184724396580942) (lf 9445795905419894161444) (lf 184724396580942) (lf 184724396580942)) (lf 141304224768189) (lf 138554572406908)) (node (node (lf 16040452263) (lf 6936615359831718608908) (lf 16040452263) (lf 16040452263)) (lf 1810525) (lf 3178765) (lf 1008893184392396830)))) (node (node (node (node (lf 1335431) (lf 1135039058768003112) (lf 1335431) (lf 1335431)) (node (lf 1080969475363504272) (lf 6936669403027247153164) (lf 1080969475363504272) (lf 1080969475363504272)) (lf 105785658228184424664186910) (lf 3326241)) (node (node (lf 86871083442310) (lf 9372063005305799114848) (lf 86871083442310) (lf 86871083442310)) (node (lf 68723839311931) (lf 8117414147233648443406) (lf 68723839311931) (lf 68723839311931)) (lf 197920146899044) (lf 3309929)) (node (node (lf 120956816408716) (lf 15973376110) (lf 120956816408716) (lf 120956816408716)) (node (lf 1459221259480481796) (lf 129757271130206) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16980582645) (lf 837761899331797032)) (node (node (lf 11745419427) (lf 84671522357256) (lf 11745419427) (lf 11745419427)) (node (lf 16443416773) (lf 990900775847329862) (lf 16443416773) (lf 16443416773)) (lf 115457138711704186634747966) (lf 864776894657429532))) (node (node (node (lf 882795696314450053) (lf 963886874261880876) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1098979476296319140) (lf 8117414146134136815628) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 8657838175) (lf 3522871)) (node (node (lf 5838675991) (lf 1153019920025387016) (lf 5838675991) (lf 5838675991)) (node (lf 106115557187765) (lf 8781650056275731136526) (lf 106115557187765) (lf 106115557187765)) (lf 16980517101) (lf 3506547)) (node (node (lf 122608365592731) (lf 1112519960850972708) (lf 122608365592731) (lf 122608365592731)) (node (lf 13490512069) (lf 990876586591518746) (lf 13490512069) (lf 13490512069)) (lf 2023655) (lf 1116994971833925690)) (node (node (lf 12416524453) (lf 7231862342004387381256) (lf 12416524453) (lf 12416524453)) (node (lf 14430150809) (lf 1062971565098647632) (lf 14430150809) (lf 14430150809)) (lf 70927023841345) (lf 9150422815860589019164))) (node (node (node (lf 13356032135) (lf 9298023803242437673012) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361316282518) (lf 1062926485121794060) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 7852630117) (lf 3162443)) (node (node (lf 12416393353) (lf 990868891822161932) (lf 12416393353) (lf 12416393353)) (node (lf 8523341883) (lf 122056797306916) (lf 8523341883) (lf 8523341883)) (lf 139654017630382) (lf 3441023)) (node (node (lf 1297089471254331416) (lf 1112511167039520838) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1941645) (lf 8191246171619522560036) (lf 1941645) (lf 1941645)) (lf 2072701) (lf 1144031962760986710)) (node (node (lf 4094009357) (lf 8191246156226359771144) (lf 4094009357) (lf 4094009357)) (lf 1008923978503880856) (lf 9482770506747171700928) (lf 9371954881531346681884))) (node (node (node (lf 7379454317793767399558) (lf 1117018065336205412) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 4094124059) (lf 108861181181966) (lf 4094124059) (lf 4094124059)) (lf 1892455) (lf 3490135)) (node (node (lf 102265185853586) (lf 12013830180) (lf 102265185853586) (lf 102265185853586)) (node (lf 4362575929) (lf 130855037943876) (lf 4362575929) (lf 4362575929)) (lf 2023651) (lf 1008892088102420508)) (node (node (lf 125906229436579) (lf 7231754255613330292744) (lf 125906229436579) (lf 125906229436579)) (node (lf 22549364817) (lf 8781641074365243818044) (lf 22549364817) (lf 22549364817)) (lf 141304224719069) (lf 1080987066072563736)) (node (node (lf 131403384938639) (lf 8190993956846249820172) (lf 131403384938639) (lf 131403384938639)) (lf 68725987057749) (lf 3293453) (lf 8264979101420431556638))))))
set_option maxRecDepth 524288 in
private def p22312 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18d632486348c53192431446178c92185a306c6490c19197e367865e87eb1a6c1fa467f8d3619fa34ec6d30d79198636986608d2f1b4c36846418da61902347c6970dc1191e34b86468d0b1b0c34e465b8d86196a31dc6cd0c75005636680148d071b3435646658d9a1a3a278c6c109e1198e35f84f087eb1a141fa46618d060fd21a9c66306a5197e33083528c7b19941a9463b8cbe0d4a120c63d0481179e31d8240802b179c00a4c39862211840158cc097cf0dbc5f34c138a7e30e2604c53d1825301e29f8c068d6714fc60445af8a7a16ba14ac22d052916de29e85b68b6314f42d845b58a7a16d205cc2310171124e29f8492891f14fc24744918a7e124224ac53f092905be117816e877b15041de45038a0631a2349c6b30d25334632785f08bd30c442f44ccf83ea1662666c1f504bd1ad634b86b4999716742664cc983fa13622fcc6cf0bf117a60f185e88bf317e46634cc580a23312663c1e3010d3316029825e9987128c2664cc1863e32fe32884b4997700bc65d4cbd804e32ea2fac6490be932ee1bd80818cd632b4042407f80fe005c0404cb98ada102265bc04718ed2fb622685e2832709042788bed0c75062e0c9801b031507fe02c81ff014132d609b825e974b2e941b5836d178132ce06f80769447043c5114cb18c66185231fc2410c9618fa308c6cf0c2132ae09e8caa943f32c450f8107147d32c60818111165532be2f88cad8d9e17e2655c0f91953007404f4c958ada12da307c0270c1d18b664a862c994f169c10084da994b043c08281131449328e22284089943159c2b68aba9933005c64c4c8d991a029a35ec6bd09e1327e078800f03a932760828113167d326e00f818c9933007c0c44a23820a288a2f4c02f08c217a264bc6890cd51a8e35186cf0cd531265ff846118913256366864c8cfb1b2433e4291845a0a42053c04f014e0282645c5a51915187e324861e974b2ec45d2837117412ec61b383651761324e27b85050b2d32462d284da8ab315641484c8f886e1022646c1ed03a1180632486008c3b1acc30e46898d9e1a22645c44d0859322602780a7013d321e0898408990b009c0434c7f8a8214f42184c798a8214f42144c69849e1434248469f8056119c0d9869f063d183e04285f70bf21b34367860f0be203b4004806698cb0da46348c79088631fc1aa8c65088e2aec641c05b18f92f362238bcc98ff111c63f4c81873a15241f04c7f98d22c0263ec33f181531e62218c6906c631e42238b8898f331a41b18355088e2eba63bc02700cd31a66348c77088631e263dc1e3011131e61aa8363160931de634836315e9184e359861298eb139426d4c73876210a2634cc6506ce0da4219844318d1160601b807c8aef15dc2c0851098e301541a0833898d30ec421485a518d2016c605833f15fd31a655583551571319e634808698cb319c6324c6f8ada07ac08a84b717be0222636c231045e008a635c08518d32f7c25b4c6786ca110c1aa8b1698cb0d9457d4c638b4a1772622c02f18893186221837e8d531a5c3544c5f807a0c9a60fc53d05e2307a2d9c53d0b65317601b8345064d08f6115826d04790a3e116828e8ccf199c1a94c5b8c9e19aa62cc08718af0de462ac6010c9219ca147c2ef051d314e03385f38d8617ca628c6cf0d45313e1e28430850b08940728284989b089414246db849209140a246d98db61b62625c3f3026a03b2327c6cf0c9d3126328831e988f17dc0424c45810a0c74621c6010c921952620c65b0d86181a61fc68f0d9a19a261ec36f009a022461dcbe5012530e60ce8492986f09540704c35941a040c5644c3381820e041d34c1d8a763072618c3b1085530be1cb8510985b14ec13c8c1c98570bd426c454d8a7609e42a64c298a761532613c52b047d308629e85570b5d19de36986768d9708ac16582690a5608f2363c53f18411ae636486c68c5718ac35c86ca958f08ac134823c8297040c5634147828e09540a5461b8bf21b3c30d4c2588a611d2611c22b04791aee29d852504de15322f6c5ed0d7613c2610c453092518e63698638983f156c2d94c1d8a3e153260dc50904bd3066297823f845608fa60bc1e3182b129c25b46798db619e2609c5570b6116660b581a8847708ac11d45958b3213d42ca4293845a1564149447d8a7e068422b849088f311e427b847c9823091412981c6915721c445485bf1155303e2968474981b0c34183825e98170ec419b469f8ca612842f5c5eb0d3d194635286378d8619421d4c539075107ce0f982410c6e1b2431e4c09833a1252603c1a508a61242602c09f014201ec03c80d105e609dc5eb4c038d9a18b2600c31108c200ac18f45e9810e17ec2f48651063d2ffe23084b497fb09a4187468b8d661a2a5fdc31108d20c7a5fcc31108d200c418f4bf7805206cc03346338bd618ca0bcc03106220c7c0bc8bf58ca6189e34b86268c5f1b3c3174bf3812a2f865f0862e97bb00b45ee808697e3011c0334bef874a13c433d8bed8da61af232bc6cd0cad188e31186cf0be12fae0e0807a97d318b436685f697cf013404a4be58bee180e366860297c71b343074be18d9e18125efc6a90d2e17fa5eec1770bf61896361862497b7118c25a4bd987020e925ebc53f033a097a453c17d030a008a40ec8a709322072064c3bd01920f9a5eac05d0679) (ReplayFast.packedGroup 6 0x31c06180229c33316c1bc4e178056019270ac02f010d384e1b480948b0f161c2074e118202103a09acbe30c060dcc09a4e0f995a19ac1bd4e0d88c20c7a140c02f0501382e06680228d3f0c4434f4e098a7e14f426f4e078a6208fa36ec0cb00451a5e34b86dc9c0b0da404b4e0386d20dea700cc5b06f51f9e24d87e69bff14fc29e84d69bfb010c0334dfb8086371a6fcccc500f937de407887d093a22126fac3bd06660f9a6f9c4a306ce18ea61dc043187531d62d28c749be304a41d184229bdf04a42154ded82160fbc0764de7889a379a6f5c3e906ca197a6f4c04d065d379e1d88cf49baf32b43018dd7010937960178db09bc716742104de184ee071a6efc04d0659377601b83410d79376e1b884a9199537662ff860b010e375e00080929bab129c0ea4dd3808e0cb26e8cc5b0639373e01780849b9b0d0c03e83cb066d372e0d28490833f008c636819f04bd363e171859e910700b42318d8e8aab1554626487f8a3210142b8487b85920c3a408c05b0141203602a8337078a01e2405c87b1022203424b880a90f721fc24e849b10f521fe441849910fd37266008c390c6e0d2c336837a9b8f0da41bd8da9012937162ab85b2991f0fa46474dc3805a07a40434dc1800202126dfc36706f536f62d284dc9b77011c6dcccbd1b261a6a28dc1110102367a1c9c04700560c442f886590cd60194196837901b210f40ad8085188a17ec1c986370a360c7a6dbc0571819112e2258cf49b6b36cc62a8d9e9b67009c6d8c111010933ce2fa83788bdf33cc2f74c4b8c5e32b425381e3010e001462580fc81cf18bc65684a703c6197c044808701ce00140ea4daf87d2355a6d6c66b06f12f965f28ba49b57110c09583691b460de26d4c60d0ce5330666086689b4f0fbc6d2c63b0cd1368e334860317b136760ee8d9c9b4304ac0494d9f88860de26cec4a708c612d46c086298c521aaa621c02918861a6c2fac5f50ce52fc65f8832e9b37076c56a4d998366076c5ee4d97995a19ac34d4d958ab203fa6c9c65b0cd9102e64b840a9b231aa4338837a9b1f12d45ef80869b1b009c6c5c69b1b1331540434d8787de197a5f8c49917e13616018862d17f531261888c489b0702b467b4d8182d205da311c1b30c4535fe18f86530caa189c2fa81770016019a5fac0a919ed188e01484631886188c0bb42db97ea05da0f9c2db03e535f61b68d129af717d40334d79999a35de0a0809e9aeb114c2884d73809a0dbc0494d718c9e30026b7c3b5066d318e2728c629adb322417980a69ad7050c6444d69883a0e8c19b4d67894e074268fc0fd1a3e03e26b2c3430d7b015419c86bd066d358e02a8343181535862b284450815357e0f88be69abb0ec4248833c85e3156c17885b082c30bec0b04d5b890a356625484ca9a5f04cc21c8d2e976302a45d84d578d160d4a6aac6b50c15354e0d0845702dd354606f80dd04bd32ce3618cb29a9f0dc431d4ccd813e33340504d4d809e02ac6344d4b8282050c12f4ccd85e633326a4c035009e02ac5f544078872101a6a3c129086135162f88cad1865350e2fd8637180135060bf80229a7f313432284f09a7b09140a44d3b825a0fcc0764d398952074265ac05700b2097a33bc13b19690e4e1c083a5072619dc33d4d378d9a10c269ac44d0b6133c61f7812b19e203b2699c0db0c7e1a02698c13302bd34be694815f0c1318743044d2d806a070403e4d2b80be097a694c3730266024a693c2ef052134961d5838a9a4701341b7812b0206024c5f280849a43128c25a4d1f85de1562621c1b317e10a0e02180648503310c042419385020a0c0c9417b82f6008a68ec0871887310c18f4d1b831206342378c229a330cbc0f6847f09b1345e0ed8cdd895205a466e4d158cbe1a42689c4a90cbd34460d5806699a300840c64c41865e31045f34c77804e06cc67d8cd118ed343e17685589a1b32bc64246bf8bfe17dc31986030d7d342e2fb808a9a1317942f185570b6d341e178855b0b6d341622984909a0717442c94ba586ea2e9265ec36d19790e7e1cc839f0a21101e1f484069a0318040424cff8cae193267ec3b501a933ee233831e99f3195c19745298a52164a67bc039011d33d62d28428819f032c067802299e7180c0494cf18c261824049409981322f840e84cef8a5a0e82676c16903a133ae02a802299d30efc19b4ce787620cd2672c4a70cbd338e668831e99c318ec3504cdf83a218d43334cdd83e2074266dc3e90ccd336602d81ed0149335e1f780ee896f12dc239c351081111b623684730a2133065f183ef198203b266ac2410dbd334e5f183ef01e23306008863a997b1214197465d8d6a1972634c035038201da625c27d03a930ce0138084980b129c31d4bd98086024a5d8c1fd01452e9602186e183e20252369c04301291b4602d80a48d9f000404a46cd8ab60bc41484135826a312c364c00901251b0e0de81c504bd1b0602d809e8d7f025400581d08d7b013c60240c98a820322356c36319791a6e1b1837a8c9714e4619431d86220c7218dc31106350c7e188831e874b14e41d245a18a722f622a3c5330a8d0e9e29c83a68a6b14d42d0459f8a6a167a195c31306550cc61898330865f0c4c1974235892e2212111c22304690cb6189832c8ab308b42ac4649974a0d8c5d846458c961912120c6c90481)) (q (ReplayFast.packedGroup 6 0x38c2751c55f098538de088828099e302ac05044c78696131a16dc03105b5334e0868cd28f8b041c67842a386e21f1214ec2a3053937361b18d9e910701546e6480d868620321a6c1e91105004e009834c90f709a443d4de9806a38da2aac36f1bd10b7e16f8554997f32fc18f4ea182860bd40524e0784da381a74fc45b1d253a7674c837a9d37308c0c54e9998b60c7a71dc5ff095238ea74bc1291bb13a563198dd49d270c7c62d8dbe9d230fec2594e8f87d21072746c4a9086a0c446f58dac898f0fa421a84c71c6230fe61f84209bc710dc6f14e8b8222373c744ccad1cf130ae61584d69a8b00d46a24e878bee3792742c66b1c0531161888c449d07011c70b4e8186ce386670c8cfa97d700d45f54e7f9aa201f273ecd9f18aa394a73dc64f0d5d39e61b4866b1b3d39de25385ee8c6318943184e7599ca19aa739c0431a5139c61f484089b3305a42338d989a8700ac0f18d43010d39be24c8d2a9cdb02a47234d9d80523672735c5f90cd539a60f18d8c9ccf0c4c1f4836b0c7536760d98d9c9ccb10f41bf4e6386e635a2730c1b3005238f26d1c3691b46367a16dc2db063d1a66099837308720fa434c4d7b86d2367a32acd7b0ca9329602780ab1c8d11de23d835708ed287e192847506b60e822b8c5530ae115be6528a1e896314c411e4223896215ba0bac1750445397e5f48d669a8b07040c64a7594ea077451c4c3b85ea16d2176c2ed09b5073e1b48c3b186503c66018be303a6073c1a8800f01e1019e01380431a8a019a72ec26b0a5e060c11f4e5b88b60a0272cc2e9061d09be1378c228c7b0dbc31e4e57801a02526acc6b51ab11486290854c8d331a6420e4e558d3634643344e53822202222bfc035046e070c0c445758afe15d22c6c58d0a2139461da848d04bd393e301866906f515d62ba8510847709b411d4e4d86860ce2267c05b0ce2133c35a83510991392e0268cbc9c9307f4054881099a709fc2548cd29c730fbc71c4c97992e10225cecb85173a36960fe88108bdf36941bb4049809204bc04940658bde0192723c1fd0141391600b808e9937005c64d46b7899618d435b4e4380aa0ce2720c453091d1a6634c860d0125345e2ff86331a2d38fe3358cad069d38f61b4804306f617d40334615805a0d3e0ed8086869b0d34008834f1c7209fc30a8e3b8c66075271cc27f021a03c271bc1bb02d606223e2c4a90f8938d6237846b0a21133e33886690d6a1994210841b02520e8c052833d03da11fc2674e338b36133a718c43506ca0df2632c37b18ca0dfa717c36706ca2e621c9c36307250c9e01b83269c5b089416e863e9c57016c244833897e300ac33586690cda193c32b85f317e20c7a700c36706f934661b78dde97f73804706463d809a180c32b8d190129184e0c6818b02da08e42884353894e078413f83530c7a184c31980f1001e3752119c03117f6194c31986a908d205a40ee84a702f2375425c823304fa157c16a40ed87de041c0764e29822610e41f48cb88d471a8c25a4e2580560c726b4c3e90cca180c21c8d29026601046b44ddf8cae180c0268ddf01260e8c6f74e1f808631da695c047065d34062af84b288ab11545894cf389ee0e82646c111109b1024680868c88ab11546468a1906b22bfc426892186be2c8a426c4551a5633cc1a58c3888ab0da454483631612016c70f8a190152028448f892106ca21343608141199a07d47128b2303ba07845718af1007206fc11b818b031211546ae4e259c3e0d7c50c4e218cd6193c67d4e1f9c5638a41b18b0906d22a2402d8365109a247c49081df15e2387c36080a1028204f47128ccd15a6081c11b81030316116c238828115fd387e1b48a89015633cc70f8cad0cd6388270fcdb31c3d38ae0ed8ae29c53078c5914e278b0a130a712c91f124233340ef81db15e22b8c711c309037e0882646cc8d1a5626c2646c36316120da4544805b06ca21340138087195a19ac605833f15fe32345918e2198c2387e1ad8b1a83e707cc0ea4d2b86c62c241b28d63109932361a5846118722ffc67986a10d4a300c31b831f000a00bc695836706d228646468a889a570d2c5898a1106ea32345404cf393520d9c4d8484d961e0d9c59048498182168202ec05d1a55201e039827701c11f162ce84c88f3f111c1bf458980860da4206ccf300c9032606483dc82e705cc3cf8589088e2c420b9c5890b1a05cc57741e588ce0a020b9c51f0a4e1624295879f081a05cc18088070f8a0794570818b041e084c43447c58202285c08c80a90f8a2b445438b1106d204ac5ec860902c5201e418884d1092083c24e88068f8b02b44d747b585d230da0b9c58d0a4e1624295879f081a05ca3c8c2e902920924187417395de0c041ae8b11142e111c08787b50f8a083c3d1818b02e61e4270ec1f9181105ce0b98ae09c3708546fb4d478b36351a693c1031b9d338e02d8336986f09cc1874a998e021274377482d84e630dc187482781fa349c07c4825806233ea411c36f1bbd20861b483788f3f16242bf8b2485670bdc2da42af855e2a3c2308a98855f119c2318aa885470acc15b82a710b50a66157829d0f360a643cf429d855e0a7415188228563010c2f78066855f1e7441082af104d0a7e14f8835104a0a64416429f853e209c1528822853f0a7c1588820818f00ac6718e168187) (q (ReplayFast.packedGroup 6 0x163249dc93b1fa53f662738fb49fab02ac3954fd39aa214fc27984ff0a7611ec4054fa3922224346a84f9997862d9c7cc882516cd2fa60458be91a7116362818d508af715ec2c64bcd88862f327bdc1031595377e0888b0c983713f460d4b4b83c62d2a442c111021e2a7a407c8851102126c40740ef81d603bc007835103a92cb6081810f16590af618082bc8237046c6ef8fd29d0b044458c4ddf8bd200bc7bd8b109697077c5a5411b9f463f4c08d8fd485df32b4742411b8bd2046c0878aee823717a4081810115a2044458c81db15c22c442f48919123a00bc1b4811b08b60c7c76f864d163e358c2248ddf160d046e0e080350236351475b8cd102d603f414582ef0c263acc1cb838a9faf076c5704fd5805e0214656866b0bd2380c5884fa38bd22c442f48fd31f4626ba7e9c5e9150d3f460df81b904bd3f3e37784990e051b2609586c901d93e8e0178fa29f9b0b0407f4fcb86c60de20cfc19f0346097a6cdc1df1b353f260ef8ae89f8f0d241a58c9e9f8b15a46474fc38272097a7e0cfad09b12afe1b38abe99db07b46764b4782062d1a5a5c1db16953efe09580ec9f7b076c5944ec59d8a0c7a0adcea31d9d01960a9815b00c92a5e7188a969f7704cc6b94fb99f62086c11082e7181a30da7dbc2eb09b53eb60fb8fac9f6b0c2c1104fb3852a0b427d8c22b045e06227d7c13d013d3eb60fd825e9f5704444d54fa9821e04444e44fa782222b727b0c22b1ec13e966a58ccf80b606e42468cce9eff113467a4157810e32b433585f70c060da47bf8bd902ae20827d1c14f1c05046e08d8cd101f13e8632b85f69f3f09fc6ea800f01d53e0e5f18f8301490a0e1858218829f0da433586690cda32b430185f318662f640a782829f3b11346184f9b818a03827ccc62d1a713e5e2428f549f2b0d9c7ac4f938d6a19c46df4c2788d23d12167cc27059d3afe64281151d7e17f27c8c12901f53e3e297823c9f1b015419d4f8b88b633427c4c05d07760cf27c3c4a309653e162b284b280cb010c03244dd8a7a13727c1c12901d53e0623f8f549eff321465782829a3b116c68e4f7d8a7614f42f14f7b86d236227bcc1e3190939462f285e10a96169c02e83371ca20ce27bbc05d181530e62518c389eeb00bc7b9c36917f513462cd84d09ba307c435fc6bf010d342e6e8837a985f07ec2d384dc81e309fc08480f11a15134623f84d0873b0e746174f718222328e2b28ca292bb3bd44ae4f6f98aa30ca7b6c103010139c621c8e709ed709fc0784ed986d63b627b4c6770da13d9e0b680229ecb08dc12f47e3893a1f8a13dc23704f53d561b38f549ec7078c6e44f6184d2097a7afc0e70cd53d761b28bd29eb7358c58f4f59805e2fea7abc3711db13d5625184ca9ea70e8c0948e8e9b4f12a46d34f4b86223d2a7a8c02b1e593d3e0f68d84997f077465f4dad9e9236b24f7c36713dd3d366a7866889431214250410d8ada04342044f4b87d239d47184f49862233927a3c4b1184614ac2074d81836636027a2c31f0ca212e27a1c4a306da18ea7a0c391071e2fba79fc2eb0b690fd61fa86629e7b19ac6304f3b87d2339279cc64d18013cde335837e9e6b00ac5fd4f33891a0cf2796c36517f517c679685f09e6309f415e4f2f80b60ec419e4f2d8c9e2092795ce91063512de08984b69e5316a42ae4f2786ce2fea5f8cbf10d3536166c28f0e89f73c5c27d4f2587de37ca16dc46905b53c8e3178d669e4308ac117818e9e3f0d9c1b18bb497db16945f64f1d89361dc227dc0771aa208ac11784fb0a1a11d40c74f1b8d363c6662d88249e2f070c0dd825e9e2b129c76c4f138b36177a788c0c504bd3b6e76d86689e1f129c0ee8cec99b304a466c4f0d80420622654c13d195203fa314c4a71b0218a425c4daf9b5e38a2785c6871c51161e08d844f0b0d3c266608d9e9e0f02cc07f43e381ae0f8a782c12d07e610721a9c10506a5190632085e69e07046c2074f018d46399277fc30102c53bf60fc80a305d2087277dc10302222b3a6a0c1871a81334600c8cd09a2301046888c9a8297043c0a54cf1809e33c26bbc0571aed24ee0ed893a9df301646664ef783f2028a77ac53f0a82016c19e4ef3821e2baa778c109133d38ee017810904fe38ec0454eef80e201fa776c36706ca2f2a775c36306ca277a774c02f1b1336241bd4ee7884a109c1f046dd88ce05a416d46bd8a7e0cf2038c0ab102207e43608ca5009e071435e807106720cdc28180d117ad1af60e280ab102207e40fa86c1194a013c63686bd1d660cf429f847d0db934e60b48d38880f04442034ee586c63b8e0238bf09dc3139c0fe8c909dbf3a647324edd83b62b6a76dc3651db30fcc31d4d4f87d212a46a74e6f8bf617cc2fb865706d639bc65b4ed7808e32f275bc1bf1d6d3b566a680df1da7013c0558d789da30fcc09680ee9d9f10241a483789d9b08c411680fc9d970d9c22a4bcd887a2f32764c09f026e3332763c31d1d8b316c1bf4ec38cd638c2760c43d06ca315a75fc68b191d3af62958c229d77315c0424eb9810e383e1b38e0e9d6f08dc0c54eb589ea141423d4eb38a82034412f40f585a203d416b4eb18b0a371272cc2691cb13abe1b38cba9d5b119c7494eab8436087413881c699970dc466546dd809e1b0c03886dc9d5336fc753c66b195a3792752c31f18b6) (ReplayFast.packedGroup 6 0x7d40fc8177149212a426586af0d621ad4308865b0ce232f40048e65148e3ebc04f8a21025203b41ad8a44838b029c521835714bd06f605581bd038a18b46ee8ad88c5b029c56b44fb888e0df20e2c1bd014e071434d866b0cd232b432b8cbd15ae00041aa8fdc8943356433841c5837a33c405381c5169d06f60ed81bd19e20716055804f03ea07e40bbc037068a05da0dec0a709f606f45158eb9169d06f602780ab038a0d9c2508811037a11fc72644a1838a0d9c05384a11482189624281bd19e112860e280a703562bd20e2c0a715ed06f60f684a90d6e34e2038c04f0156128c3168ddd00e207740de836703c628b424281c51c0219c435a84cb03da02820e2c44306aa28c20dec1e3145d01c6316807115b628240558ddd15b206ae1b38d89000236e20bbcd5100f101c631684a3009e02ac44a81ab038a06f40388463096a1a8435286ab1806195c31286850c0233b404e867702ee12845074177805a022c0bb8f7b001632f244ac037009e02ac1a2807a8d070774341462d8c5a0774053868383c628aa316c0a709f62bdc1b3862d1196128c2318d210d42300c44a462d814e2bdc67881ed15ae118c69086a118061a0c7cb862c919736245154895815633b4408462d9a722d3227dca0d07f700b456b42cf86ce128c188846108860ddc3358c510c9e3cac67240f387f60c6a053c0f3014e0b3a079cca5112a2b8c44a82cf01e6029c56d40f3859e00cc44a8311009e02ac53984a3014e23fc48080f311962b7a079ce650cd637ac4b940a78066013c6a48d4d18da347405580a703ea353464480c51ada013c0198c6d0382360c3168319029203cc08b8f6701be13ec2798c2308ea062a539c2cf112a18b4570891d123235340538d6d03ea3542465cd771ad6232a4bac1e11f3d25ce1ae8adc927732c407542cf912a0b3c67881f503f2230c4608975141123de48e891904bd23662348bf90ca61aa4463c4a703ba12d244ac8c71129232e6598ed2912b22543168ca51645225644a88cb1e9e029a465c895006618b40558ca519e207d40fc88cb092a240c0b8831908f22e8c24284670ed9232e0278ef512ca31b46a84895994a0b3c44a862d14e6231e7a78cf0912b18b41678cf103da240c6c28a5e8e5b00c423484a3197d18b6316835f059e1cb444a81c1038a232c4638ed2912b0d7c16788c3059e18b41af8c790e5a3b54504472d8c5a33c40fc804f0156027c1af82cf112a07040e288cb118e3b2439648958c5a0d7c1678c79112a18b467881f903ea0d7c1678ca5146e23cc4ba4895809e02ac04f835f19e207e4316872d026e0b3c63c812903ea07b444a88f7145e23644ba48f7994a24f449d86710cd21ad433288f71aa235344b2897291ef23946ed88f6912b0d7c63c8cf103ea02ac2738221181a14fc29d88d91dea22544074c79918e2d1e01a8fb0912b235446588e5090a353421e83d911291cb61678149018a3534504462d86be0b3c508835f059e329450c8cf1059e18b40f6835f06b6358c1b388250ca618dc35a866d06ee356c396490380623ab2396c44314a118b64818cf103da0d7c1678ca50c5a1cb4530462d9b36240c6788207040607140b881f90c5a0d7c1678319009e02ac46c88d7168e31e26cdc90306be0b3c6528a6119e2366c48181ed059e1cb61af8a5d14c62094254872c9b37240c055862d1fb231e60ec8ae8968f3b2471385851cba3ad47d949759aa235324b9ca2d146628e4242843d0b3a13241a884208c5b0d7c1678ca506b618b46a48d4d006a07047d883d912e631e476a4973862228645088a13088628546a7896f8cd238024b3c6691cc918b61af82cf14120b3c6528cf103da0d7c3164903859e3294018835f1432240c50a496581560d0c777493d86ce0d94537462d88ce18b249dc3771cca111c5384903887a3a02316c031063e18b469c8a188ec704445a3472d9cf6332a391c54107c10b3e39181c1006a35341678cf103f207d42f4802f194a1cb43b18e9308b63c8448e8d508ec725944b38d508e5b25cc4ba8d508e470b3c67881ed0bd232947eb802f1f32021c2fd8cad0c6e19ac4128dbf16e916360818ad087b7076c49e42cf99e207e40fa893b015632941678d4d006a07047d8835b0e5a3f641ec83db0b1a35447d187230886111c4b747238e461d9c24d87628e5b0b3c0e080351f6233c46a681f903ea354406f84f31846062c22d8281021e240a381c10302223ef2167c72d1dba0d6c6cd8cf103ea329449d8343092a1cb40fc8083009e02ac7ed8d77013e04f408f8efb05021c0c22d84990dde071410382031836130c14a82ce9fb70c647ef84e706163f6a7efc649005e2f341bc866b03b632b47eecfa70109366e6cd872d92763f746a6803503823ec43968d1d9daa0f6463c472d9fba070401a8fb119e235340fc81f5127602ac1ec8d5101be13cc68e835b1fb21cb44884d1d805e308c68e818a9fbb013c0558fdf013e04f41ad8fdc9fbf33c40f6893b194a0d0c3248ee9005e0d6c5898ddf011617fc3198d3915b51cb65e6872c9fbb020c77d811f0de13f6e2c28e271d6a16dc2f083d70bbd3f5622785830bc13a9e7538dcc9de704447794fd382222c5a49dccf11276081c055875092773f5467881f903ea35240558ca500fe00bc18c893b0e42076c2c6874f09323a4c571458d8a7e)))) (q (q (ReplayFast.packedGroup 6 0x244c1b48d7b022219ac3348cad0c0602140008025005a024c34888ff045e08ac23881908fff23e44608e8b12251ff647988fa8d2308b41188129025603fc492450991c2024a08cc1c1168d01de03b81190a121a4402d8c7d12291a46484893511820d8c6da83551225142608c85091182241402785e9123222c44898443022237946da82810bfa0d24765845b0d16138c261855f08111426482835b123217a446043f38a1a093c219844712a60ec467a8d5c8487139418581cd8b4a11342f0411980ee08b4054811903fa2ec44088129039a0d7c127824d0486094448488fb11ee129c1f9835d12250fce1b18dcd020e330208cc0a9045a04640e6cca912290466286824f049a094408c8149123e016c6ae4119815224e203bc24d04a2104408c8149127e249c126825108220524027822f046223ec28488af039a22f403b805b004a008a0e6c10307e604b421e8365009e07f436888b506261ff426d859b08421a4465686110cbe02240e68ed08ffb138c1be8f5f117514261f9812d087a0d942088509049a251c46e880311a20c4c05388ef03fa1ff42d984db09c60dfc73a88e88ffb08b422787ff0ffa07243fb48038822142412686c1072a1b440fe82090b6e23bc18a88e910063f5447a48038b3a200a4a3c1031d8230ca36fc6df0cfa0e9a03bc077115d004e0f08012917b013c45e80a71169249e128824d08220524493893f81522ec449cc6c1123f247c0538908924f013c493866b1cc9249e6568927118104661b2804f0232244c718866b195a249c460835f12720d64482493987d2093c126824304a20c4467288f6926b013c458492b83fa138c26c49279b6622c208cc04f1d9a040408c843d06ca22c4460890798ae30ca480c22f046233aa479c1191d99238609480fe91ab00bc0ef808b1c7617dc0078be31c7119d60818674919b041c784476d801a37ca2f6c05b1dea06e40df85ec8ceb2f8c7ab80111a7517b66a5825c872b17b43604315814e013c1ca89a7072a029c3b68315141e0d9c6da835516090e563b6805b18fa0e5418a876d009e0cfc4d6843d1cca19d41f488cb86aa26aa33ac05b067211fc67183a306ce19c433486b50cca3d5466c841c872b016c3b68c7d072917b610686d0872b0c543b6805b06ce0cfc6718339074611fc1ca8a15087a399433886690d6a19947aa81ed0da204a4747856386aa284a1cac02706aa0e547358e00872b110c21e8b16862f10f453243158eda029c5818a1100b631f4485890f009e26a418c84a3161e0dc41aa8b0d1bbe36cc1f485f70bfa18ec3458317062a101c73885190ac617b433a839482bf057c74786650c311db6027876d134a013c44ac5e912f11db63b68895141a009c17f48958eda1dce1b38f348edb013c4d48a111a862bda316cf250cd118963598e4108fa06321f1c62d1b3d0cb60818b3282ef0e8c1f140a7865a029c0bb804f1b761db448186248ee337ac761476d809e2682312c3591349179618685e4865b05dc054835d17ea0d7c053804f1b760db418989af1356128c22183770cd619a46f586571e4a26b44cf86251f5e0e8c020832c814f05dc027835f06b22bdc4d480a71621189608b813d1a6e32a20bbc1770c4a28423a7c26d1e8d18960bb804f0c4a26a2342c13d014918960bb86250bd22c4476b8659195a0d6c6ef8dce8c4b05dc312835515ed18960bb8b0d1dae3e846d94177809e05dc312447b827a10aa0bbc47b009e36ec0bb835b06da3eac65d447b809e11ec312cdbb12f1185623680b71a4911ee0278dbb134a0d5c0bbc177135d0fd628b83f485ff078c75c42bd8cda0de2151c1e315c109760528205013d06ae35a82a281bf0fbc0838ca281bb159c15e40a7808e32f467f8c0080e3003c0eb404f80e235241a2804f014e241a055c35f15f9013e03881c1006a3ec40388d4d009e02ac06f80dd199905de0f181aa82df0bfc66a407180e205bc65280a712a20d6447989691dea258c1b1893f0c2a32b43358d9f06aa25b20b7c17706b200dc055804f00e2140427f825b04ba189423d868511ca3ebc0b786b78172008a342cef511aa12a41898e650cd60d546f588e088f71894055804f00e23bd43428939005a0d4c4af8faf19e211ec4954353805a0d4a342c177015601c429f8485068a1d3a312c91100e105de03880a71dea251c1b6893502ee23341af894d03ba18920bbc071014e24d402780ab005a05dc4a58faf19e2249c23dc1ed0206076c5f4417780e2029c77a8947126a14f427f84f30a7e02ac23d84850eda1dcc3b884630b3a2bf4273895480e3029c0278ca500e205dc32d894e82ef05dc3428071194a1ac61ac8a188d470774351417780e23294571868500e2013c0558ca50d622c847698247048a05da358c02d00e232941a98b128d47129c23186a306ed1a1603880a7194a2bfa1a9ce3f1cc901c6038804f06a6196e01b8c6c86a7029c482401387de004c1a9462d99a619a20e2c1db035501de7b68e6480e301dc03880a7037b0d6456b407780e200cc05580771aca0d640538af480ef01c41ac807106be029c57e8071090a0ca41af84790066013c05584630142013c0558ca503ea07e424a8d511146081c03b4071809e02ac05080ab014e06f4038804f03ea07e46a8817712ca2902038ccf100e206f40e2848506da029c02780ab03da) (q (ReplayFast.packedGroup 6 0x704258c26d01c1027622d84b104da1c843b4809d18ba03823b4c26d00ea038204ec23b013a006c4a6409d8e420f6411d845b031a05ac66887210eb61f543da8c3704ae0bac1738fb9013a20b41a187b9055a17061af87de855b03fc08e409d88b6326c04e8cd1031a33dc07b87d908fa0f24271842f0b821da43f482ad103211845778105144d206657e81e114751da62178b2d0ed2078c1564769821e2bb22e0c42f0ed22bb43f4811b1736170459a47e9948e118453647d98fb20d6c3efc4df09d11f662b78fce8b8309fc2e047d584563034279823c8f8717a4577472188b637dc10a8753093a1c823ccc78f093a1f3a392c7250edd1e1e3f484990f3117063dd87bf0b821f0a392c49b0e491d6640c881d1149100e20284030eb11e0e0f5856d08e51e0617282908ed31da43c087d508321f7a3c0c417082a1f623b4c7830f02104c3c3475b84da0b9461184f505210ffe20086ff07fe1bea200c7090eb610043b4494d84da308c070852f1a89252e34d8d93104522ee45d868c92931594647485b90b624ca34cc3730d31250e3018def012518363068e728dbb06cc36e47f7809a1fdc65e493f91ee379248ac36f122924e61888d4e926f0d9c6cf440b8886102c6cf436d83e20db214ec68918a20a72484c0291b01228e0188c269037304410f48199146206424b881a9147127424d88a291c318d4346480386d2200a456cd731b523f2a455c3a310bb0dcc0888698826b040c09a485b80022fea423cd130cd521166f9896e826b04d42fb8d268ff70fa44848f0a8fef364c701440d808e10323dbc1dd19b91ec61b48cba80ff01fc03d80531aa117c610080a4857717c46fe42b785d20532153c2a705420ae415b87c0854f0a9c3d882bb10b90a9e15482a70f6d1fd615c82a910b50ab615688450fee106442742ad855a1fd420987fa855b105420b884685370a6c15a82ad10b921d647088ab115a21d249acaef1696077451449339a5236a4732492f806e0d0402a807c925b044457548e18b36238246ec5c311b924a61898ed8924f0c4c6be445988d611621fdc02f07f524962738e26832708940c944cf86e2133a309cf210c250e4e75383928c37186c6e746999ad21a642fb8dc0924704f4645491f83e2384a48ccd6315d9245602685a509b6135c0f6847f1881244e1b986030c760034694490986263d0a482ccad1e6d24061f58bee8dc3000437048ff99d20c9a47dcf1906f523e601884671d8911660b6848908b123de6568f3c91eb0da479a465d9c8e07fc6db440d86c61032242c1e31ba103ce23084a306223144327865f01e63e1a1b6ce4b0cba1214251836d099523ce17a85b091df006400e807a91c322ac47088ad8b8622b2470c5bb10e522b62e388ac91bb16ec2e0886c918322fc57e8463145522fe2308467146922f621f859d0e260acc3b548bb8c0236c2337c66f1c6122e66b180ae916f049c07d48b597c2075a459c117195522c609e842c8f73068422b84928f6704ac6b94473811217fc2fe86a90d160a7623984b885330a6414e87b90f620a6c3d947b9855a0a843dc48af9e4618123fec04706c62fc2179c0a105e6027a364c3631b691a461c480cd017118d630b8635193d196e2538c6e8b2f163c16844718d4200146018dd481cf32b4663800701cd0fce02d833887b70da4369422f8be62fda08cc4a7069901de03b8471023108b635484b48233046447c41cf83c6053e0138d88823308bc0a7812b0206073c08c822c849b19ac6eb8668845b0934128814f01c60514117810302560da404485f7195a180c5f181350cd635cc364822d06f2046c21983db128630c44a443db915e0d544ad422d829e04ac11781030bee0da43018093008235cc656866b026a073c126825101c6051404180af116a22e41b4837902361c3c19f83f2829f08bc116804d029e165c0ab83db1165165e0a7822d009a08bc1b4865b0bee180c2cb80928cb7196c04481011d99165e117822d0236053c026869107b6196c65683550cd635ec49645098616165a1edc3691d9a040404488ef0bed053e11780650233078c45d811907b501961b48027029e0bbc1bc8065186508b6117822d0a1224cc459850d83c6055a284c22d045e0da4286824f049a09447668101116217dc65686030cd61ff40f18157116a142402088f3029a35ec45b83b11aba112467a879f117d055e01381568ffb22ec0e781290ff922c60808c33116108b6117822d0bee196c7668101010a00940168901023224da32dc9331b860464491422d8c060da411682310cb6024c694812911ea22f46b1892e917b04a447947fd845a08c407f89328cb708bc32d824d04a208b411888fb1ac6053407f465b8082258432d85e9128508be11788c10ffa23744708033117a010463648f581fe24a245ec3690c06024c094811911e624cc45e866b0c9e248c5fc8359124923ce116823101fd238646e836911c223bc02188b091df180c284c22d04621422470c22f11f523763fe88e0917b00cc480892d1b9a24a23fec8c10ffa08be1b488bd045e2374401c80306d21ffa474c66f1b3d23460198900845f04ac1b4822f0462234401980230082024c30188e18cd235ec48948d1922636ac45848bd86ba2302457c0550cb5200e3018be30d9111c61af807708e11ffe3348d9e88e30d6c3ff88f91182) (ReplayFast.packedGroup 6 0xb240ca81990f5614fc2ed4241813a0b2412042658c56144c3e9424184820f6437c424187b208543e640c1813a0b2406086f1042a1e92060c09d059603041ec883a8183088c06088510446085439840c1813a0afc060882b042a1ca2060c4130182202410a871a8183154c11285330a32101404e829704ca123c16e82850c86191436b82ab0b7613fc11d83c5032a090406083d9107113fe1ec883c891f0f3c04e82cb052e145424784fe8a2b09b420a87f9042a1c3227fc853042a1cca247c5530b76123c43f4413879e088c04e82bf05960a5c4028841105209942a98515108616ec27f84130807100c3214515879e027415f8829044a088c4208533052e09b411d83c5082a065441f87f305ba0a14060864089ff0f3c04e82bf1052088c420851305960aac247c6d508071ae42014415884a01b40704413820e0b7a201c26507b2151c28a851310ed0cb63ec8726860b397400d42b7865a291212dc2eb0b6508e65b481db14c1088e12d809c8377044458d40738e2e2832037cefb0826284a00dc01b07aa006c703809d04da0c0c070806b03820f4c111406b806a06ea00dc09d059201cc13680e1079201ac00d8a1304da0384039806f0472027416482bf04da0c1402780190e4908e6136809d00de006c03980e104720adc11f84f306060b241e482bf04560c14361801901ee100c209c107140d0f26019808e80e7201c037807306160272039c6bb1c35006e03780730036201c70d401b813a0b2400d806f02221be2182c22b06060adc11f84f30d8601fa00dc06f00361caa15bc1c1091d006e0f1806b00362c62039c26d00e6038212dc30b0d7501ce292853b00de0274136823f006a08e4039874f1ec20c1435d423984da149411f853b013a08ac24786bb060a3c5a037c09d05920b2c1ec876907fe027403782c90ed2023c035801b096231740278a1302362be2037c26d00de03820bdc7bf03921eb2035c09d096205ec16482bf04da01ac010844900da03ec05c84f91a8a08fa036c04f056d01ae0bd83c5096205ec036853b09fe13cc12d853f04da0f6411f8f8d00d6105a036c17b04720bac258826d082a08ac361823b079201b43a7823e879309b41ec857084730274258817b06aa006c1e485250472104a20ac09d0472006c0bd84b106aa1494209c3d904560c0c02786c31bee08541ae872b0826046c0f18afc882723043a643c9813a0b2c0bd83cf09620afc136822b0b8208fc282850b006a01ac30942239ec214fc405417b84da038404e82c90596103c703803502f606ee0dd874e82f7027416482cb081e0f4c1ea8397077e381c15f817b01fa00846a2417b806a02e40358c9b1ece0cdc20b406b806a01ac0bd401b86b60d7c1e48223045609b404e82bf0592006c11d84b101f60ba47598429009e0532111c3c9045609b404e82cb057e0b2400d823b052e1c4c20985d90dda105438486f70e021bc438586ff0aa60b7428b85bd04461a5c29a45d988260274258807500e60b2c26182c90bb2100a209c09d0596130c10a801b04760f24115826d08261c4e1748eb308520522209c09d003608ec1e4842d0826176e1818f608827150420988e512d6042c49843c9813a0b2c26185db003608ec1e483d90962006c04e82cb098609b47b084f3042a08442b8c23f091f00d464d807a81cb14ec2a08413126225c4072871487930ba40b5cc4f08a1006e136801b02d63514070401b845609b404e82cb0986085424d82bf04160b241af85d909c60c2c2b88e0706b60f2400c8017003603f439281a901c208fc03784f7091e0cdc1e283ff0e261cac7de8a24879309b41e480e08937096c77c43c9813a0b2c26182150ae2094c12d826d0456331403d825304da096c1158cc5009e02741648e0706b60b2c261821506be176410584e3061615c415f823f07b20d0c1e484f509ee123c2d881a90042126a38bc11115f110061b288fa87ff10041ff47138e2a039454c8b1d0216286a072c7130e2e039437f85c50e111c5e3a085c50e791c4e38985c50e2d1c56383873f01ca1c5224dc72501fa10b4209849b080229940818b448ae30274165821109850a1616e828485570aac2b8449b89361e1c3f2449b89361e4c24b87948937126c24e87e08e231bec28a87068c57145428c87ee85531eec15487dc883318ac3e744178926202a20ac6ff0dda105c38544038f321f2211ac23510f9100608084030801104e20c84150e32104c3884415882a105c3af40f183be03c23c7c2e90291068e17381a31ec10aa615487a28edf017c799475b8b8a1fb23a7c16b031917662ec86ba890b0dd425184848e43288c57444198ed61d7420c87128bbb14ec29e85dc813b09b404e8525184502761368721013a085461180e10a5e01d46fb47278fd61f9c3cb472585d21f5204ec26d013a14bc611462b8f1e126c3e545c187160ab62ae8510847714f41758f60813b08ec3908c9b04da0ab404e8beb01c10ab61368c2309e608ac3da8c0d02d6253204ec26d01c209b461184f30c5608ec3908cd10e4e02743ad822b1a8a05ac7b08c0d05d60f641a187b90b820ab407b87250e9e15bc3f0462b8e4e1c8410d41b784ca06dc31585468e4f1dbc390820b0fb23c7439347d985ce14fc0d28f608fab03f40a2476f813a08f4297876e813b0274390c721047508d611a88808e43))) (q (ReplayFast.packedGroup 6 0x1cf604084fa8e4b0d8c392869a8e6f016c40881ed1f020cf2399c10f03d60222398c3631f961c966c9832e8bab24e4334427585d609d42ea830e8e4726ec4f3880313311c5664e8ae88a8f080c26d453b8a761c8a28fc5570a3e340a133c2670a8d094612887148e3f013c4d142b5856a1fd238ec02f063d1c6e2248c308a4b147c29247199efa39420afc43902bd1c561248f888e27042446a44fb86ce13ea296c1df1c750b962968a1e84d309a417282bf061d1c361658bfc85cf0b9c7db470b884a307a379c68315f91bbe6a88c688dbf1814308862f12e91b6613f80ee8daf0d8c65d46d5995e32da35fc3470469149e31e866888eb149c23a462983ba18a215dc1b305751ae633486978c06199e0f88e048c8b08c44134641888e3b12315c0550c4b0d0c696460b8b56136a118c231016e38d2303c247184637a221bcbcd161a2c5421b8b0e89df13bc2edc10f0226284a2ecc1a50d8e135a1cec39d1a49175e0578750878f0f1c1c5418f88fa34140c745c1892a167e2d684da8b27094c2d38490834f01540d384928ae30c44333452f83c62c42277c92d09de28fa164c2c9158d14962eb82848a330fa468a84208a2f1484261451580ba0cf2289ccb5014913fe05e8e2c834b135c0d284da89df044c50544ed8b4a139467a83c70bc510663dc8022854b0a943cd441588321052275c02d03b612c2265c45b124912c61b48c588933129c633448f912e22642e38868885f0d0c2448e42866b150429f83348853227c45085c710dd053612482450299106620c88350b7620ca20cc5c30b7e215220ac859106e171c42b427184d209c40c7441386a212ca202c02b1afd100e20186c50a8e13ac27686df0b3d100e36c86790b3e13bc1d343ff86d2024c6d48d7a80d3128c1b481e303e21afc002800100d2359a1eecfd1043d0f4e251834c813b2e9430586b5095207c41ba809d09950f3e2cd84da873735cc6d4869a872f0ad4204433985e6052202fc05f091a0ce21bfc05506862faa196c4a703c23252182c603123d0ba6220837e85bf15b442642dd89c23242156c0a100ae086c77e8fd08557155c2c9835b0b210a1613a8c2884df0b2472c42418a4a09ba069c0d31c15088e061801a836f0da41b38a028353157c426419989460dd4333417980de1c1207bc1e102d211a42538bf9114605e432982a51d2903960f8802d03b61afa071c8d711a2255a060c44d18e502e602181db1a1a2fda04ec02b174a1814303864f0be60c7c24c8dfc80ff01dc486406d80ee255a034cbe11c25006e258809d0616027416481a91b0601fc027809d06060afc0d4826d0412039400d817f060a01b416482cb00d214f407184530172103c1cd835b181d02e60bf853d01c601bc07e80b701f603040a685a91ac63902034c07f009e085404e8303057e06a4136820900d201d4072801b02fe0c14036822305920b2c05c81450e4a02dc289855d018102e66a080fb00de02e41cb840e818314bc1158d7501c501fe04e8303009e027416481a919ee039400d8187060a01b422d82bf059608ac03f80fd11de0f4c1a2840f00e60ffc509802f063e18dc3368a831c062c3203fc06f081e0f4c03f80c11185039604e81a90036061c182806d05920afc165822b03320efc1e981b7009e01ec477872500a603dc11d842f0606039403f41b784da02740d4819907a60efc00d830500da088c0348d41057e08240c3817f0a5e0b241158387017206dc02780fb029a358c12080e308a6144421485a90c4909963ed875b0fd5090629f8418836f0ba407d4199813a06a40b8830500da088c120807507ba1504181820900c20b247b08215032a1f1c16482bf02f60b2416582bf04ca06643ad81b705561e22120c09d060a088c1648285013a06a40b8830500c201b411182c905960ab20ccc2c905961ebc3c5819904810aae0e487c105561e32156c6f30dde1c2438887070dfe0aae0cb82418b8a06da0d4c01b04da30620bdc17b0f4d038e1158f61198a06a2036c01b1cba038c00d84bd00d9030608188fc80db038c120809d05920afc136806d01c20b741ec84fe80db027415f826d01c60b2412080c1003608ac60c80e1030e0d741ec844900da03ec28b841281c70aac2028241079e006c297809d05920afc165826d01c20b74071851504da0274164801b01c20b74120806f05960afc1ec852f045603ec07e8415016e0cb429f84530559038e1ec829706b601bc07180fb082a218c443888905be16ec2014405880a0d6c136801b091e02741ec82c901c20b741208223057e01bc07d880f082a01b43ec8d6309b63902202c241018214642028553822214d60f18b18880b09b404e82c9091e038416e82410a320f3c1658a131026101440f4519891e006c297851586aa145423a451783c6163228ac01b07b2088c229880e8a2714fc407448f8182027415f8215091e1c7a209c8c3082513fe03780fd042a23ba247c20b0392085438e42ab8036123c22982ab048214bc04e82c9057e0b2c136822b01c20b7427f806f01fa02dc07d8511082a157227fc35506b63092247c3d90446203c155801b013a09b41158c1901c2061c209c215060601fa196c223101d0b7605683c88557088c29f82ab07b2085440742ab85560304111809d057e1cdc0e4873e8557082410582230ee90a16105832c8333) (q (ReplayFast.packedGroup 6 0xc4c1b1805108be373433584970cd2195c69584ab142a3cec50b44ab88fe24aa24bc3631b9a19a432b8d2b08fe374c338868f0cd612ac0fe81650746110c0288c510d12285c50d84a701be159450384b3027a125c3e584308a77113429d83e10a96352a255c05106ae173a22fc6f300a2013c4f942278ad6117c25941d5844e07521f8c3f109551eb60288a12872311941c8831a8b9f1ff4506410d87de04320a8c5650b9a173c24b81510fca12ca0e2c1c500a2282429bcc430a6d1a0e1f684aa8a6f14dc02881c512f114de29b83570f661a0c29b83630f5a138c3dd852706f11eee22186828f5b01346dc81c500a21eb452547b38a6e0d5c34181c500a2013c4fc87ad88ce1f52379c05112f11a0e0e280510d3619ac32788250b33158c50645378ff201440e28a1687eb15142e642a39312013c50141c587ea0d5c0e28d8d0f920a8a1fac1c50d920fd40e287c90ffa0fee1ad8b5087eb07146c680510ffa1bca0e4c1e31cf907160e283570f922b840f18683038a1f241aa8adc838b072475381c50f920d8c0e48f590a6e138c1fd863507e907262cc81c50f921f6c0e4870b89c618d2341c3631cf916661b18ee907f61f241b18e7d16a10fee3e483fb06b614da1fdc3631eb2014434183fa8a6f2d543dd89c287f70d8c1fd8d88838b1f240e2836316ae00bc29b851b16e114de3e481c506c63d641ad8b7489bf27ac77089e4838b1fdc0e280a714f110361fe892687eb2a5402789c08393014437941bd88b60c9a028c35d00a1066e25a855107060fd2028c19b0fea066c028873100a20ca429b819b15060d64054834710121d445d884e5027a2f34228874a80a314dc0cd836300a23cd44d583c90f5a2baa028c329037a1a6c33486571c96180c7dd819b007207246c180ad02020d645c88b951a3210cc02841c983360d6420689d0833706f401c83630652066c0308d83015a0d7c08081c90886367c3348657100a392c0288b228393066c05681bd0072360c080804f06b20d8c19487b30792110c6cf866b0d1231440e4846117f60fac0008a7b1b72014457841c986c6013c3f783631b3e19a432b8443015a00e46c181010652392c028878716f5066e1ac819b01560d7c385419b86b206f41b1831306521a6c1a387b30cd619a43278657033619cc221836314fa029c0e48afe83371a6c335864f06c60c4c339869b0cd2195c725819b0c060d8c026809503da155423f8093025201fc01c878715ca045c07c80fb19ee007401080b3050e18f426f82130a7a06242cc8f648e6b0fa421a8c971c611cc60278a82837b06f41ac873106be1cd45c9473186c6367c335864f0e622094055473186be2b820dec69b0cd631440de83590e62203c56e47318d3619ac6288813101e1a6c3358c510d1212b44d08ad707921cc20dec36318863cd40de481386ba14da407c4a703ba2f6a29bc3590a6d20264d58dbb163514de3d9853715f11ece1ac87b2900f1c7c4c847b386be14dc56483ef06c6367c3d9866a8ff31a6c231866b18a2231a3d9c31319ca2bf229bc53706c62b3c3fe837b135619a402786030f662a0a29bc7f906c60c4c6cf866b1dc6193c29b8673100b2014027835f150d20161af89ae8a6f0d8c6cf86690cae180c2218039065202444018e4b0a6e267c0568d83020201423fcc80506c61fe2402c3631b3e19ac771864f104a2b144d08803009e29e23fcc8fb15b91fd61af8b188fe72ab42258aa681df04ac13f810501dd1fbe3c38a9a8fdb138c31e47359e362dba398c44315c22b5423083ea8ce7118418d8c510ce51c2e1b18d9f1dc626ba339c4a71d22339207bcb9516e203dc5bf453795121ecc569416589ca36f2029c2f709b501460e086690ce6180c30f8be703da085c17d816501ae31a400f805100a6326c0c486c70476137a0d1c01f00a2068c0c441c99cda2ec40fe80a900821cd4395874b065e072423f873b09b2137c272870a881b1ff457c419b95fe110c0268dcd0e6222b4499866b0cd214dc09781310c9e180c32b8be71046066c20689b0882700ac76f43eb8ada104c1f547e986b6261a3edc7db137d1f9e2248e548fcb0d4465147e183ce15b4089829c896f15b42218d9f0cd61a2462884b68fbf09f47c843c9815a0f223edc04f151d0f2608b83c8802b00540f944dd83fa13721f5c56d190d0cae29b8539065508961f58d3e83ab08940ea44ab8956197a206c3130056103471280151a6621223ecc0f90f82049a3eacdcd00623a623e9c7d313fa18f4499866914ca3f2c3d3844714d51f4e495847f0e62111c21e8a6b1dc229923e7c113020e26ca3e5c59b0b991f2601681db1b151f067e680f88f7f02d471a47bb809e046a3dac47f19f11ebe2338e9c8c6b149c34d46318c6237522b8c6350ae118b63168dbe8f5b129c0f0869b0cd631445ff47ab81623d023d3c4e112291e6e49d8dd48f3311fc66444dd8a7e13723cac5a50bb11e4e6a585128b2305cc2c842ad83fa02a4156478d894e078425a422f845e19b20f9c16903ba129c0f98f0e8beb17d4718478b822a32e23c4c1f11bf51e1e1bd866b18a20cb2378c0af0de114c60c6818b02da14c428842298d9a178a00ac2270452005217ac2f509aa30223b4c19d0d8d1d7e25384b28eb735841c683268e8314bc508473f882204cc45e4003809a0dbc3e280031a45) (ReplayFast.packedGroup 6 0xc605c803106ae125c206802903660aec412846713fe18dc20280510cda01041748a0503b227dc185844d09da302a24bce6113f110360188e310cda17cc01481b31bfa27ca018c3ff12ee0d5c4bf80311c4235ea0e2c1c5092d02e605c8081160902e620680b907fe149c26f808106ae36645c18ee103b62e246428c550f3d149e0ea84df8102269a206c081141d07561f4843506ca07f4271840d008238c472380a503aa19a205cc3ff0102137c05c80810336277470f8aae817302041ab8aa10172273226fc9fb1cc22602206c5f517ed0ffe02783fe86730ce404f43ff86b60d7c293840d07fe2d8c52d8ddf03c90ffe1ff8d630a4e10341ff8531145e2a4c5b2802f09be36c2298c40d0a62044450845318a4e119c140840d1421149e1af840d06ae2d3c1ff8357081a290c5c58aa3005a36c426f8d631719137e26f85f6881b0d7c206451f86860cda26fc3431cc512ae1b48133087a1072206c35b07fe358c255840d0a3e00bc2938a9509be2ad2293c02f1bca17ec65686370cd633ec54b451f881a12ac4fa840113fd12ae1ff8d63081a0d5c4fc8a8f154a2a9c088802d08860d9475d440d87fe358c20684ab0a3e0da42938b6d026639947d3824c8a4f00bc2338edf162d147e518840114c9137e2338ede895710341ff8e8b068635ec33586690c9e398c4128a32881b0ffc1ab8d63081a2e445228b5100e600b421e83691d7510361b4805508860d0c19b83a3081a044434c8b53005a3aea243cd530679117e1ab8a2a881b291c731896687ff0204581808114fe0d7c040835b07fe28b45ae83571d162d320adc45b02b50ffe1b48081081a00b41ad81db07fe021c2fd83570c6e33ec5c0440d86b60d7c0408a5108860d5c52080311c310ffe0168e89010d0fd61b4802f0f5d068e0e0803503461bba1e7c4d909b61ee42d380cf17ad0e9666280b500450e4e6ca84c286633ac42614325887e3bfa040c35b0101094e22285610811075633281778252026c1e784208103000c5868357010205dc271800315ee000c6ef8dcf0c7a17da0bbc35702ed071628f87588337119c71b4177895a066c001817715d2045404183291502013c0ef8127068e1e820bbc4ad0336000c5408af7009e26a4023817718ee2b6a0bbc4e3095a066c001832915022bdc027892b005e377c1a389a908fe02146228281008e17dc2fd838d08b6195c2f989251d6e130c1988e83183a05da0cdc08100062c42040c00306be2842028c02b0caa0c7a026c2530d8e30aa001c051000639a4040804d06ae05461aa8b1881030144364800380060d5402640038d36000c4d5866b195a014404081e31ca5039e73289ec8103000c4d78357009b365c02880811ef2013457e87fd0103039c02680510bd2000c4d7404d86b60204026806500a10136040804d0122000c028815113a2046c6dc870b13d105460018151038a0204001815103361fdc4eb419b800605441b184e30a4e0de4718844113a61e9c4ec408181022be402886c90102000c4e8819b038b275402883630391066e001808113a2264c001805106c6029c28d8d9f13ae000433487b512550206028819b010207142f48e84838b066c0a8805101020e4c327871d08b63b947e584471de6249458e419b82a201440018997033619ac6568fab1b9d066e00180510bd2279c7e580a7087a111c26f89e882cb067c28941519d4e0142073c0031349020635680508007039c0268081000601441b183130d36252c392866b0a72120c628862f0222040c49981e3094e075460b819b19c9039e0e280810202013c0e0800300a20d8c34d866b18a2078c25380e7096a29dc22d8cd1189502060018d9718f60142001c00300a20544027816480070d540a8800300a23a14040415186b60d5c001804f02a21fdc53e8a8306c636fc3358db9000210346854151800602060288db91b7e0004040400382a22c8c00183550749000e0278151150e01340288933038a0e9403b8151038200d41b18b19123a2c7c0018d9f07fe2b4433481290cae208c1d184310b5215ac19283990a610e96028804f02a2059608d8afc82a30d5c1ad815102ca06ec028416586b6014427181110c6a1cc20a8c151009e014454487b115fd05461ad815100a21ec457c84e302c90e6e1188cd082cb149c6bd4151809e01440a886d7154905460288ea714f901460b2804d00a205444998a14865724cc536415182ca1f9c0a84165865605921c1c4610f190cae0a88355009e01441b1832b141a3cd44bc432b865605440288a490ffa1fa2195c35b02a1059602889f282a3054422f804d00a236e450c415188be01340288363062612ac499815111b6237c5338a650d360e6c392894b0cd619c4094812f026204ac24383a30d1e10c42cd85a514d6111c6728383074a19ec34086610c7e15441fa415188be0d8c6cf86690cae1554241832b104619ac628804d07fe04bc02884ab12660c4c0a88a6d11c61a0c25385cf19c9054622f83631b3e19a432b855508fe208c1d1860317ce07b402683ff025212ac0b284310b36117c02683ff06c6367c334865702a215522e7c227120115ae30a8c5c82a30d8c6cf86710d1e19ac62886890886014450b8151143512ae255845f009a014427187d289570d8c6cf86690fda117a24bc4e109ad117e02889f30f5a117c0288dbb1432))))) (q (q (q (ReplayFast.packedGroup 6 0x1d5a11ec13b0be1050621488dd113a16fc43540c58a821af2028c12700a60314028405389c607ec13a80530da1031627780310282015411e80310282070412084e30189050601884e304a2130c237818305762b1c0a042519d7a1b2c0df823b8442050610c81fd015d0146277805115d2138c6ff807f006208ec23781410c0e35443158030828313bc0288ae900fe00c427182b903fa050436884db0d9a0a641288331061d09461248149016e03f211dc07f0062138c261823b03160a4c0e082990572083c6d2414d854e1ea4152879c818b1e5c3f187ea80a30a7c01880c508de0534028827509c637fc0a3807f0c0e3544315423d9f1e18920a3c147024615bc01884e3015e0aec37682b915da04cc53d40c580a209d40a681230ade138c6ff807f00620ad4062823d038206fc7e880af0776094421884d50b4a0c3c10e423d8062138c2618c9b03161b2c295823d044202bc69681750b4a0aaa0bac4d7066610c2062c41109c600c4261827501021b6c0a28ebd01760eec062818b038202bc37882b90dfa1b9c38086f50752098428e867b0c7205d215ac4e30062130c091856f028e0ad40e081bf015e3af437682b915da04cc0968a8a856b326c0c586cb0a5608f41108625015d09d601882750552070405742a1876210c20a6c14d053f049c27780511172138c382423b89c608ec16e80b685370a6c14f82b510be0a8443042ed879a302a175c2eb05022c02175ca71149a29ac4c5802b1d4906460df805d114d02de2718dff0032008405980b70312064471a81bf1fa23eb4305414d80a2138c0188127029a0b747c782bb0c5602ba16ec4c304763af40df8cd0857711bc0c18ac7044108ee68f84c2829b049c277823b00a201fc01882b9006a07040a642b9815e1bc413a86f505720a8438485590ded0aa627181fb05750a6e17d829b053d09b6395873905720a843aa85590e75099e7e8818884770144018835709c6099c15480550382049c11d862b1f1e09b46688352847700c401a81c100fe05366f48189004203e40a6834304750aee26d82eb04310aa64c8897d138a3a2c4e4426795da10f4028808100c202bc27781270df21bfc22883c1079a0f5c1ec85b90dfa1bec38387110dce0e0413380bf0d8a19e41d3427589c607ec26d82eb043908ee2718dff047607ec029423b9d66017419b40518062138c02d81fd0da2136c17b86cd055215bc091814102920b7412480cb06a60f6c0278aed00a227220a0c03109c607f426d86cd0da20bdc667807f0bda16a47708141084a086461b827504763b9c29482bb05da2bca16ec2a90062048c2b784e303fa136c36686d105ee016c0a4824901960b741a983db85320cc43c843539a823af426143318532174c176c2a70f490b765768051147e251c59542a98062138c0fe84db0d9a1b4417b8ccf1bfe01fc09e8677037e0864186827508a2371416e84ef024e2f3415442dd83fa1b4427184db05ee04f46e28af3057713bc0938264856f1b3417682908563016c1f983c1067903b619f8ce280630d7c01880ed15b5094e22e869c81db00c404080ed16050756020833c81db0d6c0188a1103aa00c41ff80ed06ae273a076c1db00620754076802d010e17ec2f981b31bfa2a02076c03101da07f436881290366042c1ab8b8a81db138c0fe84db0da20bdc12981b3005a021c2fd85fd0be61a2c5fb800b17ba116c076425383fa1b4409e8357166103b6271833109c62ba40878357171603b45c641d983b21b720eac031142236641ff8031135103b67518e70817304cc087832480630d6c01840678086024c094871a80630ffc01889a109c600c405c80ed152a0da40408b5d07fe019a076c031017228c40768e650cd632b47d38c3281db02e40188b6d01022d7451882b703fa3b843688b73027a1e7c59480bd8cd632b469340b9806202e407689f5017a056e0218932817b138c51989f508be010c1b488c5119200ac7278e13012607b417082dd09b628e42cd844105d216247628e3d1d8e19c405e846508ba06d40d7849d071e1a3c31f85cd0ac213c2076c031017202045168051006202e40408a2d1466231446484e303fa3b8436884db14720d5c094813d084a109c221879f14562874446866b00560fbc08386890c223b14763825301da11743d540b98062020405c815b03aa3a2c548415b817200c4040815b006202040eac3571699056e013815b02ee2d7a0adc4e31dc22d842208db1022217f465682810d1619ac0ad40b9806224fc05c81d506ae2a3a0eac3691b6902e627181fd0da2136c094859b03aa10d41f480b883ab36cc656866b05d22b7c770835716b105de1b28db480cf393c1ed81ed09b212340ea403187fe05dc4d5803106a6019a05cc365187e0de2033c031005a02e41b4804303662fdc03382b10be619b40a98820817300c40bb80b91b320aec15b835715490ade0fe8ee10da204f41ab8b97056e3dbc3cf42bb86ae2e420eac0af1d55042e08583ef0c1d05de018802d11ee36c2018c031142501de1d1841a806300c405c817703663bd402d807709c607f44958e4703aa1b4426d847f091a0d5c34f8a47084a16946a5813d0886293451082e907de041c40a866b041e09e43448869112e171c204417787fe110c1ab88f912fd01461f4843506ca016c27181fd1c8e1b440bb86930cdd) (q (ReplayFast.packedGroup 6 0x13841a3807503061da461780af019901d602984e10475014e1ab805301020144036801b0062138c1738dff00ea00d40e081750e1a13643dc818880eb138c040805100da006c0298525068e13046fb820f0ea1014e1af8357009a014401884e300a607046a2818b0f721aec3ac405380a6138c6ff803101020144036807503fa24ac11d819d0b8206fc3c9407580a2138c0a3405386ae0d6c0288053006207041a3804d09c60204036801b185a08d4609850b09ee0e8422880c880a70134040805100da006c01884e30432334464d835f03f6371426b823b006a1062026c08100a201b4260801b80a2006c02684e10b4a17640a4404d829200c400d8051017616b429e80530b5238d4061804d08de0a1425e846b06b60d7c01a84110102013c0ba84d90f721b1c0d384190312088c12c819504620e1c1c48269059205140378b0b02f614cc2a287d70f7a1f443c2877b017e168427f868080a7138c029804d0036130c1738dff00a20d5c1a3803108de176414285a91c6a0eac0fe892b0d8e096412380e10a2610941f2405389c601441ab835f028d013600d804d09c20732026c4e3098612f406a801b00a200c46ff85d9009a16a471a80c30062006c6ff80510bb216a471a817d01aa06141ad8dff0bb216a471a83ab06be013401a82190442135403a814100a602dc13d8231079a067c09c842a830b1aec1e880191a4905f6271803101aa006c0288dff0bb201342d48e3506be030c0188dff00a2176402680d5006a08641ad81f709aa35446968df9003e15fc0a08241031105e6028892b0ed208ea06ac4e30986035402880810a421da426c820504ea2c2a0a4c4e30985035627182aa818700d40e1817d074a3c5a05bc38b0462014a00dc031003613846ff84c300a2013406180350382035405b830d02ea13643dc8d1a816f00c4028801b09c2130c05d80d50d9a030c0e0835f08b60d5c1ad80810432135405b829b0482050627781270e4d0356018801b09c237fc06181c1006a130c02880bb0b4638d4026835f06b60c2c14181f700a608c40a081c1050607dc1858d5104f633147d68d41075e03d406a414182820f441e341419aa2152c6fc4053852a014a061c031003613846ff84c300a202ec2d1804d06be0d5c1ad834701861b340a0823b061a051c0fe892b0a261b1c12c8149024e19120a3c3470bad05060288031030a05f47e88769019e3c1c4958146818713846ff835f098600c4028830b047606140be8fd10ed2033c061892b015e0a7a069c6bb028102ee25e85d8816b09443aa401b80a200c404084e306ae130c1af835b1bfe116c237804d0bb216cc60f850701a600d40e08451086e02ec05a8175003613620bac03103ee08240d1401b88d61ee4249818904b2006c1de8cef07c102d62478ba7175e29645c480b5176502ee35d828501760b4405b40d386ae01441a384e306b6114421b8878819b09b405b40cb81a60ef205dc6bb050a0a6a05bcae9147a2df45768b79016b00bc752405186b6014203ec055018a0d0c02f8e7e80a300c402881c100a200c401a8fb100aa03141a1805f00fa0aa46a8405d827a1f02029c11f05a5014601880bb00fe0d7c0c884e31bfe014422c80b709863adc2c585790a220edc3b7805300ba097c17680b5071502de01880bb00fe0d7c0c884e31bfe01442608053016e0c2402e82651eee0ec417683d90ede097c06585a9084a38d405a8cfc81970c242718dff0ede097c260835f02ea032c09c838b1c6a05e479440b789c601fc018823b019a060c16b80b7023d06460188051017601fc02984e31bfe11640c884c31d6e162c2bc8511076e1dbc215825f1a9604e40578292832300c402880bb00fe014c2718dff08b211bc131830904ca0a9415385a90a2208c41db81910a2a135410d42a79bfe06947e1842c854b00c405d84e31bfe0144131830904ca0a4e037811f0e09099603f8209015e3e943684263806201fc02984e31bfe08ec066818502fa3f4406580d30855096e015802f12f108ae02f8335054d03362718dff00fe00c40298191047502ee0188051019a15e426084bf0b0a02ec165825b0a8e062a05dc051019a16141af80bb00a637120c3c6bb0a9a062a05dc0cd097e136c0d28dff00a2161426085790b160d7c01884590102131475b81fb03fa01fc60e805d04be144405d83b9016a0cdc1c583cd015e0a4c15287450ece1dac3ae826305b2100a066c4e3019905fe1d18698819b00c402884591bfe130c2378265045608dc0bf8187056a0afc173822300ba008c15c8dff06160a14228825b0a0e0b941f080cd1bea3f0215ccdff034a15743df825e856b00c4261826503060aae1af823a853f1c3c3a181550dd105e6160817884cb00c402884c31bfe0d7c03f826500a606447e880b7016a047c71a82d505ae156c2a3426580a2130c1ab835f04ca33bc283823b0616114412d84db04121d9415287790b7a1dda132c03100a2006415484c308de116c1ab835f055608ec184830b050a114415c82b501f201bc132829e857337fc03f82b90ede3c441f042b99bfe03441998fc0856b3f3408f42ab80be0144154807f1bfe0d7c153830904750a9e02e8d6f04bd01461af8050854b2f3458a429f85d62c5200cc0191e190a4e3a487750b861de213ac7770eea171c3a44261871a0f82128c7530b76) (ReplayFast.packedGroup 6 0x1040498e13025207b43ec843109a608720e4c36903910ae64bb8987056f0da43c342b5803626c2155c807100626ca154ccd313750a961ac82a4854f044c4d1428582660a1411742a5854a26341ab8069135d039625480e48133128c0f881dd02d2337c0068098854b25dc152898506ce367c334860303e202540208c7c854b0d9c7188669053f180c0f88e571a9d0a6e0348990850b131c702415b81420d64050815b050a0c541208357142d0a161ac8241046b1e244f94177800629fa0adc0a102b608d414d86b1190605dc59042358142056c14d8235050a016c7368c8314290a6e050823505330d6413642938aca1cd2142c1fd088606061b28e650cd2199419f818084eb32b4761426586ca10d4747415b82b60282127c00d1809056e1ac80af049e056c13a83691b6a006c021800314aa0cfc6d18933025229b41d88ce70862134c3a8415b9512110c001815b003628046d98cad0cd6006c19f82e91c621d2c561844d1579093e1ac824f04ca09d61b48db514310996127836906b209946da826d8006283a132c359015e093c6d1812908860fdc19f87510e96139422883b119ce134c218424f86b2000c127823513f5093e057833f13e6078c395423b80362c1a0adcab300362ac2050c0a1134902ae0f884a901f203f4094827d116a199a050c15b0476028412780aa84c7016c1da83b1067109461b38786849f029c0548ac915ea12a41b386c102522332055c24f02b50286055824f01420d9c13240a181520d9c08b8bf5011e005c05081ed15ae367c335862f1e1d093e3c48a7c82b7056c4d2424383ce12da117c3e91225056e0ad807f0476094413182431556010c117824e84c736740adc15b15fe090e00d8afc82b701fc11d825102b62bfc1218ad714fa098c1b482658f0e2b92131ca7d022e129c6308dfb1b4619ac0f6812918a2382463a80f901f62c0405982870aca3f447c584b28487090c6d58ac884872a3422183ef020e129c1218a9b021b043413f81e111c1090e08383ef08863184335868901be1024556855f0485056e1288afb02b629f2128c26313ae02a46d2801b13aa273418983630886129c5d8877104a217ba131c2630152000c1368d9d04c909b60548da515fd09965c3801b1739098e054800304c60994054835f00062e7401c8269170e2ec40fe8c7518c204f45c4866b165e1a2406f42699b4a20442f68f2f08fa301c0c6426597ea02a41af8003173a000c054826517060d1c25386e30ee109960548da50d8238bc09484a70f0e23345bd8117166d098e5ab8da5169900b60168d17069d09464e983ef027a26d2127cd7b155509061b38db4847728344d2823591ee36ca118c00314a108a63198be31f8d069e1b281a68447328454f420f80062e0a104cd63148d08160018b088407000c516420186d20d944ff41cd88c23b120e5c003155d07162af85e08387000c52b41a786d22afa0b7ce630ffd012e02a851e80930dcc21c83e91c52012434384a31225012609983e91c52044c343868d0c061994489861f1a52012404b8421094a058c0258d8f05c605ba0c1c111087a0d9473e8ebb0e6a12bc0c1419f8a7e0cea0cec36510b506563c0822881970f9c1f28385019506460018a40830b000c5834183800e1dc20c0cce31ea61b420bec5770e3105ee6718e2b075a15da0bcc027191905d6231846116a504962dc812482e30d5c066414983be1b620a2c02b1d3903361ad835f019a2c3c0668a15019a006c0a28afb005e3f4c39e414787fa344a0a2cb9914de2f2c0178db1195a19ac17440cd86b6033206ac1331ce6182419240cd8b72114421f80d5003603342ce8144819b16e4066889b05f6308461d848f0a2e08620a2c01b1625050649c8e8681ab0d6c06a85b9003611440a0843b0b72051c21d81451431051e2ce889b019a16d46838f3f0b5e308418082fd05ee21942a7848f028e20020a2c0a90ec9050621d85b9028205120a3c12d02aa3134001877f0c860f2c1ea867d111a192c445414586be0d9421d837d0cd2180c3728a6914061dc40998e050396212a03bc05b0b3a0d9421d866900ee133c33281ed08fe1b446f8833c81ab0d6c06a40b98172043c30d40d5887616e400d845101aa05062ce812591363cfc61080bb091d03561b2843b00360354092802f06ca10ec0dd8eba824b2e540278111120e275a06ac01b01aa006c49f8b1a81ab0d945558b951c6204cc088824c80ef016c21d83710b3a19c433484cf0d6a199423f8ccb067a0d4403b40cd91363cfc43440b78ad202da064c4950469030e07c80fb058a006205dc5b50b5e091427a8c28810308042cf40759dea3da2026c50f009900c6127803080db1394617405382e214da028c5391e810136280839c8063096424d401b86be00c4040805100da006c029857d0b0a138403a85d3061a013426d82031d3501d6018808100a201b400d80530ae616142c184e1056e37fc03a8ca7009e07f4495823b033a06fc28983cf0cee02ea03ac05309c200c403a808100a201b400d85850b06030c0e08d450f720712061c05309c201441ab814681770604092829915cd01d602984e100a21e5403a804f02f101d6018808100a201b400d80530b0a160c2708075038208640fb86c7028217442ec40b7822a213203ac03101020144036801b08b60d5c02985850b06))) (q (ReplayFast.packedGroup 6 0x369c6cf4189924202a440881ed06ce3cbc23f84a11b7d0516001814506be2eaa0a2c0a9028a00e4134414596360d7c4818b6e81ef01940c0807300fe03dc17181891c922ec4001831117520514253813b16763b6c73241899762000c0a182e30289041e2538106828b39b402b801f002e02a40fe8e49176225741658bf5055a3f44272818904de085a07bc07301ee00ac3b98f2d1641033e02d86c104c60ce419e847d019d034602d86c10672034424380ce81ef01cc17180f6816b000c09e8ca90d82028c3668d0f116210c422683c1078602d458540f78302000c03280a900e601fc4ae80f7038a00e40a282691759051601583671b7e0514336845b0be63adc0dc41c58ee623645b840f78152071407b812182422fd20e2c003027a1b0458241b99a2235e207bc00301520c6407b872d094636fc56a8b5d0cd60b5c02d88110c5e3ebc0f681d304fe2ca20c0c1b9003607bc5438181038907be0e281b9003601cc11a83690086393c5ec8e1305c200ac18884431af604bc2c4891b122e19ac06d81ef0c9e1a0c2f38d0b028a0e441c78252846b23d403941c58372006c039802b046a2adc0e28f2d1569071600d8235156e00ac120834b08c230046e48ec50ca6078421984470d522a7c55d84b309ca169418581c48483006c79a8ab6846b006c47a8b188373019403981b915120d7c1b3802b17f62a1a0dcc07300ca23d43c4892080df06e43a7406580e60194037893f00363d8c11a82e706ca2f2211acf630036046c0018bab03fa1b4409e87631b9e32b433583b10f3e3dfc5e8406f80e6019403781fd003600ac1888003046a090417286d1088604a40e688e711d629b41b28ea51c62119422e866b0cd219b432786650be60c7413283f1071e198c33f83a7008a036470b41cd80560732172c0030036294c1b283e91c6219ac7a48a548483006c0158a671e5a299211ac01b142e0b8c001801b0056299c5288f2f1e6a3004230847f0696194c76286a90bd610cc22384b3093e29ac2af854318c501be032801b00de285c0c0c2e300e5051e1008f3480df019400d8073005627f47b98a6680cb0194172807300fe06040378241028d076e13f81df1f8d051e22a8db480df08d458d8003160a01bc0a38dbf08b619ac6568dcf1de6249458b80771639051e0158e9280df0ba40ed85ed031633440a3806f1d5d051e09e839501f2130c166814685d300ac74f41db8762076c09e83950da23e742188e1d0985076e1b3802b05d2249477481db0e061cf45b942e98ade3aba11acbcf046a36fa173c29306f208d63358cad1d0a373a0c0c06500e6284c50c8003141e0d9c0c0844306f219a449c8a1483030d9c1888f2f076211fc2548dbf0cd619c46c386b50302281a0a3c13d116e1b4468784c280cb01cc0a38235127e01920d4c45b0352130a032c065157108d650c814786ce01cc0158311046a36fc3358d0b195a373c0a3878915050b960398f630ee629a4171cc0118b63182049c133087a1ae4700407380e6024c4d242dd887a24cc00084b085b32604034899485af07740f08ad485a318cc5f18148812701cc04988ca81d307c425183691b7e371c3358669001618bc301876d03ae03a404b42a592ee0a944c442cb9b3a2d72162c8af0129073e082812b0dbe3682039c07301260d641ae8af882af000c550414f80062bd2039c0730036073c001814f02ae0b141688b84858b006c57e82cb058a10f457d42c583c60b12165c1fd0da204f461a82cb18650b164828c84829f01fc0498073039e055c0a782c482fb3f4410c414f803605441aa833f1906053c1b28b16829f338c1da83ad00be38ac77a82d7086610dc21e84e5181a05f40a781eb15d90b5e013801b06f631643358cad0aa630ca168cf79059732b43358c6482af073c00180730126055c165801b05a2019455442d1804e143455281e3198e053c65683650cd62a9c3cf83b10fe50b2e55082ef0036000c7bc8b8482af073c039809306aa02bc0018b05004e006c19f8157156e1d442728abb1cd61e7a0abc01b0a6a055a0e7c0930b3101ce04981cf05960b440398aff06b60c5457e4073972a0d9c1bd866b195a01cc61942d1948a292c18a835b14910b2e0e78a7d0f122bfa164c44918e5073e04981cf058b0d540f942c1800629520f9c0031609073e0f98093039d0aee1b38f5c839f0d540e742b59f261cda0e7c1cf06ae2c620e7c2b519063bb40e742b5862a29a20f9c09303e60ad41aa8357156d0ad6049835503e61e241ab8bce83e7158c15a8355057506c60d881f28577009c17f8ab8856b0d542b180691635067e2a0819e852710f45e4410d8696041e08383ef0219060609e86d1086207b4719407780ee13ea0adc46d0c25024e0ad80930301004e4be897b0026261a142c11305260122117c6030509060600189a68143000c4f1409381420d64050815b012608bc0c08c8300360ad402d81fd014a04a400d898512f6261c1b284a711990606049805b03fa029400d813d03020ad64d7818313590606221818113090a9618a8986845f02840ad809313620d5c18a89ae81270d64049422b867e08aa049c2a5056a02bc04989b1135e07240f1872f1cfa394c27283490bfa26743458f70812702bc15a83f7131225dc4c383691b3e200c334897b0c06129c1178985067e31f467383b1003a) (q (ReplayFast.packedGroup 6 0x5403980670036048c033801b00c6005403980f10036031c038898712ee078425383691b222ffa038c071018f006c02d81fd0d0a031c4c38985094e07842308f00818f006c0878dcf014332b433585e901cd019e001801500e6019c0508981018e271a033c067002a268a033c073002a003c06c835b00ce03bc08d898901262612033c09100cd0366007801500e603644be89cb06b62bbc18a829a81b303641ad80ef06d20b2438d859b0252046c4c4898703e2199c6aa8cc281df25dc4cd8f9513310366048835b00cf0a94087806680c7003c1ae80630036036400a807301e2006c038810680c701cc00a80d900c626cc4be89911396349c09586970bed018e077897b131225dc082827f0256018a077cef11b9e17dc5f185ff0c66267c75781df01de266a06cc01500e6036400d800301ee048e4c085e913c103de0fe801b0da204a407880f7020f25ec4c3827f094e11840f08c4908e212d207bcef11b9e17a42ff85f705a226ea078c7c312f90366007801500e602441ad82a50296019e6e78cad0cd617a46df89f0801f005400789aa802711fc0ea400f80e60c4400a800f0026000c03380d9054e268c075898d0ada110c410866b03c2118414e40eb803626ba06cc01b0e3e39245d889e1027a129c7758daf13bd019e00a89b101b2005403389a281b30d7c009406784a226ba009c01500e6004c4c1802f1f52373c2fd863700ce006c70689e680cf260c4f48fa91d5d004e007801500e6004c00d806701b2046c4be40d980360ae4038c01b0235019e00181fd00ce25f44e38de500b609d43428aec80cf07f400d80030886019c4c0805b0d0a2614022c3650089019e089844303fa006c6f285fd195a1a2c33580f70036000c09e86d113c215b47674013802a01cc009807112fa3ea4033407180e60054188807101b226244bb8985095237ac73c40d982260054033807280e301c40018981076226244bb81f1095206dc22188210ce219a435a8603099a351c33340718226019a009c091001e0054039801300e20a8c49e8e8d130901c600a8073007f3794656866b01b5004e001813d116e1b34218801307622602009c13d08623aa41d880a0801f005400780131372272413f80d9007e265c1b4812b00c627a400d89e703c2073c00580090f35018e25481f10cce1814308862f00e203aa01fc00313ba26e44e4827f01520d7c36089e7051e07843944013801e00540398013007e006c391806301e20adc4c740f18886041a031c015055500fe00a899f00e600540078013007e200c4cd401380060364054871f06be004c724844313c2041c4db4013802626f412889ba8027110c009810713e1004e1f7844300060c441b3884513c20aa413f84a90d821864343857102520e5c0b1400f8246005406c8073001e02bc00989c91372265c095827f00c61bb2009c0d901e2006c00940f181b20512007c01500e6003c00d80f1021b260c2f489e681e301cc00a800f00360364009c01312f617a44dd4013888603c44be8013021a261a078c02f1b9e17a428d85ff0bee2bbc3198be303b5003e06c8003028a27244dc898313ba27a40178dcf00b609fc29680f10bee003c0f68f82828b05144bd8ea91379051e1b3851a828b110c0a28989139600bc6e7827f03be146c2ff82290bed051618883671b4e0de208ec98f133218b44cd40f78bd2373c4f3827513d9036e2218e3113de0de206cc7cf139204144dc40679d5e27a4745899a80cb0c44316899e80c70a3c37b404587d236b44c3403f87de0d9c01f401580ca0d74032835b00e600540018045160e000c7b18f5114a5011603f807300ca019c00a8045142e2c7c4a384131cca116c3358cad1b9e043c5778ad108ce2b8475b8063164607f4667807480c739943358aef0056193c18e838d00ee161c59240459ea23d8c50a403f8622211c6df401580e6000c00a8b0700063d8c5074015802a019c032807300fe3bd401f804501b2112416483b10e360bdc23d858d188a0a041c6845b164607f46678da50b4a16a43c98eb7023a16442074045942e00fe033806500e63d8c18a8a19059216940e6844714350056001806700e600fc00a8b06807f01cc18c803f00ce019402d8045142e03647978d530046018c0fe86d1027a16343488dcf089632b433580db0f3e2dda06dc58d03c9036622483b108f61634757404580e60194033805b063200fc048802b1ec60c5402281fd0da23cbc45f813d1aa60c7c01186370d2219b4225879f14ea372200ac003012200ac1888f63062a28b446988cf0029018e6cc8b74808b00ac18888f1146e23b400ac1dd02d22fe402282db0ca6193406c80db00c606b43198014818f077c7078e1480cf01941ae806500e602d4033806500e603dc0a380c681ef019c10080730056010c5fd832b00361e244998a6e80cf01940398067016b0d6c08d4067816a019403380c786b62802033c0b500ca000c3c480c706d2393c03340c794ae006c16040b580e63d8c05a8003046a280c4fd81cd088e379c502404588d22fe40ee8d85018e194c2028197008a18cc0d840b58ee601ca032c065030203dc05a8e490036061205ac0f700ca0604039807f06be1fd405a82bb1646367c2ea8b1e816b000c0548145031206e405a835f15de2ed478f83e3167906e600180a9062222cc1028ecb1596) (ReplayFast.packedGroup 6 0x1aa474b402380d6003c0038c711aa6015401b83410912008c0298337033e01fc25381e30112305425a855f08b60c9c032839f0d2216ac146855c80d701ac009805280d701ac007804f06aa072a035c0530026014c007808f038201c425381e3011212d422d8327193601ac6a2858102da0f5420b408986d21aac35486010ce23764044815306f9023e029800306aa04645ae4071868a003a034c06900e2003c029865b03062462034c00f000e01c402a834100a6013c03481e300ee07046968355011e2a7c5ef8732811f129c02784b5182e116c111832709ca0f546fb4077801e014c027835502322a52034c071001e01541a0805300ee023c69681e3094e358c0348aec811f0d5408c8b4880ef003c0038053010601c41a08055066e07ac03b8d2d06aa358c1e28ef3024e1f3427284370f4501de0298369001e0d5439985ff195a1aa4335837d087a358c4078b6c80cb0ed40324071800601c4029800f009e01dc32d8a9c80ef01c40e4805280e3014c001835516fa1ccc656866b001e000c0278e03155d014e007804f000e006c1aa835900a6299c50083690532358c0258a6d07460fa4255869311d10196361807c80a7003c1ac804f13e6019414c800f06b2013c6b18201068a014c0e0844306fa19ac3348c5100e1014e00782991ac6014c1ac805500ca110c003804b075a013c1008345033e01fc01b892f00fa01cc1be845b0cd619a4628807102b616ac144855d0abe1d7a038ce6300ed019614c800f00960eb41d1805306b2013c6b1820100aa0d140cf835500fe00dc4fe8a65062e04cc732866b0cd23144332841d08463c141a8859b144a203c51881c11a5a056c039828b08b634042ae405386aa003c02780070036014c0e0835900ca299c5778a0102260b041b48d63009624bc53683a301ae04cc0af4065801e0d14029835903820d54027807100ca012c49783c5088613bc09387c680cb019400182b713f501c60078a3f0462129c0f08d63125e2994034c07308b63c02032c0031479014e1ac8355001e013c003801b068a014c5338a0105820da46b1816f14d9014e0078355009e001c00d800f00ca28a449a8053094e118c6b18f0115d90196032800f068a01c46b18201048601a2038c44300e227ec4fa83630d4501c62b68113001e0da46bd840b000619ac1c68a2d037a1f82034c8c5119227d41428a3280cb003c4fe8a3f146208c40f384631ac6012c53283a31e0239941a886690cca12aa029ca2900a628f2030c4e51f69001e1aa8065000e07cc034800700c205dc1af836700e209b2030c06100d3001c102406186b2001c001806106ce110c1be86690c0601a4370851a80d3200c1b3844306fa19a430186710d6a19ac3178c510006234c4678a55094609440f88667044e3d5470981310902002c006876d03ae1a0c11240619562004c4fd400786ae001a00ac43d09d5001e0348007001e013c00a81a700c22f241498ab702660df4742824c80d3001c1ac806106ae299a003c01500c201a4003800f009e0d5c088805506822b045e9817f066d001e1ab8069001e013c00a81a700c2023c55e8d9f0a3619a40038d4e811f003c02781a700e3367c28d866900020c12034c359011e2862030c01500ca0d640308069179629a455c8e65126619ac00085f880d301840078359002a01941a0805500e234b4039845b0122128c03481e31e0101a60348ab480e30284030806507a601c2050c06106b20054032809194ca024c4fe406180ca005404881a70026003c1ac8061088629bc15183e906fa24cc12786688123004c047c01500ca0d642218e010cd2285411789f28027078c0094077901e28ca039c055068223fa009c443002501c60348a9480cb013c00740159ac6003a009c9051ca5003e0398065001e024400a80710026000c03b401380ca0d74009407782360d744c04065802a26ac050800f004b0da41bd866b0c9e0c44339400f802a000c4d3800f002a00944d88e49131900960018015002601c4091400f80ee0d74050800f00ee019408b802503e2128c6df8dc70cd619a4005862f0c06075c3ef8666804b009400a808f132d019601280650142005404780e91371023e16780a080cb00542628071062204744cb4025801e01dc05480a100ca045c04780251e4d019603b80a906ba0284001801500ca277413182b48143005403889ae80ef000c00a80710026278418a82d880e301c40018015134d01c61af801280cf000c00d8b08808b006c50c403f80362a22009c01500e6004c01f835b008a26141b2898704b62fea022c35b00e100fe009800f002a01cc01f806713062614221804480cf01cc00a800f002600fc0868073002600540508de4807f00fc4c189850036262418880bc807f00bc00d8077015e00fc4f289e900ce265c2dc84510e7d01de017801b007e01da05ecf4d01b501de4f289e900ee019e4f289eb09963b7a009c01500e6019c1ad801307623dfc12d8071130e262c230864080e317a44d7401386b60b242cd8449076201c408d898713120a940db84a31b7e19c433486b51286004c26440718762024423d82a50bd227c44dd80bd1b7d019e00a807300ce01c444a80ea80e30434038898713120a941b38d7b01e619aa038c02f0bd2051c4f840679356006c12d89791d96146a031c13d0d81003e007835d0006)))) (q (q (ReplayFast.packedGroup 6 0xd32029c05f09ca113c60685750e3100d61a8841c806700bc077810d08f2052c02583b50686390c02f842f1ac60154062832901c6118407580f7006602b4032880d00f601e41e5805301d210fc447889109a6084444985c310cd00be0e480b901de01fc041803500aa070406283431ac6220c217804b00fa017c7218d2d07460ed41e28053023600bc0dc814a8237217408d40b9839203bc6b18055018a070401a807f0686220c217804b00fa017c7218d2d075a0ed41e283bf00a603dc078807f021a03a409a80b9017a07140b741c981de0dfc05680ea838b15ec78141c38ace15b4098403f88c2118c01f41bd8ada07ac0cb8c6b0bfa0d44345878a8377129c0f1856518cd06e607480030aca12620dbc16903ba188a0d8c1e10ace3d120d6c46303ba24220d3c37503e212140f1800500020b120d1c1f1090a078c0028e5f1ca5067e094827d116d06766c386051b4100a62318029036618a20bdcef502f502661ba809882930dd414f4109821205220b8c41102e10136283804c8063091c018419186ea06420cbc1eb011506460f88bf30f6d062e17888b68007000c3a0418980061c520c2c0030a5d038e00180e28307000c6ef418180061c820bfc003047105de0018fc882eb000c5e1416f80062ba20b6c00314c1059e0018a5e82bf000c531415b800625a20abc00316cd054e0018ba282a3000c5df414f80062f120a5c0031621051e0018a5a828b000c5dc413180062ef2095c003176d048e0018a5c823b000c5c7411b80062e32086c00315ed041e001890e81ef000c58740f380062c4a078c003161903be00189a881d7000c50840e980062c52073c00312210396001890a81b7000c5e040d980062eea063c003178d02f60018acc816b000c5a040af80062d0a055c003164d02860018b3e8127000c59c409180062e82047c0031605022600189da80ef000c5ad40738006293a038c003173d019e0018958808b000c5d3403f80062d3a01bc00316c900960018b6a8047000c5b1401580062b6a009c003145d003e0018b68800f2a04001c00f009e001c001803f0045001e007804f001e004c0128007002a00dc1a1802f0006008c7498eaf08b622144928076806f000c49f81ca804b001c05a8012802b001c481800314f1004e007804f00460d7c00189f2800f01c4001c01300060054011801b001e001c02a8d63068634b406b8037004a01cc0dd8dcf0bfa18746988b20806f000c011801b006d001e00180068027008c1af8003008a008a003c0670045000e0128013000600bc7498eaf08b63bec00780151a8a059c0e08cd1020202aa001c013004a023c001801306d207c404440038006001c00789371cca2e046b18b90811f001c38b40898cd619a465686030d9e0212009c0131b7e19a4301808908b63a4c000891e8113008c00a800f06be07046a28cd102ce36fc33486030cd618bc25481f10cce075c094812b04fa03fc50340778046003c0e0801b1a8a062c23e86bb101501ce011801b088610f45e54015802a01dc1fa80730046006c571407780e60054007802306be006c51b81c31ac610045374073802a240c012801500060da40078073005e146c5ae8d6316da10f47d38eba80e7003c011835f0406358c0498a32802b003c011835f0006006c003807314962e1c5ab8d63002a2e62039c36900260394009800306d2008c003800f169a358c5a981331cca093408883fa8027001c007802306be004c1b48025148a367c334822f041100961ad8023801e0094027811b00e6003c0118077015a0dfc0c240778046285a039c00f009e008c5438023001e0da4001807300ee3d6c31b843d057901de0128023104a2b82039c023160d0096011800715f9008e01185e9004a003c0278071800e29f2012c0231eea0092029c4e5181a164c2f140258046009400381e305ba2bea01bc00715fd00960078d6300460da47ac80528047008c01b8071001e013c012836506ba3d2c0ce8a82804b0d745428025162d01c60118037001e013c50a819d13e501a632986a90705014e003814e806f008c01b805306ba01a2035c1f7034501a600780ad06fe01a4001807080d3001c107405386ba003c001800708f201ac0388343009e01a421a8e310cd2014c73182ae80a700cc056805280e3003c0278007154225044a28b8100e60a141e48b7880d7003c05680030066001c5c181751722110c029c80d0ec100de0038a0c8047014c01b802300d6003c6b18443004a01c41e48311001e013c53f8a7706c60fbc73b4071801e013c53d8a7f08c20d8c1bb866b0d1231441f5406b801e358c0f94023806e014c038800f009e001c6b1806b088601dc01183c900e62a3455083ef062639da039c007100601ca03bc00f009e001c15b815680e7000c59740718006001c0078d63170101ae003836306d22a82034c00715f1014e1ae8037801e358c1364023800e000c5bc40138322001e003801b001e013c0098a87001e00dc1a0805300aa001c19b802302220e8c34c801300363d6a01bc003002608ec0034023800e004c00d81508027014c0098023001e01ac1a0805500a6013c03b8d2d06aa01cc22d84a703c63c046b18ab48047003c035805500a60d040038337004634b403481c106d2067c03f8037094e078c03283ad00e607ec181815b08b616ac14484b505f2) (q (ReplayFast.packedGroup 6 0x1ca002c01303c60012009c013009100160008049000a32142fb8657036600dc03b804706d61e6419740058092078c64285fb0be632dc03b8463000901ce0b3814502a61b546d9401380e606dc009406f80020154029808903fa019c03f806f015a0c340df8218815b000433b851280df00f4190806e8113329c000405386ae014a031c00101b2029c038405589ce1394029c00d017d00a6000831501b100361ac8001005213941af810d00a601a40b7814b01e201242b6800d01e5014e086835f0092014c0b7811706160152029c05303b2055a02ac35f08f2052c01fc001015200fc3a687010e8e05740ac876107b21baa014c00101520d7c03f806300ce01541ac80cb01aa3034014800101523bf405640298002013c226814b00ce01fc606808908f2097c2a580c9056220446e585050b6e177c2af802881930d1c06440558002019c054807f009e07fc0fe80551d55019e0008067014e13740ad406386b2018a032c06500010226000804f03f20c1c40d406380020d7c06f80a900fe018c06580d5011230340fc821c81ab000405480308197000405480d481130004054807f009e303412f854b0112178c2ab80e301ba391c6d281fd00aa005c00f821f1bc2032a071c001195222cc0ca4063800201fc027834700b6018c6d2803101aa0bcc06e40df89e613f47be85090bb9037612f8c0d0a96342206bc113004e06f206ac00100ae04dc04f40c5800202646bb811f024e04f46548faf18fe0b0c00b801f04cd03063f8882f02aa1df205fc00102960c54079407b804e01ea05cc675188d00160f480271b862f7400285fa81670fa405b40b181fe007475040ad9fa20882051c13d11621b3445b40938002019c047835f0126010e1fb80428127024c04ec35f01d5024e641810d03ca00546b180ef1b6617dc5f18c83021a31141c7828108ba119422d805b07620cf428180f3013a07d46e581f90a0a024c6188d350541024e09e8d4b017a3adc049409d820e1a1405280bd025237b40858cd7016206d40d781928133050c77b40978872002a04ac067014e056a049c71302dd02462858cf28113152c2f2407d86ba048203dc8bb080d019e77a806680f3029c047402d87ee00b2035c38d080e03da024c04901dd01a608b8bf480ab13940fe8e470146197402b813b07b9012602780008087060c075402d81e603dc49c80f0802302bc0538092800f052c047801b014e03ca001c31501b50006003800101d6000c1ae80f0801b00343288c0080130fbc6ab80de80070004075800300d602f4004835f0295000e016801102de000c07b80ef00860124028c357021900b6008816f000601ac1af80ad01ee052c1f481330ff6023c04c837f0029000e0358003005a358c1b6808e805b00440b7806b00060cb4628802c80230f240088041008701ac25480ef00a203da008c11707920d6400880f901f60a1c63f810d00d602cc001807f01de00b4119802b0c9e005418f8fd11f150046008804186b20432008c139027e0f24001807f00d6039c0778043005600b40c8864f002a0c7c01c845b1d6e01bc12f400d88c23e1a004c009001a0dd4008800987de128c1ba819d0332002430b8fbe802300443e2402d8c0a07c41ba86d30059000e0a5835f000500b625481f106ea181435780951abe025c020808902520ec419e84d10541000e0758001800203bc00180f100d60d5404e810c80070004077806b17ca36ca000c00301e600040168014800301e4078807b00f201541a18d631a5a03dc0c180d700d20004697407b811e04440d18d5f029618141ab8cad1b9e043203cc35b034e052a036c3e91bc501ae00180f280d336c40a485f680cb05d405381528097059c18a816c806705b405380728017036c0538090800b002c629400380ca01a4001801b0296001403f806b0066092c12b822b00cd00ce025807f0066020c00d80ef004e06e2035c04b0222020c00d818501de30f40138129191606e2025c01b0296039c00283450222006c03f8033030a03a472984450aca17f4239868b08b61d6a014c015005203ba019c0331efd000e07b80650006006c07780271ce618146568185010d000e032800506aa060c03480f70096000c047404b800a0d14455804a800704cc041801b000630f2034c00506aa03c2032c06501d5012608980d50296041c072804880cb0d64002405186e618340284061821e0372019c3b30065014e0348c0080a30c4466d400580360434002814a806b00d40744005800a01446a180ea80a300140288c0108c2194c35484a706ba03c47c280e909ca169448a80c1011d014600280f71ae218147394005800a03ba019c5a509ca136c0d28fad181a152c5f64005821a0014017c5e902950016002814b11b20052002c03301d6052c0568cf702020704188802f01ca023c078836f094e1184029806102de15b40f084b91e8a1a8435286a7000a300c32b863b0c6e18740e888230aaa0fb418d81ed090601441fc8217025e02fc0b04061894e02b40e083c900c202f407483ef19c23e12029c4a7011e0dbc07381c100fe0fa4733865f0d4219647c2855501d211fc272806d043601ac1104035894e06c2019c35d01d500be077814b005e00cc02583b5075a0e8c2178d6306860154062807f01ee00546e18373026621742fb80f10cca014c074843f006a) (ReplayFast.packedGroup 6 0x6b2002c2491a79000e001802b01d5000e001801b003a00ba001c001003a043400185e9000d000e01580bf000a03a41ad800306b600b40194003800200640b7813d000a10dc22882b3009200d4001859d03be213a001c001027a001421b8451003a00ac00c816f00060c0406681df012a20c2019c001003205bc01585db003a00140248033072a033404b40338002001400c802b00660124013816f00c602cc005403581b2036c2b481df1d7d00761aa8357003900ce0008433086e22c409e818a803b000400c802b000a007421980a3086d0076015801902de00140248035003a04c406b815e803b0004002801902de00ac019803503861654180803f009607f40218451027a1a1400e812701f1010e4368215113100fe00c816f009200ac18085db004e07ac0cb85ff0bfa191c30e8061033e058a01ac01902de00ac2ed80050092059c0a78145004e01d404283e90bfe0544323804280670064002859502de00ac01a814f028a15a40194035800a0064015859502de070c019c00109de049c6558451086e1f72015c35f029601241ac810d00560064002816f08c200d200cc001006600640548e6d022e391200cc01901d500ce000807f010e00cc02d8045026e01541af80a906b2045c0348ccd029611e4184803e80ab0004022813d025200cc00c800502be05b40258123087e16741b884a900aa0434188835b0a32051a02ac00102da048c1b8815f06b6051c19f806d07e61a5423f81aa808b00040198019000a0e5436080a902be012c0168171024500b600083950da20014797802d180e130a019c00100320014027803306be02a41ae835909d20d1c4598001008a0014005843f08a221e2019c0330001006602e80190036015202ec01900360124002805381d2009c07881bb0295014607480f7129203c200cc02906b60062014c083017d0066000808300fe014c014813d010e00640df825d003a005c02b80ff050e059200cc001027a001402882f100d603fc00e80190d0a3a8411b81f5183623ca028c00100a2021c09e800500fe22c4150843100de05ac02283c300e203e402e80c504f621d4106851280e3000409e806f00f6007400c8685013e0afc038407b800204f40028ca901f603fc00e80190d0a21ec038c20d10e901460008087027a001403f805108620ecc0378fd101860b1c166801901fd01be00081f906060a1c17c4051800204f417880b1181100b60008f2f05420bd4368402980a6020c0028451086e01bc016855f00a204c406c812b005216740b8858b09761dac0c388930426227c24e881680a301240bc83e901ed00b607b800100e201bc0028083086e11440168131005205c41ca809501a603d2016c083009236cc2fb80bf005a0142038c001000a10dc024800b008a018c1f481790aca001a037c001000a11440278049017630ec15985b50b5e1b4412a82450a0e002c03180e1077a098403d40538106014c014806f00a1014e000808300a601c404d80b7015a22c205bc00103f2001417885b1181232a427a8505041a11dc26180be815b000404d81f503f204f4043800500fe10c40b583b30782097c18480c08137000409e80050da21a14022801d01fe03e402e82f1058e105445883c3086101c6000808302fe029c04980be80a7020c002804908a210dc03884e900a6000c09283e90b3a05d42b2817880e301c4028409782de009c0bb808b0bfe17f4354868b012e053c0a28fc502a1025e0e18c16808b00040028045018d014e000800500a6031a04ac001041608544084089891e02242e485c510e1022643985cb1151010e0008043027a05bc45b830103be15a47984087812a000203ac027022a0b7c05b814e808b029c022402980520512029c315029d000e000800302a10016002835d00a5017e1aa810c80a703ac029800500ab0d54017c02f0219014e1ad800580aa0012006c1e502ad00160008053000a04f42268c31000d001600680eb000a0434029805f00e205140cd815680e30c44024801b00de36cc2fb85fb0c6e209401b8d4f001d01be0248d990045017e0008005021a019c029800d00fe01bc0a2801b00be018a037c00100920014086802b001a0d8400d806f0016025c1f4811103520a02037c001001a00141b0807f00ce043402fc05f0da204dc09d8fd104320a0c186816f021e01bc27a8e5b1d3501be148839b024e03f202fc00100fe006c0fc81f500be12446038505124a0a440358fd1181a0884668809b072501ae00081371e0d017e00081f503f2016c158833d076a0372029c005001a12b41b040138092350c08640058002003402a8053124601bc0358005000201ac006806f00260154029892303fa019c03f80ed00be1b441d183b500ea3034094854b01d6012401381e3010e17fc3138071035a008a038c1e30092009c04385ff0c4e01c40d6803680e3078c0248027010e17f434585f70cca0fa408884391ce2107c2af8f1280d70004009805500a607f4033807f00d6016c076805f047a0ed4606817c80d70034075800100aa014c037801312460124013806b025601c425381e3198e17fc737822c80d700044918049022201ac044843901ed01ae6d985fd0d1601aa044c00103fa317c22d8783199205bc3b4828280df014c00d814a8027000402a80531246006c0068049067e01bc00281570366))) (q (ReplayFast.packedGroup 5 0x1524640817304e60222004c00103fa019c03f8081001e1e4c00d8049000a009c0418003001206fc75b818d02de06040bb8017007a022c052810d0bfe17dc094863317c6003408480b4801b17a400240098036001400180090156046405a40098002001400d81fd1922040c0048c83021a17a400640098036001404180490012054c0ab804718ee06cc08e835500e500260048355000a078c0248c850bfe189c0248005004e06b401281bb0045003e00080070b5233240fe8c910102019c03f804f000609641238059091a06842458513084a109c00785110026148c0088001009e3e6c1ef40138002019c03f8007009e07f412380810a26109c21280131f360f92009c00100ce01fc6648007009e07f46488247091a0204289800f0342016412c800300230d1c19186b6801f109c21284f918523e6c77383e507320d1a005c00103fa019c03f803101321e4c0008e47003e005c0fe8da50062013c66486c71d5606fc138821e8013004c0024007800207f426d4005813a0014075814b002a0d6446c810c800b027400280eb06ba03c40038003029602f400080e700160d640868011001e0c4427280f7011e03a41b584a70011004600080a9013235dc018807f1fa2097c11b8c991cda003e03c80f2801700040548031007201fc02d8ef51c9220440078d79040e08dc0c78f2e800f0004001807c800b0274075835d000202a40058003000e003c06886c1000a00c403f805b05e63acc19c8bd51c92013c0e3849109ee141411f8295011a00440b7818919260532008c00101523ed42c782d4801f000472480a900060072005c0010016001c033807f0092003c1ac82ad021a1924032801100563ce2007c001000e019c054807f0006003c0328bb11cda07fc00280571dfa097a007c00b000e00643248041001e0044015864d17f100ae1888f14801f000400780a700ed0066000800700ce02a403f8003009e07f45d8802b1cd9002e000800700ce02a403f8003009e054400c800b03fa2ec473682ad005707fc002805704be1e3c40d4019800202a40018e490032007601c80ce8033000440881ed006e03446c2803b0219001e0008067015201fc0018d77013200c412f8019000e05bc1ae8e2306120d64110826b04ee09e423c801d00b61b041318d5d09ee141404882950a76165a00ec001009e1acc35f40078002000c14b807d0032052c00a80070022079c024816904fe0072008c00100060042003c00103ce02a40018049102207b401580af020a001a015c00103ce012461c8c830219001e7b58006803b18c40d64019800202a4018806700fe07f415680010152013c75540078c42) (q (ReplayFast.packedGroup 3 0x1400a800b1906020c18a8049004e00440a8400b8002001404183150092009c001800b001e054400880b4801f002c07b810d002600140018141001d005603c8000802700140248027002312a408180b88017002c000800706b603cc07880a70125003e1ad80a08017001c004c0290009001e00d814b000e01240028d4300bd001e00384e5003600140298048800f00040fe801b000a020c6648007001e002c004845b0d8e114c3688c8308ea10940868c0f06c23844140400b800207f4033807f0102003c3c980070b523324648800b003600140418021003e115c3dc80a518fa0ec4212810d06c217a4026814f0a22) (ReplayFast.packedGroup 2 0x180bd0002006c00580f28003052c004800701ee00040048049000a040c01380850bfa1a2c2fb8be30bfe18cc00381fd00fe020c001812d1da209f4006810d094e25d4494816f011e03b419f86d106aa0ed4028811f0f1e05ec169400b800200140418003062a002c1ab80b50002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22312 : (runProg 6 (evenMask 217) (s22312,get4 s22312 0) p22312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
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
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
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
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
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
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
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
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h36 h38 h52 h56 h74 h80 h85 h86 h88 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s22312 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5294 u56 56),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1194,Z6898,Z1194,Z1194⟩,Z2342,Z3380⟩,⟨⟨Z193,(R (R Z5779 u36 36) u56 56),Z193,Z193⟩,⟨(R u21 Z1461 21),(R (R (R Z7045 u10 10) u74 74) u104 104),(R u21 Z1461 21),(R u21 Z1461 21)⟩,(R u52 Z2595 52),Z3724⟩,⟨⟨Z671,(R (R Z6180 u10 10) u74 74),Z671,Z671⟩,⟨(R u16 Z1622 16),(R (R Z7256 u10 10) u74 74),(R u16 Z1622 16),(R u16 Z1622 16)⟩,(R u121 Z2937 121),(R Z4762 u8 8)⟩,⟨⟨Z923,Z6722,Z923,Z923⟩,⟨(R u57 Z2067 57),Z7735,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3197,Z5065⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5431 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R Z1253 u86 86) 88),Z6922,(R u88 (R Z1253 u86 86) 88),(R u88 (R Z1253 u86 86) 88)⟩,Z2406,Z3488⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z5852,(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨Z1505,Z7128,Z1505,Z1505⟩,(R (R u52 (R Z2670 u36 36) 52) u56 56),Z3810⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R (R Z6228 u10 10) u74 74),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R u102 Z1750 102),(R (R Z7285 u10 10) u74 74),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u121 Z2974 121),(R (R Z4789 u8 8) u36 36)⟩,⟨⟨(R u91 Z977 91),(R (R Z6750 u10 10) u74 74),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z2168 u74 74),(R Z7771 u104 104),(R Z2168 u74 74),(R Z2168 u74 74)⟩,Z3234,(R (R Z5092 u36 36) u86 86)⟩⟩,⟨⟨⟨Z88,(R Z5478 u86 86),Z88,Z88⟩,⟨(R u27 Z1377 27),Z6992,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2449,Z3591⟩,⟨⟨(R u27 Z531 27),(R (R Z6034 u10 10) u74 74),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1529,Z7170,Z1529,Z1529⟩,(R u102 Z2796 102),Z3841⟩,⟨⟨Z768,Z6533,Z768,Z768⟩,⟨Z1848,(R Z7374 u104 104),Z1848,Z1848⟩,(R u121 (R u91 Z3041 91) 121),(R Z4847 u8 8)⟩,⟨⟨(R u88 Z1027 88),Z6800,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u108 Z2254 108),(R Z7810 u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3270,Z5136⟩⟩,⟨⟨⟨Z141,Z5661,Z141,Z141⟩,⟨(R u27 Z1397 27),(R Z7014 u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u52 Z2553 52),Z3663⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z6080,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u27 Z1570 27),(R (R Z7212 u10 10) u74 74),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2887,Z3891⟩,⟨⟨(R u16 Z800 16),Z6590,(R u16 Z800 16),(R u16 Z800 16)⟩,⟨(R (R u102 Z1957 102) u104 104),Z7538,(R (R u102 Z1957 102) u104 104),(R (R u102 Z1957 102) u104 104)⟩,Z3161,(R Z4883 u8 8)⟩,⟨⟨(R u21 Z1104 21),Z6853,(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R u108 Z2272 108),Z3314,Z5178⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5323 u56 56) u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1235 88),(R (R Z6903 u10 10) u74 74),(R u88 Z1235 88),(R u88 Z1235 88)⟩,(R Z2353 u38 38),Z3386⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z5785 u36 36) u56 56),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1477,(R (R Z7051 u10 10) u74 74),Z1477,Z1477⟩,Z2632,Z3743⟩,⟨⟨Z679,(R (R Z6198 u10 10) u74 74),Z679,Z679⟩,⟨(R u88 Z1643 88),(R (R Z7263 u10 10) u74 74),(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R u121 Z2941 121),(R Z4766 u8 8)⟩,⟨⟨(R Z930 u86 86),Z6729,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u121 Z2106 121),Z7740,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3201,(R Z5073 u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5445 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6948,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R (R Z2429 u103 103) u109 109),Z3496⟩,⟨⟨(R u88 Z382 88),(R Z5869 u56 56),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1509,Z7134,Z1509,Z1509⟩,(R u37 (R u21 Z2716 21) 37),Z3816⟩,⟨⟨Z724,Z6258,Z724,Z724⟩,⟨Z1765,Z7314,Z1765,Z1765⟩,(R u121 Z2978 121),(R (R Z4801 u8 8) u86 86)⟩,⟨⟨Z985,(R (R (R Z6756 u10 10) u74 74) u104 104),Z985,Z985⟩,⟨(R Z2195 u44 44),Z7782,(R Z2195 u44 44),(R Z2195 u44 44)⟩,Z3251,(R Z5100 u86 86)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5488 u86 86),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z1381 91),Z6998,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u108 Z2462 108),Z3613⟩,⟨⟨(R u91 Z548 91),Z6047,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1538,(R (R Z7178 u10 10) u74 74),Z1538,Z1538⟩,(R Z2827 u56 56),Z3861⟩,⟨⟨(R Z773 u80 80),Z6550,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u37 Z1879 37),Z7516,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u108 Z3094 108),(R (R Z4855 u8 8) u56 56)⟩,⟨⟨(R u21 Z1044 21),Z6833,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u108 Z2258 108),Z7834,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3280,(R Z5151 u36 36)⟩⟩,⟨⟨⟨Z172,(R Z5734 u56 56),Z172,Z172⟩,⟨(R u91 Z1421 91),Z7025,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2560,Z3689⟩,⟨⟨Z634,Z6090,Z634,Z634⟩,⟨(R u91 Z1585 91),(R (R (R Z7240 u10 10) u74 74) u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R (R Z2906 u104 104) u116 116),(R (R Z4741 u8 8) u36 36)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z6624 u104 104),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 Z1962 37),(R Z7544 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z3174,(R Z4887 u8 8)⟩,⟨⟨Z1114,Z6872,Z1114,Z1114⟩,(R u37 Z2278 37),Z3322,Z5184⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5379 u36 36),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u88 Z1245 88),(R (R (R Z6909 u10 10) u74 74) u104 104),(R u88 Z1245 88),(R u88 Z1245 88)⟩,Z2382,Z3443⟩,⟨⟨Z300,Z5840,Z300,Z300⟩,⟨(R Z1495 u85 85),Z7086,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R Z2642 u116 116),Z3752⟩,⟨⟨(R u16 Z686 16),(R (R (R Z6204 u10 10) u74 74) u104 104),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z7269 u10 10) u74 74) u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u121 Z2945 121),(R Z4776 u8 8)⟩,⟨⟨(R Z934 u86 86),Z6737,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z2134,Z7754,Z2134,Z2134⟩,Z3206,Z5081⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5457 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6953,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R (R Z2434 u103 103) u109 109),Z3521⟩,⟨⟨(R u1 Z417 1),(R (R Z5962 u10 10) u74 74),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1513,Z7142,Z1513,Z1513⟩,Z2771,Z3821⟩,⟨⟨(R u16 Z732 16),Z6276,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z1789 u36 36),(R Z7354 u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u121 Z2982 121),(R (R Z4810 u8 8) u86 86)⟩,⟨⟨Z1003,(R (R Z6762 u10 10) u74 74),Z1003,Z1003⟩,⟨(R u108 Z2201 108),Z7789,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3259,Z5115⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5503 u56 56) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1385 91),Z7003,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R (R Z2485 u80 80) u104 104),Z3635⟩,⟨⟨(R u91 Z557 91),Z6066,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1548 u86 86),(R (R Z7185 u10 10) u74 74),(R Z1548 u86 86),(R Z1548 u86 86)⟩,Z2832,Z3874⟩,⟨⟨(R u16 Z780 16),Z6564,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u37 Z1885 37),Z7525,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z3111 57),(R (R (R Z4864 u8 8) u36 36) u56 56)⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z6842,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u108 Z2263 108),Z7841,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3291,(R Z5161 u56 56)⟩⟩,⟨⟨⟨Z183,(R Z5747 u56 56),Z183,Z183⟩,⟨(R u91 Z1425 91),Z7030,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2586,Z3694⟩,⟨⟨(R Z643 u5 5),Z6095,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1592 91),(R (R Z7246 u10 10) u74 74),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u57 Z2929 57),(R (R Z4753 u8 8) u86 86)⟩,⟨⟨Z883,Z6688,Z883,Z883⟩,⟨(R u37 Z1972 37),Z7555,(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z3181,(R (R Z4894 u8 8) u56 56)⟩,⟨⟨(R u21 Z1164 21),Z6881,(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u37 Z2290 37),Z3352,(R (R Z5212 u36 36) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5404 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R Z1249 u86 86) 88),(R (R Z6915 u10 10) u74 74),(R u88 (R Z1249 u86 86) 88),(R u88 (R Z1249 u86 86) 88)⟩,Z2401,Z3469⟩,⟨⟨(R Z326 u5 5),(R Z5848 u56 56),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1501,Z7092,Z1501,Z1501⟩,(R u52 Z2651 52),Z3757⟩,⟨⟨Z706,(R (R Z6222 u10 10) u74 74),Z706,Z706⟩,⟨Z1712,(R (R Z7280 u10 10) u74 74),Z1712,Z1712⟩,(R u57 Z2952 57),(R Z4783 u8 8)⟩,⟨⟨(R u27 Z945 27),Z6745,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u108 Z2145 108),Z7761,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3210,Z5085⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5465 u36 36) u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1351,Z6958,Z1351,Z1351⟩,(R u16 Z2439 16),Z3564⟩,⟨⟨(R Z455 u74 74),Z6010,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1518,Z7161,Z1518,Z1518⟩,(R Z2778 u38 38),Z3830⟩,⟨⟨Z763,Z6368,Z763,Z763⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z7362 u104 104),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u57 (R u27 Z3015 27) 57),(R (R Z4828 u8 8) u36 36)⟩,⟨⟨(R u88 Z1016 88),Z6773,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2211,(R Z7805 u104 104),Z2211,Z2211⟩,Z3264,Z5127⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5508 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1390 91),Z7008,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R (R Z2537 u97 97) u117 117),Z3644⟩,⟨⟨(R u16 Z570 16),(R Z6072 u104 104),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u27 Z1560 27),(R (R Z7206 u10 10) u74 74),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R (R Z2855 u103 103) u117 117),Z3880⟩,⟨⟨(R u16 Z789 16),(R Z6572 u104 104),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u102 (R u101 Z1938 101) 102),Z7530,(R u102 (R u101 Z1938 101) 102),(R u102 (R u101 Z1938 101) 102)⟩,(R u121 Z3138 121),(R Z4869 u8 8)⟩,⟨⟨(R u21 Z1100 21),Z6847,(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R u108 Z2267 108),Z3308,Z5171⟩⟩,⟨⟨⟨Z189,(R (R Z5770 u36 36) u56 56),Z189,Z189⟩,⟨(R u91 Z1429 91),(R (R Z7039 u10 10) u74 74),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R Z2590 u116 116),Z3716⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z6102 u10 10) u74 74),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1603,(R (R Z7251 u10 10) u74 74),Z1603,Z1603⟩,(R u121 Z2933 121),(R (R Z4758 u8 8) u36 36)⟩,⟨⟨Z908,(R (R Z6714 u10 10) u74 74),Z908,Z908⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7688,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z3193,(R (R Z4900 u8 8) u56 56)⟩,⟨⟨(R u88 Z1182 88),Z6891,(R u88 Z1182 88),(R u88 Z1182 88)⟩,Z2330,Z3373,(R (R Z5218 u56 56) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5309 u56 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1232 88),Z6899,(R u88 Z1232 88),(R u88 Z1232 88)⟩,Z2345,Z3382⟩,⟨⟨Z247,(R Z5780 u36 36),Z247,Z247⟩,⟨(R u21 Z1467 21),(R (R Z7047 u10 10) u74 74),(R u21 Z1467 21),(R u21 Z1467 21)⟩,(R u52 Z2597 52),Z3735⟩,⟨⟨(R u16 Z673 16),(R (R Z6192 u10 10) u74 74),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u88 Z1634 88),(R (R (R Z7257 u10 10) u74 74) u104 104),(R u88 Z1634 88),(R u88 Z1634 88)⟩,(R u121 Z2938 121),(R Z4763 u8 8)⟩,⟨⟨Z924,Z6725,Z924,Z924⟩,⟨(R u57 Z2076 57),Z7736,(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z3198,Z5066⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z5432 u86 86),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6924 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2407,Z3489⟩,⟨⟨(R (R Z350 u69 69) u103 103),(R Z5853 u56 56),(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨Z1506,(R Z7129 u104 104),Z1506,Z1506⟩,(R u37 Z2703 37),Z3811⟩,⟨⟨(R Z721 u80 80),Z6238,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u102 Z1751 102),(R (R Z7290 u10 10) u74 74),(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u121 Z2975 121),(R Z4792 u8 8)⟩,⟨⟨(R u91 Z979 91),(R (R Z6753 u10 10) u74 74),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2170,(R Z7773 u104 104),Z2170,Z2170⟩,Z3239,(R Z5095 u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5480 u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1378 91),(R Z6993 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u16 Z2450 16),Z3593⟩,⟨⟨(R u91 Z541 91),(R (R Z6036 u10 10) u74 74),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1532,Z7171,Z1532,Z1532⟩,(R (R Z2801 u86 86) u117 117),Z3854⟩,⟨⟨Z770,Z6534,Z770,Z770⟩,⟨(R u108 Z1853 108),(R Z7375 u104 104),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z3052,(R (R Z4849 u8 8) u36 36)⟩,⟨⟨Z1029,Z6803,Z1029,Z1029⟩,⟨(R u108 Z2255 108),(R Z7815 u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3271,Z5137⟩⟩,⟨⟨⟨Z149,(R (R Z5668 u36 36) u56 56),Z149,Z149⟩,⟨(R u27 Z1401 27),(R Z7015 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u52 Z2554 52),Z3666⟩,⟨⟨Z618,Z6081,Z618,Z618⟩,⟨(R u27 Z1571 27),(R (R Z7213 u10 10) u74 74),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u88 Z2889 88),(R (R Z4011 u8 8) u36 36)⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z6596,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u37 Z1959 37),(R Z7540 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z3166,(R Z4884 u8 8)⟩,⟨⟨(R u21 Z1105 21),Z6854,(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u108 Z2273 108),Z3315,(R Z5179 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5376 u36 36),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u88 Z1236 88),(R (R Z6906 u10 10) u74 74),(R u88 Z1236 88),(R u88 Z1236 88)⟩,(R Z2355 u38 38),Z3388⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R Z5798 u56 56),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1483,Z7057,Z1483,Z1483⟩,Z2633,Z3746⟩,⟨⟨Z680,(R (R (R Z6201 u10 10) u74 74) u104 104),Z680,Z680⟩,⟨(R u88 Z1647 88),(R (R Z7264 u10 10) u74 74),(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R u121 Z2942 121),(R Z4767 u8 8)⟩,⟨⟨(R Z931 u86 86),Z6730,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R (R Z2112 u97 97) u109 109),(R Z7742 u104 104),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,Z3202,Z5074⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5450 u56 56) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6949,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R (R Z2430 u103 103) u109 109),Z3512⟩,⟨⟨(R u88 Z385 88),(R Z5870 u56 56),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1510,Z7135,Z1510,Z1510⟩,(R u37 (R u21 Z2720 21) 37),Z3817⟩,⟨⟨(R u16 Z726 16),Z6260,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R Z1786 u36 36),Z7347,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u121 Z2979 121),(R (R (R Z4803 u8 8) u36 36) u86 86)⟩,⟨⟨Z989,(R (R Z6758 u10 10) u74 74),Z989,Z989⟩,⟨(R u108 Z2197 108),Z7784,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3252,Z5110⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5490 u56 56) u86 86),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z1382 91),Z6999,(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2464,Z3620⟩,⟨⟨(R u91 Z550 91),Z6048,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1539,(R (R Z7179 u10 10) u74 74),Z1539,Z1539⟩,(R Z2829 u56 56),Z3862⟩,⟨⟨(R Z774 u80 80),Z6552,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u37 Z1880 37),Z7519,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u108 Z3097 108),(R (R Z4861 u8 8) u36 36)⟩,⟨⟨(R u21 Z1046 21),Z6837,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u108 Z2259 108),Z7835,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3283,(R Z5152 u36 36)⟩⟩,⟨⟨⟨Z175,Z5735,Z175,Z175⟩,⟨(R u91 Z1422 91),Z7026,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2574,Z3690⟩,⟨⟨(R Z639 u5 5),Z6091,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1586 91),(R (R Z7242 u10 10) u74 74),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u57 Z2915 57),(R Z4745 u8 8)⟩,⟨⟨(R u65 Z859 65),Z6656,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1969 37),(R Z7545 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z3175,(R Z4888 u8 8)⟩,⟨⟨Z1115,Z6873,Z1115,Z1115⟩,(R u37 Z2281 37),Z3326,(R Z5187 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5386 u56 56),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u88 Z1246 88),(R (R Z6911 u10 10) u74 74),(R u88 Z1246 88),(R u88 Z1246 88)⟩,Z2388,Z3446⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z5842,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1498 u85 85),(R Z7087 u104 104),(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R Z2644 u116 116),Z3754⟩,⟨⟨(R u16 Z687 16),(R (R Z6210 u10 10) u74 74),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R Z7270 u10 10) u74 74) u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u57 Z2947 57),(R Z4777 u8 8)⟩,⟨⟨(R Z935 u86 86),Z6738,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R (R Z2140 u10 10) u44 44),Z7756,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,Z3207,Z5082⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5461 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1307,Z6954,Z1307,Z1307⟩,Z2435,Z3524⟩,⟨⟨(R u65 Z443 65),Z5966,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1514,Z7143,Z1514,Z1514⟩,(R (R Z2774 u38 38) u56 56),Z3823⟩,⟨⟨(R u16 Z733 16),Z6282,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1799,Z7356,Z1799,Z1799⟩,(R u57 (R u27 Z3003 27) 57),(R (R Z4812 u8 8) u86 86)⟩,⟨⟨(R u52 Z1005 52),Z6768,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u108 Z2203 108),Z7790,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3260,Z5116⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5505 u56 56) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1387 91),Z7004,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u121 Z2516 121),Z3639⟩,⟨⟨(R u91 Z558 91),Z6067,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1550 u86 86),(R (R Z7186 u10 10) u74 74),(R Z1550 u86 86),(R Z1550 u86 86)⟩,Z2837,Z3875⟩,⟨⟨(R u16 Z781 16),Z6566,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7526,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u57 Z3112 57),(R (R Z4865 u8 8) u36 36)⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z6843,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u108 Z2264 108),Z7846,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3294,Z5163⟩⟩,⟨⟨⟨Z184,(R Z5748 u56 56),Z184,Z184⟩,⟨(R u91 Z1426 91),Z7034,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2587,Z3696⟩,⟨⟨Z645,Z6096,Z645,Z645⟩,⟨(R u91 Z1596 91),(R (R Z7247 u10 10) u74 74),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 Z2930 121),(R Z4754 u8 8)⟩,⟨⟨Z894,Z6702,Z894,Z894⟩,⟨(R u37 Z1973 37),Z7556,(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z3186,(R Z4897 u8 8)⟩,⟨⟨(R Z1173 u24 24),(R (R Z6884 u10 10) u74 74),(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R u37 Z2291 37),Z3353,(R Z5213 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5408 u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R Z1250 u86 86) 88),(R (R Z6916 u10 10) u74 74),(R u88 (R Z1250 u86 86) 88),(R u88 (R Z1250 u86 86) 88)⟩,Z2403,Z3470⟩,⟨⟨Z334,(R Z5849 u56 56),Z334,Z334⟩,⟨Z1502,Z7118,Z1502,Z1502⟩,(R u52 Z2656 52),Z3763⟩,⟨⟨Z707,(R (R Z6223 u10 10) u74 74),Z707,Z707⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z7281 u10 10) u74 74),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u57 Z2954 57),(R (R Z4784 u8 8) u86 86)⟩,⟨⟨(R u27 Z954 27),Z6746,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u108 Z2154 108),Z7762,(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z3211,(R Z5089 u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5471 u36 36) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1354 u74 74),Z6982,(R Z1354 u74 74),(R Z1354 u74 74)⟩,Z2443,Z3574⟩,⟨⟨Z512,Z6018,Z512,Z512⟩,⟨Z1520,Z7162,Z1520,Z1520⟩,Z2790,Z3833⟩,⟨⟨Z764,(R Z6370 u104 104),Z764,Z764⟩,⟨(R Z1815 u97 97),Z7364,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u121 (R u91 Z3029 91) 121),(R (R Z4839 u8 8) u36 36)⟩,⟨⟨Z1018,Z6776,Z1018,Z1018⟩,⟨Z2214,(R Z7806 u104 104),Z2214,Z2214⟩,Z3265,Z5131⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5587,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1391 91),(R Z7010 u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2541,Z3645⟩,⟨⟨(R u16 Z582 16),Z6077,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u27 Z1564 27),(R (R (R Z7207 u10 10) u74 74) u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R (R Z2856 u103 103) u117 117),Z3881⟩,⟨⟨(R u16 Z790 16),Z6578,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u102 (R u101 Z1939 101) 102),(R Z7531 u104 104),(R u102 (R u101 Z1939 101) 102),(R u102 (R u101 Z1939 101) 102)⟩,(R u121 Z3144 121),(R Z4874 u8 8)⟩,⟨⟨(R u21 Z1101 21),(R Z6848 u104 104),(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R u108 Z2269 108),Z3310,(R Z5174 u56 56)⟩⟩,⟨⟨⟨Z190,(R Z5774 u36 36),Z190,Z190⟩,⟨Z1446,(R (R Z7042 u10 10) u74 74),Z1446,Z1446⟩,(R Z2591 u116 116),Z3718⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z6170 u10 10) u74 74),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1606,(R (R Z7252 u10 10) u74 74),Z1606,Z1606⟩,(R u121 Z2934 121),(R Z4759 u8 8)⟩,⟨⟨Z911,Z6715,Z911,Z911⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z7695,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,Z3194,(R Z4917 u56 56)⟩,⟨⟨(R u88 Z1183 88),Z6892,(R u88 Z1183 88),(R u88 Z1183 88)⟩,Z2335,Z3375,(R Z5221 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5318 u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u88 Z1233 88),Z6900,(R u88 Z1233 88),(R u88 Z1233 88)⟩,Z2348,Z3384⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z5783 u36 36) u56 56),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1470,(R (R Z7048 u10 10) u74 74),Z1470,Z1470⟩,(R u52 Z2600 52),Z3739⟩,⟨⟨(R u16 Z674 16),(R (R Z6194 u10 10) u74 74),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1636,(R (R Z7259 u10 10) u74 74),Z1636,Z1636⟩,(R u121 Z2939 121),(R (R Z4764 u8 8) u56 56)⟩,⟨⟨Z925,Z6726,Z925,Z925⟩,⟨(R u121 Z2093 121),Z7738,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3199,(R Z5069 u56 56)⟩⟩,⟨⟨⟨Z35,(R Z5441 u86 86),Z35,Z35⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6926,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2418,Z3491⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R Z5857 u56 56),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1507,Z7131,Z1507,Z1507⟩,(R u37 Z2708 37),Z3813⟩,⟨⟨(R Z722 u74 74),Z6254,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u102 Z1755 102),(R (R Z7291 u10 10) u74 74),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u121 Z2976 121),(R Z4793 u8 8)⟩,⟨⟨(R u91 Z980 91),(R (R Z6754 u10 10) u74 74),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z2193 u44 44),(R Z7774 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3245,(R (R Z5098 u56 56) u86 86)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5481 u86 86),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z1379 91),Z6995,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u16 Z2451 16),Z3596⟩,⟨⟨(R u91 Z544 91),Z6045,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1533,(R (R Z7174 u10 10) u74 74),Z1533,Z1533⟩,Z2806,Z3858⟩,⟨⟨(R Z771 u80 80),Z6535,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u108 Z1859 108),Z7383,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u52 Z3070 52),(R Z4852 u8 8)⟩,⟨⟨(R u88 Z1032 88),Z6829,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u108 Z2256 108),(R Z7816 u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3276,Z5141⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z5689 u56 56),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u27 Z1403 27),Z7022,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u52 Z2555 52),Z3668⟩,⟨⟨Z621,Z6084,Z621,Z621⟩,⟨(R u91 Z1580 91),(R (R Z7238 u10 10) u74 74),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u88 Z2894 88),(R Z4659 u56 56)⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z6618 u104 104),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u37 Z1960 37),(R Z7541 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z3172,(R (R Z4885 u8 8) u56 56)⟩,⟨⟨Z1112,Z6869,Z1112,Z1112⟩,(R u108 Z2274 108),Z3316,Z5180⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5377 u36 36),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u88 Z1237 88),(R (R Z6907 u10 10) u74 74),(R u88 Z1237 88),(R u88 Z1237 88)⟩,(R u102 Z2369 102),Z3390⟩,⟨⟨(R u102 Z291 102),(R Z5819 u56 56),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1489,Z7058,Z1489,Z1489⟩,Z2639,Z3749⟩,⟨⟨Z681,(R (R (R Z6202 u10 10) u74 74) u104 104),Z681,Z681⟩,⟨(R u88 Z1650 88),(R (R (R Z7266 u10 10) u74 74) u104 104),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u121 Z2943 121),(R (R Z4769 u8 8) u86 86)⟩,⟨⟨(R Z932 u86 86),(R (R Z6731 u10 10) u74 74),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z2117,(R Z7743 u104 104),Z2117,Z2117⟩,Z3203,Z5076⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5452 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6950,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R (R Z2432 u103 103) u109 109),Z3517⟩,⟨⟨(R u88 Z391 88),(R Z5871 u56 56),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1511,Z7136,Z1511,Z1511⟩,Z2753,Z3818⟩,⟨⟨(R u16 Z728 16),Z6270,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R Z1787 u36 36),Z7350,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u121 Z2980 121),(R (R Z4806 u8 8) u86 86)⟩,⟨⟨Z992,(R (R Z6759 u10 10) u74 74),Z992,Z992⟩,⟨(R u108 Z2198 108),Z7785,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3257,Z5112⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5491 u86 86),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1383 91),Z7000,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u108 Z2467 108),Z3632⟩,⟨⟨(R u91 Z554 91),Z6064,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1545,(R (R (R Z7180 u10 10) u74 74) u104 104),Z1545,Z1545⟩,(R Z2830 u56 56),Z3866⟩,⟨⟨(R Z775 u80 80),Z6560,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u37 Z1882 37),Z7522,(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R Z3100 u116 116),(R (R Z4862 u8 8) u36 36)⟩,⟨⟨(R u21 Z1051 21),Z6839,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u108 Z2260 108),Z7836,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R Z3285 u56 56),(R (R Z5153 u36 36) u56 56)⟩⟩,⟨⟨⟨Z178,Z5736,Z178,Z178⟩,⟨(R u91 Z1423 91),Z7028,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2577,Z3691⟩,⟨⟨(R Z640 u5 5),Z6093,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1590 91),(R (R Z7243 u10 10) u74 74),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u57 Z2917 57),(R Z4751 u8 8)⟩,⟨⟨(R u65 Z866 65),Z6668,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1970 37),Z7552,(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z3178,(R Z4889 u8 8)⟩,⟨⟨Z1148,Z6875,Z1148,Z1148⟩,(R u37 Z2284 37),Z3341,(R Z5188 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z5399 u56 56),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u88 Z1247 88),(R (R Z6912 u10 10) u74 74),(R u88 Z1247 88),(R u88 Z1247 88)⟩,Z2389,Z3447⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z5843 u56 56),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1499 u85 85),Z7089,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R Z2645 u116 116),Z3755⟩,⟨⟨Z691,(R (R Z6214 u10 10) u74 74),Z691,Z691⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R (R Z7271 u10 10) u74 74) u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u57 Z2949 57),(R Z4781 u8 8)⟩,⟨⟨Z936,Z6739,Z936,Z936⟩,⟨(R (R Z2141 u10 10) u44 44),Z7757,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,Z3208,Z5083⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5462 u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1329,Z6956,Z1329,Z1329⟩,Z2437,Z3525⟩,⟨⟨(R u65 Z447 65),Z5994,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1515,Z7158,Z1515,Z1515⟩,(R (R Z2776 u38 38) u56 56),Z3824⟩,⟨⟨Z739,Z6364,Z739,Z739⟩,⟨(R (R Z1812 u97 97) u103 103),Z7357,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z4816 u8 8) u36 36)⟩,⟨⟨(R u52 Z1009 52),Z6769,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u108 Z2205 108),Z7794,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3262,Z5120⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5506 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1388 91),Z7006,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u121 Z2523 121),Z3641⟩,⟨⟨Z560,Z6068,Z560,Z560⟩,⟨(R Z1551 u86 86),(R (R Z7204 u10 10) u74 74),(R Z1551 u86 86),(R Z1551 u86 86)⟩,Z2850,Z3876⟩,⟨⟨(R u16 Z783 16),Z6568,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u102 (R u101 Z1936 101) 102),Z7528,(R u102 (R u101 Z1936 101) 102),(R u102 (R u101 Z1936 101) 102)⟩,(R u57 Z3118 57),(R (R Z4866 u8 8) u36 36)⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z6845,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R u108 Z2265 108),Z3297,Z5165⟩⟩,⟨⟨⟨Z185,(R Z5749 u56 56),Z185,Z185⟩,⟨(R u91 Z1427 91),Z7035,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2588 u116 116),Z3707⟩,⟨⟨Z647,Z6098,Z647,Z647⟩,⟨(R u91 Z1597 91),(R (R Z7248 u10 10) u74 74),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2931 121),(R Z4755 u8 8)⟩,⟨⟨Z901,Z6704,Z901,Z901⟩,⟨(R u37 Z1974 37),Z7564,(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z3187,(R (R Z4898 u8 8) u56 56)⟩,⟨⟨(R u88 Z1180 88),Z6887,(R u88 Z1180 88),(R u88 Z1180 88)⟩,Z2299,Z3359,(R Z5214 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5412 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R Z1251 u86 86) 88),Z6918,(R u88 (R Z1251 u86 86) 88),(R u88 (R Z1251 u86 86) 88)⟩,Z2404,Z3472⟩,⟨⟨(R Z347 u69 69),Z5850,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1503,Z7119,Z1503,Z1503⟩,(R u52 Z2662 52),Z3795⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R (R Z6224 u10 10) u74 74),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z7282 u10 10) u74 74),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u57 Z2955 57),(R Z4785 u8 8)⟩,⟨⟨(R u91 Z971 91),Z6747,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 Z2155 108),Z7766,(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3219,(R Z5090 u86 86)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5472 u36 36) u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1356 u74 74),Z6983,(R Z1356 u74 74),(R Z1356 u74 74)⟩,(R u16 Z2444 16),Z3575⟩,⟨⟨(R u27 Z518 27),Z6022,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1524,Z7164,Z1524,Z1524⟩,(R u102 Z2791 102),Z3835⟩,⟨⟨Z765,Z6390,Z765,Z765⟩,⟨(R (R Z1817 u97 97) u103 103),Z7367,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u121 (R u91 Z3038 91) 121),(R Z4842 u8 8)⟩,⟨⟨(R u88 Z1021 88),Z6777,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2222,(R Z7807 u104 104),Z2222,Z2222⟩,Z3267,(R Z5134 u56 56)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5596,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1392 91),(R Z7011 u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u52 Z2544 52),Z3649⟩,⟨⟨(R u108 Z600 108),Z6078,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1565 27),(R (R Z7209 u10 10) u74 74),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R Z2857 u103 103),Z3882⟩,⟨⟨(R u16 Z793 16),Z6580,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u102 (R u101 Z1940 101) 102),Z7533,(R u102 (R u101 Z1940 101) 102),(R u102 (R u101 Z1940 101) 102)⟩,(R (R Z3155 u109 109) u117 117),(R Z4876 u8 8)⟩,⟨⟨(R u21 Z1102 21),Z6850,(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u108 Z2270 108),Z3311,Z5176⟩⟩,⟨⟨⟨Z191,(R (R Z5775 u36 36) u56 56),Z191,Z191⟩,⟨Z1447,(R (R Z7043 u10 10) u74 74),Z1447,Z1447⟩,(R Z2593 u116 116),Z3719⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z6172 u10 10) u74 74),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u16 Z1616 16),(R (R Z7254 u10 10) u74 74),(R u16 Z1616 16),(R u16 Z1616 16)⟩,(R u121 Z2935 121),(R Z4760 u8 8)⟩,⟨⟨Z913,Z6720,Z913,Z913⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7699,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,Z3195,(R (R Z4956 u36 36) u86 86)⟩,⟨⟨(R u88 Z1184 88),Z6895,(R u88 Z1184 88),(R u88 Z1184 88)⟩,Z2336,Z3376,Z5228⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5320 u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 Z1234 88),(R (R Z6901 u10 10) u74 74),(R u88 Z1234 88),(R u88 Z1234 88)⟩,(R Z2351 u38 38),Z3385⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z5784 u36 36) u56 56),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1476,(R (R Z7050 u10 10) u74 74),Z1476,Z1476⟩,(R u52 Z2604 52),Z3742⟩,⟨⟨(R u16 Z675 16),(R (R Z6196 u10 10) u74 74),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u88 Z1641 88),(R (R Z7262 u10 10) u74 74),(R u88 Z1641 88),(R u88 Z1641 88)⟩,(R u121 Z2940 121),(R Z4765 u8 8)⟩,⟨⟨Z929,Z6728,Z929,Z929⟩,⟨(R u121 Z2100 121),Z7739,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3200,Z5072⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5443 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6929,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2427,Z3495⟩,⟨⟨Z380,(R Z5863 u56 56),Z380,Z380⟩,⟨Z1508,Z7132,Z1508,Z1508⟩,(R u37 (R u21 Z2710 21) 37),Z3814⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z6256,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R Z1762 u97 97),(R Z7312 u104 104),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u121 Z2977 121),(R (R Z4795 u8 8) u56 56)⟩,⟨⟨(R u91 Z982 91),(R (R Z6755 u10 10) u74 74),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z2194 u44 44),(R Z7775 u104 104),(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3246,(R Z5099 u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5487 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1380 91),Z6996,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u16 Z2455 16),Z3603⟩,⟨⟨(R u91 Z546 91),Z6046,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1536,(R (R Z7177 u10 10) u74 74),Z1536,Z1536⟩,Z2821,Z3860⟩,⟨⟨(R Z772 u80 80),Z6536,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1867 u104 104) u116 116),Z7385,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R Z3075 u44 44),(R Z4853 u8 8)⟩,⟨⟨(R Z1039 u116 116),Z6830,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u108 Z2257 108),(R Z7817 u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3277,(R Z5150 u36 36)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5732,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u27 Z1404 27),Z7024,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u52 Z2557 52),Z3670⟩,⟨⟨Z628,Z6089,Z628,Z628⟩,⟨(R u91 Z1584 91),(R (R Z7239 u10 10) u74 74),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u88 Z2900 88),(R Z4733 u8 8)⟩,⟨⟨Z830,(R Z6620 u104 104),Z830,Z830⟩,⟨(R u37 Z1961 37),(R Z7543 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z3173,(R Z4886 u8 8)⟩,⟨⟨Z1113,Z6871,Z1113,Z1113⟩,(R u108 Z2275 108),Z3317,(R Z5183 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5378 u36 36) u56 56),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u88 Z1244 88),(R (R Z6908 u10 10) u74 74),(R u88 Z1244 88),(R u88 Z1244 88)⟩,(R Z2378 u109 109),Z3441⟩,⟨⟨(R (R Z294 u69 69) u86 86),(R Z5839 u56 56),(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨(R Z1494 u85 85),Z7085,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R Z2641 u116 116),Z3750⟩,⟨⟨(R u16 Z685 16),(R (R (R Z6203 u10 10) u74 74) u104 104),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R Z1655 u80 80),(R (R (R Z7267 u10 10) u74 74) u104 104),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u121 Z2944 121),(R (R Z4774 u8 8) u36 36)⟩,⟨⟨Z933,Z6732,Z933,Z933⟩,⟨Z2122,(R Z7745 u104 104),Z2122,Z2122⟩,Z3205,(R Z5078 u36 36)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5454 u36 36) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6951 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R Z2433 u103 103),Z3519⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z5954,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1512,Z7139,Z1512,Z1512⟩,Z2762,Z3820⟩,⟨⟨(R u16 Z729 16),Z6274,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1788 u36 36),Z7353,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 Z2981 121),(R (R (R Z4809 u8 8) u56 56) u86 86)⟩,⟨⟨(R u52 Z999 52),(R (R Z6761 u10 10) u74 74),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u108 Z2200 108),Z7786,(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3258,Z5113⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5493 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z1384 91),(R Z7001 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u108 Z2473 108),Z3633⟩,⟨⟨(R u91 Z555 91),Z6065,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1547 u86 86),(R (R Z7182 u10 10) u74 74),(R Z1547 u86 86),(R Z1547 u86 86)⟩,(R Z2831 u56 56),Z3868⟩,⟨⟨(R u16 Z778 16),Z6562,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u37 Z1883 37),(R Z7523 u104 104),(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z3105,(R (R Z4863 u8 8) u36 36)⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z6840 u104 104),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u108 Z2262 108),Z7840,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R Z3288 u56 56),(R Z5154 u36 36)⟩⟩,⟨⟨⟨Z182,Z5737,Z182,Z182⟩,⟨(R u91 Z1424 91),Z7029,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2585,Z3692⟩,⟨⟨(R Z642 u5 5),Z6094,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1591 91),(R (R Z7245 u10 10) u74 74),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u57 Z2924 57),(R Z4752 u8 8)⟩,⟨⟨(R Z878 u85 85),Z6672,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 Z1971 37),Z7554,(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z3180,(R Z4891 u8 8)⟩,⟨⟨(R u21 Z1160 21),Z6876,(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u37 Z2285 37),Z3351,Z5190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5402,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R Z1248 u86 86) 88),(R (R Z6914 u10 10) u74 74),(R u88 (R Z1248 u86 86) 88),(R u88 (R Z1248 u86 86) 88)⟩,Z2392,Z3449⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z5847 u56 56),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1500,Z7090,Z1500,Z1500⟩,(R u52 Z2649 52),Z3756⟩,⟨⟨Z705,(R (R Z6221 u10 10) u74 74),Z705,Z705⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7278 u10 10) u74 74),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u57 Z2951 57),(R Z4782 u8 8)⟩,⟨⟨(R u27 Z941 27),Z6742,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 Z2144 108),Z7758,(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3209,(R Z5084 u56 56)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5463 u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1344,Z6957,Z1344,Z1344⟩,Z2438,Z3539⟩,⟨⟨(R u65 Z450 65),Z6006,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1517,Z7160,Z1517,Z1517⟩,(R (R Z2777 u38 38) u56 56),Z3825⟩,⟨⟨Z761,Z6366,Z761,Z761⟩,⟨(R (R Z1813 u97 97) u103 103),Z7360,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u57 (R u27 Z3014 27) 57),(R Z4823 u8 8)⟩,⟨⟨(R Z1010 u24 24),Z6770,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z2207,(R Z7803 u104 104),Z2207,Z2207⟩,Z3263,Z5125⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5507 u86 86),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1389 91),Z7007,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u121 Z2529 121),Z3642⟩,⟨⟨Z565,(R Z6070 u104 104),Z565,Z565⟩,⟨(R Z1552 u86 86),(R (R Z7205 u10 10) u74 74),(R Z1552 u86 86),(R Z1552 u86 86)⟩,(R (R Z2853 u103 103) u117 117),Z3879⟩,⟨⟨(R u16 Z784 16),(R Z6570 u104 104),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u102 (R u101 Z1937 101) 102),Z7529,(R u102 (R u101 Z1937 101) 102),(R u102 (R u101 Z1937 101) 102)⟩,(R u121 Z3132 121),(R (R Z4867 u8 8) u36 36)⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z6846,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,(R u108 Z2266 108),Z3303,(R Z5168 u56 56)⟩⟩,⟨⟨⟨Z188,(R Z5759 u36 36),Z188,Z188⟩,⟨(R u91 Z1428 91),(R (R Z7037 u10 10) u74 74),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R Z2589 u116 116),Z3708⟩,⟨⟨(R Z665 u69 69),Z6100,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1598 91),(R (R (R Z7249 u10 10) u74 74) u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z2932 121),(R Z4756 u8 8)⟩,⟨⟨Z906,Z6713,Z906,Z906⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z7565,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,Z3188,(R (R Z4899 u8 8) u56 56)⟩,⟨⟨(R u88 Z1181 88),Z6890,(R u88 Z1181 88),(R u88 Z1181 88)⟩,Z2329,Z3372,(R Z5215 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5413 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1252 88),Z6921,(R u88 Z1252 88),(R u88 Z1252 88)⟩,Z2405,Z3475⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z5851,(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨Z1504,Z7122,Z1504,Z1504⟩,(R (R u52 (R Z2668 u36 36) 52) u56 56),Z3799⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R (R Z6226 u10 10) u74 74),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7284 u10 10) u74 74),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u121 Z2973 121),(R Z4787 u8 8)⟩,⟨⟨(R u91 Z973 91),(R (R Z6748 u10 10) u74 74),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u108 Z2157 108),(R Z7770 u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3233,(R Z5091 u86 86)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z5473 u86 86),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R Z1357 u74 74),Z6986,(R Z1357 u74 74),(R Z1357 u74 74)⟩,(R u16 Z2445 16),Z3579⟩,⟨⟨(R u27 Z522 27),Z6026,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1527,Z7165,Z1527,Z1527⟩,(R u102 Z2793 102),Z3840⟩,⟨⟨Z766,Z6396,Z766,Z766⟩,⟨(R u108 Z1846 108),(R Z7371 u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u121 (R u91 Z3040 91) 121),(R Z4846 u8 8)⟩,⟨⟨(R u88 Z1026 88),Z6796,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u108 Z2253 108),(R Z7809 u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3268,Z5135⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5606,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1393 91),(R Z7013 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u52 Z2552 52),Z3661⟩,⟨⟨(R u108 Z611 108),Z6079,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1566 27),(R (R Z7210 u10 10) u74 74),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R (R Z2858 u103 103) u117 117),Z3883⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z6584,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u102 (R u101 Z1941 101) 102),Z7534,(R u102 (R u101 Z1941 101) 102),(R u102 (R u101 Z1941 101) 102)⟩,Z3158,(R Z4882 u8 8)⟩,⟨⟨(R u21 Z1103 21),Z6851,(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R u108 Z2271 108),Z3312,Z5177⟩⟩,⟨⟨⟨Z192,(R Z5776 u36 36),Z192,Z192⟩,⟨(R u21 Z1455 21),(R (R Z7044 u10 10) u74 74),(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2594,Z3722⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z6178 u10 10) u74 74),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u16 Z1618 16),(R (R Z7255 u10 10) u74 74),(R u16 Z1618 16),(R u16 Z1618 16)⟩,(R u121 Z2936 121),(R Z4761 u8 8)⟩,⟨⟨Z918,Z6721,Z918,Z918⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z7721,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,Z3196,(R Z5038 u56 56)⟩,⟨⟨Z1193,Z6896,Z1193,Z1193⟩,Z2341,Z3378,Z5251⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22312 ok22312)
