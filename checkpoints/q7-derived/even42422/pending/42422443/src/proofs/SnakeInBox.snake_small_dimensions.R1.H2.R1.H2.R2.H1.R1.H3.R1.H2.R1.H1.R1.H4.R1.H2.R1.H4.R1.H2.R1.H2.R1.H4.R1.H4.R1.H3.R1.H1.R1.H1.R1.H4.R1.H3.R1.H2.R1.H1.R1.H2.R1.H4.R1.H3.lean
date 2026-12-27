import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s40101 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408215) (lf 57349) (lf 57349)) (node (lf 88255274378863047984037892) (lf 1116979578671136798) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 8264979113515059462196) (lf 1614019) (lf 1614019)) (node (lf 1639378441399517228) (lf 8707583855704349605900) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 918820095555379332) (lf 3309953) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1417381) (lf 8486213926217247342616) (lf 1417381) (lf 1417381)) (node (lf 6107619411) (lf 1112479277309526028) (lf 6107619411) (lf 6107619411)) (node (lf 8121131093) (lf 990869989521752078) (lf 8121131093) (lf 8121131093))) (node (node (lf 1261038684137005078) (lf 878297596123529256) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 8855301943827497320616) (lf 9371729701549977747484) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 68725987057749) (lf 1112518860668239898) (lf 68725987057749) (lf 68725987057749)) (node (lf 1139548161054703836) (lf 87969520812064) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10671579287) (lf 1144021520621748288) (lf 10671579287) (lf 10671579287)) (node (lf 2056379) (lf 1144001175227007006) (lf 2056379) (lf 2056379)) (node (lf 15906676963) (lf 1112510067393658948) (lf 15906676963) (lf 15906676963)) (lf 3244321))) (node (node (node (lf 1597603) (lf 3309923) (lf 1597603) (lf 1597603)) (node (lf 6912532515) (lf 95667175882798) (lf 6912532515) (lf 6912532515)) (node (lf 6912925769) (lf 9298185936127558189114) (lf 6912925769) (lf 6912925769)) (node (lf 1957999) (lf 882782498147827724) (lf 1957999) (lf 1957999))) (node (node (lf 927837191354318991) (lf 16107724944) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1433647) (lf 9150422813661565763608) (lf 1433647) (lf 1433647)) (node (lf 14832804051) (lf 1062947927746248716) (lf 14832804051) (lf 14832804051)) (node (lf 16443547829) (lf 720660611364814874) (lf 16443547829) (lf 16443547829))) (node (node (lf 102815008776339) (lf 107213927022636) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416622757) (lf 1080966175619760156) (lf 12416622757) (lf 12416622757)) (node (lf 8265136760400524181660) (lf 990890335050367008) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70926889590849) (lf 8781532974780047196196) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 53330676293657) (lf 1135023667417153620) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953493661) (lf 1008898681950765096) (lf 12953493661) (lf 12953493661)) (node (lf 9003074083391570215076) (lf 135804450734160) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473717))) (node (node (node (lf 1543626759) (lf 3162479) (lf 1543626759) (lf 1543626759)) (node (lf 1333091880732508196) (lf 1026937272937513044) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1925325) (lf 1135043453861691464) (lf 1925325) (lf 1925325)) (node (lf 9372026984762366017710) (lf 6051225688587089690638) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14161240211) (lf 1116999920173121560) (lf 14161240211) (lf 14161240211)) (node (lf 16040452263) (lf 8264852999531353325596) (lf 16040452263) (lf 16040452263)) (node (lf 15101255833) (lf 882783596854009870) (lf 15101255833) (lf 15101255833)) (node (lf 2040053) (lf 8781532969282489057306) (lf 2040053) (lf 2040053))) (node (node (lf 51129505521677) (lf 1116999921649516590) (lf 51129505521677) (lf 51129505521677)) (node (lf 1368215) (lf 9371900838335818137628) (lf 1368215) (lf 1368215)) (node (lf 1144037465285902494) (lf 90167940087844) (lf 1144037465285902494) (lf 1144037465285902494)) (node (lf 3244301) (lf 882802292578353200) (lf 3244301) (lf 3244301))) (node (node (lf 106113677893777) (lf 1117018065000661092) (lf 106113677893777) (lf 106113677893777)) (node (lf 4362592315) (lf 1080969475228434476) (lf 4362592315) (lf 4362592315)) (node (lf 16175112361) (lf 1071977664975962163) (lf 16175112361) (lf 16175112361)) (lf 3375425))) (node (node (node (lf 83572548485252) (lf 3473785) (lf 83572548485252) (lf 83572548485252)) (node (lf 1515689) (lf 6420169582758764707864) (lf 1515689) (lf 1515689)) (node (lf 663631) (lf 1135043461646352504) (lf 663631) (lf 663631)) (node (lf 2056437) (lf 7231862345302922264590) (lf 2056437) (lf 2056437))) (node (node (lf 2080579607) (lf 1035935127148740636) (lf 2080579607) (lf 2080579607)) (node (lf 1369129474381414440) (lf 6862963500321660567580) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 6107586587) (lf 1112477079225761818) (lf 6107586587) (lf 6107586587)) (node (lf 17114816699) (lf 8781388857392947822624) (lf 17114816699) (lf 17114816699))) (node (node (lf 34636831121435) (lf 107214866546746) (lf 34636831121435) (lf 34636831121435)) (node (lf 12416622761) (lf 1144046257217454108) (lf 12416622761) (lf 12416622761)) (node (lf 7181475939) (lf 990888681219186736) (lf 7181475939) (lf 7181475939)) (node (lf 3408153) (lf 8781641078763290329156) (lf 3408153) (lf 3408153))) (node (node (lf 1368227) (lf 756690508969213980) (lf 1368227) (lf 1368227)) (node (lf 17114325167) (lf 1135039059036438572) (lf 17114325167) (lf 17114325167)) (node (lf 16040960235) (lf 8781289767206029213708) (lf 16040960235) (lf 16040960235)) (lf 3195211)))) (node (node (node (node (lf 155655) (lf 3391835) (lf 155655) (lf 155655)) (node (lf 125905692598437) (lf 131952670801960) (lf 125905692598437) (lf 125905692598437)) (node (lf 55531042054213) (lf 9297996781644673400884) (lf 55531042054213) (lf 55531042054213)) (node (lf 139104396091621) (lf 7231862344203410636812) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1171471) (lf 107212988088350) (lf 1171471) (lf 1171471)) (node (lf 1941677) (lf 6862945483724127797272) (lf 1941677) (lf 1941677)) (node (lf 14295916691) (lf 882803942651101196) (lf 14295916691) (lf 14295916691)) (node (lf 8389566517) (lf 8707854072781503954958) (lf 8389566517) (lf 8389566517))) (node (node (lf 1319065) (lf 107213658587176) (lf 1319065) (lf 1319065)) (node (lf 8855301943827363070096) (lf 7896017197248293535772) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 12839492374438441861204) (lf 806234503990509600) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17114816751) (lf 8781713116566119088160) (lf 17114816751) (lf 17114816751))) (node (node (lf 10671546511) (lf 125357412614216) (lf 10671546511) (lf 10671546511)) (node (lf 16845856923) (lf 7822194198753371848744) (lf 16845856923) (lf 16845856923)) (node (lf 130307497681061) (lf 1112518863486812228) (lf 130307497681061) (lf 130307497681061)) (lf 3227941))) (node (node (node (lf 2483134469) (lf 3539301) (lf 2483134469) (lf 2483134469)) (node (lf 15503532199) (lf 1026922979286351930) (lf 15503532199) (lf 15503532199)) (node (lf 1468229558850879494) (lf 1080987068756918336) (lf 1468229558850879494) (lf 1468229558850879494)) (node (lf 13503584176538449985582) (lf 882782501369053196) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 97316511015053) (lf 878287699444989976) (lf 97316511015053) (lf 97316511015053)) (node (lf 61026184060943) (lf 1143997876692123672) (lf 61026184060943) (lf 61026184060943)) (node (lf 16443482325) (lf 1071955127001006092) (lf 16443482325) (lf 16443482325)) (node (lf 1040503) (lf 8117306067439661121562) (lf 1040503) (lf 1040503))) (node (node (lf 981886983952629915) (lf 1035935128222482476) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 466983) (lf 864776895194464284) (lf 466983) (lf 466983)) (node (lf 9298167940976408625308) (lf 1112518861070893088) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 14167680482238421270592) (lf 1071946878650286116) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 10625756967207516225564) (lf 131955758227542) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 16980123805) (lf 8412724196293774934056) (lf 16980123805) (lf 16980123805)) (node (lf 13208400242012121219110) (lf 135805524607056) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408183))) (node (node (node (lf 319495) (lf 3482023) (lf 319495) (lf 319495)) (node (lf 11342766245) (lf 1008923973939626070) (lf 11342766245) (lf 11342766245)) (node (lf 1794243) (lf 9298185950421209350228) (lf 1794243) (lf 1794243)) (node (lf 9372022478413690945710) (lf 8117261024846317568014) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5704687635) (lf 878294296783290396) (lf 5704687635) (lf 5704687635)) (node (lf 131403384938639) (lf 6346436651858344083484) (lf 131403384938639) (lf 131403384938639)) (node (lf 16711852185) (lf 78070694699022) (lf 16711852185) (lf 16711852185)) (node (lf 8389615707) (lf 1071941381092147226) (lf 8389615707) (lf 8389615707))) (node (node (lf 10805813403) (lf 878307492533633076) (lf 10805813403) (lf 10805813403)) (node (lf 1515577) (lf 1080987066340999196) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 1112510065246175268) (lf 1843297) (lf 1843297)) (node (lf 3162383) (lf 96765613834288) (lf 3162383) (lf 3162383))) (node (node (lf 123705863905425) (lf 1117019164512288870) (lf 123705863905425) (lf 123705863905425)) (node (lf 4228341807) (lf 1008900880974020652) (lf 4228341807) (lf 4228341807)) (node (lf 1117024664420122792) (lf 135804451029084) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3178821))) (node (node (node (lf 92369178460292) (lf 3219847) (lf 92369178460292) (lf 92369178460292)) (node (lf 128655344124076) (lf 7822122132363240767512) (lf 128655344124076) (lf 128655344124076)) (node (lf 647183) (lf 639588116323221516) (lf 647183) (lf 647183)) (node (lf 2023651) (lf 8781388847497343172622) (lf 2023651) (lf 2023651))) (node (node (lf 10671562903) (lf 1144021518205829148) (lf 10671562903) (lf 10671562903)) (node (lf 106114751783057) (lf 1080958479038251036) (lf 106114751783057) (lf 106114751783057)) (node (lf 14832853203) (lf 792718200235491354) (lf 14832853203) (lf 14832853203)) (node (lf 70926889558125) (lf 8117360113933724549152) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10551816850933027127310) (lf 1116999922454822970) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 12953526425) (lf 7822194193255813709854) (lf 12953526425) (lf 12953526425)) (node (lf 8634112179769926238370) (lf 1062947930162167856) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3162395) (lf 1071964472044535876) (lf 3162395) (lf 3162395))) (node (node (lf 55528088969251) (lf 837755302262030364) (lf 55528088969251) (lf 55528088969251)) (node (lf 70922862583857) (lf 9372080991117006307372) (lf 70922862583857) (lf 70922862583857)) (node (lf 16040943843) (lf 6493947545257412608012) (lf 16040943843) (lf 16040943843)) (lf 3342667)))) (node (node (node (node (lf 1204357) (lf 3244381) (lf 1204357) (lf 1204357)) (node (lf 8412526040113757855906) (lf 954857688666898476) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1459221260487139332) (lf 9298167918430513791028) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 132507057627309) (lf 8781388846397831544844) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9961593105864873598986) (lf 107214464483380) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 130304007577765) (lf 810731500642664472) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132995625029) (lf 98415686582284) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980582645) (lf 1071934785230585870) (lf 16980582645) (lf 16980582645))) (node (node (lf 50029859676187) (lf 1026927928699289640) (lf 50029859676187) (lf 50029859676187)) (node (lf 417811) (lf 9150395794262824747036) (lf 417811) (lf 417811)) (node (lf 12839492374438441811996) (lf 1112485875721568288) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1148555360443678910) (lf 792723699739787300) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 18144022470681) (lf 138551552344136) (lf 18144022470681) (lf 18144022470681)) (node (lf 16980123835) (lf 6862999535715749363752) (lf 16980123835) (lf 16980123835)) (node (lf 15906676901) (lf 1112519962998456388) (lf 15906676901) (lf 15906676901)) (lf 3457321))) (node (node (node (lf 4630814725) (lf 3539303) (lf 4630814725) (lf 4630814725)) (node (lf 15503581351) (lf 116557896908872) (lf 15503581351) (lf 15503581351)) (node (lf 745551) (lf 1135039060378615872) (lf 745551) (lf 745551)) (node (lf 132507192058063) (lf 76974404534284) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11879456909) (lf 878300893584719896) (lf 11879456909) (lf 11879456909)) (node (lf 11879702695) (lf 9298167903037351002136) (lf 11879702695) (lf 11879702695)) (node (lf 1540295949585891350) (lf 693632411363393550) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 2089207) (lf 792718202181648410) (lf 2089207) (lf 2089207))) (node (node (lf 2214830107) (lf 1144021519279570988) (lf 2214830107) (lf 2214830107)) (node (lf 1515687) (lf 9150449837458353291292) (lf 1515687) (lf 1515687)) (node (lf 17114603679) (lf 98417029152800) (lf 17114603679) (lf 17114603679)) (node (lf 3227907) (lf 990882086565675044) (lf 3227907) (lf 3227907))) (node (node (lf 88521357631633) (lf 1026943873429831776) (lf 88521357631633) (lf 88521357631633)) (node (lf 16979959965) (lf 9298275998224501112872) (lf 16979959965) (lf 16979959965)) (node (lf 1108016365720846502) (lf 8590590003) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3522871))) (node (node (node (lf 10134610055) (lf 3473779) (lf 10134610055) (lf 10134610055)) (node (lf 1384615) (lf 1135030261064368224) (lf 1384615) (lf 1384615)) (node (lf 14832738501) (lf 9298185957018279116896) (lf 14832738501) (lf 14832738501)) (node (lf 16175177905) (lf 6493974567954688507918) (lf 16175177905) (lf 16175177905))) (node (node (lf 5704687641) (lf 878300893853155356) (lf 5704687641) (lf 5704687641)) (node (lf 26941189365801) (lf 7822176177757792567324) (lf 26941189365801) (lf 26941189365801)) (node (lf 1117015867253227672) (lf 990869989521514510) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8523833403) (lf 990876589007536154) (lf 8523833403) (lf 8523833403))) (node (node (lf 14832345243) (lf 1008913530995081268) (lf 14832345243) (lf 14832345243)) (node (lf 8120639541) (lf 1080989265364287516) (lf 8120639541) (lf 8120639541)) (node (lf 70925010214945) (lf 90168544387108) (lf 70925010214945) (lf 70925010214945)) (node (lf 3293455) (lf 8781713125362212110384) (lf 3293455) (lf 3293455))) (node (node (lf 8264866511433774596240) (lf 138554572824700) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12953575611) (lf 8265096202707324796972) (lf 12953575611) (lf 12953575611)) (node (lf 136355549839528) (lf 5682236762817187397644) (lf 136355549839528) (lf 136355549839528)) (lf 3293509))) (node (node (node (lf 1155085) (lf 3441021) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 1080949682676662296) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714383) (lf 693631311851765772) (lf 16040714383) (lf 16040714383)) (node (lf 2056371) (lf 8117360104038119899150) (lf 2056371) (lf 2056371))) (node (node (lf 14429642899) (lf 954870333990141982) (lf 14429642899) (lf 14429642899)) (node (lf 106114751766673) (lf 6641611578635998052380) (lf 106114751766673) (lf 106114751766673)) (node (lf 2056411) (lf 1112496870435356698) (lf 2056411) (lf 2056411)) (node (lf 14020088513050675347548) (lf 882793493264105504) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 105014166282395) (lf 954870336271843392) (lf 105014166282395) (lf 105014166282395)) (node (lf 9150449853405299277976) (lf 9371720695450234617886) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 55531981545509) (lf 1112519961656279088) (lf 55531981545509) (lf 55531981545509)) (node (lf 3326235) (lf 1071986461069115472) (lf 3326235) (lf 3326235))) (node (node (lf 29140078370853) (lf 1008892088102420508) (lf 29140078370853) (lf 29140078370853)) (node (lf 11806492703664705568800) (lf 1008901980485648430) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 2056427) (lf 8707556834106585333772) (lf 2056427) (lf 2056427)) (lf 3260753)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 8412526040113757855876) (lf 131952939237420) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1026932878448541828) (lf 1135039059573309492) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8855504637150434525356) (lf 8117360102938608271372) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 96217938927759) (lf 116561319952468) (lf 96217938927759) (lf 96217938927759)) (node (lf 11611185293) (lf 7896044216647034552344) (lf 11611185293) (lf 11611185293)) (node (lf 6241820741) (lf 990890333708189708) (lf 6241820741) (lf 6241820741)) (node (lf 16980549861) (lf 720660608143589402) (lf 16980549861) (lf 16980549861))) (node (node (lf 85232590831888008332066826) (lf 1135014319756378152) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1466515) (lf 7896044218846057807900) (lf 1466515) (lf 1466515)) (node (lf 139103053717709) (lf 1112496870838009888) (lf 139103053717709) (lf 139103053717709)) (node (lf 70927023808609) (lf 792723702961012772) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 53328528793625) (lf 1026937276360065108) (lf 53328528793625) (lf 53328528793625)) (node (lf 12550774941) (lf 9297996775047603634216) (lf 12550774941) (lf 12550774941)) (node (lf 134706081079493) (lf 135802840416324) (lf 134706081079493) (lf 134706081079493)) (lf 3211569))) (node (node (node (lf 11074117765) (lf 3244397) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663461) (lf 136349106503752) (lf 26940786663461) (lf 26940786663461)) (node (lf 1486246157188972554) (lf 1144039658134208584) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 140203773485287) (lf 8781713105571002810380) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 221203) (lf 954870333587488792) (lf 221203) (lf 221203)) (node (lf 97318524477583) (lf 6641539521041959993372) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101255893) (lf 1112477078420455438) (lf 15101255893) (lf 15101255893)) (node (lf 1693423836756623476) (lf 792718205402873882) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 6241361947) (lf 1008913530592428078) (lf 6241361947) (lf 6241361947)) (node (lf 1466535) (lf 8265096193911231774748) (lf 1466535) (lf 1466535)) (node (lf 17114521759) (lf 882803944261713956) (lf 17114521759) (lf 17114521759)) (node (lf 3547567) (lf 882802289357127728) (lf 3547567) (lf 3547567))) (node (node (lf 123708011454623) (lf 1135030264486920288) (lf 123708011454623) (lf 123708011454623)) (node (lf 1135012671697289372) (lf 1080966176693501996) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 16712081639) (lf 1062970465587003443) (lf 16712081639) (lf 16712081639)) (lf 3473723))) (node (node (node (lf 10268844165) (lf 3375481) (lf 10268844165) (lf 10268844165)) (node (lf 12416524453) (lf 138554572406908) (lf 12416524453) (lf 12416524453)) (node (lf 14832738445) (lf 9372063005305799114848) (lf 14832738445) (lf 14832738445)) (node (lf 1007667) (lf 8707583856803861233678) (lf 1007667) (lf 1007667))) (node (node (lf 10182981059645553180690) (lf 954870333855924252) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 11215908654132681343016) (lf 9150341751067296202780) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1794139) (lf 98415821193230) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 7231862355198526914592) (lf 16980599003) (lf 16980599003))) (node (node (lf 14832345229) (lf 1116999922052169780) (lf 14832345229) (lf 14832345229)) (node (lf 3825541145) (lf 9150620974244193681436) (lf 3825541145) (lf 3825541145)) (node (lf 15101304993) (lf 1112496871911751728) (lf 15101304993) (lf 15101304993)) (node (lf 3227925) (lf 1062957271447371844) (lf 3227925) (lf 3227925))) (node (node (lf 1335331) (lf 1144052856904466556) (lf 1335331) (lf 1335331)) (node (lf 12819325103) (lf 9150548925446248644652) (lf 12819325103) (lf 12819325103)) (node (lf 8255283307) (lf 7231763265011608305676) (lf 8255283307) (lf 8255283307)) (lf 3227975))) (node (node (node (lf 9887652997285959254020) (lf 3359103) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11879686309) (lf 6862900447727854010392) (lf 11879686309) (lf 11879686309)) (node (lf 184724396580942) (lf 1112477078286237708) (lf 184724396580942) (lf 184724396580942)) (node (lf 9224480056518695862450) (lf 8117450176030667472910) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7895918115861830975622) (lf 1116999920575774750) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132504104607913) (lf 8412499009715336232988) (lf 132504104607913) (lf 132504104607913)) (node (lf 1810525) (lf 990876586591281178) (lf 1810525) (lf 1810525)) (node (lf 139104664527069) (lf 882793496485330976) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 105014166282383) (lf 1035935129564659776) (lf 105014166282383) (lf 105014166282383)) (node (lf 1414197357163462682) (lf 8264952079822667284510) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 64328208785445) (lf 107764152664132) (lf 64328208785445) (lf 64328208785445)) (node (lf 3440927) (lf 1062970466929311836) (lf 3440927) (lf 3440927))) (node (node (lf 55528894341157) (lf 1134992877669023772) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953526449) (lf 8412724199592309817390) (lf 12953526449) (lf 12953526449)) (node (lf 68726792478765) (lf 6493974566855176880140) (lf 68726792478765) (lf 68726792478765)) (lf 3391829))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 155653) (lf 155653)) (node (lf 88255274414894044026257412) (lf 1134993977180651550) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 8412553066105004310580) (lf 1728707) (lf 1728707)) (node (lf 13429788191944845590572) (lf 8781370831999322030092) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 918828891648401540) (lf 107215269134347) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11611185293) (lf 9150296712871999160344) (lf 11611185293) (lf 11611185293)) (node (lf 6107586579) (lf 806241099718197260) (lf 6107586579) (lf 6107586579)) (node (lf 8121131061) (lf 1062927584633421838) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805780631) (lf 878300894658461736) (lf 10805780631) (lf 10805780631)) (node (lf 8855234388183685070992) (lf 6862999529118679597084) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 53332555767837) (lf 1071941381091909658) (lf 53332555767837) (lf 53332555767837)) (node (lf 2089087) (lf 8707854082677108604960) (lf 2089087) (lf 2089087))) (node (node (lf 105014032031887) (lf 116561319460936) (lf 105014032031887) (lf 105014032031887)) (node (lf 16845856923) (lf 1135039058096914462) (lf 16845856923) (lf 16845856923)) (node (lf 15369789637) (lf 1062957271447273523) (lf 15369789637) (lf 15369789637)) (lf 3277089))) (node (node (node (lf 873787397950718084) (lf 3375461) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6912598055) (lf 98965710766132) (lf 6912598055) (lf 6912598055)) (node (lf 6912811015) (lf 9298276008120105762874) (lf 6912811015) (lf 6912811015)) (node (lf 69826438291503) (lf 8117450174931155845132) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 927837191354310790) (lf 136352529252472) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 26941189316623) (lf 9297996766251510611992) (lf 26941189316623) (lf 26941189316623)) (node (lf 14295916741) (lf 1062926485860220940) (lf 14295916741) (lf 14295916741)) (node (lf 16443416757) (lf 6493992588950267789338) (lf 16443416757) (lf 16443416757))) (node (node (lf 120409073901723) (lf 954870334929666092) (lf 120409073901723) (lf 120409073901723)) (node (lf 16443154597) (lf 9150422815860589019164) (lf 16443154597) (lf 16443154597)) (node (lf 9298167940976811344028) (lf 990879886938439712) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70926889394241) (lf 882795695508586532) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 10625612834976808796184) (lf 1144030866671910996) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 16980123829) (lf 1144006672785145896) (lf 16980123829) (lf 16980123829)) (node (lf 1892455) (lf 129749620490291) (lf 1892455) (lf 1892455)) (lf 3506485))) (node (node (node (lf 2617368583) (lf 3211631) (lf 2617368583) (lf 2617368583)) (node (lf 1333096278779019300) (lf 131955623592020) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1695939) (lf 1144052852273938504) (lf 1695939) (lf 1695939)) (node (lf 8855513644349823500462) (lf 6493947546356924235790) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 945853788618670227) (lf 1135014318682636312) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12819226767) (lf 8486213928416270598172) (lf 12819226767) (lf 12819226767)) (node (lf 16711868569) (lf 882803942785318926) (lf 16711868569) (lf 16711868569)) (node (lf 2039993) (lf 882790197950447642) (lf 2039993) (lf 2039993))) (node (node (lf 6241361933) (lf 1135014320159031342) (lf 6241361933) (lf 6241361933)) (node (lf 2023591) (lf 8486466129995403804700) (lf 2023591) (lf 2023591)) (node (lf 1144037465285836958) (lf 135800692539428) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 3260685) (lf 990888681219424304) (lf 3260685) (lf 3260685))) (node (node (lf 123705863938193) (lf 1135032463510175844) (lf 123705863938193) (lf 123705863938193)) (node (lf 4362592303) (lf 9150449846254446313516) (lf 4362592303) (lf 4362592303)) (node (lf 16711983273) (lf 1071977669606621276) (lf 16711983273) (lf 16711983273)) (lf 3408193))) (node (node (node (lf 92368641507460) (lf 3506553) (lf 92368641507460) (lf 92368641507460)) (node (lf 15772016813) (lf 6641530511643681980440) (lf 15772016813) (lf 15772016813)) (node (lf 7449747535) (lf 1144050660901109880) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 738668409583337486) (lf 2007267) (lf 2007267))) (node (node (lf 5838675991) (lf 131954482839580) (lf 5838675991) (lf 5838675991)) (node (lf 132503030849709) (lf 774704902646890524) (lf 132503030849709) (lf 132503030849709)) (node (lf 8255135771) (lf 738675004706947098) (lf 8255135771) (lf 8255135771)) (node (lf 9372081034554964132026) (lf 738678308409212960) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 18144022421519) (lf 954870335869190202) (lf 18144022421519) (lf 18144022421519)) (node (lf 12416622745) (lf 9298275991627431346204) (lf 12416622745) (lf 12416622745)) (node (lf 13060772241828668530722) (lf 990890336124108848) (lf 13060772241828668530722) (lf 13060772241828668530722)) (node (lf 3424537) (lf 990899678751719492) (lf 3424537) (lf 3424537))) (node (node (lf 1859747) (lf 774704907478728732) (lf 1859747) (lf 1859747)) (node (lf 17114325151) (lf 1144046258291195948) (lf 17114325151) (lf 17114325151)) (node (lf 15906726115) (lf 639588121490604044) (lf 15906726115) (lf 15906726115)) (lf 3244363)))) (node (node (node (node (lf 286739) (lf 3490139) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 1134999474738790440) (lf 125906229469349) (lf 125906229469349)) (node (lf 1459221260487163973) (lf 131953475518516) (lf 1459221260487163973) (lf 1459221260487163973)) (node (lf 132507057823917) (lf 738667310071709708) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9961448981879698046982) (lf 107213659177000) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 15906218125) (lf 1080958478769815576) (lf 15906218125) (lf 15906218125)) (node (lf 14430134419) (lf 882782500765073420) (lf 14430134419) (lf 14430134419)) (node (lf 7852564565) (lf 8781641049076476379150) (lf 7852564565) (lf 7852564565))) (node (node (lf 1515673) (lf 954870334661230632) (lf 1515673) (lf 1515673)) (node (lf 434227) (lf 8264952078723155656732) (lf 434227) (lf 434227)) (node (lf 12839366271999406669852) (lf 1112479278651703328) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 140204578824383) (lf 1062937481580478496) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 12819095695) (lf 126456924258376) (lf 12819095695) (lf 12819095695)) (node (lf 12953542837) (lf 1080958479843557416) (lf 12953542837) (lf 12953542837)) (node (lf 125909316706469) (lf 1071964470836232243) (lf 125909316706469) (lf 125909316706469)) (lf 3309861))) (node (node (node (lf 4630618117) (lf 3359079) (lf 4630618117) (lf 4630618117)) (node (lf 11745419427) (lf 1116994971833925690) (lf 11745419427) (lf 11745419427)) (node (lf 1468229559387799558) (lf 1080989267780206656) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 13503584176538181550126) (lf 990868890010124300) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10805715087) (lf 878294296514854936) (lf 10805715087) (lf 10805715087)) (node (lf 61027123585039) (lf 9298113859841822457880) (lf 61027123585039) (lf 61027123585039)) (node (lf 16443416773) (lf 1112519959240359948) (lf 16443416773) (lf 16443416773)) (node (lf 974951) (lf 8707601877799440515098) (lf 974951) (lf 974951))) (node (node (lf 981886983818403986) (lf 131954482970668) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 93696104730989123072213014) (lf 7822284264148849655836) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 17114603739) (lf 1071944679626792992) (lf 17114603739) (lf 17114603739)) (node (lf 14167680482238152835136) (lf 90168544067620) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 10625756967207516225560) (lf 1117010368419266646) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12148121757) (lf 1080987067146305576) (lf 12148121757) (lf 12148121757)) (node (lf 16040911075) (lf 130849266335795) (lf 16040911075) (lf 16040911075)) (lf 3424567))) (node (node (node (lf 1171591) (lf 3359091) (lf 1171591) (lf 1171591)) (node (lf 11342766245) (lf 131955757809750) (lf 11342766245) (lf 11342766245)) (node (lf 1925315) (lf 1135039061720793172) (lf 1925315) (lf 1925315)) (node (lf 16175194349) (lf 8707556835206096961550) (lf 16175194349) (lf 16175194349))) (node (node (lf 3557007385) (lf 878296495806578716) (lf 3557007385) (lf 3557007385)) (node (lf 131404458745999) (lf 6420223628153316507676) (lf 131404458745999) (lf 131404458745999)) (node (lf 16711950489) (lf 98415820800014) (lf 16711950489) (lf 16711950489)) (node (lf 8389615675) (lf 84670985928730) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506840682651) (lf 107214463893556) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362543157) (lf 9150593952646429409308) (lf 4362543157) (lf 4362543157)) (node (lf 70925010313297) (lf 1062947929356861476) (lf 70925010313297) (lf 70925010313297)) (node (lf 3211535) (lf 8707854091473201627184) (lf 3211535) (lf 3211535))) (node (node (lf 123708011454617) (lf 1135033563021803622) (lf 123708011454617) (lf 123708011454617)) (node (lf 4228341791) (lf 131952938647596) (lf 4228341791) (lf 4228341791)) (node (lf 131956832239784) (lf 1071986461069115443) (lf 131956832239784) (lf 131956832239784)) (lf 3195205))) (node (node (node (lf 106507) (lf 3375485) (lf 106507) (lf 106507)) (node (lf 128655344107682) (lf 7895909108658213191704) (lf 128655344107682) (lf 128655344107682)) (node (lf 7449731087) (lf 806222408020246540) (lf 7449731087) (lf 7449731087)) (node (lf 2023635) (lf 738668412804562958) (lf 2023635) (lf 2023635))) (node (node (lf 10268893319) (lf 878294296917508126) (lf 10268893319) (lf 10268893319)) (node (lf 132504104607919) (lf 9150359765465805717532) (lf 132504104607919) (lf 132504104607919)) (node (lf 16846135515) (lf 806241100657721370) (lf 16846135515) (lf 16846135515)) (node (lf 70926889492573) (lf 8707655924293503942688) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10551816850933027094542) (lf 1135014320964337722) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 16711688377) (lf 1080958479172468766) (lf 16711688377) (lf 16711688377)) (node (lf 1876069) (lf 1112518862144634928) (lf 1876069) (lf 1876069)) (node (lf 3195163) (lf 1062970465587003472) (lf 3195163) (lf 3195163))) (node (node (lf 29140078338083) (lf 864776900026302492) (lf 29140078338083) (lf 29140078338083)) (node (lf 70922862534705) (lf 6862999539014284247086) (lf 70922862534705) (lf 70922862534705)) (node (lf 16846282987) (lf 7231817308207136849932) (lf 16846282987) (lf 16846282987)) (lf 3178833)))) (node (node (node (node (lf 1335429) (lf 3277149) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 963864887921655852) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377247941) (lf 9150611980239078457396) (lf 125908377247941) (lf 125908377247941)) (node (lf 139104127590573) (lf 738667313292935180) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 81605370723245044522893318) (lf 107214867136570) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11879686285) (lf 9297969744653746339864) (lf 11879686285) (lf 11879686285)) (node (lf 6241820755) (lf 76973800554508) (lf 6241820755) (lf 6241820755)) (node (lf 16712114405) (lf 6051252716781923729434) (lf 16712114405) (lf 16712114405))) (node (node (lf 32437673615379) (lf 1035935127954047016) (lf 32437673615379) (lf 32437673615379)) (node (lf 1482931) (lf 9297969746852769595420) (lf 1482931) (lf 1482931)) (node (lf 139103322218709) (lf 882793492458659872) (lf 139103322218709) (lf 139103322218709)) (node (lf 70927023841401) (lf 8117360116132747804708) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 35736342749213) (lf 139651063988296) (lf 35736342749213) (lf 35736342749213)) (node (lf 12550840493) (lf 810740296735686696) (lf 12550840493) (lf 12550840493)) (node (lf 16443547845) (lf 107760730013747) (lf 16443547845) (lf 16443547845)) (lf 3408175))) (node (node (node (lf 1155205) (lf 3359083) (lf 1155205) (lf 1155205)) (node (lf 15503515783) (lf 123154966773832) (lf 15503515783) (lf 15503515783)) (node (lf 876623) (lf 1144030862041055304) (lf 876623) (lf 876623)) (node (lf 132507192058031) (lf 8707854071681992327180) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11879587985) (lf 878304192119652376) (lf 11879587985) (lf 11879587985)) (node (lf 12819243183) (lf 1135039057694261272) (lf 12819243183) (lf 12819243183)) (node (lf 1761491) (lf 806229005224329230) (lf 1761491) (lf 1761491)) (node (lf 2023655) (lf 8117360110635189665818) (lf 2023655) (lf 2023655))) (node (node (lf 18143888236557) (lf 878307492130979886) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515671) (lf 131951864905756) (lf 1515671) (lf 1515671)) (node (lf 17114554583) (lf 135800424497184) (lf 17114554583) (lf 17114554583)) (node (lf 3252619) (lf 8781713118765142343716) (lf 3252619) (lf 3252619))) (node (node (lf 106113677910169) (lf 1035951072684589152) (lf 106113677910169) (lf 106113677910169)) (node (lf 864793395117523100) (lf 9372080988917983051816) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 16175128805) (lf 12013535312) (lf 16175128805) (lf 16175128805)) (lf 3359035))) (node (node (node (lf 11208351879) (lf 3506547) (lf 11208351879) (lf 11208351879)) (node (lf 101716705222821) (lf 1117018061578109028) (lf 101716705222821) (lf 101716705222821)) (node (lf 15906480325) (lf 1117024664016584800) (lf 15906480325) (lf 15906480325)) (node (lf 132507124990128) (lf 7231844330904412749838) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 5704687645) (lf 878304192388087836) (lf 5704687645) (lf 5704687645)) (node (lf 35737416622125) (lf 8264898035527627112476) (lf 35737416622125) (lf 35737416622125)) (node (lf 136353804877976) (lf 990890333842407438) (lf 136353804877976) (lf 136353804877976)) (node (lf 8255135803) (lf 8781713113267584204826) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805813389) (lf 1026927929504596020) (lf 10805813389) (lf 10805813389)) (node (lf 4362543145) (lf 9150611967044938924060) (lf 4362543145) (lf 4362543145)) (node (lf 1585337444088905808) (lf 882802288551682096) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 3326223) (lf 1062946277673500720) (lf 3326223) (lf 3326223))) (node (node (lf 8265006124671624773784) (lf 139654084452478) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12953575599) (lf 9150539918246993887276) (lf 12953575599) (lf 12953575599)) (node (lf 1925227) (lf 5903597691702104670220) (lf 1925227) (lf 1925227)) (lf 3342661))) (node (node (node (lf 1206980094170578948) (lf 3473789) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 59926672416805) (lf 9150287705672744402968) (lf 59926672416805) (lf 59926672416805)) (node (lf 1513262256791076936) (lf 806229005090111500) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1859795) (lf 8707655914397899292686) (lf 1859795) (lf 1859795))) (node (node (lf 10671546503) (lf 1008913529518686238) (lf 10671546503) (lf 10671546503)) (node (lf 132504104607917) (lf 6862972507520915324956) (lf 132504104607917) (lf 132504104607917)) (node (lf 1794203) (lf 84667764465690) (lf 1794203) (lf 1794203)) (node (lf 139105067180253) (lf 8117450185926272122912) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10805829787) (lf 963877535526600768) (lf 10805829787) (lf 10805829787)) (node (lf 1531963) (lf 6862999530218191224862) (lf 1531963) (lf 1531963)) (node (lf 64328745918533) (lf 98418102894640) (lf 64328745918533) (lf 64328745918533)) (node (lf 3490077) (lf 129750962896976) (lf 3490077) (lf 3490077))) (node (node (lf 55528357437477) (lf 1026906486611935260) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575601) (lf 1135002771931070510) (lf 12953575601) (lf 12953575601)) (node (lf 1941613) (lf 8781343810401557757964) (lf 1941613) (lf 1941613)) (lf 3293521)))) (node (node (node (node (lf 1597575) (lf 3440993) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 1116987275252531244) (lf 1368103) (lf 1368103)) (node (lf 1026937276495052932) (lf 9298276004821570879540) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9298240007368015970476) (lf 8707655913298387664908) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 783713206245908614) (lf 123158389719136) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 15906218149) (lf 8264979098121896673304) (lf 15906218149) (lf 15906218149)) (node (lf 7852499029) (lf 990868891822161932) (lf 7852499029) (lf 7852499029)) (node (lf 16980549845) (lf 8117288053041151606810) (lf 16980549845) (lf 16980549845))) (node (node (lf 85232590957989897477251082) (lf 1144021519011135528) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1482805) (lf 8264979100320919928860) (lf 1482805) (lf 1482805)) (node (lf 121510330736797) (lf 98417028759584) (lf 121510330736797) (lf 121510330736797)) (node (lf 70927023808577) (lf 882795692287361060) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 53330676293663) (lf 1035944475614822484) (lf 53330676293663) (lf 53330676293663)) (node (lf 16980074669) (lf 8265006128515753967656) (lf 16980074669) (lf 16980074669)) (node (lf 134706081079461) (lf 120952453726259) (lf 134706081079461) (lf 134706081079461)) (lf 3309873))) (node (node (node (lf 13221601413) (lf 3260781) (lf 13221601413) (lf 13221601413)) (node (lf 31339370061861) (lf 138548129792072) (lf 31339370061861) (lf 31339370061861)) (node (lf 1695949) (lf 1144040757645852744) (lf 1695949) (lf 1695949)) (node (lf 140203773485231) (lf 1062926486464200716) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 679955) (lf 1008913529116033048) (lf 679955) (lf 679955)) (node (lf 131404458762415) (lf 6862900449926877265948) (lf 131404458762415) (lf 131404458762415)) (node (lf 16711868629) (lf 806234502782550030) (lf 16711868629) (lf 16711868629)) (node (lf 13872528070710259515448) (lf 882790194729222170) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 51129237069837) (lf 1026927929101942830) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564839) (lf 8412670146501176623132) (lf 1564839) (lf 1564839)) (node (lf 17114456223) (lf 1112496871106445348) (lf 17114456223) (lf 17114456223)) (node (lf 3383707) (lf 8117450194722365145136) (lf 3383707) (lf 3383707))) (node (node (lf 88521223381137) (lf 1144037463741677664) (lf 88521223381137) (lf 88521223381137)) (node (lf 1135009372759752860) (lf 9150422824656682041388) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 16175128745) (lf 1062970470351863900) (lf 16175128745) (lf 16175128745)) (lf 3506491))) (node (node (node (lf 11342585989) (lf 3408249) (lf 11342585989) (lf 11342585989)) (node (lf 1384613) (lf 1135043455203901560) (lf 1384613) (lf 1384613)) (node (lf 15906480269) (lf 9298276031209849946212) (lf 15906480269) (lf 15906480269)) (node (lf 811091) (lf 8781370833098833657870) (lf 811091) (lf 811091))) (node (node (lf 10182981059645553131524) (lf 963877533110681628) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1369121227842879528) (lf 9297915703657241051164) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 6241869907) (lf 720660606197432346) (lf 6241869907) (lf 6241869907)) (node (lf 16980598971) (lf 738678305187987488) (lf 16980598971) (lf 16980598971))) (node (node (lf 990879889489084556) (lf 1135014320561684532) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8120639529) (lf 9298194926834138529820) (lf 8120639529) (lf 8120639529)) (node (lf 1843361) (lf 96762392371248) (lf 1843361) (lf 1843361)) (node (lf 3277077) (lf 1071964470836330564) (lf 3277077) (lf 3277077))) (node (node (lf 11208532131) (lf 1026904287588679704) (lf 11208532131) (lf 11208532131)) (node (lf 12819325087) (lf 1080987067414741036) (lf 12819325087) (lf 12819325087)) (node (lf 7449960547) (lf 639588118269378572) (lf 7449960547) (lf 7449960547)) (lf 3375433))) (node (node (node (lf 95118293082253) (lf 3383707) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450157) (lf 711652308840333336) (lf 1450157) (lf 1450157)) (node (lf 184724396580936) (lf 738667308125552652) (lf 184724396580936) (lf 184724396580936)) (node (lf 2007157) (lf 8707745986390446866446) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 1135014319085289502) (lf 1253401) (lf 1253401)) (node (lf 132503030800529) (lf 8486285986010308657180) (lf 132503030800529) (lf 132503030800529)) (node (lf 68725987057755) (lf 990890334647713818) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980549869) (lf 990879885126402080) (lf 16980549869) (lf 16980549869))) (node (node (lf 10805829775) (lf 131954483134528) (lf 10805829775) (lf 10805829775)) (node (lf 1564859) (lf 8486313008707584557086) (lf 1564859) (lf 1564859)) (node (lf 13134604257418382426180) (lf 107760126132292) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3490079) (lf 1071977666184069212) (lf 3490079) (lf 3490079))) (node (node (lf 55528894275589) (lf 774706006990356510) (lf 55528894275589) (lf 55528894275589)) (node (lf 12953526433) (lf 9298167915131978907694) (lf 12953526433) (lf 12953526433)) (node (lf 68726792429613) (lf 7231844329804901122060) (lf 68726792429613) (lf 68726792429613)) (lf 3490133))))) (node (node (node (node (node (lf 286725) (lf 3473751) (lf 286725) (lf 286725)) (node (lf 88255274414894044227608580) (lf 774711504548495400) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1859779) (lf 8486340042399976734772) (lf 1859779) (lf 1859779)) (node (lf 1639378441399468076) (lf 720652914783420428) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 918828892453732493) (lf 107212585435160) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 15906218149) (lf 9297870665461944008728) (lf 15906218149) (lf 15906218149)) (node (lf 14430150867) (lf 1112485874379390988) (lf 14430150867) (lf 14430150867)) (node (lf 8389566565) (lf 1071934784022380558) (lf 8389566565) (lf 8389566565))) (node (node (lf 1253527) (lf 878304193193394216) (lf 1253527) (lf 1253527)) (node (lf 8855301943827497320592) (lf 810733699665920028) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 68725987057693) (lf 1071955127940530202) (lf 68725987057693) (lf 68725987057693)) (node (lf 70927023825007) (lf 8781641058972081029152) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 10671579279) (lf 117660831105096) (lf 10671579279) (lf 10671579279)) (node (lf 12819325083) (lf 9298275992726942973982) (lf 12819325083) (lf 12819325083)) (node (lf 15369789605) (lf 1062957276212330564) (lf 15369789605) (lf 15369789605)) (lf 3326241))) (node (node (node (lf 1089541) (lf 3391845) (lf 1089541) (lf 1089541)) (node (lf 6912532487) (lf 131953476108340) (lf 6912532487) (lf 6912532487)) (node (lf 1468229559387799624) (lf 131954280824896) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 13503584176538450182222) (lf 8707745985290935238668) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 9731956877) (lf 138551552508028) (lf 9731956877) (lf 9731956877)) (node (lf 34637904994319) (lf 1080969473886257176) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510330785989) (lf 1112518859728715788) (lf 121510330785989) (lf 121510330785989)) (node (lf 9298276040562678857908) (lf 7231862351899992031258) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 837756402579759250) (lf 1008913530458210348) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1098979476296319140) (lf 9297996768450533867548) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9298167940976811278492) (lf 1112510064977739808) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70926620958785) (lf 990882084149657636) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 10625756950164884652056) (lf 1008923977362178134) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953428125) (lf 8265096200508301541416) (lf 12953428125) (lf 12953428125)) (node (lf 7449927779) (lf 129754385449040) (lf 7449927779) (lf 7449927779)) (lf 3522869))) (node (node (node (lf 122887) (lf 3285391) (lf 122887) (lf 122887)) (node (lf 1333096279248805926) (lf 1117009265485086804) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 1794255) (lf 8412724220483030745172) (lf 1794255) (lf 1794255)) (node (lf 9372026984762365821102) (lf 7231817309306648477710) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 3556974611) (lf 1144021517937393688) (lf 3556974611) (lf 3556974611)) (node (lf 16040583343) (lf 1080950782456741916) (lf 16040583343) (lf 16040583343)) (node (lf 16711950549) (lf 882783600276701198) (lf 16711950549) (lf 16711950549)) (node (lf 2056315) (lf 990876586591518746) (lf 2056315) (lf 2056315))) (node (node (lf 10478164982626875817996) (lf 1144021519413788718) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 2023575) (lf 8412724189696705167388) (lf 2023575) (lf 2023575)) (node (lf 1144037465017401502) (lf 990882084149420068) (lf 1144037465017401502) (lf 1144037465017401502)) (node (lf 3293453) (lf 1062946276331094064) (lf 3293453) (lf 3293453))) (node (node (lf 123708011454621) (lf 1144039662764933220) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362592287) (lf 9298023798844391161900) (lf 4362592287) (lf 4362592287)) (node (lf 16712081577) (lf 1112519964609069148) (lf 16712081577) (lf 16712081577)) (lf 3522881))) (node (node (node (lf 92369178378372) (lf 3539321) (lf 92369178378372) (lf 92369178378372)) (node (lf 102266259734690) (lf 6862891440528599253016) (lf 102266259734690) (lf 102266259734690)) (node (lf 5436465167) (lf 1144052859924365436) (lf 5436465167) (lf 5436465167)) (node (lf 2007219) (lf 8117306060842591354894) (lf 2007219) (lf 2007219))) (node (node (lf 5838725143) (lf 1116999920441557020) (lf 5838725143) (lf 5838725143)) (node (lf 106114751783081) (lf 7822194192156302082076) (lf 106114751783081) (lf 106114751783081)) (node (lf 12765696388745191374874) (lf 806234503587856410) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2072701) (lf 7231916398394055458848) (lf 2072701) (lf 2072701))) (node (node (lf 34636696870927) (lf 1008913531397734458) (lf 34636696870927) (lf 34636696870927)) (node (lf 16711622837) (lf 9372062967922403770396) (lf 16711622837) (lf 16711622837)) (node (lf 15504023779) (lf 990888683031461936) (lf 15504023779) (lf 15504023779)) (node (lf 3490073) (lf 8781713136357328388164) (lf 3490073) (lf 3490073))) (node (node (lf 1351717) (lf 783712106733486108) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 9298276000423524368428) (lf 1581121) (lf 1581121)) (node (lf 16846266603) (lf 5903651734897633214476) (lf 16846266603) (lf 16846266603)) (lf 3260747)))) (node (node (node (node (lf 9518673074317735018500) (lf 3178845) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 125906229436549) (lf 837764098355052588) (lf 125906229436549) (lf 125906229436549)) (node (lf 1459212463588810756) (lf 1144013269854912564) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 139104396091597) (lf 8117306059743079727116) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9961593097067773902854) (lf 107213927612460) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11879686309) (lf 6862972505321892069400) (lf 11879686309) (lf 11879686309)) (node (lf 8043744303020015894674) (lf 1112496869495832588) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852564533) (lf 990869991937769486) (lf 7852564533) (lf 7852564533))) (node (node (lf 1269787) (lf 963877533915988008) (lf 1269787) (lf 1269787)) (node (lf 483379) (lf 8412526031313100505116) (lf 483379) (lf 483379)) (node (lf 12839492374438441861148) (lf 792721498770374688) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17114816703) (lf 1071944680835235872) (lf 17114816703) (lf 17114816703))) (node (node (lf 7010483411371519295630) (lf 16107724872) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953542829) (lf 9297933724652820332584) (lf 12953542829) (lf 12953542829)) (node (lf 16443613413) (lf 1071964475467087940) (lf 16443613413) (lf 16443613413)) (lf 3375401))) (node (node (node (lf 303109) (lf 3408231) (lf 303109) (lf 303109)) (node (lf 15503515811) (lf 1135009370343440442) (lf 15503515811) (lf 15503515811)) (node (lf 5436416069) (lf 1080990367291850816) (lf 5436416069) (lf 5436416069)) (node (lf 140203907735787) (lf 1062926485121794060) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11879456911) (lf 878296495538143256) (lf 11879456911) (lf 11879456911)) (node (lf 11142112670088899641358) (lf 8265105198911463276568) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1098999269653364932) (lf 98415686975500) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 974935) (lf 8781388854094412939290) (lf 974935) (lf 974935))) (node (node (lf 981886983952621714) (lf 1116999921515298860) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515699) (lf 8412580074508629049372) (lf 1515699) (lf 1515699)) (node (lf 17114603735) (lf 1071955128343183392) (lf 17114603735) (lf 17114603735)) (node (lf 3162371) (lf 8707854084876131860516) (lf 3162371) (lf 3162371))) (node (node (lf 10625756967207516209176) (lf 1135024766928781398) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 16980025517) (lf 9298167911833444024360) (lf 16980025517) (lf 16980025517)) (node (lf 15504007335) (lf 130853897093200) (lf 15504007335) (lf 15504007335)) (lf 3473719))) (node (node (node (lf 1237127) (lf 3391859) (lf 1237127) (lf 1237127)) (node (lf 11879653543) (lf 1026943870007279712) (lf 11879653543) (lf 11879653543)) (node (lf 1925339) (lf 9298276022413756923988) (lf 1925339) (lf 1925339)) (node (lf 132507192107185) (lf 693632416530776078) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5704491033) (lf 783712100156669963) (lf 5704491033) (lf 5704491033)) (node (lf 8781505959783715618958) (lf 6641584557038233780252) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 136354475983060) (lf 78073312182286) (lf 136354475983060) (lf 136354475983060)) (node (lf 8523833451) (lf 8707854079378573721626) (lf 8523833451) (lf 8523833451))) (node (node (lf 10537361549) (lf 954870335466537012) (lf 10537361549) (lf 10537361549)) (node (lf 3825639465) (lf 9298167905236374257692) (lf 3825639465) (lf 3825639465)) (node (lf 53332555735073) (lf 1071946878650048548) (lf 53332555735073) (lf 53332555735073)) (node (lf 3244303) (lf 8781641067768174051376) (lf 3244303) (lf 3244303))) (node (node (lf 123708011454609) (lf 1144040762276560998) (lf 123708011454609) (lf 123708011454609)) (node (lf 8523341883) (lf 1144008871808401452) (lf 8523341883) (lf 8523341883)) (node (lf 136354878750888) (lf 1071986465699643500) (lf 136354878750888) (lf 136354878750888)) (lf 3227973))) (node (node (node (lf 122891) (lf 3391869) (lf 122891) (lf 122891)) (node (lf 128655344124066) (lf 8264843990133075312664) (lf 128655344124066) (lf 128655344124066)) (node (lf 1958095) (lf 639588120886624268) (lf 1958095) (lf 1958095)) (node (lf 2056419) (lf 7231916388498450808846) (lf 2056419) (lf 2056419))) (node (node (lf 14429659287) (lf 878304192522305566) (lf 14429659287) (lf 14429659287)) (node (lf 132503030849681) (lf 9297933718055750565916) (lf 132503030849681) (lf 132503030849681)) (node (lf 14832853147) (lf 1112485875318915098) (lf 14832853147) (lf 14832853147)) (node (lf 14020102025499227619436) (lf 8781442900588476366880) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 88521357615255) (lf 1144021520219095098) (lf 88521357615255) (lf 88521357615255)) (node (lf 12416524441) (lf 9150359766565317345310) (lf 12416524441) (lf 12416524441)) (node (lf 59930162520133) (lf 1071953475719815216) (lf 59930162520133) (lf 59930162520133)) (node (lf 3244315) (lf 1071977664975962192) (lf 3244315) (lf 3244315))) (node (node (lf 55528357404707) (lf 85771571232796) (lf 55528357404707) (lf 55528357404707)) (node (lf 70922862469153) (lf 9150395804158429397038) (lf 70922862469153) (lf 70922862469153)) (node (lf 1958123) (lf 693631313797922828) (lf 1958123) (lf 1958123)) (lf 3211601)))) (node (node (node (node (lf 1597573) (lf 3293533) (lf 1597573) (lf 1597573)) (node (lf 8412526037914533249156) (lf 1008900884195442732) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026937276964839618) (lf 9298185932829023305780) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9298240007368016167116) (lf 7231916387398939181068) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 87420906365063) (lf 107215269789760) (lf 87420906365063) (lf 87420906365063)) (node (lf 15906250925) (lf 837753098406936600) (lf 15906250925) (lf 15906250925)) (node (lf 5704933445) (lf 135799081926668) (lf 5704933445) (lf 5704933445)) (node (lf 16712114389) (lf 6493974574551758274586) (lf 16712114389) (lf 16712114389))) (node (node (lf 50031738740763) (lf 131954482937896) (lf 50031738740763) (lf 50031738740763)) (node (lf 1532083) (lf 837755297430192156) (lf 1532083) (lf 1532083)) (node (lf 123709890928797) (lf 882803943993278496) (lf 123709890928797) (lf 123709890928797)) (node (lf 70927023841377) (lf 8707655926492527198244) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 53328528793629) (lf 963886881576763476) (lf 53328528793629) (lf 53328528793629)) (node (lf 12550840477) (lf 837761894499958824) (lf 12550840477) (lf 12550840477)) (node (lf 16443547813) (lf 107764153057348) (lf 16443547813) (lf 16443547813)) (lf 3457327))) (node (node (node (lf 1351813) (lf 3178861) (lf 1351813) (lf 1351813)) (node (lf 8486285992611741450374) (lf 125353990062152) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 647179) (lf 1144031961552699464) (lf 647179) (lf 647179)) (node (lf 140203907735759) (lf 8781641047976964751372) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 792721505079378060) (lf 878307490654584856) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 11879702671) (lf 9298275989428408090648) (lf 11879702671) (lf 11879702671)) (node (lf 1761431) (lf 720654009127665678) (lf 1761431) (lf 1761431)) (node (lf 2023639) (lf 8707655920994969059354) (lf 2023639) (lf 2023639))) (node (node (lf 51129505521691) (lf 107214061240366) (lf 51129505521691) (lf 51129505521691)) (node (lf 2023609) (lf 1116978477548503068) (lf 2023609) (lf 2023609)) (node (lf 17114554527) (lf 806241101328810020) (lf 17114554527) (lf 17114554527)) (node (lf 3326211) (lf 1062939680603734052) (lf 3326211) (lf 3326211))) (node (node (lf 106113677910161) (lf 131956429316192) (lf 106113677910161) (lf 106113677910161)) (node (lf 1135012671697354924) (lf 1080962878158569516) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 16711999717) (lf 8590909520) (lf 16711999717) (lf 16711999717)) (lf 3391803))) (node (node (node (lf 10268844167) (lf 3539315) (lf 10268844167) (lf 10268844167)) (node (lf 11879653541) (lf 1135032460087623780) (lf 11879653541) (lf 11879653541)) (node (lf 13758931085) (lf 1135039062526099552) (lf 13758931085) (lf 13758931085)) (node (lf 1007715) (lf 720654011073822734) (lf 1007715) (lf 1007715))) (node (node (lf 10182836931263069306884) (lf 878307490923020316) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 35737416622121) (lf 8412471988117571960860) (lf 35737416622121) (lf 35737416622121)) (node (lf 136354475983000) (lf 1112510063769780238) (lf 136354475983000) (lf 136354475983000)) (node (lf 17114833147) (lf 1071941382300352538) (lf 17114833147) (lf 17114833147))) (node (node (lf 121506840682637) (lf 1035935128759353396) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362543129) (lf 9298185919634883772444) (lf 4362543129) (lf 4362543129)) (node (lf 1585337444088905760) (lf 882803945067020336) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 3178773) (lf 1071953476928258096) (lf 3178773) (lf 3178773))) (node (node (lf 8265006124671624741008) (lf 1135043458626453624) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12953575583) (lf 9298113870836938735660) (lf 12953575583) (lf 12953575583)) (node (lf 7449976939) (lf 6051171644292049518604) (lf 7449976939) (lf 7449976939)) (lf 3162439))) (node (node (node (lf 1206988890263601156) (lf 3506557) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 59926672416781) (lf 9297861658262689251352) (lf 59926672416781) (lf 59926672416781)) (node (lf 1513262256791076936) (lf 1112473779751305228) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1859763) (lf 792711608333107214) (lf 1859763) (lf 1859763))) (node (node (lf 14429708439) (lf 1026927928028200990) (lf 14429708439) (lf 14429708439)) (node (lf 132503030833297) (lf 7822203199355556839452) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569883) (lf 98416626106394) (lf 14698569883) (lf 14698569883)) (node (lf 16980599021) (lf 8707745996286051516448) (lf 16980599021) (lf 16980599021))) (node (node (lf 88521357582479) (lf 1008913531800387648) (lf 88521357582479) (lf 88521357582479)) (node (lf 1414197357364863026) (lf 810734799177547806) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 64328745918501) (lf 135801498239024) (lf 64328745918501) (lf 64328745918501)) (node (lf 3359007) (lf 130850474541136) (lf 3359007) (lf 3359007))) (node (node (lf 55528894308389) (lf 131951865495580) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575585) (lf 1144009971320029230) (lf 12953575585) (lf 12953575585)) (node (lf 68726792478821) (lf 693631317019148300) (lf 68726792478821) (lf 68726792478821)) (lf 3342673)))) (node (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (node (lf 3154452519) (lf 1135001673762045996) (lf 3154452519) (lf 3154452519)) (node (lf 8412670172895966150788) (lf 1144016568389795898) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9298226494919463764140) (lf 8781442889593360089100) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 927828394321764486) (lf 125357412974692) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 130303739076749) (lf 8412553050711841521688) (lf 130303739076749) (lf 130303739076749)) (node (lf 7852433477) (lf 1112510063635562508) (lf 7852433477) (lf 7852433477)) (node (lf 16980549813) (lf 8707583863400931000346) (lf 16980549813) (lf 16980549813))) (node (node (lf 85232590957988797898440714) (lf 878300894926897196) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 3825639461) (lf 8412553052910864777244) (lf 3825639461) (lf 3825639461)) (node (lf 139103053717661) (lf 135800424103968) (lf 139103053717661) (lf 139103053717661)) (node (lf 70927023611969) (lf 8117450188125295378468) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 53328528777241) (lf 131955624009812) (lf 53328528777241) (lf 53328528777241)) (node (lf 16980074653) (lf 9150449844055423057960) (lf 16980074653) (lf 16980074653)) (node (lf 130307497435301) (lf 120958292295760) (lf 130307497435301) (lf 130307497435301)) (lf 3326257))) (node (node (node (lf 13221798021) (lf 3309933) (lf 13221798021) (lf 13221798021)) (node (lf 10920724719606218145828) (lf 139647641436232) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1679555) (lf 138554572243016) (lf 1679555) (lf 1679555)) (node (lf 140203773452463) (lf 1071933685718958092) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10403111059) (lf 1026927927625547800) (lf 10403111059) (lf 10403111059)) (node (lf 131403519221903) (lf 7822131141761518780444) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430150809) (lf 806241099852414990) (lf 14430150809) (lf 14430150809)) (node (lf 1693419988264583224) (lf 8117450182627737239578) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 2214830093) (lf 1035935128356700206) (lf 2214830093) (lf 2214830093)) (node (lf 1564823) (lf 9150539909450900865052) (lf 1564823) (lf 1564823)) (node (lf 1144037465285902542) (lf 90165322604580) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 3178765) (lf 8707746005082144538672) (lf 3178765) (lf 3178765))) (node (node (lf 106113677893785) (lf 1035953271707844708) (lf 106113677893785) (lf 106113677893785)) (node (lf 1135012671294636188) (lf 9297996777246626889772) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 16711999657) (lf 1062970466325332060) (lf 16711999657) (lf 16711999657)) (lf 3522875))) (node (node (node (lf 11342651537) (lf 3424633) (lf 11342651537) (lf 11342651537)) (node (lf 12416589993) (lf 5829873772398985314328) (lf 12416589993) (lf 12416589993)) (node (lf 1062970472097415308) (lf 9372063007504822370404) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 111830139851395718072385586) (lf 720654014295048206) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10182981059645553180676) (lf 1008913529384468508) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1369129474381430828) (lf 9371702679952213475356) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8255152219) (lf 806232304564568090) (lf 8255152219) (lf 8255152219)) (node (lf 17114816747) (lf 8117306070738196004896) (lf 17114816747) (lf 17114816747))) (node (node (lf 1302559) (lf 1144021519816441908) (lf 1302559) (lf 1302559)) (node (lf 8120639513) (lf 1117024659453181980) (lf 8120639513) (lf 8120639513)) (node (lf 15101304993) (lf 98418102501424) (lf 15101304993) (lf 15101304993)) (node (lf 3326229) (lf 107760730112068) (lf 3326229) (lf 3326229))) (node (node (lf 1351843) (lf 131951597060120) (lf 1351843) (lf 1351843)) (node (lf 17114325179) (lf 9298167914032467279916) (lf 17114325179) (lf 17114325179)) (node (lf 8255299691) (lf 8117206980551277395980) (lf 8255299691) (lf 8255299691)) (lf 3539273))) (node (node (node (lf 112711552868493) (lf 3408255) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686285) (lf 7895918115857467949080) (lf 11879686285) (lf 11879686285)) (node (lf 5839167571) (lf 806234502648332300) (lf 5839167571) (lf 5839167571)) (node (lf 8389599349) (lf 8781532962685419290638) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214797335) (lf 1144021518340046878) (lf 2214797335) (lf 2214797335)) (node (lf 132504104607889) (lf 9150368772665060474908) (lf 132504104607889) (lf 132504104607889)) (node (lf 68725718605909) (lf 1112510064575086618) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980549853) (lf 1062937480238071840) (lf 16980549853) (lf 16980549853))) (node (node (lf 12819112095) (lf 1116999922857476160) (lf 12819112095) (lf 12819112095)) (node (lf 12819325083) (lf 9150395795362336374814) (lf 12819325083) (lf 12819325083)) (node (lf 13134604257418382426148) (lf 135802840023108) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3178785) (lf 1071986462277091436) (lf 3178785) (lf 3178785))) (node (node (lf 88253503491431971867082756) (lf 1008893187614048286) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953460897) (lf 9298185929530488422446) (lf 12953460897) (lf 12953460897)) (node (lf 1639378441399517284) (lf 720652911562194956) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3539285))))) (node (node (node (node (node (lf 90119) (lf 3490135) (lf 90119) (lf 90119)) (node (lf 125906229436579) (lf 92368640999464) (lf 125906229436579) (lf 125906229436579)) (node (lf 1613893) (lf 9150422829054728552500) (lf 1613893) (lf 1613893)) (node (lf 139104396091627) (lf 6493992581253686394892) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 918828892453707908) (lf 107212853870620) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1417357) (lf 6346436649659320827928) (lf 1417357) (lf 1417357)) (node (lf 14698586323) (lf 882782497342382092) (lf 14698586323) (lf 14698586323)) (node (lf 8389566549) (lf 78073916162062) (lf 8389566549) (lf 8389566549))) (node (node (lf 12416458905) (lf 878307491728326696) (lf 12416458905) (lf 12416458905)) (node (lf 8855301943827497287824) (lf 7822230220953321111580) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 68725718556701) (lf 738678303241830432) (lf 68725718556701) (lf 68725718556701)) (node (lf 14093889002893577470014) (lf 990879887542419488) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 12819095707) (lf 123158389325896) (lf 12819095707) (lf 12819095707)) (node (lf 16845889723) (lf 6862963506918730334248) (lf 16845889723) (lf 16845889723)) (node (lf 130307497681093) (lf 1062957272185798724) (lf 130307497681093) (lf 130307497681093)) (lf 3195173))) (node (node (node (lf 106501) (lf 3457381) (lf 106501) (lf 106501)) (node (lf 11745435815) (lf 1008908580776837178) (lf 11745435815) (lf 11745435815)) (node (lf 1468220762757857286) (lf 1080981571198697536) (lf 1468220762757857286) (lf 1468220762757857286)) (node (lf 13503516619794991923246) (lf 8781532961585907662860) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 88520417992845) (lf 139651064135806) (lf 88520417992845) (lf 88520417992845)) (node (lf 61027123601455) (lf 131951596470296) (lf 61027123601455) (lf 61027123601455)) (node (lf 14832804037) (lf 1071933684510515212) (lf 14832804037) (lf 14832804037)) (node (lf 991351) (lf 738675006653104154) (lf 991351) (lf 991351))) (node (node (lf 981871590655615122) (lf 1026927928967725100) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 516153) (lf 9371783744745506291740) (lf 516153) (lf 516153)) (node (lf 9298154428528259072156) (lf 1062947929088426016) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 14167680482238421467232) (lf 1062939679261327396) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 87046201075363972919820312) (lf 1026938375871692886) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 16980123821) (lf 9298113868637915480104) (lf 16980123821) (lf 16980123821)) (node (lf 7449927719) (lf 129750358917200) (lf 7449927719) (lf 7449927719)) (lf 3359031))) (node (node (node (lf 188423) (lf 3309935) (lf 188423) (lf 188423)) (node (lf 1333096279248805924) (lf 1135023663994601556) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 1925327) (lf 9150611997831264501844) (lf 1925327) (lf 1925327)) (node (lf 9372026984762097385646) (lf 693632413309550606) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5704491027) (lf 878288799225069596) (lf 5704491027) (lf 5704491027)) (node (lf 16040452239) (lf 9150296715071022415900) (lf 16040452239) (lf 16040452239)) (node (lf 15101239449) (lf 1112496869630050318) (lf 15101239449) (lf 15101239449)) (node (lf 8523849851) (lf 1062934181703188506) (lf 8523849851) (lf 8523849851))) (node (node (lf 88521223397517) (lf 878304193998700596) (lf 88521223397517) (lf 88521223397517)) (node (lf 9076653869361316282518) (lf 8486511165991677591580) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1144034166482518174) (lf 990890335318802468) (lf 1144034166482518174) (lf 1144034166482518174)) (node (lf 3326221) (lf 1071953475720052784) (lf 3326221) (lf 3326221))) (node (node (lf 106113677861009) (lf 131956831969382) (lf 106113677861009) (lf 106113677861009)) (node (lf 8523358271) (lf 9371810775139363586092) (lf 8523358271) (lf 8523358271)) (node (lf 136355549855972) (lf 120954869743667) (lf 136355549855972) (lf 136355549855972)) (lf 3547567))) (node (node (node (lf 92369178460294) (lf 3187075) (lf 92369178460294) (lf 92369178460294)) (node (lf 128654538801314) (lf 702645109585575960) (lf 128654538801314) (lf 128654538801314)) (node (lf 909391) (lf 9372081032898448162936) (lf 909391) (lf 909391)) (node (lf 2056439) (lf 8707601871202370748430) (lf 2056439) (lf 2056439))) (node (node (lf 10268893331) (lf 1135014318951071772) (lf 10268893331) (lf 10268893331)) (node (lf 132503030849705) (lf 8264916049926136627228) (lf 132503030849705) (lf 132503030849705)) (node (lf 1810651) (lf 1112479278249050138) (lf 1810651) (lf 1810651)) (node (lf 70926889607277) (lf 792721500716531744) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 10551816850933027127318) (lf 131954483085370) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 12953526441) (lf 9372080982320913285148) (lf 12953526441) (lf 12953526441)) (node (lf 15772459235) (lf 1112510066051481648) (lf 15772459235) (lf 15772459235)) (node (lf 3522841) (lf 1062957272789778500) (lf 3522841) (lf 3522841))) (node (node (lf 29139809902627) (lf 810733704497758236) (lf 29139809902627) (lf 29139809902627)) (node (lf 35738356162593) (lf 9372062976718496792620) (lf 35738356162593) (lf 35738356162593)) (node (lf 1941739) (lf 6051225687487578062860) (lf 1941739) (lf 1941739)) (lf 3293515)))) (node (node (node (node (lf 1106053) (lf 3195229) (lf 1106053) (lf 1106053)) (node (lf 6641602578041397330052) (lf 94567664255020) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1459221259681832964) (lf 1080987067951611956) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 139104396091565) (lf 8707601870102859120652) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9961593105863866925062) (lf 107214061830190) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 97318390243469) (lf 6862999526919656341528) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 76971183071244) (lf 1744981) (lf 1744981)) (node (lf 7852433461) (lf 1062927585975828494) (lf 7852433461) (lf 7852433461))) (node (node (lf 32437673631771) (lf 1008913530189774888) (lf 32437673631771) (lf 32437673631771)) (node (lf 417827) (lf 8486313007608072929308) (lf 417827) (lf 417827)) (node (lf 12839492372788973043740) (lf 806241101060374560) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17114718399) (lf 7231916400593078714404) (lf 17114718399) (lf 17114718399))) (node (node (lf 1318945) (lf 136352529055816) (lf 1318945) (lf 1318945)) (node (lf 12953542813) (lf 9371720700947792756776) (lf 12953542813) (lf 12953542813)) (node (lf 15906676933) (lf 1071964471440556100) (lf 15906676933) (lf 15906676933)) (lf 3408169))) (node (node (node (lf 565253) (lf 3457383) (lf 565253) (lf 565253)) (node (lf 11745419399) (lf 105562780532800) (lf 11745419399) (lf 11745419399)) (node (lf 180325276262468) (lf 1117024661869101120) (lf 180325276262468) (lf 180325276262468)) (node (lf 140203907735783) (lf 1071933684510752780) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10805715085) (lf 878297595049787416) (lf 10805715085) (lf 10805715085)) (node (lf 11142328850567662002214) (lf 9298122867041077215256) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1761367) (lf 135799082319884) (lf 1761367) (lf 1761367)) (node (lf 2040055) (lf 7231916395095520575514) (lf 2040055) (lf 2040055))) (node (node (lf 1286173) (lf 1135014320024813612) (lf 1286173) (lf 1286173)) (node (lf 1564857) (lf 1080969474154692636) (lf 1564857) (lf 1564857)) (node (lf 17114603727) (lf 1112519960582537248) (lf 17114603727) (lf 17114603727)) (node (lf 3195139) (lf 8781641061171104284708) (lf 3195139) (lf 3195139))) (node (node (lf 88521357631641) (lf 1144031966183538774) (lf 88521357631641) (lf 88521357631641)) (node (lf 16980025501) (lf 9298185926231953539112) (lf 16980025501) (lf 16980025501)) (node (lf 16040911015) (lf 135805658841168) (lf 16040911015) (lf 16040911015)) (lf 3506487))) (node (node (node (lf 1368199) (lf 3424627) (lf 1368199) (lf 1368199)) (node (lf 11879653543) (lf 1035951069262037088) (lf 11879653543) (lf 11879653543)) (node (lf 1053962173398220994) (lf 9150612004428334268512) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 16175194289) (lf 6051252710184853962766) (lf 16175194289) (lf 16175194289))) (node (node (lf 3556974597) (lf 878297595318222876) (lf 3556974597) (lf 3556974597)) (node (lf 1450033) (lf 6862945485923151052828) (lf 1450033) (lf 1450033)) (node (lf 123159665344664) (lf 135799216144398) (lf 123159665344664) (lf 123159665344664)) (node (lf 8523833435) (lf 8781641055673546145818) (lf 8523833435) (lf 8523833435))) (node (node (lf 121506572230797) (lf 963877534721294388) (lf 121506572230797) (lf 121506572230797)) (node (lf 3825639449) (lf 9371954881531346681884) (lf 3825639449) (lf 3825639449)) (node (lf 70925010313249) (lf 1112519960850972708) (lf 70925010313249) (lf 70925010313249)) (node (lf 3260687) (lf 990888683635441712) (lf 3260687) (lf 3260687))) (node (node (lf 7084274890716363292816) (lf 136355549569144) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 4228243487) (lf 7896161321232462676012) (lf 4228243487) (lf 4228243487)) (node (lf 136355549855912) (lf 130850474541107) (lf 136355549855912) (lf 136355549855912)) (lf 3260741))) (node (node (node (lf 221195) (lf 3416479) (lf 221195) (lf 221195)) (node (lf 1417261) (lf 8486204919017992585240) (lf 1417261) (lf 1417261)) (node (lf 1695887) (lf 1112467182681440268) (lf 1695887) (lf 1695887)) (node (lf 2056403) (lf 792711605111881742) (lf 2056403) (lf 2056403))) (node (node (lf 10671546515) (lf 878307491057238046) (lf 10671546515) (lf 10671546515)) (node (lf 132503030833321) (lf 9371720694350722990108) (lf 132503030833321) (lf 132503030833321)) (node (lf 1794259) (lf 882803943590625306) (lf 1794259) (lf 1794259)) (node (lf 14020102025499227619420) (lf 792721503937757216) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 88521357615247) (lf 107215269199936) (lf 88521357615247) (lf 88521357615247)) (node (lf 16711622809) (lf 9297933719155262193694) (lf 16711622809) (lf 16711622809)) (node (lf 59930162520101) (lf 1071955129416925232) (lf 59930162520101) (lf 59930162520101)) (node (lf 3277083) (lf 120954869743696) (lf 3277083) (lf 3277083))) (node (node (lf 55528894275619) (lf 954848892573876252) (lf 55528894275619) (lf 55528894275619)) (node (lf 11806208975238511067168) (lf 8412553062806469427246) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1925347) (lf 8117261023746805940236) (lf 1925347) (lf 1925347)) (lf 3244369)))) (node (node (node (node (lf 1204359) (lf 3342685) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 1026915282704957484) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 954875284410613892) (lf 9150620987438333214772) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9298240007368016167084) (lf 792710505600253964) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 96216999387271) (lf 13087408200) (lf 96216999387271) (lf 96216999387271)) (node (lf 130304007577741) (lf 7822257240352062128152) (lf 130304007577741) (lf 130304007577741)) (node (lf 64327672045637) (lf 990868890009886732) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712114357) (lf 7231844337501482516506) (lf 16712114357) (lf 16712114357))) (node (node (lf 85231410240267290920763402) (lf 1116999921246863400) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1466531) (lf 7822257242551085383708) (lf 1466531) (lf 1466531)) (node (lf 139103322218653) (lf 882793495881351200) (lf 139103322218653) (lf 139103322218653)) (node (lf 70927023841345) (lf 8781442902787499622436) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 35736342749209) (lf 1008922877850550356) (lf 35736342749209) (lf 35736342749209)) (node (lf 16980074677) (lf 8412553059507934543912) (lf 16980074677) (lf 16980074677)) (node (lf 15369543845) (lf 107760730431556) (lf 15369543845) (lf 15369543845)) (lf 3178801))) (node (node (node (lf 1613957) (lf 3195245) (lf 1613957) (lf 1613957)) (node (lf 1384489) (lf 16107307080) (lf 1384489) (lf 1384489)) (node (lf 876635) (lf 131956428505160) (lf 876635) (lf 876635)) (node (lf 140203907735727) (lf 990868892426141708) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1204243) (lf 107212584845336) (lf 1204243) (lf 1204243)) (node (lf 16040468655) (lf 6420178592157042720796) (lf 16040468655) (lf 16040468655)) (node (lf 14430134423) (lf 806232303759261710) (lf 14430134423) (lf 14430134423)) (node (lf 2039929) (lf 8781442897289941483546) (lf 2039929) (lf 2039929))) (node (node (lf 1946378253) (lf 954870335063883822) (lf 1946378253) (lf 1946378253)) (node (lf 1564851) (lf 1144000075715379228) (lf 1564851) (lf 1564851)) (node (lf 17114521807) (lf 1112485875990003748) (lf 17114521807) (lf 17114521807)) (node (lf 3514795) (lf 1071946879858491428) (lf 3514795) (lf 3514795))) (node (node (lf 123705863954577) (lf 1117015865977405536) (lf 123705863954577) (lf 123705863954577)) (node (lf 1135012671697354908) (lf 7822257251347178405932) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 15504023721) (lf 16576938064) (lf 15504023721) (lf 15504023721)) (lf 3440955))) (node (node (node (lf 11342585991) (lf 3252619) (lf 11342585991) (lf 11342585991)) (node (lf 11879653541) (lf 131956831551590) (lf 11879653541) (lf 11879653541)) (node (lf 15906611405) (lf 9298276029010826690656) (lf 15906611405) (lf 15906611405)) (node (lf 1007699) (lf 8117288046444081840142) (lf 1007699) (lf 1007699))) (node (node (lf 10182981046451145162756) (lf 107212853280796) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 35737416605737) (lf 1080956280014962716) (lf 35737416605737) (lf 35737416605737)) (node (lf 136354475966616) (lf 1062947927880466446) (lf 136354475966616) (lf 136354475966616)) (node (lf 16980599019) (lf 6493992592248802672672) (lf 16980599019) (lf 16980599019))) (node (node (lf 14832378013) (lf 131954483036212) (lf 14832378013) (lf 14832378013)) (node (lf 8120705081) (lf 9371972895929856196636) (lf 8120705081) (lf 8120705081)) (node (lf 1843421) (lf 882802291974373424) (lf 1843421) (lf 1843421)) (node (lf 3195157) (lf 990899676335702084) (lf 3195157) (lf 3195157))) (node (node (lf 8265006124671490523280) (lf 1144050657881211000) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 17114341567) (lf 9371900847131911159852) (lf 17114341567) (lf 17114341567)) (node (lf 7315742819) (lf 6493893502061884063756) (lf 7315742819) (lf 7315742819)) (lf 3211591))) (node (node (node (lf 1206988891270258698) (lf 3539325) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 59926403915789) (lf 6641539518842936737816) (lf 59926403915789) (lf 59926403915789)) (node (lf 184723389923400) (lf 806232303625043980) (lf 184723389923400) (lf 184723389923400)) (node (lf 1728691) (lf 882783597659455502) (lf 1728691) (lf 1728691))) (node (node (lf 14429642887) (lf 131954482855966) (lf 14429642887) (lf 14429642887)) (node (lf 106114751733905) (lf 8264925057125391384604) (lf 106114751733905) (lf 106114751733905)) (node (lf 16846119067) (lf 135800021450778) (lf 16846119067) (lf 16846119067)) (node (lf 16980599005) (lf 8781532972581023940640) (lf 16980599005) (lf 16980599005))) (node (node (lf 10805829783) (lf 1026927930309902400) (lf 10805829783) (lf 10805829783)) (node (lf 11585104751532957909018) (lf 7896017198347805163550) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 59930162274341) (lf 107757508788275) (lf 59930162274341) (lf 59930162274341)) (node (lf 3408159) (lf 8781713149551467921500) (lf 3408159) (lf 3408159))) (node (node (lf 55528088969221) (lf 1116978479159509020) (lf 55528088969221) (lf 55528088969221)) (node (lf 106115691323553) (lf 9298113871936450363438) (lf 106115691323553) (lf 106115691323553)) (node (lf 59930565189677) (lf 6051252709085342334988) (lf 59930565189677) (lf 59930565189677)) (lf 3375445)))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 6912548903) (lf 1144008873016803372) (lf 6912548903) (lf 6912548903)) (node (lf 6912860233) (lf 9150611983537613340730) (lf 6912860233) (lf 6912860233)) (node (lf 9298240007367613317292) (lf 792710508821479436) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 927837190414786694) (lf 126456924602470) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 15906218125) (lf 8486340027006813945880) (lf 15906218125) (lf 15906218125)) (node (lf 12544308438262509879364) (lf 1062926485121556492) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443547861) (lf 8781370839695903424538) (lf 16443547861) (lf 16443547861))) (node (node (lf 87421711769747) (lf 878307491996762156) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363716797751741530148) (lf 8486340029205837201436) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9298167940976811344076) (lf 990879885126164512) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70926889590881) (lf 8707745998485074772004) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 53330676293661) (lf 1117009268907638868) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953493677) (lf 9371810772940340330536) (lf 12953493677) (lf 12953493677)) (node (lf 134705543946405) (lf 120954265763920) (lf 134705543946405) (lf 134705543946405)) (lf 3391797))) (node (node (node (lf 1105927) (lf 3342701) (lf 1105927) (lf 1105927)) (node (lf 10920724719606218145828) (lf 1008922874427998292) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1794253) (lf 139654083887176) (lf 1794253) (lf 1794253)) (node (lf 9372026984762366017742) (lf 5903651735997144842254) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14161207443) (lf 131954482806808) (lf 14161207443) (lf 14161207443)) (node (lf 11745419407) (lf 7895918118056491204636) (lf 11745419407) (lf 11745419407)) (node (lf 16711950551) (lf 1112485874513608718) (lf 16711950551) (lf 16711950551)) (node (lf 1693423836756623416) (lf 8707745992987516633114) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 6241394717) (lf 131954482987054) (lf 6241394717) (lf 6241394717)) (node (lf 2023615) (lf 9298113862040845713436) (lf 2023615) (lf 2023615)) (node (lf 1008926177661403294) (lf 98417297195044) (lf 1008926177661403294) (lf 1008926177661403294)) (node (lf 3195149) (lf 8781532981377116962864) (lf 3195149) (lf 3195149))) (node (node (lf 123705863938201) (lf 131956697751652) (lf 123705863938201) (lf 123705863938201)) (node (lf 1564735) (lf 9371783753541599313964) (lf 1564735) (lf 1564735)) (node (lf 16712081637) (lf 1112518865097424988) (lf 16712081637) (lf 16712081637)) (lf 3350935))) (node (node (node (lf 756688309946728580) (lf 3449251) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 1450153) (lf 6198808653873847435288) (lf 1450153) (lf 1450153)) (node (lf 1695823) (lf 9372081021903331885156) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 6493992582353198022670) (lf 2023669) (lf 2023669))) (node (node (lf 1237015) (lf 1026927927893983260) (lf 1237015) (lf 1237015)) (node (lf 1369129474381430824) (lf 6420241642551826022428) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 6241869851) (lf 720660610760835098) (lf 6241869851) (lf 6241869851)) (node (lf 17114816731) (lf 8707601881097975398432) (lf 17114816731) (lf 17114816731))) (node (node (lf 18144022454287) (lf 878307492936286266) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953526453) (lf 1135039057962696732) (lf 12953526453) (lf 12953526453)) (node (lf 6913040483) (lf 135801497845808) (lf 6913040483) (lf 6913040483)) (node (lf 3375385) (lf 8707854102468317904964) (lf 3375385) (lf 3375385))) (node (node (lf 15235063971) (lf 711654512695427100) (lf 15235063971) (lf 15235063971)) (node (lf 12819226783) (lf 1117024660526923820) (lf 12819226783) (lf 12819226783)) (node (lf 13355992209000642732130) (lf 8707502790911056789516) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3162443))) (node (node (node (lf 774704907479523460) (lf 3441023) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15906250925) (lf 8264852997332330070040) (lf 15906250925) (lf 15906250925)) (node (lf 6107603027) (lf 738667312688955404) (lf 6107603027) (lf 6107603027)) (node (lf 8121131109) (lf 882783600880680974) (lf 8121131109) (lf 8121131109))) (node (node (lf 3825475609) (lf 878296496611885096) (lf 3825475609) (lf 3825475609)) (node (lf 7084346957107568115856) (lf 9297942725255005323292) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 51133398294557) (lf 1062947928685772826) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980484317) (lf 1071944679627030560) (lf 16980484317) (lf 16980484317))) (node (node (lf 87421577519247) (lf 1135014321366990912) (lf 87421577519247) (lf 87421577519247)) (node (lf 1532059) (lf 9297969747952281223198) (lf 1532059) (lf 1532059)) (node (lf 13134604253569890156580) (lf 990899682174271556) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3211553)) (node (node (lf 88255274414894044227608610) (lf 1026907586123563038) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 869299194036617376) (lf 9298276001523035996206) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1639370194860933164) (lf 8117288045344570212364) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p40101 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcc040511581664432888c42d0056444423b511382962e72888c7ed0e7e01ca887c2a104cd4436084806984be019e033800f00d1442e2008451094e00f420b51098bda0adc1334f99865619747cc87a8843309641a342118432004c108510780a60b2404f510582fe0d1a881c4e90cf1440613083468f630cac3e387b08ed721a43b550ff85064202852c5ef21493fae1a38053057e028a407cfeb101d43f62e885cf0aca16c287dc03521f3096c10c50178802114401b9016a1df13cc0c290ee8e7f21a439f50f78806113a87ac6eb186143ce200803d083121164ba89810e3225f2409c813108a1f3a878c637211543be09390ed802e02727dfcfbf05c143ae5d88bad0e322eca131c263089d43a67df82dca1cf1b0c26b50e585860d1a871c2c71f0d43862a7850ca1bf0b1c2f68266a1bb17c433c50db85063f1a86cc28321af077413550d58bda09a23cec7bf0f39434e2428678a1a317b482b484d909a1972867c019042542ce16385ed2165433616390828ef7207c3bd50bfa17e19e2865c56b0bfd432628590c7a11e1fb241bc83710d21fb2862c2a105b91d5e4348756a1871e0c0d650c181b61d6642b87589037217440d47698ed2219c3e4480390be200a85fc4050bde113a85ec5f10bde19e285dc04b014a027a85cc2c7211940be273902ea16f012c01980a500c51e163df8784a16b17ac2f48678a16709b400c80a2a163100401b8418a15f0b740d482a102ba028a856c4f10bd6113a855c01f089d42a61b9826aa14f13cc09450a583c609b2851c70f0a8542862028678a13f17b484ec2831fa1426e0ee8264a13307741075097828e020421f8126a12b00440955093891e143a843c03903ba421a80dc4f302591d1e3df8746886b10d4218901aa123129c2904783908a1e0a847c869101d42362f68644a11717b41368021089d42262f6844ea10f0a0c107508589ce150a841c04b01454206163907f8bda3f4283ec04b014a027283cc40108aa00ec83c507b81ca1ffa83cc597083141de02580ab013941d61b990738bda09b2838c4f3024d41be3cd87f2a0db155c2a1506b8866413a834c6b50d62151a833c6b50d6214f2832c441057e0784133506383160f8405142bd857a027a830c0750e7a219c3b481372035417e18d8214a0bb1c8c16e505b86fe04a280ac133207a02e480a476f908a1dba82cd0591cae061474d505982f605cc724505783ba09b282ac03700c9414e140905183ba084a827d04700e9413641e8814a09710f4824c319062e008a823c7890c01411607d81a100ca410e11b82e0a0830b1c04f479b90321e6a808c02b202140fe22d80869f63115c7d8503d80d6009c09e8072a07705d40bc83469eff087c7bf5039804e01e43c485fe907b206441e503788aa021a2a2c03d083515062a284450a8140d6223844d0a7d40ce31a862d089d40c601b841aa05f156429247e98fd210e2816c7cb0fd940ae3a387bf0fe940a6247851ea04f1d2c812c869106d408e2e284d486ef0c340878376a0430c341bb501f86660cbc0c6487990f621e280ec33d07fd406e05c8118a033403c03a47cb90d21f2a80bc4a7082d405608c90139f1a1cf2808c073081a403e3a387bf0fa540363ec88570e99402e3558f7e8f8b1f143e388768f6721ec3d950098f860fba803c5810cf140160848060a00704240e95001894219e27ffc6990c121c027fcc3d507fd3fbe35383511fdd1ffe35386811f121af47fc87fe8f4b1a7419247398e721e923fcc86f0ff13ff66fd842d1bf93fee09c8e969ff321ec42c4ff586b61a9c7fa479190921e4242ec85f10b93fde362837490c7040439b88629feb091435e8ff38f2221244304ff186b61a9c185868303e23fbe35e831f0f3e216a7f6c1391bc93fae434877e9fd30f5c1ff476390be1d8a425c805105f2124417473b8e76212c32e479f90de1e7a3d3c73b0f4e0caa415c87b10553e5e1958f970ebd3e6e7cd8f889fcf1a8419247c18f820fba7f2c10900c93f8e10785a08ecb03e41a347378e6e1d927f0c3150d621b8433c432586260c927efcf3d0dd63cea7eec3c91fb71b2c1ba4fd983e608fa7ebc87b0ffd3f5636a87109fa7179c7e8c1dd04cd2e7e5cf80d69f9f076c11a4b9f8f9e1d6e422875a973b13b40934b9b973e2e6c38c8b9c98c730bc630871718c53f3601d80809f970a7422d803901053f2641c87cd90ae1f327c2c03b1f093f1e01d845501053f1614780828f2b21243ca4fc3805209c403a8fc185b63efe39f88690f313ef615b86429f7701d4399c7410e661f342074fb98e863ede42288129f6b15dc018840e9f67121c33c4fb18bce113a7d7c5e1089d3eb614586188f1720643c54fab89de19e21bec37d02e204927d4c2a9011d3e9e279844e840300a4100807580d601d2047c06d011d3e9615a809e9f4700640098fa184be018a7cfc36907fd3e762588f9b8cba20047ccc86f10991f5643387d49f2f21ec3d34f9584aa018a7c9c045011d3e4612d80629f1f1cf43a4c8670e91040e08183469f1b219c3b44f8b8ed621a43a54789907a20643a2420184021d0442b8788903b207c40e4375861a0dd27c4c47d096108a63598229068d3e1e23880a29f0b115420c463d8d6218f47c1c2310b613e061a5825d861607e418f424f84ba093c1a34f7f8abe16a235cc6a70d71) (ReplayFast.packedGroup 6 0x2b47ca4fa5815a3e92914c2070045489e2cb8544a44b175431352238f7a1972910c13d243f17544295129a2521cb290ec2cb2105486e1c2812ca20b060c88252198ff6202290bd1d1089d485632880b4a42301849088064a427137c0af91850231484612f80b4a41f006410a42458f4e1e34122520d8c8a16cc324520b8b1e1052904c15f086b10d404652078172035a902c5e704fe194430c520389661232900d1f50e9547fe17a85caa3fb0114234815f02663e3e0468f8f00e547ee2ea85fea26f077489b51f98baa17f28fbc5e11f4d1cce3998072a3eb1cfc81e51f38bda3e9a8f8c26704d6089c8f7c3d9059947ae22d91eaa3db116c14e8039010d47ae1458086a3d3403c8a551e78eb61d0a8f2c27100e9478e0f18568a17342e406d51d3a3a63e4a8f0c0b300d1463601a918ca3bf09bc82851dd8562099a8edc7a723b31d7c08051d78156012c820c471208147562ae81d0a3a71d2c39f8074a3a317948e7c5e30cf147360f88ad0a39710a415085a30c85472627586790bca113a8e3c2c704d947162008453089d470e13f86188b3b114c2ce50f3803a084a2cec59d21e5470622b858f094e1052806c429201a3e4a8dfc285042546f62f3827f04cd46ee1378074a37313d433c50f7858e3f4a416c82d103215f2379c4570c2a1be437984eb21ee19e28dbc13722cd46d60a1849910ad44b601e859d225946ce22d8033015e46c61458082a35f11c483e51ad84fe097c3288302a3370a140ee825b233546ae229858f216146a67c78f92a327179c13f9192883b00f42ce841ca00f163480347e58afa209c3f251a785420b6a028c09d00a20d1a8d2c5e10c9618628d1c4a3095619e28d0c4df0239041e1508f928207041c081519f8fa646763a38072a33700d48ccc5910425465e32885910c3146561508fd2a327114c328858f0c31443e0ec910ea3231264206517ba2f646228c7c039051e01fa8c6c25b00bd3f260178fc8a31710e43b79189817204e408c5187868e03bc0798022a30b1dbc3a7808ca3071d2c0465181894e105a8bfc6eb0c0945f62fa850e8bf3126401785f90bee143c409914aa2f71da48a55179802e01828bbc27d221145d60ec9072a2e7106420b84a30d3e160c33c4fa788da3e9a8b8c46d089d45be04787510f360b6a8b6c2a1011d45ae3758600a2d302e426f806d22d20a84047874b0ed600348a190a983b242a28b4c26704d207641b987310eda04727c5d0d91fa20a841b9808f1f16047239ac7350fd1459e05c8118a2cb04240335163891e105a7e4c5ff1f92452a8b0c033050601fa7e6c4551f99457e13e8fc6a2bb036c0f58734a1df077c877515b8d8242d28acc6490a82455e2d19155895e10aa8a9c46f0141454615080a2a29f10dc286514d8026099a2cfc58b0b3e19e28a5c499082145262d185c6a28f050c03b514589be1eb28a1c4df228302e408e513f8e06189289ec275202143be2c285ab0ad142e60f7872ca167111c13350a388e241da3e2c7c50ddd41861a390398b5e08d280ac74b0e7e404601380749fdf01d4000808e9f77096c0324f8985523e4a7bfc009011922062ea82a90c5121ee2ac84e708da150a437c73d0e92023a436c17b08de41da434c7fb093d219e1b9885f88e242ca42bc06b20212156037901490a701ac81c485180563eea427c02720c121363418fee909311b485148418d563dfa2d4c6ab0b5112c635684b0903f1ab47c446bf8d4e1afa35dc6a70d751af635386bc8e0f1aa43834379861a0de208bc06f022d0476037811c823701bc08d411980de0462048c06d01210c7e185831e811701b4045409380da024a046c06d011901ce035807280ef01ac03b407980d601e23f3c47121711f1e23790ee8f7b1f1c3de47678f8e1d9a3dfc85f0fcd1ea642f87a88e6b1efc39a47718f7e1dc23aec7bf0eb91d4e3df87528fbf21a43ef400d90d200323c3c8690f0d139640f84e4900f207c40347fb903e1fea3b9c81f0ee5209e4248826906721bc42647e390de1f8a412c86f10d9206643788248f6b21bc3da45df90f6177a3bac87b0ee9158e40c856290432064440473190ae1cc23ecc8570fb11eb643387ac8e5b219c396480b90ce210232ec8550cb92026429865c8fcf213c32e47e590a219722efc8330bbd158e410856289cb202c27247e39012139221cc7e508711f863f184388fbf1f8421c47af8fce10e23d6c7df08710cae3d7832a8f571eb419547a98f560caa397c7a906550036397800c8e6b1cd400647318e620032396c72d00193e4e234806d1f2540c620090309fab1ac47ea454588021512388c6b10e211236201848c882f100420b40c38632030a7c1c6b31f0516c635985b09f031a347c04569880a15a220ac40108291076200841c8837100420d441988021062883c471220d3f4e1428fd29f0b10047c2513b891e1482830c06b20c144e613c8fd0a26f09e4109513584ae084a881c55d212113ae2759102a2670bf4574509188a24242898c43b088a148215cc2b9068d211e40c8846a25f160c2c98678a25b114420084a7083944ae237809ca253079c06a42bd88e20af2893c02b04ee15dc7dd5121809a44821fbc3f705760c1a892c2372247168c2e55119815e4462890c04f068d447e2ea8628a23b11b427385590a7d446e2078fc90bfd446622c8155222f)) (q (ReplayFast.packedGroup 6 0x4bb29e4c54b1ecd1df622c814f222d022e0af81a90efe1df43b587490122022c2188009023105b605e816d024d3e2e1418f8aa78f0a1c9e2c15300fd4f0e1408fd0a78309240ed820ea77f04ec08c53bd8536179c9d453bb8b36162433c53b9853618741cb8210a76f4bdc97652b5887e4ad2960c463149e40b496053b5861a0f2c3d853b388c611e29d8c37f04d142ae27b838321554c0e2349302a50b0a1486b47e58baa17743f251cb8bc2115c8b8487f90fe1c1a14ec59108b60a748d2514d808a1d243ea91cb011d42ce05482b5229a020c00780132166027a8a6c2b5087611048a69284a75f084c10881df064619e29d6c4df026a04629ccc03327314eae02580a524e742ec9399304a6d300ac2065315894e4da2981c7d50e920114981808d095e4c529d4c1dd06fe09aa9d3c457089a181c29353a584ea01d29d1c2770bfd44ee097913aa0d709d483553a18fa220f42fe539f8cc612b29cec5910c2d4676286919d102d4e6e072881ea733115420b5395804e4e529cbc18502594e5603993938e7e1fb4993539190ca1af29c7c10909ad4e369528478a717095c1085389847e4e1e7f986bca70b1cfc8dd53838fda11e27ccc55f1f312cb609992e696532ca4595840916594e0617e85d0a6ff1af440c885aa15742ac095537d801e483a9bdc46308ed4de62329377885a11da9bac69b0d22135a9b9c15f022d4dc62349302a6df11940359110a6db119423a536b89ce053c290536988a210529b3c9ed13de10244f95365946628fc2048a4ca6c71a0435d536188b20564043535f8d4e0d7407087a8a67b02e4013933d02394d760ab83b881cf03ac0738022a6b700ac03a535988ca023a9abc2c1058a0d1a9aac5830b56478a9a9c2c1058a040a9a8c01922420b14133527fa4fe1aea9a7c7eb08ed4d363f58478a6971cfc3f68476a6931b2c1e59347a4ee21629a2c6b50d5e1342399c02b0e654d0e0788022a6830c5c0f184eaa67f077401a8214a67b1dbc3a18078a6771a8c192533987be0f6c8395337895213aa99ac04501154cce2328476a66340b423b532f805e1032996c477005e4baa936c68324d921de39c8876a6571ecc435532980564064206532788c211da992c44d088a4c8e35986b10c7d4c86226843f010e004c135531f85ba4a547c9531d9f26335a98dd12100c94c662ea84630f594c5e13a8600a62b057429f5313806602bc030531182864bb4987cfb90a154c3697a842d26171fb4984c7cb149d14a602284288a47148c21f8528a4d704cc13a807682471134091826c81e703cc935530780564aca982c06100c6089c921526180664982823d04700f14c0e0228426a60313cc0b9853ea313137c8c452ff85164bf62f3826aa5f7204c28752f98ee2205a97bd02b08f14bd6216929ea5e7110421f837f25e304ac977c01d04d54bb6013814300e54bae816840ca5d304ec973c02b00e54b961bf812aa4c3116c93052e388e242ea970c21f04854b7e2df82128c3f19fc35c46178c2e110430f422b8046412411583468db303840cc81008daf1b5c36c844ea5bb0b2c0bc80a0a5b717b489c52d98daa1c0296bc6830d794b563689020a5a71a1c28386eea5a33bcc3758ef49fab0f8431b8fd487e31c5c1e383f0a59f40cc38852cd88661fbc23b52cb88ca11dc952808ea593178430d517189ce45c2963c03d03ba165c89a52c580524b0e13b8074a583152c23952bf8ba61b9430d52bd88e613ec2fe52bb8f5a20d43004fc580723f1295cd0350a7a0f8c38852b78f221e8295ac44d0c314ace0a08072a56313b409552af896a03e2956c13b09be142a2e4c6af0b914aae0ec800ca39f187c30c86d7239d4aa63988740a54f163c8d252a58ea61fd2951c7ad0fd5460e05c9182a543057c046529f8a9a11d294ec7d90fdd4a6e8158072a53340ac03a529789be1f7a94ac7490f2d1ef63de8830a5271d2493c5291802e019282fc56b20bd463e058918ea51f1d2c3e5840ca51b1784322528b8bda471a3d7c2730f5d4a262c78f84a50f15ac7c251b188b646c23d7c5d50f5e4932942c0a904fa4a1215cc2b903120272942c2b50106027c220801904cd49662789258a50713c42778586a50317fc3d7c83d0f5d49fe3d88864a4fb13c4227527b806215dc2085279808a11a404652778f660dd293ac04b006602940318061020a44042379273831641f2928c03324a13ea62358fa8a4e31bac937c54f0a2149b61a886baa4d703a40305269814a012c0198060a4cf00cc92751918dc20f743884a4f805e4642524ca3314921084527526588de061483e5263904a1bb2930c0b1052f0a5c041525f8eba1fa22c3c5870b3219e292ed02523f5496e3a98816a4b317c422752578b2e085292ac0c90405494e01d845524a302c4927c27d0105460e037804502be00348c15181807611548c0524d8aee47ea925c5570a3d492622b8618a48f062c8414fa580963e92922c0fb00c944061289100a487042c0828346a483042c08290e48137012c03080630216041412890e5068e060c04d523f8b46189291ec4e71f610ae604e82b9013d48ee3ae8816a47310244bb5237803a02dc10a831b01a948d632985d0a4674394051523185920b2c1a351bf83ba46fa917c5570a4148b61b98116a1cb0afc872522b8312062c1a342b987be0ae27cac0350096) (q (ReplayFast.packedGroup 6 0x11940aa92f7206e372c0128ca70112506c6a682cf277a179c7e992851a060f641668227083a370422b8591277110769748d8b230a10720aad0371b96009465384650a9205548968dc10a96373a8c2c3110616123c976802722c7050c860d0c10e8144b622b84e708ee1fb439f87cb2836353489d912d1b1544ee9b4913b25cd055681b8dcb004a329c2168d8b0b3a35341388154a06f0094653827502ab00949548ca6804b51d41888dab08ca05540008025005e362c81b8fc7025e02bc69590171b82484c0a68d0282ab36ac2328311061a51e4097804522c637040a781551a0634ac0af9185022d458e0229479025e01b4a3d8d8b08aa0c44187830b00661cb43aa916301b551ee188830f28f551e66d5846528ea51dc6c58033010e01fc22c80af1b8234ac09f93f728f21d743fa547d88aa3f12a3dc72d0eaa51e6188830b0932036aa3bc03b206d51d61438ca704de4aa6013804500da0c4418792a8a6174c2c94f524d84e64932925c4e7249551ce27681510a4d0df60a4837ca8e30e441ce81cea8db05cca36546f84f60dec1598264a8db13cc0a48126a8d7179ca34c37b04d1519e2d191550a7d51961548fc2a8c7403c8a354618b62172aa2fd24300c951769fb902b284d516e02580ab200951660bc9100a8af1fb4999545588de4eaaa29c85d0f6d51460108266a89f10b47da5331a6623ed2a26d331149d49262f39248a32f179c8cb544b8e7621ac37750a188064282a24d33903192a460698a90a40f04c49035447a11e409428584370bfd51169ff8f929f7b17b43278fbca20713b40a59102a887179c133441d88a610729b5c45926d551061378266a87f119494f42bd809602b415e464784e201e2320c647088e1902a1ec4b50a7d4b6e15b92daa8771b2c3775439826e04e471954358d0a50d2a1bc35b0d7550d62fd86cb0dd91afe1ad86bea8673f5c4355431843a08faa17c683063d50b638b86c70e0d1cde19587370db150ae35d86ef2853209442d53db88d64f6aa12c7f308f14b0e01592c3201e49ea954d2a900e9505e2ac81d2a77f137c9df901300ed5006368870684170d84350820b06494f9e070810080874c9c81580768083010402187a8a7c702e406d514d88d245329eac8790f194f2637f861aa78b152423c53518f9a1f82982c89b00454b8e1ef9304a0df08c4166436d86da0d1a08dcf5908c24b8c9e28ef502ae4f1477a8f5908c24b8c2ac84e7282e11b49a88e2520de39ec08d8d851b12042402290110e7a1d247c9808d054205742f6853f1092400c25a910127920194009826d071a099a9e4c3fb22414f167ac93511c4a11849ea53519eb2118497192958066507a886c091252a0b72837d417278a3d64230811b10da3bd483781851d7e04cc03b873f0fda4f8c23c506f9eb2046c230886d1dea012ca0b910d1e7a3e1c7b382a10aa20fb423c906f05b94b8e7ac8f5f25c638949e493b6a5c73d7c9718ef51eb2046c01980af1ece152c23c87f30fd61e6c3a4910d1e7a04240308067007e012c11b8e7b05c202341f2815d0ab60752971cf590236505c8868f3d27ee1fb43f987eb0e7e1dac3cd874926a23afca138e25284a500473d80a525c60a8416d823727cd5006a008090a84f050403b5425a82e046c7ac93f70fda1cfc3b593511d7e05748d78e7b0fd61d247c99401854217b4a005351826a01dc712918902ba057c8d78e7a8237505c8868f3d023639ec9a893c59c4a4e3616392e2a6a309bc13890811e3d046e13794171eb2443479e846526a20a842f6826904ce3f441b980131e3e09c47129361278a4ec47af8ef51d7e4fdc09a87ed0ed6046a9a8d351271a38929a8cf5908ca09bca0b910d1e7a09c478f81dd0bda4ea41358ebf06e6508c9a88ef502be04cc048874b0e7e1dac0398003022d508e01a8258a71b00cc1379361271a3d7a9a9c5490a854d466c48d85282e17b49a881dd04ce00d49a98fbaa78b00cc05793c4a71b3d642328f671f26152c9c6542185b60d4c16e541f850e4d82a0ec15927dd506e01491e4a83309bc8405417a21a194aa0ac4ed25c9504e37e8678a0b713b40a8905aa82302e408b540f872a0e5c292540d868e43941bd8264a81709c417054098a964eda9bfd37f0af5501e42d86bca80b085c2e0820ea80704f477a4259864209641075401850e4ec29ffc2a1213d4fbe01c93eea7fb0a1c04353fb8e964fe63b59188a7ef153423c53f580720a6404153f3889619229f7c299010d4f8631b8652a7bf17b4324538384c2019a886d3df1eb2097c23080ad221a4f9c7b38ef5270638929edd3db011d4f7e7ac8e7b08ca4fbc9f987ed0e7e097c9f093dea7e73d6412f847927e64f8477a53f3a7c63d629f7cf5904be36146c480b10066019c0318019007e013c08492431ece3bd42a893ef08ca04fc23c87ed0fd61dac3a49209011e3afc150827d27e30e1413253ef9ebe499e22c9266a7db110413553eb86e643629f4c44b00454a8e9518472a16709f485953e78066012c03153dfa7be3bd29f2c04102c602329f1c5511ecd4f860599164a7bf40f471253dda3ea1fb2867c00f219d4f6e3a888470c5144de01a9136a7b309949ebc01d02554f567b39383a07a1cfc2a89382a7a711bc04f411b89be057c08d53d1825a00741324fc19f8201da9e7c4df109d4f363a593cb8e7e) (ReplayFast.packedGroup 6 0x3672990c3ed264245fa9b5c55726d54aee2ea92baa2eb0dcc8ba548d826a142a41dd1050b5e52aa2a9d275085a38b4a568ded291a382c2a9927a8f5f0b2c0c58f868aa7123c716857700de11bc70b8dfd0096530471785d508ce49343d788351076137c2718f8d10161e0c7158557298603ec0858105248e43940f08251046a04c405c90830b46057431281a50346045c1e683750e3a1eec40e8552a98711bc70b8dfd0096135c26786c3096a38c4329924721ca0fb419d81e104a208d41ff85b518555306247846f00960b1c2f68f870316062424c91011c56155ca5e9243297f078481c54bd89ae133c3618539290a16bc324548d809600d412d806300ca042c08294b51c5e02e46fe813108de0774872924721060574a5e848f08121264715855709ce528441a8f8d022e0dcca4654bd83ba00bc20894bb8ad60a0410954b588de52d4a5cd083296f0b2c1649242a96b096c025818b0132518c92154ad885a38b40c294b31c1649ec82d94aca96711bc0c2949f210552c60099072a95f012c23882c70bda3e1c133817f0306004c0f09101243b487403254ad893238aaa49c1dd292552ae88280991f9d52a603784df27ee529e98c87eaa6a7155c22c84e702b2148210cc24b0431210e2ea87ed10864d4aa52c0bd025952862ea91fb0bfa09bc37290650a3d4d4e31484790e064d4aa4fc04b006a096ca4cd24100c9524e1bf948d85020992a31c5af1f9d48760859243220a48729dcc4990a154e9e1f68f72a6434e9c1705095850e0dfc0a692f32642425404353a7a04a1e6299bc7b50e5d4a662768128a48f0d1c8729246a4e715dc13985fea493012c052803324e548a68e485210dfa13aa8e4c525266e148a8e1c04b006a41228dcc137027a050c74d50f3841a48a2860c01121e540b626f813b0a1940a622b8617274e18726adca4f0ed246226a6c29524913516a318a4e9a1b4a6423b4d078bce470a679c295279133a622b91c884a7094ca4642b988de012c05682b899c70c6418a812a99a33b7409d8e92999309bc65ac02b196301d439f83058fda080e2169326804b0a24012411d8ad650ba012c203004a04746a6948119a104760128203196a35346688cc908ae00941018311061a00ac37f8305196204cc039873d0e821cfc7c687cd0fda139c08e84310bce18742b58479082215248144305a8e6123c86042b589ee46e2101c20329020c12101c30519e615ac15a8ce31ab6080c2c88d3c99c71bfc22b856b056a00ac6748d0d19c61d043e693b899c715ac101802b00e6338c0998d0699c716446714d0d8ad61bfc22b802b02a213b4a398525091e152420887cd0fde5252674cd0d1a8a33a40998dc7885a1cca6a2d473091e524a683c5911a0d0c1667982b51a8a527c2b582031a9a0c126a2ccf30ad60ad4a508203277a35346a24dab885a1032679d12d19e533e6206902d08f533ce6e38cf91b3636aca528cf299f352946a68311061a00ac0358cf9026e5262a52c14902de373e2f38dcea947007409254a19a9a3582a4fcce91b5635826e3cdc7225b115c89654939a1a430609e90c09b8f371ca49549d887e526e226861c9b8f35346e38d1ea93301cc39e8f8d023a10c48884dc7805604f4039873f0fda371ca4bc551292b10b423d54939a9a366aa48d2f700e5523e00a8021041d52361908210a91710ec223861ca913110c0114051a0760142a43c4a10a4d521635a80f5068d172635985c8a90704f4399548188ae1bfc0ab902ea8ff04dc08b42b58ca20ad2a17c02b085a40dea3c9326856b40dc15a43058b22351215acd4d0ca2009466880ad285e179c15a861b04d20e4418254758ad61b9430b542f804a50baa35d02b27ed50be21d8fa51a9a33428c1c469230548260989208a42704d4909517b805e45eaa16c06f22893fbe2328feea77f04ec9df52f588c24bd299ec137267917e621b85f8a32f0a448cb541d8cfe1af28a5c02f22952136185884ca8030a24a3553c186a250ba9d4c03527814d561e3942c8a5311a4294533b879a500296ec281275117be2f79354a58f09e496352d786a24b5a96ac3cd25a94a1623892dca40713bc90151438272450a831c46f20c5479622c941ca3c7179c94251ad8bde478a877c363267537062f490ee804b46b414485e70056479422b86ff0c361874325856b1b820092101c02b040537060368311061e01143968dc10f92356c9dcc42d081d47968d68d4d1ac23534015806d06220c3c02284690e5a51d439e82a123ca4ee2a3dd47908ed46b614485e70ca246b49e4c457279146b614485e71a9a00ac022846928ea0a849d891ad19f202cc8fe8d1ea8f340b4207547580da0c4418787310e9a023a8cbc457232d4ee67e98d44a55313b40a5852482e305c482d50c180560c4418590c125cd47a61f682dca30b0f4c166516386be0ffa89ac6ff28e544b62f386ff0c39080e8f282710e8a1e2c101503788ae1bfc2f3861aa027096c0334dc180da0c441878dc09b9f0dfc97781249b971cc43a64dc18e621d347d44dab82764ba48098d2a9adb0adc9d84d2b86220c348d04ca7806a44d2012c0251b55055615093b0804b05546b68025222a34aa012c025194e009c0368311061e40f439e80450e593536015831106164bb424c91629a0700ac8f492ec883b152c23c4203861e0c2c014820282ab)))) (q (q (ReplayFast.packedGroup 6 0x4a2a6ed4d725f24622826d04d0c0920268c488092285536e24c8a30a9b3293c3e78fb729af137c24c81390a15535635a86b10a81534e372848f0a455306880810300cd52ae70c84612899528636183468fcb176c3f2548584a24404a4292858d5e1352023c86d008d4636942910702064632a07c0ab009604248c653eb8dca148a9efc5d327d53e762ea84670f59219e2ea84670fbd125e24b84911f3920260ae886689cb139440453a9896619e2934c5511ea548ce2a58f0aa43b110484e516183be15a288dc7cd0fde4dea828c06f24d13e6e2ea86009ae315ac6a7c03905064142697c5d3213920b62b5840a8aa7157c41685a888e720bc43044339056216435e411f9fae12c2023c553008e047c64a8da91abe10cc6a18fb5243a1f42219c033014a19ac1a29160823f011c35886b50aa63e6c0528033023e35ac2308c9f1ae217542198d371f6a00c42bb87cd22361fbc13784730106152421d843f0a7910ce01980a50506020c21d907d02ba479414c8d6700fe05346ad8cec823f00cc052866b068a012c9198c9f086634bc2ea93a9023e342a219d233193e19ac1a293df281e10cc23193a91a9d503e01984770fda1f2c7da8d4f212a0a1c6739361295235229efc033014a4586025811f850607748b08083087610f483e8023023e030a919c0331a5211841439361261636fa7cdc04708c24ddc3f58c9f194a32ac2ea846108de3e6c83484d909e61eb40378c749f3711bc6558461194a31e435886b5030a31d403794a92632327426c85570a79327e23886b10d660b1c9ef4047808e327c70b80331aba515264fc0470aa652ac9198c9f08de00cc02584072492199433a90491f3634fa919c0472466382ca5585531f6a1f4441e924d1c5e1f247c694a1275148ce01a804b24663e42923c04b1f7548ce0238c911bfa52ac025855308de530471785d504b63eec07d810b020a00bc9198e2b0932293c09f87d10f9e20f43ad80dd248e0c6c63f523380963eec082810b04b6503c2378c912465503e2ab84e7006a324404c818b2486076c140906504ca503c10754d187560852a60c04700963eec64894b49f7700d47dd54ab808e52ac716526989be4c6264fd2692982012c0528033021604141618c9ea99f096c85b54c1a176111c84e54bb8aee530264fc2bf068e0a0c64f54119fe61aea9d4c0310aee09cc88d41ab87da15440d5533186260c5c10a4f9b8b4215dc4c44c9fa096020a077c02f093233e2023c553008e0294077847118f7194c51b40ef806602940259249112e4122023c461298e31ec70080ef1c1e154c0238ca31c3638e49bd87f30f3600c4207856b009611bc05182a11f3608dc64f82de9f3738e49bd87eb0faa1fcc42384612992168c98584250c5638cc25787030aae1502651c04b21c5011e63d8e010aa603bc7079331008d327e1f68e3a808f38e49bd87ed0fd61f543b5815d0062103420785790ae215ac2308ca10312062c0c291011be2327c65194c90b4612548b38429084a138c0238f9aa6630b1c63d8e01009605746508189031606148808df1297e3284880804b08c24ddc3f6876b2662004c839837302625042998cca128bd03be63d933101dd4e0e2d194c8a6630b0c15f825b006a3284025945e81df31ec2a993831c72533412d937b006a1184025933103b603ba9c1c2c718f6012c7c3825b28c64cc612d80351942012c0c5945ea0db3ed43e687ef040531fe0ed80352752085413790ca98f7154c23094bb18f64cc46fb4c7ba97611842a993770fda1fcc3f587cb108e3ed463d82a1058e38442ea86290e060b1c70882c3057e31f4921938318fe416c6f3806f26321364237906ca70702649c194ce98f7154ca5d94d118f65336237908298ff4c2c7064c7b88c24ddc3f687cb1f6a38442ea8c7b18fe1fac3ea87f3108e012c017932f092a103c24e856b0ada534ca6781e104a2533411a54d38d86098491a54d18aa611849bb87ed0f963ed4a5d85ed18fa1dac0bf8de700963e1c0ae85ed08e231f4985932f017204c4706848f022e0dcc2ab818b20e652f40f09242a99f31f491554cd8b4610a42128625000e011c98c86cf1f35532e1ed90d081df1fac3ea87ed0f960a0412c8fd104ca084c107844b062a0f6c2b590f3081e03bc00083470852168c7e754bb84b600d42a981dd08c24ddc3f687cb005e52ec20754c98ca6172aa63c7cd0fde4ddaa62c2812101530e017840ea59b3ed4018857704e61f34966911aa983175488d54ad803a083a2a9c5530d5e1ad42168c951b52357c85b825b1a8615dc90e87d1229649ec6d0848f0aae133290ec83d249a4e346d750ed88de0614876812c8aa710b490e85532957369493a4553a43a42dc216825b0066012c2a987d1107a52ac6ae90491a7e110c92690bb058e36b2a55d275243b10b42a987cf0f061d6c3e48f8d0fa220f47168e17243a382c9268e2f24e652862378c911bfa10dc2e982c702fe420c6f6815d22cf04c48b3521d88de32446fe804b1f1a20f401a825b00c6019407d810b296a04140178e2f0baa119c8729247210605740c28ded00de04c405c91890f5a069406b8e2b09b215242478409294105fe23882c72106012c0c1817f22020dfc136801303c24872a46c4df2919154e2a9842d1922369402580a5006642dc825911704b634fc93d849902b2) (q (ReplayFast.packedGroup 6 0x18ae13690a521b9169e2b584e282ff118c68640fd8b46173206ac04b01564632023c86d1a6e03f47738f45008e05fc13782771e2207746af8d5d005640f409e87410eb2012c01a8fbb04b6508c10780fb020a0c6c87280d529260a9e05c8eb082ff011c69b80fd1e8a05fc7a3802b00ea1d1441e85d50b4e34dc07e80471e8a3b9c01580750e8205fc7a3804b0eb21d1441e85d5006a3eec12d80fb0c56432c153462b9a6e03f4023802b00ea1d043ac8745107a18ac0c28eb08c573eec07d825b008e04f469b80fd1e8a3d1c2ea8d5f1aba00ac05c80d503160c6c63f924282ff34dc07e8f45008e05fc137827721023c420bfc2c71a6e03f40238471210605747738d5f1aba18ac21b85d310aa05fc758462b9a6e03f40238f45005601d43a2883d1abe3574a5785a79e2215dc2ff45798d860dc2212c1430dd6411a07fc3a703a503f64368d37008e00ac07e80ff084a4e9477f82750e8a20f48fd924d0ad63b6c2b9c03509c7096c829442581fe34dc0258d1d1a36138ca5b8f87020a347468d804b03161092271c0ff1a6e011c07e804b1f763b6c2bb84711a3600ac9d287410f9a104416385ed091e3e1c0c594bd1a06155c77d43e787da06b2153d4c9054e04f491b42a7834616c47c181db09c5068e20281df004503fe023802b01fa4e943a2883d1a6e068c153810b020a328c1f3846f21060a8407f924d29c10f9e0238d3701fa068c1538ca300564e943a2883d07cd138ea44908287cf0414085827508de420c1f3856b23f653821f3c25b020a042ca6486b31f0619d487242a780564e943a2879b107a09d40258fbb194611bc84182a123d203fc9268f7481ff03fc79441a3808e00ac07e93a50e861e0c69b815d07ce03ec09e81a309c60fb469b8047009606140c5815d00564e943a087590af215cc2bb82a68ae715ac01a825b266215ca2bcc02b274a1d1441e827523f63dd22b9c25b006a03ec2b594c9246e1acc92181db042a084c011831b0756235c20480dc89c703ec0ae81a307da0414025818b1b6e36cc212d10124860b24a5f43e781fa0f9c023813d00963eec0ae8d37030a0a9c01593a50e7a3e343a2883d249a109476442a780564e9439e8f8d0e8a20f413a806b1e5234f46a08ea723f63e7407f80b9022e15cc2b684e309c20a9c3df87b706e90f9e02380fd1a6e0f9a212d167086e49ca1f3c13d00963eec0ae802b274a1d0c3c187410f9a1d143c582750312062c1f38237084a15dc93d820501a206940d1854907da36cca7444259a7e350c88043e78316061409e847100963eec0ae802b274a1d043e6873d1f1a019c032809900260f9c2bb927b1a06123c83a8ec50bda155c67a94bc87cf41d475340ff80564e943a288470f3620f413a85d508ce4934314931728420b7431382db26aa169c9ea824281fb34dc8668f71008e3bf4237842501fa420c15080ff046e096c7e18f2681ff34dc0238f7101fa119c6d48da52482011c69b804b207a1d043e687590e8a211c3cd813d054211bc6d48da500563eec793827101fe1044681848f1ed6155c27384d7287a1b0c87240ff9ee2369c6d1856b081215e42b894c90b46189c31582dd05b617741f383ed03ea1c1c06d887d017620ca07ecda91b4a012c015815d031206140c591011d8e04cc039885501721cf43a184e109be138c7c687831ed6045c2ab837301fe03ec033809901f903fe0ae94fc81fb00ac03987410f9a36a46d28da71b463eec0328f270022004c852826d0be203f4208848f09ae480c360867881fb09c401580730e821d643a2879b0e7a01ac20485790ae2035c85c80db106603f407f804903ea1cbc1f382a705b110962378d37008e3bf46d48da5005652e484182a1293e3c9ca0d82710e7a1d0499487d50f9a123c207856b057e0b0c9218425046e3f0a212cf7108ce53242d191b5084a3dac2578557099d527e69b8da91b4a527aa5ccd371ee2119c0238da91b4a00ac0ae8189030a062c7639101026601cc42b87330e7a1d0c247856b236a1f543c194c91ed6168c2ab8425095e133c07d94fca74f13b409650cd88e2011c69b8efd1b523694a578f2728361d0c3c193a7219a03ec09e81a302ba52e2866cd371dfa011c6d48da5295e3c9c23890cd28361cf47c68da91b4a012c0ae8189030a062c8808ec700ce01940998099002641d605c9075022d53f69d381a29a6f10b469b53a38aee4e8aa7dc6990b4148962319224a9f3138c270944aa9ef02ec05c84e4a67f0c6c99f54af809652baa7ac13d222153b60ab8522a72717c4133526986be0d1a69bc86d008e4e4c9348d3708c2449c035911129da04f476b54eda85e15ac01a825b29924e140ed81df0b6152d601594eaa95f3eeca5a8f909a6f53b40159127264e1fb439f807504de420469b8d35295e3a8aa79c56b10a153b68938461005601ac888813329da3b5a934ceeb027a1184775802b00e61cfc3f6926908e94e4e023802b29e64e4c9d254f388c2011ca79806b264e44443f6873f283604f476f54f3806a077412d9385805650bc993856b0fda4e14109447b8aa211eaa78c315062e41ca7c8c0351f2153be36184d4a9db420413794eba72601d2992d32520d153a6130818b031252128bdc4df22f5539e25684d2a9cb1564a71c4e7109153866d68daf21c94f7e9ef9142a9bf4b741bf8149089a) (ReplayFast.packedGroup 6 0x55de13d93d8aaeb15dc13b8852aae700a4a7555719f6a37daab7d0510fd502b621680ac88f711ec7bc556d88f638daab5c4450a4d55a62479398aacf150c25c8546aacb061405152b9888e155c25992b8aa3b54743a055638182480a3f8c7f127ed55862cb85d0aabf37fc9608e04a8e7115ca39555d8022480a90cd219093d48f6237923c97b70ec45ed555b8a9a4edaaacd24b2406504a8e7c4530b1e194490584a3239d555e247920b88a6482a14bc45b052d5556372926eaaa7137c09a887caaa31bac8fc554f84f64ec211fc35b047d4f66276815127b155368e89520aa23009ca88554b806e516aaa4c83523f5551e2008037209155162a88478aa8700dc9218060aa8324740fa8926aa7f009c0168e08aa7b20dc8fd553b888e44e288dc27b04d13ed688d8fb4a97700c4a5d553998ea31cc1a3551f806a547aa8ec7cd082133460a08cd0839f05bc0e7447580561cfc3e58073081e10340978474aa1b056c4f154ed9fce0ed2815d02b25e951fe05c947ea92f004c8de54738dfe1c1aa09c6f728254fc635786b30cbe19a4a7653d584f6099a994d2f700e944c6279812aa053084486093d49eff0acc9f84da782be3dfc9d64d07871e04b25c9c1d90e591cce18d93e288eb15ac247902882ff11d4a4b91152652097c328802b02fe01d439e87410faa1f34207856b1b4d05fe12f8651236a2e4c77d813d207a1ccc39e856b02fd2e4ea86919b08ca09bc01585e7172615ac20787330f9204bc8dc87491b9e51cc9d84b93a36a3b74137825f0ca2185c68385d10d861e94898873303f207cc5c95497a65244548da951d1cae3a0439f87ed292e3a32a8ed03d236a395a994d4f308e944ee2599034a26304bc97991b89a8b05cc8894857a40619e223ac475015a445442b90dd1dfa02b4994848f1a8a3dac015913090af11d488a80ad005644ec77e813d236a215c7b5848f226340f439e84e70aae47f49818ec702a244c289dc475222a02b48da913b2a1a3c0a89dc475222a00aca8e847508ca09bc056812f027a04dc74e913b2a721f2289dc4ed04de54ec39e87eb26da1524979913aaa77119413795398e9213b482d947327b30dfc9ec4475815a11d4741553786fe04b223ac0ad222a3964230903d0e7e1fb423a85511d1d54d622393b0aa670764133533582ba4cd28e7c2950c2e1bec8e75531889a149a891c56b2245437601590dcaa5f0784136552d8a963b8aa95c15f275954a61599400aa4f4ad427a90069a9b19446a6552589fe1f7aa90c6ff08ae1872a89c4b70a7d53ce32885e719e552d637f9028a4e715ac89b4f95830e2122428c52926e249e47c98223057b402c15cc84b273505fe3ea8da6815b21447ca817f24e600ac0569513081d02b62bb8851057a097c0568d3f1a86019c08582b8857b49cca5a417f90a23e5442882bd24e6445401591271dc205fc76d485190a249cca799136a4830fcc8904ae38d661abc2e74851aa4209ec939912710a2398c6a2813d1e4a2b8c0a895231d4d2146939802b00ea1cfc3f688510ad6097c13d847b2482193c88495030b920064009831703c20fcca2f5521a4e6445401591271c9e437476d5241a4e64902a8fc313062e083aa8dc46f030a0272939d2731f4b11bc7d255178dd61442999c15d24f14bae15983f305fd49ce939933325d5520e247848ca667520c89b52eba4e64bac88a802b25b644dc2b5840f0e661f243a493331dfe46d409b846b1df63a64a49947320b54cce01591370ad6103c3e687ef266551ce0ae82a101214bae1379115226e46d42b58e572a2e1cca939c27724e6546ca39813d2a3e4baaa39c25f04ee09bca90813d0e6617eca928f292a4651cc753815113d9549632795030bda0adc61e839104d151cea908277027a215c24787330bee40f439e8d3f1a8609bc035846b0f5a1364a918ea702a24bcc1bf9473166604ac37e82ed003a03043155523805647f2a90c13d2a3d546e13b903d0e7e1fb4a8d527384ee09bc88a8edb1c9e46d4a8f8edd025e04dc74984ed20b60dfc0ae812b003a09941509272aa3f00aca8ec0730e7e515a181c64f056e0c0a815d02b260d546e9938e62a82b0544a0a44838906512a9ebc37f2762099422693d6a4d30c4c9345519856e41caa8bc1dd28de32dc65c812f026e38fca49837f09da0ac40958011017a09641a3508d856e4232a8ac28d02a243045ce55138fa61d1ca88c13d00f1520e2b59482a8c7014ca31550f826e3a4aa86d3dd2665073e0a481ceaa170c5418b826caa131b941da4253851a094a9c4c35b2711403e8a3900f229540263cf9008aa0f175421255058dd63e6aa81c2b704f60c02a80c27b221153fe00480daa9fb1f3c3ad80dca9db16842e654e98032004c03054e1887253267db850ea97b0e5c135513784aa44daa5cc6e526a952de247812f10ad4cd61509334a94f152ca6c46418d621902a4fc1371c8d5226a53937aa7ab0e5c09553558aba53b2975d1b51e4949ce2329333254a0242284c4370a114906015817f224e3cda8c6c27904d543862b59052a1bb119468650cd82e605241bf90a6a103429433c42b5856a04b283ac48f20034bac23b4da78b96168c29445658ba2173c2b285a09b4707641364d4182ba074a69ec279060134de254900098ff050443ec6eb21c120ce35486ab0c491c1e27681510a49))) (q (ReplayFast.packedGroup 6 0x445433b4dcd8cee44546a58d850056405466b8d6918ee37349ee8074a02b3e940234d4ba02a46ac6a58d6918ee022433b926b1b764e9c65092ed27bb1cf43a4931ca74f02bc986c45502a6445a935d0152356352c6b48c77011219dc88c8ca1263a009c3a5873f00ea3736137886e98ef0a841548c76828f11540a391169a9737346a551118ba6542a6e6c0b30ced352e13d91ab202a119433b8fc723ea32846a58029008a0c5418983fd076604bc039873d0e9237340475015ab1646ac66b4dcd862e0c541508c7704ca0aa413d8d689a5b179ca854ce5854253c2639c2cd2a1519deac38ce518e619dc16780472b163612672cce50cee0b3cac38c73008e0c5c18982751a5a562c69c80351b9a1d1441e825b042a15ac8fd8cb31b1937366398d2d0cee0b3cac380472b1634e48e184491a2a339413a807724d604bc6718cee9a5b31cc6598ce50cee0b3cac38c73008e562c68a941b0e7e1fb46c684632a8a3652672cc73261a19dc1679587008e562c6444cb3862e0c549454c73a61a19dc18b831518e60a846598c6b055241cc6544cb3ab0e19dc6728cb719ae09d469687ed0e7e01dc935812f2a3e32ca696cce5274e32da672cc730542561c33b8317062a0aa463b827520e6542c69685d3088211346e6807524d600046728d049b9b119403587450e7e20f43f6860127ee11e43728dc30a92149428f812f094e44446c64c77862e0c548398dcc98e719dc167886f04de31cc63b8cb7202a3e4a7f7c7ed0fd61cfc3a48fee98ef31dca5b93dd18e531de33b82cf10de09bc6398c770aa2336263bc46518ee3fbc04887450e7e1e6c3f682dd2b23066c23c4c778e961d443a4873f0f361fac03b82dd033e11e2639d30d18ee31ac2328c7301221d243f5959108f131ce635815f18e556660258f86ab2718f42e7558f88a6163c30a558d84de4bf2ac3c28925fb0c5c18a92fca1f70a6c2c890faa18b431413653ad88c24442986c677059e343c019804b014a412c97fc2870105436621692cc9a1f0a1c4374cbb88c24c325a2c28310dd28d6041844121b121be19c8337062e0c54132826b0bda0b323f8c317062a4bfa33bcb451a1e19dcac787f110de31acacf8cbb016219d43328cd724a6330c2d0842d0aee28d2437c7f110de1fb49d3c461264e4fdcac68cd290df1fc466b873f258a34c465d47f188ca1fc443793a704de01148fe930b000600a490991f51a72405c6a353a790de1fc4690c1331a13057c67fd4db00ed21be43780450fe21194684873d0e9233fc0464d09a75a01dc097951e99ff1fc4985886f008a348467293ad0e7e405c3f684652b253396232951f025e01dc39e873f0e921fb4684808c90df01143f88465062e0c541378ce519fe547c8fa812f1a96099401482a110de01ca672c26f04ee47d4672951f02a2556c6a34d0982ba4e9c9fb8d08a8d70a8413253ad99fe4b146988ce4a74f0c5418c93a6a527050480dd46b00e51fc63f8901b2526561c02284650e9202340ae959f2b3233fc9d687ed0f963394a27925319dd567e14791f4ab330c5418c812d087e4942ac9d3f719f5561e3f5929320361fc4ac393ad816233ec97a915f19dd4a4eaca901b8fe21194639901b25261fac80b93771911406e2328c992b3649e23f8c4652b261fc46508c99026a137c80d880d10fa32b23f8c15f08ca566405c959f275a1dbc3f8559f82be4a4c3e480b105263f1c8fa8d7f289e351aacec46527ed566e3a487eb27ed56666dd959788ca02e40229212ab27564cacac45924a1564e0af9519195249e43a495910fd64ecaa8cc317062a5462ac8c5511959563eac28b44ab1b10b480b8cc2a0371d247c68da698e7057418a8319203631caa8fc4f319c5536e949873ca4cf16d42694d21862a0c640ae815f203633ba684c3150632406c67d46779a122d149298d15085a02c4332867724ce348425694da9a13343c65b8b4518ee547c6848d14ab0b0c5c18a827f25f934c613c91f49a1346ac693803704be495c68492c50e863edc39e87490e8a20f413b8317062a34c42b591fb1a5a545e7c99091854241ca698d0171a4246ac6939031091e34c4848854b2a2d495e18b831324ad547e63b930b885a05fa8fac2552a3d42460978143026e34848488cdc9a1f3e945a2d1f51ac62d142a48d0f08c24c2c6aa9547009632f4ac287f508f1561618a83192b094c2e230842d23ea358c9858d0ea1db13cc876558b8096551aac2c7530ee2369c93c8ceb2b07057480d51f58aae2d12193c32706e92d166878b45190656148fa87ed296f118423c4b45968a52dc0ac8459222d52de6878d630a9a2d143328677296e35542568499147d52de6878317063210047e6803b0046053401f8ceb0172012c65e846524252d166878b45296e029465e84650066358c2a69583007e561c67595898172484aac3c4f3029a338aac1cd630cca19dcaa390491aaa12b424c8996a96f2d146b18d0f016a320c025954720563552848c4ed19c52d1668784e7168a320cac1901708ae1bfc6aa851f0a4a10b4a5b4b4589ce19d4332815923ca11642928ce3212234d437f8ceb1aaa35cc6b485a1026215442bb8b44ab0b15446b95583816a011c80b8d5499d316346744007800e4c62ac0c835101a17fc285856b2aff123c20d557d8d4219e2abdc13f1c4555e60fa81f123f5) (q (ReplayFast.packedGroup 6 0x1cb41b985d31b450e1e0a78f41160a3d2477783870ef93d4e0ae9536870f0e1c0a78f411ae635d47a7c03b1ab7571c22a846d24f92c1680b8f4e952354f49d943879dde3d247aa8463029e3d048c093991f0a3d3c247813f070d1df670f845f88c2556a1c3c56b0a9a163c7a993b30fda511ca54826f1d720534a3b41d1a16a37320aac44d2299053e0e88f4f08be0e1c0ac814f1d7207447a7845f070e11647778f49005e445c0528e7509ce10b42ab8521091e4a3c9c8414f82aa3d240e88f4f08be0e1c3be8e7508ca053c2768459005e2a442a490750a412a467a481d11e9e117c1c3877d1cea4db43f687cb265e123c9b54a6794ce03345484a6794ce0344582445f83a23d3c22f8eb90296356c73a80ab02de3c6608491d49ab73d2421681d11e9e3d2422f8eb902e2446470f84ed029605b46b98d7502121574a398f53224e437478c910104de00d47dd931b0032096222fc1d11e9e446470f8f49005e04dc4368e7500e61cfc3f6937883a3117c0e88eef02aa293c3e787cd1f6e1fbc7a4943f0a9a39d4a6b92651d7107467a4842d08be02bc019855b021245e40e88eb902e6425a0e8cd5b02ba054c0e852f984ee5472386d14125f2535a22fce1f02aa46d21c3ce1f1dde04f40aa93951e910b2e254924a82ab10b47a44147a3563d4c80b8f4f006e10046b98d75216245cc22784170ad6117c236846f091e051c7a486531eaa39d416582510b8605541c3870d0a6e490c26a41558a92156c77794a927ee3ae43f687eb288e1d2413781551f250e1e7a98f550baa3d247a78d731aea150425a84bd22020e1c37186e50bfa20d48288eb9025a04a484a9179029202d2165c0371ae635d41ee82cb24ce0cc498d84c7097a1502aeac447088211342a385430972105a165c037080235cc6ba82cb088e1104aea42cb806e35cc6ba82cb088a10fc93e42cb86760f741658f5508ce405c7a791ab006e1004af290b1089e105c2c1846f0b62194c73a85cf008a131425d8541030e05f475c95891ddd579619d83dd05963d548d58d750876194c87e95e507be151c25f8542abcb579473a95e783165332af2d1ab1ea63d2422a8e1f202e3d3c976873d0e9241441bd92791d72577e136815d2bc10f761658f5523563d4c80b8f4f006e35cc6ba95df07ba0f8c1f0870d22e610fc22084551e92387c976873d20a23ae4af1c26d2bc3007409655df85963d5423391ab006e35cc6ba87110cda1b74370865324ce0cc498d81091dde577c26485cf0c7a08b413655dfa02e3d3c9cc8f492ab6387a933d24321fa1b0c98d42cba02e3d3c01b8d731aea11b4ae3927d08aa0b2c7a48e1f0e121c3c23093cb25da1cf439f87490faa1fb4aef924328be4c6c00c803f00961b0c73a80b51f26156c15084d724ce104c8d1862f0ad1577e6ba8d731e920cc498d810927ee3bba9e5c06700c64556027924285973d2422a8e1f202e3d3c220843f059645549e587d68597405c7a7803708da35cc6ba82a12bba39d402582cb0592550ca2f8099220212d42a355dda79a3e4a8aac461202e3d3c23686450c9216e42d1955b1dde21b4084855b1cea13540229154a4fb100493e9172ab8f1104ae3526788da00dc32286430e121c3c2d185af0b5610ac92191a3095e499c20d4f8785963e1aaedc4f709ea44ba0a3c139027e050c75c8eef028e387a986d30d1ddd57660ae91889fb308741688fd8abaf0f2c7ed5463871218aa125c24b28c54bae13d92eaa97f0b04a5f4dcf8512373a440c46b1101051e0578146a4af00f492b452f879a14ba8c6c1dd231953960be94e4a64b11b49924d6d8bda35b268dc6771a35369663b8da4a2d304e48b450b9805a42e2894c02d225145662369158a75f4cc49d75237802248daaead25922e5574e230959b1f115746260854690a31d243ea8850a01b191431f82a10b464032a16c46b285a1cf495980010006484aae7c2c7030a5332ae6c42d21b9436e05290daab9740540528fcaab431fb4ad087ea99d3160467455c985161872054c0a9008d571e2f59172a13b0a8484e55c58fda13ec9d95425907a5092813d1fb204e3e2298bc5d5262d410e1f290428b17162c8d1550784ee541a6b6c27b1ad9570e01b8060a2f300448bc50d78502435a81dc31306c240eaae0c409142156fe0148074ab7b0e94addc38f04d55346a688212ab7318dcadbc3e10e2156d6008801700c556ce00c801300c556c624c89eea35346a4a0d55af84e209d479655adab52046a632c3d904d5318e631871b0e423192ad5c0451bb15476015951d00f156a613b82751e1d467e015919f0821569e08d8e1504e63822ad2c28728ed1df6052877ca45f139c253922eab470a7c9b055a18ed61d246d3559f8e923ea2a8dc04b2a35547e015806b09be1eb439e83e6a96f06142a153dd84ea509c3a28743107a3edc8b5843718fd4e460af9278a63b01dc3a28743107a3edc8a7d14f0c0505fe7d2817ea61303849da9390a41f0c7c95b824281d703a4075809c8bc7178c2b44dcd880211448b84dbb813e0f7c04e4d85806a483c032452f8da20dd2295c52f0a56113a1f3c13b00e503c62a783e68187122c07880c29a9719dc6bc41198ed6046266bc34f23b531deac38c76994304242674c779a9619dc6c2901519ae373465091191b7610b49358d6918ee4c74984874aa4d7) (ReplayFast.packedGroup 6 0xe841c583a306c6187c2a289f325de09d413b813d1dd244dc76e454586c60e8c1c5839f17f6049430f949b144e151451c8a4514b610242fd8a408a8b19fc1b183a307160e7c5fd81250c3e01c4a4d8a270ff209d413b85fb2bd6291c52c85450cb60be435e835b141515164fe85451e751fe609281cb07160e7ca4d8a270742290497793668c3f072c50d8a0f142e2874508867f08122eb43898a1f143213047f48a1305f211f4502849f06b61fe4a03412597f60e7c1d0838b074604945688a1b142e287450a871f0c3e57c2092c3a10746280c09249ff967e2c5c59e9531286a187ea14861e93fb56bc789432784aa28fa092d49b144e0e7c1c589ff148209dc092841b2bea44dc78e41258716526c4ff832717f60e841d18011024a40c475e8a0113fa3d8a520cf5f08361054514c01327d90c9e4ff8bfb2936289c1c583a306c606cc1ea832720623d7a193c277064e17ec52d8a4714b219fc32d941d06b60ffc17c8a0a8cb7218442d88270ff215fc32d849e864f29345298a4114520c9c52a49ff97f6526c51383a107160e8c9b293672bd627fc0d992ef0bf6294c5208a29064f1c7c33e86cb287621c4435885d0f660c9c9b152efa936289c09e8f0293ff0e7c1d0838b13fe17ec9958129024a1134977532b80e250e24ffca53145227fc38f867d0d960ddc995943aa87350e476655f59ebe09d479d55f3941e285c50689e3142227ec204810f1d792fee34b8363064a00d45ee805d20a52f7634b839f17a1086610c8a3e97a30d8c8dd8324975b287450d95f10d0a21c442e86b8974f2fec2818bf6974b15dc7a24ae7808e3cf2569cf4b04ee414c789422f974a0784117826495a32b9c56895f317b92b46283850517a114065d38ad30a0a14045684ba7974e2eb42818adaab5f56bc71982731c192e960f093e904d52b4e5d28ad2abe7140c5ea55f1943a283450d867d287557be2248022845308a42e855eb948e29542048a3aa9370e7ca4d81cb09960e2c1d183a1098e4c04af595ef0b9957ae1b1825f2bd508ae1e9822aabdf08c413455ebabd60ffaaf6c03326c157ae1e98268abab17442e685ab0ca508a611485c6a9370e841d1852321de0e841d1838b0492149422090d68493113486b41db8492076a516c033207d28ae1e983fe944f0e8c1cf8a2724ca28b4515861706c619441ff83d52935527605a8055014528ae1d1839f144e4994a4e948b14560f54ae851bb84b628fe8678f90945b072c0d9949a94570d8c1d1839f0c2e1944ace4a2787460e7caea861707160bac0ff4a03947e46ea4fec9fd1406043c4f8871f13f1280e516871f144d27f64fe871f140528064fb8a2b021e2802af4c13f1bf5579621e844b0c39526ea4593872936150a8f3c14325da479c06e55d586c60cec08483feab3b072c1ff437787960ddaab5c87110ba1aea40dc81b0aa94fce22193f2aa93217435f553d93de1a044fb5537829e21aca1d553196721c7c59e551d8cfe1a2c59e543395da2b945778ae115d62b243438713029e2164a1b533b8d021a1c5b1487990f24cea7f9cff3261b0d6c10e824296cb0d6c7ec4b5785a24c325a0c71f0e2a2d9259acb41166e10245ab4adf95be2cd459e8b5316c62bf457584090bf60b4479e4adf8d720d6c430885b0f222094121821d15f22bcc57f943515bd504600e826c98a310ecab54c45988a140c2828c48988b31142838c50a71301742e64a5180720a0a51fc12f147e29425d2cba50a0e2eb29c3c43b087e150a9b6c3d3045e49a2947c1b3251d2d3e38c8b6696972d2c5a68713169d4dae5af871316c14cbe28094330de1076e0ed8212a61b08749c4423f843a08fc1ad8681270d4c062209530a5f309e484d52a78b221742947c3d524c5499635883d724d1317e38c871f18bd08f61ad9411047908c61e986b3046249a2931d1310319313e62e8c5b0e2a313a90bc44b004209b28eac5070a0a265a51fc5070a0a28fa8ddca5113e214044f74a5193f2291c2818a50a2f30d6c3ff4ae795ce2bb42808ae4a29f1ed47ed47938f6a1e4a883c43b0c8542d682895489f9317547e4463b889a151c31d95b6a12f44049e5507588c24fda806c7ed26ed3ebe2df84d69eab12a43154f49808a11a48064dbb88ca057c04687490fd656721b6c033014a020a075c4710096441c03080631b7603ac1b64f41972609b251ac2b721a90a0e1418a349ddf096c0848fbb2376433a75cc57725f1089e11382cc9ceb1a8c10b4da388e23eba6bac28b254d0816341926d24c6216a0ffc5e704d10016102800503fd35ce8479025229d2c16330866d0b411df62009283242d159e93c92a5292914be0bb817d04310f762f0846d23890e1e1cb861c829f1ecc2974147829e3d045828da31c3e053c7a08037070e35cc6ba877d1d72552c73a8f4908c24bb439e87d50ab613cc0b98045028e40c420c843b08a64c04a1e8543095e12ec21583dd0b4644042e388490ca5051e3be8eb9070e05cc0a78f41006e35cc6ba8eef028e159caea86dd2345051e0a78f411dde104c3be8eb9070e05cc27981469ddf1df475c838702e613cc2ad814f1e82042401b841709ae10ec2e183dd0a851df67a48387029e3d04aa58e751b46387c013806b08c24bb439e87491f260114150877c9b470e1c0a78f41015e063c986477d9f1a137c05c91430f5a))))) (q (q (q (ReplayFast.packedGroup 6 0x2b6456d8acf15ba21c435c40598cb6051c4388b6316462b647ee821d0f721e5415682af0112188405a865300b240fa438c87115b61c4c56e487190e22c9459f8b67267629344fd48718cfa1c4c593878193f6514c7ee465b96ba2b5c9b582d1028d08a617e8b5d16be2b5c3c089fb10b21ecc7ee8b20829f01541cf83a107160e8c1b1822913c644cc0e58ac915c22bb457583ff07ae2bbc389814f0cb521ae1e982e907fd1b461e982eb07fd08a62638055073e0e2c1d1836304522f845c68be517aa2ef450e868103960bf41ff8fe907aa2fa45b786d1142108a602a839f140608a45ef886b09822f62435c055073e0d8c1c58bbb0d96072c43883d510d60ffa438cb6d06ee1edc401939a90d70bf450d42299406072c1cf838b06c608a45dc8b8710d62efc7f482fd141921ae38986c710e108a6501839f06c61b2c1148b8b140a2e3c38992d310f221aa502c1cb1fd20bf450242298d961a1c1148a1186ee1edc42e89fb86b61af2114c39f06c627ec1148a1093f7072c1cf836307ae14c41ff8b6b05fa27ea508c1cb17c62dc41ea83ff05fa287a438c87125a5280e2638055073e0e2c5c48bd3176e0d6c3658a1117ae1c4c5018a1502724b5250ad5490f6d2846263838b073e2edc186805517a61a9c93284c10a62086c5e78b6907960ddc07293369407131c1c5839f176e01545e9867d287621c6aa4887093ff082c04247818d0219f462546b9829e216433e86b88d7f0f241ba465b90b21afa02ac3630cb602147f3820b0996130c3c0805513fe3fa41ff83d50a812806017914b093253f24ffc6af07e60ba493485b51f9d27ce509957b1bf510568dc84151bde04c46ff4781841a082c357839f0716018c9b6909a8cb7130c265808506c63f9c1c581b3206a435a32bc6df1f55187e6f581391c45140670f86eb1c35093608783cb045703940b387790eee200c3da84b10cae0dda042c39f010a08ac3518bd083b700d40ed407f807201fa115c08521de017402c9052843304fc7fd41a7887e10ec1ea83d70a8d04967198e230aee3832042c12529360e7c1d0822b034e40c411885011c46196c10c878107420e7c1158363010a08c4a4d81250a0240c47118dff17ba0e2c1d18a1516a62d545a88e370e262cd49328fe9049a0bac52242198f020e841cf822b0462526c0928501193a289c18983d50c3e386410c95ae8f03526c1d0839f045604942809031034e285c1188e230cb715dc8dd8e0c8a0308ac1d0839f07461404500461f87420e2c1b1861f1f4a00449474501810a08ac1d0839f046240c40d3812507461404af595e913f114062fd86eb1c0a04fc4f94415827e3fb2042c22b07420e8c0e58a0307ea06cc1fe81cb04560494a4d8a27073e0e841c583630626021432d8e19193a56bc84d90d726ae111c22685f10e22150a042c1b304560494a4d839f07420e2c04285011c46106c20a8011087e28344f189fb0256043c6f74501941e570450b40859f9a02120d3c22b024a526c51381a703961402042c07f010a004421f812b2be514061cf83a107160e8c280865b80fe28a40424501940638ca0d3c22b024a526c513839f07420e2c1d183e501f60c6c8188bdd046238047198e250cb600bc24c813f167603744ff87590a921e0440881a729ae05748538df0846300cc03f422b86c6071c02e805900aa0e841cf8a272936049481882310a0208ac32dce011c66389424c813f15c914061b1805900ba14041188363038e015402c903100ba0494a4d8a2707420e2c1d183e501f60c6c1158e011c66389424c802f027e2cec06e89ff0eb215243c081ac84570e7c1d08087088210f41c5905304d209ac192801d0cbe08aa318c49915c908c61b1805900ba08c4280c69720a60c92118c363038e0164818805d024a526c513839f07420e2c1d185cd0ba208c417e8fe90c622844523865b188a14042fd81f3148219fc5ab8ba69483315c2818c4c8cb7196c5298a41189e311c60f8c5d0d0e54da520c67d14822ea45cb8c5f0d7250a4a1d4a418cfa0d6c35e885b104a29045fc8bef18be50ea529cc4918b62ebc5fe86811481196e2fd865b18822ec45ff8c4d05a2102479d465b8cfe196c8758b9917661ae4526c14f10b1196e33f81f306b62d5c35e8bf717e6102432d4a47948a54742fd8b4d16c62d9c56d871903e62b7a522cad516a62d5457c867d148308741688ff494230e7c1d0838b07462b447f483ff07aa28446ff9433142b04c48538dee94230ffc1ea8fe9270e021a318c2fd038e3fa402c959d0ca60f54a668631016a574421f808684531a1c28386cb06b61c4ca154125a936289c1cf83a107160e8c1b18bfb024a071c114805d2062174417e8a109427050c09e8ef294233fa4a19814300e204f47798545a02a02d2114c54517f6049451380fb06360174818805904524e048298027142609c45088f3c9427009c5088f1e84530d8c02c805d01f60c6c13a82770452414c0138f0f142312648f34a0b804e479a114c313045115165fd81252936289c02e805900e2174417e8ad320a656ba114c3f305fa08a2092c3a307420e7c2a28a01024a072c2a48a2707ca03ec8188027028627e44f9936700e617ec3a190c31de9280650e89e30a0e28423fcc3d507a6454a30fc39f06260fcc19383250cbe093c9e54545824a072c5fd949b073e) (ReplayFast.packedGroup 6 0x14a415282a30bae03942d488310f6208ec002834b05c12b261438fc694ab29046f28ce119ba295493a8e3e94ab01141938e9505524b2c74c4a41948200a4a758e989483290474b842d1d31290674c83271d2a506c230873f0fda405c23c8a411d350c9e74c8a551d2e0c9c6f28a4d885a05fa193ce9914aa3a5c12f83271d263e9471f806d24c202c40198e9d0aee10b4a2787d10f921f3441e87ef159209bc041823108b204bc1818e9b1d3e17e45264ac99d320c9c74992611d3a295474b80b1085a52ec74f8a5b9f4645da52ad253202e3a6c6f283271d2646ac74e8277005201d439f87ed1d323e9471f846514a7290423c4327864e4b1c74b43279f4a3a64193930b1bc90c9e0588fc508b23a6ca3e8e97231e04bc1478255006a0c9c500d5b300ce15ac10780fb06362802526c463257a4c62523c7c9148b11b48a64a418a963a823e2d2e301390fc61ae867d2855067e0cf85050f8a0fc2514c3df230d289e344831e943f13c429e4a1d81c6040250dc69706ca0c9207bc0f72685285e0738054942b118c20e4a119422013c02694c0942301840318251020528162b5914a90e3175423587e88ceb1ae433a866500ae561469885a110e21884020833904be5182438c0572a32015c9358dac8d73054c02b4319891e40c20a9c1531f4a445480b8315063219dc68d8ccb1b3a009c959873d0e9247f493c958319e90ece18a831909e64e5a18bc1c11861054e93592531921015e02b8d35006a357418b83150626096c5019257041e15ac6aa826f085a00bc20787d30e8e054c35c828280af0ecc6b7805704de0ce419b8317062a0c64438874b140a28446aa958b197a0b3493c815d04da1104226812d19d63574858856b202e42d46b14a11876635bc43887ed08ce4ddc6ae4a0598ee3572438c73f00ae09bcadf828719051ae60578a0487671ae4ac58cbd0766320c014805704de0c5c18a80750e7a1d24a8b46b98766320c014805704de35546ae815318ee1d043e6944e87670a1c02b415380ea320a02bd2fd1aba19dc1d980571906054ca3b40579ad201041898277005201d43a2883d0d72015c0fa8bb480af35a413b83b3008228645c580572a8d1ae68fd86b91add21be0dc809c876721bc6aa4041876621c4020826f0d72194a437c04710dd281633b8d5c90e3563402043b3ab0a36941d9804104de0c5c18a926b1a7e09dc64893ed24a10ece020826f23e909263388665062a0c4c1da83b302ae1c02020ca0500820924648827d008228141248c91016200cc18b831527da020a124ca05008209246988d3e8493092402095851b4a175418b8315062600a413d826505d621c2506c4fb1f39281633b911500810926020825f049236b433b80410166459433b49ff973643ac38b87210e4631624f2c713130121fe10f920e878f183c389897e808309244f289fe800f118c2ea8835101620cc41f879d0e920aa44408fa905ba50841e3800700821b3c43f4a03806a4cc24ffc9ff1996561c32d49ff84920ce419b8089059a34b432949f9808a567a4f8cf850e9615ac92e49e598ee21e62f9865290e3542482747f9808a1e0623482a922dd1df6453871b11451ae6659886e8cb74054ac58d788b3342448b74249849200d412d831706260a0410742498c96193c12480331a1e405402591af2b1602946a5904b00c206bc88b42498c9e0c5c18a85ed20e632cc15082490b3232b46358461008a3e4c9658749085a1fac6448479202e152c64c4599a02232d4230873d0e7e1d243f68f9308f23364661854b1b9a334a124cd5d192234fc8d48cca847b1d1402c883d091e4fac302420d879e03843d341a78b321df20a7c54b0a9e3bc2042c4410be245ca02ac10900a901fea018e2480ab08f402a405980564064208405584920e7c1c5865b06c60e841cf824900fe0154042820d13fe0e2c18980592262005c7c8405980c64f2c027814f034d01561b18249010a08344ff805907420e2c02a84bd047a1ae403195b5251e013c93285408cb70f4c84d423d86c608f412444cd8806100421e8525095908f61c5839f0cb501561b18249073e0e2c32d8054840f083410386a1062643cc9f495ef077d01561248085041a27fc02c8055062608f41e984cd0d6a4f2a11ec24903ca27fc02c8055073e0e841d1823c8d733e943fc83fe847b27944f089f92a7a27dc4f889e305a2087438f823c877f1b8c850424986c63f9c0424059810a082c02c414f826e04f46704059877e0d8c1c580851fce09241b183a1073e072c26080851fce08340a78059082a0e2c09595b50cb721ac84d43bf87160e841b180851fce131c1d1930121ad08a632885a0834f54e40988c78829f08c40588087034e0ffa02cc059029e0e8402a8363039621ac4fb414f87420d8c0e580590da22b5c1d183a103960d8c02c86d116be0e8c1d080550396131c1b183d307fe1b441c5814f056249920a7c22926d650dc590885b16c20f348a740598742016456583a307422bfc1c58af30d96015457e867d03960d8c4fd88590f66053c16783ff077e0dd20a7c3a100aa2bf41d18aff0cfa3fd41d183a115fe086c10f926515f62c04359871324d20fcc0a34059829e131c02a839f07420e2c1d1836300b108a699d867d167d016602c89e113f254f44fb878113d101660e5822907fe0efc1eb805905a2)) (q (ReplayFast.packedGroup 6 0x119408e873f20190476a0d811d1d5512962758b9716e204f409b8327004e04bc2ac84a5202e33bc67893a50e7a1d2443684e71c8a3e2493c8ec102ba53942369003287a0fec8808347224252fa252cc771a02129475f4b8fa5ee4e92275c13d026e0c9c0138b71172e19d45c78e43025e3ad423284eb1d5e2e9c39f87ed17352e9e9628ea3023b04747774b9b826e2dc45cb8b8f26f2390a275cced094a442c2a48ea325ee4b12252c451006e42c420b85830b26129427594130a492e3e80a8b8e82eb05d4a2c4b998c964b225cbc13d026e0c9ca408b70971f405c7574b71826e050c5c68b711d652e3609b813d222a0c9a5b8c143026e04bc09e832700e23b1467e8cfb004e2dc4a1c8275274a1d1439e873f0f361d243f68b871d7a00dc23084790a920424aa58e4924f2057480183e507f60fd4170823726352e1e13a8cb496e32dc48cd8ea896e346ac75e8b6f84e232d25b6c28928852da622b86ff16ce1494202844516a12d9e8e492290942504a5b0c28120fd2d5614493c896a30a242f38fb1164e54825a6d12f26292cfe32692c896772cec5e2871317852cee38d871717c92cd65f48bc70e422f9a593c4e9088a33a21eed28307b92c5eadd808695df0f4c1364add95ba3952575cadb0c352b765778add0802394c5758e4f006240da580cadb053e5792577cadd0802394c5758e4f006232e465b856b0aee396472a846115b6579414f826f1a1a374a575caef080a100c65c8cb70b2a2baa57cc39504d52bbe010801515de096c191821495df10142018cb9196e2baa576cadb05365792575c4f50cf12b8625685951ce92b7e307897a95bb1004729842d1ca92b6e37a86fb21412b66405911e94a7078415f944294570a2c22d85e70c3a47b41ce91e294230534149947690af088c311900a8fdf0f2c81081670ef71dec3dd476d8292373a046c465011a4a94a1f463ba11e1f7c95f850c860709f4181415588da1f240aa876887ef193c12f80b307ee2842000c27523f620d441f87490e8e3ea400093a486771b2c1bb4259a19211e208cc1190e95025e04b8edf04de0f9c700833b1dea096472c9095064e57b477e863b1e051da621687c90f9a4c0c3f78549292918ee018806f017204e424c8045085a293c3e487cf0e5a1d6c2cfc1eb01b50cee76f82591cb24254193947702b23c0c0168efd08ca00ec22a8d271a5245cc2f88283808a45a212cc2cf008e3bd4117c45506d9030e133826903c60e048d1409787ce380413781dd0072030c12c8096818713d40ee8039212a0d0419d828304d609941178447057e0634061863a8507479478181dd0072425419382830eda085a04bc857012e0a0e1b9856b23ca3c0c84a83270b2e3bd48a187692295025e42b91e51e06077401c9095064e349c69482cf04d60994223844b089a17b45148f09012e396416683e10a8e150c0618549004600fc7d4874b211e535c2cb8ef4812f0774135844b04ca00e414184f51a4e34a405480970b3e3bd242bc25b1a9d025ea06809710ad1db609c80b906360dcc1ca914328ee1db477a8759093200bc06d43e784e209d41f38edf0ae609c413a83e71dbe165c77a827507ce047477e44f58be20e0486b43e784e209bc1f3858f059e294c2c88edb09ea2b640978d0b25fa179c2c685810cf20e0437a826907760ee41af8a2a95b315ac6e344f58ad62b641bf84f5018204ac0978dc695b315aca878dc694a7164476c4857817e008a1f3c26f04e244b42f3919b1dba0f9c30e84531db63b6401588570fda1cfc039812f25e6334242bcee30a9652521f3c26f04e244b48cd8edd25fa179c37286f50df6215c9d883e7064d215e8cd827104de44b476e92fd0dea342c37d86e50bce009c0a183e7064e0dfc135801d03c60ad40ae82a100e61cf43a481851c9e02442328eda87cf050c0138d0b09be0f9c39e87431f1a3edc8a1850f06e6123c135879d803a078c42b43278f3a09bc56c8e9915b63a5c1938e9d23363a4c01895ed1d3612646d58ad91d320c9c74e8a411c7e119456d94c71d2d0c9e56c879d064e3a541398a531d252b6e56c879d064e3a5483c91ab1d2609cc74e4ad98f3a0c9c74a8de504e209d4749919b1d39162e7c2858b27312b5e19782cc95ab0a84523c28b28851e763ce8e93148e294e83c8e971d32572c2308e3f15a20c9c74a8f931f120a8484f8e9e948f1e747498de5148e3a5c8858e991d36105423080770e7e1fb45294a5589f64c5a523ccb51d311e7674c879d1d3a291c21691ab1d2d291e52395731bc9291e3ce8e9d08b6295474f8a471aea3a5a523ca471c7e1e745208e9c948f10b4018879d1d3a116c52a8e9f0bc2192c5238ad3881e15ac14591a4948f10b45234a558f3a3a741938e9523563a5c52a8e3f08d60aa40228e9926b22b46952937694ab1e7474e91ab1d2e290474c8cb51bc9290622d888185160db23ceca55148237946708cdd1d321e7474f842d1e9e3a5a3cece99148237941938e9519b62b440528e3f000e49348fd92871d2d001e1548835107e20f4003880b0f3a1fcc44082dd0e3a4eca568ce9914aa2b442168e9695a329045648de494ab0c9c74a8a551d2e4b3474c4a559d3229545208de508aa42c42b583271d2a336c66f84611592029423b8e3f0fda1fcc3f58045204a1e1c3cd87490faa4b2c2ff927926e2) (q (ReplayFast.packedGroup 6 0x73408086350a7e1c24316863707ae0e7c1c683a5074e067443183fb0d6201042918a65206601f422e85ef0cf212dc536d52f068d29963089032820322c417e83d7073e0e341d283a7033a11cc32a886314f21c4433786610d8a1b740808a7514c6297434486530be61844a40844f0a6e29ac8d584ad14ca29a2080c3d70e221b7436286610cde22c417e839f071a0e941d3819d08e61954431810115722c4c32985f30c161844a408b0d089e1a1429b8b09235629942568b0694cb4cbc9cd410185fa0f5c1cf83a50caa1c443378661103604045788653290246ac06884ad15e904061eb87110dba1b1445882fd073e0e341d283a7033a11cc32a8863069e063c3298611089e14dc53281010db2038c55f4a658ebe251e1e4927691630bf41eb839f074a06742398655039a063c1868a79116229b45608b0b103603841a78af701a22ce4080875f0d762d1c31787110ca619bc330948111a746ac25648b1928e0674458810f05fa0f5c1cf838d074a0e9c239865510c604a40e6818f14f22ac4365833b0f761dcc53f84a500fa05144698a6494ff0f5c96786dd089e1fbc29b80e51559299603e86111be1251e1cf83a7033a19540e688b101c2043c0c780cb182223b636587ee91a71bac6fa48b185fa0f5c1cf84730caa073453c8be714fd218e0e682fd07ae29e443187110cc21b14266818f1162210447888b91167043c5f748b19152234443cc0d111b1218e21e844321e1210606980cd1161195614382fd08e602d43b086372b3111ce1d2838d07ae0bf40da83ff066611cc32a9263003e14d4819807d0169134625284d11bf52096460881d8196239232ac473012a0f5c17e838d036a0ffc31b86b129620d9c198804128bd14ee346852b83ea483a268c1311bd511ce0da83d705fa0ffc1b58a79074e0e9438885310a5614d429c8661099a13420cec3d705fa11cc0da83ff0662067431b80990599067629d8473036a0f5c17e83ff06ce29e41d383a5071a0e7c32a819c8cb30074839465585fa0f5c2398a79074a0e341cf87090a5622cc4a380cb11a5067638885350a6214e40ce8a8f1166299454490330c22213406981e503ea2a5c54e90a50d3e104c2d0419d8cb22c0c600819d0ca91966065862f163e2c642108b148a770f5c17e8473036a0ffc1b58a79074a0e341cf8bf28a571b7436f82fd0a762f7a239c3a5071a0e7c239852b0cb22c8c603481b85fa18dc3b0c2890ca51aee3558bdc8cb314ac1d383a5071a0e7c32c86bb01c22dcc0658aba8d770dac2e285bf05fa3fa40e6818f07ae1aec5c88b031812300460183590a0a1a14080875f0ec220ac41288410c421c4436288790de11aee40d86bb0d1a1a24610481b81962b3a35dc34f043e483c0fa80cb163919662dc8bd3180914ae23982fd07ae29e41c68aa10a5616e454f452b871a0bf41eb8a79073e11cc55083a5152a1964532852b151d196625d8421153114ae0698a9688e70bf41eb8a79074e0e941c6839f0d7656e438886210c5e14ac0c781cd0cb22a3c5328aa3151a2a7c54d83510e3e088c2398bf68cb31a9c1ae865516062c7c55d8bd715e519561ae80cb1812206c600452b87ae0bf453c86bb0e2218bcadc83a7074a0e341cf83ff06920d9c32a8659103a14ac43188ec8cb31a9c5658b9116e62c0c6048beb1802038433e821d079e2fdc38f865924fd2b2e353830b01962c9458f8abb16362bcc565871f041a21649364bdd8446083232ac62f0c422a3c4598a6515462a3454f8a89043a14ac54d8bf70e3e11ce32a926d08e616a2295c62d0a5601f4acc80b494f3071c7cf46bb871a0e7c35d835106ba2a3a35dc66d074e0e941c682fd07ae0e7c35d81cd07fe0cc41b38be3103a29e45448a8f11661b7c42681e503ea2a74069860b160a2a5c3298413206529e643180cb16e5218e0c880e101962f74604481d9606299458f8abb159e087c341830b0d4e1af4426885903ea083458e8af30c164f8235dc6c5074e0e941c6839f103a2fdc5328abb03321b141d383a5071a0e7c53c881d17ee2c0c5928a650d061c7c07088630d752fde5fb8a8f15461a0c38f850528552fde0658c0907e31c7c28283f0903b0e941c6839f18022c6c0658a9a84871e44121481b8cfa1c7c282881b0d79155640e855497e7301c5508b2381962c8a5f7c0e10fdd2a0e0658a829597087c1118aca97d303849da4be781962de25f1c62f0b612f7e22786110ca52f5e1118bd697bb19f45ecc8630d792f5e18592d710b2032c1068af294f32dcc55d80cb14f12f56018900097a7032c58f4bd180224a425e7d259217d2f1e2298416978b1194ad08478848b0f0c10e835304892e5e375854b172d2f0e26b84cf0d824ea25dfc39904d92ef6a5f945e977708247e84b3b896a440259acb3b16692ee635a9284976f152ca12917e97672c9c6d14bb184e215dc02c4baf80564e925d6c29b2a992ea63288616974f11949944b97a0d62e3a5c6c4f527752da66298c550e4230a2252cb71027a04dc1938027025e04745c6855d19ee33d45b490171d7604247588ec7094a011c13a87450e7a1d04723883d0e921f345cd8ea71f76006401f8fa91f263b2415085ed0502099a5c3c1c900c9129675893a51d8d04765c6813d026e0c9c5cb84eb094a011c5c3811c973715dc93d8605091e52e208ec0271c96) (ReplayFast.packedGroup 6 0x2994225843d088629dc53a8a6b195a32bc71e8a5d14fe384c01892cd081e103471d856b091e192c8a68f490c2a1fac36a949521421524348938e94ff011453a844b259629f615093c294eb0e1c53a88ec94f742747c94a7788d629840a3838714ca23b47c487490fd64ddc53ac0af1c610e1e47680b3070e29942258449087a0084221814714ea29dc09792e70e7a1d247c98f8905423dd4845839904cd29de53a8109070e0114234814714ca00ac2258449087a00842218a7725ce3e3c39e815d0e923e4c7c482a11eea422c133855b071a074a53bca751b6636dc4768449087a101400f84a50286049c7b781b716cd29d60848a65070e4dbc53a842d019a22da53ac42d08d200ac8004a7381a222f208ec44b087a110c855811c870f23b40558a61028e0e1c532802b1d0e39ac230842d14df09c4686438791da0e1c0558e86870f23b40598a65196a051c5328275070e011c747438784de112c010826b0b22112c21e8021002a0e1c10b4a6594ca042400d8fba94d702bc4764a65880223b453280af1c5129962008f2314c2051c7ae88ed0896112421e8021002a006c221941b04e200a43a2873d01561e6c3a48e7f1f2649e47c482a102ba3da484582670212019411b8ba705c215241f28a638732400a530c0b311d9297e225843d052a2baa52ec44908861da22bcc1030af128f60a3843d002a493a4a3c1092625017e11b80fb00bd23b600a801b200923366db8403171a2bb2458cfb90a1d218e2348f8e90bb11bc85641a788a6069a40dc33320391fbe6f681391c551ef62f3837f05121e9eaf0826a8f1f00841354775803e1d7e093839902591cbe1bf828925e11b7e7c492a526f518ee31d87ec8d774bec8a5468f9a6e480a1eec3dd08a6106229bd411025514ae9cc8f85091e15ac826850e8a130b142f6837b04d912de1c495e128c5121601b93ca88e74094847854b0dd614248b543f186ce0be47f443c983ba0a04a114097812e3baa172c9430e422502115c4f308de52da050c3d507a60282076c0e1078a1e9a074c0ed01d22aa41d2839f045503b61e480ec85a30f4c17283fe81db0dac0768bcd01d22aa45d18359187e16fc36885b918722fd461d81f31fb20b442af878f1886206434285fb0af9089634481f1044a0c7a168c3a9074608ae1158b36844b4adc112422b81963032076c0e9155228f40da8b8103822cdc0c780cb181a0e2c60e83cb021e08ac0668c35097630ca074c4cb05a2303402a80e901da1502168c4c905a20d345d1805d14790b461688c390b7e30fa168cc3305a22e8c1e4c5c5187d0b46347852b043e30ec2dc8c3e849b01ec05a422585a250c20cec4e70a49033e9a5807680fb0f5c32a807d0a661b7c388862f08e60e941d3843f205e13cc0e6818f033a0bf453c839f015e033c112824d150229f42108a7a849b043c080824d155a141455742258196089425283c9021e04046fa854b1bd90f265bd8b7708422dd2112cb791822088608780e111d9033e1eb807d0dbe1c4431795b90a6619540e6818f08e6067418682fd14f20e9c1d2839f090a0f245788af714c22adc57f88cd15f60d3c07083cb0d961fbc36c8113019e1d7c3ba87a702d608841128dcb1f250f261eb807d0dbe1c443178655039a11cc0ce82fd14f20e9c1d2839f07922b0c5878b5b168e29bc1a786cb128e18d21e4c19d07920e9403e853307ae1b7c388862f090a19540e6818f08e60c3417e8a79074e0e7c11184b70a6e29d453580e507e20bf41eb8a79074a0e7c531807d0a6619540e6834d2046297a29bc53716161aec1ac902315991aee35d86358ebe1b6229bc0e1069e1aec8ec44b7957e297455c80e319ad121635586ad16850fc639787b52bad01f640d807c820312946f7407d8caa1ac41eb83fb008201f445882fd073e0e341d283a7033a11cc43181cd14f204041f884850b8a4c6c25b86112962194a242c18f0252121429b833b01962ad219dc10f0a0a0cec53287ba8a6f2a0c242c3510d06032c2428a850a0a1c7cab5943a890b032c358804101a6121419d837715561b143888635214a434c29f44858f6e217496b43f187ae0e7c1c683a7031e0fec08086b1008244841d28129096e10ec30886532962188431790a500ca17142e09101090a1b1429b83f1021e0ddc3de87bb09f229963b98145894a05121f8ca7707e22dfa3dec10f06ee1edc42e87bd15263054469c35d28391ef6282871f1da114de5f68c1b182e2df460995d704461ef480544b78a4a12dc29b8635211514de1eb87110ca619bc46944b787ae133c96786dd0a6e113a242c6b12a2619e2080c6b1008219843888635296250f431640df821e1fba03ec8b105fa0f5c1cf838d074a0e9c0ce84730caa218c1fd81cd061a29e43588041020218bc31b84850cf612dc5328a7514c229bc1e486ab044652c403e8a730c5a0d4438f80df24fd29961a780410d6218dc33d862f0c42063c03e94b10c5a037c5ec8b5915fa2b1c355822317d220c4068900b167a1a7c5a9462da2024c6a03ec64b00fa1a542df8523206640c422e44b78cf618dc31786211572298c5898af1161e1b2c11186ab0c5a2fa425b88311622402c2df8b0c8c5b0d743608b10896f0f2c9a386bc890b0e342398655020218d431b81cd0d620104384853f096e1214840407d80fa40ca25bc4730caa)))) (q (q (ReplayFast.packedGroup 6 0xe941c688c9120a1b2c37885050a0e243c262890a957724541b3897a9573070c4514ab78e421c8c4db4ab591821c8445a4ab188960084557c28904cd2ab61e8826c9557246438b891a955307344504aa38d621b548504a278696289a550c44b087a2b6c54fc2890c392a76225844307e20d9c368864895370fc40e083ba9533263c4c88713132524ce1728932952f2a4c48c4a958b86083a547ca8f13952a4e4838721122d2a3e4e4872112f129964b7898f0e42264208ec0430ca20474ac38a5e823b112c21e82950c361abc358811d14c3274c4e7871b12f504761c8811c94bb0bc4450414f829e3d5c2a88ef29253112421e84c90996147a476c9d1139e1c844bd48cd919a26d2467c8a5038626e2466c9d10e3e273a1c3c9d30e36273a08ec44b004209fc13540a993a61c5c4e84043870e02a40218677089210f42028401080623347028d331df2233c783941311ae04bc08e8d370a4d235e03593ac919f010c0548387119a38144768401236a3be2466c387015210044668e2911ae233c71b48d78086100405488cd1c5210b4230900d080202a4714802f195e0e1c33b843d080a007c3e588d6919b010c23083870cee10f42028401002a006c00f88cd1b32009c81e87450e821cfc3cd87590fda11e49fb8a651ec60544aac8ec3091e47f49038e7f01f606847d280651f76051c11b940b1e452336021875f80d61184a7a4043808602a41c3844b087a10042018e311eba36d46d88db71b6623340a3875f111a151456d892f0c3657942b580590d0e340c24a90070c9616cc3628f7512521694a2548cd815238c42008f5d070e3c040158fa51d0e47f4765804508d2112400f813d1ea63e3a3afcdb304e209d479588cd1ee5081601080150036007c98240438ebe02a41028e37070e010c467ce05197638c2102c0a90ebe29746f188cf075610142018caf195a504c0219015040a401c8508d370d821a92102c8cf075602a43af80431c6210b452e8de3070e40544a58405080632bc656941313220e944b785f31c0a1b14102898f14c214542648987034222da530c43d24952976054875f008638c4216802f195e32b421e8405003e297446bc40d091e5562467c0a90ebe0e1c7028043119e37d4718842d0262235a467c405080602a43af8caf195a504c224843d0a4e112c2218a608ebf010c3af88ce951b535c9038199231129868558d3691c3005400d9210919f233c137804326b61cf43a4802b11c247f493c815d0eea32c476548e184de010c9ad873f0fda080c743477588921dd2467c26f070e233c5308f00919f010c3afcfa50512011a021ca8d0802010c5478e7e808709bc54688e10e7e1fb402184011b3236547ae84610ebe233c23c8a65880236641c38ef91b2a10f420285490a9a2d9c7b148cf889600845df475f802a006c2218a648087010c5468401070e3be413784050036110c3af83a5119e39fc0518f830c66238439f87ed1eba118447b959112f5238620080a900ee38a2467ca8d151d1d7e0218a8d070e100477c8449080a006c221801f024e231c761815f1cfe028c7c1863311c5010e5468401015238a41c38ef904de112400d8443008609ec5478e7f0ebe221c4708a93083e233c05188c7152a150c2a48f5d25ee01da54ac3e10a5a23740cc819b115229e446a48cf91c2100404c8539119e23a49f986231ed11d7e2008a8d151e39fc6cc8d95002a006c22183990ebe485c532c0990f891d7e2008a8d151e39fc3af83a508023b0c54680a91c520e1c77c826f004e056c03c87410eb22a542478515240e299447981a111dd2a562008d991b2a10f4202801f2ab11d7e224801f030a1d7a549c8e10842236a547c401008a11a40548e29070e3be4224801f05023c8c01491fd1f1e3d4c761404388022a340548e2904de010c7ae4a8d880202a47148387027a3be2544c4df1f39298605483870802381477c88ed21ba2b7251ec01b08860b8c17a809e81530a1c51e8a6115122a340548e87008a11a41c38f01087a00540439361029a3dbcac48eca951b10f400a92fe95130a2c21e8015010e28f46d98db7070e3c0453095a3029a2c047b78ecb0ad645ec0af836d1d0d2a161ce826a95072be41074a8181a625c253bd23912e1298651e84011eb928f65308147016228f2532c199032e25d23c7c44b0f1d28f651e8a61870e10041678a6514c23be44768a770ca6011c7858add008a4b3496593ff1dc529de1c3840114c23be4230802126ee1fac3a48a771482397253bc04515aa4d62535c15d21c529865358a61080236641c38677088605640a68f6324923b0c2a68bc51cfd29ae00a941f14ca29ac1678653085a11849bb87eb0faa1fcc3cd8047089610f4010801514ee25bc58b8a7f0892007c137807b071a01f416e812b05424fcc2d1852911ae3a3409a8e4c94ff10f400a8083074a020253bc42d112e29ac167842d008e29fc484825b00ba22dc0cb81a10ace29dc7474a7f88c24ddc3f58749085a0b3c02382d505ae3e4c4908e8f053229de9668e6a94d70e1c33b80152b4629ac580856b08c210b453ac02f28f529ae65d8dc894cb263420088ed114210b40528e7f14c205640a68f632b2e3b0a530c43d002a4ff2476c387080210b477c438791da02bc532838711da29ac53080ab1bc529ae057842d1c6129865308147070e) (q (ReplayFast.packedGroup 6 0x1a6c46388d90a5a41ec46d44cd85d6235402184050806133455488e50e3623a447186b114b92aa617588d5099a101420186af11c62976020941293cb352ca0944cd8086112421e852511ce149c39084c511c90d0e4e789d30e26274219dc719139d0ca6224869509990bae19482eb06760d0c0e088a08687112c01083431542112400f89e5024e06d4450433b8652063c1758449003e0e941c683a711c604ac4b389d113ca29fc0da81cd11ee0cec4da49e591c6112421e84010b8e2aa42924329889600844f2826705d60ca417488a093cb0ca41758a5c924b07e44264335887a005404082f1010d0ca61758329074a0e7c1c6833507fe0da457648cb917e032c4ab4335889600845774329802a0084175844b087a2c5c2258401004209ac1c7837f13c90bae225843d004200541758b17050e0bae49283290802010c224801f05d60e941c683a70256134447388e50e2623a403e8afa85d70ca455686d1066a047449282eb0082010c580892d119624bc38993e11261232e20284010806232a556c32905d6006c2218aad01460f541ff833506620d9c57a48cb8752504c4f988ca95eb010400a801b28bd2ab619482eb0892007c57f83a5071a04ac05a8afa924b0ca4225802106d61b4449282f304cd2496194836b0da2112c0108aad07fd0ca619485c5002a006c03181c700c90ca608e804115ea2a8419483fd160224940e6888c960310042258021002a232486b838b280924965508043080a1004201801f125a249446587190e3e24c449786b1282651b42e34aff88965142550c43d002a2a8257ac2f3023a010c1cf83a50ca62bfc0e681cb15e92bfe1c683a70896008457b863704d92bf647388e50e3e237257dc40109a2221a558c401153f171c2ae84d0919356b4ad342eb85e6112c01082eb04cd21be43582668c3f010c225802104ce09ac435863707220dac57b45c796e2187a1a1c39104d50ca622580212b7904762e3811d08062324020864b065221bc55883d3059a0a2457d834315fa5792437c329153e232402085c7023a010c202840315f60e341e895e50b1a3f8457b886f07fe0cd457ec381200d2bee2258021051209aa57bcaf715f626ec38989b895f71c6438f89d895ef27544eb8715136d21be00d8443039a21ba439c38b04d50e1e47988dd12ca22cc45d4329919201042e38387046e1004307860906520e8c3788872953f232402086af15b623242df844b087a2a7a57ac891110a032c44348c9889610f446482890c352bb64ab8adf917e2aae06588e293cb134447148c9870e08dc464832913c92a8604381c1010527962e383a3070e1004495895703e234e443948c9874e171a319c69b0959171e14485c7070e010c48f897b008208dc225840100420ca4135863312ee2a840f98d3a8c67101420185bf0c1216344be897f1fc22792194c021002a4662123c4050c663e0a120c24706520902378d54103e207cc4a9460b931a16fc53245c7870e08dc2bd8401023a171c6ac8d551192010c225843d1dca182caf2861516022bb4137864b1c2a3c3c79f8f390052119c2a893288c17100408e85c71ab23554464838707ca08dc20190070de20e0430546f1870e08dc00a801b00ca010c46483e511da10042658929029e26d22e3c8c907ca0e1c11b811d0086101420080150806006c1f682d70b8e1bc45558adf0b1a3f8430588ed13a21c8c03284cb1369182e2c68591002a006c3058065076a0d8c1924adf880234545504aab87da100468a80a915562bac2df8aa095bb2b544ec871d13712b5639187171375171e2e38386958f1c8c39289d495872adc4ea872513712aae38d8ad5126127261d694bc91930e1c08e80430802171c3788adb1aaa0fb468a46f19ab20fb468c45c7846e15ee00a801b1fc90f1e2658064870f0f1c1c386af2b0e2b6a1c3c3c7156210141c3857b1faa18f42e3457b870e15ec1e38ab10be6010c20286f10082192c7c188c91392263c56d86b5084226aa464c3570e3627144e6867f0abe4dfa378c44b087a186456a89ce870f15ec1e380430c120e1c1e386130b1a112c202802108063f84135457b878e2ac43788043089610f42018907155623242bd86b11faa1b5430c92fd200d15ee4be85f3130225ec38c86090b7625d44bb896f12f219fc2af857b1032216c33f86bd06ba22d421084c112e52aae3788adf078f1bc40218aab15862b1c47685bb14ca2a3c56e897d078e25fc38f897515e714b4578c42112e52b760218aab158e2b0c56e8ad515d7275c38b89d495bb2aac02186f1158e23b42e080410d622a82555cab10de2010c202890712322aac391863d121e244c484852d084224321e3c97d13020f1c4bd4ad58e421c6c4ec860f13a52b3e7eb939a959b010c55b87210e2e14c44eb4acb808625fc4be87130e3e26042988974958f112c21e85c50b861852378c6f115820a24561c44b087a186c2e095e49583112c0108abf872224161d3826a9193112c21e85c50b861862378c4010042005437889150082183c30488ff1222084c1d1890303f221ce69d8ada8de304740218919122a192c37889170e261c7c48d890f07ae1c4429886c50dc214b44758905121a0394439835f12064d2496b48739fd2063c0e280df11911bc648a89190be6112c21e85b90b7e244c30e89110abe1a142bd882710e6) (ReplayFast.packedGroup 6 0x26ec38d89b68ffb1c9438e89d684131e8410447f793a61c744da47a18d5e044c26684050802100c0ab89e48eeb1abc2028403282508260d781150412256c1a5868d15ea24640fa89d10b72272c2af857f10521cd639c831e841306bc08a8113099a010c39182090e6a1e843ba89508f43010c08e8401023606bc2fd8115022613343ba891d03f622423bac40103ea289c0ab87a11db21e441f682408e6b1a1439184f912ae26d425f81f50a2a26a4513899d08fa21a43d14209822a010c3918113099a08244ab89b50a2a2674172c0d1099622fa104c1af0d0a04540218723022613e4266811d0802046c37385c51206243c1858515097e242c48686ad08fa127c3fb87fd0e761ce42b78a26835f045408984cd05d604740218209035e0b9455689c312a61c8c4d885150996108e539899885cb23b454b85c113861c844e04209880a100428b820929f626c439289c08413101420186af155a29744df41af822a044c27c84cd023a010c0d789c312a61c843918689137e27044d88515097e26644d3847d113a127c0fd87fd0de21ce451341af822a0d4c08984cd05d604740218449087a101420085a1160a2ab434f88ed0a3e06bc4ea8aeb12b256e41728225125a228c0fdc1c3119d06be021811d022a2ab4266872112b6231c7f8892e822b044c175811d0086112421e8405080204540d785a1155a1a6434f896f12fa25fc476851f0e2616cc55b8980835f044c26682eb008610142018977129e01040d7897f0a2e25d40fd89070b8a25f438c89810d62504a0fdc2eb12ee06bc4bf811d0802253c08d8041022a044c266840508060ec40fd94130de234ea0d7c11d0802253c08d81150226133417580430bf6247c104897d0e261c7c4c08975084606bc48344238226133408e844b00420bbc0ab8399119e09b446d841f87c218dc113420985d604744a78115022613340d785c5120d06be200811b0bf6247c225802102ae05440ac839915f23b64a9f8ea51c1254448fe87451cc21e6c51e90c51e1d04564a784cd022a0bac4bb811d0802046c0fd89490d1a06bc4aa897c83f70ebc1d5897f0bf6247a0d7c97703ca008400a8949042a4f042dd87a112f2209c468411583ca1334175811507620eac104897f1292241c344834d063e1e7c42d894f12aa27ec4be4115899a0bac2258115035e0e5486b41af92fe010c2258021002a083c2e1897d11da1c4c4c08ac717750456225839d21ad044e26681af08960bac0898a8512fd044e2008043023a2aa454182eb02262ab44bb8115120e07d40f98af2822b17144bd41138802010c08e8aa915061b94175888312fa23b4389811b13021bac57f85bb0b8225e44b789770842107c21185fb0bea25cc48f853907560e643ba88ef1292257c75e81fb03de044c08a873495ff0bac021897d0e3e25d43898981023a100437288ed02362a4c57c897712de16cc55bcab712f12be62fd81f515e7247c1d58948956f0bac5794aa980861b941758405004200542018aa912fa23b435387130cfa1c7c4c0897504b65344549896f0b2a16cc1ad8fe112f2257c10f842112e614e426088ef261222d2554c94f12ab008400a85bf0b8a53424a7c2eb12f522a61d58af8835f13340d788a907562554140894e92ab22a42008043023a1c8437282eb11da25547ef82f511452556021811d08021c8455b83ed15724b424a7c401008604745418723155a253c4da89bf12ae12fc4d481f512aa2452541cf1f0dd63c724aac5bd131a10844e3494f823a2ab402187230802046c3758f1d0b8a2a0c2dc894f03ea243c4898909084212fc486494f92a225544a58421097e253a541c9b10b7226f44c48421097e269a454c11d15062bfc58185c5155a24ac4df8aa90bf622a44ab4b03823a2ab42008b03122a24ac4df85fb03e63c7a581c11d155a010c200811b0dd63c745818aa90bf61bc44884b0388023c7408e8aad11fe286c3784a838896008400a8a830896008400a8aff0b862be410b4aff80861c8437282eb089600844768aff15d506be22581af099a2a161d88021150906be0d784cd0086275438d89d905d623b42258021118e2bfe1338ac788960084adc86e104d5236e00d84430a620272467c44b0042233a463c04305d623b408e844b0042231c45288cf80f60bd405a86530732471a463cac7119d06be26688c711b60eac57d8af512b6047455689c3080224640fa8f1d15fe010c22484010886132c4dc84c30a9e3b640d7853e95ff10042018aff16031a542564aff918603444d04aad880a10045564afb95de008400a83ab15ea085246dc8c70042005446d8aef04262bd62e289d095df16fc4e848db899a047420284011552236c556c6930b412aa6225802115f1236e46389c3125e112c010895b0d1a3e040fc87a1104e27441338247139623462af857e918f133408e844b00421a4438086db076209aa454c40102363c7c0fc892a90f3101420085a10b86523a266c2eb023a010c46a84cd118e239443c87230e3a239c474869125b121e643c88d1118e239435783130d2e428427a8a1a90f3237446388e5099a100420188db11522aa44738691095a21e2554c31b118e239417588d50086101420186e50e2e23a41db8fe10d2a21e246dc8c709962392463c4cd05d6235408e804306ae1c84392871b11ce237447492d90a62))) (q (ReplayFast.packedGroup 6 0xb9e365830d07ca010c3908ac303f615fc56688f9078a23b41aa819701c215ec3d4816b82d618bc31b8a8f044624ca0b5c21b008623b420285b1151e088c10f8933152e0f8417382cd011205ac3bd83748aff1ab429689aa8af7010c3908acd11f20f143db8fda85df044c02187a1132e16fc175c409136106be4df8409133904560978043089610f42218115062606bc357841f0d2e1ce485090ab082a0bac3d085c50af50bae50d801b09963eea0d7c12f00861c841f28113158607ec2bf81af05d6267c0668ab505de1a844e084cd88122992177c363158604bc21e832527de10540e488a285d7100420182158d4612b20d7c0430aae2b0a08ac12f00861c8c10a8115035e132c4a880d3132d085639083e51586256406580d3156a131c4cf41af9082253406588b8823b26740698956822b1314194411380860bac0898115023a0bbc10a83bd099a13140d744cd80860854266811305de1c5c4ad87750196230a3bac1150086047410a82eb09960ef2266c113022a0bbc17589490196034c45a84c912e10ef656e898112fe1c544ba4215823a04541758043042a0ef426687748f471fdc4bd44cd80821fdc26643bd8aae0852177c44b004227241de8043023a0bbc08a80a90b7227644c889cb0e3a26e425f86a5884226b21dec043023a0bbc2258449022a1abc189869721421b8c56a83830d490bbe08a86af06261a5c850811d022604bc1758043089610f4221898112fe1c544ba90ab0d49047608a8113025e0bac224843d080a1004201801f023a0bbc4bf83bd0d2e3f84095895f0d4a25d429285051d7a25ec08785b911de25bc4bc853915e10ef6175811d05de252408a8113025e101420183b71fc21a54540411d822a044c097811d089210f434886d515461c0418980410aae148426488ca85df0454089812f023a112421e84010f46132429382ef077a046c7af850713390bbe08982ef022a1e8c264895b0ff7034c4d047a38f46044c097811505de107c08e8401077a046c465441f889210f429284c50a4d0ef602186eb02260bbc09782eb023a100420f83bd13e63bcc14983ed1fbd1e8e08982ef1186032c4ad42ef822a044c0978449087a10142008403003e1a5c7f0812b0d4a149417747a193a21c8c4da4739a7de286a352c115022604bc21e8a1b27de2ac22e3c7fd10890456089812f05d6010c2258021022a23b42e3897d12fe1c4c38f898112ea15fc35286e12b72099c1438ab08d4b044c09782eb0b8e010c08a897f12fa1c7c4ba8713130215fc08e840111da046c37586e70d4a2b2c47746a592be04bc224843d0802043c1bb8ebd0f76149c3b9814503221a3626388b48b8f044c097843d002a4ff4089812f0086045456181fb156215fe224801f0a62049a0fdcaeb0e421c6c4ec4115822604bc02184490802007c08a81fb06261a741cb812b154615fc3fe8a9f025e10f400a85c68aff044c097843d002a15fc2e3c3ad010d15fe175804306261a7455189810e3225d400f8113025e11241cb812b1561145e0e48894893f1ac436a8041214107ee08982eb0802100c0fd8949093e034c3198970893f010c1758113099a127c4c0871912ea144c54044cd808225ea24fc6d50d62428434d8a8083f7010c202840108061c9438d81fb0d3612b428987fd136a1ac436a80411a6d07ee0fd8214883f044c00f946d083d0856089812f087a100400a8215022604bc224801f25c9107e20082ef825e10f400a8215a7fa171a0fdc113089210f40978521080a1004201801f0dfa06bc35885311fc2504c093804119de23dc0878966835f268c069895c822b044c175804312fa07ec0d78513133e0454021811305d625f40fd8513133e04bc224801f072e04ac10a80cd1181085634e8313025e10f4202840108060d8c192941327de33c409b8c8c835f100420186330226112c01082150db606bc1d6826a842b267c08e81130e021a7408a41fb8ffa26dc35886d510d20104850869b0d3a06be4cf811581a62562089c2eb0086101420184cd022604540d782ef03f6085428b87fd0d62107c4db8a5d10d1107e02182eb099a044c08a81af05de07ec10a85170ffa1ac420284030e4a29744da421583ca008400a88ed1586145420f8a97042a0d4c2d98a8f043e127c390884d12b5127e4ac899f13aa1a1c907441f91da17042dd8a8f083e20a440c873910b6127c4ac8a2713a9127e39092d712b5107e20f87211342270c2af86810afd107e4e089d50d0a2342177c2ef022a13343d081af03f6082457d81e50226008400a94d10b6a24a44aa88bf12ae24544e383550d1221fa177c1af099a25542e18115008613343d081af03f6082457d872303ca044c27c8957136a26fc3468a270a2a12fc3d1899d13521fec23e849e8413008400a8a95042d06be0d781fb899a112c01088a8835f045408984cd05d6047402184050802100c0d7856b0412209c4768ac302361454352841f13aa256457585fb1fc224b40fd88db0802055c0a881592a7e0bbc54981f51db23a9470491fd1cc10bbe225802105dd107e10481af0ad6209c26681130086045456185150d4a0bac20284030e421c6c4ec8fe1118e0ed2177c2ef083e09b2413c209022a044c26680430a2e209c441c9b510d31c944e748278086045410484cd0226145c3fe86b1080a100c52e47fd8ffa) (q (ReplayFast.packedGroup 6 0x7c224812d015223bc4af86cb00861c7c4ba88d506ee043c3db87bb0ee6051428389710d1a0f2c18680550152260402188ed01c205ac9af40df8086020438f818f00aa008400a801b003e037c097810115ee233498283d7036a29e40f889650d960e1a080c0430e3e037c0c781b9039a072c4508889114e221411081f11125037e06f81c5039a221a06fc021002a006c00f88dd03824c12040c0a9089600844be8081073e21ca040c0a912fa25640fd808101be2302040c043119a26dc054897d00aa275c224843d002a007c0e381b3037a23e409388e50a4a020428281f112d2043c08041f188960084370838d037f56e413340df9146070440e40558152010c38181bf15ee0d0c02a871312fa037c0f881fb839a228a0f8c0430e2607c40fd83d112b20ffc1c78369104907ee021871312b21b1c354844b0892008400f8969079a07c43c783a511ca04ac0fd891706ce1b4413641fb86160d341038941043a07ec1ff83d511f20ddc08787b7064e1ea40c880d301ca23044cf84bd1355081e36881fb86d2032c46040df837e02a402180550e2625f4381834315ee112c010835f01be1b441c5826c83e30bf445140df80861c4c0c781b90396071447c88c111ca038406f838b12d1037e36380de80ab07ec4d080a912fe07c41af8043037e1c0c1a1804115ee044c20284010036007c54c840913861a8418f83a106aa0154ace834504520e2c103435591ce268406688c283f706fc054897f00861c0c1a181fb05fa22920fdc703008606fc1a18041015225fc0f886a3063e2bdc1af81fb07fd0c7e2258449067e0f441df41fb839a22920f8c1bf13aa02a44bf80430e060d0c57b895b06a207c41b382f90b76272c2e089c3283a2164415885712860f4c168959d038a230c06588e683e306fc4ad81f11232270c0fa89d50d060d44a0e885b0f3e0c7a0f8c1f1134206fc021870306862bdc2d989cb153212e435241f192b607ec4e5835503e224621aac043037e1c0c1a181130b82270c2048a9883f706fc02187030686044c2d981fa86a707341ff41fb938610244c841f1837e275434189fb10c21e441a892e103e224bc054897f01a60e9447341bf8e0606fc0fd82e586260d4a0fdc04303f60d54262899d05ca255a1aac9d10e2a26d20fdc5bf03f6270c38181130892110c4c8840913420d941de41fb8b7e01040df870300861c540fd89b106a6132c2df8953098a108a0fdc0430e2a1c0c224844303f60d541b28997077b12ec29e4365898a12fc4ca84210b72266a1aac987098a260a0fdc0430e2a01040df8703022610244c385b90b8a262c4848353129607ec25f898483f707d41a6811308121a14363847d0e6a07ea1a9c6af0896112434b82efa1420e2c37141fb8abe1aa432e830b061a252c1c58960837f1c0c054811300860ef4262897b12e216fc4bb80ed881225ba054c11300860f9407687030e2e0ef40fd80a9098a16fc4c88115934210244e140ed81da2764021811515860f944ea8357037e270c53289d50226010c20489a1283a2164432882b05de14c447d919112d60d4c25c89ac86a71a9c07293b50437010c202821b0b62108454742ef91da188431b862f12662a3c111900a837f010c1f2811501da276447685b3151e2b0c532852d0d4904560768aef01da044c02189c3022a06fc3d0411581da270c0898115137206fe4c88409098a268208ac0ed13b216e44e589c30226101420185c51232264420489a109921a544618fe1034225ac10f86ab07820c3426488c306aa12ec4d680e31f2e2872076c043080a1c8c08a81bf01da0bbc46e8add0f4218f4adc85bf136619844d885c5121e0d4c10f853b12a20d944aa832485df03b408a81bf0226131417783ef048e0f1c25f95b90d8a1b8426585c50af6065c4cd84211329065e2048197137915ee4848983131222dc4c2896113160d4c10f868701c61ab423e830d07823e621f7c2ef02260f860d7898c85df010c1f285b50b7e271c25f89a90842182a076c115037e010c08980ed05de131429880a90b7e0f1a1e1c9371216266c45c899512c60b5435580e307850f1e4c989c50812268a177c0430e462b7429c89a500861e842dc89b30842261a076c115037e010c39180ed0f4224e447985c5121e0b5402187a115ba101420185b91366261c35582ef09921a5445d8fe101c225941e1c30d048903b608a83c701d9065e21089a681db06fc0218405080602a449f88f7098a12fc1e1899d13521ab41f089bf0b861a4c48a84cb1fc20d4c10e82d5117e259c0cb830d01da1f021f0c113081226321e3c115037e171417142e78b7e1314493840912450b8e00a801b078d0abe47a840911e109364c585bb121106fe021872107ca006c22188e511da2b0c0fd8acd037e25a437095b901460abc4968ab911460bd412642af88960084a2041bf959a010c1f28721089600841b986cb05ce2ad40df834b12b20ab61d5826a837f010c1578ac306e60f940fd857f11da06fc156892d05c61d82156c44b004209bc13541bf855e2b0c0df830d11f20f141f288ed080a110c49988a307c224b416986bf0f6e1ee43da87950f860fbc156821b044616c454742ad8f52058c15642af958606fc47c83c503f60f9447684430c4218bc31b8a8f1266088c45183e1125a0b4c35f8793055d0f8617a807b2939) (ReplayFast.packedGroup 6 0x43f2074c4632a89037e45280818322010c0748101119a2bdc06f8081089600840d9861f232209aa0d9c04301d2040401080150036007c451871f2609064606f804301d2040457b88cd0102112421e801f074a195457e852514fe0e340958414823b112c01081b8820303a406f808100aa101408089d307ae04740c883ff06ce06ccac98940836703a406f805513a60f5c04083ff06be25641b488c101522aec1a4822512560e9440e419181d204740c8825f122d06460748101023a01544e980df0896008411b8191036606e61788266836703a44514191880a564a08ec0df00aa03a408089d3080a19f408e8191122a0d6c35e88590f6606ccac9893e83672284178892b044a3f744ab838b12cd064606f808100aa274c054867d023a0b3c0c8844b00420b449ea4191880a2aec7fa821d043e24fc31e89c6823b037c02a89d307ae020405483ff06d20d7c55d88bf12ae3fc449583a51555040607480df01020154089804102020d9c17c83f10b760b441ff89d7139a25141ea83d1063e1a9c33e822311fa25b42e083c70d4625741a893090379040607480df010206440d985b30202245c489811d0cfa1a9c7f481c506920da41af89011156240c111830b0d7a2164106853111d504062d981b906d21b447f482cf05fa228c33e81011fe907167f4833108960084adc86370dc24614135865511b506ce0c880e901be020402a89d7123606cc4ae81c5128a1b441b488c51fe224c41d280cb11d1071602a819101d2246c0d9895d13ae0d6c33e80df010208740dc8369038a0ffc1798225126107161ad86a707aa0f4447e896d098226bc4fd80e5276a21920dcc015003601920d9c05501d2275c33e804101be02041af86a10da20c7c4a283ff043a07120c8c04101d2037c0408055022606444eb83c7138a246c33e81b30da2251410e81b912ba1a8c18f83ff038b0b3c7fa41b983ea06e40dec4c7118906e67f988d2836727144eb891b06d20d7c462895d11a607d443085cd0f22091c98689448323005400d80df010203a40c8836900c906463688fe905e60bf4451888b113a2234447867d03e62d5a0b5c6f11222240c0fc88fe81d303a426280df00aa05ac17289a312ba132c06888c482d7020406f80e906d63fa417184c50226170c17b8145913a225c204889881d3037c1b5808100aa03a44e98fe9028a0bdc450414581be051434a84c901020dac02a80e913a63fa435782cf0cea297c202816b12ae0ca41d2892b10f2172c31e88bf122a24fc1a7822482d7100c20286951fc2112c010839f04d50516074898d0102037c1b5805513a63fa435782cf0cea297c224843d0a3e0514556828d04121a4c22484050806007c7f083a102560cd420a88e2828b06bc089410f85d6265a074c0df0102015408780e906d63fa417e8896821f037c1b5810f028a16fc02086af01be0154089844b08920f1c4ae869505dd051606f80810da2112c01093d51fd1043e06f836b01021b442df80550226043c2478409078e24ec7f483f105e624440a28926821f037c1b580810da216fc02a8113021e13241e389371fd20fc4179890b124605161a68224821f037c1b580810da201542e2810f118a22bc4558fe9069a089417988ac821f0d3c06f836b01021b442df80550b8a16e40a2810f138a24ec7f4822505e6249a0a2c91b1fd2047617e888a821f0d3c29d8101843a087c49e40df8152037c4a4810112f616fc2dc80ed12ee25e445a834f0b8a241c10f853a820302a4021897d0e3e25d406f89490d1201544c0852d0a6225cc4778101116a2994054897d06160d44087895f015225f4353804311da01544c0842112f24c24317821a821f0394054897d0d4e010c47680551302101420186e11fc24644adc86210c5e24cc54783cf04461eac195882f100e402c40f89770d3e25c2080c0a900aa2604021897d0e3e25d429689730a6223bc07280df12920d4426387ff12e1037e02a80a913021ac4021840508060c4c06f897d0e3e25d408088d5023a42847f086c512be05144b9853111de043c1bb80e503221edc45a8803098e207c4b841458806101402a80a9130204747f080df12fa010c38f89750202235429c84c111de043c0c888b4823b02a406f804302261a8c3508971099a25da080c04314ca02a408e810112e1047620084030a2a0852080c0a900aa2604089844b080a0084201840912ee1a847f082ac81bf02a44bd80a9002a006c07685c500c9020602a80a90102037c4c0810112f616e44bc80ed023a074c29c8973084225ba08ec0a90102037c0ab811c81db16fc4bb8113099203b208ec97b0b7e25dc089811d01db03b44b841018152037c0a280df01520204262851711aa25c406688b481bf156c06f8101074a0204194838d0b7e0ff402a844b004209b4144811327c20f1a080c08107fa2a84080411d8802100c58041018b7e579402a844b089210f4010826b07160e3c0f882090a4a23a44dd893112ba271428281f913f9037e2258449087a008406f826b071e1494225802110e6112c21e861b1542020400f8209155a0ca4a36892b11c626fc8ea85fb2871037e04083a5073e0ca408e88e28103010c06f816b0366020438f8055020208120d9c2fd039a23320b5c0a90102010c38f816a81bf010c040871f0152037c0b5c55b12e905160e18894821f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17cc0218449002a19d41238c771a36338c67a83ed11aa04cc8f58c908533034c35780df053201540548205048e0bf452f42998392034c08e80df080a100c040805501520814178821b0776045434a8fe081db03b4087871d078d072606986af0626101420186970cf20474225843d0886072414c901521560bac36a83a30dee010c47084cb09921e8c20a85bf05d10bae06986af0626101420186970cf2112c221843d21560724175841f08290bae04088e685330a6406986af0626112c21e8adb05c718742df861a8533034c357831315b60e7c05441c9887a1ce4069416b829a47aa0a2c0df087a15149f7829904b60bca069c14501a6037c20284010086015434c81c914c205ac0e6824705c60bdc1b38353067e2b6c12d85a085c7034c02181c914c205ac06f81cd048e05140218a6100aa2b8c34c84050802008400a83a707462b6c7f14247865a0cdc12341c9828a034c02a86990086037c225843d0886182418f85c105d63ffc17185c705f642ac9f782ef061610540e491e08617037c00a801b170e151217dc3b105e70ebca4742eb8aae0baa177c8e911ca1c6c46a42eb828a034c02a86990b820c7c02180150b8e0e8c140909885c70e9c1d1948e849b0aa40dfc02b23a505ae17989d2828b05140b5824d0d36100420181bf0486037a126c14502d61a6c2028403049a1004a0984ac849b05140b5869b0802100c0df8041062a0b8c12642438d664e245dc4193869a14ea0b5c0d300a905160698055023a034c1e38145089600840b58abf14ed05ae38d804281a7064c0b580d30486174406f80a905d60f5c17b83528327034c121819285d702a41b385d085a744042e842af8f9649ea121c4010806090c175816b01a60f82121c24307ca034c126c33b0085090e35886d5055a034c126824312ad0ab620284030685093606989ce848705ac069811d049a090c0d7425d882a0ba2126c3510cca0c54069844b0042010c482824c82d7034c35880df02d61b5417d82ad066e19d4167895704ba25ec53c83a915bd09760b580d307ca0bec33a804306760fb42ad8d1a849b1004201833b0a6214b4477897301ca1ffc4b881bf8a2612b20c9c8cd008505ae04089d101a71ac406f804101a60f5c17e8a79010205ac17d88c313aa064c4ad835f07160ab47f4896b0d8a063c0da81c111f622cc473419381be010417d807d089600840c986e1037d064e18d80df00fa02044978a9b1fe224620b5c0d30102037c17e83d714f201f40b5892f118627544e1835d11a619fc42d879f032609744ad419381be01f4225802110e505ae06f80d300fa112c0108fd504cd034e020811d01be09340548fd51546090c17d85310cf61a74157814514ee0d5c1e280d3129a266449b816b11b2064c169892305ea183c32986210c5e266c111843320150b4e16990091f0105ae1d889251245034e08e869d01be10241a2884d01a20d2406982e9076201740b542e991b2102446f424d8082093417d80a8849b093408e804112ee10241748970849b010408e824d05de010c56182fb8d322a8a177c041136210244cb82e9848602a2126c04100862b0c3928aa30d361a640a241fb80820bba08ec98d008204740fd824d05d20bbe17780a885d307ec08e896f130e0cac4c7424d92de261c4c9871d008504760fd80df049a047417483d714f22634020937515450ba612681fb130e10142018993131a01040218719131e1abc34886790db60b8e22580211209047606f82e9023a037a0fdc1fb131909360408990848f19d416783fe83f7093448482e3131e0d6c0218081132207ec4c4867f0d7a21843c882fb048e183c32985cd0c5e264c38d83a712dd091e4c78909131224845b28935048e173217dc0df05da0bd449a8fd91241093612685c5131d09362dd80df05f60104040899103f62624126896f039a0d9c54e83ff0ca60cfc56d424d8cfe02044c88043046e093406f82fb00820d5c38d86bd1326216442d8fd5154620ac3cf89350d3a088c4a5900b1f021884490860f0ca507ee06f8041087a1a64304831f00862a8c4c9871b12de0bf40e683a927de15120a2c365133d037e450830b028a07ec44c88a10082037c34d8aa3066a1df40214145898a05121b2c98f081227021a4c8b7081222f21a2c6990d3a254a1a1c3130d3a19e2195c72500850c2e1858042863f101420086090b410c2e185832b112a0c7c44d433b910625ea195c0df0d220cac44d433586162252195c30b112a037c38e88a1093e229a18fc72511450c360238e2086172b0406f42f98802100c25642f3867626d2177c69115450bae2898632843f1a6c10f42438d362a8a10fc4010806147425641fb9142123c17780df080a10040a288a306b60bac34c86090b4216cc0f2889f03f6087c121886085d7123c1754145822616fc0a242ef891e222c45085c105d7051408942e589f61f7a168c0471c290ab62028403062655f2125c0471eb1027e3e2809e84530f648f14225974a3ce2110ce6d085a39ba10ec4011e2210b478740a9815202044bf4055810201544ec41b389d206ca10dc69310f108562f3872e84131ac432b420787ca318a102c36b1fd107ee34089fa83e30b2412540818dca020204ac0951075072e2169384838b0984a4241bd862253da0dcc4e9290d06ce33792b88323009c212410195c6) (ReplayFast.packedGroup 6 0x3b9410182e90fd50a6623091ab062a3b9210fc2e705d60c2c178821f212a0c9c14385ed08ca011483c833505310c2e84a830b064e137c19b804508ca0cac84f82a1259610b410c831286570a1c2f68327008a1194195842d06750cae232847725961fb4150876b06890bee9cd82a31096402a175c2e705d6015419582fb08c2137c022806d08aa41e4858856b06863e243a587df10ce174c76f828706690d0e26f804500da3c247708273050e0d0c2e9928085f7098c72d8e5900aa115483c90b11c9e15ac13990b485d70b9c19582eb05f6137c02a42fb80da0bec3a587490fd6080c1a4cef510ce3bda17dc06d08c2098c7c482fa85d711841318e5b1ca639649bb82eb0fd50cae1318d1f1cae3c1478182f908aa41e4858832b1db90b9e8d582e686873b8419ac02d22d10b9e01991eb029a0c9c097829f08b6098c17385e1066a137c037846106860d242168ef9029e192c31d84788693118423b87ed0fd61dac3a48f9305420d168a1837321a90d0e7298e5d085a529a19acef31cae1184216802f08ee51ec3f5856b0e9218747c9839d054207fa173c26305f2098c19a8461006647ac0a68327053e0b9c1318335008a137c230806f085a3bdc7c4874b0fbe174c8cd833ba2d200b476c42e785ce11da19cc01508aa47ca178c26305e10cde13183359ca60cb62308314865715ac13980808653285477c42e78fda1fac3e587491f120b9a17cc46105f10c7e23082631cae394c18ac42d2899087e692821e862717b405c8f8a861f080c5ea947b10a21faa001c5ed085a011423084df04b6427c6a782a10ad63e4c3a587490f961fac207840b292a000c2818f8a8617098c7798e571e0610b402292cd25964ffc76e42fd88c210b4018947a85f7396c77b8f09008a10b4966820325960bec3f682a11a5e1f7a17dc6df1dc10be67798e571e0a2b447c44263a1664e3413142f7802a116c8fb4263814a2b2417b85f3008e02942308ef705f23bcc00a845906da11bc273826321750be60198d190cee0be404d832685f300cc2ea806f09be1fa43b88287010610ecaec907c85ef02945648a41202a3bd2179c4370c5105566fd8155289d0bc665c821e85df1acc32042eb9cae0ba6828805485cf293c77b42d7a2b21c248d1416785ae059a171c54b1e190b5e3bc880309610ab6a3d90010d16154a14ccd0b043d09761f394ea8427084c6fd42478a96051a119c49917a908b600a85e108e2115c5d986f2843f19dc7a7421d82ba06148c48326843700548e5421387ce34320fdcd7128f507362c88a2a8393137c19341c788da42320e0c5e704d906ee0559152835f0c3c188872c83431a8c1b08324832f0f9c9ad414589be215206ed2b1072e1c1a06cc0dd00060362092c04508d2484c00191fc823b4a6c0744115a10602d2089c015045a08cc011410f8d2612ac81840ed80d6295498c40df809e08d2069c37f0292528c13640b384da0e4c13340a981ae036c0d0957905c102062ea80070bfd01ee2309303269d015684a8326802b0054089404388c2525494e842880431fac1014015802a015200fc02f081e293c092401b98ee34fa00ac07b01a6005400d80a900ca17142e1801f04ba034a00fc0d3002a006c05480650b8a112c22185bd0c7e037c00f80b301561a44357808121421b6c010840304a2010c3d191850c5502a6084801e8103007c06980df0cea02ac08482cf00820ce419b844b002a006c22180650b7a18fc639407b80f6034c02a8691003e1abc36a8aa3055a04240208aec80f7034c00f80df002a006c0dd807b0b86019203dc01f01be070c0d881bb002a006c03280d3023a112422185c50a7e12ec0d740558152112400f80df038210f40e68525038e034c20084030102015434b84ad01020d5202ac8e701a6256c19487fa803f034c06f8081003e0154054820505fa274200fc01f01a6037c2258021076201ec1b5886e80f7007c1d880d30d22112c21e810f00f61b540fd861905321474380407b81a6010c08780ed0b8a16e403d40ed85d6034a03dc10f0042007c1d8801504260474069869100f61abc06f84050806172c02086790db6045453b80ed05ce12fc0cb899912160f0c0f982d705da087208ac21f003d043e00f83b101a61abc1d7814525fa2b6a03dc0d3023a132403d810f022a184c30781ae822b037c02a80a905e20812087c07b01a6112c21e810f0d221a4c30e410f821e01ec069844b087a132c26182e3048e11242218aa30a79043e03d80d30992010c00f80a90d22132c97e8aa301da16fc3d1407b81a6132400f81c900f6045414c810e822b034c26480810d5e04742028403048e0e8433c821b0d22045214cc0d30d5e047405481fb055a086c0d7407b8d5e037c202840300f6151416782f10cea02a434886788393034c2648081003e047406f86710cc2043c55180a9022a08141d082f10435043e06984cb0992007c02a83af028a03b602a8043023a0f1c087871d075229da043c689144e21dc376401f8086007c0208675048e346c1f6897a803f0ba402180d305321a440e486af023a112420280150806006c00f867915461b6c09586f7028a021c17785c500ca132426580ec828b2ab410d828d02890bbe02180d3010e0bae3d1825d898a0f82043c0d30d22047421e8015074e021c17c825c85d3034c14c86af15b6)) (q (ReplayFast.packedGroup 6 0x118433b835d06c200a4a0d83510e8a1cf4692883d1f3a47ec2b590b1206210ec220848f013e506c3a283e7107a47ec2b785750baa00a482786c90e7a3e346928d230096022433b81bd06c60a8408a815d0316062482c947f22020dcca97945e86c7506c3a2883d23f615d43a08759108e1e6c2ea8029209e2e3c7e1942105ba447cabc8723033e036a1b0d01707ce3b740c68ee286a317540358461171e0d449d2435da02e3b841adcf0500522e5c7864351a09e283439e40ed8192025c076804b202e1674781859704b63eec91380fb091e4cfc50540ed81da0cde8d58eea81db405c8d58f091dbe3c0ca0d873f0fda285478540c9812e000c33b8c7901da0cdc1a88dd3016a03241aac5971b82096c7c89013216240c451f937d087e11041c98363075a44848d1870b0dc5032680b803718f219dc0648019009a142484b40c99bf237dc6ff85ed008a01b401b8c7908c219dc0318061046e094413081052a864d5c28481d901921d2c3eb87ed24f211e40ae85490e1e4562064c02d04e61e1c00681fd019211cc70243518006025c19b803718f20b1c1a8825104c20caa1a9d3f90fd90d4602590e318f219dc0c58bbc869b13242e64337866e025c1a4c037068b165c2714337800603b46fc8df7066e025a1a1c23704a2098416d910522a10cde13983371c050cee1bf952f22090cde80b8dff063f0634702423386f60b0c134418daa0a20dc50a415590860a84a6640ed800638048d580978006025c0aa80ed015a063477b92db015a3e94729804508c23b64962873d0e7e1d243ea87ed24f23e4c0ae82a104be11e43278ef90a9234642308677029e11b427382138a7e12bc259842b0b46173c8ad8642831b00540568fa51ca63464230867704263b6401a81dd226e13d41e4946f0b2a161433c80272242008c06080bf091613440c6834729220ac42a490352785084e2ea80451a26345c035802904ee4b145d3904f0e8a1cf43a0883d0e923e743ac91fb24f213ec36485750ade0574779905b064e134405c84e1243242e2076c003012e055433b82331a3203b418f803504b6084c05a93cb06f60b14140909a863f025c0aa823301da3b942308ed90052506c5c7873d0e920c7c11b8fc305423be413082510a92346433b814f08da139c1958e5324f20574424943d22010cae33b922b2b310c7e04b8155000608cc0768ee51db2506c39e8f8d0e92346433b831f1ca602d47c995b300ce0a84284810b2486448481c431f9a32012c16395cf299a0c9c0ae818b28fe2ef41b994b081db03b476c802704b600d477b8ee507ce4e943a2883d21c247ea076cef70baa3b941f3806b08c200a4a0d8b8f209e1d1439e883d0f363e748fd80ed0d9215d418f823705c21c8c377855510e90c7e77283e71dee506c3a2883d23f615ac2f985d50052413c2308b8f108e3bdc77c86530e2a48fc2e54233885a449c65a82751dae00d40ee825b0395084e12d80351a32012c0f887af28bd055604b80031ffa084c0aa84611bf644dc2b58a7482ab37ec10995711c0617cc80a8dd31bee193c0aa42139bf617cc80a8dd3008a37e410f90d92596380c6fb80cf85422d8204bc233012e033c18f8ef4819f033c04b82331f4a394c1098ef70c9a1784679825f1de6346414a867725da1cf43a48f9305420c041f983f922420c12185c4f31a0e41c2182c25f221209760098bbc8427194410987ed0bce33cc77c8a151de5084e328873f04263b648cb92ed1de5084e39f802900e6179c6798a1282ff1bfc12e40cf846610b40bf80978466033c77a80971969033e0018233019e10b4772821308ae1bfc1828ef705122e62182c30523363b62182c01528361cf43a4830a842708cc00180cf085a3bcc119846128123be2067c0cf0dfe09741098ee484bb332423a8304819f118412e80cf1dc90ca614d939c819f0f9c50980ce84271184013821284bb00ac12e88d702863ba2119c0031c02000c7fe8233233637da119c3290bc2192c5aa82331bf50ca67018dfb00621184a3d856b0512179ca90955e863f4054985423388c208cc6ff430b9f1248f4729422d802a192c2f084571b4608b459386630b564d042b442f18a96010a14cd22b2999091e1238ee8852f0a4c118825514a20e5484340558e1e1922001c0032b2a0caa001c3370006457c02a4083a3563c0a001c083066e296c0014083866e000c1788033052e01b414c82930462020c0a6843b087e0c9c26f830b1dee0d243f68328861710b43b48a4e85f33e8c03180671efe4552175d56f26f50a660228ef31e0a3c0c2168fb525963b741508263a43a4942001c26305e20a640018ee48533098c19d830a84c7098c17c82eb05310be617c8ee885e30cdc18f915f063e0bc413182eb1ca10cee01991b1066f02c419543358ad6530a195c033283e015218ac42d08c2080ca3d87ed03da0032189c2a925950b9e8808bbc843f3e24952820280ab098c10f8e511dd21184022829900063b9402a84df0bda0a1ca3b812f01720cd47c58ed6800701541738eeb1dd20ba40018ed685d310b483642e79dd23444019867723d605340a383270a960b9c1ee8ee485cf10b4a6c429984c63944036804508c23bb414c8eeb0baa0b9c22a907921624e6476b856b091e0a1c84a9477064e04bc01684df20a202e485a87e10eaa167c39842e79dda) (q (ReplayFast.packedGroup 6 0x1fb43f9804b0ed61e6c2f382890466294c921816103fe09ac150801300ca08dc16f83ed1c5105861b9837f228637aa08bc00302c241d408b43dd942a051a08bc03323563d8479d8f1d148239e47c4874b0ed6179c14591eb212a04bc75e802d02be02e48c190a9022d058601991ab08c219dc3f687eb0fea1dac3a4878507ba05846ac8a411cda369c7c992791d5e0a840ae828b148e07fc00e801903c20e14a2f910124864aba0b0c54d0e921dac01991ab08c2290420495d323d604bc73f8cc1198a1dac84783ed0352425472284df06c652340b091430a1a176c2ee84930936488c7ed44099cfa369c202d0951d810f763f587491ec23cec7c48a411cf1008600183dd0042101465d82031c3200c421687ed0fe61f2c3cd840f0c9610241378e3707da3094170839f03ea302a204c56b0c2e38dc1f68c2517960e8c0fc8c0a880b32ec70643ef948a3752010c021040600c41f740218c9619dc65d85e1085a35241fe8e6508da453401043fd8066029407543f38aa23cc21f7c45b085a1fb43e58ad287bb00bc0018cbb07b90bee33b84d30d6a2cea046d2f50fd61f543a4842d008a02347c9852905f64dc21eec00307ba10b423083ef07e6386410f900128f637742b583fc8807154471b43fd8bce386464e8677051208cc52992431c6e0fb4201846f07fa10fc0c287bc8807123c20a815b14ce458c59443fd8512179c30e835106d21bec27784f30cf2056c0f189c914cd0fce00183f307fa000a200c551028d0ff610187eb0e921fb43b58d6707fa39c40229209212a3aca1fec67724e90fce2168461043e4ddca3d87f30f3615ac019845b1482179c14591eb0c3a0e741348e8d05420fb48f481f305bd0fc6074814687df000c71a83e1292a1fac3a487ed0ed600cc22d829f23d60db40a68e8b1d9e011490443e18aa23dea1eeccbb1c1a3cbc789845b043e2204732436380de4a5a1a2c25f04f200d484c81dd226e0f24a37931b27960f14921816701bf34f42d980de866f099c18fc39920e50c162368368813b11bc0258677046e098412882db24560a8408a809c812f574442440838b2e40c412f84c91f760a3486740038106000c327809704be2b8c01b86772a02540c00c83f317790bae05c815d277d0b8e0ad8ae8855709bc51a910906f6091e00c8304843b0e0413540038106025c963821d012e405c00180831f4a091c1558029258a09dc3a2873d0e7e20f43a487ed24f23e4c15082eb06ba0b8c5d342eb82ba405c78291fb276615ac2a490b108824e1c8c8911a8557025c001901708c23b74a9693b6848f396c727835d1cad087604b9017000646ac2308f0328123c2a076c54b2921000e04b8003010631e412f80370cee03b41598167090903b600180972356380470190171bfe0c7c13780ec82cf097c17682b10566499a076d1ab1c0217547028a150dd61fb43f5902520a217f4193856b2762110485840c9808a01b4230937b05d64b2c3f687eb0556219c3a487d509b649e421380e502cd020e10e80ed1ca2032404b91ab1dd619dc6888083000602d41aa8ed7005209dc80b8247174d0b5e12d82438d661abc2e6418782ba0a848ac40ed812e405c07680c9043a000c05a8083012e009c19b93a50e8a20f41f3856b0bfe174c39e87d51f1a1d242308b8f0a9200dc33b846d04862e5c6998e5d030e3e4c150927d241a10fc387943d212d090e23680371a4a395c1219279082e057421f82d6866f009c05a90b1088210fc21d9031274a1cf43ea8f8d0e9211845c78549006e19dc8338243030e0b5ea1e8849212d061e0ae80f32312425c0c383268487395c0228f9324f20a840ae85ef05ad03b604b901701920f9c04b8461004e01d48d580ed1e05087610e804b012e00dc33b808308e234441a2821d012e405c19b80c908c23b5c962873f0fda091c23c421d812e020c02580370cee08749138f9104b6165c0f88fbb020a042c26384c90486517c91894cb1f0d087604b80c901060cdc80b836328361cf47c683dd0096087487143dd806e405c33b8d2507b3012c87183d38316062417343639dba009c5cb8ee2866f020c04b8677066e34447758361806e0f7219bc0970192020c025803708e2118433b91ab1a520cdc76f8345a44e096c6e081f11f76468ca2f84bd098e1c2c50f4337a356405c781941b01db1cfc3f6923308f1020e0648097010603b41b18eec81db03240768083066e025c80b83450be6000c05a83612026096c2cb9227099248d21a2d41b06ba1cf44fc8e56866f020c0648097006e0cdc1a28ee086b7165c8294337812e405c1ad4083812e0cdc06480ed012e0f4c80b8083235639641ebd3cd1f110f4e8d58f08802b005442e43cf802a2d421e6c015179d0f1e00a8a28878b005450b40f7802a03da073c01501cd0f0e00a91f68783005491e43bf802a33a21dec01523850e9600a9088874300548f9438f802a41221c3c0150dad0dde00a917086d3005492c4365802a3e9a1a8c015089d008e00a802281db03b41a88eed012e03241b1d0171dd20d741a48ed686bb1754035802904ee4b14827873d0e7e57147ce43518006025c06480ed202e012c1a8859704b6489c7dd90b1098e132425e843b087e17342d1835d0baa0f9c23090110e8a211c89f853c86bb3c14976873d1f1a087429f4351a02e0f9c025803700d6) (ReplayFast.packedGroup 6 0x11ec756406180be01a40f382190006153403090952732123c22a90b10ad61534230825924a6023472142598a9a11e413987ed027e511a10cc0030a9a118403090952732123c2a68e41011b04d426f825880bf01a400181e700be023410c8247212a000c02f80451b763abc00180451b7600cc058825f19e219dc97593ca843332ec78780451b763a9412f80b11a7600cc33b827d05f10236001808d048e425410c4245a48653a210cc2730006153423084790fd61d247c982a10fda409402295d31b7601b476085ed050e099c0ec8219005a0034122843722d63b0a122c02d04e6118423c87ed0f0e423c3ef82590a1a17d492a408d808a36ec65d90951d49017e02f808d212a09120a6c0b1029909160b0824502c211847368e450162097ca5483031cf9091623080a51f4a012c75794a920823cfa0b0c5770885023665d8e611f4a3c3a02fd095011a4364139854d08c211e43fa87850fe61e6c3f6876b211e04fc02f84df23120d8ca4691431a56143443e85d70bb2124c24d95d70f6e365c3df405f9c8a11bc01980a5009642ec83e82a102ba0b6c02f81a4811b15342308479011a42540b0408d8fda423c3f5813509be21f4122905101190916122938d1cc1091680a8e6a82c3390480a8ea4811b3c8480a8e6880d3079c0018161011a091400182ff085219dc03484f3083e1d243f58a151422051a20fc4552162164c9cc803324f23e4c0ae82a124a211546b5841e80d30bfc21484550a9a00cc33b813f087a13cc243815d24f21d3c3c181a501f6122c0588068891735ac7a744878cee0d9423685eb20d245ca21ec45524a23d42214d2531d69091633b824485ff1534ab482fe883f45cc25184b685ff4e4492d948c848b574c2a68bc508aa42c49cc85830b2642547698d0108f508c62648100811b000c0f3816105fe0234122414d8526053411842458a9a11849fb87eb0fea1d243c28f9327ca091c08d8d831b0e3cf4058825f027e282412281ad01f601a2123c46127ee1fac3a493e51f261f54022806d0a9a10b42218031008633e49b88571035e1aac111881f092e201426e882f048e4a8a046c003011a0bfa1b4ccbb1ec902362a68bc5011a425475f408daba6153421684430062023467c42ff99763c7a0b0c1e705fe0da40014061a73211548588033014a012c85b80610b6e05821b4d399091e1154858854d08c24fdc21e87ed211e523484a8e4a85ff0bfc0f3430f9cf63e9479e42ff80060bfc65d8e7b023602941438a1885ff19dc13782ff087632ec0198e7b1b124eaa17fc36d197639ea0f5ce67202a3c7a0f3c003085219dc0f382ff08aa42c49cc856b0b06164c187925106d2359c23d9399091e07ac7a68401152107ae1379477212a04bc7599391005a460c05c874b03d61d5c06d4369861e115485885930b0615ac9cc867704e6409c24584870bda11b41b4841e890f115423085b30bda164c2c1846d07420da41a88487041244bc3248dc919fa0a841f6815f2219122e24590951d9d122e23093910e921fac23ec3e108f10c3e22a90b10b26160c9cc830f24a63c4a187cd4908aa19dc187847b88da0e941b48fb2861f3cbc7c487490fd603a479842ff83ce0c3c17f80330cee0ba46c08f3b016211d612f925104fa11047d1806300ce099c02782b324851196ae8854285ff011401986771a923c74789842d0162097c928827d08824b2c150826904ce0bfc1e8801903c2517a187c461061e436484a8ebd27221d243f58409881211e2187cf1d04061fac3a49391212a3aa20f3c6771e5a0c3c0f392531e95079e9cc848f1b7e079c7a78f7683cf3e243a58757212a3b34098802d230602e406d81e703d61fe2187cdbd1b7211847af842d00620c3c7a580b104be118c3f687f30fd61f2c41087490faa10342078f9327ca14a49b8856b0b46207c40285cd140e3de441786b7048a154442b872a88c710b423d430f9ebe087c216803108c20c3a214c42908c6119422a90b12732494423a843d1ce111d622a8003216215ac9cc8273087a11d47458a910aa23a3223ac67719aa3d3a21ec033014a012c21e4465885200cc33b82e91b02515473c446380663994052804b202a3c7422a90b1273210f685b80610b6e170425e8a57146e10845254429806619dc6df94551d1100ee01d845522e64e642f880c2848f17742d44021804210a40018cbb087a32ec2308677048e4fda185c46d0bc2194412f92791f260574150928d0c860c0438785af0616113e9218bd0848f46ac7d292611bb219443f587491f260a84236928d0e1e09fc6468247221110f693091ab1c4e1184001843d08972854714443da3563e949308dd90fd6568421e444982ba13cc3de4443885a4bd401894788853008400192611c1a19448d58e23006210b47d28ddd008a097c230956d0fda1fac3e587d5081e448c214442588b6179c7d644238b56178a08bcf2f1e26087c73240218042045c00191ab0846388c2128dd90a9a11849fb8bc50fd610f66f5874909e649e40ae87bc884b000c8d584231c463854230804b13e610947144433858e099a212c54d07da4fdc3fa878514d606a2211c6770c96178422d829f853e46945cc858d0b021bd420fc46d26463eac1a844098aa23d8a0b0c4c7097a292208bc02108c2000c33b91ab022e38546468e231c4e1534ae984791bb2)))) (q (q (ReplayFast.packedGroup 6 0x7de2ea804500da09cc1548f890f02409c9ed874b0ea207dc2b7857503d21aa481288670f3600347cd86cf23d20c4424141e7a52a00820d2d1ab1e41058e21680450062159ca4a804302c61fb43f587cb0e921f54206840f1f264dc42b88223103e212c2d441618aa23c8a079c4e7011b11bc1a8403b8aae00ea040d0171cf9018637c82ca80bf06cc8e8403b88b21bfc0ac819c8043000c0308081004200ec0d2805f01e6058433b808d03ce17b41b2845d08da17b432793230591079e0228dbb1bd631d4164408d8006008401d8061034a020402f80f3008a11840f3808d00050c663a4830386fe045217dc45d0741079e0018dbb0a9a37a41398479082a1fb484790251bea45ac21b887c81e701146dd8de7011b153423084790fd60dfc3a484f30229017e0308003034a0204010803b0cee079c04682fb000601146dd854d00da19dc18193b30fda1fac433874909b249e47c9815d0542017c079906904f654d202fc0370cee31d4042827b27aa09a4061801903c20dec02f9030860719dc65580f31be50bee23093f70fda1fac3a492791f26057415080451b760c0c0228dbb00da574c4338c851bd2136401b82fa860732ac6f9803705ff13cc17dc08506fe578a17cc56b063102360b080451b7615340468e272ba64ecc70a87eb09e61d2493c8f93048f0574150824584f60dfc9e841e780c2000c02280811b76008401d86771c2232046f395d31c0e32ec70480f3806e0912040c021007601840d2808103ce327433b82c90cee327400181e7006e571c7068089016a3864ad7802d08da49f421f80f31c6e11841f6855108f21fcc3f5879b0e920b8408a8237070a1212079c0891bde10540ad815f2306277c0ec80f32891079e70682e91c450206010803b034a01847068e3505d2388c01b8003193a19dc04280071c3209f471a8def27221d243f580e91c6d001e70685d5192e326c022806d2b5e3ea4154800701021fe47cd874b27b615bc2ba81f703d21b1c43381bd0019069603080210076000c7198e0f048e38940f381a51c36329433b82c9856e17bc01b95c70c9e071c384825da34640c42368643241a16bc2da870f2486134c29684d683cf000c7198e39034a386c01b8ca50cee079c6f88245810a09f20f3c4612b4206ae50a8e3a834b000c71995971be213ccae98e3908c20dfcacd8115a4f23e4c0ae82a1013719640964069a1aa09ac16282c104890186010803b00c201a404d811503563754230825d034a35b46eb41a58006153423c82730fda423c812813f03ce10dc0d2425d98de00dc001854d0cee3784042827d04ba375a13ec37f04f64ec413581671f4509769d987ed204a175413981e7a2d6378a0d5c0031ba2118426f81350a9a11e43f6908f034b21f46f141238096438c0ae8c9f0312062c880905501f610540d24115813601a40308021007619dc08a81ab006e3e94642804b030a048ca6641ab9f4a00dc00184610cee37a4a548e1d1f4a32141ec4115813606ac08a40f988e2012c33b84f3030a56648348f87059203e20d5c0370cee012c23784f3030a5334834812385860afc07c4115800601a42a6806108c211e43f6876b0096008401d8115082a048caec90e28247153423084790fea1e1402590e302ba06a41f68df4822b153423084790fda40948478115026a137ca54887d1c7904566f98de70baa09cc8b58df4813701a403080210076000c04d8dd502c2376204dc02100761174001806900c2405404d8e2708e20e942a68e0908c23e9470a804b21c60574163847108f21fcc3cd8273191a19dc08a808d04b2048c0c1825c822b1534230835308f1026e0348061004200ec80a8fa51c2a3824139818d1c5102366f581611bcd01a60308021007611846ee8fa5202a386471195af011a327433b84711f4a38640258003080611e43f987f50f361e14034825920aa03ec082810b246256640ae81ab1c6d01a620184151f4a38640258c9d0cee11e43f987f50f361e1404e905501f6041408581a5246201a2046c0031c6a3e9470c95af202a388c01b8c9d08c2023404d8549030a079c11594cd0f2e1c0c1508ad8813700dc33b809b00963e949d98a910fe615ac3cd90b10876110412c9055020a042c872833b02290966025834283cf012c7d28258811b38347d28e192b5e40547118def08063e9470c804b193a4ecc54887ed0fe615ac3ab879b2062123c04e802d011a481a030c0210076000c6ef8e331976389403081e71c7103e6a2f9243220212d405e80f883cf19dc02590e3006e32941e940619c6632ec712803700961534652867727661fcc3cd806103ce10ec21f8441013e08641378fa51c36012c65282598cee02740c29499299908661bf93b104d60264af041e786fe00dc65290b1082e164caed818508de0f34244812c811b03ec82a40619c6638942a693b30fda1fcc3cd876b211e00dc2308df106c652342e9848f082e106c030826f1f4a386c0258ca50cee027482a810502164624872806982ba5332030c04b194a08cc832805f8cee490ca2f85c305f500ee00181e700d2017c030808d212a4e6422a90b10b26160c2b582ff0a9a19dc929821919da0a1c23d8eb727661fac3a48f93054200ea10cc48f0a9a118423c82730fda511c09795a4811b0bfc84a84552162164c2c193990cee339c9298ea32ba6) (q (ReplayFast.packedGroup 6 0x820f9c0af1f95058e019816283a302bc8d841cd80e200520d6c4f106a103260c780c882c702bc9e340f7810e38e47128e1b043e377a04bc46f2ac9010e2b5831b271500e62378310804300541a4800300860054010803908c24fdc96d80f70fd61d2493c815d08c25684044825b006a19dc05a8163085a019c6468deb279613cc236870f012d058e07b8089016a1fac3a4846127ca1f5412d854d26e2019c5198a070996131c51c9179146103dea6281ac8087005401080390006010c12d80f70fd6058c327956d085a388c041c0832ac1058e64e8677016a0d541018e2281ef377407b8749272237bc96d8c9d0cee02d41aa82fa81ef17848d5864b0806388c2169495148a1faa021c015004200e401a8fa504b643dc023835b1c4500e601c8003008641e4001803902c610b42a6846101ee11e20b1c0390006118494f8cbb01ef1fb43b5846101ee4f7c1b140f7a1fe3914060c5ed25b900e606090790cee03dc216825b1b0200e484f82c1058a490c1e4931a81ef01149ff92ca818341e433b80c1085a39e46c083fc8183030412d81cc818343fc73c404388c2566ca224021802a000c01080f702c619dc1a481d1018207ec116854d27661fac3a4927902ba3e4c150846127ca17543f98847106601b43f6886709ba13643ea87cb008a36ec12280451bd631c42168043226e4dc42d281f2845b15349d987eb0e923e4c15080452ba636eca498de883f732ec71340c1808a01b464e8e351c4610b410f8203259638643f687eb05421f2c43387490faa09e40ee913709b24e449b893930ad616542c28def095e102c060867883a337740d6ccbb1bb1058e0019079035a01140b1854d1b760744ae993b30fd61d247c982a11976098c84a8eae83e7125c41641d1835a01140b18dbb197610120b1c1ad03a2058c0f98f3b01620a5a0f9cf890e921fac0f3c0e91ec5073623081cc81830304a4141d188c23d84216825b039b00bc0fd41ad835a073423094a91976425472241cd997639f20d6ce791d16058e12d842d26f61fb43e583351a9d03de010801501ee058c001859d1c7238cc6ef95d3258e386a0b1c015004203dc00181631c6632ec7124163a336005207bd07901ee000c230919b06d232ec73d80452ba63cf4ac4814d1d7d03de001919b1eee3a247af821f1e9602c42318fc50fd611043a48a7a81e30d4c71c4087a02a3892010c00301e2021c00a8021069215342f9846f08c219dc0b1901529524ecc6468deb0fe606142798847006a5334150911f0e06151c0ee828107920afc07b940c82c7405471340f1810e17cc00a8021202a0d247114087802a00840b181cd007a000c2a681e50b2e46ac71c8fa50096096c70d903100ca4ecc24780fb0fda1fd409f908f0eae1e1407881ad0a16144406c84dd010d073600a8021039a466c71241cd802a00840b18cbb0005058e8cd8e328043000c01081cd088211540b190b308c217cc023846f03a252a496e867719e249220e8c46f0cee36449244163839a11540108fa50be611bc33b804702c5073605293f48043572c01041639b024922010c46f20f219dc0e68d8924910056001802103ce07cc116816307b20054001802103ce07cc0b1867709ce11b42ab906703a2000c20f8461269a37643a4939124f237ac0ae905a83a311442539315082e164c008920303a1005600a800285971144165401588e219dc273855720ce0d0c22884a7262a005420b8583169a0044347434388c23e9470a8273083e3e9470a84790fe61fd43cd87851c52091e1f691e9054253340ae818509a206a2116c16304360f320fbc4710459058e0b181f70aa20ba470941f78be610b4a4a87ed0fd61f2c3ea944f202a37542b3937102ba12bc273846d0aae14fa0b1c1630aa2086c71d41638cee07dc018842d0c4252540b187ed0f96103c2b582471bbe115c2f0864b0dfe1852123c471202a08b62f0864b264608b20fbc42d1c1e32042f0864b1c261544a4a87eb045a0fba0f9c1e70042000c0f9834307a60f6420a901709f207dc70a84e7083e4ecc3f58749272249e47c982471bd510561a183d307b2405c6ec841f082905562378154882b3e9470a8c8d04e64ecc3f690250fe61e6c548856b1f4a17cc2ab809d0ca62eac2e895791436303a1ecd0171c110f4e80b8e26868710b41e9804506864dec10f8fb525961fac70382a10e92139c9c892791bce057412243d3885a17cc1a190151f6a37521a1c2e91c2107ce0f981e700420d0c1e6d0171c490d0e01081e703e60f341a180030cee0f6420a83d2883f15447144415a3823234328840d80be33ca1ecc4571f121d3c3c191c10dfe0d946f58e290aae06740af855107da04bc0d443cd879a38e20f9c34303ce0084001842d07b238e4707821f05fa155c70d825f1c7615445198ba1186e07cc17a8bc887b30f6420682fd0ad6087c22b842d0112481405a8557028e1544519440d82c6154471e43d9885a384410f85571c0e384c3288551186d0d96276836487a7470470a43cda382389a1a1c0030042079c1a143858bce0a24a90436582a208521a9d1ab1c4d0d0e1a183531bbe47046ec43538cee11bc80b83111c490d0e21685570676377c6f185511466485461b433b87824052188c55709ce0186833845706a2017e22b806100bd0b2e27383a485931164111c5ed06ed) (ReplayFast.packedGroup 6 0x4245dc80372b8e17bc93e8343087e1c2450f8543095e12d40be81c50c5a2ef4361803f06d2135a1c3c27508c20e1c001945d004e0fcc5c7438784ea1184aa58e65079a39aa0bdc01502ca07341c39017002a05940e6817b070f37646448c8d00a505ee00a81cd02f6108c6eb435b870e10641ad91a288470734642805700a7156c029417b802a07340bd830286b7004c2114303a356552c6ef417b802a0734230835b04e60c0a029c17b0bda438c42f801900a610cc284838d02060e640e9435b802a0734198d54b1ba90c0eaa58ddd079a378a0cdc115225d05961ad901702ca066c181821b1e790c0e80b83310006086c78f941b0052139c39e91fd0e920c0c75f4331a02e118410d8330882b100c39e43319e3e046ca0d873d0bda100a0cdc16506b6405c23095a90336015c6ac8f0f00524b1439e874924f205740a38ba70aa2000c2f6847b0805066e0b2835b202e56a42f98089039a118419880030cee02d420a941b00521d1439e8b8f0f361d2493c819b05c208dc9f8845580ce56cc08581050a12115220acf230aa21052198c16508c20d6c084855d17720cc4a0d873d0e9249e40ae85ed0806010423d43ef9a6e2f0a106d129041a18d2198c55d02122ee42309017039a34e42f683ef274a1cf43a4840324f2057423d416586b6405c0e6801502ca086c71241658aba04240e69017191a38546448e09008a01b423085f304e617b4a7283771c520fbc0b2847b02ba05dc0b99279038a37ac3a587510e924594812879b0fd606d423c80b9001a076422a83310d8615e426a84d70a7214644ff80b303d20a8482e860488f7539423684e70bda1574084887b287a18dc880840b04ce0064009806482cb405c64494e507de15740848c8d008a01b40b2815d02ee05cc93c81c51bd61d2c8b281b5017200340ec845506621b0c2bc84d70d46159222ad357224241820b2d4e508da139c2ae8109031e405c6468e151912321c6458e09287a44045e88d451bd6102c5458b6b171603840b2823b0472476a205d4e50bda055ca0b83fb071a4d5c536440388da01143a487d5011e49e4150815d0c86455c88e43efa02e54fa1adc3ef06b6100c79d8f1d0bda506c39e874924f205742308045011e0a843ea8271005235fc6c0840b1ebe192c23686450c861c3c2d185ab0b5e10ac9218ba7095e1524104440ba8361cf43a4927902ba1184022808f05421f540148d7f039a17cc5c7845d0a9211b48ac83511ec613bc299814f021208249cf84ce880746ac2058f4b1e2609dc01492c50e7a118402b8147174e15242a884030212000a205c1cd235656bc01b804508c21154a0d80290e7a1d2404782a129e2102c6df95c70bde3de41e9800308c715445d3440b88aa506c39e874908c2011404782a129e249e40ae8029006e07345c7854908da5354ae38403030e0414084949d0e1e425a201c74924f20574a6a846d008a023c15080372b8e061c201870f0e12128c1a991a3225e50f42054455806e11846a48d472b8e17bc1e98003088704f401383f32921100e8188faf080510560138ba687df0fbc20a835a887b1184214425d8c8a190c38485ab04b910a6962873f0fda10740a3441588c250240a3440f871a298a1f7c35b07de1054022806d08c210a4a0d802904e2103c39e87490faa023c93c82a102ba3d9c2f0864b08da190c2d1842b095e101476184f30a7e15245d3442986b60fbc23094091e451056230827528ba000c0e685f308ba042420a941b00521cf45c7841f8a9211b42f683a5030e13bc29984cf1602135220ac3a11e463a942a586eb08f2431c81643ef87de0a84aee43ef88c20fbc209d55b00050fbe2ad83ee881f09c4014854b174d102e2d585692202006482a43ef88c204245dc85ed2a160fba202c4df267a02e41b98f40822b13dc08a4403806e40c420b84d70b6a441a0e0c37303b207021adc1cd002a0d6c70a8e1908da07348d58037190a015c23081092b8e156c28081470a9611e43f987eb10421d240c392790e061c3c384815d0e4e0d4c1a186b7287a160c88095d486b700540e6846106b6388c64c8c9d0bda0fbe2f783d388da00dc02281090ab649f41a1843f0e124e1c29e815d02ee05f40e284af0c5a49e4361874d09ae1f641b4c41301fb03f4215435b86d20d6c00a416da0e205b48808bd086b731dc02281cd08c20f4c2a584790fd61d243ea808f24f20a840ae835b1c4a1784325810908da156c8ac86430b4616ac21584af041314fc26a86c104110d6e8d58037194a156c08495c70bde0d6a1e9ce29235638ea1b4c3690029061e02287490faa023c0c3927886d317b42f98045039a11841b4854b08f21fb43f587490faa023c93c82a102ba0f4c22e8e0904e60424236855b22b211cc1d2848f07b314cc26743d3879a09bc1398c810212156ca8585ef04d20e041a143cd8a9611e43f68bb705f211ca1b4c1cd06d238a46568caf0a9200dc2f7810908da49f41a18709270e05740b9927927f637d21b4c045039a118423c87eb0e921f540479279054205747148cad195e17b42f781090ab60d6e8ac870906850d4e21f84ef225e42c21a1d1a317850cd60768146862309d468642fb8dfe2cfa14bc023009e0b3208ac389022907ee5738e72839b07ec8f281cc84c734dc92541cd839a44640fd422d90da39e20fdc07102c6))) (q (ReplayFast.packedGroup 6 0x53c13b80f0829f3cfc0e68e151e1e21b4736804509f200a40358d571aa601d43a2873d0e8220f43ac8081015203c6a408f3c81534c648fd8f9b0d9215bc2ba819f037a42e2040d0cd09d5001e00380f128361cfc3f680810e7a1d247c48161013a053c0548c770356000c0748f67007239fa0d5d481034902a600380f102c202040a784f928361cfc3f693b304e2118439e87491f121d14423879b107a01ac04e85f30baa4c648fd8f9b10661b242b5856f0aea05e40d580031b26067c054414fa8361cfc3f693b304e2118439e87491f1206ec001814f28ba3d8a0ddc22d142a06ae4368e7e834b21b473d40a984e2506c3a2883d23f615d42b78f9b0d921cfc3f693b30e821d643cd8029027a06f4054419f88fe4862040c161013a001c078819f28361cfc3f6846108f2020400185511ed10206a0d87410eb21cf43a487450f3609c4084886d010201140479279054605740d581a505c106ae6c58d8f00d608dc11d8bd11a8a3b0425280b9041906961f28157282d067e04e816108c2001c078941b0e7e1fb40bdcf61083a3da20b0c00701e202740b0901728361cfc3f6827108c21cf43a48f89235605ec0cf8e892a96000c0748f78833f2854a2e8003235600dca2d8e8e82f709c4230941b0e8a20f48fd856b2062123c2ba856f1f361cf403593190d92211c2ea883306ba46ac01b873f0fda4ecc3a48f890e821d643cd817b000609c4014806b027a06f485c80d7007e41120bdc27128b63a340bcc6530e461c5417091250c49058600380f1013a405ca0d873f0fda11848d5817902c2000c138802908c22e3ca2e83e082c346aca0d873f0fda11840b081799eee10747be4161806e506c39e87490e8200a42308b8f02c237146e1945b1d1601140479279054205740428549005201ac8668ecf01721cc40ec8267081e09b20b0c02908c22e3c2a4941b0e7e1fb439e8271083a00dca2d8e910e921184022808f054204245dc803700d643340b08085080a3b520b0cd0522224512078c007013a03c479081cd02c23c7c0bc8f1d02f63c8469c873d0e923e2401c8e6082f754fc0398365094905e623092ed2ab61cf400187491f1205e20b0cf21039a1184091817902c2000a0bcc86d1cc103c6003809d01e205e480b846102f6000c8d5955b1e5905eeaa591ab1cce3cb47c487490fd6285479a417984ea05e40bd8003262a15ac910417ba62a440c2b584a5243d05e6230817902f6000c025803704ea5174035813d004e404490f94910e8a1cf43a0873f0ad61e6c98c87592062411426c848f02aa481c0c28ea882f7552c0bcc12304ea39940c68e6a8247175413a806b08c201147c482a9204e1d2c3a893db1fde1cfc81288670f3611e403b8f9b0d9e0b74a1087150d0a067a078c0f1034a3cca078c46104ea405c79783cd1e6d001e04e80150246001c07881cd1c4e05e4a408e2482f309cc436816d8baa07342308dd92b563e2415487510e924f6c3cd87eb05ba11e438e8e2881e3405c003c015013a001c0e68e271c4621b40e68dd91f121d243f5844a800f03c40034165858605e40dd40f1aa960052003c123013a073400380f1235638ca078c015013a073418191ab01e23e243a487eb0355001e0e685f302ca38d40038ddc82cb118413983cd039a378c2308273079a01b402281650baa3ea43a58749204a1fac30082e5276505960e68e3c824707347048123202e3832091c1cd1c1202747088015066207342308f890e9646ac70785d506c643346f340f98be631dc0fb409d81f205ec0b284610246027402b8f0f1cda07dc79e92c50e7e1fb40b6800302ef55140a3416d813a39b402b8d5900a502760e6846102da475c0018177283609c43a2873d0e7e1e6c7c687ed08f215242a88d99013a36640258677058e573c87194bf06563b0c0ae818b02161b0ca3f945f09ae0dcc00984a11ea905de33b81f71e3e0586a9f8161171d05b62308e61005205b400181770aa239fa0bbcb8f043639ea0b6ce6128361cfc3f6873d04e2118473f8479043639eca7284e70aba04247c68e610052330c663816d048e05740bb8173038a39148b291b728fe06c40da843706e6413c372871f0e460edc50d8b30848f331c661810909ce53940b68109198e330c236855d09ce50f423d840b02ae2ba20b6c12f094a05cc0b6412382f603e40918f3b00ae05947368d5900a6000c0a084611e1e00a480d412382ca05ec07c81cd08c2048c436800306b63c74a0d82710e8a1d0c3cd87831ec6053c123435b90da000c2a681412a7e5242091ce791cc2506c39f87ed083a39fa07cd01702f6059407c8c7706b6048c8d58e732a9610a2091cd671ce2048c7a5435b82ca05ec07c81cd08c246ac01b835b283609c43a2873f0f361fb41c383f31d1236fc21143f388c203e41ad941b0e7e1fb41c3800304e251721c3d1ab2a963a2420e8e8e86b746ac7968e672a96104a091c5e10c96482c229858f2b1e11c41ad40f9839a11841c383f3000610cc7898e71258a1d0c3c18401006e03e402b8122886711841f9842988be000a1f9d54b1ce210a472f4387839a118413a8037070e00a49628b8f0e8a1e6c1f9800328ba15447468c9f0847012c33b809d00ca042c0829231297e0caa1f9c38708c209d4aa583f319a60f3466c43f388c200a45c792c50a921cf43ea836988da) (q (ReplayFast.packedGroup 6 0x57427981e70bc211b432186450b5e1c3c9218bd120e204b41cc830a83cf079c7b041eba22a000c23092c502c31cfc3f684088103001c7d280812356001c00f816101f106ee23680372b8e09720b0c1610052118494941619d124b14230873f0fda55147464081803e001c0888fa502c202041678675198e39f40b3c25f0ca209fc15b91bd146a0c0400c801307a22ef20b0c0291f4a39e40a0811d1cfd0206167830f01024b120aad5451cfd044600380f9a22a000a00fc01f000e03e413b826f0cee000c0aa90170222058422b82fa82c309dc6c482aa822300a48fe8277022209bc6c48ebf04be50549ec801102ce56d20aad01729e63e9473d40f9803e19dc00380f904360446328825f15c6103207cd017003e19dc001800701f200a403a873d0e9249e40ae8f9305420114088864f0e7a1f54230825f27e2139c2ab846d0425044601480750e7a1d2493c806b008a06bc39f87ed0e821d643a2883d08c613e47b38f691b2e4ecc0ca80a881f3007c0018007005201d4040c73f0fda1184aa28fa51cfd00e632782cf0cea097c01b8ae307ed007e88a8007839a001c00f8081002a00e407c8e1901cb10b407240f9839a375c0e68e07085a11841018bd50fd6123c3ea9371095e03be2ae8ca08073001c00f8081039a10b401c94aa81cb051c2a580ee8073073470380e501f2015c01c40e5839a0ba470d408181ca007c0408007085a05548da8f1281cb0204003802b00d6007c21684611e2a011c72f95cd26de50bc101900101ca17dc3f695251e250396137936f008a01ac2168461285e080c96585f70fda1fac15087df0e924f6493c81111d450206003808126de5734022802b00d610b40724081800e02040b0417f8ad645220b0c75f00050206040801f000e0554216816102fe46d402b8d6700a639c20bfd1b51e9905860aa842d196a50bc137856b03f206ec0a392c11ce10556216817e8103001c2169127003e101c0fd80812b9903962308bd5018e0c52040c407085a449c0fd936f008a00ac03582fd28ae07b43e5800d018e4da200fc0070102039400f81cd002a05547088161039a320463e805282c337542f98117805e045a0aac1cd043e21b46ea401f81ca020400381cd008e375421681cd0406087c70887ed0f960054203801f029f10b410187eb0faa4dc4257874924f2057488e40e5800e0bf407281f904de07dc0f582030fd61f543a48461085a00c480085710ad6053c0408015039a05540b08f9324f214a49b882a3057216a20aac42d037503960fb800704061fac3ea87490fe61e6c3f68787085a00c417e8571029e055403680451f2649e42949371035e0a8415182a50d5603942d488310f6208ec170834b03fa06ae0ec8b6c82ab07dc0f580070102005410187f30f36118421680312002073410680ab03560552106c461085a40040e6816083ef07ac00382030fda1f2c2168081080e073400f41eb800e0bf42b582030fd6053c21692cd010200541c287d50e9210b40e68e39013a49e49b8815d095e44720a7c007085a4b340188081039a087c17e856b013a053c13781f9002a11842169001039a0e140b081bb81564594511826104a20c943d2865f291640ec83b4161893237720a7c1cd000e020421692cd043e027400a814f08c24ddc3f9879b085a00c4800821f039a05540b080ab0357459451b8a0f046e171430782e114721c8451d4161a58237720aac4991c6d053e0e68007010210b4966821f013a0bf42b58384813b011c6ef408181021184003842d00560c44203809d16de053c137816103d60554001902b1e5e39942f082c727623aa409988d682c31184216802b0622045a0aac461000e10b40158311010202745b7806b11ae50bc10190010fda1fcc3e5882102aa1a2c63b81ab02c2141c27f92a30ac215f441188190bbe216c36687270e520d5c35e41619e5e35240b041ab8212123c2a48503268a3cbc0b0c0531cc905565278f30829f32d4003409d8102001c216809d02fe1184216802b0622101c0f58117885a118410187eb0e921f547c9852905460ab204ec461000e10b40158a6e81031184003842d0056343413893770fe62084800942f11ae087c188806b080e07ac0128081013a03c609e8002813b1a2c003842d08c2027424885030a0e13fc95187e50d521a9c3938d50813b188443681168103087c230842d00560c442038d0d04e207ac800848f285e15ac46b812f04de52d2003c09d000e03c40408015039a38748d58e1b202e386423081470baa28543f690cd06c637a2040c0f1000e027404081611e2e46ac7a8843d1e9902060b080f1000e02047898461082646ac78a90cd1d4641443f583dc810303c40b080070102000c01491ab029e06ac7a5414f805201ac02b846104ee4b142ea835d209e1d1439e87410e7e1eb46b28d611ace1b2441e875909b247ec2b78575033e04f40de80a901ae00fc02280fb20aa39c4130825124560552040c0f102c2001c8d58081029e3d2a040d54b00d609dc962835d0e8a1cf43a08e711aca358441e8759008a02040544161a02e03c6003809d1e7e03c40b041ab828204740a34161839a385479d814fa5da1cfc3f683dc81e3073470a8f0f00523cfc02b80f10006053c13b8f3d06ca00e475791fd1cd9053e0e68e15005201d439f87ed07e103c60e68e151e1e) (ReplayFast.packedGroup 6 0x1f8c12086d3174646445ca4017813a017c0038035011200840c78677039a02d47c8825b002e03dc2168c8d20a613d42ca85850d1e19e207bc09d031e017c04481cd016a0114077800703ca11849bd8313140e1fac70a82410e921f54996878d24f22b3c9b8407b800e00840e680f7232e01ec71240f781ca001c0e6919b01ed03be0e680e501de389a03dc05f008a10b42ab84e7000e4b2c03d82a12a7503be010805f008a10b42ab84e7000e4b2c03d82a1088e4f0a02fc05f01ab06ec010408783ba008a030c4572269017e02f8021039a155c0308dd9010e001c12b82cf039a03946f0842d26f61fcc4108c6918da02740f28461005e4cb40a7947b093a12542b68de30aa228cc5d082ed05ea09045f88bc90f1a08fc2fd873b0e0a1c9a043c09d031e073405a80e5085a17cc63d406180be17cc0e680611f4a035404e81cd01ca3e9401085570be6001c01a825b009601947c8810b031e194c714855107da30a453c886b2bcd01862f9901480bf0394010809d031e19dc00381cd00c231bc6ef859100be0322030c55709ce021c237806081cb00840dd8021013a063c33b8007039a139c07280ef085a155c96d825b006a323404480b502db4f2cad99339109103be072846d01dd039604e818f0cee001c0e680e5085a376464694ae81cb001c96d80e4829f073404e8c370aa2378a072c02109ce02740c78677000e07340728c6f1bae02d401a825b0aae4f2c503884907be0f5451082d5145d03be01084e70aae01ea072d4c5000d032614d9520804302740c78020813b027400392db0191027600180e5019202740a7800301ca03bc0e680c90aba32246468007006a04248098dc104b63eec027846d29ca4c6c36184d71a6e1c2484281b5022f0c842bc40d585a2375a04ec09d0be603bc07280c90006001c0e680d51bb2080c3f587d5085a079a04ec1cd000e0324077809d01ca115c2c8829b234903be0dd80e581de032400381cd02da039471182030fd61d240678f9281cb05b407781cd022e05bc0728e1482df0734064800708c217b40b7842d1c5210743f5874914fa3e4a0b7c1cd000e03242f680450c421184965847705420a8c3f687eb1fa21f2c3a487d504de49e49b8852902de2edc15e847282df293c714411782da03bc02280c9000e073408b8e1b1c2a1644325825b085a172c0b78146822f07340d78e250192188400381e5022d05b607780070b2e0324001846102da0a847c9874d0e921f643f584790a92096c501836882db001c01e85970832110421d92270956128c0648dc100061184868950b1fc2192435983d2813b027471240ef8192000c00381cd08c203bc0b6803504b60424032818d03f60cb46ec41fb84b6165c8678de304de0f320c6c007039a00d4001810904b6019401f80c90606377c6ec85910c9610b42e58de302df168c178416d8192001c00181cd02da17ccaa580d482db03240018007039a0c0c87b80d5808e322464680d481df327464c80d51bb903260019115035e0324001816d039a001c230910b1c4e10b402382031bc21fac02287d501dd05b60e680c9000e05b421683491c4d05b60e680c9035e38d4001816d1bc20114003846108ee4b2c3f682a10f9605bc5278e2682df32ac654803d010a4f0a0b6c1cd008e552c71340c981f206bc0018007039a05bc06481bb02da375c70a8045085a080c96587eb05421d243ea927926e205742578559206a15048c8905682db001c12d81bb031a17540e681fb085a37646448c8d1f1204240b6874b1f7609bc8128019009e01348679423068e15ac1fa837b0bfa1b949ae41fb839a118423b87eb0e921f547c48dd903cf001c23081091f7600fc077c427095e4cb424780ee831b001c0e68e1b1bbe087c8858e24819305bc00381cd08c2032421681e70baa06346ec8e231c2a096c7c481090e962f441b1946d1bd506360b781e7039a001c2cb825b03f638640848fbb219e09bc0c6814683f7001c0b781cd03ce096c2cb81fb1bba3e241548751108e4e0c91241fb800e05bc0f3825b0b2e00f42ea846103f601b47c4874b0e9240943f5847905ca477c7cd41fb800e165c12d81cd02123eec867826f031a378a0f3c1cd08c238cc70d8ddf1f121d243f5841d1c7503260e6816f03ce07dc0fd8e190192375a0fdd37b0fd61d243f687cb039a3e246ee8a4f1bb107de1a4800683cf07346ef80451c360c4c6ef41bba216001a0d7d19b000d06b61428fd323c6076c8f741958bca06b20b7d40f000d04662f3811185124ec2074c453216102a60b790a281030f8c7c3401f823249e200ac1030ec9001e003801f222a005200fc007149a007c0888081202e117c2308442810340f4230873f0fda5514791401f83ce001c040801f005211840549115000647f49498277059e1ae48d580371b7e3b3404282ab04f902a60f380070102007c08880a908c25172054d193005201d439e874924f205747c982a1059e1ae4054864f264a06ea054c02900ea1cf43a492790e7e1fb4022846108fa00a403a873f0fda1d043ac806b0e7a06bc3a28847107a11840748f79276617540ca8833015107aea33864283cf001c040801f03ce00a423091152526000a0f3c029039a44540f58f5f03ce27cc03941e78ca200a488a800323fa3af412f8d81059e19d439e873f0e921fb47c992790542))))) (q (q (q (ReplayFast.packedGroup 6 0x4bc8f540ed88b61784236835109b20a2c24c864b25924694372856b0d75031e1f6854f035101fe02f804508d2192c2f08003192a324407680c71bda1fbc26f80b9003e0574084855b01e203dc27784f1200e186403f861481ef11b41a840f188da192c21f9387109214fca1e87090966440480385cb0ba216bca5040ed81da0f0c21f8149042903b6001805f192232540448069816a1784144837f00d1017e001805f1c562904740405f8006017c22d864b0bc229046658ccf08da0c141a884ef01e1017e001805f01da376c64a8c911c1637b43f780532356000c7108499017200b470b8dfd1c620fb42a794d729ba2054408815d0f361d643e6959901b6452c15081f503f20b62078d007084903b600195cf05ee376a02fc003053a324402f40d585423e3405c914303821cc2063cdfd2b1237b2056c3c31d61027e1f6854f185102761f690ae812b14d403fc3b101fd005e72a8a8d1c8d001e22d836c8007000c07c800700064b1c04a80070006005c03f80ad08c2009c81e91fd0e7a1cfc3a487ed1f26551415094931d8502560038003258e000c00b807f015a3e94230903d0e7e1fb40aa402184b604240728bd106f9000e04a812f0042005c0038597216210fc252813d0006096c0848fbb17a236148678393025502562308021000e165c04a8045002e009c039873f0fda3e3c0ae809f278a027204ac021000e442c04a801708c2027ca078e71004e0cd204fc003012a118400b8007006a096c010859701aa05ba04ac02100fe001c00b846104ea01dc39e873f0e921f543f684790a920254022927902ba096c2cb90b1206210ec21f809f0a7d027612d81091f76361486783ab073e400a04ac021013a025204fc4af097603f204ec00704b6165c0848fbb0502433a04ac461002e01fc01080070b2e40c4247825b221609d403b873f0fda11e43a087590e8a1e6c001854d2a8a009c04a809d00964df43998e48813b165c818848f221600d482292071da10256001854d0b2e42c421d825b2062495c8858e8d04b6090c01a804b013e3eec82281050216132491b80950b9a068c043c1130b61008600b8007010e008406380571ab2050c252813d013a3cea063c0c7010e01fc00b800704ea03c425290110e7a1d2493c815d29bd00860638045010e001c01a825b0041031e0638087002e001c07680f7281e331c661814e81ef021c0788016812b48c404a959881db005c00381cd13e6503c0a18e78818f021c03f85f3002e001c230842d0056011c1888057197e050c252813d013a39c2043c007006a005c0e6846104b6021c022936f018e015c6ac802700e63e3c39e815d0e9203b479d80f7022f04242ae811d01c903de0ae8d5900ae022400180b5254256d49e581171d5d03b600b802708c20cd2063c07f010e005c9b78045000e096c2f98035039a1184091827500ee1cf439f87490fda49e423c815d0a92031c07680f71b1a36440848fbb009e194c08086c3263604760ab83f503a503de0038dc100fe118400b827500ee1cfc3f684790a921cf40848bb90e9249e40ae887b0e1217b4201804107dd03b62a4815d0112000c33b80b525425514ada80ed1b223b0408b93ca81db3664a7193ca818f01fc230801704ea01dc39f87ed010e048c9b7817b010e01fc00b812304ea01dc39e874908c21cfc3f68479039a17cc22e80c70006042420f40c7802e4dbc02284612542153475e83a11ec1021e003801708c2031c0438221281e009c001807301ab1cfc3f68176810f031c21680d5000e01fc2f9801708c209d403b87450e7e20f43cd88470fda11e4043940f01da39f42ea91fb262e15ac0bc8e7e81db330c66394e501c9021e03f8461002e09d403b873f0fda031c21680070006551473f802704ea01dc39f87ed08f21d043ac87450f3620f412d80350096411407691fb0ad648dc04340ed84ea01dc39f87ed006a012c12d80652a8a04140858f692a8a36640f8867701ed035600b800708c2031c21680d5281e39e401380ed1cfd0356063842d00fe005c230800301aa556c79d40d584ea01dca2e8160818f4e5400b407f800e031c963807e818f005c0d7807f1f4a4c2c00380c70c4231dc6c48344813b03bc001407f800e096c06a910b023a06bc63b8017039a02746c4807f029f03bc252411d81aa06bc0638007002e442c0a78f3d004e01cc39e87491f1239eca078003023a3d9a0b7d1df00ed03560038349035e035479e8f5f018e06bc00b846125da556c39e80030e923e240d2414f91ae005a063c1f7000e03540d780c71ec9045e276921a818f362406340f7a4620caa077c17101cb096c01a81091f764c6c02783fb022d0356003825b0139031e63b807a813b001c01a801703ba072a03dc5ed04b600d41e490d727860dec89082c128bd017e12d864b254e37042c88243006a0a6c87d8329219e430495a83230dea019433c84c309921232010c017005610b4035800708c24c9c80081cb0fda031c955401781aa03bc04e8007039a118403d801704aa039421680210e921facaa28e288043008404e805f00f603bc0e68017000e0954072842d0aae32340c786771f2649e4150815d226e44e42ca913b21790396167809d00be011403680e5004213e400381e508c24deca4492cb0fd61d243ea939127ca4dc429484810c4612c440288010f22) (ReplayFast.packedGroup 6 0x38600d810704ea03fc070886d1cee3a04723949f03ce1bac26f88b1228d038608480ff0292038402380ab1eae08ec0e740e19996333c73b80e10aee00847314107861a376a06ac15d06fe0974048401b80da006c7168f59005611a402290cd1d8e129405c92e70e7a1d247c6872d1f123e4c0ec8f71054241cc2f6840306e6450c7b5401b80da03fc00d8c91192a388423480d5020e09bc0d5811d03ba00d40ab855b02121bf40b990d713920e4484c852f03a505ce2f681b32179041e00d846901fe01b471080d50ab6041c372811da6aa123c7108c95192204740ae817d24f203943a582af1c1504769aa84a902ae156c0ce843b09ce042408e943d0a7e045c88084bb0ac9041e0ab8c95192204240e681d302ba49e43a590250f963e6c5cd817281ab38ac375849901aa43346f687ef09be17e4a7040d59c563254648855b0212041c6f687ef09be035495d857702e738bc03d8e0a820f05cc0a481cd03a5006e07f855b0212006c0ab8107219a12940da89f4820f09d489e81cd0e7a074c3a49332803709d407f855b0112042422e90cd020e1bac6ce8f571d8a00ac113935b08d201140df81371eda1cf47c782a108da17b40c3815d0c86006c1d2410784ea01b489e80270e8a1cf43a1904f107a1d247db85d30c0a09f47ab81071d7509f62ea8437037615dc6ce8da11eda01ec792423b8dd607320e2c109038a45920e6c23b074e0e8c54581cd15d108ee5598be116be032c1cf8c18836b1b9c13a913d094a1d145388b4915d21e6c3918b2f05ba0b840da838d054a0d645628b2104760dd212ec2a10a6d091e18b8b5e848312640a181f529fd08fe24c823d89be02e48c491430a1e035c06d95d7069e08ee3db87630db1087e26b84cf0d8612d40bc935722420d1c8808013207103fe0018163028e38c407f948104763dbc09d821e847703fc00b886d1d0e3dd411d91ab1eb908ee973822d93f21cf2113c24d1d01088686687ee83e307c47ad40ff828e38c411080ff10da3dcc7ba8f6f1d0e09d480b824d1eb9088607f886d028e3dcc7ba8e870346137c10fd0cd1d9508767648e47049a3aea10dccff1d0908568a3873d0e92009c0358e851d92041e022810681ff17b410a886d028e3dcc7b78e311d0e09d480b8469082a03fa10ac86d0bda4334109c1471ee638c47438ecb04ea01ac0139147008a1cf43a48107820e1012106cf5d1c6206fc74342038052191a0fdc271049907de1db83b905360c920f8cf391f1239da0f3c4991d0107560018f4483a308f49ad414b8296444c0e9904317a107360658bb483971d2c04841c180f63a120d1c1a31f1106ee0a18d03093245f20d7c0cb181506ae13982751c1506a62448ae0834b036c91d850e83471d4c0b340ad815a161c074417182824c1c7dc807e82530ad400e8170812b0a240a480950429049e0938129072e04420c6c229044d05ee278835281bb054406e41718cde05c2054c5f1015105e635a862c82ef00bc54640c3aa16030a0b8c66728c505beac383ce82cf01b4438410384b600d498d9121020602d47c8416197720f1c0ea4155806a28fc8678fe50169053e5a48b5d0e4a2cba091d2dd02b5044600894ac81ff3d749ad8e3081fb2d2c5a08b4f16c503e67188f6f1a063d7207bc3bb07720d7c7f340f18026105a03fc49900fe340a076d14b10264ee2070d00f1d01035624c86ba815b00dc2518bc681530a2410e409589ee549a03fd4750a21005e00b82cf0cea193415b82ef02cd01a62cd8678802f086c00b405f82fa212200bc003002e017c7a180691d02009c03585e123363c94138941b23a61d041508111008a000c76280b903561cc2034c003002e36846ce82c700961ebc238864b0bc2190c94680a30b5e14c49158539248653ba024c04b04b600d40f8945e804b4404a2f401780be01ac0018017008a009497680270e7a1d043a48f9300923ce406a845301590126001801700be0094976873d0e923e4c1508027008a01ac2f091ab1fa63c6c138840502223aea012c01700be4bb439e87491f263394150802b08d201140a18f8f02ba340c2b580710c96009402481090c96178423693250ab64a3407880f70c32025430a4049811202d40ad89f4804b005c02f92ed0e7a1d247c982a10bc2044200dc5ab0a66082200bc05f0c961784001814325da1d0c7db80171cde11c4012801b1e71009600180171cde357c02b805f25da1d0c7db87410eb21cf47c680270932014c7738a8d2b9e3ac200dd58f238a1b9426c95570a1d005e02f92ed0e7a3e3400191ab002e39dcae788091d75005e02f92ed0e863edc3a087590e7a000c0128d032336006c1388069002e21b424c8f8d004e050c0358ccd1c8e137c05c884f29ae450c85c80db01ae03841e58049063a1cda00bc06909324bb43a18fb70e821d6439e8f8d004e000c00b807f1a362a3467a40178932005a03fc64b0bc211c49918d030ad61f9c1638ca30e1e190c0c4807e80d3000c07c80690152333c07640f99966332a034c0710c96178423695cf264601a2076c3c30ab605cc078407f8b5e5284169401b89324bb43a18fb70e821d6439e8f8d004e17cc731801b1a86014c76d8a8d2b9e3a9a02fc00300be38ac001845b1b3a192c2f0829e80bf017c03f803303a2000c01982f701f246ac022846901da3aecac48ef081f3)) (q (ReplayFast.packedGroup 6 0x1d24731927908d202be0ae818700fa505a02cc5ed002e38b47418ec700d600ac9ad80b9037e01143a0910f0e610156116913c80a709d411680748037000c00d4051846e46fa026c6530029006e00d80af006646c400a801b0ca6005402080af22ca16ec4a3804d04c2042401985ed08da156c5dc909726ae015200dc01500b2006c02880151afa0104029865280370164710801b002e466c78d941b0e7a1d240f8401b80b239dc7108015003611743298f591afa010408480bb00f63c6a05dcf570bda11a413a804128361d1439e883d0e9245fc93c856b02ba11b42ad8351030e18bc29991ad04110166436805880a3179c0b280ab008204248b294e90b8a1704144826b00a21ad432f866b29cd01461308251015605d402894712915016605d919b0176016400a8653192a033e020807a8177016400d8e2b0176382c0698ddb002e38bc018806d1c5601147c4874b0e9a1f2c8a581ed019d034e6ed8e2b0176005c7178e0b006201b471580451f121e043a5874d0f96452c0f480cf8e6202e48668dec8177382c71681ab0aee45fc41c87cd2295016602c919b00b2005c05d80ef1d0102ee02c8017017609c47318f29045a041a05dc0bb26b61d0c7db87410eb21cf47c6802b03ce050c86680d31c8d02ee02c824d0175016600a865300b203e47b58e8104ea033c0df40f980b2005400d8653008203e46d4807a81f300ac13a86eb01f1016600a865308ba00ac02b80ff1ed63a0479293a50aee11a42f6873d00b2123c084846d0ab60d441ec818681ff015c00a801b0ca61174015806b01fe3c9c741941b008a06fc39e82a10bda0e842028ec681ff015c375802b01f34d6c8278743086e3edc0dd407f8ad6467a02bc1ab04e23c9a00dcf5d10da38c400d801700563dbc7438f75055211ac8cd8f2b28ca506c39e87410e921d6407c8241011d006e00a865323ae11747b783a10bda084a00ac01b2356000c00a807f1e72006c43691951cde011423481f31c2e023c3a5873f26b64b9c1378143273a1bfc7a14015800601fc79c8f1101fe385c00a8f432902006a00ac55b10da39bc022801b021211a40188d5f00ae050c9738f8f0e7a05743a48f930542043c36186c105125004a2181ff224200740f081e307024ea400a410fa5ce1cf43ea84d509ae12bc247842b02fe467a03fc01b235601fa083c027283601cc0a18f2480ff006ca40800300fe466c00d407f80fe03fe8d9801a812b179c14491f080ff006c2ad810910da005c5dc807f1c42382c7158c911bb638bc0188f890e96423c3ab876b012a37b43f7849901a708f4a6b407f8036156c0848bb910da005c0698ccb1cee398c740802b04e2506c39e87410e863e343ac8fb702860254144821d047e01fa069c01b002e034c077cf571e4a07ec7b640d387ae02ee43680171e5209c40a185e7043608540ae876c803702ec0ea80030036405c00d93a701763dac00d80d31c5a552c74192ed0e7a1d247c98f8905422d847b840d381763dac00d8f271c5a00a4138806b2a963a0c022941b0e7a1d247c992791f120a840ae8f710bda10140698ec68177006c1a4801b274e000c00d90170176006caa58e6f008a11a408480ff1e86385c78882771abe015c01b92c50e8a1cf441e87492a0a023c7a382a12b8e156c23681870c861c242d583428177000c05d40cb819a451c2478745206220f42b5917e817706ac07f801b0212552c80b80bb154e2f2c0778e2b1d023c940148a3728361cf43a48f891eda032c0838c3c81df1bac61e80cb87620eb40d78b32817703fc0d5801b202e552c08480ef1c563a04792802928361cf43a48f891eda02ec0838f9322ca53a450c80cb05420c7a083c7491c563a0403580451f2649e42f682a102ba034c76280b90e5a156c0ec8337036902ee80b8d9f28361d146cd873d0e923e247b687410eb220f4014806b1b42367401b8407209e18142eb85d90ad615d420d842f091e12ac25185ef0fb619e439d8045022a02ec25290b881df03fc0d586eb01de156c08481070036459413081092b86013ca74803714b20ec41ce83a9049205841324107839a075a077c0ff0356006c3758407085e1f6c3ee87b30ece041c08780ef03862f6a077c6eb202e04240e680ef031e2d245388b2f036e0fac9f38ac4821f156c62a410781fe06ac00d90170dd60424083811d0a92405c08480ef021d04761d883a903622a2c5b58bc107d61b62087d017039a2ba40a78b2f0736043c1f48b211fee1c02083cab301de2d7c12381b107d61b645c140ef82860882070d35716c1006e0018163003603fc7a28f39202a39bc70b80e11e8604246af8057023a09dc78880ef094a3ac4973873d022e3eec3a48f8d02ba041a08ec01b01fe3d1479c8e1701c23d0c2ae815702123ce480a8e6f1e8a357c02b935b03a21cf411287491f1a3c4408b80211f7605742528eb1020f00fc21a40e18286126475c8f11006a1bac06685f90b4e4e848a540cd82861bac8a381910e8610dca64401b82c6006a065c9dd13ea032c0668a250342290a06ac4ed01aa416a00dc01b01c2092c74140e18036041c07f80e110da09d40ab855d1996333c73b811d0dca4d542478149293e2d2475c87231cc62cbc1fa80e482934d54247855d255211045d892dd1cc504760158ccf1996055c2ae81d1209e15dc2ea81c11cc5) (q (ReplayFast.packedGroup 6 0x126488a823b062304fc187d271044d0c368a587cf1f6e126400a927102fd0396167867501c90c2e93c874b204a17fa184d12128bd0c16106827302d90c0e05881fe8603111c0ee93c30502008c6329120807300e400042fda5b6068217dc02701724cf48ba872c81370dfc04d42f7a5b605ca17ac759240d031e09a9553101e031a178cd2103650bbe0bf81d32a46089a07cc28d01f10ba61d0822c857b0af40c342e5a3fa06aa16cd271028d0b5611d81bb00aa0862169c0b513dd0b46632906e80a7009c02942c5826a050411642c18342080c11642bd804e47f215cd1fd035d0ad609c823c855f00a4a8342ad89be1c32155c3bd29650a9e0f091dc80bf116c02f4049877a01220bbc49902ed0916aa7844d04890a96235806d0baa0a92029c20d00a607ea152d35124f50a8e82d93352aed000e00187ee853f000c32d429d80063dc213ec00319ed099e0018da884cb000c6d0425d80063242126c003191d092e0018e2e8493000c6494247800638b2120c0031dfd08fe0018dac8477000c6fe422d800637b2113c0031c6108960018db68443000c6d7421f8006347210ec003199d086e0018f268433000c77e4215800610ba109c0031e8d08360018f428413000c6af41ff800638aa0fdc0031ed507ce0018d9c83e3000c7b741ed800635da0f4c0031af5079e0018f5883af000c7ab41d380063d720e8c0031de1073e0018e76839b000c6bc41c7800635f20e2c0031eb5070e0018f6c8383000c7ba41bb80063b9a0dbc0031e0106d60018efa8367000c75d41b18006391a0d7c0031d8d06ae0018ec88343000c753418d800633d20c3c0031d8905fe0018eca82fb000c758417980063c6a0bac0031e2105ce0018eda82db000c79241658006382a0b1c0031e5105860018d4282af000c7104155800632520a7c0031d09052e0018e548293000c731413780063a0208ec0031995046e0018dda822f000c741411580063a1a087c0031cdd042600180011dcd014602882de820f478c7e981dd072a0634107410382be3e3a07fc57704e63f2207cc0bb061103d63e5825b140a353a00ac499002903be32f86690b421722076c4e70aae096c0b640e58c9e11b4273855720ce3ef40e385af0b561c243878d372486087a06ac5fd29a61042069c0b108b23f12041c2550c9e020a067c15101a9032e27a858a81770fe492040af81520e0406181e1230a0ed203ec2a11f8101069de804080bf179cae44059894e11448b9955d1699015ea8d84f304310106ac382890bce04641bf826b003a07840f182cd230a0cfc19783df0f7a0ad421f86fb29da187200ac0b9005e137c09a80ed229645ec0cc8b9e8003000480b80148037000c70b40158006006c00093a71c5646ac00a865310da376c64a80410bde43346f687ef09be02e400f815d08da05ec084855b06861c242a1401b80020d24001801b000246ac01b8f111e8a3d0c0148277028601e43a28743107a3edc02b86eb028d015e30286010ad610dc849841a8037000c0008037002a0104084855b1772006c12d8fbb0b2e039400c83f502fa5344801401b800246ac43693a700ae006c00091ab002a011423481070e7a1d243ea8f9324f20a840ae8653002a010400081090ab62ee40bd91ab006e11b402f95c722b214fca1e8709096605e48808343225e1b0caea401b9d063a040658e86800321b400d80010043000c79c401b82c6000c00080210035013626f813b261e4ba2010ce17009a3c44a4080211cdd013614d80ae804301147a180171e8e11ac015806d0932050c68192ed1f1e1cf43a0815d0eb21db415390b88037000c0008e6f1c2e01340ab802b0002357c00a80410212157400d8f111f76045c010803f02ba1294431401b9e8a089400d404d80023d0c7a28e171cde357c00a8041009a3c440a1802125ce3ac43a184691a06547c7db827c809b00047a2822504ee403a00dc27703a1000602c80030036446403e804d002a39dc05d8f5b1c42096c01a919b0236438400040bb80fa00540268d7d019d01f602680d30006013400a919b0ca6013403e801b2232325400a8041017501f603e804d01a7466c023407d800601f2057c25b0b22055203ec04d002a466c329804d0036446400a80af00f902ee5b083c9058a0b0408140af8bda466c12d8035008209bc13a8fd1213236a416282c10642040a03ec015003601342f6825b03ba00d488c8b610502435c150863721324b7c106838b072e2cd2026c04d00b302ac03e404d80360164a40804c80b3000c00d855d0212016488c8e211e3600a400a801702364e9439e87490e8a1e6c0358e771afa23242f680411f26011493c82a102ba052c75d80b929ca0ddc396821f03b2146c1339073071a400a02cc05900fb006c2ae8109002a01040ab8f1903ae0fd48b281c501ea408a02cc0030036446400b8057219a016202bc1ab00ae38b202cc5ed0aba04240ab80172232005403e8e2d1d063b1c02c802b26b611a402281370e7a02bc7c7407d8bda15740848157223200540208bb929ca087c247807d0176376c6f68e0b00da11a4022802f017249ec3e481870e5a18dca9940bb80d600ac9ad81d10e7a15dc3a48e631d4e3e4c02280b9054254cc396407d8aba042488c80bb1bb6382c234927b0f921d240c3927900fa350205dc55d02124d6c0e8873d0aee) (ReplayFast.packedGroup 6 0x50c013903d0e7a1d240048f8f028e023a004c7410eb21d1441e874704be054c2ea81430072009c01f800920aa059c07d80d7091e13f481892270ad6180c13b81610201051e0ae84f9017601c40ad82a104890216223844122e6105c36e956680ab00dc02984f9017601c409d815b25da1cf43a4837f00aa19d4104808502f63e4c93c82a12bbd04ee2ea80530286101c05d8071011204ec05a82d525da27b4a168747042a059c3ed84dd0f660de44f4837f00aa05f209dc03902a64b1c0808161055e0892080c27b006e021405980c3856651a2059c27b054e097c9e583092486517c1fc86c306e2006408082ed0165014e01c82cb202e070c02990170072070c05d81b5258e05b413b903d0e8a20f42ea80c3219640c2061d0170072070c05d81b5207a07cc1328037010a097c39e874908d609ec15380c305420acc047803f28bd04ce2519562801f003c0e241298cc219b41c4812881e3561c14485e70946030405791a30b0e46b40f182d0815f0a242f384ab0dea02a405781e115ae0c92060c2890bce114ca2180c301e102ee88a8000813708340da81ff03f644f43a087590386175409e827510a615ac02381d7006e009c0c3957f240d020e1cc90ed02b501ee02b815a807301ec01c800e80f7026c007901700f6020c00b806d008a030410c81b503760c9c13a813b09be01dc39e87490175030604d800f202e020c03d8017018204940d7817d27ba05fa060c1fb041a061c09982751a11026e279800f00f601c40418089016a005c04d8219018207ac0b940c19a36087c1aa409b808a11a403d819b09e6005c0a080c1028e093c10d80290406026c7c7424f833601ec0a0814709e609d4a138cff01371cf40ae87491f260a8404d41478182066c03d81410106005c00781d502ea4b1413b87431f6e0b240a3419b89e6003c80b807b00e2020c04480b5002e07ec0cd816d03d74b1418c873c8337405c0f9826506a901ee007807b049d031e063822680f701ec007803703d6066c0228469057a0ae4ac4818c857b562413e42b99ab6003a15bd589035d066e022846900f607acac4822c80f701ec19c800e80f7020c00d8089016a003c0aa825d002e091c279803708da0dfc060816504e6066c03d804508d2131c03394e9046e16620cdc083003607ac04480b501820594007813f02aa0974279803708da40c4ab1819b00f701ec84b84f31f29066e2b58017048e09cc12e8155001e152411386eb1ae61d2c0cd424f843e346c15c41eb801e093c0ff826503e63d3a041c0831ada0c9c12781b509be07ac00b821900da011415b92db02e64b1413b82fb0e79020e6b681eb002e0af40418125035d020e0f58d6d057a049404192c505f9020e0928141001e1d143a1883d1f6e05fc3758c7f24e210dc24790310ad6180c13b808303410b2e80b81fa826704bc099818708a248ba15ec00f202e0af2164c54f0dd649c417c931c83d7003c16786b903d6087c15ccf4f047507ae0f59253001d07ae6b681eb045a057c00b824723123e344069553044d07ae00782cf0d7207ac127c46d0596003a0f5c1ff04ca3d3a07cc271043503be00b81e681db4c1c0cb40e5a03e0f1a067c5c12645003e00b800e81773e4c15082fa80f70604a1e401f817204c40af801e801f003c04481e700f6000401081d10176055c05a802704ea4e94178873d0e920e840f5845c817701ec00081d1008a11a416481d72b1242540d9407b80f6033c0ab80bb08ba009c8fe83a1036502ee05d80cfa22a074205dc027008a11a40e681c7027a40f47c7873d02ba11b42738557287a2124127864f01dd01ee0e681c7016200cc327825f017603e47d0400f81da00ac038800f08ba033c00080e5019e000415c81091a3606d45d7814309321d0475c87cd02e600d403d42b9819e00ac8fe807108ba0e8415e817d27ba0bba067c07108ba00ac067911501cb08641d082b8819f01c422e9115019e06d40a184991d720bda067d03d0e863edc09e807107420af4177849924e1003e07680e5000200ac007821908d240f415c873d0bda1d24067400f80e200042a282e90212346c10f8baf0e7a1d2493c815d08da139c2ab943d1092425c880800f00ce52fc92142e980e200042a2903d0e7a1d240f5cf9324f20a84672815d08da139c2ab94d5287a212488093cb00ce56cc0079039248503be3a4927902ba2b8c23684e70aae150c077853f0e1217a431c84b30cf21b042e740ef808a11a43a487d524f23e4c0ae82a103d503b6077800101da0ba418981fb043211a40229589212a06ba189c001005e0c4c18e8173036a15dc24c914b0f921f3c7c6875b1f6e425419382b5856a535a18ec313008a11a401785ed050e425418a813f2b1206842bb830c862f15dc00a4315808a11a40c380b90262057c95091830e9607643b5922d04d50c4e0198089168a427c1508f930e961f2c03d430b817204c49b9407b84b6414c2b5914b04ca01ea183c06d09be057c8c542e9859203b6000823b08d2011407681ff08ba562417440ed8002151400d824701da05942bb82730bda08ec273822707da4c7c15082bb045a02e4098815f003e10dc18542bb82a20dfc29b40ed806a09740aa80ec81df039496d8313016200cc05dc2cf0cea193c12f8fa101de4f2c15d80bb060d0c4e123816503fe15dc8a587cf1f6e)))) (q (q (ReplayFast.packedGroup 6 0x84caca803f807e0216006800903fd00fe0068009006619d41068265060611d201dc03f001a002401d81ff048e115c04281250e961f2c37f8385249615ac24784a7005a10440ab4085801a0024a7981fe807700fc042803b001a00cc8d981b50516179c0b5802d06290216019800d283e07ea01fc03f010a00340fd800923ca091a042c00d001202140ff81dd08ae055412e86ff0152010c131408f800202d2021c6730cc616245d6403f843600240b2800d007605b200fc4f10dba0d42007c0f1082d003600680bb007e003c00f925303a1007e00f803f011e175404a8327017204e426f800f08d601b4017849902ce1eb4152875d0f9205cc06d8043229500fe04a813f001e007c23580b124a6023c2ea83070366097c186856b0aee06841478a3e801f023c00780bb003e00fc84a81c9034500fe00780ad015e007c13985d5055211ac01f90951f1227c40d940af81fe007a056c0ad015e42540d0827d031a032c0d940af815a02bc04a81a0815f007c0078f8901ea1d2a056c00f09be068c00f400fa12a042400f817d09be02e4a958771001e059c0ea401f8072007c04a81aa803f00e426f80bb003e090204ad0950019023e0069095001e00e414e80450176086423582b6801f003c047800d08d60a2c2f39095012a011484a846b0072022415e958924c205f47c4874b211e1f2c05781b3015a0302057d095027e12648a5856b00be55540bf40ada4c21fc49cc80af0159025605d8173064e00b4141408f801a021601c8089011d003e00680390112023c0429289001d023e1458a2d00664984083408580720114234800d0066179c1458163006205ac8b481aa80ab06cc24c90fb04b6164418d90cf248a036201fc15f06c6072a006c03f001201140068157006e02ec11d813f0072092c235815504ba562411684f300aa46ac1238085012a023c3a5908f061d025600482a10552553c00d4055801200340ab80552356091a02ac00902ba49e43a5908f017608ec188803f801200340ab80370072092c2479031178e15ac123803f02ba015493c403f801200340ab8037091e00e41258bc7048e40c42b5803f00ab1d2c8129551044d00fe004800d02ae00dc05d823b0072092c2358bc7048e1754183822d026640c4022815504ba023c1508129225d003605d803f0e960494004800d02ca002424c823b027e01543e78fb7226e1644187824680ab00bc24c9273082100fe004800d02ca00bc24c80bb047604fc01c824b011240943ab87cb082215ac12d803f01f6404c7dd80b5219e0a4413782472a0a089a01fc25b006a126401784110ad6036491b803f0636077cad98211010e47fc05a400d8012126401780550e961f2c208856b24f6091c3ab80bb0476423c3b58177045a1e1c09f806d011201140a980fb001a036c005809503fa08dc03380b504fe031204ac039001208ec044826f018a02d403394e90129031632886170dca49bc113400d805e03140f7800c82a700e404480d903ea07e402082890bce194412f8b89150e0a9c11840558176049400480390496011423580090476562493c8f9300aa08b2092c0390012092c7c4801a80870a3c02141038ed61d5c847802f09320ad206fc0770f124c5a048c2af02fd014e7e981dd04520a5a01fc4992296417c06c4009817600fc00480530e961cfc048819703a102469008053807e3e2401f82cf007202ec0448241207a1cf43a48f8d012209d4138805302c601048f1813b0355024601c80bb048200240e2903d0e7a1d2401f80df0386126409281ab08d206fc150949302c64b0c048805281bf00e405d824101be05740af905b0355037e01c80bb0206090201fc039007e02ec1208009038a084c81e87431f6e037c0e1873d0e92009c2ab84e705ca054493c815d25322e7412f919117a24e1c2a084bd0a41037e09e84991a0615ac0e0854f24e2144414e86e5052a2ea201fc675017600fc0dd804501bd051ea3984c700c1037e05d821f04be09ec0a38173006a44dc1e481dd041e51bc98d8309078a0ac406f414784f602ec12f800903a2087c2358027028e054c097814327ae06d415982b1089e50520a9d2e71f1e1cf40ae874922da09120a3c0bb00120744235802700da129419392e701721cf4396874903b2023c15091bd27aa08642e9957482770dcc18540b38026517a01fd03d0e7a1d2401f846b004e02cc8fe809102f902ce01f86750165040ea6d903c8167040ca9485e7207a1cf43a48039004e47f47c9827d0542525c0594103a07a1cf43a4846b012304641508449012100fe0048027007e008481e873d0e9247f47c9927903660156150815d048900fe022846b207a1cf43a4808f0542009c09e8f8f02ba00fc02a824503a9015681e8745107a11ac39e8749027a023c0138f8f02ba015401f82a1048a0a84a49817480ab17549d1403f88d600fc013813d1f1e057481e873d0e92023c1508745107a1d1c33a8039035e05f40b384d90baa09f402a93a30341015612f803503ba44e497c83c928de111c8c88465263500fe09e8027020500268d580090176086481e873d0e92014c01f81d480a700e47c4829c807f00241338da500720402004c053001200e405d8241024a06ac81e873d0e92088411f80371f2649e4150815d05fd002609d8053007202ec02a81530012087c080400988d6) (q (ReplayFast.packedGroup 6 0x13c0a540318012003c0238385002e0114020804d036204dc0d68149039e00040a581150a9e00e4018404d80120114000814b026e06c409a803302b600e416940478012003c0e78017008a00040a5810f043a047424780470292014c1c28115026e01042a781b1026a523440b87470062080c019811a806300241c281370296523440887cd102a1e6c26f81350062179c144810f009a046c8f5805f0dca0e748a580b9034a09a40fc81f5234d014e00485e70512005c10e811d0ad6014c80386f501520e040f08269059a461419794ec80a7002400b84a1026e013e02080150361011e0d6803509ea014c24493ba801f002400b8045043a00dc229859d001d0116004821d023a011c08b91cf0012013c08d81cf008e045c328804500b215ac08a82951a9a04dc2a7817080b300240e78047022e013c08d94f31a0604da023c00900b205240339273008d019e0048059029200d412a821d023a09bc89b81dd21320f24a37912100ce0d1c158909b046a0e2c2d98d3c80cf002402c814903ba00d408e83c9043a51bc890825501ce0192023c00900b205240238067009e214c08d40478012175402340678012013c08d813d0089016602c8009009e046c3a292c480b30024027811b00b2073c2bb8277043a047441e806706660cf41a0825f0612004ca8091fb029d019e004808500ce01640e7804f0236011409e8eb9091e17cc22e8441043a0474036855721cd021600480670882087408e810b020a01b613d82a701860d1a033c009009e046c02c81cf0aee09dc8078009009e046c13b8059039e04dc41e8577001247ec111814e80b3002402c9017026d0166004821d023a0404004804f023609dc0148045028201e43a18fb71ada06c4aa9811480a300242b585771f0a073a027c009009e0524930811700660114149925326c205340e78137062e06c2027c009016200cc12a947d01a6463c14781cf026e04bc5008a3e808f4b6c0a74045801244540a5403f800e070a015c02b0062059201dc3ed044d00be09c802f09324bb4026873d0e821d0c7c687591f6e08f201cc0090932073a006c27501bd001e003820d00123e9409b4007859e00e42f985d5000e00ec01a800d202a00040eb81b521b607fc09e85a710a500ee2f982cf0c4200ec00681f304ca00040b681ff036a506c3a28741107a1d648fd856b027a00fc11b825104c23f041508298807f07fc00081b5202a075c09e80370836123c858843b005209940f9804b00ca03ec082810b0992035c87285cd013602dc0518113220900ee00485f3026e029480a8ac903ad00e600481370076001c0fd81d7007e02940ff935b0e8a1e6c02280a503fe0b3c00081b526b61d143cd804700720b72023c26503e60a8402582892802294c0599442808b0b3c00081b5046e00e4170403f80963e440b6803f046e012c52081ff1f860a849e9403f84ca07ccad98067020a042c2f390e5155d00ee8d581fa800f001c1678001036a00e61f681f0801b002409b4007801204dc003800b84de0b3c02381fb03ae09d411781fe800f012c13782cf000e09c40f98265000205b40da84f50792294c0ee80351fa640f4a06802305421d1405f879b27760142003c26f000e07fa004c009001a07c4005800d00120b3c00081b5007600e40e18f890ea21e6c3a590250552175402293db007e0fb48f482df060a08dc84a8d4f030e15ac098808b0e2a17f201fc08500134a54004800b059e000401d8039049602240479017007e04943a59025249a05947c8804f2026042c12e803502aa096c9e595b52b660aa42ea804527b61c0c2ab8281060250541bd908501ca426a01fd2950012055a005c00b007e01640369181004101b601d8059012605d42bb800b007e155c22c809502b24d4c0ce848f0dca01b2049c00b23ca00fa036c03b0baa4e8493d4059807e5654005c009003602bc0568257001201640ab802f001620d43e480350076025401f85570baa09e489b90990ad647e406a86e5249611041ca918c801702b4939803b0012016404a806d1f3a202c7c68749015a055c88a823b007e011412682490016127423f809305420a8c97c813b0459024e01d85d508d60034313862901261694367815f09c902be24780ad04ae002402c8157005e445411d80450cea00fc036828d044e002c2b5938b063602bc05a822d0172036c3aa8b93194d02d686084e70aae00e40a8812b01ba40a48c8843b0a7a12ec07e40af851a4e2c12b90c104a60024273855702aa04bc098822d2a2a04ac06e83db03020e0c22083471a6e16b48b0400b801200fc11380ad051a095c02c8157005e00ec88a823b0492025403684110fa21f2441e87491f3a47e437386e9001602bc09882a30459002e01d85d5001a002c0de85a50ac502be3e7875b0f920114036872d01b6076418d8035041d02b6004805902ae00bc01d91150476011404a85d5007e01b40b28577015a123c20887d10f921f3c3e9883d0e921d6c151822d026202e48ae85fe815b00240b280ad0882002401f855702aa19d413d80c3054e490c26784d7096a5282056c03b001201640ab8577005e445411d803f09ce155c022809508d601b4290924b0dca09ec0a8839d045a47e40af80b9106a1cb43a481d928d6024a02cc00902aa19d401f84a708a2016437b924a812b00e4004824b0072) (ReplayFast.packedGroup 6 0x574a3f40398096001a017c021000e4e340ab802901de09cc017807480631d143cd91e903a500260048168800f00240e74001807600e40028007002e40540ab8fa50002074409e8039000a3e940038017202a008401d815703ce09d403b802f8e7a3e34651815d005e0dcc1bf947f036500be0028ca30bda0b1c00b9015038e0a7c945952f0026012c3d781890049003e1e08004800f001401c803b005e003c0218045067604bc0028fa5000207340e38027000e1cf49d2820303ce00c40bc4007804e05440d981c5038e00147d2800103a2073427c812f00960f0400381e70e8a1d042ea827510a61e6c3ac856b001a05e401a828103ba0f240ed8217004650341918395017e011e85e90d6801b00147d281c50baa09d4429800103a200343428f8d0172009c0f481ed00d615bc02381f505b60b8415083ed299a0574a7c91b6808f07140f481ed01b63e74364819e808b003c01d80051f4a00040ad800f007600e40218047000a3e9400081c7009a05e40e2803f009e0114002404d8556056a023c0051f4a003c01d800102b6001480a80458bce0a2402b4043801e00ec01c8157000a40542f382891f4a000403d804186760012018c28914a6179c025803503ba048c1e484f50046503402180c9017e01a2007c03b007200147d280010096010412e81570476055480a828914a60114018800f02ca00d40ee83c9055613d48f18fd300460f1ca0680e7045a0dcc05f8abd14d24eec0cc8385055a00fa018c005007600e40ab90151f4a000411d813f006201840ff4045800a00ec01c804102ae40540aa825d093207fc22b86ff070a31440dc83be801f001401d80390082055c80a85e7051208cc52981551f4a000412e8045068e003c40d8b2a801f001401d8fa50002003c11d404595ca001401d81551f4a000411d8045001e2caa022c33324d20d9c8e68b06808300bc01c80051f4a00040208045039a07440e381c503660aac09e817904e201340f3800d0dca014401f941509da4c0400880bd008e0aea028c039008a071401780051f4a00040e8813d008206cc0e382ab02f209c4026804f83ce0abc0e9404d851204646e7809913c50116022803f028601040178005202a0a2402681191b9e0264ad8404d800a3e9400080ed0e821d6480a803909322b9413881a1006a0152022c005202a010437f806118a209f40b74041805e00ec0028fa5000204340188041202a011401f84570dfe149c628930109b20134596873d1f1a1bfc8a0837321ae0a2407b8384809b00147d28001043e05ba022c04507ce0a24318404581da1cf43a087431f1a1d647db8176808300147d2800100760434018806b005e00e402581d1038a009c23780070e8a1cf43a1879b0f0601140f38275001a1b9402680410a4501360e28a89007d01160028039005e3e9400081d1038a009c003873d1f1a02e40e381cd0076043401885e707820a245298233007e490c8d0804506e60eec13586f50df61e72003d2b3274a001c1e081e6808b00e40028fa5000200ec018804502f2491c0024045807200bc0028fa50002074402581e504e2080c50d87450e861e6c3c184d708de01062a4809d03a500be0028fa50076006c01c8021202a179c14483c100ae00fc017817c8077001401d8a41202900ee01c8033800a071c0258033071e49d201cd227273200ec01c80052b1600dc7d280012356105c20d843b088215ac026817302ea086c0b2814104ea01dc3a2883d008a0102026c0051f4a00dcac5856b2356012c02681550036091c139804f0496011c8fd80a3106a20fc7c68747031605740028155008e3e9400d80010476012c01281e12a5e04fc011812123120b02027c0052b1600dc0aa804b00a101362b591ab000a562c01b8fa5009600a402682090212075495982770e8a20f40278051858e483404082e6809f00147d291ab03aa47ec109404d8ad600147d28001283609c43a2883d008a013412091fb043101362b58005009601348fd8221008e028c0ae8051004a0784a9780230242013a028c15d000a060c027c14503550136002804b04ce011c051815d009e060c026404f82ba00141338047009600940f0952f00460484026c145035d011e02582c3057e0092022c00500960b1c6518c9f008a483201dc039202e0014ac58037009600fc1328471194617b420d803b008b0f8c1734041843647ec0b1403bab1600dc025920d013203ac0678062807300140259031020a41542e18105096a134a018c031094a08ea018c4a5026208b2007c03b0035001600481150012010409b800f022e00c4002811b001200e42b580511a9e0522020c009000a4a5408d403980120114000814b021e425400481b109be1bac09f830d039e41e42958273029100c60048005023600cc018941f026d00c60048115001e045c002811b04b605240288045021e09cc11b80012642052a002c009000a073c0078117008a043c000814b202e04dc9ee8114800b00240228071011e003c08b810f04ea087408e935b0e8a20f43c58031029215dc961924d029e115411b8251040200140ec8509248603444ed85c113b900c60048045021e003c08b827526b61d1441e8071011e087408e803504b6404c085810521c247ec070814e801f0024023800f026e115c37f924a801f0024018856b001e073c00b80450002))) (q (ReplayFast.packedGroup 6 0x2c0da802900d64bb43a18fb70e8a211c018802500260104150805700320fa4013814300be087c68d80090e361c948ce8511086210dc24c86290322001c120836100c100260078c6117ca2d8c5c2815b0732043461180090eee1ed481092d50d8a56e46334019801e000c018802900d6015c0058025036a017c02092ed054243a2002c003005e000c0028013801e05740058029036a00ac02f93cf00d500160078013004a02ec0268019002e00348c8806b006200fc0228041000a1c4421f844108a6198433680071a0615ac31e86c30b9607dc30887a702b5006600980bb00da00943578031006e01141c78065020a0dbc02940138032004c01980bb0016003c01d806d036a090410c83270baa1bac03784df02723e745af883502b64a1c2fe4019801e02ec0128057002e00340358031001600fc0a183e7008201dc15087450e7a1e6c7c682dd07ca004c0ad832722860dcc1dc83b70536286a009c4f300aa12fc0344005803e1c42001c0bb0042006400680570006017c1f6813f001e0094009815b13d600e4031835f06d627844f38ff113ed000e00c800d000a003c00980032a1900860078019002e00fa00cc00f004207ec02b804303fe09d40028a19003200ea010c02101760182010c6eb0086001405d800b00be08ec0138143208e17541208019804200640234043800a3f1c0274005850e0014007800b006209bc05d8043009601ac0da82eb064d001600780bb0009019e00781ff0dd6091a027c04900cd003e0078049202e019a01cc04f0071018e027806280db0124003406b801608ea02fc05f00ad01a60128546803f009400f40678176001a015c0bb00560c9a032c03100c9018e1b3803880c3002c10c40578016015a02fc3e70475016602481e6800b020c0024015802a3fe202bc01502110156115800480a73fac0024051a1c60012027c0a10009013600a8204809744ac0024049a02a0012023d04100090116831800480871f1c00240418146001201dc0150ca500e600a83fe8063012c002402f81560012016c0a7000900ae0c2800480530294002402588de0012011d4190009008686f8004803b049c1ce83af022204b200dcb6900361c8c38f8c2e803730c43928c60802b3e940024013aa360012001c4a500050046002846f0329003652080048017063c002800b014a290480a8ac9000d002e005800508de13cc0c290690096025c1d9837f05860afca52812d00220092005c00b031e003401f90170082001a006c00d0002123c002804b1f4a063c162801d0036059411684df08de004c003802b0206005405c877f0f32089c2a7850b10221d6404e81f901b5004e0aa825d0016092c233800508de137c037800d02ca3e9400d8001091e012c01b84a3005e00b412385d504e63e740098797208a560200ec01d058a0034002818f08de008400392e70e7a1d043a18f8d0eb23edc0bb92e70e861e0c3a2879b000a012c0d0827102fe153c04e4021800a11bc162800d00160004ac584a3004e01cc3a087430eb23edc010827d035606840178091035d0086000848f007500760068001091e00147d2817d02ea137c014802120790036006818f000a40541a48006801b063c2ce8031031e1674003800d0002123c00e84a50046467c2b582d6804700742528001095212840c7859d000e00141de848f00fe2eb200ec0050096051c7dd400d801a00140aa82aa801b00140c78039000e40540aa83bd00160004006803f094212a422b91d101e5003600584f9000a063c01c8007202a0a6c1168035009600040068015003a077c2b58022807308b4037800502aa002c12583bd0002405c25584a30b3a00fc12384df0baa119c21c876f22860dcc023400b831e001400b9015000e002c14f8045202e07fc1238043007208b4019815d018d011664f83fc8087001400b829f1f4a08241fe801a801700040c78005002e40540039017091e3e9409e800b03aa083497687431f6e0b62005c18f000a005c80a80070002405c09e848f004e002c3a087430eb23edc01c804303f600ec0d74043800a012c00b818f202a001c80b803708e2000409e800b0e8a1e6c3a087590e8600e43c18027091e09d40218187240e411404e81f08087005c0c78005202a001c80b8001027a002c3a087590e863edc01c8027091e4f740bf803ba40e4ab40cc81448073573c002403399460012005c00500ee4bb4005403183ba00d4002804b0002001c0068285202900be0d380e88047021c12d834d1f75008642a93110e82066417a401380de137c92f9206801b06a40114007801a05e40098157299e001a009c00d02f2466c0e8813d000e3e940108013038a079c2ea827510a615ac006857302f1004e003804b001a05e400981c70091004e3d78006801b001c7d2800d0066055a006c00d054200840e88271027a00a40188078801b001c02580130bce079c223802103a204f4017800701460574003800d012e06ca006c271005201e43a087590e8a1e6c39e81450019004e01081d104e204f401480790e821d6439e8f8d0e8a1e6c0178001038e07340038039007609a4a97826d051200740098043008a111426c80a302ba459c0d9818304b2517a022c08d000d010e0f3807108ba146c27c92b1001a06ca01dc02103a209c409e802900f21cf47c6800706e60dfc0d9846f0146) (q (ReplayFast.packedGroup 4 0x62000c005046e000400b800d017600260078057000601ac01280310016004c01f804100be050c03e40018012001402b800107da006c2e0801e8037002402b800107da001400d85c3003f02ec0078071009e000c0da821900be016cabf80cc8037003c004807100ae00041f680050006081c00d80bb0a5a06d410c805f00ba134c24780cc8013000400280090b86082c2e08207003e1ac402b800107da000c016828700da346c1da8f4f232100260018021003d000600282370006000401d85c10042002400fc0bb00d50026007804900ae00240fd92ed0e8a1e6c170802301f1002600f8008804300b47c2806c803f015c13a82e10f321cfc8a34009801e015c0eb8f8503fe09d400f40018002002402b8005046e006c2e18f85186230ac0338021001e015c0fd809f01760862000c5490002123c26284b9098e003c0048c25000a30c46178c27154a038c01581fb084230b42db8f851856019c469931110b2136c08f402b80ae08dc2108c2d0b6e3e146158067004317ec00fcfbf22790026007804900b243d40eb40058176003c0028003006200a4035800b004a004c0da8d1b043e0064020814325da0a843a28743108e3edc00487170e461bac03080170482004400393b908620bca008c037178e114c20c84a30022161a004c00f0006) (ReplayFast.packedGroup 3 0x2c05d81b701760014140800f0006001400080090d3a001a004c0050012000c036803d21f100260078003000a000434c800789ea1c02001c0010006183430380050b220a6c00086f504b600d4012824306a213bc9d74003801e001400b80570b220a6c006800100064ad405d801300d6096c005803f003a0f9c0a182e2800b00140018031005e004c0284005801e00043728003006200a4017800b002601ac01f8057000a009410f8d1b048205cc0138143055e4bb4020823900c21d043a186f500221d643e68fb72b6e001c8a5849903264f8c28883270a920152002c00300520022000c0bb000200141b383e5002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40101 : (runProg 6 (evenMask 217) (s40101,get4 s40101 0) p40101).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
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
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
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
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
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
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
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
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h35 h38 h47 h56 h68 h74 h85 h94 h104 h108 h111 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u99 := (R u35 Z1765 35)
  have u100 := (R u116 (R u108 (R u68 Z1864 68) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s40101 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3718,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z906,(R Z4781 u8 8),Z906,Z906⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5591,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6943,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R Z295 u69 69),Z3891,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u94 (R u85 Z1126 85) 94),Z4932,(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,⟨(R u57 Z2076 57),Z6048,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2949 57),(R Z7146 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4260,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1249,Z5114,Z1249,Z1249⟩,⟨Z2341,Z6284,Z2341,Z2341⟩,⟨(R Z3205 u128 128),(R (R Z7467 u104 104) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u111 Z763 111),Z4552,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨(R u94 (R u85 Z1482 85) 94),(R Z5276 u100 100),(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨(R u116 Z2568 116),Z6548,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3773,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z951 27),(R (R Z4816 u8 8) u100 100),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u35 Z1773 35),Z5696,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨Z2806,(R Z6993 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R Z350 u69 69),(R (R Z4036 u8 8) u56 56),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1148,Z4999,Z1148,Z1148⟩,⟨(R u108 Z2144 108),Z6090,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2981 121),(R Z7306 u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z656,(R Z4332 u100 100),Z656,Z656⟩,⟨(R u94 Z1344 94),(R Z5134 u56 56),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2377,Z6326,Z2377,Z2377⟩,⟨Z3277,Z7529,Z3277,Z3277⟩⟩,⟨⟨Z796,Z4616,Z796,Z796⟩,⟨(R u94 Z1538 94),(R Z5375 u100 100),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2592,(R Z6608 u104 104),Z2592,Z2592⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3818,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1012 u4 4) u52 52),(R Z4870 u8 8),(R (R Z1012 u4 4) u52 52),(R (R Z1012 u4 4) u52 52)⟩,⟨(R u101 Z1892 101),(R Z5786 u100 100),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2854,Z7054,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z450 65),Z4112,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1187 85),Z5066,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2256 108),Z6129,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7360,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z686,Z4412,Z686,Z686⟩,⟨(R u91 Z1390 91),Z5164,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u111 Z2431 111),(R Z6371 u104 104),(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3375,(R Z7651 u128 128),Z3375,Z3375⟩⟩,⟨⟨Z817,Z4684,Z817,Z817⟩,⟨(R u27 Z1554 27),(R Z5460 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2686 116),Z6665,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3614⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u100 100),Z3862,(R (R u68 Z189 68) u100 100),(R (R u68 Z189 68) u100 100)⟩,⟨(R u116 (R u68 Z1035 68) 116),Z4907,(R u116 (R u68 Z1035 68) 116),(R u116 (R u68 Z1035 68) 116)⟩,⟨(R u37 (R u35 Z1959 35) 37),(R Z5869 u56 56),(R u37 (R u35 Z1959 35) 37),(R u37 (R u35 Z1959 35) 37)⟩,⟨(R u121 Z2931 121),Z7085,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4172,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5090,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u37 Z2294 37),Z6236,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3144 121),Z7409,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z727,(R Z4476 u100 100),Z727,Z727⟩,⟨(R u91 Z1422 91),(R Z5189 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u57 Z2493 57),Z6469,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3433,Z7757,Z3433,Z3433⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4752 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1597 91),(R Z5504 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 Z2729 101),Z6899,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3735,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z922,(R (R Z4795 u8 8) u56 56),Z922,Z922⟩,⟨Z1726,Z5596,Z1726,Z1726⟩,⟨Z2790,Z6949,Z2790,Z2790⟩⟩,⟨⟨Z300,(R Z3984 u8 8),Z300,Z300⟩,⟨(R u94 (R u85 Z1130 85) 94),Z4940,(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R u121 Z2100 121),Z6062,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2953 57),Z7160,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),(R Z4276 u100 100),(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨Z1253,Z5119,Z1253,Z1253⟩,⟨(R Z2350 u38 38),Z6294,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u111 Z3251 111),Z7486,(R u111 Z3251 111),(R u111 Z3251 111)⟩⟩,⟨⟨(R u111 Z768 111),(R Z4568 u100 100),(R u111 Z768 111),(R u111 Z768 111)⟩,⟨(R u85 Z1493 85),Z5318,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2574,Z6560,Z2574,Z2574⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3783,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z971 91),(R Z4843 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u35 (R Z1788 u33 33) 35),(R Z5734 u56 56),(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,⟨(R Z2830 u56 56),(R Z7000 u128 128),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z382,Z4052,Z382,Z382⟩,⟨Z1158,(R Z5020 u100 100),Z1158,Z1158⟩,⟨(R u108 Z2155 108),Z6094,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7314,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4352,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1364 27),(R Z5138 u100 100),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2381,Z6340,Z2381,Z2381⟩,⟨(R Z3288 u56 56),(R Z7544 u104 104),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R Z801 u8 8),(R Z4636 u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u94 Z1542 94),Z5397,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R Z2616 u52 52),(R Z6620 u104 104),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3574⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3830,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨(R u68 Z1018 68),(R Z4876 u8 8),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u101 Z1898 101),Z5805,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2858,Z7062,Z2858,Z2858⟩⟩,⟨⟨(R u10 Z469 10),Z4128,(R u10 Z469 10),(R u10 Z469 10)⟩,⟨Z1193,Z5073,Z1193,Z1193⟩,⟨(R u108 Z2265 108),(R Z6137 u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z3111 57),(R Z7375 u104 104),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u94 Z700 94),Z4428,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨Z1394,(R Z5174 u56 56),Z1394,Z1394⟩,⟨Z2435,Z6380,Z2435,Z2435⟩,⟨Z3382,(R (R Z7666 u104 104) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z821,Z4700,Z821,Z821⟩,⟨(R u27 Z1564 27),(R Z5466 u100 100),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2695 116),(R Z6672 u128 128),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3632⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u100 100),Z3868,(R (R u68 Z193 68) u100 100),(R (R u68 Z193 68) u100 100)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4912,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 (R u35 Z1971 35) 37),Z6029,(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,⟨(R u121 Z2936 121),Z7093,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4188,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1235,(R Z5098 u56 56),Z1235,Z1235⟩,⟨(R u101 Z2307 101),Z6245,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3169,Z7428,Z3169,Z3169⟩⟩,⟨⟨(R Z748 u47 47),Z4504,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R u91 Z1426 91),Z5213,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2537,Z6482,Z2537,Z2537⟩,⟨Z3441,(R Z7768 u128 128),Z3441,Z3441⟩⟩,⟨⟨Z887,(R Z4756 u8 8),Z887,Z887⟩,⟨Z1615,Z5508,Z1615,Z1615⟩,⟨(R u101 Z2738 101),Z6920,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3745,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z931,(R Z4804 u8 8),Z931,Z931⟩,⟨(R (R Z1737 u33 33) u38 38),Z5636,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨Z2795,Z6957,Z2795,Z2795⟩⟩,⟨⟨(R Z324 u8 8),(R Z4000 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1134,(R Z4981 u100 100),Z1134,Z1134⟩,⟨Z2122,(R Z6070 u104 104),Z2122,Z2122⟩,⟨(R u121 Z2973 121),(R Z7172 u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z622,Z4292,Z622,Z622⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5124,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2355 u38 38),Z6304,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3259 u128 128),(R Z7504 u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z778,(R Z4584 u100 100),Z778,Z778⟩,⟨(R u94 Z1530 94),Z5340,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u116 Z2580 116),Z6564,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3792,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z980 91),(R (R Z4859 u8 8) u100 100),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1879 37),(R Z5748 u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2838,(R (R Z7015 u104 104) u128 128),Z2838,Z2838⟩⟩,⟨⟨(R u68 Z391 68),Z4072,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u85 Z1175 85),Z5040,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z2193 u44 44) u47 47),Z6105,(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7335 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u10 Z672 10),Z4368,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1380 91),Z5145,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u111 Z2418 111),(R Z6346 u128 128),(R u111 Z2418 111),(R u111 Z2418 111)⟩,⟨Z3321,(R Z7556 u128 128),Z3321,Z3321⟩⟩,⟨⟨Z805,Z4652,Z805,Z805⟩,⟨(R u94 Z1546 94),Z5415,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R Z2646 u99 99),(R (R Z6625 u104 104) u128 128),(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3839,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u116 (R u68 Z1025 68) 116),(R Z4887 u8 8),(R u116 (R u68 Z1025 68) 116),(R u116 (R u68 Z1025 68) 116)⟩,⟨(R u101 Z1936 101),Z5841,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u116 Z2898 116),Z7070,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u10 Z475 10),Z4140,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1202,Z5079,Z1202,Z1202⟩,⟨(R u108 Z2272 108),Z6145,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z3118 57),(R Z7387 u128 128),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u94 Z707 94),Z4444,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u27 Z1398 27),(R Z5179 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2455,(R Z6399 u128 128),Z2455,Z2455⟩,⟨Z3388,Z7685,Z3388,Z3388⟩⟩,⟨⟨Z825,(R Z4716 u56 56),Z825,Z825⟩,⟨(R u91 Z1580 91),Z5474,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 (R Z2699 u100 100) 116),Z6885,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩,Z3639⟩⟩,⟨⟨⟨Z247,Z3876,Z247,Z247⟩,⟨Z1107,(R Z4917 u56 56),Z1107,Z1107⟩,⟨(R u101 Z2000 101),Z6037,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2941 121),Z7112,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4220,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1241,Z5102,Z1241,Z1241⟩,⟨(R u111 (R u101 Z2316 101) 111),Z6256,(R u111 (R u101 Z2316 101) 111),(R u111 (R u101 Z2316 101) 111)⟩,⟨(R Z3183 u30 30),(R Z7445 u104 104),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z753,Z4520,Z753,Z753⟩,⟨Z1446,Z5221,Z1446,Z1446⟩,⟨Z2551,Z6488,Z2551,Z2551⟩,⟨Z3449,(R Z7815 u104 104),Z3449,Z3449⟩⟩,⟨⟨Z894,(R Z4761 u8 8),Z894,Z894⟩,⟨(R Z1629 u30 30),(R Z5544 u100 100),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6929,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,(R (R Z4809 u8 8) u56 56),Z935,Z935⟩,⟨(R Z1761 u100 100),(R Z5648 u56 56),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2802,Z6976,Z2802,Z2802⟩⟩,⟨⟨Z334,(R Z4016 u8 8),Z334,Z334⟩,⟨(R u94 Z1138 94),Z4994,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u10 Z2135 10),Z6078,(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u121 Z2977 121),(R Z7299 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z640,Z4308,Z640,Z640⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5130,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2372,Z6312,Z2372,Z2372⟩,⟨Z3270,(R Z7511 u128 128),Z3270,Z3270⟩⟩,⟨⟨Z784,Z4600,Z784,Z784⟩,⟨(R u94 Z1534 94),Z5361,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2584,(R Z6568 u128 128),Z2584,Z2584⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z990,(R (R Z4865 u8 8) u100 100),Z990,Z990⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R Z5778 u100 100),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2843,Z7034,Z2843,Z2843⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4088,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1180,Z5060,Z1180,Z1180⟩,⟨(R u108 Z2250 108),Z6112,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z7342 u128 128),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u10 Z678 10),Z4396,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1384 91),Z5158,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u111 Z2427 111),Z6362,(R u111 Z2427 111),(R u111 Z2427 111)⟩,⟨Z3339,(R Z7644 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z813,Z4668,Z813,Z813⟩,⟨(R u94 Z1550 94),(R Z5450 u56 56),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u116 Z2678 116),Z6661,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z178 68),Z3858,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨(R u116 Z1030 116),(R (R Z4899 u8 8) u56 56),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1940 101),Z5851,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2925 57),Z7079,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u10 Z482 10),Z4156,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R Z1222 u8 8),Z5085,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2276,(R Z6166 u128 128),Z2276,Z2276⟩,⟨(R u121 Z3137 121),Z7401,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u94 Z717 94),Z4460,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u27 Z1402 27),Z5184,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u111 Z2465 111),Z6456,(R u111 Z2465 111),(R u111 Z2465 111)⟩,⟨Z3415,(R Z7745 u104 104),Z3415,Z3415⟩⟩,⟨⟨Z830,Z4732,Z830,Z830⟩,⟨(R u91 Z1590 91),Z5485,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u37 Z2708 37),Z6891,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3645⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3880,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1122 85),Z4925,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6044,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2945 121),Z7131,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z560,Z4244,Z560,Z560⟩,⟨Z1245,Z5109,Z1245,Z1245⟩,⟨Z2329,Z6269,Z2329,Z2329⟩,⟨Z3201,(R Z7452 u128 128),Z3201,Z3201⟩⟩,⟨⟨Z758,Z4536,Z758,Z758⟩,⟨(R (R Z1472 u21 21) u30 30),Z5240,(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨Z2561,(R Z6538 u104 104),Z2561,Z2561⟩,⟨Z3463,(R Z7841 u128 128),Z3463,Z3463⟩⟩,⟨⟨Z901,(R Z4766 u8 8),Z901,Z901⟩,⟨(R u94 Z1643 94),Z5566,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2762,Z6934,Z2762,Z2762⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z908,(R Z4782 u8 8),Z908,Z908⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5592,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2778 u38 38),Z6944,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z296 u69 69),Z3930,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1127 85),Z4934,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u57 Z2083 57),Z6054,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u57 Z2950 57),(R Z7149 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z596 68),Z4264,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1250,Z5115,Z1250,Z1250⟩,⟨Z2342,Z6285,Z2342,Z2342⟩,⟨Z3211,Z7476,Z3211,Z3211⟩⟩,⟨⟨Z764,(R Z4556 u100 100),Z764,Z764⟩,⟨(R u94 Z1483 94),(R Z5308 u56 56),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u116 Z2570 116),Z6557,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3472⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3775,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z954 27),(R (R Z4828 u8 8) u100 100),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u35 Z1775 35),Z5705,(R u35 Z1775 35),(R u35 Z1775 35)⟩,⟨Z2824,Z6995,Z2824,Z2824⟩⟩,⟨⟨(R Z352 u69 69),(R Z4040 u8 8),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1154,Z5000,Z1154,Z1154⟩,⟨(R u108 Z2145 108),Z6091,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2982 121),Z7308,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z660,Z4336,Z660,Z660⟩,⟨(R u94 Z1351 94),Z5135,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2378,Z6327,Z2378,Z2378⟩,⟨Z3280,(R Z7530 u128 128),Z3280,Z3280⟩⟩,⟨⟨(R Z798 u8 8),Z4620,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u94 Z1539 94),(R Z5381 u100 100),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2594,(R Z6617 u104 104),Z2594,Z2594⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3820,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1013 u4 4) u52 52),(R (R Z4872 u8 8) u56 56),(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R u101 Z1894 101),(R Z5788 u100 100),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2855,Z7056,Z2855,Z2855⟩⟩,⟨⟨(R Z455 u74 74),Z4116,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u85 Z1188 85),Z5068,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2259 108),Z6130,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z7361 u128 128),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R u10 Z689 10),Z4416,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1391 91),Z5167,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u111 Z2432 111),(R Z6372 u104 104),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3376,(R Z7661 u104 104),Z3376,Z3376⟩⟩,⟨⟨Z818,Z4688,Z818,Z818⟩,⟨(R u27 Z1558 27),Z5461,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2688 116),Z6666,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3615⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z3863,(R (R u68 Z190 68) u100 100),(R (R u68 Z190 68) u100 100)⟩,⟨(R u85 Z1072 85),Z4908,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 Z1961 37),(R Z5870 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2932 121),(R Z7087 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4176 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1231,(R Z5092 u100 100),Z1231,Z1231⟩,⟨(R u37 Z2296 37),Z6237,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3155,(R Z7410 u128 128),Z3155,Z3155⟩⟩,⟨⟨Z729,Z4480,Z729,Z729⟩,⟨(R u91 Z1423 91),Z5190,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2511 u33 33),Z6470,(R Z2511 u33 33),(R Z2511 u33 33)⟩,⟨Z3434,(R Z7758 u128 128),Z3434,Z3434⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4753 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1598 91),(R Z5505 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 Z2732 101),(R Z6900 u128 128),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3739,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z924,(R Z4797 u8 8),Z924,Z924⟩,⟨(R (R Z1733 u33 33) u38 38),(R (R Z5613 u56 56) u100 100),(R (R Z1733 u33 33) u38 38),(R (R Z1733 u33 33) u38 38)⟩,⟨Z2792,(R Z6951 u104 104),Z2792,Z2792⟩⟩,⟨⟨(R Z321 u8 8),(R Z3988 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u85 Z1131 85),(R Z4962 u56 56),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u121 Z2106 121),Z6063,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2954 57),Z7161,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z4280,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5120,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2351 u38 38),Z6296,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3252,(R Z7487 u128 128),Z3252,Z3252⟩⟩,⟨⟨(R u111 Z770 111),(R Z4572 u100 100),(R u111 Z770 111),(R u111 Z770 111)⟩,⟨(R u94 Z1527 94),(R Z5323 u56 56),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2577,Z6561,Z2577,Z2577⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3784,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z973 91),(R Z4846 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u35 (R Z1791 u33 33) 35),(R Z5739 u56 56),(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨(R Z2831 u56 56),(R Z7010 u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u68 Z384 68),Z4060,(R u68 Z384 68),(R u68 Z384 68)⟩,⟨Z1168,Z5027,Z1168,Z1168⟩,⟨(R u108 Z2157 108),Z6096,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7317,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4356 u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1377 27),Z5139,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u111 Z2411 111),Z6341,(R u111 Z2411 111),(R u111 Z2411 111)⟩,⟨(R Z3289 u56 56),(R (R Z7545 u104 104) u128 128),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨(R Z802 u8 8),Z4640,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u94 Z1543 94),(R Z5399 u56 56),(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R u116 Z2621 116),(R Z6621 u104 104),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3575⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3833,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u116 Z1019 116),(R (R Z4879 u8 8) u56 56),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1899 101),(R Z5812 u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u116 Z2886 116),Z7065,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u10 Z471 10),Z4132,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1194,Z5074,Z1194,Z1194⟩,⟨(R u108 Z2268 108),(R Z6138 u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z3112 57),(R (R Z7376 u104 104) u128 128),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z701,(R Z4432 u100 100),Z701,Z701⟩,⟨(R u27 Z1395 27),Z5175,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2449,Z6390,Z2449,Z2449⟩,⟨Z3384,Z7675,Z3384,Z3384⟩⟩,⟨⟨Z822,Z4704,Z822,Z822⟩,⟨(R u27 Z1565 27),(R (R Z5469 u56 56) u100 100),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 (R Z2696 u100 100) 116),Z6701,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,Z3633⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3873,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4913,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1974 37),Z6030,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2937 121),(R Z7094 u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4192,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1236,Z5099,Z1236,Z1236⟩,⟨(R u101 Z2310 101),Z6246,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3172,Z7431,Z3172,Z3172⟩⟩,⟨⟨(R Z749 u47 47),Z4508,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R u91 Z1427 91),(R Z5218 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2541,Z6484,Z2541,Z2541⟩,⟨Z3443,(R Z7805 u104 104),Z3443,Z3443⟩⟩,⟨⟨Z888,(R Z4757 u8 8),Z888,Z888⟩,⟨Z1624,Z5509,Z1624,Z1624⟩,⟨(R u101 Z2740 101),Z6922,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3746,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z932,(R Z4805 u8 8),Z932,Z932⟩,⟨Z1755,Z5640,Z1755,Z1755⟩,⟨Z2797,(R Z6958 u128 128),Z2797,Z2797⟩⟩,⟨⟨Z326,(R Z4004 u8 8),Z326,Z326⟩,⟨(R u94 Z1135 94),Z4989,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u10 Z2124 10),(R Z6071 u104 104),(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u121 Z2974 121),Z7293,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z630,Z4296,Z630,Z630⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5125,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2367,Z6309,Z2367,Z2367⟩,⟨Z3265,Z7506,Z3265,Z3265⟩⟩,⟨⟨Z780,(R Z4588 u100 100),Z780,Z780⟩,⟨(R u94 Z1531 94),(R Z5342 u100 100),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R u116 Z2581 116),(R Z6565 u128 128),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3538⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3801,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u91 Z982 91),(R (R Z4861 u8 8) u100 100),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1880 37),(R Z5760 u100 100),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2839,Z7024,Z2839,Z2839⟩⟩,⟨⟨(R u68 Z396 68),Z4076,(R u68 Z396 68),(R u68 Z396 68)⟩,⟨(R u85 Z1176 85),(R Z5052 u56 56),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u111 (R u108 Z2197 108) 111),Z6106,(R u111 (R u108 Z2197 108) 111),(R u111 (R u108 Z2197 108) 111)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7337,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z673,Z4380,Z673,Z673⟩,⟨(R u91 Z1381 91),(R (R Z5153 u56 56) u100 100),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u111 Z2420 111),(R Z6348 u128 128),(R u111 Z2420 111),(R u111 Z2420 111)⟩,⟨Z3322,Z7564,Z3322,Z3322⟩⟩,⟨⟨Z809,Z4656,Z809,Z809⟩,⟨(R u94 Z1547 94),Z5417,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u116 Z2674 116),(R (R Z6626 u104 104) u128 128),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3840,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1026,(R Z4891 u8 8),Z1026,Z1026⟩,⟨(R u101 Z1937 101),(R Z5847 u56 56),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R (R Z2909 u104 104) u128 128),Z7072,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u10 Z478 10),Z4144,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1203,Z5081,Z1203,Z1203⟩,⟨(R u108 (R Z2273 u100 100) 108),Z6146,(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨(R u57 Z3124 57),Z7395,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u94 Z711 94),Z4448,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u27 Z1399 27),Z5180,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2456 u44 44) u47 47),Z6453,(R (R Z2456 u44 44) u47 47),(R (R Z2456 u44 44) u47 47)⟩,⟨Z3390,(R Z7686 u128 128),Z3390,Z3390⟩⟩,⟨⟨Z826,(R Z4720 u56 56),Z826,Z826⟩,⟨(R u91 Z1584 91),Z5478,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2700,Z6886,Z2700,Z2700⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3877,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1108,Z4918,Z1108,Z1108⟩,⟨(R (R Z2032 u38 38) u56 56),Z6038,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u121 Z2942 121),Z7115,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4228,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1242,Z5103,Z1242,Z1242⟩,⟨(R u111 (R u101 Z2317 101) 111),(R Z6261 u104 104),(R u111 (R u101 Z2317 101) 111),(R u111 (R u101 Z2317 101) 111)⟩,⟨Z3192,Z7447,Z3192,Z3192⟩⟩,⟨⟨(R u111 Z754 111),Z4524,(R u111 Z754 111),(R u111 Z754 111)⟩,⟨Z1447,Z5235,Z1447,Z1447⟩,⟨Z2558,(R Z6490 u128 128),Z2558,Z2558⟩,⟨Z3456,(R (R Z7816 u104 104) u128 128),Z3456,Z3456⟩⟩,⟨⟨Z896,(R Z4762 u8 8),Z896,Z896⟩,⟨(R u94 Z1634 94),(R Z5549 u100 100),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2753,Z6930,Z2753,Z2753⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3760,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z936,(R Z4810 u8 8),Z936,Z936⟩,⟨(R Z1762 u100 100),Z5650,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2803,Z6979,Z2803,Z2803⟩⟩,⟨⟨(R Z347 u69 69),(R Z4024 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u94 Z1139 94),Z4995,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u10 Z2136 10),Z6079,(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u121 Z2978 121),Z7301,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z642,Z4312,Z642,Z642⟩,⟨Z1307,Z5131,Z1307,Z1307⟩,⟨Z2373,(R Z6318 u104 104),Z2373,Z2373⟩,⟨Z3271,(R Z7523 u104 104),Z3271,Z3271⟩⟩,⟨⟨Z787,Z4604,Z787,Z787⟩,⟨(R u94 Z1535 94),Z5366,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2585,(R Z6605 u104 104),Z2585,Z2585⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3814,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1000,(R (R Z4866 u8 8) u100 100),Z1000,Z1000⟩,⟨(R u101 Z1889 101),(R Z5782 u100 100),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2847,(R Z7035 u128 128),Z2847,Z2847⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4096,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1183,Z5061,Z1183,Z1183⟩,⟨(R u108 Z2252 108),Z6114,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R Z3074 u52 52),(R Z7354 u104 104),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z680,Z4400,Z680,Z680⟩,⟨(R u91 Z1387 91),Z5159,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u111 Z2428 111),Z6364,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3341,Z7646,Z3341,Z3341⟩⟩,⟨⟨Z814,Z4672,Z814,Z814⟩,⟨(R u94 Z1551 94),Z5451,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨(R u116 Z2680 116),Z6662,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3859,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R u116 (R u68 Z1031 68) 116),(R Z4901 u8 8),(R u116 (R u68 Z1031 68) 116),(R u116 (R u68 Z1031 68) 116)⟩,⟨(R u101 Z1941 101),Z5860,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2926 57),Z7080,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u10 Z484 10),Z4160,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5086,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u37 Z2281 37),Z6233,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z3138 121),(R Z7403 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z719 u74 74),Z4464,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u27 Z1403 27),Z5185,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u111 (R u108 Z2468 108) 111),(R Z6461 u104 104),(R u111 (R u108 Z2468 108) 111),(R u111 (R u108 Z2468 108) 111)⟩,⟨Z3417,(R Z7746 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z859 65),(R Z4745 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1591 91),(R Z5490 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u37 Z2712 37),(R Z6893 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3652⟩⟩,⟨⟨⟨Z287,Z3881,Z287,Z287⟩,⟨(R u94 (R u85 Z1123 85) 94),(R Z4927 u100 100),(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6045,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨Z2946,Z7134,Z2946,Z2946⟩⟩,⟨⟨Z565,Z4248,Z565,Z565⟩,⟨Z1246,Z5110,Z1246,Z1246⟩,⟨Z2332,Z6270,Z2332,Z2332⟩,⟨(R u94 Z3202 94),(R Z7462 u104 104),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R u111 Z759 111),(R Z4540 u56 56),(R u111 Z759 111),(R u111 Z759 111)⟩,⟨(R u94 (R u85 Z1475 85) 94),Z5242,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨(R Z2562 u52 52),(R Z6539 u104 104),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3465,(R Z7842 u128 128),Z3465,Z3465⟩⟩,⟨⟨Z903,(R Z4769 u8 8),Z903,Z903⟩,⟨(R u94 Z1644 94),Z5570,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2771,Z6936,Z2771,Z2771⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3721,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z909,(R Z4784 u8 8),Z909,Z909⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5593,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6945 u128 128),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R Z297 u69 69),(R Z3976 u8 8),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1128 85),Z4935,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u121 Z2093 121),Z6056,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2951 57),(R Z7150 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z4268,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨Z1251,(R Z5117 u100 100),Z1251,Z1251⟩,⟨Z2345,Z6286,Z2345,Z2345⟩,⟨Z3213,Z7477,Z3213,Z3213⟩⟩,⟨⟨(R u111 Z765 111),(R Z4560 u100 100),(R u111 Z765 111),(R u111 Z765 111)⟩,⟨(R u85 Z1487 85),Z5310,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u116 Z2571 116),Z6558,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3475⟩⟩,⟨⟨⟨Z35,Z3776,Z35,Z35⟩,⟨(R u27 Z956 27),(R (R Z4834 u8 8) u56 56),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R u35 (R Z1786 u33 33) 35),(R (R Z5713 u56 56) u100 100),(R u35 (R Z1786 u33 33) 35),(R u35 (R Z1786 u33 33) 35)⟩,⟨(R Z2827 u56 56),Z6998,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u68 Z380 68),(R Z4044 u8 8),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1156,(R Z5008 u56 56),Z1156,Z1156⟩,⟨Z2148,Z6092,Z2148,Z2148⟩,⟨Z2998,Z7310,Z2998,Z2998⟩⟩,⟨⟨(R Z665 u69 69),Z4344,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1357 u74 74),Z5136,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2379,Z6328,Z2379,Z2379⟩,⟨Z3283,(R Z7540 u104 104),Z3283,Z3283⟩⟩,⟨⟨(R Z799 u8 8),Z4624,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u94 Z1540 94),Z5383,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u35 Z2606 35),(R Z6618 u104 104),(R u35 Z2606 35),(R u35 Z2606 35)⟩,Z3570⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3823,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R (R Z1014 u4 4) u52 52),(R Z4873 u8 8),(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R u101 Z1895 101),Z5796,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2856,Z7058,Z2856,Z2856⟩⟩,⟨⟨(R u10 Z462 10),Z4120,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R u85 Z1189 85),(R Z5069 u56 56),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2261 108),Z6131,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3105,(R Z7371 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R Z695 u30 30),Z4420,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u91 Z1392 91),Z5172,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u111 Z2433 111),Z6377,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3378,(R Z7664 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z819,Z4692,Z819,Z819⟩,⟨(R u27 Z1559 27),Z5462,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2691 116),Z6668,(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3619⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u100 100),Z3864,(R (R u68 Z191 68) u100 100),(R (R u68 Z191 68) u100 100)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4909,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1962 37),(R Z5871 u56 56),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2934 121),Z7089,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4180,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1232,Z5093,Z1232,Z1232⟩,⟨(R Z2299 u47 47),Z6238,(R Z2299 u47 47),(R Z2299 u47 47)⟩,⟨Z3158,Z7424,Z3158,Z3158⟩⟩,⟨⟨Z738,Z4488,Z738,Z738⟩,⟨(R u91 Z1424 91),Z5191,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2516 121),Z6471,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3437,Z7766,Z3437,Z3437⟩⟩,⟨⟨Z883,(R Z4754 u8 8),Z883,Z883⟩,⟨Z1606,Z5506,Z1606,Z1606⟩,⟨(R u101 Z2734 101),Z6917,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3742,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z929,(R Z4801 u8 8),Z929,Z929⟩,⟨(R (R Z1734 u33 33) u38 38),(R Z5616 u100 100),(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,⟨Z2793,Z6953,Z2793,Z2793⟩⟩,⟨⟨(R Z322 u8 8),(R Z3992 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u94 Z1132 94),Z4967,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2112,Z6064,Z2112,Z2112⟩,⟨(R u57 Z2955 57),(R Z7162 u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z618,Z4284,Z618,Z618⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5121,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2353 u38 38),Z6301,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u111 Z3253 111),(R Z7488 u128 128),(R u111 Z3253 111),(R u111 Z3253 111)⟩⟩,⟨⟨Z771,(R (R Z4576 u56 56) u100 100),Z771,Z771⟩,⟨(R u94 Z1528 94),Z5325,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u116 Z2578 116),Z6562,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3508⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3786,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u91 Z977 91),(R Z4847 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u35 Z1819 35),(R Z5743 u56 56),(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨Z2834,(R Z7013 u104 104),Z2834,Z2834⟩⟩,⟨⟨(R u68 Z385 68),Z4064,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R Z1169 u21 21),Z5029,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R Z2168 u74 74),(R Z6098 u128 128),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7318,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4360,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1378 91),Z5142,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u111 Z2414 111),Z6342,(R u111 Z2414 111),(R u111 Z2414 111)⟩,⟨Z3317,Z7554,Z3317,Z3317⟩⟩,⟨⟨(R Z803 u8 8),Z4644,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u94 Z1544 94),Z5401,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u116 Z2624 116),(R Z6622 u104 104),(R u116 Z2624 116),(R u116 Z2624 116)⟩,Z3577⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3835,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1021 68),(R Z4883 u8 8),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u101 Z1901 101),Z5814,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2889,(R Z7067 u128 128),Z2889,Z2889⟩⟩,⟨⟨(R u10 Z472 10),Z4133,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1199,Z5075,Z1199,Z1199⟩,⟨(R u108 (R Z2270 u100 100) 108),(R Z6139 u104 104),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨(R u57 Z3116 57),Z7385,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u94 Z705 94),Z4436,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u27 Z1396 27),Z5176,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2450,Z6393,Z2450,Z2450⟩,⟨Z3385,Z7676,Z3385,Z3385⟩⟩,⟨⟨Z823,Z4708,Z823,Z823⟩,⟨(R u27 Z1566 27),(R Z5472 u100 100),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6702,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,Z3635⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3874,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4914,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u111 (R u101 Z1998 101) 111),Z6031,(R u111 (R u101 Z1998 101) 111),(R u111 (R u101 Z1998 101) 111)⟩,⟨(R u121 Z2939 121),Z7108,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4208,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1237,Z5100,Z1237,Z1237⟩,⟨(R u101 Z2311 101),Z6248,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3180 u30 30),Z7432,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z751,Z4512,Z751,Z751⟩,⟨(R u91 Z1428 91),Z5219,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2547,Z6485,Z2547,Z2547⟩,⟨Z3445,(R Z7806 u104 104),Z3445,Z3445⟩⟩,⟨⟨Z890,(R (R Z4758 u8 8) u100 100),Z890,Z890⟩,⟨Z1626,Z5518,Z1626,Z1626⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z6924 u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3747,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z933,(R Z4806 u8 8),Z933,Z933⟩,⟨(R Z1759 u100 100),Z5641,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2800,Z6972,Z2800,Z2800⟩⟩,⟨⟨Z331,(R Z4008 u8 8),Z331,Z331⟩,⟨(R u94 Z1136 94),(R Z4992 u100 100),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u10 Z2126 10),(R Z6072 u104 104),(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u121 Z2975 121),Z7295,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z634,(R Z4300 u56 56),Z634,Z634⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5128 u100 100),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2368,Z6310,Z2368,Z2368⟩,⟨Z3267,Z7509,Z3267,Z3267⟩⟩,⟨⟨Z781,Z4592,Z781,Z781⟩,⟨(R u94 Z1532 94),(R Z5353 u100 100),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u116 Z2582 116),(R Z6566 u128 128),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3540⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3810,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z985,(R (R Z4862 u8 8) u100 100),Z985,Z985⟩,⟨(R u37 Z1881 37),(R Z5767 u100 100),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2840,Z7025,Z2840,Z2840⟩⟩,⟨⟨(R Z403 u104 104),Z4080,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u85 Z1177 85),Z5054,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u111 (R u108 Z2203 108) 111),Z6109,(R u111 (R u108 Z2203 108) 111),(R u111 (R u108 Z2203 108) 111)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7340,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z675,(R Z4384 u100 100),Z675,Z675⟩,⟨(R u91 Z1382 91),(R Z5154 u100 100),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u111 Z2424 111),Z6354,(R u111 Z2424 111),(R u111 Z2424 111)⟩,⟨Z3327,(R Z7565 u128 128),Z3327,Z3327⟩⟩,⟨⟨Z811,(R Z4660 u56 56),Z811,Z811⟩,⟨(R u94 Z1548 94),(R Z5439 u56 56),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R u116 Z2675 116),(R (R Z6627 u104 104) u128 128),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3841,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1027 68),(R Z4892 u8 8),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u101 Z1938 101),(R Z5848 u56 56),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2923 57),(R Z7074 u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u10 Z480 10),Z4148,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1206,Z5082,Z1206,Z1206⟩,⟨(R u108 (R Z2274 u100 100) 108),Z6148,(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨(R u121 Z3132 121),(R Z7397 u128 128),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z712,Z4452,Z712,Z712⟩,⟨(R u27 Z1400 27),Z5181,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2458 u44 44) u47 47),Z6454,(R (R Z2458 u44 44) u47 47),(R (R Z2458 u44 44) u47 47)⟩,⟨Z3412,(R Z7687 u128 128),Z3412,Z3412⟩⟩,⟨⟨Z828,Z4724,Z828,Z828⟩,⟨(R u91 Z1585 91),Z5479,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u37 Z2703 37),Z6887,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3878,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1111,Z4919,Z1111,Z1111⟩,⟨(R (R Z2033 u8 8) u38 38),Z6040,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2943 121),(R Z7117 u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4232,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1243,Z5106,Z1243,Z1243⟩,⟨(R u101 Z2320 101),(R Z6262 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u94 Z3193 94),Z7450,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨Z755,Z4528,Z755,Z755⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z5237 u100 100),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2559,(R Z6492 u128 128),Z2559,Z2559⟩,⟨Z3460,(R (R Z7817 u104 104) u128 128),Z3460,Z3460⟩⟩,⟨⟨Z898,(R (R Z4764 u8 8) u56 56),Z898,Z898⟩,⟨(R u94 Z1635 94),(R Z5550 u100 100),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2758,(R Z6931 u128 128),Z2758,Z2758⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z941 27),(R Z4811 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1763,(R Z5671 u100 100),Z1763,Z1763⟩,⟨Z2804,Z6980,Z2804,Z2804⟩⟩,⟨⟨(R Z348 u69 69),(R Z4028 u8 8),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1140,Z4996,Z1140,Z1140⟩,⟨(R u10 Z2137 10),Z6080,(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u121 Z2979 121),Z7304,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z643,Z4320,Z643,Z643⟩,⟨(R u10 Z1321 10),Z5132,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨Z2374,(R Z6320 u104 104),Z2374,Z2374⟩,⟨Z3274,Z7525,Z3274,Z3274⟩⟩,⟨⟨Z790,(R Z4608 u56 56),Z790,Z790⟩,⟨(R u94 Z1536 94),Z5370,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2586,(R Z6606 u104 104),Z2586,Z2586⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3816,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1010 u4 4),(R (R Z4867 u8 8) u100 100),(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u101 Z1890 101),(R (R Z5784 u56 56) u100 100),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2850,(R Z7036 u128 128),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z443 65),Z4100,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1184,Z5064,Z1184,Z1184⟩,⟨(R u108 Z2253 108),Z6122,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7356,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u10 Z682 10),Z4404,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1388 91),Z5162,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u111 Z2429 111),(R Z6369 u104 104),(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3372,Z7649,Z3372,Z3372⟩⟩,⟨⟨Z815,Z4676,Z815,Z815⟩,⟨(R u94 Z1552 94),Z5452,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u116 Z2682 116),Z6663,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3860,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u116 Z1033 116),Z4904,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R Z1957 u104 104),Z5861,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u57 Z2929 57),(R Z7081 u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u10 Z485 10),Z4164,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5087,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u37 Z2284 37),Z6234,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z3142 121),Z7405,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z724,Z4468,Z724,Z724⟩,⟨(R u27 Z1404 27),(R Z5187 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2474 108),(R Z6462 u104 104),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3420,(R (R Z7747 u104 104) u128 128),Z3420,Z3420⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z4747 u8 8) u56 56),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1592 91),Z5492,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u37 Z2714 37),Z6895,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3660⟩⟩,⟨⟨⟨Z289,Z3882,Z289,Z289⟩,⟨(R u85 Z1124 85),Z4929,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u57 Z2067 57),Z6046,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2947 57),Z7135,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u10 Z566 10),Z4252,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1247,Z5112,Z1247,Z1247⟩,⟨Z2335,Z6272,Z2335,Z2335⟩,⟨(R u94 Z3203 94),(R Z7465 u104 104),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨(R u111 Z760 111),Z4544,(R u111 Z760 111),(R u111 Z760 111)⟩,⟨(R u94 Z1476 94),Z5244,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R Z2563 u52 52),(R Z6540 u104 104),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3469,(R Z7852 u128 128),Z3469,Z3469⟩⟩,⟨⟨Z904,(R Z4777 u8 8),Z904,Z904⟩,⟨(R u94 Z1646 94),Z5575,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6938 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3722,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z918,(R (R Z4789 u8 8) u100 100),Z918,Z918⟩,⟨Z1712,Z5595,Z1712,Z1712⟩,⟨Z2781,Z6947,Z2781,Z2781⟩⟩,⟨⟨(R Z298 u69 69),(R Z3980 u8 8),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u94 (R u85 Z1129 85) 94),Z4937,(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R u121 Z2096 121),Z6061,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2952 57),(R (R Z7151 u104 104) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z608 68),Z4272,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1252,Z5118,Z1252,Z1252⟩,⟨Z2348,Z6293,Z2348,Z2348⟩,⟨(R Z3234 u47 47),(R Z7478 u128 128),(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩,⟨⟨(R u111 Z766 111),(R Z4564 u100 100),(R u111 Z766 111),(R u111 Z766 111)⟩,⟨(R u85 Z1488 85),Z5315,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2573,Z6559,Z2573,Z2573⟩,Z3489⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3780,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u91 Z967 91),(R Z4842 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u35 (R Z1787 u33 33) 35),(R Z5728 u56 56),(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,⟨(R Z2829 u56 56),Z6999,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z381,(R Z4048 u8 8),Z381,Z381⟩,⟨Z1157,(R (R Z5017 u56 56) u100 100),Z1157,Z1157⟩,⟨(R u108 Z2154 108),Z6093,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7312 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4348,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1363 27),Z5137,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2380,Z6338,Z2380,Z2380⟩,⟨(R Z3285 u56 56),(R Z7543 u104 104),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨Z800,Z4628,Z800,Z800⟩,⟨(R u94 Z1541 94),Z5388,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u35 Z2613 35),(R Z6619 u104 104),(R u35 Z2613 35),(R u35 Z2613 35)⟩,Z3572⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3824,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨(R (R Z1015 u4 4) u52 52),(R Z4874 u8 8),(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨(R u101 Z1896 101),Z5804,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2857,(R Z7060 u104 104),Z2857,Z2857⟩⟩,⟨⟨(R u10 Z466 10),Z4124,(R u10 Z466 10),(R u10 Z466 10)⟩,⟨(R u85 Z1190 85),Z5070,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2262 108),Z6132,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z3106 57),(R Z7374 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z699,Z4424,Z699,Z699⟩,⟨(R u91 Z1393 91),Z5173,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u111 Z2434 111),Z6378,(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3380,(R Z7665 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z820,(R Z4696 u56 56),Z820,Z820⟩,⟨(R u27 Z1560 27),Z5463,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 (R Z2694 u100 100) 116),(R Z6669 u128 128),(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,Z3620⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u100 100),Z3866,(R (R u68 Z192 68) u100 100),(R (R u68 Z192 68) u100 100)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4911 u100 100),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 (R u35 Z1970 35) 37),Z5872,(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,⟨(R u121 Z2935 121),Z7092,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4184,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1234,Z5095,Z1234,Z1234⟩,⟨(R u111 (R u101 Z2304 101) 111),Z6240,(R u111 (R u101 Z2304 101) 111),(R u111 (R u101 Z2304 101) 111)⟩,⟨Z3160,(R Z7426 u104 104),Z3160,Z3160⟩⟩,⟨⟨(R Z747 u47 47),(R Z4500 u56 56),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u91 Z1425 91),Z5192,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2519 121),Z6472,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3439,(R Z7767 u128 128),Z3439,Z3439⟩⟩,⟨⟨Z885,(R Z4755 u8 8),Z885,Z885⟩,⟨Z1614,Z5507,Z1614,Z1614⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6918,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3743,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z930,(R (R Z4803 u8 8) u100 100),Z930,Z930⟩,⟨(R (R Z1735 u33 33) u38 38),(R Z5634 u56 56),(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨Z2794,Z6956,Z2794,Z2794⟩⟩,⟨⟨(R Z323 u8 8),(R Z3996 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1133,Z4979,Z1133,Z1133⟩,⟨Z2117,(R Z6069 u104 104),Z2117,Z2117⟩,⟨(R u57 Z2956 57),(R Z7171 u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z621,Z4288,Z621,Z621⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5122,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2354 u38 38),Z6302,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u111 Z3257 111),Z7502,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z777,(R Z4580 u100 100),Z777,Z777⟩,⟨(R u94 Z1529 94),Z5326,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u116 Z2579 116),Z6563,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3509⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3789,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u91 Z979 91),(R (R Z4849 u8 8) u100 100),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R (R Z1844 u4 4) u44 44) u52 52),(R Z5747 u56 56),(R (R (R Z1844 u4 4) u44 44) u52 52),(R (R (R Z1844 u4 4) u44 44) u52 52)⟩,⟨Z2837,(R Z7014 u104 104),Z2837,Z2837⟩⟩,⟨⟨(R u68 Z390 68),Z4068,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨(R Z1170 u21 21),Z5034,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2170,(R Z6100 u128 128),Z2170,Z2170⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7333,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z671,Z4364,Z671,Z671⟩,⟨(R u91 Z1379 91),(R Z5144 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u111 Z2416 111),Z6344,(R u111 Z2416 111),(R u111 Z2416 111)⟩,⟨Z3319,Z7555,Z3319,Z3319⟩⟩,⟨⟨Z804,Z4648,Z804,Z804⟩,⟨(R u94 Z1545 94),Z5406,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u116 Z2627 116),(R Z6624 u104 104),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3578⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3837,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u116 Z1022 116),(R Z4884 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5840,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u116 Z2892 116),Z7068,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u10 Z473 10),Z4136,(R u10 Z473 10),(R u10 Z473 10)⟩,⟨Z1201,Z5076,Z1201,Z1201⟩,⟨(R u108 (R Z2271 u100 100) 108),(R Z6140 u104 104),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨(R u57 Z3117 57),Z7386,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z706,Z4440,Z706,Z706⟩,⟨(R u27 Z1397 27),Z5177,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2451,Z6396,Z2451,Z2451⟩,⟨Z3386,(R Z7677 u128 128),Z3386,Z3386⟩⟩,⟨⟨Z824,(R Z4712 u56 56),Z824,Z824⟩,⟨(R u27 Z1570 27),Z5473,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 (R Z2698 u100 100) 116),(R Z6709 u128 128),(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,Z3637⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3875,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1095,Z4916,Z1095,Z1095⟩,⟨(R u111 (R u101 Z1999 101) 111),Z6032,(R u111 (R u101 Z1999 101) 111),(R u111 (R u101 Z1999 101) 111)⟩,⟨(R u121 Z2940 121),(R Z7110 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4212,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1240,Z5101,Z1240,Z1240⟩,⟨(R u111 (R u101 Z2313 101) 111),Z6254,(R u111 (R u101 Z2313 101) 111),(R u111 (R u101 Z2313 101) 111)⟩,⟨(R Z3181 u30 30),(R Z7433 u128 128),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z752,(R Z4516 u100 100),Z752,Z752⟩,⟨(R u91 Z1430 91),Z5220,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2548,Z6486,Z2548,Z2548⟩,⟨Z3446,(R (R Z7807 u104 104) u128 128),Z3446,Z3446⟩⟩,⟨⟨Z892,(R Z4759 u8 8),Z892,Z892⟩,⟨(R Z1627 u30 30),Z5526,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6926,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3749,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z934,(R Z4807 u8 8),Z934,Z934⟩,⟨(R Z1760 u100 100),Z5644,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2801,(R Z6974 u104 104),Z2801,Z2801⟩⟩,⟨⟨Z332,(R (R Z4012 u8 8) u100 100),Z332,Z332⟩,⟨Z1137,Z4993,Z1137,Z1137⟩,⟨Z2134,Z6077,Z2134,Z2134⟩,⟨(R u121 Z2976 121),Z7297,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z639,Z4304,Z639,Z639⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5129,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2371,Z6311,Z2371,Z2371⟩,⟨Z3268,Z7510,Z3268,Z3268⟩⟩,⟨⟨Z783,Z4596,Z783,Z783⟩,⟨(R u94 Z1533 94),Z5357,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u116 Z2583 116),(R Z6567 u128 128),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3545⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3811,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z989,(R (R (R Z4864 u8 8) u56 56) u100 100),Z989,Z989⟩,⟨(R u37 Z1885 37),(R (R Z5770 u56 56) u100 100),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2841,(R Z7026 u128 128),Z2841,Z2841⟩⟩,⟨⟨Z406,(R Z4084 u100 100),Z406,Z406⟩,⟨(R u85 Z1178 85),Z5059,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u111 Z2209 111),Z6110,(R u111 Z2209 111),(R u111 Z2209 111)⟩,⟨Z3052,Z7341,Z3052,Z3052⟩⟩,⟨⟨(R u10 Z676 10),Z4388,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1383 91),(R Z5156 u100 100),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u111 Z2425 111),Z6356,(R u111 Z2425 111),(R u111 Z2425 111)⟩,⟨Z3337,(R Z7566 u128 128),Z3337,Z3337⟩⟩,⟨⟨Z812,Z4664,Z812,Z812⟩,⟨(R u94 Z1549 94),Z5445,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u116 Z2677 116),(R (R Z6628 u104 104) u128 128),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3854,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u116 Z1028 116),(R (R Z4894 u8 8) u56 56),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1939 101),Z5850,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u57 Z2924 57),Z7076,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u10 Z481 10),(R Z4152 u100 100),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1212,(R Z5084 u56 56),Z1212,Z1212⟩,⟨(R u108 (R Z2275 u100 100) 108),Z6158,(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨(R u121 Z3136 121),Z7399,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u94 Z713 94),(R Z4456 u56 56),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u27 Z1401 27),Z5182,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u111 (R u108 Z2462 108) 111),Z6455,(R u111 (R u108 Z2462 108) 111),(R u111 (R u108 Z2462 108) 111)⟩,⟨Z3413,(R Z7742 u104 104),Z3413,Z3413⟩⟩,⟨⟨Z829,Z4728,Z829,Z829⟩,⟨(R u91 Z1586 91),Z5480,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u37 Z2706 37),Z6889,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3879,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1114,Z4924,Z1114,Z1114⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6042,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2944 121),(R Z7129 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4240 u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1244,Z5108,Z1244,Z1244⟩,⟨(R u101 Z2322 101),(R Z6264 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u94 Z3194 94),Z7451,(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨(R u111 Z757 111),Z4532,(R u111 Z757 111),(R u111 Z757 111)⟩,⟨(R Z1470 u30 30),Z5239,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2560,(R Z6537 u104 104),Z2560,Z2560⟩,⟨Z3462,Z7840,Z3462,Z3462⟩⟩,⟨⟨Z899,(R Z4765 u8 8),Z899,Z899⟩,⟨Z1640,Z5557,Z1640,Z1640⟩,⟨Z2760,Z6932,Z2760,Z2760⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z945 27),(R Z4812 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u35 Z1771 35),Z5695,(R u35 Z1771 35),(R u35 Z1771 35)⟩,⟨Z2805,(R Z6981 u128 128),Z2805,Z2805⟩⟩,⟨⟨(R Z349 u69 69),(R Z4032 u8 8),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u94 Z1141 94),Z4997,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R Z2138 u44 44),Z6089,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2980 121),Z7305,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z645,Z4328,Z645,Z645⟩,⟨(R Z1329 u30 30),Z5133,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2376,Z6325,Z2376,Z2376⟩,⟨Z3276,Z7528,Z3276,Z3276⟩⟩,⟨⟨Z793,Z4612,Z793,Z793⟩,⟨(R u94 Z1537 94),Z5372,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2587,(R Z6607 u104 104),Z2587,Z2587⟩,Z3564⟩⟩,⟨⟨⟨Z88,Z3817,Z88,Z88⟩,⟨(R Z1011 u52 52),(R Z4869 u8 8),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1891 101),(R (R Z5785 u56 56) u100 100),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2853,Z7053,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z447 65),(R Z4108 u56 56),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1186 85),Z5065,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2255 108),Z6124,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7359,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u10 Z684 10),(R Z4408 u56 56),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1389 91),Z5163,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u111 Z2430 111),(R Z6370 u104 104),(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3373,Z7650,Z3373,Z3373⟩⟩,⟨⟨Z816,(R Z4680 u56 56),Z816,Z816⟩,⟨Z1553,Z5453,Z1553,Z1553⟩,⟨(R u116 Z2684 116),Z6664,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z188 68),Z3861,(R u68 Z188 68),(R u68 Z188 68)⟩,⟨(R u116 (R u68 Z1034 68) 116),Z4905,(R u116 (R u68 Z1034 68) 116),(R u116 (R u68 Z1034 68) 116)⟩,⟨Z1958,Z5862,Z1958,Z1958⟩,⟨(R u121 Z2930 121),Z7083,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z512,Z4168,Z512,Z512⟩,⟨(R (R Z1226 u8 8) u56 56),Z5088,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u37 Z2285 37),Z6235,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3143 121),Z7408,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z726,Z4472,Z726,Z726⟩,⟨(R u91 Z1421 91),(R Z5188 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u57 Z2490 57),(R Z6464 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3432,Z7756,Z3432,Z3432⟩⟩,⟨⟨(R u65 Z866 65),(R Z4751 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1596 91),(R Z5503 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2722 u21 21),Z6898,(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3661⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3883,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1125 85),Z4930,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u57 Z2070 57),Z6047,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2948 57),(R Z7136 u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u10 Z577 10),Z4256,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨Z1248,Z5113,Z1248,Z1248⟩,⟨Z2336,Z6282,Z2336,Z2336⟩,⟨(R u94 Z3204 94),(R Z7466 u104 104),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨Z761,Z4548,Z761,Z761⟩,⟨(R u94 (R u85 Z1481 85) 94),Z5245,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨(R Z2565 u52 52),Z6546,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3470⟩,⟨⟨Z905,(R Z4778 u8 8),Z905,Z905⟩,⟨(R Z1657 u128 128),Z5584,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6940,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40101 ok40101)
