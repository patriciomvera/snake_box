import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s30283 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522871) (lf 57349) (lf 57349)) (node (lf 303139) (lf 1144039662764933220) (lf 303139) (lf 303139)) (node (lf 8412670170696942895236) (lf 738667308125552652) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1080990369708572840) (lf 882786895388737556) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 22541666164743) (lf 3285391) (lf 22541666164743) (lf 22541666164743)) (node (lf 129754989961380) (lf 7084387479601361141788) (lf 129754989961380) (lf 129754989961380)) (node (lf 16040714439) (lf 108863664209952) (lf 16040714439) (lf 16040714439)) (node (lf 2007267) (lf 108857020432416) (lf 2007267) (lf 2007267))) (node (node (lf 83418980732527781374738436) (lf 1135014318951071772) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 2023591) (lf 9150593959243499175976) (lf 2023591) (lf 2023591)) (node (lf 16711950489) (lf 15973376110) (lf 16711950489) (lf 16711950489)) (node (lf 9372081034554964132026) (lf 8781650085962545086532) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8043492070650799079562) (lf 1026927929504596020) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139101174472877) (lf 9150422829054728552500) (lf 139101174472877) (lf 139101174472877)) (node (lf 15504007331) (lf 891789696731185164) (lf 15504007331) (lf 15504007331)) (lf 3244301))) (node (node (node (lf 1335431) (lf 3162439) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 6641584554839210524696) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120453701) (lf 16577036300) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 108861583835156) (lf 1941613) (lf 1941613))) (node (node (lf 1155211) (lf 3506553) (lf 1155211) (lf 1155211)) (node (lf 131404458745999) (lf 8265105201110486532124) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698586323) (lf 98417297195044) (lf 14698586323) (lf 14698586323)) (node (lf 8121131061) (lf 1071978764487606304) (lf 8121131061) (lf 8121131061))) (node (node (lf 7822230220957885309074) (lf 1144001176099864606) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416622745) (lf 954865387127341114) (lf 12416622745) (lf 12416622745)) (node (lf 16846151899) (lf 738665108095631368) (lf 16846151899) (lf 16846151899)) (node (lf 70927023726687) (lf 14898937936) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10478020867438799962124) (lf 1135014320964337722) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4228341807) (lf 9298122889031309770816) (lf 4228341807) (lf 4228341807)) (node (lf 15369789637) (lf 8781532961585907662860) (lf 15369789637) (lf 15369789637)) (lf 3408153))) (node (node (node (lf 4630618117) (lf 3490133) (lf 4630618117) (lf 4630618117)) (node (lf 15503532199) (lf 1080987066072563736) (lf 15503532199) (lf 15503532199)) (node (lf 876623) (lf 9530433550) (lf 876623) (lf 876623)) (node (lf 9298240007368015970476) (lf 7231862351899992031258) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1216014783430770703) (lf 756688304778575896) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1482931) (lf 1135001674701570078) (lf 1482931) (lf 1482931)) (node (lf 134704470204565) (lf 13154803780) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443416757) (lf 8707755005684329529380) (lf 16443416757) (lf 16443416757))) (node (node (lf 14429642887) (lf 1135014319756378152) (lf 14429642887) (lf 14429642887)) (node (lf 138001394393243) (lf 1117009267364134996) (lf 138001394393243) (lf 138001394393243)) (node (lf 105784551419033653416149022) (lf 882780302345797640) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023841377) (lf 8781713150650979549278) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 52228882915343) (lf 1035937878545055816) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362592289) (lf 1144046261780856928) (lf 4362592289) (lf 4362592289)) (node (lf 61029808136231) (lf 8781650055176219508748) (lf 61029808136231) (lf 61029808136231)) (lf 3293473))) (node (node (node (lf 1543577607) (lf 3457381) (lf 1543577607) (lf 1543577607)) (node (lf 11342766217) (lf 864785696924631068) (lf 11342766217) (lf 11342766217)) (node (lf 8634058124478226382986) (lf 98416625713178) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 9372026984762366017742) (lf 130852219371546) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5570207763) (lf 878288799225069596) (lf 5570207763) (lf 5570207763)) (node (lf 9002839869819446395028) (lf 864785697729937448) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711868629) (lf 1062958375723958342) (lf 16711868629) (lf 16711868629)) (node (lf 2039993) (lf 8781532987974186729532) (lf 2039993) (lf 2039993))) (node (node (lf 101715094446217) (lf 878307492130979886) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723570810909) (lf 1144050656337707128) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371954918371161194654) (lf 7231763265011608305676) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3252619)) (node (node (lf 999903581552427150) (lf 131955758227542) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 565315) (lf 135798813491208) (lf 565315) (lf 565315)) (node (lf 16175128777) (lf 107761669537806) (lf 16175128777) (lf 16175128777)) (lf 3178801)))) (node (node (node (node (lf 286727) (lf 3506491) (lf 286727) (lf 286727)) (node (lf 15235063971) (lf 1144040762276560998) (lf 15235063971) (lf 15235063971)) (node (lf 56630687899719) (lf 846775145632071692) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449976939) (lf 1062930883167911956) (lf 7449976939) (lf 7449976939))) (node (node (lf 9740205152082650513412) (lf 3359091) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1433647) (lf 8412553052910864777244) (lf 1433647) (lf 1433647)) (node (lf 16040714383) (lf 7986610208) (lf 16040714383) (lf 16040714383)) (node (lf 2023635) (lf 1071965570347876384) (lf 2023635) (lf 2023635))) (node (node (lf 83418980840616371656237060) (lf 878297595452440606) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4362543157) (lf 9298275998224501112872) (lf 4362543157) (lf 4362543157)) (node (lf 1117015867253227672) (lf 130853897240686) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 14020102025499227619388) (lf 999907975236288582) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1286173) (lf 1135014320561684532) (lf 1286173) (lf 1286173)) (node (lf 139100905971869) (lf 1080987067951611956) (lf 139100905971869) (lf 139100905971869)) (node (lf 59930162520101) (lf 1062926485121400844) (lf 59930162520101) (lf 59930162520101)) (lf 3162383))) (node (node (node (lf 1597579) (lf 3162443) (lf 1597579) (lf 1597579)) (node (lf 8412526040113757855906) (lf 6862972505321892069400) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1477220814650114056) (lf 1071933684510515212) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1639378441399517284) (lf 9932767252) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 147336437276676) (lf 3375485) (lf 147336437276676) (lf 147336437276676)) (node (lf 130854635823246) (lf 9150593952646429409308) (lf 130854635823246) (lf 130854635823246)) (node (lf 8043744303020015894674) (lf 16577232932) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852564565) (lf 7231970443788607258660) (lf 7852564565) (lf 7852564565))) (node (node (lf 2080579607) (lf 878297596123529256) (lf 2080579607) (lf 2080579607)) (node (lf 16711688377) (lf 1144016571477246010) (lf 16711688377) (lf 16711688377)) (node (lf 1126021967331868826) (lf 9127067656) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 115457138711704186634747966) (lf 1062971565098647632) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 103914386186381) (lf 963877535526600768) (lf 103914386186381) (lf 103914386186381)) (node (lf 8523341871) (lf 9371909869724328706120) (lf 8523341871) (lf 8523341871)) (node (lf 16443613413) (lf 8781541968785162420236) (lf 16443613413) (lf 16443613413)) (lf 3195163))) (node (node (node (lf 9463472261) (lf 3473751) (lf 9463472261) (lf 9463472261)) (node (lf 15503581351) (lf 7895918118056491204636) (lf 15503581351) (lf 15503581351)) (node (lf 1679555) (lf 806234503185203220) (lf 1679555) (lf 1679555)) (node (lf 69826438291503) (lf 103364428267546) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 13892706439) (lf 878300893584719896) (lf 13892706439) (lf 13892706439)) (node (lf 1482805) (lf 6862999530218191224862) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 1062957276212330564) (lf 52232641372183) (lf 52232641372183)) (node (lf 974951) (lf 999889283538616356) (lf 974951) (lf 974951))) (node (node (lf 13745439023113) (lf 107214867365946) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126003273486450842) (lf 1117010366875762774) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123710025195735) (lf 8707754990291166740488) (lf 123710025195735) (lf 123710025195735)) (lf 70927023611969)) (node (node (lf 86441664369572614550765582) (lf 1144024269602144328) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8657575997) (lf 666607519627640840) (lf 8657575997) (lf 8657575997)) (node (lf 13208400242012120989734) (lf 84671925010446) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3227941))) (node (node (node (lf 2617368583) (lf 3408231) (lf 2617368583) (lf 2617368583)) (node (lf 12416524425) (lf 1026915283510263836) (lf 12416524425) (lf 12416524425)) (node (lf 1695823) (lf 891811142845382682) (lf 1695823) (lf 1695823)) (node (lf 16175194349) (lf 90165322481696) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161191059) (lf 878297595318222876) (lf 14161191059) (lf 14161191059)) (node (lf 1515699) (lf 1026915284315570216) (lf 1515699) (lf 1515699)) (node (lf 15101255833) (lf 135802974634054) (lf 15101255833) (lf 15101255833)) (node (lf 8389615675) (lf 129754989428796) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269787) (lf 1008913530592428078) (lf 1269787) (lf 1269787)) (node (lf 106115557187765) (lf 7084387489496965791790) (lf 106115557187765) (lf 106115557187765)) (node (lf 1843297) (lf 81373255860236) (lf 1843297) (lf 1843297)) (lf 3416479)) (node (node (lf 35736342749209) (lf 1144031966183538774) (lf 35736342749209) (lf 35736342749209)) (node (lf 1630403) (lf 16577003528) (lf 1630403) (lf 1630403)) (node (lf 16712081637) (lf 8191246159524894654478) (lf 16712081637) (lf 16712081637)) (lf 3326257)))) (node (node (node (node (lf 9518817198302440767492) (lf 3350935) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894275619) (lf 1135043458626453624) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217785703672605851654) (lf 1112497969007476748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909419) (lf 738671708118220820) (lf 909419) (lf 909419))) (node (node (lf 13490004103) (lf 3506547) (lf 13490004103) (lf 13490004103)) (node (lf 909359) (lf 9297996768450533867548) (lf 909359) (lf 909359)) (node (lf 184723389923400) (lf 974880) (lf 184723389923400) (lf 184723389923400)) (node (lf 1859795) (lf 129749620490272) (lf 1859795) (lf 1859795))) (node (node (lf 99516339658901) (lf 963857191004717086) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362543145) (lf 1008901985586118702) (lf 4362543145) (lf 4362543145)) (node (lf 1794139) (lf 666607513789169672) (lf 1794139) (lf 1794139)) (node (lf 139104664527037) (lf 129755660517446) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15944730714125) (lf 954870335869190202) (lf 15944730714125) (lf 15944730714125)) (node (lf 9298023808194401697948) (lf 1080987068354265146) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 59930162274341) (lf 8191093036038052151308) (lf 59930162274341) (lf 59930162274341)) (lf 3293455))) (node (node (node (lf 7158066364012550996100) (lf 3342667) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113757855876) (lf 8264979098121896673304) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1646791) (lf 98415820406798) (lf 1646791) (lf 1646791)) (node (lf 139104396091565) (lf 81372451045396) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10537246853) (lf 3473789) (lf 10537246853) (lf 10537246853)) (node (lf 20401471528) (lf 1144046257217454108) (lf 20401471528) (lf 20401471528)) (node (lf 1531270608053633044) (lf 882808893070671932) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712114405) (lf 882795692287361060) (lf 16712114405) (lf 16712114405))) (node (node (lf 84023517438318590189256710) (lf 900827139132686376) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638710399003) (lf 1135012670757371968) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825498701911) (lf 7231862342004387381256) (lf 69825498701911) (lf 69825498701911)) (node (lf 140204578824383) (lf 129750962896976) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 103364630315148) (lf 131954483134528) (lf 103364630315148) (lf 103364630315148)) (node (lf 17114341567) (lf 9371981927318366765128) (lf 17114341567) (lf 17114341567)) (node (lf 16443547813) (lf 1062926485121794060) (lf 16443547813) (lf 16443547813)) (lf 3391773))) (node (node (node (lf 10000375941) (lf 3162463) (lf 10000375941) (lf 10000375941)) (node (lf 2751782949) (lf 774711505353768988) (lf 2751782949) (lf 2751782949)) (node (lf 1695939) (lf 1112497969544347668) (lf 1695939) (lf 1695939)) (node (lf 13503584176538181550126) (lf 8707755000186771390490) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 9597722761) (lf 900827138058944536) (lf 9597722761) (lf 9597722761)) (node (lf 93091568007182266614972436) (lf 9150422816960100646942) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12618104422856248573974) (lf 135802974240838) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023655) (lf 122056797306916) (lf 2023655) (lf 2023655))) (node (node (lf 31338296188937) (lf 123158389948512) (lf 31338296188937) (lf 31338296188937)) (node (lf 35738222026781) (lf 1144037462198173792) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202833862863) (lf 1062924286098538504) (lf 140202833862863) (lf 140202833862863)) (lf 70926620958785)) (node (node (lf 122606218076303) (lf 1035944475614822484) (lf 122606218076303) (lf 122606218076303)) (node (lf 96718788228421268288241696) (lf 846775145363636232) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911015) (lf 1062927584633028622) (lf 16040911015) (lf 16040911015)) (lf 3375401))) (node (node (node (lf 10134560903) (lf 3178861) (lf 10134560903) (lf 10134560903)) (node (lf 163834346553390) (lf 1135001674567352348) (lf 163834346553390) (lf 163834346553390)) (node (lf 5436465167) (lf 1071955127940530202) (lf 5436465167) (lf 5436465167)) (node (lf 958563) (lf 90168543707168) (lf 958563) (lf 958563))) (node (node (lf 29138736029715) (lf 900827138327379996) (lf 29138736029715) (lf 29138736029715)) (node (lf 2023609) (lf 6862999535715749363752) (lf 2023609) (lf 2023609)) (node (lf 15101239497) (lf 2023504) (lf 15101239497) (lf 15101239497)) (node (lf 16980599019) (lf 8191246189211708604484) (lf 16980599019) (lf 16980599019))) (node (node (lf 32437673615379) (lf 1116999921649516590) (lf 32437673615379) (lf 32437673615379)) (node (lf 139100906021045) (lf 9371846805035894243374) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010214945) (lf 7231817308207136849932) (lf 70925010214945) (lf 70925010214945)) (lf 3178761)) (node (node (lf 53330676293661) (lf 1117015865977405536) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042054213) (lf 666609714087493644) (lf 55531042054213) (lf 55531042054213)) (node (lf 16711983273) (lf 130851414065166) (lf 16711983273) (lf 16711983273)) (lf 3473717)))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 1335429) (lf 1335429)) (node (lf 10773348921001831055364) (lf 6862891440528599253016) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8486430125394151096454) (lf 135799081926668) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726115) (lf 7305793440084505690132) (lf 15906726115) (lf 15906726115))) (node (node (lf 11342651529) (lf 3408249) (lf 11342651529) (lf 11342651529)) (node (lf 7449600047) (lf 9298023790048298139676) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 882803944261713956) (lf 6107603027) (lf 6107603027)) (node (lf 2007157) (lf 15838576672) (lf 2007157) (lf 2007157))) (node (node (lf 117110136316053) (lf 1026927928028200990) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120639529) (lf 900818893063913524) (lf 8120639529) (lf 8120639529)) (node (lf 6107586587) (lf 81372987424776) (lf 6107586587) (lf 6107586587)) (node (lf 139105000063164) (lf 8781650087062056714310) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 33537319477269) (lf 1035935129162006586) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564735) (lf 9298276008120105762874) (lf 1564735) (lf 1564735)) (node (lf 13134568224772871192612) (lf 103363488743436) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3277077))) (node (node (node (lf 2483101701) (lf 3293521) (lf 2483101701) (lf 2483101701)) (node (lf 6912598055) (lf 9297996766251510611992) (lf 6912598055) (lf 6912598055)) (node (lf 13490495625) (lf 891811142040076302) (lf 13490495625) (lf 13490495625)) (node (lf 130307497500845) (lf 9933160468) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7527046286980775231620) (lf 3441023) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 434227) (lf 954857689606422558) (lf 434227) (lf 434227)) (node (lf 14295916693) (lf 891820490371940420) (lf 14295916693) (lf 14295916693)) (node (lf 16980549845) (lf 882795695508586532) (lf 16980549845) (lf 16980549845))) (node (node (lf 10671546515) (lf 1026927928699289640) (lf 10671546515) (lf 10671546515)) (node (lf 4228341787) (lf 1135017068803883080) (lf 4228341787) (lf 4228341787)) (node (lf 52232909938719) (lf 103363220307976) (lf 52232909938719) (lf 52232909938719)) (node (lf 1148555360443547838) (lf 14899216478) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 18144022421519) (lf 954873085252239432) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819226783) (lf 9150621006130030886998) (lf 12819226783) (lf 12819226783)) (node (lf 134705543946405) (lf 129751768203276) (lf 134705543946405) (lf 134705543946405)) (lf 3440927))) (node (node (node (lf 13221666949) (lf 3440993) (lf 13221666949) (lf 13221666949)) (node (lf 3825541129) (lf 1080956280014962716) (lf 3825541129) (lf 3825541129)) (node (lf 1794243) (lf 12013699092) (lf 1794243) (lf 1794243)) (node (lf 132507192058031) (lf 1071941381092147226) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1147016) (lf 131954482806808) (lf 1147016) (lf 1147016)) (node (lf 134702859460773) (lf 1080981568916996126) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967038103) (lf 16577511494) (lf 14967038103) (lf 14967038103)) (node (lf 13872528070710259515448) (lf 8781650068370359042084) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10330428900450345598984) (lf 138551552737404) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723570860061) (lf 131956831780966) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202699579551) (lf 9127854088) (lf 140202699579551) (lf 140202699579551)) (lf 14167680481138641207360)) (node (node (lf 855771350710796430) (lf 1144030866671910996) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953567420) (lf 1112497968739041288) (lf 12953567420) (lf 12953567420)) (node (lf 16175128805) (lf 90169483231246) (lf 16175128805) (lf 16175128805)) (lf 3195179))) (node (node (node (lf 11208351879) (lf 3309933) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884133) (lf 7895990175650529263644) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449862223) (lf 107756703342624) (lf 7449862223) (lf 7449862223)) (node (lf 1007667) (lf 13153894432) (lf 1007667) (lf 1007667))) (node (node (lf 46731190542357) (lf 1026927927893983260) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564839) (lf 1080966176425066536) (lf 1564839) (lf 1564839)) (node (lf 14295834777) (lf 12013535312) (lf 14295834777) (lf 14295834777)) (node (lf 17114816731) (lf 122058944790596) (lf 17114816731) (lf 17114816731))) (node (node (lf 10404369013426501156891) (lf 878307492533633076) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 106115557138605) (lf 7379535397975390371892) (lf 106115557138605) (lf 106115557138605)) (node (lf 6913040483) (lf 8781343810401557757964) (lf 6913040483) (lf 6913040483)) (lf 3293449)) (node (node (lf 10625756967207516225564) (lf 1035953271707844708) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 125908377247941) (lf 693631316415168524) (lf 125908377247941) (lf 125908377247941)) (node (lf 16174882985) (lf 7231817312605183361044) (lf 16174882985) (lf 16174882985)) (lf 3408183))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 155653) (lf 155653)) (node (lf 319523) (lf 131956831969382) (lf 319523) (lf 319523)) (node (lf 8412670172895966150788) (lf 806234502648332300) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1117019166727536808) (lf 891794094777696276) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 40134926082057) (lf 3309935) (lf 40134926082057) (lf 40134926082057)) (node (lf 129753983254668) (lf 7379535384781250838556) (lf 129753983254668) (lf 129753983254668)) (node (lf 13893165199) (lf 135802974158880) (lf 13893165199) (lf 13893165199)) (node (lf 2007219) (lf 13288128544) (lf 2007219) (lf 2007219))) (node (node (lf 83418980840616371656237074) (lf 1144021518205829148) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 2023575) (lf 9298167911833444024360) (lf 2023575) (lf 2023575)) (node (lf 16711753881) (lf 15972884590) (lf 16711753881) (lf 16711753881)) (node (lf 2072701) (lf 999906878006476868) (lf 2072701) (lf 2072701))) (node (node (lf 8043618172539944263818) (lf 1035935128759353396) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 139101174472861) (lf 9297996781644673400884) (lf 139101174472861) (lf 139101174472861)) (node (lf 8634112179769926238370) (lf 76971182915596) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3260685))) (node (node (node (lf 1597575) (lf 3227975) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 6862945483724127797272) (lf 125906229502117) (lf 125906229502117)) (node (lf 40136939708425) (lf 999897532962947084) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792478821) (lf 8191246162823429537812) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1171595) (lf 3539321) (lf 1171595) (lf 1171595)) (node (lf 104465350049934) (lf 1080981568782778396) (lf 104465350049934) (lf 104465350049934)) (node (lf 14295916691) (lf 90167940087844) (lf 14295916691) (lf 14295916691)) (node (lf 8389566565) (lf 1071986461069115424) (lf 8389566565) (lf 8389566565))) (node (node (lf 7822230218758660702340) (lf 1144021518340046878) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16711622837) (lf 1026922981165400122) (lf 16711622837) (lf 16711622837)) (node (lf 14967070875) (lf 882780298318970888) (lf 14967070875) (lf 14967070875)) (node (lf 70927023726655) (lf 15838576720) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 10478020867438799912972) (lf 1144021520219095098) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4228341791) (lf 1080987068756918336) (lf 4228341791) (lf 4228341791)) (node (lf 15369789605) (lf 891789697402585100) (lf 15369789605) (lf 15369789605)) (lf 3424537))) (node (node (node (lf 2483200005) (lf 3359063) (lf 2483200005) (lf 2483200005)) (node (lf 11745419427) (lf 6420178592157042720796) (lf 11745419427) (lf 11745419427)) (node (lf 876635) (lf 16577052686) (lf 876635) (lf 876635)) (node (lf 9298226494919463764140) (lf 738675006653104154) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9961593105864873598982) (lf 878294296514854936) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1532083) (lf 1144008873956327454) (lf 1532083) (lf 1532083)) (node (lf 1098995421161226388) (lf 13154312260) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9298276040562678857908) (lf 8781541981979301953572) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 7895918115861830975622) (lf 1144021519011135528) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 855787295844221082) (lf 1135023665873649748) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105785658228184424664121374) (lf 891787498379329544) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023841345) (lf 1071978765695696990) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 52228882882575) (lf 131954818703432) (lf 52228882882575) (lf 52228882882575)) (node (lf 8657575999) (lf 129754385539180) (lf 8657575999) (lf 8657575999)) (node (lf 13208400242012121219142) (lf 999876091680899084) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3326241))) (node (node (node (lf 2617319431) (lf 3506533) (lf 2617319431) (lf 2617319431)) (node (lf 101716168319113) (lf 900814493943660572) (lf 101716168319113) (lf 101716168319113)) (node (lf 15906480325) (lf 806234503587856410) (lf 15906480325) (lf 15906480325)) (node (lf 8855513644349823500462) (lf 10335813658) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1812127763) (lf 878294296783290396) (lf 1812127763) (lf 1812127763)) (node (lf 9002857884217955877012) (lf 900814494748966952) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430150809) (lf 1062958371697426502) (lf 14430150809) (lf 14430150809)) (node (lf 2056315) (lf 108864268189756) (lf 2056315) (lf 2056315))) (node (node (lf 10268876937) (lf 900827139535339566) (lf 10268876937) (lf 10268876937)) (node (lf 11658630518499585720348) (lf 1144052855360962684) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 9371954918371161129118) (lf 78074720927756) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3293443)) (node (node (lf 18144022470681) (lf 1117010368419266646) (lf 18144022470681) (lf 18144022470681)) (node (lf 581699) (lf 9127223304) (lf 581699) (lf 581699)) (node (lf 16175128745) (lf 8781532962685419290638) (lf 16175128745) (lf 16175128745)) (lf 3211569)))) (node (node (node (node (lf 548871) (lf 3522875) (lf 548871) (lf 548871)) (node (lf 15235080355) (lf 136355549569144) (lf 15235080355) (lf 15235080355)) (node (lf 56629748359175) (lf 891789696731340812) (lf 56629748359175) (lf 56629748359175)) (node (lf 893035) (lf 6936714443421567451156) (lf 893035) (lf 893035))) (node (node (lf 9740205152083657170950) (lf 3391859) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 385063) (lf 8486340029205837201436) (lf 385063) (lf 385063)) (node (lf 53331750412361) (lf 16576544800) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056419) (lf 108860241657888) (lf 2056419) (lf 2056419))) (node (node (lf 99516071190675) (lf 878304192522305566) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825639465) (lf 9372080988917983051816) (lf 3825639465) (lf 3825639465)) (node (lf 1117010369560772760) (lf 7305541231908302716936) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 14020088513050675347516) (lf 1071965570347958342) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 18143888236565) (lf 1144021519816441908) (lf 18143888236565) (lf 18143888236565)) (node (lf 139100905906333) (lf 1080969476167958586) (lf 139100905906333) (lf 139100905906333)) (node (lf 55531981545509) (lf 1071933684510359564) (lf 55531981545509) (lf 55531981545509)) (lf 3211535))) (node (node (node (lf 1335443) (lf 3195211) (lf 1335443) (lf 1335443)) (node (lf 8412490009117514285188) (lf 6862999526919656341528) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512069) (lf 1071955127001006092) (lf 13490512069) (lf 13490512069)) (node (lf 139104127639781) (lf 999880487445594132) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 17985282052) (lf 3391869) (lf 17985282052) (lf 17985282052)) (node (lf 4362461225) (lf 9371954881531346681884) (lf 4362461225) (lf 4362461225)) (node (lf 1744981) (lf 1062939679261089828) (lf 1744981) (lf 1744981)) (node (lf 7852564533) (lf 7305757420083579682852) (lf 7852564533) (lf 7852564533))) (node (node (lf 5838675991) (lf 878300894658461736) (lf 5838675991) (lf 5838675991)) (node (lf 12416524441) (lf 900825490133680192) (lf 12416524441) (lf 12416524441)) (node (lf 1826911) (lf 1062924286098145288) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634616894) (lf 1071978764487606352) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 103914386137229) (lf 1008913531800387648) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575611) (lf 1080987069293789256) (lf 12953575611) (lf 12953575611)) (node (lf 15906676933) (lf 891789700623810572) (lf 15906676933) (lf 15906676933)) (lf 3244315))) (node (node (node (lf 10000343173) (lf 3490135) (lf 10000343173) (lf 10000343173)) (node (lf 15503515783) (lf 8264852999531353325596) (lf 15503515783) (lf 15503515783)) (node (lf 1794253) (lf 846775146168942612) (lf 1794253) (lf 1794253)) (node (lf 13503584176538450182222) (lf 107762474844186) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 11745353871) (lf 837753102903230488) (lf 11745353871) (lf 11745353871)) (node (lf 33538661720085) (lf 7084360459103108497438) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104422856248672326) (lf 1071964475467087940) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 974935) (lf 1062939679261327396) (lf 974935) (lf 974935))) (node (node (lf 18143619768329) (lf 107215270019136) (lf 18143619768329) (lf 18143619768329)) (node (lf 1126004372998078618) (lf 1144031964640034902) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202833862875) (lf 8781541966586139164680) (lf 140202833862875) (lf 140202833862875)) (lf 70926889590881)) (node (node (lf 87421577519247) (lf 963886881576763476) (lf 87421577519247) (lf 87421577519247)) (node (lf 70922862567457) (lf 806229004821676040) (lf 70922862567457) (lf 70922862567457)) (node (lf 16040911075) (lf 8781343811501069385742) (lf 16040911075) (lf 16040911075)) (lf 3260709))) (node (node (node (lf 4764852231) (lf 3457383) (lf 4764852231) (lf 4764852231)) (node (lf 828755251310133384) (lf 1035922482765021212) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5436465223) (lf 98416626106394) (lf 5436465223) (lf 5436465223)) (node (lf 16175186156) (lf 11006148640) (lf 16175186156) (lf 16175186156))) (node (node (lf 10403111059) (lf 878300893853155356) (lf 10403111059) (lf 10403111059)) (node (lf 1564857) (lf 131952939434024) (lf 1564857) (lf 1564857)) (node (lf 16711868617) (lf 655411) (lf 16711868617) (lf 16711868617)) (node (lf 8523833435) (lf 130854501072956) (lf 8523833435) (lf 8523833435))) (node (node (lf 32437673631771) (lf 1026927929101942830) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115557187757) (lf 1080966176827719726) (lf 106115557187757) (lf 106115557187757)) (node (lf 70925010329681) (lf 8191020978444014092300) (lf 70925010329681) (lf 70925010329681)) (lf 3514795)) (node (node (lf 53328528793625) (lf 1026943873429831776) (lf 53328528793625) (lf 53328528793625)) (node (lf 1728707) (lf 999897532694511624) (lf 1728707) (lf 1728707)) (node (lf 16175112393) (lf 9530114062) (lf 16175112393) (lf 16175112393)) (lf 3375413)))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 1106053) (lf 1106053)) (node (lf 55528894308389) (lf 1144050657881211000) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821732469624815622) (lf 76971183071244) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 876643) (lf 90169885884436) (lf 876643) (lf 876643))) (node (node (lf 10268778629) (lf 3539315) (lf 10268778629) (lf 10268778629)) (node (lf 3154436111) (lf 7379562406379015110684) (lf 3154436111) (lf 3154436111)) (node (lf 184724396580942) (lf 2023456) (lf 184724396580942) (lf 184724396580942)) (node (lf 1859763) (lf 130849266335776) (lf 1859763) (lf 1859763))) (node (node (lf 117108525703317) (lf 963877533244899358) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362543129) (lf 131953073684526) (lf 4362543129) (lf 4362543129)) (node (lf 6376087635) (lf 7231790284410349322248) (lf 6376087635) (lf 6376087635)) (node (lf 139105000128748) (lf 130855172161606) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 33537051025429) (lf 963877535123947578) (lf 33537051025429) (lf 33537051025429)) (node (lf 9298023808194401632412) (lf 9150593969139103825978) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 64328208785445) (lf 8781388846397831544844) (lf 64328208785445) (lf 64328208785445)) (lf 3326223))) (node (node (node (lf 1089541) (lf 3178833) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 8412553050711841521688) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 806234502782550030) (lf 13490512009) (lf 13490512009)) (node (lf 132507057627309) (lf 122055723565076) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11610988677) (lf 3539325) (lf 11610988677) (lf 11610988677)) (node (lf 20401618990) (lf 9372062967922403770396) (lf 20401618990) (lf 20401618990)) (node (lf 1531287650685304852) (lf 891816092325429308) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16712114389) (lf 107763145932836) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268893331) (lf 954870334661230632) (lf 10268893331) (lf 10268893331)) (node (lf 4094124059) (lf 1008916279237279816) (lf 4094124059) (lf 4094124059)) (node (lf 53332690001951) (lf 7305649318299359805448) (lf 53332690001951) (lf 53332690001951)) (node (lf 140203773386943) (lf 130850474541136) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1302559) (lf 1116999922857476160) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 1144046260170244168) (lf 12819325103) (lf 12819325103)) (node (lf 15369543845) (lf 1071933684510752780) (lf 15369543845) (lf 15369543845)) (lf 3490077))) (node (node (node (lf 11074117765) (lf 3211615) (lf 11074117765) (lf 11074117765)) (node (lf 2751782921) (lf 6420223628153316507676) (lf 2751782921) (lf 2751782921)) (node (lf 1794255) (lf 81369229582356) (lf 1794255) (lf 1794255)) (node (lf 140203907735787) (lf 891797397205205018) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9530605704) (lf 954870333587488792) (lf 9530605704) (lf 9530605704)) (node (lf 103916265447589) (lf 9297996769550045495326) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967038163) (lf 13288128563) (lf 14967038163) (lf 14967038163)) (node (lf 2023639) (lf 129753378816036) (lf 2023639) (lf 2023639))) (node (node (lf 84626873552489231146975240) (lf 125357413204068) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723839311931) (lf 1117018063457157220) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202833862815) (lf 122054918258696) (lf 140202833862815) (lf 140202833862815)) (lf 14167680482238421467200)) (node (node (lf 122608365592731) (lf 131955624009812) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115624304824) (lf 882803942382665736) (lf 106115624304824) (lf 106115624304824)) (node (lf 15503777959) (lf 1071934784021987342) (lf 15503777959) (lf 15503777959)) (lf 3457321))) (node (node (node (lf 11208302727) (lf 3195245) (lf 11208302727) (lf 11208302727)) (node (lf 163834346553378) (lf 1144008873822109724) (lf 163834346553378) (lf 163834346553378)) (node (lf 6375989319) (lf 1112519960179884058) (lf 6375989319) (lf 6375989319)) (node (lf 958547) (lf 882808885621522464) (lf 958547) (lf 958547))) (node (node (lf 46730922074131) (lf 954870333855924252) (lf 46730922074131) (lf 46730922074131)) (node (lf 1564851) (lf 7084360464600666636328) (lf 1564851) (lf 1564851)) (node (lf 16711950549) (lf 122057803939920) (lf 16711950549) (lf 16711950549)) (node (lf 16980599003) (lf 8781541999571487998020) (lf 16980599003) (lf 16980599003))) (node (node (lf 50031738740763) (lf 1135014320159031342) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916399599773) (lf 8265105211006091182126) (lf 103916399599773) (lf 103916399599773)) (node (lf 1585337444088922144) (lf 7305604284502109274124) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3211529)) (node (node (lf 53330676293657) (lf 1135030264486920288) (lf 53330676293657) (lf 53330676293657)) (node (lf 11953868501719538221060) (lf 806225706555179020) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15369576617) (lf 9530507278) (lf 15369576617) (lf 15369576617)) (lf 3506485)))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 1597573) (lf 1597573)) (node (lf 10773348927598900822020) (lf 7084252369413516525592) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8486466154191170060422) (lf 9395658764) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846266603) (lf 107762072190996) (lf 16846266603) (lf 16846266603))) (node (node (lf 13490135177) (lf 3424633) (lf 13490135177) (lf 13490135177)) (node (lf 7449468943) (lf 1080973872201269276) (lf 7449468943) (lf 7449468943)) (node (lf 5704933395) (lf 891811143516471332) (lf 5704933395) (lf 5704933395)) (node (lf 8389599349) (lf 15972810784) (lf 8389599349) (lf 8389599349))) (node (node (lf 117110136348821) (lf 131954482855966) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120639513) (lf 131953476337716) (lf 8120639513) (lf 8120639513)) (node (lf 8255135771) (lf 7231817306008113594376) (lf 8255135771) (lf 8255135771)) (node (lf 1139548161054703804) (lf 999907977518104646) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 33537319477261) (lf 131954483085370) (lf 33537319477261) (lf 33537319477261)) (node (lf 4362592315) (lf 8265042170506912530496) (lf 4362592315) (lf 4362592315)) (node (lf 13134604253569890156580) (lf 7305793435686459179020) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3293461))) (node (node (node (lf 4630585349) (lf 3342673) (lf 4630585349) (lf 4630585349)) (node (lf 11342766243) (lf 8265006119719660945432) (lf 11342766243) (lf 11342766243)) (node (lf 13490495625) (lf 1112497969141694478) (lf 13490495625) (lf 13490495625)) (node (lf 9298240007368016167116) (lf 891797393312579610) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1171471) (lf 3211649) (lf 1171471) (lf 1171471)) (node (lf 483379) (lf 963864888861179934) (lf 483379) (lf 483379)) (node (lf 117112149942421) (lf 1112497972765573188) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980549813) (lf 891802891542118436) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429642899) (lf 1035935127954047016) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 1144024268058640456) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364451359) (lf 7305793433487435923464) (lf 69825364451359) (lf 69825364451359)) (node (lf 1148553160883421374) (lf 130857722298476) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 52229017165847) (lf 963880284506996808) (lf 52229017165847) (lf 52229017165847)) (node (lf 17114325167) (lf 1080989269927690336) (lf 17114325167) (lf 17114325167)) (node (lf 9003074083391570215076) (lf 130851279847436) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178785))) (node (node (node (lf 13221798021) (lf 3514795) (lf 13221798021) (lf 13221798021)) (node (lf 10920724715757726105608) (lf 783720903631814684) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1925315) (lf 16577101844) (lf 1925315) (lf 1925315)) (node (lf 140203907735759) (lf 84670985928730) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1204243) (lf 1116999920173121560) (lf 1204243) (lf 1204243)) (node (lf 134702859460757) (lf 1080987066475216926) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430036119) (lf 999907975236206643) (lf 14430036119) (lf 14430036119)) (node (lf 1693419988264583224) (lf 999889285820432420) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 84122774184073) (lf 139651064365182) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738221977629) (lf 136355549380728) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202699514015) (lf 8707863076682223829000) (lf 140202699514015) (lf 140202699514015)) (lf 3162371)) (node (node (lf 999886538786652302) (lf 1008923973604081750) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953567416) (lf 74772159815688) (lf 12953567416) (lf 12953567416)) (node (lf 16711999717) (lf 738668412804562958) (lf 16711999717) (lf 16711999717)) (lf 3244331))) (node (node (node (lf 13355835527) (lf 3342701) (lf 13355835527) (lf 13355835527)) (node (lf 130303739076749) (lf 8486285986010308657180) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989263) (lf 107764152565792) (lf 6375989263) (lf 6375989263)) (node (lf 111830139851395718072385586) (lf 999906875724562464) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 46732801155093) (lf 1035935127148740636) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564823) (lf 9150422822457658785832) (lf 1564823) (lf 1564823)) (node (lf 16711852185) (lf 16576938064) (lf 16711852185) (lf 16711852185)) (node (lf 17114816699) (lf 129755526299716) (lf 17114816699) (lf 17114816699))) (node (node (lf 10404369013426366930962) (lf 900827139937992756) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 106115557138589) (lf 7822257255745224917044) (lf 106115557138589) (lf 106115557138589)) (node (lf 6778806307) (lf 738667307118886924) (lf 6778806307) (lf 6778806307)) (lf 3326217)) (node (node (lf 10625756967207516225560) (lf 131956697751652) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8412670172896167502018) (lf 76969236758540) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16711753897) (lf 693635711844433940) (lf 16711753897) (lf 16711753897)) (lf 3424567))))) (node (node (node (node (node (lf 286725) (lf 3391803) (lf 286725) (lf 286725)) (node (lf 811043) (lf 1117019164512288870) (lf 811043) (lf 811043)) (node (lf 1630279) (lf 738667312688955404) (lf 1630279) (lf 1630279)) (node (lf 1117024664419893416) (lf 81369229426708) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 9740061028098481635332) (lf 3342703) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 129754989961356) (lf 7896044218846057807900) (lf 129754989961356) (lf 129754989961356)) (node (lf 16040845519) (lf 5369126944) (lf 16040845519) (lf 16040845519)) (node (lf 2056439) (lf 999907975236206624) (lf 2056439) (lf 2056439))) (node (node (lf 83418980840614172431630340) (lf 878294296917508126) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361316282518) (lf 9371954888128416448552) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1117015867253227720) (lf 1466496) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 70926889607277) (lf 1062957272789778500) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 8043618171440365453450) (lf 131954483036212) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103915996946589) (lf 1080973873811882036) (lf 103915996946589) (lf 103915996946589)) (node (lf 1876069) (lf 9395503116) (lf 1876069) (lf 1876069)) (lf 3293453))) (node (node (node (lf 1204363) (lf 3375433) (lf 1204363) (lf 1204363)) (node (lf 125906229436549) (lf 900814493675225112) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453641) (lf 1062947927746248716) (lf 44535120453641) (lf 44535120453641)) (node (lf 200118431989860) (lf 8707754996888236507156) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 1269899) (lf 3187075) (lf 1269899) (lf 1269899)) (node (lf 130854635823270) (lf 9371909845535072895004) (lf 130854635823270) (lf 130854635823270)) (node (lf 14698602707) (lf 135800692539428) (lf 14698602707) (lf 14698602707)) (node (lf 8389566549) (lf 129750962896928) (lf 8389566549) (lf 8389566549))) (node (node (lf 7822230220957683957892) (lf 94569274826792) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526441) (lf 1116994973712973882) (lf 12953526441) (lf 12953526441)) (node (lf 14698569883) (lf 891787497707929608) (lf 14698569883) (lf 14698569883)) (node (lf 70927023595583) (lf 15972810832) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 86322065875085) (lf 900827140743299136) (lf 86322065875085) (lf 86322065875085)) (node (lf 8523341883) (lf 9298167925027583557696) (lf 8523341883) (lf 8523341883)) (node (lf 130307497681093) (lf 108861046964236) (lf 130307497681093) (lf 130307497681093)) (lf 3490073))) (node (node (node (lf 4630683653) (lf 3408215) (lf 4630683653) (lf 4630683653)) (node (lf 15503515811) (lf 6862900449926877265948) (lf 15503515811) (lf 15503515811)) (node (lf 1486246157188972610) (lf 1062947927880466446) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 9298240007367613317292) (lf 90170288537626) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10671480967) (lf 107213927677976) (lf 10671480967) (lf 10671480967)) (node (lf 1466531) (lf 6862972508620426952734) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 16577495108) (lf 1761367) (lf 1761367)) (node (lf 991351) (lf 891802894763343908) (lf 991351) (lf 991351))) (node (node (lf 1253401) (lf 107214062059566) (lf 1253401) (lf 1253401)) (node (lf 1126004373065261234) (lf 1144030865128407124) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 105785658228184424395685918) (lf 108860778528776) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 70927023808609)) (node (node (lf 86440483642843358226989070) (lf 1117002671837872200) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 70922862583841) (lf 806221308240166920) (lf 70922862583841) (lf 70922862583841)) (node (lf 13208400242012121219110) (lf 8781713105571002810380) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3178789))) (node (node (node (lf 4764803079) (lf 3539301) (lf 4764803079) (lf 4764803079)) (node (lf 12416524453) (lf 954857689472204828) (lf 12416524453) (lf 12416524453)) (node (lf 13758931085) (lf 846775146571595802) (lf 13758931085) (lf 13758931085)) (node (lf 9372026984762365821102) (lf 882795691481792544) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10134659219) (lf 94568470110236) (lf 10134659219) (lf 10134659219)) (node (lf 319511) (lf 954857690277511208) (lf 319511) (lf 319511)) (node (lf 15101255881) (lf 1071965570952183878) (lf 15101255881) (lf 15101255881)) (node (lf 8523849851) (lf 12617121852) (lf 8523849851) (lf 8523849851))) (node (node (lf 12416393353) (lf 954870335063883822) (lf 12416393353) (lf 12416393353)) (node (lf 11658900736126696767516) (lf 6862999539014284247086) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 9371954918370892693662) (lf 666609712812425228) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3318163)) (node (node (lf 35736342749213) (lf 1135024766928781398) (lf 35736342749213) (lf 35736342749213)) (node (lf 680003) (lf 12013600776) (lf 680003) (lf 680003)) (node (lf 16711999657) (lf 882783600880680974) (lf 16711999657) (lf 16711999657)) (lf 3244337)))) (node (node (node (node (lf 286739) (lf 3195197) (lf 286739) (lf 286739)) (node (lf 1017911383462019235) (lf 138554572824700) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 98531217821735768226848834) (lf 891811141905858572) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449960547) (lf 7231862348601457147924) (lf 7449960547) (lf 7449960547))) (node (node (lf 9740205152083657170948) (lf 3424627) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 516143) (lf 1080966175619760156) (lf 516143) (lf 516143)) (node (lf 1513262256791076936) (lf 417824) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2056403) (lf 655392) (lf 2056403) (lf 2056403))) (node (node (lf 117108257235091) (lf 878307491057238046) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825639449) (lf 864786797510000686) (lf 3825639449) (lf 3825639449)) (node (lf 1117015867253129368) (lf 76974940848136) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 14020102025498824900668) (lf 108860241739846) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 18143888236557) (lf 878307492936286266) (lf 18143888236557) (lf 18143888236557)) (node (lf 7084401006900703232156) (lf 9371846811632964010042) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 64328745918533) (lf 7305649320498383061004) (lf 64328745918533) (lf 64328745918533)) (lf 3244303))) (node (node (node (lf 1597587) (lf 3260747) (lf 1597587) (lf 1597587)) (node (lf 8412526037914533249156) (lf 9150395792063801491480) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512069) (lf 1071933685114978316) (lf 13490512069) (lf 13490512069)) (node (lf 139104396091621) (lf 1062930883168305172) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 17985404941) (lf 3416479) (lf 17985404941) (lf 17985404941)) (node (lf 167130062766120) (lf 1080990364875931676) (lf 167130062766120) (lf 167130062766120)) (node (lf 46734814781461) (lf 1062939679999754276) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852433461) (lf 103365099356196) (lf 7852433461) (lf 7852433461))) (node (node (lf 5838659603) (lf 878304193193394216) (lf 5838659603) (lf 5838659603)) (node (lf 1531963) (lf 1008911881190768704) (lf 1531963) (lf 1531963)) (node (lf 69825498701915) (lf 1071931485487104008) (lf 69825498701915) (lf 69825498701915)) (node (lf 115457101795695841518534718) (lf 122054381387856) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 86321998758028) (lf 1026927930309902400) (lf 86321998758028) (lf 86321998758028)) (node (lf 12953575599) (lf 9371954905720602493000) (lf 12953575599) (lf 12953575599)) (node (lf 15906676901) (lf 9395896332) (lf 15906676901) (lf 15906676901)) (lf 3277083))) (node (node (node (lf 11074084997) (lf 3539287) (lf 11074084997) (lf 11074084997)) (node (lf 8486285992611741450374) (lf 1080950782456741916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925325) (lf 882803943187972116) (lf 1925325) (lf 1925325)) (node (lf 13503516619794991923246) (lf 108861986488346) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 13892837519) (lf 878304192119652376) (lf 13892837519) (lf 13892837519)) (node (lf 93091568025198314593337380) (lf 7084387480700872769566) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104422856248672278) (lf 1112519962998456388) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2040055) (lf 1071946878650286116) (lf 2040055) (lf 2040055))) (node (node (lf 18143619751945) (lf 109964250415176) (lf 18143619751945) (lf 18143619751945)) (node (lf 1548349) (lf 131956429127776) (lf 1548349) (lf 1548349)) (node (lf 140202833862871) (lf 9127460872) (lf 140202833862871) (lf 140202833862871)) (lf 70926889590849)) (node (node (lf 122606218076311) (lf 1008922877850550356) (lf 122606218076311) (lf 122606218076311)) (node (lf 4362543137) (lf 98415417753608) (lf 4362543137) (lf 4362543137)) (node (lf 15504007367) (lf 846754799298019342) (lf 15504007367) (lf 15504007367)) (lf 3309861))) (node (node (node (lf 4764917767) (lf 3506535) (lf 4764917767) (lf 4764917767)) (node (lf 163831125229602) (lf 131952939335708) (lf 163831125229602) (lf 163831125229602)) (node (lf 6376005711) (lf 12013748250) (lf 6376005711) (lf 6376005711)) (node (lf 974965) (lf 999889283538255904) (lf 974965) (lf 974965))) (node (node (lf 7748434236364146507923) (lf 878304192388087836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515687) (lf 1135001675372658728) (lf 1515687) (lf 1515687)) (node (lf 14430052505) (lf 1466448) (lf 14430052505) (lf 14430052505)) (node (lf 8523833403) (lf 12617515068) (lf 8523833403) (lf 8523833403))) (node (node (lf 32437539397651) (lf 1035935128356700206) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115557187741) (lf 9150422825756193669166) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332689952801) (lf 8781316788803793485836) (lf 53332689952801) (lf 53332689952801)) (lf 3547567)) (node (node (lf 35736342732825) (lf 1035951072684589152) (lf 35736342732825) (lf 35736342732825)) (node (lf 1859779) (lf 1062947927477813256) (lf 1859779) (lf 1859779)) (node (lf 16175112361) (lf 122055320911886) (lf 16175112361) (lf 16175112361)) (lf 3391797)))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1138821) (lf 1138821)) (node (lf 55528894275589) (lf 1144052856904466556) (lf 55528894275589) (lf 55528894275589)) (node (lf 8486466157489772093634) (lf 98415686582284) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1007723) (lf 7231970434992514236436) (lf 1007723) (lf 1007723))) (node (node (lf 11342520453) (lf 3252619) (lf 11342520453) (lf 11342520453)) (node (lf 7449468967) (lf 8265006121918684200988) (lf 7449468967) (lf 7449468967)) (node (lf 184724396580936) (lf 129754385448992) (lf 184724396580936) (lf 184724396580936)) (node (lf 1728691) (lf 8590589984) (lf 1728691) (lf 1728691))) (node (node (lf 99516071190661) (lf 1008893187278503966) (lf 99516071190661) (lf 99516071190661)) (node (lf 8120705081) (lf 837768498280611892) (lf 8120705081) (lf 8120705081)) (node (lf 8255168603) (lf 7305577260705321746440) (lf 8255168603) (lf 8255168603)) (node (lf 1139548161054703804) (lf 13288603718) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 33537051025421) (lf 1008913531397734458) (lf 33537051025421) (lf 33537051025421)) (node (lf 9298010295745849426076) (lf 9150611983537613340730) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 13134604257418382426180) (lf 738667313292935180) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3195157))) (node (node (node (lf 872488965) (lf 3211601) (lf 872488965) (lf 872488965)) (node (lf 3154452519) (lf 8486340027006813945880) (lf 3154452519) (lf 3154452519)) (node (lf 13490512009) (lf 846775145766289422) (lf 13490512009) (lf 13490512009)) (node (lf 139104127590605) (lf 129752305074196) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11611119757) (lf 3359103) (lf 11611119757) (lf 11611119757)) (node (lf 20401618984) (lf 774711505487986718) (lf 20401618984) (lf 20401618984)) (node (lf 1531287650685190164) (lf 12617932860) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16712114357) (lf 8191237164420267802660) (lf 16712114357) (lf 16712114357))) (node (node (lf 10671562903) (lf 963877533915988008) (lf 10671562903) (lf 10671562903)) (node (lf 8254890043) (lf 131954818515016) (lf 8254890043) (lf 8254890043)) (node (lf 69825498701855) (lf 90169080578056) (lf 69825498701855) (lf 69825498701855)) (node (lf 1148555360443678942) (lf 129757271130206) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 18144022454287) (lf 1135014321366990912) (lf 18144022454287) (lf 18144022454287)) (node (lf 12819325087) (lf 1080987070099095636) (lf 12819325087) (lf 12819325087)) (node (lf 134706081079493) (lf 76974404534284) (lf 134706081079493) (lf 134706081079493)) (lf 3359007))) (node (node (node (lf 13221601413) (lf 3277151) (lf 13221601413) (lf 13221601413)) (node (lf 3825541157) (lf 6862945485923151052828) (lf 3825541157) (lf 3825541157)) (node (lf 1925327) (lf 98416223453204) (lf 1925327) (lf 1925327)) (node (lf 140203907735783) (lf 10335420442) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1163404) (lf 1008913529116033048) (lf 1163404) (lf 1163404)) (node (lf 101716973625493) (lf 9298023791147809767454) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134471) (lf 13289021510) (lf 14430134471) (lf 14430134471)) (node (lf 2039929) (lf 130852890460196) (lf 2039929) (lf 2039929))) (node (node (lf 10330428900450345598996) (lf 16107724972) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33539064504349) (lf 1135032461966671972) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202699612375) (lf 129751499767816) (lf 140202699612375) (lf 140202699612375)) (lf 14167680482238421270592)) (node (node (lf 122606218043535) (lf 1117009268907638868) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115624304824) (lf 891787497708085256) (lf 106115624304824) (lf 106115624304824)) (node (lf 131407143297191) (lf 78073915768846) (lf 131407143297191) (lf 131407143297191)) (lf 3522857))) (node (node (node (lf 13355786375) (lf 3244397) (lf 13355786375) (lf 13355786375)) (node (lf 1342130966965370914) (lf 6862972507520915324956) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 7449731143) (lf 98417296834592) (lf 7449731143) (lf 7449731143)) (node (lf 1007715) (lf 891816085010481184) (lf 1007715) (lf 1007715))) (node (node (lf 29139004465171) (lf 963877533110681628) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466535) (lf 1080962877890134056) (lf 1466535) (lf 1466535)) (node (lf 15101239449) (lf 135804584968272) (lf 15101239449) (lf 15101239449)) (node (lf 16980598971) (lf 891820486949388356) (lf 16980598971) (lf 16980598971))) (node (node (lf 10404224882845128286226) (lf 1144021519413788718) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 139100906021037) (lf 1080981569990737966) (lf 139100906021037) (lf 139100906021037)) (node (lf 1843422) (lf 84671790792716) (lf 1843422) (lf 1843422)) (lf 3227913)) (node (node (lf 10625612834976808796184) (lf 1144037459983581280) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 11953940559313576148996) (lf 666609718650896396) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16712081609) (lf 8781650056275731136526) (lf 16712081609) (lf 16712081609)) (lf 3522869)))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 1138823) (lf 1138823)) (node (lf 125906229436579) (lf 6862900447727854010392) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489704943750) (lf 12013633548) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943843) (lf 8781532965983954173972) (lf 16040943843) (lf 16040943843))) (node (node (lf 13490266249) (lf 3449251) (lf 13490266249) (lf 13490266249)) (node (lf 7449468943) (lf 9371846795140289593372) (lf 7449468943) (lf 7449468943)) (node (lf 6107619411) (lf 1112497970618089508) (lf 6107619411) (lf 6107619411)) (node (lf 8121131109) (lf 1048608) (lf 8121131109) (lf 8121131109))) (node (node (lf 6641530511650192507012) (lf 1116999920575774750) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953526453) (lf 1135006073687605300) (lf 12953526453) (lf 12953526453)) (node (lf 12765696389844703002650) (lf 7305604282303086018568) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 139104597409980) (lf 8781713137456840015942) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 33537050976269) (lf 1116994971498381370) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362592287) (lf 1080973874617188416) (lf 4362592287) (lf 4362592287)) (node (lf 13134604257418382180388) (lf 107761535320076) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3227927))) (node (node (node (lf 1409392645) (lf 3375445) (lf 1409392645) (lf 1409392645)) (node (lf 11745435815) (lf 9298023787849274884120) (lf 11745435815) (lf 11745435815)) (node (lf 1646729) (lf 9529876494) (lf 1646729) (lf 1646729)) (node (lf 9298240007368016167084) (lf 84667764310042) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1216014782356905990) (lf 3309953) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 417827) (lf 1008900885134966814) (lf 417827) (lf 417827)) (node (lf 16443416773) (lf 107764152664132) (lf 16443416773) (lf 16443416773)) (node (lf 16443547861) (lf 108862657576996) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671546503) (lf 131954482937896) (lf 10671546503) (lf 10671546503)) (node (lf 105016045559963) (lf 963886880033259604) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364418591) (lf 882780299124572168) (lf 69825364418591) (lf 69825364418591)) (node (lf 9408965512754617893054) (lf 15838740588) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 52229017165839) (lf 1008916280780783688) (lf 52229017165839) (lf 52229017165839)) (node (lf 17114325151) (lf 1117024664016584800) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 9396289548) (lf 1892455) (lf 1892455)) (lf 3211553))) (node (node (node (lf 1105927) (lf 3375461) (lf 1105927) (lf 1105927)) (node (lf 92919941079177) (lf 810742501396086812) (lf 92919941079177) (lf 92919941079177)) (node (lf 1925339) (lf 1062947928283119636) (lf 1925339) (lf 1925339)) (node (lf 140203907735727) (lf 122056126218266) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1543675923) (lf 1135014318682636312) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 783720904437121064) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 999907976914124870) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693423836756623416) (lf 7305793462074738245692) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 10268893333) (lf 878300895061114926) (lf 10268893333) (lf 10268893333)) (node (lf 68723839311925) (lf 139654084264062) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161194702) (lf 8781650052977196253192) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3195139)) (node (node (lf 999903581552459926) (lf 1008923977362178134) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953551032) (lf 98415418146824) (lf 12953551032) (lf 12953551032)) (node (lf 15504023721) (lf 7231970431693979353102) (lf 15504023721) (lf 15504023721)) (lf 3309867))) (node (node (node (lf 13356032135) (lf 3162479) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884109) (lf 1080959578549895196) (lf 130304812884109) (lf 130304812884109)) (node (lf 7449731087) (lf 107760126033952) (lf 7449731087) (lf 7449731087)) (node (lf 2023669) (lf 1071964470836232224) (lf 2023669) (lf 2023669))) (node (node (lf 46732801187861) (lf 131954482839580) (lf 46732801187861) (lf 46732801187861)) (node (lf 2023615) (lf 1080969474959999016) (lf 2023615) (lf 2023615)) (node (lf 16711950537) (lf 16577822828) (lf 16711950537) (lf 16711950537)) (node (lf 16846250171) (lf 130855037943876) (lf 16846250171) (lf 16846250171))) (node (node (lf 102815008792731) (lf 954870335466537012) (lf 102815008792731) (lf 102815008792731)) (node (lf 139101174472885) (lf 7896044232040197341236) (lf 139101174472885) (lf 139101174472885)) (node (lf 15772459235) (lf 846753699786391564) (lf 15772459235) (lf 15772459235)) (lf 3178765)) (node (node (lf 10625756967207516209176) (lf 1117018065000661092) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 7822338331541218279556) (lf 98415686189068) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1117024664420122824) (lf 84672327663636) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3473719))))) (node (node (node (node (node (lf 155655) (lf 3440955) (lf 155655) (lf 155655)) (node (lf 11208532131) (lf 1135033563021803622) (lf 11208532131) (lf 11208532131)) (node (lf 56630151028807) (lf 1112479277309526028) (lf 56630151028807) (lf 56630151028807)) (node (lf 1117024664285675688) (lf 9932374036) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 9740205143286557491204) (lf 3482023) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1062952877763625100) (lf 8264979100320919928860) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14966972559) (lf 12013142048) (lf 14966972559) (lf 14966972559)) (node (lf 2023651) (lf 1062958370958917664) (lf 2023651) (lf 2023651))) (node (node (lf 83418980840616371454885892) (lf 107213927727134) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1515577) (lf 1135039058768003112) (lf 1515577) (lf 1515577)) (node (lf 1008923978503880856) (lf 2023552) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 70926889492541) (lf 13288210502) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8043618172539877081226) (lf 1116999922052169780) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139100905971885) (lf 9371846808334429126708) (lf 139100905971885) (lf 139100905971885)) (node (lf 59930162520133) (lf 999876089398689804) (lf 59930162520133) (lf 59930162520133)) (lf 3326221))) (node (node (node (lf 1335435) (lf 3490121) (lf 1335435) (lf 1335435)) (node (lf 6641602578041397330052) (lf 1135001674298916888) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120437257) (lf 1112518859728715788) (lf 44535120437257) (lf 44535120437257)) (node (lf 200119438647402) (lf 8781541973183208931348) (lf 200119438647402) (lf 200119438647402))) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 130853629116558) (lf 1080987066340999196) (lf 130853629116558) (lf 130853629116558)) (node (lf 14430134419) (lf 12013830180) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 130850474541088) (lf 8389566517) (lf 8389566517))) (node (node (lf 7822230220957885309060) (lf 107213927809064) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953526425) (lf 1135009372222488634) (lf 12953526425) (lf 12953526425)) (node (lf 16846119067) (lf 74772159660040) (lf 16846119067) (lf 16846119067)) (node (lf 69827243663455) (lf 1048656) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 103914386186389) (lf 954870336271843392) (lf 103914386186389) (lf 103914386186389)) (node (lf 4228243487) (lf 9371900862525073948744) (lf 4228243487) (lf 4228243487)) (node (lf 125909316706469) (lf 8191246158425383026700) (lf 125909316706469) (lf 125909316706469)) (lf 3162395))) (node (node (node (lf 4630814725) (lf 3424599) (lf 4630814725) (lf 4630814725)) (node (lf 11745419399) (lf 7084261378811794538524) (lf 11745419399) (lf 11745419399)) (node (lf 1695949) (lf 98416223059988) (lf 1695949) (lf 1695949)) (node (lf 1957999) (lf 7231970438291049119770) (lf 1957999) (lf 1957999))) (node (node (lf 11745222791) (lf 878297595049787416) (lf 11745222791) (lf 11745222791)) (node (lf 1466515) (lf 1080959578684112926) (lf 1466515) (lf 1466515)) (node (lf 52232641470535) (lf 999906881429028932) (lf 52232641470535) (lf 52232641470535)) (node (lf 1040503) (lf 11006509092) (lf 1040503) (lf 1040503))) (node (node (lf 18143619768341) (lf 107214464712756) (lf 18143619768341) (lf 18143619768341)) (node (lf 9224227824150620029082) (lf 1008923975818674262) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105785658223678075989245982) (lf 8191246156226359771144) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 70927023808577)) (node (node (lf 86441664369572614550798358) (lf 1135017070347386952) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362575905) (lf 666607515064238088) (lf 4362575905) (lf 4362575905)) (node (lf 13208400238163494748198) (lf 81373390077966) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3195173))) (node (node (node (lf 1543626759) (lf 3359079) (lf 1543626759) (lf 1543626759)) (node (lf 11342749833) (lf 1008900885000749084) (lf 11342749833) (lf 11342749833)) (node (lf 15906480269) (lf 882803943590625306) (lf 15906480269) (lf 15906480269)) (node (lf 9372022478413690945710) (lf 891802890870751264) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10403094675) (lf 107213927710748) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123072213014) (lf 1008900885806055464) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711950551) (lf 108863664685126) (lf 16711950551) (lf 16711950551)) (node (lf 8389615707) (lf 122058407919676) (lf 8389615707) (lf 8389615707))) (node (node (lf 828746454143238280) (lf 963877534318641198) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11658900736126696718364) (lf 7084360467899201519662) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 9371950412022486253726) (lf 7231790286609372577804) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3326211)) (node (node (lf 53328528793629) (lf 1144031962425442390) (lf 53328528793629) (lf 53328528793629)) (node (lf 1614019) (lf 9127780360) (lf 1614019) (lf 1614019)) (node (lf 15503794345) (lf 108861181181966) (lf 15503794345) (lf 15503794345)) (lf 3309873)))) (node (node (node (node (lf 548899) (lf 3277117) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 139654084452478) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 891789700019830796) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8255299691) (lf 7305649324896429572116) (lf 8255299691) (lf 8255299691))) (node (node (lf 10268778631) (lf 3473779) (lf 10268778631) (lf 10268778631)) (node (lf 385039) (lf 9150422815860589019164) (lf 385039) (lf 385039)) (node (lf 1513262256791076936) (lf 1466400) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2056371) (lf 122052099571744) (lf 2056371) (lf 2056371))) (node (node (lf 99516339626131) (lf 954870333990141982) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120639541) (lf 900815594529030190) (lf 8120639541) (lf 8120639541)) (node (lf 1117015867118911640) (lf 78074452492296) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 139105067180221) (lf 122059079008326) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 33537319477275) (lf 900827140340645946) (lf 33537319477275) (lf 33537319477275)) (node (lf 9298023808194401697964) (lf 9150548933142830039098) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 64328745918501) (lf 90169349013516) (lf 64328745918501) (lf 64328745918501)) (lf 3260687))) (node (node (node (lf 1597603) (lf 3293515) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 7822257240352062128152) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 110514274869385) (lf 806229005224329230) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057823917) (lf 1071938082557263892) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 147336437276676) (lf 3441021) (lf 147336437276676) (lf 147336437276676)) (node (lf 167130062766120) (lf 1135039057962696732) (lf 167130062766120) (lf 167130062766120)) (node (lf 64327135043605) (lf 1071955128611618852) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980582645) (lf 7305793448880598712356) (lf 16980582645) (lf 16980582645))) (node (node (lf 5838725143) (lf 878307491728326696) (lf 5838725143) (lf 5838725143)) (node (lf 4228358203) (lf 131954281644096) (lf 4228358203) (lf 4228358203)) (node (lf 53332690034719) (lf 74775380885512) (lf 53332690034719) (lf 53332690034719)) (node (lf 140204578824415) (lf 1071986461069115472) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 103364630364308) (lf 1035935129564659776) (lf 103364630364308) (lf 103364630364308)) (node (lf 12953575583) (lf 9371972920119112007752) (lf 12953575583) (lf 12953575583)) (node (lf 16443547845) (lf 999876089399083020) (lf 16443547845) (lf 16443547845)) (lf 3293467))) (node (node (node (lf 13221568645) (lf 3490139) (lf 13221568645) (lf 13221568645)) (node (lf 1384489) (lf 9371657643955939688476) (lf 1384489) (lf 1384489)) (node (lf 1679499) (lf 891811142442729492) (lf 1679499) (lf 1679499)) (node (lf 13503584176538449985582) (lf 8191246166121964421146) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 7600842271574514024582) (lf 878307490654584856) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 93091568025198314593337364) (lf 8264979101420431556638) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104419007622332438) (lf 108863664291910) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2089207) (lf 90168544067620) (lf 2089207) (lf 2089207))) (node (node (lf 31338296188949) (lf 116561320181844) (lf 31338296188949) (lf 31338296188949)) (node (lf 35738222026805) (lf 1117015864433901664) (lf 35738222026805) (lf 35738222026805)) (node (lf 123710025162911) (lf 999873890375827464) (lf 123710025162911) (lf 123710025162911)) (lf 70926889394241)) (node (node (lf 105014032031887) (lf 1026937276360065108) (lf 105014032031887) (lf 105014032031887)) (node (lf 8657575969) (lf 806234502379896840) (lf 8657575969) (lf 8657575969)) (node (lf 16040911047) (lf 9529720846) (lf 16040911047) (lf 16040911047)) (lf 3326245))) (node (node (node (lf 9597689991) (lf 3539303) (lf 9597689991) (lf 9597689991)) (node (lf 163834346455074) (lf 1116987276057837596) (lf 163834346455074) (lf 163834346455074)) (node (lf 7449747535) (lf 1062947928685772826) (lf 7449747535) (lf 7449747535)) (node (lf 1007733) (lf 1062939679260966944) (lf 1007733) (lf 1007733))) (node (node (lf 1220629) (lf 878307490923020316) (lf 1220629) (lf 1220629)) (node (lf 1515671) (lf 1144008874627416104) (lf 1515671) (lf 1515671)) (node (lf 16711868569) (lf 974928) (lf 16711868569) (lf 16711868569)) (node (lf 17114833147) (lf 108864805060676) (lf 17114833147) (lf 17114833147))) (node (node (lf 50031738724379) (lf 131954482987054) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916399665325) (lf 8412580084404233699374) (lf 103916399665325) (lf 103916399665325)) (node (lf 70925010329633) (lf 693631310576697356) (lf 70925010329633) (lf 70925010329633)) (lf 3383707)) (node (node (lf 53328528777241) (lf 131956429316192) (lf 53328528777241) (lf 53328528777241)) (node (lf 1613893) (lf 1071955126732570632) (lf 1613893) (lf 1613893)) (node (lf 16711983305) (lf 129751902421006) (lf 16711983305) (lf 16711983305)) (lf 3424565)))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 1204357) (lf 1204357)) (node (lf 10773132748219717271556) (lf 6198808653873847435288) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7896134315035445444742) (lf 76973800554508) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040960235) (lf 103364025614356) (lf 16040960235) (lf 16040960235))) (node (node (lf 13490004101) (lf 3375481) (lf 13490004101) (lf 13490004101)) (node (lf 4228243471) (lf 1080969474154692636) (lf 4228243471) (lf 4228243471)) (node (lf 5839167571) (lf 846775147242684452) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056518695862450) (lf 14898937888) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117108257235077) (lf 1008913529518686238) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825541145) (lf 864790096044884020) (lf 3825541145) (lf 3825541145)) (node (lf 6376087579) (lf 666607517010395144) (lf 6376087579) (lf 6376087579)) (node (lf 139105000128700) (lf 8707863110767084290118) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 18143888187405) (lf 1026927929907249210) (lf 18143888187405) (lf 18143888187405)) (node (lf 9298023808193998979228) (lf 9150620990736868098106) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13134604257418382426148) (lf 7231970430594467725324) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3227925))) (node (node (node (lf 1409359877) (lf 3244369) (lf 1409359877) (lf 1409359877)) (node (lf 6912548903) (lf 9150422813661565763608) (lf 6912548903) (lf 6912548903)) (node (lf 1646789) (lf 882803942785318926) (lf 1646789) (lf 1646789)) (node (lf 139104127590573) (lf 130851816718356) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13758734477) (lf 3383707) (lf 13758734477) (lf 13758734477)) (node (lf 1466419) (lf 783720903766032414) (lf 1466419) (lf 1466419)) (node (lf 14295916741) (lf 1071960077420576828) (lf 14295916741) (lf 14295916741)) (node (lf 16980549861) (lf 8781532974780047196196) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429659287) (lf 1008913530189774888) (lf 14429659287) (lf 14429659287)) (node (lf 67624059232283) (lf 1117002670294368328) (lf 67624059232283) (lf 67624059232283)) (node (lf 69825364451415) (lf 7231970428395444469768) (lf 69825364451415) (lf 69825364451415)) (node (lf 1148555360443678910) (lf 130856782774366) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 52229017165851) (lf 1144021520621748288) (lf 52229017165851) (lf 52229017165851)) (node (lf 17114325179) (lf 1080987070233313366) (lf 17114325179) (lf 17114325179)) (node (lf 130307497435301) (lf 122055186694156) (lf 130307497435301) (lf 130307497435301)) (lf 3408159))) (node (node (node (lf 11074183301) (lf 3318163) (lf 11074183301) (lf 11074183301)) (node (lf 2751766537) (lf 7084306414808068325404) (lf 2751766537) (lf 2751766537)) (node (lf 1695883) (lf 81371847065620) (lf 1695883) (lf 1695883)) (node (lf 132507192058063) (lf 1062934181703188506) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1163400) (lf 1026927927625547800) (lf 1163400) (lf 1163400)) (node (lf 103915996881045) (lf 9371846796239801221150) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967038151) (lf 13288529990) (lf 14967038151) (lf 14967038151)) (node (lf 1693423836756623476) (lf 11006902308) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 10330428896601853558792) (lf 136352529481848) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570860085) (lf 1144039661221429348) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699612319) (lf 130851011411976) (lf 140202699612319) (lf 140202699612319)) (lf 14167680482238152835136)) (node (node (lf 122608365592719) (lf 1135023667417153620) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115624304824) (lf 891811141637423112) (lf 106115624304824) (lf 106115624304824)) (node (lf 9076870067985174806694) (lf 7305649321597894688782) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162411))) (node (node (node (lf 10134610055) (lf 3260781) (lf 10134610055) (lf 10134610055)) (node (lf 103915460010125) (lf 7084333436405832597532) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302181903) (lf 103366105989152) (lf 5302181903) (lf 5302181903)) (node (lf 1007699) (lf 12616957984) (lf 1007699) (lf 1007699))) (node (node (lf 29139004497941) (lf 1008913529384468508) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466519) (lf 7084387486198430908456) (lf 1466519) (lf 1466519)) (node (lf 16711852233) (lf 135805524607056) (lf 16711852233) (lf 16711852233)) (node (lf 17114816747) (lf 13153992772) (lf 17114816747) (lf 17114816747))) (node (node (lf 10404368998033204142098) (lf 878304193998700596) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 139100906021021) (lf 1080987067548958766) (lf 139100906021021) (lf 139100906021021)) (node (lf 1859683) (lf 8707556834106585333772) (lf 1859683) (lf 1859683)) (lf 3260681)) (node (node (lf 10625756950164884652056) (lf 1144037463741677664) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 11953940565910645915652) (lf 693631311851765772) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16712081577) (lf 1062927585975828494) (lf 16712081577) (lf 16712081577)) (lf 3359031)))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 774711505085333528) (lf 99517413531813) (lf 99517413531813)) (node (lf 1646665) (lf 9396215820) (lf 1646665) (lf 1646665)) (node (lf 16846282987) (lf 891794095449096212) (lf 16846282987) (lf 16846282987))) (node (node (lf 7379454317793297612932) (lf 3473785) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 131403384938639) (lf 1080980469271134236) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430150867) (lf 90165322604580) (lf 14430150867) (lf 14430150867)) (node (lf 8121131093) (lf 1062971565098647584) (lf 8121131093) (lf 8121131093))) (node (node (lf 7822122132367603810436) (lf 1135014319085289502) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416622761) (lf 864793394579767354) (lf 12416622761) (lf 12416622761)) (node (lf 14967070931) (lf 84671522357256) (lf 14967070931) (lf 14967070931)) (node (lf 2089087) (lf 1062958372301406278) (lf 2089087) (lf 2089087))) (node (node (lf 10478020867438799962132) (lf 1116999922454822970) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8523358271) (lf 9298113881832055013440) (lf 8523358271) (lf 8523358271)) (node (lf 15906676963) (lf 8191237151226128269324) (lf 15906676963) (lf 15906676963)) (lf 3375385))) (node (node (node (lf 2483134469) (lf 3391829) (lf 2483134469) (lf 2483134469)) (node (lf 11342766215) (lf 9371846792941266337816) (lf 11342766215) (lf 11342766215)) (node (lf 745551) (lf 12013649934) (lf 745551) (lf 745551)) (node (lf 8855504637150434525356) (lf 10335027226) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1216014783430647814) (lf 878287699444989976) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 417811) (lf 1116987276192055326) (lf 417811) (lf 417811)) (node (lf 14295802005) (lf 13153894451) (lf 14295802005) (lf 14295802005)) (node (lf 16443547829) (lf 8191246171619522560036) (lf 16443547829) (lf 16443547829))) (node (node (lf 14429708439) (lf 1116999921246863400) (lf 14429708439) (lf 14429708439)) (node (lf 138001528627387) (lf 1026937274816561236) (lf 138001528627387) (lf 138001528627387)) (node (lf 105785658228184424664186958) (lf 107761266884616) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70927023841401) (lf 15972958318) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 52231030448159) (lf 1026930679290298440) (lf 52231030448159) (lf 52231030448159)) (node (lf 1581121) (lf 1135039062526099552) (lf 1581121) (lf 1581121)) (node (lf 61029808365639) (lf 8707863078881247084556) (lf 61029808365639) (lf 61029808365639)) (lf 3277089))) (node (node (node (lf 1006706695) (lf 3391845) (lf 1006706695) (lf 1006706695)) (node (lf 11342766245) (lf 837764099160358940) (lf 11342766245) (lf 11342766245)) (node (lf 1794187) (lf 1112518860265586708) (lf 1794187) (lf 1794187)) (node (lf 140203773452463) (lf 129752707727386) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1812111379) (lf 1144021517937393688) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759956) (lf 837764099965665320) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101255893) (lf 1062958370958917683) (lf 15101255893) (lf 15101255893)) (node (lf 2040053) (lf 107764756545596) (lf 2040053) (lf 2040053))) (node (node (lf 10268893321) (lf 878304193596047406) (lf 10268893321) (lf 10268893321)) (node (lf 68723839311901) (lf 1135043457082949752) (lf 68723839311901) (lf 68723839311901)) (node (lf 8265145767599913156766) (lf 8781713103371979554824) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3227907)) (node (node (lf 999903581552459918) (lf 1026938375871692886) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1597507) (lf 74774777298952) (lf 1597507) (lf 1597507)) (node (lf 16712081639) (lf 103363622961166) (lf 16712081639) (lf 16712081639)) (lf 3326251))) (node (node (node (lf 1122313) (lf 3211631) (lf 1122313) (lf 1122313)) (node (lf 103365704188044) (lf 6862999529118679597084) (lf 103365704188044) (lf 103365704188044)) (node (lf 14966972615) (lf 135802839924768) (lf 14966972615) (lf 14966972615)) (node (lf 2056437) (lf 107760730013728) (lf 2056437) (lf 2056437))) (node (node (lf 83417800140907063963435012) (lf 1116999920441557020) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1368215) (lf 9371846801737359360040) (lf 1368215) (lf 1368215)) (node (lf 15101141145) (lf 15972810803) (lf 15101141145) (lf 15101141145)) (node (lf 16846119099) (lf 13154385988) (lf 16846119099) (lf 16846119099))) (node (node (lf 6862900449933387776138) (lf 1008913530995081268) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557073053) (lf 8264979113515059462196) (lf 106115557073053) (lf 106115557073053)) (node (lf 15369789603) (lf 882782497342226444) (lf 15369789603) (lf 15369789603)) (lf 3195149)) (node (node (lf 1335331) (lf 1135032463510175844) (lf 1335331) (lf 1335331)) (node (lf 8412634141899923931268) (lf 76973800161292) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1117024664420122792) (lf 846758097832902676) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3506487))))))
set_option maxRecDepth 524288 in
private def p30283 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x229c42b87a9101a1f9c45e817902ee0d9c15982b50eaa0cc419b80df01c608d412c82570e5a2e7c33648798eb206cc0e888791a4a34740c78ba49a3b034468e4e3b8fc60aca5d2c441174a189c0688d488faf1f5c45287e09a4b1d640d984411a4a3c443138ba51c9934960cd818f1ae52e9621f8ba1a07a21c243cc759036610fc8298d251c7603446c0819510f11fbe0c78e4c8cdb1fec3f782e70cda0b425cfc89d11711d663ac8f1495ab033c51ec06f01b11d662388de720b61d640688d448eb3416c2208f110c4e21cc45388350fc61d6473a8571079e125415a841f084e095c76e8eab11770f9c232805520b91d661ec84411e22189c43988a7106a22ec3f1846d07920ad412c871915aa411c24a8759174a020c51e84f509d22e7c6b38ba0a0bb16cc1ff505b88e2379c2208f110c4e21cc45387e308d2028c06c806f019e0a2415983c9079e39d282cc19b0159415e07385230301415605a8b30a0a711043138e86a0a300d4055504f892a0ad4826d0251071412636986cf0acd40be36986cf0ab940a62389049205240bc8278571209a37ca827c4711b9e40bc8149049209b01ec2248447209940be814904908da11bc23884471bda40bc79b504d88563e5a825c2c9045941262358f15208f15c47415045806a0222821c289056541062388de69c77074471d47ad91021eb281fc77d207b22943d3833302f140ee027809ea07301d421784189fef0a8c333487990e221e445288570f4e1e147fb5033a06602aa81bc4bf023d40d616382c5006140ce7af8626a063095c10b502f80f640b62e7842d083140ae0a281f3013e093c15a50299dfe409e2b88e78a04b215c3f3502384d2058404f5021807a065c054501f846e3d1280ec03d015e3d7c312501b90ae21e280cc4650171159602d84008ac315942298560a02f115422e855ea02b196c32984609ee71b3c1db8f728e731b3c39c5013809e10e420050118582044419082de9ebb08047ae47898f1222943b8483190621112807c81910691e1e3c3881110754036055878101121dd644a8774a0171e2c804c8a710e5115e2fb850c802b117c22b801507621572803c4e90acd40161d8832907b5400e133822686770aec0b5833aa0030aec19d48b5916e22d27ffc0a301a93ff628b81c102ed0bee17d83da9ff7037c0bb4ff99fe602aa7fbc0a9000605da40cc8a710313fd60bb8f650ef93fce3c38811103d3fc642888a5106522ce7b480bc9027204c40a88b29fdf22743f74df981f60b3a401c8b710051b7636286dc9acf04bc7e447ed9c02359c0c68df88ed31da43f682ce9fdb167c34b4feb825e125c2674fe983be0b3a7f3c38b0c7d3f96367854d0e720bec26e4fb981ee3ee41674fc785721a847e34fe3875e0f6a7e3c6c5061e3f1a7f0c26b1fbf0be41ed4fdd8776198a7e9c20f05053f26362869f1eb21b6c421cfd310851fd63628fc88edb1db43fa42cf85720b3a7edc6cf0dde1cd241fc8ad107d3f661938fbc9faf3f340ab4fd586f60f623d2c2c106fa0c7435d82de8ed71b143d2876b11421b6a7e9c8b7112d3f463628fd08fa7221c3e947f785861bec1a5476f85ce1fdc3b78fd1912e1b6a7e7c6310e31226e44e889a9f9b3ea445042e385820b8a7e5c7d3110e227a7e4c7ed0ed2226436d4fc78db60b340efcfb31131076e0ed82fb03bd3f1624b876b108212ca7e1c6bb0e2d3f063b688129f7f064471f4fbd87620f6a3d1c89d0f453eee424886b910e21aa7dccfb502a922263b788890cf53ede579879e9f6b1e847d9c8ad0fd93de617782eb014a028c0ec4f738df61ce2433c76f0fee0b9a099c8b710cd00a60aa802785ce3dcc3cf401d9ef23d6200ac45f08ae02940518029004e007400a855f026607627d8c6bf05c13ebe2108bd69f5b089c2dd4fab831a381a7d4c76b0f493d4e1618f529f4f0b0c36786fb0d2d0b7616082dc85c30b041704fa58dde1c4a7d1c163013d3d4e37d8f529f4310f404f4f9f881234ea7cec0a3014203527cdc867116e1f4257bc60b0c4d2bce45b884285531bbc39b42a7854e0be41544799840e093238ec8810f311c6638e867f0e31295e52b8af306aa2bda1eec2c30dea0d221a1c2c306850f661ee82eb07b13e661d887389f2f135c20b487590ea206e44a881a89a31b2c2684f4d80aa3d3220cc3e9083104ce09a81330abe117c0184f95807e02ac158877f114e1f8a7c9c8a50fad1d8605587810ec2206c1fa4f9187c216441fa47dd87c2164402383f48ecb1d943ee4f8f8c2e11827c6c04707c20fd410d8f8b903a1f3642b87cc9f13147c34b47d9914e1f627c3c29b017d1f167b387c49f0b02fc7b0cf610fb13e0e29184609ebb00fc7ae80aa9f03011c12b84231eff01940444f7d8c220a441374f7b864e0f6a7bcc67b108a3dde456888a904322944104f758c1618927b9c8b70fed3dc63eb88a50ef93dbe03580be9edb0ef43778f569ed702fc220826e9ed31df47b3c8a50f113d9645287a69ec71ea47b0c8a70f153d7e43c88570f093d7610c87810f9322543e44f5b8d4a1c227acc49709993d5e36785530e713d56368824106093d4e1db834a9ea30edc37d83469e9f12240674f4d88ca0ffa32fc6cf0cbe3d2e12485d69e93137409b850e9e8f15e42cb4bb98d921b2c5dc4f458af2171236bc6c50dad28b618483131459) (ReplayFast.packedGroup 6 0x3faa84dcfa902b1426613787df1061168e10485a2a12f203c4345095853a09ba849c48300f6424614480ce8b73081c01844bb89761a5a2d3c5a70b721a5a0e1c1c310013f067e0867aa11f220c326508d8e3e192a845c0e70301422601a80a8a10f173c331489d8a2e2272839c05f0179168e2d185cb0b0540b602f8f869027204c3845023890601ec067501f8156000405f4ff5851e03027f5c60b051e09c27d5c267013d3e5e37d83b706893d6614d8f6e9e9307047fe800701793d16304829b0c9d338e218841899bf173c20c48bd80f6205245bc0bf001209ba456cf6711570a3c7b748a7851e02fa452c6d31e91227601e8ff4912b11ac839476187c21d82449c04b204522463658fea911f1b2480f419183223eaa446c47f1f2d221e3648f448b8f1b242e345c98d9217222e1c6c90b85171636485c487e70f841f943f787c20fda1fac3e107e9132e36584ca899b1b2c266487d8d963d6236cc6c50db11b6e36286da899f1b2c267472b8d8e1caa394c6c70e5110361f1840c88270f8c209441187c61042166c2b905990b4615c82d0881f0f8c2074879858621e242dcce3105711ac66f4815890240b2405c81510151f5640a87d490232274415479d913a1e723b3c8110ecd1f7e40887de8f9f20443e7479390221e4a3ffc8a70ffd004645380108f8f229c3e3451d90b61472425c85b1095210642d8840904f216c41347b390b61eca430c88710c1203e456880e90bf22b44554857915a217a402c8ad10091ec645687b08f6b22dc3da485190ae22f2098c89502611d7e44a875e9047225441147fb914a1fea3adc8a50eb5213e452887c905f2294428467b912619ea416c8910cf520ae446867a9053223c33d451d909e1472222c82d08891ffe41584448ffb20bc22247fb90521112173c7ff05cd1fe63fe82e68f3b1fec173475d8ff20b9a098c79d026100463ae80108ecf1d9c00847638ec600423afc75f00211d6e3ad80109edf11dc7b75019809e0ffa809c3e720253e66050901885531b3c154456587ce15927a7c6cf1f31060e052818282ff02940bf4185814a06120c3c0a5030d10761f4841c882b0fa420a4f4d81463d3a067c0a3019d1cd63678734945b0c54516434b85860d2a1a4c2c306911cf6367873c8e6f1b3c39b4181814a0602254c3eb095102e605080b887fb0f9c1fe473b8d9e1cea076c2c701d90b7e16082de9e971b447a545d78da2175a20dc3e90835105e1f484168b070fb42c143fb87ce0fea201c3e7080510061f3840087ff0f9c1ff420d858a083226ec6d309b92ee63628bb891030f9c7a64855910221527fac19101be3fd4057508590321dca841c48108c1220e42b8882a10316842d78696a0ff182c80e507d8e42193a83dc05704551d8602085910ec101c60388073060941e6304864e90eb21d431250778842010483a84908ef720443bd5075906a1dfc0545073884a1242838c065208941be133822a9eef0b9c33d8f770ff108c61328304845308c400c8228a0db072c182506b801a05ea671cce308e611d4795506984d20c123d7c7650f5d2006173881510011ea645387a890e721cc74650678056048a832c0db02ed418e12782aca0c3013413382309c93366473b818d1c91417e3b9877f914e1dfa82ec3e700b60ffa82bc0a520ad3d461618f50961726ac4db874513652c2637c873896072c2458187451615416e82d819b031e35d282dcd85032a38fa82ac9271296414e1558944868f0b0c1a350438e0e37ca820c2ed0549395e1e382b2911716cc11648778bd608b23f4c8110fd10d9624f869681c7038c23583651dc9203e445867a86cb038c239846b1e42038c1b2846b1e4510fe82a8a9886cb10fc071847708d641041b28dea877304d41dc81d886cb0d9423581d1101e21ce0c78e54901f0d940e8905286cb028423b846b101e0d946f5480f8312063c0cc8e5520ae38a21b2c3c7014211d4235844120a6148c7928e570c4e21cc43b88a711021f8c4078365065a061c00f90431e9d414e1e3846b0882414c72bc46b1cad414e31388771102203c1b283331ca9411e010822aa083038c2358e8ca07f0f2474a443f81c611cc2358f2101c611dc2358deb01c611ac74683c708d210fc071846b1d1a0f1c14283d90e322cc472bc7071e4d1f9e14481b315a910fe6d890590f0a215c3f382b305122b540d981d1087e395a19bc18f066d10fe0c7843f207e4162071c0e31dc5394e01184608f2b21cc4538834811b229c3ca408b811a000404540e39ca6038a3cbc8950f2d40f606f817a90b3226c42c4847913a211a7fdc23d05490d1616183449e1707d43d3c7a7114a1eea3e1c8110f8539d6230861f0c3a1a5a729cf150e0e3c4256ac0a315a939461e381f89a4b0d4c1384d1d87ce013c21c83fe99c7337c78584791e11337e237846d1e312e9606f80fe974300b42304b9f8d721a5a43cc6f5068920361f686968f830a3c15947bf914e20323acc32507a91cb67c988708cdb10fc7fd40e381c63c1a19bc33306c9038e8208ee301c611b478740e38eb206cc22081d110f23a0c1e380e3031e394472986270ae221cc45387bd0fc620d40fd82b501061252071c3c70882038c7288e530c4e15c443b81f9066322043df40e3888210fc0718ba10c4d038e1e3846d08de10fc78f8ce319be15c40fc87bd0f82)) (q (ReplayFast.packedGroup 6 0x4c893521388de1242671c47723d12cc6238848e962f1ae438941178aa60ef439d410d822e04340184b15962a2c5c52e834f14c12c5e58a835106aa2c5a58fc07b19c52c5652f8b1506b62c7a58ed21316622c741a78b26a427484c58f8357162d484e1a9835d1629481e08c9206a423109c01d8086827b0b04163813ca41f00ec01c8c98a307460c36c520d906612427a4cf651ece11ec7a4520b8efe20d4248511180824442904c13b0061481e36082e0a40b11c406040c380d611dc0615203808a0fca900c6a122dd47fe40188a8a3fb01047fc83f2a3f711ac24851f98da21b3c33051f780ae04728d0c2b301c640948d04ffd8566466c7b74f639ec63ff28fac071013d47ce304846f0ff522ce02f88b2a3e306cc2628544a3df06cc2af51ed80d610428f5c18d015947a6035840ea3cf1e1c24951e58c1609ca8f1c065081d478680783f2a3bf010405448298fa620a28eec433013e13bc20b51db846e096a322c69d0dad18f631e844d0c891e86095830d02aa1e7c3d08af31f66133433982cea257148c0c14243806240d412183048de31bc437984608e530164215912a87530ea439451d9852209c28ebc421091d475635086daa3a71bb480051d186f60f5a8e7c3bb0cba0aa21e8c743073e0f428e6c6550e75472e1c49010a39304a407d8154a38f11048e2c8370921470e2388491235a02fa8e0c6170c81463637787388383070428b918d017946fe01f80aaa37b468c44a51bb8952440280bc455202e15741de8736a373080c11c826ea36f425c44747f18fa61fc22dac5b52115443622e863e898300dc88644bb898212ea8dac5232367069484551b1a34e123a859d0b30ee1433610090cca35f16ac85f504ba09604128d6c793107546ae3fd8832a353037c85847cfa34a1f3c43d51a78ef620ea8d2c2010431468e4118836a34320e4248519f8f0e02aa8cec03d0155466e7b387e0a33300248bc4e7587d239d28cbc7d91ef9465600f809ea327148c0f0519188ee3e128c7c6170cc946363c98830a0af074482b508fa11e1ff28a1c00901111bf61449142868b0d1437e8460a3171bd41a351898b0a22027c5cf8b0431043e018810f045d43d623a90f4a30f095c50f518580a2119489451839002228a8c0c52108c145fe03584770179435e21d90d6a25310dc8945163897e458a73ac4811ce945f614d80c0a2f70a3c8bcc60b04dd444e0c29113030145de133822ca2eb051c7bb517380ea0fa4219888ca2bf01d48af4f8788fa3e1a8b8cf671eb145be18786d8a2db0804008516b8862337a8b4c07b218b0fa4862513d81be44f28b3c6fb076e1cda2dac3b50309169629385250b4a16d434b51658c9a220c3c8516388560ff2858c3e300d606d400890b08b0309142c0820ca2c316448ae515f886a337a8aec6090c4941a61309068a2b705940af8304a2b312a434b515786420b7a8aac3f11359454e01580db045a0b2407f51518cd6181a8a7c29f05420c128a6c1d52297075c1824ae785562b9a8a4c0e70309451e2438460a28b11840c286fd0689450e0d980cea2830ff41ff85a10979087610e8030a27f16cc2b2480ba002202c33d513d836e145c0bb513b8822104c23984cca2730a8456a51378c2209ba836c1cf20d944d628c851b226712cc898c841105944be24b84cd096620fc422512d8d6a1b8416e512b88c644a625f83fc8f4f1e9c0fb5127804208b2892c6650bb2199a891c801109944867b080c0a1070fa4841511fa23207dc88ec3310f1d3e8e0258fa2a23311ec88c466d836a19b405e511b81be040288cc1bd0179445e26984a8a22b185c7c1c0a51f05444e1da8878a2233fcc054510f808202aa886c14d010d337e2408cdea21716ac4404f6b851e08047b540f18402085c078875ea213173c300510788ce09ec02980b8a107185c84150fb808243ea86bc46321ad441608e86c1023d440e1d683d49fe73fcc1fa51018c36186434b50ff823a047c36082dca1fb104414485bd0cc543ee45680aaa12b18441009094a1f316141fa50f787ce118c23050f58c221ffa879c24f011140de02c9036a1bf118c86f50f18c2e120433490868f1340b43c48084a1bb11ec86e50ef805608aa86fc5b720b941ee12b90df20e1049e83d82de8243049c00b8120a08b414482f9044a1db1e2c3bf80aaa1d7149434b50e98b06439e2de8410a01b095c80650e5876621e2871c6110ff52e7e2508b9ea1c33e0486fd05f20a143760e080bc915b22b43be50db8426041a45bc7850efa1d947b388b6a1b300fc10080af1ee23df286bc5ab2031435645590d38f161dfc05650d181be43363ad90cca19f16ac21b8880973f1bcc5cf50cd8efa02ba865c42d07fd100e02d85b70805432625e83fa8e7b0edc37d873c9fdb16a47f650c787761cda862c4311119430e2cb88611051430602c85ab097e100a816c47d205942fe30b86690c7d12f625b84bd0d2d42f62d6822aa177013c25f90a8a1731ae438b50b790421dc285ac05508ca10b42d983fe827b01440924139827204f401850b39ece02f2858c78b017942be35e84c2a15b080413750ab8b9e10527c1c4851f0542a621c83fca14f01d401850a589c6105a851c4d70829428614790a10f1602fa850c7d90c160a3c3ff800f04dd427e3058201213b1d9c4184feb8c161ffa7c2c28f1f0a) (ReplayFast.packedGroup 6 0x44f47144191832237f40cb8e3e9bfb06446fe421d844a0872877c01721dd4c8616082c5045d43ce02e90f3208d4c7e0cd8e8ca63b3b1c89b8f24a63707447a6801f030d4c66225845d0c814c5e36886d300f6107298ace77033a381a989c46f08da3cda988c46f08d6352a987c04103ab467c248415d88de11ac744407780ee075426c80e502ba050a986cea70ad63a82985c6d1083944de1009136a613354c3398d44a60f11d48f1530588da4c0e28b87faa0cf0b5c8338229028a093c045530185920b5c714814d09824bfe00380fea5fb11bc2358f12a5f7145c0db8178a5f30b1c1618184a5ef11bc71b52f58ada15c479c52f388421242978c42123f54bbe29390eaa48315b492052d385760af402092d301554bb6225845d0c851f7e3ef883aa5d7479c05452e9803600bc11352e7890e033a972c2d304514b8e22384550c854b862288030a5bf1afc16e4397871e05f41cb5273863a49ca96ec84f106541f623c907ca48b49141fa529385ae08a27c5c0471f15433601f90cc838311ec0e051a988ee46a28a0c437228119b60c5866ca16311dc85848438d42210a84acfdb2525407e238901e853b0a7484a51dd80ea47728e4c30d239146460359190a06300e481851e988ee47a20efc30f03bd4b6e34e86daa3a30c748e85089873e42228f6c47723d901a61d28068a253016489451d5861e47528e9c3a523a5445e28f9116a2c701648b1487590ea0fd293dc48703ae0eec067522d86fa49ea903c0552459472e19092068c3b1aec8e545a38c3a168a96cc2bb057a4b5e3088272a5ab403c2484127824e08a2969cf7104e5403e80783f4a5a3029c06a52cf879e0aca966c31d07b54b2e8cf9212a5931d7c3c64fdd9fba1982963c71d0f064082924c05724911d9e23883e1057e0af402f8427007612443b3883a9f3301547cc5019885e4062962c4651a3940c615e82b920614b0e0329210a58311ac212905ca57f185c33152bda2b6027a95dc4210fb94ae64198f67106a1f641479199a332229a95bc10b00614ad626b843121554ace03d916aa53311b494c52b180be4462957c513255b22244548708901b0fac406513d831644f2955c27b0c854aa621b88baa0af069482b52a78b0a48da88dc18b22354a9603284c0a547095c1e652a1810a002410c442b80f610aa94fc4df08290fee2d583fa8807118c201529d809e10bc1fe51c5903647127c5cf8b07e94a6e12b805f007245ba94cc56d091d47a621191e8a4fb014405c516f81123dae3b88f670ee61f647b5511f837a447a872c37521c9210e095916f108613420efd27d03be480294bc46701714a56073817e8b730fa403e85b8a5271cec7b983b107254a463748708a0b71aac1674e49a0b63922947c533245d4a36360811922ad4a2e34e928986321b62943c3190db94a161928fbca50713ec08e528190061faa93fc6a7059d49f635082cca4f70c7493cc6bb05b90ee605280a3077149de3749000a4eb0eec39d50898e861cae372872a916722cc844506b9f263d94138826d088641aa890c6d90e12217c44c509588fa448484a51ab88fa46aa034c6ed0e55019e03380690f3949ce1d783d6820f037c083527186460b7a3d6c4770f5949be1008216a4db22d43e849118a6214d4488526b89de233a934c37f07b1499e060919b056541361e78493209a0aca932c5690ac5498e15883110565498612b82b0a4bf01ec0185259a05a0a6c92c520d914e3d9c906525d851e496e4539259a3360ac292ac05324a9495e22d8666a4ab09dc05c524d8cba19aa8ecc61123b11da6195826a879b019421283cc85ff0bfc13543cda49a2252031c03904ae125441a8839106e1f1c8128775056a48e4044808b079a0f04004806100c6053410b82190eba1aac3b4488d829a2232928c64d249e09ba921c07b1072490c44184430c95428e23f90a2a357494405f5171a2e220ca246d1ab0919494e03381b9017942ce8598086a08f004c82352518f22220c327524f8fbe2212926d1a70111492e3b28272a4930b5c1134cdf80f6337a923c1a720ad49162c28228a487120c41c8833110620bc2a1853f03661314067841d051216f4328524188da124a814c4912052125291fc46f08da3c02886c44b221948f60278400a4770aec1d18800a3df08dc2e3c5790b8d43f6237849297430294293834117413e4623b91ee9f1b182430790c2917322e439547fd8b5a119c13d90be8f5b01ac7b3882121fa02fa222c22b0452082416c869682f7182c19984450ffa1eb43b2817b001a4792314c0471f2220743b2901b0b2208043058f8d23ca18a4164832d0e060e5291cc3c7056942a60248465215148de3058493246b1e5431252338076109c1f951ef90423d9c03591e9017a13148f75231a372221a82ec065082118f62d6863c911b095c045442b87d210ac446467380f60fa444644b5885a4172258c4b50ce612c2917c12f10f948b623283fc8f0f00f4054878723f5489e9138e9f0ad63a42915c0990656059a7bbc7210c950cd619a8f76a453228c36d52278ae215bc79451b1a362021a452c8a50a0948960328423010d488e23a840ea0cf015c833822e95270f645495221892e12ca90fc7f105a148762bc8f76a43701ec2418416a157120485547c1a04a1f0290cc6db10ae22625d0cba10309485e213848ea42b))) (q (q (ReplayFast.packedGroup 6 0x134037843d013e051423592f3106a40247ba85850366122441d87c31066208441c820f00fe303411682c122724d1c5fbcc0b03ee2fe40c58bf6981b099c026806f087a027c0a2846b25e620d40d9848910761f0c41988210fb220e4107807f03fe0b148f29139268e0aec5fc8c0b8ae215b46e14bf99b7e07dc0c58bf88f2b1e540828c0b17b23632605c7951b02303c605807f020a083c6b98da904ce0134606806f053e3e861508f9b887a4af26b9c20f0f2a36046078c0b00fe04146b98da99b52484c41c8da7a04a11bc5e2856d1f3535ce3ca8d8100de3d346b98267009a303403792411b4e4d0c7d04d738c161e541f088330912099c0268c0d00de10f489c809f1ae64d1c9828da6a2a3206c41b92f29eab06dc6114dbf910620643ec87a920120f843058f750ffe189c6df8291178a3df432780091b8b14dc2074dbf8dce161c2c684b307e600042078411093a425c91844b38dce12644078811111221a44228807107a48c42598411081a0024036917923ca1334146913d20020664728479581a21e526c8c60b21591e56241806f020a1e548af84351b8a10642378d89a42616f46bbc83917c3220c6094bd98fba011c2c8881b238e21d23cad173090601bc21a84190b7a457c5ec807f020a1e543ee8c05180236444148d9297b303445ec8d89090601bc082843322e6105c20c8dbf098a16f4236856d253220e44198883105e423c6bb8be11b8a304e308932c97c3120c03784330832175420b84db07d24c8c0268c13013e098c7aa906d17c13346026826325c930ae2378bc49847063c7284be18542408a5ecc10522e62f6441c9213092211b48af8dc097b3406c8af804d0866120c7ba858504ce47748a84105820a308c6128bd917c2108c6684bd9884e10845ec4c2589064c5a611c10519e21b4c368841f00de106c21080d118211f3e3e78f74980716445f6d01b1ee92fae23a8bc58c12220c812901b0522189c327864d05620acc931908924da476a3cac81b106e207480d87952482362c8b08d7a8f2b37048b08d90820b0414676841f0146109c210879517da2f345e28bd719be0fa403d90c517de40d45f5805324822f3c99788348f2b1e540688c0c8f2b01bc05183e9264640d40248c2517fa300c66f91730b2230ac611879522b904160829333267e4d3a9aac4231e0d08c629181a904ee44ac0c0833d01d608c487752a18eea4a829a9c27705ae06ac1ca417b9dca038c0bd5351834a014c88291f7023e0b5425c906d0d2e149c8d9534f9e0e108c6a6534da0da174499c534b840e41b299fc0d1267d4d2615081d71e994d1e243934315aa4d16150829f22b54d0e133806f03ae032c6ad915a8e5b182c3965341879e15bc0fc533fa66636b299ec2610ba2181299dc58d25594ce683680cb0f314c9e2449326a667041421384212666351299bc2cb06cd492613b92488463097c11852658c1220d443f90fd24ca193a99ac0eb030d4cce08280d12665499638f9264a66710846d2472d8e5a357a993c0d104ce44e2992c60b26053e6e1488829246e0ac493191ef1f36476a984c60b260944e6037804d013e099c0378c13053e356e2e88798982705948ad906d2271041603d8d5b182603648628104a5cb0b54113472d8e5a42b2082c1051e451ebe0c7833323b21ebc97d52dd879e3cc2847c1b70a2e15026d9c0cf05124c9a0bdc18f02f504166d9841f19be120c03d84190ba604147904bdb878e063c19982b320d61f82442c8050eb904162de8bdb020a18241f084790522423c28b8e54820b3a3423c86090b7a49440678289054a19341d683b310fe2214804808d0fd24584995803b0c4a189c15982b107e21c0c1e380831dca06a40bf83930722036c13b82c9020a3842928c5bd20da494423c86090522193443f888520121fa48b082b3079e3b3a928c47900a609945efc6090522193443f888520121f643f486251efa0acc2c281ff078e08b41698ee497b72f6c5ef88289b67107c66f8f249b63039c0d2811e9b5f039c0d391f6982f09dc9724c139ab6107c0688db119be120c0688db31826305c03f807b083216f441490c51b5d20a6148860907c211e4847864d0a26145443f888520121f643f491610c4a3df493182b10b1a161c101882904b5356e9288d5a9abf16443124d5b884e120c20f807b083216f466f93091a56357c862861125ba356a984ccdf090601ec20c85bd1aae4c942029308a64b182469492dd88de490441c88832659494620f848301a201ec20c85bd19be4b749928dc5040211bc308829124a14c9699290c526694c962369333264a362a99acdc108de4c963048291264a4582999c59108da4cc62b69236a65f40248b052dd883e120c068807b083216f466f932f1b1237148b9846f0c220a4496e8dbea65f107c24180d100f610642de8cdf265e35ec6c9860b22e611bc14892dd1b214cbe20f848300f610642de8cdf009a099c04f90c501a236143058145265e37040b1846f052235ac326804510fe22144419009011a1f643f4883922ba3df4159849307e200340f88100a65f182c23692411072220c6dd932d852219323cac79524814cae0d29294a46b48d49205329809a0a0a993c2b30c9a213c3f053258c9a213c43852dd8c9a4b749205323814601bc02690349c633cb4718913d1cb537f67908e8d1caa) (ReplayFast.packedGroup 6 0x9dc41b8775007620d440c83f50b0a43cc91984ab20ce191c8b58d8b108238826c5c83520122bdc01d881907ea161c91986a9106e1dd43ec814d098212b44208cd3011600240308cd704b245e48f281310dd2203a420c46b10812e6e1458b9b1b16484c79d4d8b9b1620e48128f3b1b0e3ba26c5c03b106a20641fa8585106e1dd413b90f31b1a20dc3ba88391106053479d92c308de3c442418431182616f420c4bdb85222f6a6bdc24f04592e6e1458b9b2532225478892b51e692e6e6bd8835103248cc01d83f50d52161425588370eea20cc4108647041e362c6c983cf0ae215d471a853907b2302c5cd84311e21364e41a8819246600ec1fa86a9106e1dd441988210c8e083c60592b31e3d363641a8819246600ec1fa8585095614e471a4d8b906a2064919803b07ea1aa441b877510662084323820f18164ad47884d7b906e1dd40a684c1258601748b58f109abb0ccc0c78a80981711ac032905d0112094c6034bc9a5663c5a24ec49d212d0a2e694828b1aaa2f6469a4bc7892e44c4910428b9aaa0a2c5e4929924262f1c2484bc9979220cc4108839106a083c6054c0d8c12189a605cd5717ce2f8c6064bc988de11b45e3d31122d23572145c28b178e1242145cd5505162f1e236846b1aa64ad46a2428b8516001402288350fb240241f0860b23ca189c3ff832d0e06144468c93531a720ccc6b98d1e851720d440c83f50b0e0fcc354900907c2182c3ff862709321b9c14580ef17ce2f8c899453980a609dc6bd428ba56620d41f0860b0ffe20641f990090c4e1b9c24c83f50b0e1aa41458bc7179244ca145c83507c2182c3ff881907e6402431386e709320fd42c386a91066208441c9025011a191c10785391a72395c91c8199051635145f38be30cf6203c3ea886904b617140a7830b25fe104229cc83507c2182c3ff881907e6402431386e709320fd42c386a910761f0c4198821107240943ec820f069a35145f38be3181620b440788110516212c43488af0b8a1c24208840d0ae201b426685391b7d361e1e38d8185220aca6bdc1ab05ae0494015822e9af321842cb4d73834a45226b7c01d01b135b69458d6b90d6227a6b2c609052247643fd86270566498c32786e906a612647e083d0963f120c58f42718c12206491987d920120f8414892d922f209c460987ff0c4e498c15991b900121ba41cd86c909324844407814b0eb921060328840981b30346d34c278b0e163401d83e1112a11ac1e688351066402440c87ff1042189c91984990dce46dc82e4c1982663f420a8c03b242620d440c83f507e61aa441b87751066208441c888308de4b0c82e91e30b7e17042cb81510296125c42e886510023e3457988890532193c39384cc908300ec44a83cd106a20cc41b8253103220843ba83f307ea41748f184c10d52221c910884110d9301e7a388870266217200ec01d180e034460c4c0781a2301a608c2770455301e00e8105180e309a606c8190fba0f841488c0c980f3094608846b25e620d440c87dd180e402436686d11eea1614133843d0c050076068801c97f31c7c333416182c22fe2616d14f1e9a356c8a5401d803a36b2614c3850459303e026843d1f5530167c9917898030f3c2b881fa97ff0b04162822c803b034400e415b88de11ac78e401d803a36e2072c04b02b6039408f4bfb84023df2264cbf1078316f460941bf878206fc0fc80f903f5098e131825d060904c6145828d0eb9037606e806d028e132409847958512364213ac32d04e912ce21e8fa2803b04143ca846b003a12cc6bd91510fb912ce3ca846b00fe04141f092f3106a20e4419881910421f742598289181912ce0828795003a11ac979883510321f744198821107201bc03f83e1181a0a446c98f4d036612ca5fbc1a7030912ce23592f3106a20643ee807f107220cc4108c01180a20ec3e18dbf0ae2365200ec4b317fe2fec133879508d601bc08283e1087a3e8c6b292f3008a20d441c88331032220c410920307ea12b425785850b0e2fdc6c58bf10c1216f4208840d0c9601b48f986eb0a6e00725fec84b10f92fde133804d00de10f404f8bfd091244e49a38d6f2612361a259c795020a2fdc2594c0d910640943ec90090c1645e460587ff00122f146e2864e9817182c7ba91790562498c004820304b610443e8813324612fde144846b25e620cc41088350fb24024133804d00de10f404f8bf71eea45e42c2800921ce2fc25fbc04d053e0a848ad82c1058a2fd61168bf38b0a3dd23ccc8670fa2096a259c79508d64bcc41a90091eea161c2c685850c16189c1f087ff17e620ec3e18833104220e444188190fb21ea4133804d00de041421e8fa3013e1e6456a848717e216f4609840d1ada30b46148dc10a72480c2b684b297e319ac300479982be05940a2846b25e620d48048f750b0a20ec3e1883310421f643d48839009a083c03f81b3181608b416087991ada2fd45f88bc50ada36fa3ccc46b25e620e4441820f00de01fc5fb87990b7a304c6dd4bf788d64bcc41a81b310761f0c419882110720c1483681d717ed302e0b281ff058a081c7be915b20da35b40eb8d79227a37025fcc2d523ed2fce0378f4d0f2a06cc0828bf904ce0134037843d013e3e8c23592f310761f0c4198821107220d4107807f17ea2fc45f98dbf268e15b46b54bf984ce)) (q (ReplayFast.packedGroup 6 0x2f7e8b48f408ec31d8400e8b9b814e03623eec31d06091d863b09173003a0104055877f106a484c248849508da4acc75085711e851d8600e80410fba1d84055877f106a47ec248849525fa11b40538b9b1cce2e962b88ec4973701bc6078b9b0ae2320c7428c81268d2e6e78d8a2580de303c6738ce9268d21262b88494903f1b8428647dd9e22007402087bda33e47ea3d7c47926051dee19991d88c1b182432645b9a566352229cc56b1ab1131e1488611040242620a8c06502a10b566bc884882a300ec0a8808884631b841824151a3c61044961812b02a104163068f8c81171b342864061875a0a9200ec105003a01840458d6e82f7063c0a682cb1749022e0458e8c81d3063c074408b9a9a3c8c3ee808b1d8d052e9598eba8117022c6a6814b1e4600ec1f0817b1dca0f1c16a87730ef21dc440c902510420fd42c685871e4233ac6778d810462019423991e3098e104216acd4d02963c8c045817b1dca00ec790877b028a14e4305805100760f846788ced1caa039c0d2811f23ee12ac16a83f3102e16e478380650112093c3d745b981ce014405183e900f616e4018820926a11ebe4108ced19e23c1c07184110ff616f4288908b20da01e499c477b878e021c0048065051a08c61188f068a733b941f087af04622e6a0bdc03b0a7205ec40e800900ca1d947838f7d04634acc792408b9a9a052c791808b1dca0f1c79082310eee0cc4714814d033207f419ec56f1e4d08c67148f21078e3c8c0a68199098233c4676823100ba019472a8f0709064acc2188f250832182423c85bd0ba649446d9428d9efa1f5c6c0408b8fba3b1c01d8f21051a3954045877310320fd42c281a924aa112c97c8cf10ef6097c132906d0302060c075833d0609022e0d49255088e09dc029808a8ef706a492a844b25f209dc02990ef182e08ac9a58180811738a40a684c101160174032824f1e0e4acc2188f25082e1064512847909b616f45ef8166851b05a414687730f5237f2146c27702d200ec7148dfd029a062c3d5808b0f2e206c1279301248903a67aa87bd0f5203a2118c1b71e1644f20a5c14b1d1905ee01d8539210a0224043824f028a362a0a5cd4d1e461f74763814b02f6415c72a417b9a9a052c0bd881f0ef632ac714417ba2d200ec1fa858502f63b941e380e3090e38a472a8f07029a06640e8852300ca13043b8877710420cc420781fd098a15a42af417b80a609dc9908cf11caa0744118414b9a9a3c8c3ee8ec71a9a3c8c6b2852b00760f846138817103e1dec8b4882119d633bc0b48f0700ca0224043824f04b2094c0a2814b1b163b940718873081e3b940bd83330a3241ac266828d2245362e0d582d7249200ac8fb4c2799d633bc613803b07c20fcc29c83f50b1a161c8b4913502f535966138e2899af182423a87fa995b182423a87fe984f309c40f877b1957130403291691e0d309e06f818b029a014c01d83e107ea16148b48f0700ca13043b98779011a004481280ff03fe0b24117822d04ee093c91c8ee48fbb00ec3ee859104ae207c7c5877b228514e61fa83f30b0a12ac29c4c0b801247925cdc51702f512e61d8873a80c712e403144c7898e1f643058feb2462145484b4841851245e2030c01d020a01846b7428b8a3a20b2138c4d30d2d03a619992fa80c303a4030828b04e22e6c248846d242601ec959884097370a2c03080e904e201ec41a88391066409444192b317364acc01d881907ea161c2c6923307c21f648048c8d1922359474d4b9b88de11b4420d0c51d4109c613888951d0509c641a8839106640243ec8819204a220c138815d1d363a0c01d83f50b0e16349198821108109c63238e83007620d440c83f5246620dc3ba8833104211ac1e691e320ba4b0c12c86cb0256223c4368fa904e20552420c3e123c61b2c96c8d6484e303cc032803b106a20641fa883707c2182c3af82bd184d03a60308e9880c703a488b4061851601840318bd9108201ec138921322d63b52138c03b106a20641fa858724661aa441b87751072220c8128bd9256609c476a4841851601840318bd91082225475e484185160184031803b106a20641fa858724661aa441b87751072220c812827117b2210475e415190fa3eec447406380c6484c94c8151080a2e6c031916902a322547884063807620d441c8833106e4094417877502a23b4c12b808b0112002420287d90f8e45a412b90311efa0ad45cd81e903e611b403186c70d961512426d23b1099054641b877502a23e047884bc9a286085a0a8c03b106a20641fa92330d5220dc3ba8833104232ac6568ec102a2302a5cdcbc91e8121d6165821680c30a2c5cd8d8b00c2225490992991e6e45a478940618076182c43a85870b1a20d441c8837204a220c3ba806104e311bc13840618076182c43a8585106a206491984ab0b1a161c41c9025110620dc3ba80611b2614e48048af707c2335c03d8d950ffe369e86293129b2b12643738cff1a0644ca6c9d2f704e238da030c835103248cc8048af7106e1dd43ec803b0c1621d42c3858d029a1304256808b0012018412c917923ca3df415d86e91a06203c0984d8d8412160a6c5cb9b0516362c44a84950ae24acc78a4d8b9b1a191c9598cd7906a402457b860b007620641fa858724661aa41f080e31b161ffc37384991082334c66b91329b1b) (ReplayFast.packedGroup 6 0x22a41e38708905716140b1843d003a01fc0a3826717e216f45128197105528962c2843d04ce2fc42de806f003a01040558783066206cc0a281fb02c614ac3c087970efa3d9403f8147014607d41e38ee51c62073c5f0882b9c5e314c62b8828829701040558783066206cc0a281fb02c61e145f6852b008202ac3be8f65014e1d5c0a541fb8ade0f3c0fd475784ce122421e8cfb19f244e471845c18366053c00e8041091602ac3c183310efa1e144289025203601bc0a38c0f0b821d5c8ae8f33079e4d0415a8197049e12cc71747578a56216c0d983e10b2216342c38ecd1d76327c6518cd70c1e144c4078ecf113215bc1e787210eae07ec18d86da8b8301bc607814f003a010424581471056052e21e804101561df403783e10b2232840a58ca508e6170470884b31126098483693251c8517060d9804101561e0c19881972682075a0a7c01d0082122c0558785203601fc0a380a7029e2f7c5128ba51082121c56a8289180617025d2c01d028e122c0a78bdf144a01040558785204a406c03f820f174a3cac42d8bc4984f4b8456a4ba5814e121c56a8289259e2e942c28bea974b099c026815f02c610f403780a317e21b441248f4b0d221a4c1f6820922b600c4115822d076603b41428385225528960af8165008202ac3c2902500de3d3414482a1053e02649678c27144a2e92613ccf519e6456a512c06f14492f7e02080ab0f0a409480d806f00fe029c6078bdf1082121c56a8289259e17048b08f328b833b342e08eba97bf01bc02080ab0f0a40947a68289259e01bc6078ba583ae0104415c0ab0fcf2fb43c241d78b223b3a0a7c01d0082122c055878306621e1480d807f028e029c0d987e7028a058c5ef81f5174a0f1c1e7814f1e56216c8b08bc4829f051c7728163003a0104055878520361df403783e1014607440eb882b1c3e314c62b8e2f1bf618248ae8cd70c4e16342c3814e9057010405587810f2e01fc6138be10b2220aa5f0c585009a099c5ff8be0984f0104055878520362fae8ae8f3297c3099c0268145087a16145f891530da2456c103822d045600c4164838511e20fc40844bdf832e063471581d11bf52e960a281b303ea0f3c7968cfb19f2339c6018ece944b33ec67c8c2c90833cac8b08ec89057010405587851d9a2fac75d47e7803a122c3ccc14700de303c02080ab0f0a1d866018ec68b83010405587851106409480d860908ea4584327862724c60acc32682b121121704936825a8a5f4b74748852b0ec23cbc0fe852f21c51d86748876103ed183e30785150ff51d869138f308c1b3b2c2dcd1bf0f0a1d945fd448b828e3c8a14ac60901561e143be877f110647cc41a864b0a5a124a145c5bd02bb2f840554147803a029c0a380d882b711bc3064147803a01040ad80ab0efe20d43c2888320361df43b0841f07c201bc0a3848322e610642de815d25660a54245846d09260a2c95991732619122e75091611cd90a569599173008202ac3bf88350f0a406c9208295088211bc6af8ed8852b0104055877f106a49048b987852036124c2b8829522c23b6a14ad2b322e63d0a0aec761083e051c241806f083216f48b9801d0082056c055877f106a1e144418427041e0574959829508da124c2b58c131d4d0a566158ea0851718248f9852d0c9505760a3820f0ec2120c0379173003a01040ad80ab0efe20d43c183310f0a409421380a724824acc60781450b7230ac7a1414f8a3614649564147803a01040ad80ab0f0a1d842108147029e300c733414f828e053c00e804102b602ac3bf88350f0a1d84210924118063afa0a3c14f003a01040ad80ab0efe20d43b08421028e3a1423684930ad63a2a0a3c06f181e058c107804101561dfc41a878306621e14812901b0efa108421380a707c2490466e8cdb1c4605744158f190926182431391f322ba1a8c1f88587028d05760378c0f028a12242dc8f1a829f0074020815b01561e14601852b003a0104055877f106a1e0c1988785204a1d8421087e702ba399c6138ba521f9051e30480ab0f0a406c31386e70f021e5c812819701c204040f9814f028e0acc15a8299052a1e620aec01d0ec210840ad804101561e14812878306621f9c295842705163a240ae8bc4851701bc6078163028a00743b0842102b601040558785203640943c183310fce121c3c087970eca029c145844109164bdc312819707e207dc08081b3001a210456a428b80de303c0b18145003a1d84210815b008202ac3c290250f060cc43f3852b084e010405587810f2e1e1480d877d07c2182c5e292d315ee3dd43fd8ce51c4e1a8c37383f10b0e065c08080e181c2037c14547e780de029c3f38e671d8a15c41e782b3056a0a241278f4d096606cc6748e0e8fcf121c0378c0f028a28942dc8c831902339a2dcc3cf18021f9c159415b803a029c06c85b9003a0104055877f106a056c5ef846f003a1d842dc804101561dfc41a815b17be107c241806f083216f45f0cbe10f092f7e751924117bd056e3b084211d0e007402080ab0efe20d42dc815b195516e63b08421084e007402085b901561e143c1877f204a0cc441a92b309123a1c655848b1aca0f3c78f4d659d0e01bc05382b3056a0a241278ad5096606cc7128ce9832e07e2673c06f268e303a655c4930ae23c7a613cec322d23b6260bc5711e29)))) (q (q (q (ReplayFast.packedGroup 6 0x11c414788a7142f3d846c848c19c5601bc02e84651c5a11ac5f68791114e30fa09ece2b01ea01bc71280e30e3609f47178c95190230c44558bed0f2103d66478e2b01c61c6c09e8acb05d20bd41358be505ee0ba4071813d02ce38ac07a807b01ad03d601c8257147600e402e82c1029a02144608a21016a1dcc50b80f522d92b2e63a8c49179e035c03d8c9b148f109467d413d835604f251dc3cd189d1c6e07182f505d23e6465381ab0e3609ac50dc2f705d2059c6478c5917ca05348c3471b81c63e640d581a91c560174712806f04021c6c6368c5919aa384461f471b840232046188c61188e0f8c45580df00864b22140c4250981038e65a8caf191e0f1c86782f305d20f4c02a8e2b01ae031403d80e30e362c7414080b5147604f41e382e9058a0bdc1608167143615a42498839204a48e412792a7045928ee16182c11596291c1aa8acc9437286c0f581e31529286e51d81e714351c6e1e3868f0d060b0c1608e3d016a1c6a71ec2c3058e05fc6ae8c6e9c6302d453b4cafa19e0f9c0508caf0502024445d4caf85e60ba41e98b1d8d1e1a0c16182c10e371c6c58e4b6f97de095c6574a5785860b0457080b514ad025e16182c1161a2da45b78b67016a18dc1aa80969c5f1614962413d897e04f2716c5851a3938960508e249c5702841f380552069389e25f920698bf08040218c5e9c4b01246e24e1f8402384602191a89c1f0bcc17b82c3058e05fc8c992f895030b0c16381b3036a06f46338a81198d222e16282c1111537f66fe8bd3084a32e26fec4271f5d37ee26e8df58aea141a6e2c2c5058e0fa48534dc387d20b14163804b214d2a660378c9e9503148c0c3409795320d5c54040918122025c81a4dc1803a36fe13e92969b6706347264dafa37e36a67af915c9b2b002c8f94d938aea143a5fbc0e706822fda6bcc6bf0d2d35be2d98d6580b212fc21b84009abf06347254d5b88c6430267dc065112a469c2604cf58ac6137c2b34cf3898a1432674c035010e417c8ce4ce78a2a1332672c5b3086e181a66ec4370c01336e3ba8837109236f2429c1b7227a145c42943fb88c610dc1fd4cd78eca328a655c52303a20602652c0e717ed328e1998c72993f0f9c0279034991715c42494c83928e084c4a940ff8086066416580fe98e7080496b4c5f8596086a62ecc5f18ba0c12429c7a910a6150a638c4430a85315e369850898a704ac7e44a61876a0d2a414cf71226d0d7636686d10cfa1a1c414434386ba0d0c58a435d94ba0614530887906ba29c20bcd1e7015505d697a81f6801b05d40bc800d088609ca61dc05f098130b68c9818496330cb41364761845243bc3b041078592041a571cae304262c6210bc46b23ad020610b8007010203fa615d2b51bcd2cce2ba8b32984f1abc38b45398a72354a601cc3918761a5a5f5c46f1be92f862b88f3c97bf15c46ac4bc580ea12ca5d2c6d10d9a181256cc12b225d28964208df2916f065c70947dd85821f7244ec0791ab506560ca833323ca00340ba4863826a059a420c707181920ae6388c73060920a62dd86028fcf01d420d479980be42ca3b0c37103091d5e21891088e1311c40ea460d916e02aa2e9c0ab0f0a1df43b28f67233117068f084908a5f1b1c364864a89930b5c6d7448b984a33620fdc00d03fe412a0ebc5232635053e0b18c0e828f108c838401d803a051c5cd414b8af21aa42cb8fc510c5051e0a3814b029e3a449598e9322e63a3c6448c850866120c03784190b7a01fc414414f829610cc241806f083216f48b9807f028e007402092b3029e02ac3c2901b03ae052c241843300de00740a3814f03f6058c0b2804101561e1444190252036106495985bd22e60fa4991848b0992182423c915d0c9a20ac84944c9808202ac3be8f650f0a40942e98c251c5e44f472c906d20460a249678f3289173cac14892cf1e5907ee02080ab0f0a406c219848300de106495985bd22e601fc60781d79082300c7668c9f194620a20a7c14b256600748b9814707c23ca47978479029e05140b18e2d032e40843be8783066214ba0a7c14725663cbc00e806f181e18320a5c147003a0104245814b1d02053c0558e9308ea10f43c2901b110645748b085851cd2099c264414f8296051c00e806f0916322c643814f268a3d3402080ab0f0a058c702843d1916321c05381b303f63a3c44e8e3d264e075a0fdcc8b190e339c0ebcc031cd1053e0a58147003a01bc6078e69237e052c0a3848b00de303c73485910fcd052e00e848b028e010405587850ec200740538041028e122c05587850efa1e0c0a7814b03f6075c0b18145087a0cc480d806f07c2013413385c10b0a457471781971e6615bc1e781fc8b8314ac42d814501561e043cb878511061df40538bf10b7a1c243ab8e2f0c123ddc2e04757832e454a384c0a30c1e175c7a58207184d183e1f68209006117065f885bd0a56216c3358f331e1a181c3048cd70c9613bc29b853b15b1075e0b1902500de3d341448bed259e14ac7b2875703ad07ee3cc801c83af4b3c0eb414b829e0074020848b01561e0c19887852036051c0d985c1028a07ec0a58beb029e14ac00e8147091617040a5885b008202ac3c18331036605140fd81630f0a406c3be83e10b2216342c3882b1d9a3aec64f8ca31c22182466b860f032e189c289888903ea) (ReplayFast.packedGroup 6 0x173c3024695884e484c8d6902c87a7017c90642c7895e301a113c0a3058a0b1c1f4925e825b118c0964195886e437a096c5ab21950206004808081c7118c8d740958fae0ac2044c089012a0f4c00e80e319921a4c06c40e3812a0f4c00e82c50582038c11386931932013409687852036099c5fa412d87a6089c0718095003a1a4c64c932308b231ec09680ad23d6062497c8c6681c7022406c8695025a46fc3bf88350efa3d943c287652036083c04a83d3003a022417982e905860b04037869318f649046638487019e06cc0e88c6705062bdc0ca870301c632c234ac12d237e1e143b287948d27028c54c4469906a20cc3bf8f67203d0f4e04480d4812b02541e98468812b02543bf88350f0a40941e98c8f259e3424237869288d30a4468043d38cd21a5464780950efe20d434984690c2e0f4c8434695991e02543bf88350d2611ac66a4693892615c4682449b947a3d3204ac09502590f4e0448c1d191e0a2468292cf0fc61dfc04ac095015a46fc0c48ca704f22b2a15bc4630b5618ea0b6d19b0559025665a8089012a09fc17982e907a6089c0b680d4844f022406c416d991e0f1c16282c3058201349918979131a0d5c4da863722ed0256044816d181202240b680d501b2028c16282c700de327c65880950096370c0188227196502566478c4b032e025416282c7014601bc6e28031193e32cc6588227884210f44a640958582013c0268cb1192e436465b915f087a32cc2109111012a2b8a0b6c089191e0bcc17483d3058a0b0c16082c7078e2c547ff894b01b203540378031009606c2096c0891839038e1ed838e812f09e42d69060812310845ec40898112389407180d1012205b463d40918112024404b8ca700920b14160827b0b5a08ba04bc0e3011202440688e25009204b404b8cd508d6089c6588c37078e0a3c5409266844f0b14160846b027a311461a92f3106a20e480490251eea48e42c28d7a825b326464d813d1865025e02482c5058209dc8014091811203440718089025a025c712809102db3204618813d88d622ac7b3883325e5024617a82f30546038c044812d012e011c1008e2501420ba409e83d3044e0a3c0b680b5161a25141e3809119661084587416d85e60ba41e982f705860b0470781d902da0f1c5b48b6706aa29da0b6c2c3196631940da90b1158a05b4521422785e60ba409680e30112025c09e83d31c4a1a4c34786830d2a300c61a8421078e089c05a82c31c1e3574617422781422cac4a58090827b0bd417982a30112389405082f7144209f40ec8c3f051e251455b8091036a2c3c2108c68812f389417a82f305ee31ec65c80d1186e0a8c1478a811ede1e448128097144209f40ec8ab6812f31ec17982e905820f4c65883c7055a2d9c1098096825b022471280e31982080415b83e1008e007409e8c9517863384622806b084222ac147878b0f1a3d9c3ec88190022208c41990ad07e60fd424d8ce32532185430986a9105a04b45fe413d97b21cb4210828f187103d62138bd881930f3c776408981c6028417982e90586035c04480b3016a032407a8bcb179a2f4c00e827d07a623045e840f581c603d406b8089016a028405980c9044e0ba417a826b05e6095c09e827d07a61c6c6328c61078e295a38dc0e301ea035c04480b5014202cc064822704ae0ba417a826b05e60f4c65a82c305820ccc52b8a5506b62bc2113c2f305d20b0c63a8c9918c6007413e83d31182325a064c2c3058e05fc97c80c508b240d2044c0d701ea028416282c70e36287c01880c70192031465380e301ea089c23380a1058a0b1c50f803100ba01ec40e920f1bfa0ba417a826b04ae02243b987710f8e2b7455a80a1058a0b1c1139297143e00c417482f501ea09ac1618adf124a017423382f305ee08048d282910eb616140b890bf1056069450d481d9bfa0ba417a826b179e2f4c5eb8201103a3e2c56e8585052242fc5f7481d979e0804235881d0cd24bcc5b7919710692076100846b008e0b0440e83f504262c6a40ec81d102e1d944108f7d08222fbc2de92be943f0ba417a80f504d6038c16083e91bfa287c5e78927129a320c2f58954943f287c493471b85e60ba416182c100a202c456583d314761c6c58a8c7695970bcc17482c305820f6c1c64a3b85e60ba416182c107a62c545e8471b81ea1c6c50fc257194d1c6e07a82f705d2059c17a826b05e60ba450f8a5103da0f6c570422785d20bd407a826b01c6028416282f7058e007463d8c9917a6095c01c8927079a32e403d803100a2059c626814d143d03d607180a1058a0b04029871b044e40d406b80c5147608bc2d680f494770bcc17483d305860b1c13d80b5003a05fc63d8cb118ce23061e38d5c844f1c6c0718023044e09ec22c82f305d20f4c05a80d725f2007463d8c671962063c1e388ee844f038c0508053058a0b1c01883e91bfa0b0411782270bda17cc4e1471b80a60b041628277045e16b409ec0e301eb035c00e8cc081c70b14160805501c603d413b85b3045d03d607180551c560bd417982f70e3603d403782a314420764460813d18ea31246198c63051e062c0da80b51485230616082c70356023c08e413d81c638ac07a806f1442389438d827d027a230417a82f305d20bdc62e8ce1188a387c6374a218352383a460ce2b00de389402e88c11872)) (q (ReplayFast.packedGroup 6 0x29941f88efa8caf0c8491583d906f20dec1b4837d0cae1ad428084ef05c20f6c87783af076205fc2b08b4714ce397474b818b1c65195e19081670126293c915835d1d763a1c1ec837906f6180c3038aa10cae0de41bd836906fa0d347de860315420f6c1d787051b0a35a470b818b0dae44ac6ba470587b60ebc7de8603154202e46638e170daf2c8c36b8b3716822d3c6e183f11df11b5e34e87050dae1b6c18c8b030e7e2bba32bcfbd01260f6c2ba866b075e2a0432b80d51d0a112c05c47059132217c34e870516862c845a2873f10b11c1644b88030d3a1c1459c8b2716c60fc48e98e1b031639e2382c89910be225c4018b3f0e7e1c141ed8b29075e0cec7484b3f90b23d6c3728b2896472d5459f8b2316a62ba45ab8e2b8d4a1ba418c873f22410d7675d8e8707b20de41bd836906fa0c84715835d2456293c7474ec99c36065c73c4e8f8c062a847de8e17014e3a3c41f8e789d1f029c0cb883f1c350d761ec832105ae0d74258c0991fc10d7675d811508020f6416b810b01de38ac743837906f60c84258835d05b6029c1bd83690582036406a883f0146357c94a8ea1075e3a3a41fc01d01a912c65378a6314d22994528869d07e20c6436d8899107e12c2762c8990db53b0e374833b23fe2162760c16b1c9538ae1ec8ec10642059c2778501014e0de41bd836906fa38ac1d783b1252a15845a38e6714cd3b0635a86cd07b20de41bd836906fa0c8428084ef02c60b84026809921de32cc55287dd075e05fc2b081910656299e5338a7114e61d0479c4ebb87b20c8404d816705ae13b427f841f1fbe2f261bc83bf05922a941ed83af0ac22d1c6a98ed104ae2f2415a4ea1994a2b34875445f88be11640184e9195861cfc5604e8f87da0b043ee8071041600c212ec25d19653a1e1ec837b06f23a1c7478049252d3a3e1ec837d06f23a1c971832107b60ebc1d68e8981aa023c0674e87864239b41ec4e85a00e15d26afcd5f1cf139b606c89db02cd399e74b8db7031a3972729c44908b6190a71ec183027538be213930e9c570c841ed433b87460cea42cc359252115ce42c85729c4b114492b4e1f91364a1a395c8b50e55385e5388a6514e6297c52d8a6f14a21a9439f83a9112e4a22708c8b500d137f67e58dc5863208d412d4dc3957e14d45b04d379dca34dc2128edc9b5339e42b68ef69abb119c31d4b1385222c4a684c01d01ad341604c86029a033b7c73c818f1c953386004909899ab15b463b4cc98ad631da663c4470896158a660c681041932de1d781dc996b0eb412387dc9967081c1154caf8d9a1b443014ca78a7a48ba64fc0452351326e2d6860699333b7c3838efa985b190498c91ba960b0ebc5244aa58d9e0ec43ee4aa1875a1b4412487dc949329240ec4a4fa026059a525c73f16092926616817e86570cac5248aa10a7a2aaa524c5350a662a92195ca4b149214c4527423f822a4ada11dc23f04750bfe195922b01320bfa1d4c6ed116a0a441d44c9781422f3264ac65d054931162108c44991f09ec1154c879ed24462640c03b1fe6414263bc4712572124a007c7d91fd60a44007917898eb06f4571421f843e248211dc23b006131be1aa80f720b531b637b873498d3028c2448f8e98cf2d2c2304c659b5202b2631c3830e312f2601c87e30fca1f1c3ba8bc898c300e404240c381863d841364c5d9d520ccc720457f8afe083262cc67f0d1616ea627c1351897154c0ee49db8356276a624c2f905d609aa396c0390e590d1629191b31ae6074c54c8344988f45fc8d68216988b01ac61b4c3f84fa02d48968120979b01545a58465090a2f325e1c065178530e622e87ac979b0f9c8c09140969711345e649f585423d324f3c5270a4a4202250c4a3094206124edc46704fa49f2490c31f24f1245610f912c922324444fa89db0a7a2452488c91113ce14cc4904b4795762d1c55e853d16a12aee5a58abb0a622b0a5a5c5330a6a2d2a61bd299235a446261ac03904ae3dfa619c04f085e01d404f489d832e385a3d3c1b70f4d06ee12f889c81bb06ec06e4c3187c643d2617c47d1e8916d607385b49117016c4454c298112321a60ec62123413026052914497ff11e4921444597fe1112087c057021d300e00b91528f8b2ddc93a8bc08e5b22ac3e2872c97fb013c2d98267080208a4946903a97ef16cc8094bf5837a3fd23d3d13d0ada062c0a687a697df010421087bc97cb10bc03a82670b6640ec80c923d088e42925ebc3c110552f4e0a28c0e97a310ec45d4bcf80aa04b2396c72d04ae107c8c491a4979b187c8a04bcb88e24ae42484bc388d610948d84b6f84f618fa5b4d15d20163d625b3cfdd05452c762e79083163719847ee8b0895c711f48be4ae1985208aa56ec65d218d05b6147816d114d2b362938bf695970a6c15945d3851e174a562c01d01a52ade2428662953306a492a4a8180de4b9a53bc1b522fd295e094923b24511fc616687f104b5290e3648579236d28f602b82d7045d28ee30c858294433e1c8d68494943f0134893809e8aa315442a584608277129c09d80ec9437022465e4925a37a4b02460c3b107561c02415c07b09061062396c2570e5902c62d680b09047028c2448e531e992076909883503aa1f643cac0051ef90b16213900f242d02c616282c104f6441c058822e8e5b017c8b7471b8862) (ReplayFast.packedGroup 6 0x21ec3f48f67053630bc7c380c10566498c1cf8d950a76019c37588b88aef15e443488570b3512c61e482b289470224676449f90e23e4c5fd43b98fae0aba1d4cf752016229a112d19b259d08763ec90ac841700743498cbc830700e409fc2570f9d045612b847124b5024e236856b09263fc42a04079851e285c45540698ab20ef409f87390d1a1372009c815002610b4855844d0c3e0ff41ff849f2101018e1d3812910cd005619083d906f60de404986bf002a01a403c8167022a046416b80d707b6042c17c83af0762408c06c80b900c6331c34884dd0a0a107c5e4413b8aaa2c22047c6630e6d01e6034801501261afc1ec837906f60da419082c104160b5c112809b011e01e405080b90892112c1ed821d075e0ee40c1813b0a090d760208ff907ed01e6190810b06ba0f6410582d701261afc1bd836905820f6c1d7807907520ee625183b901d90d7619083d904160b5c1ae80930d7e0de41bd808f0962132c472821c89970fac1f384c289630da416b86bf06f60b0425180ed07b60ee617e83af0306130c29385a686bb0c841ec820b05ae024c1128069002a0de41bd836906ba028405c809b011e112422583db0a0a08741d78e3c86bb0c841ec820b00d20054049837906f6042c04d850507b60ebc472835c875301a400a809b0a0a024c7ce835d811e035474490231502114426e84a70439082e049832102c63ec20e3c701101901a6190809300d20884258416987ce112432085ba80f305fc2504069802a0f641bc837b06d20df419080690216296c5288a5f14e229bc1ed83b114e61cfc1d4807882170eb41ed406989ea00541ec837906d20df41a6832100d22bb45af8b43164e1a7c1ed8fbd075e2d8c56086ed06b901a600a83d906f2082c034810b09d22d22085c01507b20de41908369164a1ba47de834d1fc62d8455f833b100e211c653406984160f641bc8369064201a456f810b1f7a2ca2085c3d9069a1cfc37281c680d3082c35283d906f20da41a683210dd2042c7de8aef0e7e05a47ad88a9100622d4034410b8dd21a941ec834d02160d7619d8807113608fe18c86da82170f641bc834d0642042c7158fe31585071e0e38f5a841713d400a83d906f20da45728b4116420c64374823f168a1cfc105423f89ea0f641b4837916420aec00a8b410d8a0d341908aa509d23f8c1198b3d15720e8c19d812f1109082e27a83d906d20de4590801516821a6c42c81c79c3e22ba0b4cadf1d862ad2085c3211f7901e644b928680d3474c03481690a5632da00ac5010029018e4ed8f990b75005616083d906fa0de404986bf0d9a17a40e3811902160b5c27784cb06f60da41908015075e2c143ee80a300f2033411f820b1d4232dc03186970a423ef42ae432b9d0636cc6d242439abe367200ac3d906f60de40498503038e045416b811902c613bc1958369252a042c00a8243088e112c2af844d06ba17a42ed8663212a2d1a1aece671aa63b444ed8f991e6a3be41ae862908463c3a121c37b06fa1afc2f486cd06f20b0405c8c2d07fa176c2dd8c590afa090c733856107622adc39b42438a563d3c5a3401586560b041ec837d06f2024c35f86cd0bd2071c08c810b05ae13bc26581150a060c841d682430142029422780150772399c61683fd1222316439c432b85820f641be80930d7e071c08c837b0a060da41954243875a32d412144cb87ce0fb42248c2d0b750e6600e8efa865713bc07785e90d9a2a6c54f8aa7155e2a3455186a505761ba43658497244220f45798889251e15dc5268ea1196e176c2958aad0812132a0e3c0930bd20f641bc837b06d20d341908fb1044a14042778fbd0cee02e4223844b089a15741ed85db07320ebc1d68661038e2ab41958a7d0dae2ac20e3c1c716b22d3455d8b5d0daf192479b41c796d62ddc5638b7502d6079c0e3467786420f64049850109de0dec33b8fbd1f620f6c1d785b30ac2195c1958ef88cef024c1908fb10b5a20fa32bcec91b3912860c88d751ad2062c6c2425d8df23e220e3c12f0a66071c3dc87b7108e20142668677067508ee026825c812708ec08c91cb09560f641bc8321028a48ac271816709ea024c6598aa509421b5c32b8c5b0fba0ebc2b08b471c651b5e5528c210fba0ebc2b08b471b6d195e55282c90cae324c3ee83af0ac22d1c74b4657807a065c963810889430f641bc823b023248ac8e5832102ce024c11581ff19662a9482390ef013613d427186c11d0e0dec1b48f9901720344261844708962c1425084170ace195c36b8e351d32397c7888c9f1bdd1b5e36b8e9d1d2e3a346648dce8daf2d1c7198f0f1bda327c72e4657968e3be21aed21b01ad08ee32b816304763a1c684423b8dae3aec32b811508020f6416b810b06ba0de41bd83211b3a02e422481631a7e3acc7ce825715d208ec13546d79d76195c08a840107b20b5c1ae8e8706f20dec1b483bf0dae02e42258ca50e0a39e47598ef702c634fc01c80d704ae0ad41e690251dde20e403d90c524823be2382c145003a293c7698e991e46397c6f78047036a1c140b18d548e0b11c43824a4f828a16447358ec71c8a376423881b502c634d401d8705884e1e6236bcdb91b3a16446c7465786420f640b3809306f60de4743835d149e195c6dc8ebb0dae02e422583691c6a3a640c58e5f1fc6060a36bca6314d2))) (q (q (ReplayFast.packedGroup 6 0x2a9c1fc8d7e8743197432a82bb202a00b400d83e7023a062c47d88f5117e23a452988eb02560e84532418b894209f400e8e1b1cf2062c7254573876219c41ec836b06fe3dec1ed82ef064a077c06281eb0e7215642a985570a563de4194834d0c6640544c388db11fe27c44f180f70ae518ce06283b107b61b3c2adc0b70c660364994832505da128c7cd45098d56084c3f843f9831635c20f5c65b0ca61be4397867503b9077e1d883db06523dec1ec837f0ce212e439b811707f2156433f802d003614220acc55b02b20ec41ed8f79064a0c1c1778f7b07b20e041bf836b069a19c40ef86f90dee07ac0f081dd018a033433ac1851742005c01580b70c6603641418877013d07ae1d8815907b6156c1838f7b07b20dfc1b5834d0ce21cbc1fc88cd12ee2aec47641df8e721cdc2ab85530ab2077c51588cd202a02dc3198fd31f8d077e29581df14fe2dfc5be81ef025607aa0efc6a1157219542958a9115162a1c52a8a850e96210c0ef840904262a0c2f58a888ab70ec40ac83db06523dec1ec837f06d60d343388b81146e2a3c07b855b0e7214ac2a9855917262e3c2b9c1ef0f41156e1ec834d076205641ed8307065219c41b58b8107022e643538f7b146e0dfc54780f7059e1fac099899f064a2bec7bc82ed05de1a2c37c86f715ca2e5c1fc86470e5e405444781e103ba02dc5ca80c5030a03642f58017013d0fe637b86f907620f6c7bc84b90ab62b7a0acc3d907020dfc1b5834d076219c40ac83f9200a2e044cf8ad1151e2e644ce82b9061a03dc93f87eb0ae61a2c37c86f70cea2db42a88b9715ca0bb47de46758cba12e43358633228e0a9a2b9cadd0e6e2db432a8b970aa31b2433a43f987b20dac1d88f7b02b2401451b41eb86362b045c18b7f0d361d2c2b986d882b30ec47bd81eb0e6e195456e873907b20e041bf836b069a19c41ed8307064a154433c8f9d0daa0fe40ac890a8cf31b143b58af1159229fc5c18b6516fe04a434d8235074e23943a5867923051dae36282b915762a445458a45150e29d4529874b00c6225c90046758472018a2a8c6550c8e28ac4668a191472232c5148a35144608d41fc8a3111ca1d2c33a92011ad617121fcc6530aa202dc24d80d483d70f641b583b10ce207ac187831b145507ae37b86f90d160f641c0837f06d60d341d8867103d60f6c7ce82ed064a2b9436a876b144628ac35088cd0df21b6c7e38899041e084c7d98a330c6a18bc62c8a2f0cd60fe480a476b82b22aec564415983c604a45608af117061a6c3b5815502b203e40418b7b09e22de236aca7f14322a2c5228a55046e1a8415c86c50db63f1c44b821300c62a2453a862f249907ae37183d907020dfc1b5834d076219c41ed83251586239450c8a4503d61b52472c8e5143a079c56348e583de2392561c3d906d60dfc5438acf1462078c56148e591ca2b4c5c1812915831a847dc46d58dc61b541ec838106fe0dac1a683b10ce22b045618ac714fe2a4450c8a550d421d2c09486d903be228412b909a958f2b1c5158a390d421d2c8904ac782522b1c5c188e58e962392561c3d906fe0dac1d8867116fe2a1c51880f702522b0a529c2370472294a284c11d09961422572c655239a175c1f4847f15bf1184319866a958f03dc561d1d51f9a0552560cac915a2291450e8ad306c22aea55fc35515771a8455cc0f71fd24752338c31d06f20f522dbc4630b6e18fa330c46307f9141e30b86690cc109c628785070dbe09c22e9c135196d1676816829b08fa4592146c3c9051909be14785d30c160014000826f1ec2229a2ccc5990ce2167255bc0472349022e369808a956b07fc6bd4ab388e205e2558cbbd177e1d345d14aafa3ce46fa556c6692381002e7b386090ff6002c7c34aab851e3e52554c6d30da21052553c1971f7d2a9617782eb03c118d607e82ce8c5718ac31a8460954706ac92a416f82de1fea550c45b089209f45378640953f29bc13e8e5287bb444c1ee4a9b94de09e47294a8d9832221a53ec501013d29c622d84590e0226dc406873f0d6a26ca2d3c27b225a3e5c2d389b294df1c3c388880c8eb331243ac4a698d760b7a533c2390c92221a532c80111464752531c3af03c1285e390907d0ca2110c2de853f098a1f9a40bc485102e30e450b4a5f80ea10d404f4a4f84ae49622aac42520f514a623884272389129625285550a512936374833a8acb16cc21b8564942f108440b881b1f2220dc2b482168bab17545598749155117563a38751155501f603e85d5083124469098c072581025604a8bfa90f720d43f4c7d917f5019e14d887110f6406c033884f0fd220e461782b30e9243f23cac7950155239618d869b224122e618a869f03d247247da8df8916b0ec458448139d1203621e8c1f110260f42457c69f092e203a093c3230d6a049c89648a98a42157244dc12b02b122161bd927290b302d40d841538106054a41ec6b524e120c635a832305c105060a092088fbb04441bd86b522ad1f5e095849701f6133c7db81568e0b1aac109921f04b50dde1bb918a8ddb31b47ed86408daf108c82e46918c1211f4418468d8e42214a33bc5d90bd620aa314c2910561169e39f89b6828f00d40a380aa8b372fec3b287911eb115f634d8dc50e7e1f544519288828f417c0a340c18c621cfc4da406788de1824438884f0a5e) (ReplayFast.packedGroup 6 0x1544192891107b528a622d84490bee17c431f491185fa0bcc38545518aa224f4458c631124d1c2e53783d88aa306ac1f683e9128224f4334870b127e1cfc3a58943126e0ec439b81170df6241449682bb1f7a0bb41838327063a175c461892b1276475444b8551054a24a2385c93d1282188422d84490bbe17a4194893b0c8624e42bc86a30b2a2184458870b12220f52385c34d06d624b4374870a944724f419289b0943b1d343a789f09433236c3a688ce933b0eec7fd491192760f9c0118451075a0ec41d789291286389406786490ce1242e4a087431285023e11e808e91f71b3c377880c91cb116c2289285064a042c33348e3938a271c39f89c8919b0a4433848cb85ca2582464c8c1128122d645a8a06918324bc3a6893e916b28143a689ae913b26944e2874d138d21de5078a0b0e8e26c2426c93d04262612421d0271ded208e22d8459065223041eb4809941a282c3a689b0900b0f9c4028d3e8fe71fcc4f7480587ce0fa477b84251ddd1fce506874b14151fb6507874714151ede4bf874913151ece507874314191e8604188dc8ed71b04261476788ee09ba36ac46b20ed1aae192810a835706ac36a86ab221e1dfc41a92f11e4d1cbe03588a68ceb116433a43dd91f6102447a42418482175a0d5cdbd03563c9a10fc0b5131a23bc17d8355043e25e21b0c459005a23bc1b083dd136914a636082e2852f45544d341c392960d3c4a341ab9d3a1aac1f48f15038614a4335864708421d9c776846b25e620cc4108f671072409400e8449005e006c3b5872f0f6602e40d5837b052e161411788ab0f411ece05982b3051238942de91ed1be51dae0e185290cd6191c21087671dda007406b876b0f6624c4133809911a207a40f98c470f431e846fb47b388d64bcc4198f67084200741558f6f129a37dc13b87a197b2376a3b5c529003a10f406b4767869a0f1c1ec872f934a17ac2fc85e10bea26b449789af136635b444745298386112400d872f1dda0f641e386d508d64bcc41a87d90a52441c05c88ef0c6226d476b835918e619a479f45298e5e0f6477683c70a511cbe04483e913b6341c54f85851e2a0a5e235842125aa011471c41c381120a5c0e187671a0e2a820e1c72f1baa0f9c73f83e91d1611ac14b92f301a220dc69787751f02070c738472f87ce39fc1f48e8b08d61cbc22d845125e620cc7b387ad1eb23a9a14bc3e7052e1dac73f8ea5003a2f2c6e7476b852e270c3b3876b003a035c04d88d90f421e8e224801b005a02e447e81e303da246c4d8836b05de2c123b5c767052e11241f383e91dea3c142358491106e1dd43d092550ed63ae46f280d1186a35023d0c0b512a91dae1f483e71dea112492a80791d711d9e77683d9078e26c2397c3e707d23a2c2108e7e8a5302d44a5429787d21aac2108f148387116c22485ad16dd05461298259007614a41f983f500d611c444a8767124a470c41988370d92223c14b8f6710421dd40a8886f038641ca382c02f003616b464746d98d52094c410883512211b561f48f148d570f9c77f42fb91de26341ac89b485df0bbc17d467980f2363a33ac02d03020dcc0c340bd88e601ac0de80bd06ef447472842d186ee0b440cd81991ad119c61478de28cdf321c8104653885a42aa2b0c1e323910dde98a8d8485cb25cc3a6897085a30b4444e8d9885a34c546be41e78aa615d20a9c30d0d56084c16887050fe60b947d48152826f1a7c36d4135865204d40858b70826b2cec09a8a3f065219bc57f8317176617a42ef8baf17620f641ed926906d60de41d78a9d171a2e1c56b82bb18de15443f541358a022eb41bb8b870fba005454e8135026e2b5c2b08ba90a66079c74b437786ee19bc57f830b0ca60ca427d83d709de2e9c1a68ba90d5a0b3c7e287f286ef19bc57f830b0a022eb41d683af07562dc456b8b8d046a13ec2778377174e2ea494786cb109919be2fb8bb28ca713ec329465b87060f62329cba701fa2a741ec837f16750dde094812f147e13bc5d4417d82fa0ed41bb4633870e087a0e2c16b038a1ee43db8fef100a0b3c337833a8ae710e481d455ba41602b20cfc19f24ed05b6235806b02d9155e03c8d548a9729ec2048a788a1b1b2c173884b09a10976041850883bf1e8c0aa419f90121ecc0cf41a1861a49fa0acc8090f660684553819e827703f407c88c8816705641d883d90d9e128c1ed82ed064a077c050827d016602dc335865d0ca604ec286854b116904ee1ec81df04fa0ec4338837f0702056413b80b3016e19ac32d86530cba195405083db06523dec36784a30276107c2f585570a2222d437c8523087a035c0679023003a007c010805d023a160c12e86c30ab610dc70d8e791dee33ec777455b894612f477d8d131a3634ec69e8d310086037c1f1846b213d155e329865d07620f6c19282ed0d9e128c286d01510460e860118f9b01ad04ee33586530cba02841d883db064a3dec1d0813b202a208c011809f01ad0e861d883db06523dec28641eb91c623ac10988f883bf0ec41ed82ed02b2036406a81df09720a9454041df8cba126a0acc3d906fe0dac1d883db05de3de40ef81591492298c0168557202a02dc06a415983be197432a83b107b63de41948325060e0bbc0ac8f7b07b20dfc1b586710d9e03140f587390aae15640eb8bb90ae6156c1d043f98fda)) (q (ReplayFast.packedGroup 6 0x9e41a68111016218840d583e90d9a17bc25186310c5e17d42ef89b5135a26944d782370af21e84351859512f221741b7838514e204cc401898d11de47bc5268409121a01a44d447a187ce0fa418586a704263abc75884250fe117be08889b08b4f04444a542238222088c4a542af805e006c85e4223855e088c13f45998746218409787f8844704442d382af016218841078223135a166443287d50f4225842f789b31b8a19c603f80d88bdf116c2f784490b4e088c31d85df0ce11e862d3822308b617bc224863b0cb219c608885a7044626b4058820f0c42166442e8133135e47bc42b889910ca1f542f789b50d46116c224863b0ce21e8411f89b28f4317d44d284250812476c4d4831724d519c61f38ef68cb30fb41f486591e9517be08889348b4f02c4127812704fe0abe08889b1022202c40d582af0b4e25e2157c62f135a18c413d83e704260abc75445a7822218c44da827b035644b42d385ef0cd205b22f7c98d08b20f9c016890d030e02d417d88ef02d6391a2a8c9a50aa217bc40445e58aa220242f789c28aa317ac2f4889c871f1e844e341118bca0efc058824f03560fb41f3801b07d6008c15583c9079e39cc2a88671105216b42d48e651f4e095c6918111101228342f7874f013e14044f741118b5216b400d80230bd618bc04f838f07260c8408882e090530f9c63d845b089218ec54f8a9b0cd235fc73288291cf919c61e783e718f60f2473987b30ce219a45188e7d0bd22a7c54d8d7f1cca20a641491be8fdb1edc50a874913e51ede3a7874313ed1a1650e8a110ea227ca338c7470ce2256a2f2c1ab07ce0d842a88a6f079e31ea2a8c3cf18fd0d860d5816f87ce15441e481aa824f00bc00d85ad045902c60d583e708a202c41b0816f0fda1b34357812710f213cc27084f7143629bc40686850dde1edc45485e5146a24da2f2c3e708a217dc2f2850713263b847738721141d21e60938879126617dc4e941278d9a00bc1608a6f225a16b449081270c6224f2490c915145121e636689210d5e0f9c51585f70bf6179443c8999101a1bbc50789c314061d2420489ef09ce27824ccc3c9196121e61f3887892430f9c1f48cb914de24824c9c34d069e24844c789990812264a515c6cd003600b44958a35126e1404461812301f60f245154a358e9224f48e7894294570f9c70a8c4d14dd1fb60b78361016206ac1f683e90fda28ac8e7865f077617f48c6852b14160c543a889ef1eda153448d89e1025e3f2427889d294571fb40b78361016218840d583ed07d228ac33486311e9628d44ab4a378176072251ac3150e8e2804504869d0af248642ca4a2b88b6112431f867114151fb60b78361035618b43f6836107ce0fac36786ef14363fb20b7c16f1456252a519c31b25b528ae0b78361126b18c44d848b1881226a21b0c0b102de18840d588b114560d8440486690bda17e42f1889d116a24d44d980c1135a26d40b692750d4615e43a5890d0a5616544d5885d0a9a2bcc4d48409025e134249ac1ab11620d8451589350ce228c65098743142124d605888b1035605bc1b088090cd22672490c3e707d20f2476e48b1816205bc31081ab07da0fa449789411192242c3a7865f127a24dc49d86690bea17a408b9275126224e4482852b0a9a1a8c2bc89350b2a1024097885d15e61342058c16f03560f9c0118451016224bc49488b11282242c3a7893d126e19a408b8910916302c449e80b11161244606788cc8d0b1bd461340c1936626dc06089b08ce31d343a38a150c62283a058c16f035602c433889610d0a0d84465468583561a144ba86cf094629ba342c74712de17dc4b84671816205bc0d5845b07ce114433889110d0a1b342fb8a6f0cca0a44665468587ce1a144d889b7094619a42f18a6f135e1924666491187ce1b3c43cca1b14dd1a163428747141618c44ab4685941e18c44ad42a9877a0aa2338c16f03560f9c011845114620d8446680cf02da08bc50887510e8e27cc08b8a14845f06ac50e874d0e86045c509416d835626d44d9873f0e9626dc08b89aa816305bc0d583e707d202c4117816d145628c41b08809119617e4466889d01a234dc1e482ae86c3116c22485f70be218ea157c9b5016a0bec1b085a712f1087e1478de082db06ac0b783e70046114410f8f9710f20ed4067816d079226c44b089b70cd2178c3388649135d05b61f383e91dba39cc7728ddd079e05b210fc0b1124206ac0b7822f07ce087c1578e7307730f3c4a542af83860f244c6421f835618c410f89b103560f9c2a8421f8792087a117c45907ce008c228802d04fe28a4515894b12ae24843a8874712a2256c7cb8f6d1292061c06781c318ba37745558d968163099412f82670b5a06ac1f3802f0036008c22882af077209ec058822f10863f0c06b8685019e45342ba89508aa30f3c73943b984ce0362157c2670b5a116c22492ab01b105be1ec8551122228ac1df845907ce0f7c01683e904f20dfc1b5818507723abc72086ab14623adc148861108ea0abc4af88e902de1f82518c45b0892114433486630bba18ea1dcca310aa22444515836b04fa0c941df845b08b211241f383eb004611441ed810b05e60ec41d78701019e3fb431d8669077236845558de287732fec14883b8946315441928a2f85fa0f6a515c45b089219042f68e529223) (ReplayFast.packedGroup 6 0x1c564ec80fd1315188e35d86f506e21c52203c1ab02e207144d98407031202c41f383eb0e32188c35c84c3100a0aba311c0b10e3205c43118805870e255a311c9d50312006c0168987024a03f42d8c3e71c35101e0c483e7003600b41c286cf0dde128c40686b90d7604944ea898707bf03f470d43dd93de1d445054385870a27dc3a389f0870b1d443a48a1286e7283c3a489ee842b202446485ed13fe1d344fe421193d61d444fe41738e8a26da0b8c3dd10c207140b889b501621c641c5894a82e30f9c0d580b10b623acc64c81c502e21b0c4d6817310f224ba0b9c5f7136105c61f381ab016216c4759885719321c0c0e283df07d226cc404873f1df626dc40285e30bf217b44d789a5135a1024203840b0c4626a44a58069070a0dcc33a890d12f226347258215042205c40b9909c900b07140d589b30e9626ac39f89b70e0620244608879135a15442ec8805135d21e6109894b070a25e2402c41f038a02c41f383eb07d216f42048603135231647f245b1835602c442b83e719321c0c0e283ed005e006c1f583e910f226cc40486c50e7e1a6c3a589b71356201457088c10aa216c42ec83191f4e26bc4c68237081226a403484e9121a295c46748058bf2099c40289a490f306ac05883e710f23264454c02f003617a42fb8ae090f307144d84865870a252a430c1ab07ce0f3c73c485787ce0fa477748298812139c4ef47a392ae249c3a3895b12aa473c82946c387da0f9c36147a18bd22832361c6b10b75169e1f683e70b7617c497443dd838a02c40d588ef0b4e23fc1ee874f0e92240448186678d5e3e921eec5a711fe0f9c1f488f709fa139c47888fd0bbe0f7477745a7838a23bc05881ab062a1d343a88747120223dc4818fa51eda1ae447088f30aea14ac2a68d6711e915f65058a0f0e7e28321d1c74514150e8635984ca86f713cc08f42a387ce0fe20e2c1c5077e11641f3801b005a0f64151926906f20dac0c2837b07b60c9c47e8a23023a0fe413b801b005a04741f388d9130a03dc7068e0104ae1e8c0688d1286f7116c1f3802308a20eb41d883af0cca033c466896e854725540e2c0b103561164224801b08a20e8c2be83d9038a02e41c1836d06f6169c17882ed05d60c941d082a50546197406880cb0fe215d42b384e50f410e8605884a30356116c00d802308a21b0c1d0866b0aea3e6c06785530cce17843d0c80511c51b0e0d583e710510e86251801b0741169e25181ab08b61164228810b1f7a0f6c3f8870105fa0ebc406866b0aea449467a86c2838b15f41ec83a3094602c40d5845b08b2006c011845124d20de41b5838104ee02cc3f887010cd6071408583db0cce449417e83af0bc6178440689f50d86035c27a809e838b0e04059802d06d611640c28379069a116c00d802308a20bb41758307064a0c9c08e81c50cce44942f088e3013e169c06081ea838b0a8c05d80cb0f42215c39f89a1123e262446e8901074a04a407b81e30389215e0168459030a23fc3eac99f123a165446d47a1805a11640c289a31206237c491859582d6078c71f457d87460f9c0d58459003600b41ec857d02160c9c18e859524d20dac1c08185023a0fe448088ff0e7e02cc48145958afa042c18e832701620e8c1ec81ab12ae16544ac873f249a256a2cac3e7003600b42ca457d8046114406a80cf075e0f6c17882ed064a15f22cac38311ce047432b457d8946006c0118f9b01b10e8e194810b0bbe02c47de8e250cd50dbe2a98f72855f006c016811d09ea0492060c44907ce0fa41fc818b24aa3acc6f08eef00f23bea058c36f0cd215f4153857d0faa0abc2ca836f0cd2030405881ab07ce23344ae897312e20ae418586a10e7e1d2c4ba896907621cdc25c854d022e1bec4b3890912be04bc1d183db0d8a0fb41f482ed0bae25b411b876e8afb1e84157836f018202c412784490036008c2be836b07560db472980b90bd60f6c193809f01b115f61b78669018215f42f7c3ad2082042a2bec02d08b21e8406082af08b611241b784a30cd216543ea81ab0162215c2f7864306fe061413e824f07ce006c0118451019e0ebc08b8f7b01b2047403f83f903d6240447f88e90afa240a2f7c45b08b20fac01184510bde0f6c17882ed1fda0a943808117019d215e1f387f1016620a642189508fe31fc441489f70e7e27ca414c7450e9628523f8ca1114261d044f847d58f420abc25180c106f20c7472985ef07b51e861ec80c08bdf116c22c83eb05fa0ec41d587011fd9169e1f383e91d5e3ac42128d30855f0dbc06080b1049e0f9c318862d055e48b46418eb28b3320e48128d808b2b128c06086cd0e161b3425185950dbe20322cac36f018217a422d84490c861164411836b01661c021b7c45b08920dbc31d85a901820fac2ca85ef0b32169c7f645998b320f622f7c0c105e60f6a2d3c45b07ce114417e830123f23334152829112dd166622d84490c820dac22c8fbd0e01165622d84490c8203041f3801b08a200b417882e9064e0c7440683d906fe09f45d0811d07f223f21b7c9550182088e1c083d882231ae426140c1822226c40588111044626cc18c86c50356169c06086210c6218bc33489b5135a05b43a5869b121a26ac1b7865915ba49d44d786fb0a9a08dc2bc898d1352165415d859886df0f9c011845112222582111c2230b4e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x274c49e88d91406139c7d383110d9208dc4f0899b092e04ac15d839b05ce212c26784090bc90556014809b035602c40aa81df09e6068c0f687b309fa17a40f241ed8162116c22884e706de045c1a086e309fa07b42ed85e90cc507b632381ed138624c44dc89bf1376263c32a86a5092e0aec117ca43138107b60f683f112d60aac49c41ed92ca0aac49941a389fa17dc0d189c283cb272450083f113b1077e0d5874f03bd0556014809b03561d3c0aa81df854625a42fb82ab126d05560148155013625bc27989d303be27ec2f882ab1279077e05883f1039313f44e141558052026c0118451019e17dc27e8154833f17a4279816f92a60fc44a741558036008c53e80d6825324641f8890e823327042f18930813706ac3a683bf0046114447f8809080e046404d899f0df62b740678407076e1bec7cb834b0352035204dc11903560efc3a68129143206ac0b783bf080e20241f683e902aa197c1dd895701620a9c7fd80b5003a0364317809b0c050556228815482df101c1df880908a219740aac957016a204a094c2bb077e06ac3a68685080e05bc08c891d073a2024189812902aa1e740cf86550cba22d411c88ca833f08cc0d583ed07d2175c45a8239046e232c4ce88c882df06ac40483ed07d21b2436588b513c619542eb854d05f21cea0aac1ab0e9a046448e812903d20e7420383bf10121ee40aa865d24ea0a9c2958a3682ab0efc01184511196033c1478dce823306ac20381e70d0900a60d5874f0e9a0efc00d802d03120d7c0b780ef02aa2024342840710f2046408e88db023e0b6c18981ed133e0aec1cd819f123a0ef411784df0aa6473432e89e3116a2ee4014419f825229340ef8806823306240d5874f02aa1a142038879077e2024077835f0e9a0d8448e81e5033e0e7408c84e3130e0dec4f182b9061249fc4cf86cb025e1fac37d8f7310ce1ed456e852b03920a4c465419f83ca03bc1af8189003600b409282db133e0e6c0b5819e82ab055427d85010a060b944de415581de06240d583ed00360fac0169105023e13cc27b84e10fda0a8c46a845713ba3e9c2ef831303da24dc365812b132a27b411b815505760e6c0134029919604ac11c802886f703bc1af8189003600b44c3811d061249fc3f58803149a24741b0c3bd189d0d061de8f5686430fa47108449003636fc92a8e35003a384c03c8dc685cb02c40d582a3139a17a40e2c3f113d5068e05885f10bee05c64fd83f113a505be0b781ab079e381a0b7c18908b61124228816f058205c436686b5107a08544068ba1094105c60c481ab0e9a0efc0588685080e21e40b889d501f228640d186bf13fa0fc427f889c83470c840c4844922ae0b8492a84a082e30f9c1f5876a82df06ac3a7816f074204ec280897f01fa27320b7c74d077e1a144c380f701fa286427a89d4827704ec4be80f711a502c60d583e7038a05c40b7836103460d04058837305ca386c279871485cb06ac058837b02e20d040d1874313120e1417288dc870b05bc0d5836101620714280837286f705c40b78341034607141f389791c3603dc07e88cf09f6269a1b9c7ed136e26d43a089aa81830dcc4d840b182de1abc1a081a302e206240e280b108b6112422887190e262e8437a80c107190d060d1816f02e2062400d802d0709068e0b781710312071405881ab08b211241f3801b005a068c31181850e320e1c05c83f9100a0d044a5874912a10d0600d802d0a020dea0d1c1a303560d841c8816f0f6617dc48585df0bea0f9c00d802307d228544e38a070e9227cc28084e7013e0e3c7cf89e483470f9c0d583610722116c22c816f0d9a0b0435a880d0e0205c41af87b71dbe0d040d1439182de1b3416086b5101a0d840b88189038a02c40d5845b08920f9c22889b7136a1d044d581a31df62e843838ede86c305bc0b88189038a11641f683e707d600b41f4886106c21ad47d38185131a215c72589b102d617d42ef890d134a26bc03488b086c305bc0b88189003600b41b08385a50604921b0c1c506c221844bc89b502de05c40c480b103560fb41f383eb19320e447d386b307be269a1b0c16f0162199a172c0f70b610a8e506874f13dd085641892551079068e0b781710312112400d802d0a0213cc08f8831107a49541514173870a2c2a0b7c171031207140d5817302de26cc4da873f0e9626dc4d588791ea605c40c481c502de06ac0b989b513661d2c4d5873f136e21e40d181e71219068e4c683e71d8105be05881ab038a05cc4048685080e19ac0b781a30e6615d20d1c1ab02e6101c0b881890d0a21e41b084491ea6071440480b10cd619741728655116a191c053834d072249541c9867f05ca08e41e782ab042a2324443831f10d20b843d880ef03450e4e0e281ab101202c4335865d07ce008c22887390aa6033c10f436182e206240d581730d0a101c43c8f53072605cc0b88189038a0e441b0439382e206240d581730d0a101c43c81c501620a8c16d836107260b5c14142db87da0fac7a882db1f4d21e622c802d030a0dbc0c0440794621d343a38a1482e7101c0b980b1038a06ac38c8387100a1d1c4a5480585821aec47d838712b505ce40281710312006c01681250d72071405881ab0e260abc377838502e626aa402c171031202c422c844907ce006c01687190cae02e41ba81850181) (ReplayFast.packedGroup 6 0x21948084117835620242f688c90392009c4d983190d8a0f9c0418a5704b62434107816d0cd2316204dc02703de26c405885e90bea026c08b89ac83df009c4d885f5134a107c01388ef0162006c01185e9052617dc4d688cf125e027c1f88083134e13cc4d581ef1a51045e08b89a6852717a44d680b109f6269c1f885031349054e4bc89b10bd226b405888cf02a6269c1f885f51349054e2f489ad07ce0fac35984f7098617dc4d280ef125e020c0a94159805a11640c38027121a263437488ef05f605620b5c3b10fed03f601381ab0e3e0a4c3f8857d01fa1cfc4d982f903561cfc0b583d906d6255a0b5c1ab0e7e261c37286c708b2008c228802d133e0e941ec836106fe23fc0c28369127e0c942f188e502160f6c5028971075e192448e80cf02d60a3c6e5436985de0d5c35382b906160dbc4b8823506d20f6c1d7891d067605ac4038e3f1fde1e740f18635025e236c4ea84e313c50da615c82eb064e236c07b927f0fd6018c1b4886686df0c2c1ab82b9075a19640858a05064e08dc46d80f724fe1fac401886706760da6095891d13c6153c0ee436183561cfc4ab42f98526009c0d580fd0e7e26cc7ea831d06a606ac39f899f08b200b447f818507b60bbc1d78015123a236c0f182f886a70c741d5836907ad0be6372835902b30cec0b5815881fb06ac149871f004e26d407e831d0fe20be422c84510aea13947f1856685f30be44eb8027136a03f418e81ab05261c7c25180b111c60fc44ff834b8d7e0c4617283da85f31c7c2518027136a03f436092cd05cb116c22c82fd0756071a16dc3af19e903f61498a11004e26d40d5871f0afa262418780fd064a178c50385ed13fe4b6c44b813314ce042c4b940fd92820a4c4c48027136a03f44a089ff04262844350830f25b622647d982e481fb03f44eb829314222624350830f057206ac38f857d0fe217642f58a0711c608dc36384f509be1b6c46e89e5112e04ac204813310ce1c8c2e440fd93120b6c07e894085b706ac149871f0afa02c42f685f913fe0fc447142a385f20bb41ed40fd85262844350823f11323ecc1878027136a256407e82a3059d03f601389b501fa49a448042938e3e06ac14982db06220d2c16fc4f305820b7a1a5c1ab05b60c4427989d30162261427384fd0a0227844e188d902e20c342f885db127a280c191c08308121f5a188ca0d0e8227ba16dc5f50bd20b6c4ff871f0162116400d802308a20fa44e383f113ae0c442ef85f709f613844f98a071282027c1c789e50aba14c42048d4685b717a425182930e3e06ac3a082db13d613cc16f85010bd2260427e89bf09e6273c00d8023005a0fa446b812301f6177c2fb89f9013e24e404188291a290b6e2fa81ab0e821c7c36384590036008c22883e905b60c2418889cd09f6138446a85f713ba15742ef8937013e04ac4f68083062e102411b91ef17aa351c437872510010c4625182930e3e13cc16f850109e625f4188821306450c4627984e7139617a418883238bee24ca188c8d3005e006c01183e9049e020c116809f1a6610242ef89d0861326f427989b885b706ac3a084a305260ca438f80b109560fc44de85df0bee270449882df12f60b6c27389ba85b7084c18580b107e21a8c372849705b61db4172c2a305990b7e366845b08b2006c01685010d6a203438083ab06d2474408f883c85b715e4363886f0cf6299c15c82bb12c625ec4c7836922050a8e1a683d885271c7c01380b103560dcc27989b1134e05562f484fd135a045e1f889a4804f02c40d583bf004e1c7c3a18373080e1ecc27e84f30bd2271c014c9d707e227fa013c029142a06ac01383bf14220c540aa89ff0d3a045c60c81de822f00a450a81ab004e1a141df8a11062a05544ff8293113a13944f2869d0d8a045c8b3891f13420e7415d812f0ede06ac40481c90bf22322149ca11016206ac1f889d725b6225c451813315e6077c08b891f22ce268414984df13c90a4e362812f247607ce0d583ed07d208cc2eb88b50472102446584d10a5649d20efc8090c8e197432a88cb116a068e11c888682ab077c0d583bf004e00a450a88090bb222d43428a11062a05540d188c9039222741dd865d15ba1cec08b86fb0a56153448f89a113ca0e7415d8409025e14320efc1ab077e009c0d188c90556232a0e4c809046e08d445a86591195068e0d585ed1011055601381ab077e17ac404402780521e8401480b1035627fc01381550545009e01489ff0162009c4f9815589fa271c1f884f313ad009e0148a150bbe281c4ff80b107da0fac2fb85f51282271c1f889d709f61acc46e8fa703e6268411b86c907360aec27d88dd0626020c27089e50256009c44d409b8d660722014c1ab07da0fa43a78029013605540d188f70fda0a8c32f8add0bd227b433f86fb13d617dc4ca893706a60c4411b85f5137a0b9427d88d5010614244bf81c98646046c16f88a905c1068e0aa8029013602c427981a3039213f432c81e509ce0eec32e8add022e1cec37186fb0a5614042fb81df02520e7416d893313a2234c4e5829313210b6e1f8893913f2235c4ef899705270c4411b81ed8256102415d850c83bf24c44dc89bf11a226ec4c789c1062208dc352812b0d96125c15d839b243907260d180b102e207220d1c1ab077e0fb41f585f10d62176c28085e90f66)) (q (ReplayFast.packedGroup 6 0x35e20ecc3ed07d209020e4c31b062626ca013c02700c626d207ec06301fa28520e3c53313d1071622e901683771ac42d341a3807648920d0c6ad0c6905ee1868df882db119c955416b87163f3a0acc5b3096901460288db082ab0a7c0dd407d890201f2031c70300c5054e1a68342818b03149a640f18f9203c2040c0010101038615f80e0826b10ec5fe40f988de322a07bc03902f5026e1f18cac80c7026c0d580f900c6255c3a589508137026c0d580f900c61fc405987f281070614250406380c613fc04d80fd01ee020c46f895b07b206cc934836b0cea240c2ca89a28107020c04d80b301f2255c04d808302a63ef418e9285060e1a6c04d83d9069a018c04185e10bd61b6c7298953112e226433581331f66191c09a893b034624a209acc83111e0b344c140f7813603dc09a887924d2079c483413580c6020c07c809b01fa284c49183af07b20f6c1a68325063a250c4c585eb1f8e084c500411b83a215d207bc09b01fa02c400d802d01ee248c1d782ef07b20f6c0ec801d02360c746df8903023a128208dc09b07b60bc41ec84a308b6116422483eb24d20db43808fed0c8503de04d80f707620bbc9348c4b120d03de04d808302d63ef41ec831d01660e52041c0830235018e03180f7023703e450540f780c6020e04d80fd141e0ec41ec83db069a0c9c18e88d9130a47544aa889906fe3ecc47e80f70341018e07c809b01fa02c42518063064a4a142f1810b07b6284c5048975075e0eac17286c50d3608e449189a30bda0794360898b061e295c0aa406381f2026c04181350bb2046c49f893b0d361b141f383eb1f7a0f640a98307064e0c741a68929118624ac11c82b90db6225c44c80631f6624140d08df9068203bc499867f0985046e7ec811b0166255a08dc01b0046027c22881590512046c06b415986321a6c7de83d9063a0d340a9895d118e1b6c44c89451f660dfc0d080f711d1054e7de82ed0762325209ac08301f2026c07e8a1312861a6c18c81351316054c4ba810b07b20c9c1a688df0db622644ad8fb306fe068407b890282a703f404180f91286284c34d809b016208d40a9832707b60c6436283af0756248c4d184e913d208fc097923b1145054e00d8023013e256c3178d08826b128c04d831d0695020e25180f9013603f405881ab026a284c0f28a0111c6250c0a9810b12ea020c4c586c10621020e109808302ab13d446f40839466020c6fe41539402284c4a18327063a237c4c58a330106084c44f86030fa619646e28974826b006c011809b1f7a0c9c04f80b10166394c68440f981f213f409a41379906249a09ac0f909e6026c07e80b1026e0b7c09a81e513b2262c2f885db09ce14044a18a0913d2237c1858322826f401404d411b83ce033a07cc09b065203f407c8fbd141d045e0e289cc81f3026c07e81ab08b2006c228802d01f2045c164900513ee04d428184f711be13ac4ec812301f61574703856f1c65045e04d8329022e17d408d40f981360ca420f80f91f7a046e2f484a30d9a026c07e80b108b611640f2898b0d660d4c0e341179f7a026a07cc41f01360ca42f480fd016203e427d8fbd03c903e604d832901fa045c07c8fbd11bd045e20f85e909461b3405883ed0cfe1acc0f282711e9d03e604d8329021617a425186cd01fa17dc40685df10460d3408b80f91f7a280208bcfbd128503e618680830a1208d411b896c813703f401380b107da0fac4db809b12f203e44d885e90bbe0a4c4d689af119e0c3408b83f1134e1acc7d385f7131a24bc1ab823704b9045e01380f90356045c4d589b10526233c04d8979003600b44d284f7134e048c07d81530ae238a208bc0f9004e26c427989a702aa02c207cc1ab004e26cc3a589ab0aea009c0d589b30e9626ac04d8979061e1a9c15c80fd136e14ac2a68553135224340978117131a0d5c07c88cf023622740ac887d026d056601389b3061e21147d98df9026f13c44d3411b804e26cc15c830f022e263408d884b1142475208dc027136604bc36281ab101203f44db84d1081226bc52b865503e5045e097802713661b140d5880901fa26dc1f683eb0df63e9c8b38add0c8e195446588b5074e08e43fc82e710d6212c443887d135a1af44d340f9804e03f44db81ab13661d2c4d5854d1352154c486812f0a56026c4bc830f09ea3f244d3409b81fa009c4db86cf03560fb41f582c1013626cc34d874b1356045c47780f9101a3e9c371898d05f6046c4d481370a56154c4868159067604bc0f18807119e211c27a887d134d04de013809b136606ac3a585751355046e1f583ed01fa009c4db80f91f4e026c4d9869b03561d2c4d5811711de0fa403484e9121a05640f188ce81f3009c04d89b30d3606ac3a589ab022e23bc07e89b7016219fc36086bf0682269c4d6890d07e222742728575135214ac27f812f225e03e44674117804e26cc0d580fd136e046c4d38117113a13944d4816d0cfe1afc1a089ad121a04bc27f88cf063604dc7e488970a5604cc0ef873482db26cc44e84e513521b1440482c10d9e0fb41f5880d1f4e1b8c4c682bb0aa217e42f089ad119222d42bc8319115e3b1208bc0270236045c4d3411b87ce0fac08d876a822f009c4d981ab10120b0407e89b70d9e02c41f683eb07e226b435f85ed101a3e9c464898d047e227c3e98117119e) (ReplayFast.packedGroup 6 0x9061f3801b07d600b427d824085470a4c04c41c981320724149c0fd04bb401401341c981320724684823f85821b34537912d12421c1406c41d98526045c3a481e48393072441f809903b208fc41e892100463e8a11fc0990d9a0b0422d844914de085632185e90c81076604c86cd0582085453781d8842b008c41e89151f45072600d84490172026401181c9013e245431981d986f2009a0e4c4490132058c10a416990e63b92099c1a91b7d04a600e8449107e035c92a827704ce04ca04cc09902520fb41f3802308a206ac07e86b702d221dc17d81c90d560c941ed83d905fa0ebc53780cf01ae099c2dd41c9825206ac0b4887705f602640d5887701fa2e941ec86b707da0f9c017801b07020df45378fac82d3026409480fd0d6e1124316825d0bda1c640ab9255107d055e0b5813387124ba2089c90311fe1d1c47740998252055c089812902ae06ac43b816907ce076435c83eb0986046404c84f509be0a8c09986030cb2035c00e863120a904ce43b80ef07d2178c099842726a9055e04c832303b104be00d80d901ae37041ec410b847e283a04cc2a302d20764094811902160bc417e83db0da2180c04c86d300fe1ae41f383eb098606ac0778132821704a4097810b022705cc0d5410b825e07640b486b907da0fac25186970dea04a422c844900361144016815709c6044c193855d030a174c085881306320f620abc16903b21ae41f583e70986076400d8023013e099c916802d0cb60472097c07f054605a40ec86b9023204a422c83e707d6008c22884c309be13d407788931f4604bc2f181ab02660f6c16d857482670bfc1728a1311b6278c50281c9025610242bc81570f3e04cc57985c30e421342172c69d062a1d1c36d89e905ca237a17fc9b31352233c095831b1fae28ca097c02303b205a41f386b907d6130c449812908b61144097866502160bce43b81aa854705a40ec812913fa0a8c0d542e78da2341404542e5914204ac7d481568547280435c845907ce0fac01184510e8e1d144d689eb064615d426188931fc633d20e3c2a313ee071c49142a38546245c2988912854714d429e89dc82d304a407e81ab02d2077c251812903ca0c4408c83ed07d21d1c14b82a3064619ac2eb83d90c0609a45178a6e83b304a407e4169825203f408c81df025207941888449003605a414b83d907060e0405c8669107d05a63a381aa825f181c0ec85fc825305a4094812f004e3ef401383250c0d08468348606825f05a409486cf08b611241f383eb0dde08bc09782110d722c5c38b82e7098508460b4812903bf05c408c412f84221b3c377822f0252077c0978984845f0fb41f582e483bf05a418889b303de0ec4117412f82d204a408c812f03de05c20b7c4a1065104be18786a10d060bcc1748129023206ac1ed812e82d304a436781690dde0c240ef82e905e605bc4c2830f05fe26c41ea8f7b07060d3446c8abb11f90bfe0b4830903560f3c614412f85e61bbc1f383eb04b61ce47b6854d0a5624344d4812f0db63f2444b88a1134e2bcc7d484d1098613d421180ef02ae233a17dc2f3045d05be0948a0a82d304a40b782fb02d2009a132c0990ed105a60318a1107b2018c1d882c908b611241a682ef0c8209947a7834102d2247a132c3e718b24ba413283da82d30c3c22d83ed0a5615344f2812f1f8e3f2410789d70d7a05a2177c063076249a41b58f7b05de240443c89a111ba1654625891e85f704a415fc7f3035505be031898905f6009a094c129057e05ba17dc31d1f790afe251830901660686031895882df04a403180b312b204a405984a3023207bc0b741298946046415f8027239e23ec0f783091eda1a640948311052e0c540d089cf12ca253c318866b0c8e19544e882391519068608c8343062a1aec34c83f105f61b6c7e388b91132083c1858fb303420b3c19480ef02d60bfc09b43438d760d2c1f8897d06b60d0c4a7434b85f60d6c4a9834382d60ca647983f111f10afe25182bf0612009a15fc2110232128c4d683f1057e269a108c4a3023206ac34288fb03de1adc10883f1139a1d444ea43098d6e23ea15fc1ef004d07ce25181f28233128c184811906520afc0f9c1f3004d0afe08c8309134a26f415f89c4865326944de89c90e9206aa184c30907b20e044a64313817220fa08cc11913850c2603189c6845f0ba41ed4119823208bc4e281ab00c6271c189894d0c6219ac301865513921d1c11189a4845f24c42b485e909ce0c244df89bb0d52125c03189c7045e18c44a6422f80c6271c36684a307da0fac35786970dea263c15d86e30bd226fc33586470bbe08ba191c44900360f6406c838306330e0405c4119823217dc4e241198bc6128c03189c7062626fc08c89a5064a0f6447283db0cd60bf453741198d3a018c4e381ab049e046418a87470db6272444b91cf0266258c11c88870c8e2534318866a8627128c22486b70c5a09740d588fb13921d1c4d28c63107e49541ec431193aa27141f889fc861723441f888d685f71adc35d898085f30e1c7e742e79fce0aba172c2c10d761a5a16fc6cd18ad0b363778c26857f1d440d542b9873e0e6c4d1425d87da0f9c31685ba84b70f744d84241823a130a11fc3a313dd07ce35788fa8227044c35c84ca83df1ae447d41e78846353a0f1caf310f9077e1f683eb0582))) (q (q (ReplayFast.packedGroup 6 0xf42011c01b004600b401481a0805b00bc00d802d057d00be8028022805b008c059806300362562014c2ef07b1008e07e801b8052023c011801b005e06aa00dc65b0226008c04780290892006c01681ab0216030436686af04460bec40684f70a0602e408f82c111f9044e01485f50052008c04781ab02e610f4097409982a20f32041d01b15ed00be06085f502e5008e011802909fa00bc1c384f109fe023c00d802d0356020c534811f02d6088c43b40838356008c01484fd005e023c22d845105da0bac18e88770c62178400e8ff70cd500be014808f00460264017802d09fe006c278811f0f4a0bca017c02d09fe006c278811f0f4a112405c86bb08b200bc27e85eb0356044c2fc822b05c60dc40414099811e06ac01484fd0046116422884e50aea159c4428877087a17e40be4023805213fc0478459003611440168023022e13f427884e5024604a40d585750ace02641c18877094617e42f58157026e32a45378d08813306bc0e880d6804700a427f808f02e2008c08c86f509e223cc47588ef117e1ab404c817b1f66226427e88ff0226480208cc029005a006c08e84f10276008c37a8171011e04640d584fd02de067c1e78e0482330f9c014802d00360474278813b00461bd4371811b02e215a404783e909fa06ac0b78127033e04641e78dff1c060e340c58c471b9d067e4d98979131a233c34f830f06aa1fd40bd4127824e26cc4bc898d119e1a7c1aa833b250205ea093c119145a049c3a3898b1172237a093c987133e1ab416792810675008e251802302e2023c014819f0356044c43b811709fe13c415785f90bd604ec0938631158a0c847e74127871a049a0b7c9d913aa1d1c4d34127805e006c1168127026e382a011c1ab011e0b0c0cf817110ee046c01484590892006c2288a61037602e401183b3068e05bc53790490ae9008e161819f0046114406780d3013a1e8c4a541bba1ca18c40dd411b88b200b40c2811b06ea444a0ddc66b0bc2389208dc449003602e422c802d0302046c06a419f8d9a1abc406417184460bec0b783d914de0bc4517416f8892006c18941278386252208cc09911d60d444bb409986b60d3c476408f805210f4684802908b6112404c85e7013a17cc2fc85fb0c7e0464093808f09fe05c2047c6cf03561bbc406869908b61144117801b005a048c094808f05d60c1c1928737231a096c331855310f2439447e87d50db622847d489d311b226142b0891a811f023c13d80d8811f116c228826b1892023a093c24f07d20ba417a8089199e2f74135827b028e305208cc029013217e422d84490be618fc04e841f095607bc8fe82e905ea022460a827b04d502660148119087a00a427c81ef01120fa466786cf0dde08bc093809907da0fac35c8fa717ba05bc27b90e104ae04dc60a892d1256230c49f80b5061a2afc0f541198052116422881190a0613b427f81710cd23f6c154855e82e306ac7ec825a82df0c2431b808917ba095c49341198d9e1bbc117801b005a048c08c83090c6e022462a894f128e03ec462411982321b3c377822f026e18c442689fa82530e2c42c4119805a1b3c377822f0036048c093871f0052107c381809914de06ac08b8ec71c260fa40228ead1d7a34d41e4846b00ca12442e083cd107220cc41b825910a220843ba87530eaa478c043856b18a5045e21e802881330224650402981320a4c0b7865b013207cc0948099005206ac00d8023023217dc04f8099035604a408c85f70bbe045a08cc2410131045e094816f02e2046404c86010376067c08b41bb813205bc0b883e90232116422884f309c215740ec81c702fb035c0659054825305bc0b880290356026408c801b004617c42f485db013e04a40dd80c109e605f20ddc6af037623ea0bec6e103560304273817c825306ac3668129037629ba0bec45908a206ac06085750ace05f429586af0d9a006c01687170e321a3c11f8123035e07340e983050466252c15c893d1336278450188d9062e07b20b8c09907160f640e481710c6e1c620e4c38b035613cc85c86ef1f9e03020b8c16b03bd00a604c811909f600a40e482930c6e18c40b841c9839200a404c816f08b6112432d821483b3076421084271a8d07660f38f088393026427d81ab02de009c3578501037623ec08b85e9018106ee1dc8c28805305bc0ec81e5005209740e44029813213ec03186cd02320fb41f582fb0fba1a5c0dd86af005109760f9809883cb02d441f41d981321a3c33f81c911f609720e4c0990a0213ec0d5816f01fa045c2f4812907b2030208bc0fd035604640f281170e92196c14b416f89460b6c0d5809905461abc0e486cd023211641f6801b07d6008c016869711f61bd40c282e5025205bc17e85f71a12027c27d850103b104a609486c285fb06ac04c816f0483030427981de82df026435781190892006c016838101720904092816e85cb0a8c38c82db81320a8c35781c90d9a04641f6802f00360fac1f482fd0d2e29bc16d82e50dea17dc3168631045a2c5409b8ee508423aaa17ec1ab08b2006c17d808918524be463583cf11de063c0c68ee51b7e3052172c1ab01320a8c35781c90d9a046422c83ed00360fac01683e90d2e23ec53786f5030a0b6c060850109e6047447e81690276108471042db8d9a1c2a160c45b089211442508ba105a1) (ReplayFast.packedGroup 6 0x20647b383f50b0a357485f870304fa1cbc6e3816b1bbd08fe33480d1008e10840778163047e092c10b8569049a205c97a424d82c6119c21e83f507e6161425590bf187e143a125c42100d630dc023846b106a20cc40c8f6710420fd41f9925319c6164c897423f93b6011c2108ddf078e08fc41a92f0847f276c6ef86690c2e1efc40c83f507e616142558d5d00a21c0c19b8dc883df19a430b842101a237640358c371da212143d6883325e106ae0a781ab1b1e011c9518d0c8357020c0f7823f25e2011c33484670c2e108441a88370f7e20643ba83f51f02161468c90bf1aba09f4381816b035508fe69a8e130076053411a8bc283df07bc01d80471a6907be04181ef25e219a44ed80ef08ce185c210846b07c620d441c8833106e20648128f6710421dd41fa83f303563e042c285930b160f1c5f38be31aba22ac6878489046614443ff8615178e10342de85070cc60b3414490630bfd07be69a80d70cd2185c24481ef046b15c476b41ef80ca10842359217005a20e42de90250cc63b5c0abc289259d053e0a78157008e07ba08fc06f0966098421e889302c6012c0738123023e00c40d38cc105b9055e0a781ef08d6055c041814f03de36ec11f8e37048a340c67f8421042e20d441c883b0f7e206481287c307ea0fcc2c9858b095a092c11a8eea849720cc7b388350f5201246df80d1035237c4730806b0cd908d61e38199059648e472b8e5106c607f41b38255046a0e9c3749174847f10840688df100d630dc79b823f188e09162b88f3e847f06cc0da91b51cc107be6c78ed5031606ee0688dd882f740946c3414f829e020a0b5c3c703324cda0a7d2f1106a20dc3ec8775029e05ec4ed816b1f0207ba0bdd2f1106a1f640bd81bb03df2fec6ab41bba5e220dc3ba8f8083573e0469c417ba5e220e48128ed51b0e3ab20b5cd351c2605340d1414f9b1e3e04686408381063a0a059c4870112093c13482610562453414480b28237064c71f4083810608fa070d14f03c9020e0d5811b037607bc0b58d29087201bc027808901c2159413385b30b460554607814f1a3a13d427d844b089a33941738603097a3e6c32a89f5039e0ed40c88701015a1c0c041878481c306ac08d817b037607bc0b58d29011209042358e6b237e1e143be803f0f7a05e4070856b1d39038674b8e0719221d9480d803f0c420f8c141860b04022fb457b8d9104e61fec2c785890dce0a2419680e103ae1d6c74e8191035a102c3a08a6d14d619545394241887201bc0278489014642ec0b184bf1aca224c7d1844d04c217b42ee85f123f23f7428583050afe05020b5c1ab023605ac69441ef83de08fe0bd80d48037006c3154139803604e20a0c01b028108de00d83448467006c634422f80364452116c01b2069088e00d86f0842b006c604410f8036043a103c01b1f0507ce00d84608063006c018410d803610ec0278267013e16cc91e810d040e08242eb8bf083df046c0d581bb03de34a421c806f03e616cc1338565181e053c68e84f509f6138c223844b0c0616f474d860908d60f8c703803d233a0a543c28e97110642342ae41f39d3616e473541ef837606ac08d81ef00de07cc235843921be3a8c21c90df0b66099c6078565029e13ec7048603007a0a2a0f9d0d71d4616e473741ef88d634ac69685b91a42437c20f81d5007a356c68841ed849e098413482b120da42420f5d26505122a020f3c43921bd0796044914d0935078e13c863c83bf484c0ecc83503931dfc3ec8794838f070c06a4021804233420e1c06f029d06ee0bd8d84835705ec6c28bef1cf106867b190dc831710840becf59235a484a0bdc1a102f6062c7418e991796107c44085b302f9068609d80d721ae05ea0cfc049034a039c0b1932b154a43fa0c5c13b1b9d05f603c8e6a82f704ec7418e79027a373a0b9c01b13ce319a0b8c6ff069105be43f8c1282d7435c74c415797f61f7c9794151852218249098c1d106a40243ec8d25181904ee08d80d11a5104de235842507c6225449292d50b820f3441a8833106e15e42c6888f1fd620843ba886910da12648f181a3101e212c0958ce6825f109401a87bc825322544928835106640243ec88210c162bdc7ba8feb2462478c37386a30af2127208dce830236225441a877f20a2361208dce83024e3a0c08d8129025e225441a9009086e2fcc440412fa55239ba094c46b1d3239e400e88952572373a08dce83023604a46c28555032a39aa094c11b0c423a0c03284251cf236148878c810aaa1df43bf90450db247f208dc11b1d06049c3fe8e6a8237433c741811b024f00e4951411b82363a0a08ec46b084a4bc496a85c1124a20cc41b86a90af208dc41087750b2e301c98381a310ba04ac0f1411b8c4211ac2128e791d364bcc01d8925106a20e4419883725aa17042bc8c31110620843ba86a90c220a442cb93070346193c42e812b0a6e078a08cc46500aa10dc8a088810df2449208bc5cb0a0d025614882570129044e360831f05c1042e1c3927882131af41b241038c121672001c1090006040a07ed1ad18e9030683a80f881730c7c11092de81672b5406a40b1803609141258030811f109461a407380e60932031c42f243500be3f48772804f182403386248037006c0584023837a481200dc01b0046009a016c46b042e468c208402986be)) (q (ReplayFast.packedGroup 6 0x91410b4005808e023407480831b7636dc2b6811d0c4243f400e88351b3a016c2d9821d1a1a10ec037810d04ce48f404f8d6909560514002411d9b7208542b682171072220c308829120fa36f2074d2a901d21884041811d003a3be49208835107220cc441882104ba11ac1f1842523c60a447f5853720f1047600e8efc81d3054404180e9255211ac1f18399220e034469f8d530c221084979856d091a20e428b90251a3e361c0d48d3881d34aa41078399220e03a40f881a9023a109404884951dbe05ec41c41f183e24bd40488ef90f4e386a074c9db034a07c4074811d8ada047477c40e981223be40748ede83e33974725856d0121054610780831e6e15b40688d5701224aa477e410d814601bc086408d83ee18840238151014611ac0418dbb003a367402d85b304e6343421d8d1d00de099c91e809f08960434255814509c635a414880050fc620d443f81eb0566484c87e8c1303a2032c0f885bd035a152a002c08d0fb2084c00281fa84e71884130c01d1b3a16cc10eca471aca35a20fbc04702a2020c0448dbb1b7207dc10ac1951b3907de6dc85ad0a56083c23592f3106a20e43ec902511060474686804d04ce18441488c310c9e144438f8d871b3209e40fb822b0c361c3c38081ff04e907de133804d0b5a30842438279012e08ec22282d3229a134c2b3415182a2085423281f70c42007412e4151842a07dc2128465010608741a68621003a054477e421d88ca0874310801d148e386a10ec42508ca188400e8efd1dbe40a413b883520121f645f98a3d03fe084a10ac1f701064aa4310801d04ba1094310801d1dfa484c52388350fb208520fbc1f7010608742b892a91dfd087610e92a904bb034469f421d843a119c2328efa843b4aa40418065084a125441a88370fb21dd414082159dfa386c55190571dbe1dec72541f783ee119c00e41f781a2020c0fb85711ab214ac107811c83ef03441078083042e20d441c90251106024400e821503ee2a646ab8d871a7108563088d5683ef20643ec8421041e11ac1f18d1f0ffe355c5f38be30a3614643bd8c131a7216fc4ed8d19008a480c1fa86a9218507b61e792cf05122a040d981d107f207e2001c4ab000507ae24381ea81330264455411d807604741e6414b847221f47dd85c48287121c0f941278ae215b47a1409180ca1094235803b042e00b45e188351066053440c882124660fd40a5840e808f011c04881270cf2050a0d3c16301ce069c81b40eb891201bc044852303a2126c82480ea824f011c048846b1ac6049c686801d1b3a0874610843b011212240378083048208fc2498839107640943e181f703da40ec0a2815f02ca453c24d81b3180236f20fbc23f1ad235d4250843b00de30840448493106a20e441d87a9204a1f0c89e8db7016640ec0a2815f02ca07dc8a78214843b020c6dd821d1b1d07b603781ec843b2fec3b2883901f236f2093c1271b1d050e02380911b7103ae4fa829f1f36456c83484d901d6050a10ac1b315010266147821d0f15024604c80830122085412e84651a3a1614035846b0751097610a8079027a3aca12dc42108d62f84247421580d611ac453828f0f2240949678f3c8123024404c41bb879e4ab2048c083011208540dd809108ca34742c280a108d603446218201246e3dd42b688711bda3e4c5e68f7d1be1024610a8091049b03446f0421581a237ba0bec1a501ce16d410a4173857609ca04cc099010605cc0be8557084a4a6a0bec06b0142022469a8eb31952109461b8ed102fa2f3476a417d884a05f20b9c09901060934050846b010602240938be91a1e34fc6aa846500aa05cc92084911aa6107c5e683ff1aae161424f915c82e720d43d4805508ca0284041808910f6355c244825b1aa62fa421b912907fe34640b9913d1a3d096e6ab8be9192d093669a8eb308ca291c8948e1284270a448bc40c38c2a1ffa04cc0830842030c3238213003a108469a8dd900760262061c01d01861084109c24d00d630dc97888350426206495d8d54849b00740488dee8497005c8ca423f8ae236f2109c03b00ca10842358835106620dc40c88210eea48cc1fa91e3258613042c98ad8840f343c9528dc6823f3bac7ac8dde8193172c51d40c39daa062c6ec408f878e0322023c047023e020c04790d7018636720b5c48523f23e240f940c381a2012423390d71bc207bc0618e1b040e3b7c0cc816a840f119c334827d1b7e2ab477f8383079e2cba061cde108ce276c061816b1dbd07be2b88efe81873acc4ed8de108ce185c6808207033e087c77c832d040206f4061416b817a3be41178e4b14ee06d41bb408f81b2433c69f8eb3084a023c3ba883710923bfa08fc047023e435c0b58d9c835721ec249416ba1ae3bf475980d10b3637820a7c7e90f15047e0238083023e34346c7842519b6023a08fd0cf1d663bf404a8d3e808f020c0a781ab02d6011c6c740e180de10f4259889304c20382023c0d525e2011c21e8421106a20e44198819204a20bc1fa83f30b26162c08f81ef0cd22cd46de83cf173a0ad41bc8213170907be16881b11b320f1c549411f895601bc0518c211836307c21e846b07c603bc2598893023e09846ba80e1226a36dc3ff856d211e18545e340e1811201dc070416b83de034411f92f1008e119c3348617084211ac41a88330f7e) (ReplayFast.packedGroup 6 0x1408f8405023a020c77e841f04ce19a464d80971dbe066c77f8571011e0f6406a8267009a01bc04f8501152a070c0d8409784ce19a464d85a30b5a32bc0268279012e078c82390ef221a0b64387809f0d2e13bc27d84a8823b1014041802904ce00142358151023a3b7a0a8c0290b5a00140168ec90f0e386a08ec19b0ab503b65f7800481d70af40b940c38a2a030a02dc61b00b503861de89f481931dfc41a8c8b1dfd02ce6458d588137322c78140478e3e463a014c405008e11ac0148421261d00a60a880290b72054401480b3080a020c01f846b048a05e2014ceb302a202cc76a8029025e047469a40298c1204bc23583e3080a00a404184371a6a01bc04d8ed101c203bc85d8d65097e12cc0b180c9089617c4285850f0efe153c0f540e180de013c70988b7007a467463292eb0f0a1df43c0877f0b0a40948f98797247a40ac28884ab03d6446c0e88e44813715b491a81790b0a00f46b28e1280533764304846b00d63d6414d8b690f161e448d584690efe402404d9025092602b460686eb0566498c3a086a30051034e85b9306819341648f58ead1da2384c9238e448167034c0a880b30192047c2028de101d6020c7598cc51df246fc07087850f0640941988eff108607b2075c40501063acc8df877f106a4902064ceb30aaa34fa059c0d302a203b40448437023e101406490d7009e04748df87850f061dfc8128331106a020c6f78cfd048238d40cb92411e6a03ac0d680b28193034c0a880ed011210dc0bd85551aaa2fa40648d0e82f710dc7698ca91bb2032630b866907f6118c2d582b70146122406440ed8c4210dc08f846b080a05ec027818b007e46fc0bc87850f0615a48128331010602242b88df3091201bc12092f501d612840d680b306060c043438689205e03b4106845e816701bc04480b3013e05140b2815f229e126c0d981f5050629441558a5a831711ac2028083011237641208e13007a08d40bc417b825e11ac202817b007e05e45ef808282f704bc69a4151880a011a064c22307fe12f400c80c881a705ec069806b017611ac0a88eb3237e1df47b3821f017d05460a8818a831f15c4559418ba1ae11ac1378ed282f7034c08f8d9d1b1e435c03c8db882c341a41254151915a46fa09ec4bd07f5034e08f80bb01a504de235826e826b1f043c84129873237ba08fc0a7000b1014002411da1ae3b4a086c7630886492a04cc04307c601ac04c84430123064c06f820106661d7c3d5903c811b01ac0d0400d836a0ccc0c7800c80e31c5c022c4850089016e29081f280a3435c1428134805b09e49494005808e001401680d5008e0014016846b01060144133806f00b600746ce843b20760514038823f092501c66de883b0f8620e481292cf00e2300202dc46b0b5a435c6ce8421047e123c41d87c30cd2016c6cc83c700de0554046809105a22f4c0fe409190761f0c41c902518420224048849b051203a69678dbc8123039c0d9906d03f206240b0408d90761f0c4198d991aea39241998c2320d601c60d982890935016e1338279012e078c88682d706fa0e243b08dbd09420f3c54b4051808e001401680830112014431082611a19014624480a30b4630841078db90c2e19a40288d9d080643dc5cf82b680a3343411f8090805b020c016805125522f2c21081ef18ed014695480510842109412e8de080a300b4041805101120934323846b07c603446218c41187a4bc441a8833107640243ec881910421f0c3058feb15ee3dd402d85110dce1a8c2c38dc900e2371c90184ad101e20b440888690a3a201c918856d037e410c2089001181501c602980a1034a039c6b981610b6a0cb403891e503fe00c202dd2f11066208441a87d9201211ac1f1860b1fd62bdc7ba93050a32146c3518587101e21a442292310822103403684cc80a3191c23583e300a2330c65f81291a7d0146310801d188230f4687803b026d00b60418051255200b2022c5210c3e07ca016c7fd0c8e083c5f0806b1df6108461b8f351662311c0168835106606cc0da88191ece397c7b78523047246cc71a804524060b1c1fa405180a21ff46f74051a5521ff41cc4005808e020c002805b00a2358c6dd8dbd1eb246b407c405181064aa4028808d03163d647b3883301f23bfa046c13d1df901466f08df100a2099c21092131072409441a87d92012014c6c382131eea377c0ff8585182101462109213106e1dd44198821106a2064304846b07c6343c1038065007648cc8f1828124220fd4255812b028a1634028912f0f5e372202dc005008e016c04681951b710236023800500b636ec6b1818b1b39016e954808d0106016c79a8def188a3bea02dc08304f6441c06b85ad0312099c823805b01d2378477c806b0ada2f4c88f40e9831611ac1f18ded25e6184441c88330f5e40946e48d870352377a046c083011a3cec6f78efb22e2096a046c0830112035c02d808d0ae237cc0c58efe811b099c13d85ad0476014c050904721de183c2eb805b054e11ac0468de1043e01ac7ac8a210f22107c4418603013e304c28084ef08122dca046c27b0b5a08ec02980a104ce411c877860f0bae08a48838421042e20d441c8833103240947b380e9011a480c255843d181e445c301861d0d9a1b7c880816c81d3276c6c3811e811b062c6e3405b9be23bf44558f671066)))) (q (q (q (ReplayFast.packedGroup 6 0x68c82e841308e62b6203bc463056e100c11184ba80db00d4032800521c23bdc23180590b560ffc20f900c808f001400d804703863b1a023c005041e006c6768cf11d1a012c0378489014619a430b8047263e06347728e55159a039c01885810a0e3f7403b4047800a46fc3be882f0f0a1d94107801b009601bc24480a3014e19a430b806d01ce00c42c086630512011a036c20f000a012c0378489014633c467686690c2e395403682890cc6463c067858102720ef406e81dc80db46fc3be8f650f0a1d94107804b00de122405186690c2e42b4221806d0cc6033c2c081b320ca00c2036c00521ae3bdc02091bf0f0a1d9485684430efa08047b2820f009601bc24480a319e233b41f182a1053e01b43ad80db0062160410685070d1601de014873880db00146788ced000e05dc74681b71e4200a603784b300ee41a200dc669000a0234714801b1dee435c6a6806d1bd602147638029023a3b92042c47700ca00f41f18257114e3dac042878c80db001400d8ef70cd2185c15b84630466065476380a30912088c86b8d4d00ca038c7148cf119da0234053820104fe0e2c1ba871100da149404b81170d2d01b601e800507c6395455390d080370014046801b21f637aa00dc08d000a38a401e86210c8e0f8c00d8d4d00ca108c87080ab028e32048fe8ce90efa1e0412984ad095e05240798821180e1d7c89d857b05a9006e04680051c5200f46758cef19e233b41f1806f0036395455380df23be1e143be8781204a1d947b2879710363a3489e8f211e4e0f3c9a480991d8e037414482ad04a2433403680bc81bb01bc9a4843d091219a430b8663231e033c2e88553229a15648ad881e817b080406f90ad04da0ab43098615067209543ae80bd21b60fda05ec4ad095e203a04cc06f04ce01340aa8f9a8037023400280a719da33c47148e8d01e23b1c810878306621df441787850eca1f3421e8781032e01bc24480a3007a33ac67786690c2e188410080470512198c8c780cf013217441de81b303a241b42c2915b1e420584183835d18be086c06e93410466006c09884af01f618e4513885f0e19011e6768cf101e23b1c100843d00de12243348617215a09b42208443065a04bc7908161017a198c8c780cf0132174438f83bd0366011c2ed915b0a8e15a467940bd887a0a8414f915b019602f20b0cf211d1a33c4676844b0a4e14947f6910d0c7609fc1c0838b1e4e15d42b783cf152904be037852303a2075c0c3933513ea0a7c0974135a0d23e6a078c6690c2e16b4133804d02aa01bc21e8fa1013102f699a8161030d026624491f90936198c0e581cf0ba208c4108408d800a04d47148dad0ffa3b1c0468d4d01321cb477b4099800a1ff4763808d02de3532046c0050ffa3b1c23380a119da19a430b8049017a395406f80990b3e16a40788f21011a06240c98dbf1dc903c6022816a8133119c00280990c7d02f6024800508ce08bc0998e8d1e423b940cc833d0179026613e80991dc90216078808482df108c94d41378e2e42e43408270826b19a430b80051c5236b46f587fd1d8e433c0218ef701a235342118f8104ae1dcc3e3881921f2010c233863f04fa080443a8ee4808f12240d980cb008e150a097d069002e3e6a090c135114d047e1e782b30dfa07e2083c0a501ce00c2076cb670cc5032605285a503e502ce772808f207d025e1178739039e27d400f817e8053185c13c85b6800b00140978029019235bc2358005012e03b441a84050166020a076c77f233a3462064c097000a03b40978d3e812f00a404b811f038d03160c48163018a3b7c0b184c90485031621c84bf206e048480982210495025e0838005080a05ec09b80290192025c0838621000a047c23581750b7a16cc133843b195e222c0c88dc700de303c0af8165018a38dc0e4816e82eb16cc68e844d0896099c21d8caf247a222c0268cdd0c06363433584fb0dc212f46078a1f23ea1cc4823883d05f20cfc3804107823e041c0b9c0bb01a9041e23580050ab6107c06480290b6648f42558267015a1dfc41a84930f021e5c3c29025023e10140418c8b1c7200f40b9817500de48540838dc882eb16cc91e84ab009a40ac88d8e6282e7020c2d98d1d089e099c91e888b1be6099c657804d00de303c815815f02ca13ec60180c50c06183c05885d6826f025c09b8004819303b40b980c8818b453c062849a82e7047c32b40c982e61084002846b080a020c06480ac82e711ac2ad8004812f00a40c585b31aca05cc0028405012e05d4041418b82e603b477d40978342025a0b9c1730316025c01482670b5a00b40ce8421034200142028edf0336020a0d0c07f000a00a4107846b07c6184414880ad0f0a1df43bf902511061d943fd88350562498c1598c130c9e476487e91db0e9214b470887d0833b0014235881c831700a40f3818b000a10140bd800517de386a0c5c02903ce025c2028083000a062c810877f106a00f406092f11dfd062e70d86d5000905d60cb8e348153065c71b40978152025c0b98f3a8153025c0b980290b6635940148005023e101471a803d02f602a43c1833104ce10ec2d98caf0112013404180d502aa01bc7cd903b05d60a844fa814503ca06cc0ba4121897e058c090417b832e020a0b9c1e7005105462ea8a94823b067486a409781da3bec07680890052) (ReplayFast.packedGroup 6 0x36f47938f3908da00140cd8045010615b45578ebc808b035406c842f10563ce4793819b00ea06743bf91bf015a062c735818d008a39120cec83524823a720cdcf27000a036479c846d0336020c2b6924102f220d401e877f015a41641f780c51c41066e5f280d8832700146d241918ada36120c7c5850f9d062e8df919d1c2505ee76382cb1c5103261c680c88227472c089809e82ef0a0c5ad4175977a191436e91d517760c1c7d88b8882e3138c91e411d80be0ea203ec4b702b210b42e784810ca601f455484e10e3609ac1748e75002604720b5c591004d058603a84df09ea106c2ee8a5e82af20e444183c1163d04fe21b8e27255222047118ebf027b161401b813e82771e4c348412f8c32186c09e408f811e3c84097808f001a15d479b8571079e2e8c2f7813a82ab0a440e48e3a826300ec21392d4825f3a5c047c08f02aa15d400681310e4215bc1e7812e82ab3a34047c15702aa15ac2ba808f04fa2d320abc56b010605840ab816a82df31b439a86f903e505ae0b0872102aa15ac006857502d5043641c8833110620bc086416b88ce04bc5e087c507921bb414d827d1b9905860068e9a82ab00342ba80d502c249040aa88350e421dfc77e910f1b7505862b580831d36055e03890fc82ab15ac0aa408f87b2023c5d14155978204bc39d873d09721cd47ed83cb078a0ef45c886e315622b6c0db81e920020014520880709de13ec4238bb711222ed2038c48300f61c84236856b106601c45ff882f051216f481191f1083905260e4887e80e3120c03d856b08f21c8441c883317fe220c41785bd20fa10742218070828300146a2413b85222dda09cc0051ddd04de14881078c22041c5fd4131801a3c92097cbc109722e8a083d24f0c9d03ee3a38b2e81db135420a4023a5d62a9c71b400d8046041c334812f0912185c076800d01f647e4098806f01c20262098c0230ffa0362097c107091219a48c782a10c2e008c076800d01f647e43fe809901b104762298b1a80a32f440284117824e4c32077c01701dd0426369810880db11ac036410d88f2285a085c46d052902960528236820f008c3fe80d481f7022466740f381063a02078c60f22b103be253814109b903b63348617004616b424085cf256603b412f875681c703bc06e80e31e41011e2408075008e10cc03e92bc817b2ef405e8bbe81df00a479340e38ade3a3206ec5710ad63a5a064cb151dc902f639f8bc0816b2c0c5258b00812f073c4fa40478da64c2a014d2f51d39008e011800d012e3c1a011c023001a025c75e4023811200a405a827d008e008a055c7110d2d011e2338617014212140f9851f0cd247e402340238046003405e80ab1a8902f601480b504fa119c006803901563c3c78a846d0ad6038c85f8eef0b0a0b12055c0ab005102d604b8023001a351405a8097005200346f380bd1dde442c20f929a817b109c94d40b5801a025c0118d450052119c11980bd045e05c4006809700463b8c12b8e4d066619a478a83c9016a1d645c540bd817a433c01440bd801a025c0118d45012e00a409d800d1dc6095c1e38eef1e1e109c2b6904e816b2bac57c80b514b20d541a8835915ea2bf4583831d021502ae05084672106120430b86690b9e2c6a04bc669017a025c01480a108ce420c240861721e2173c055824701d902f601480a108ce420c04b807b015712042e78507083a1be425240978cd200a424086170142119c8418523163902462c28f5c811b118c0648527219101c6262853e80530364011d15f0052457c0068ebd004603448af8070810b15c408f407180460034041808500e246fc3c290250916022406e81571e2901c60258085237e1dfc41a800d24823c3a025d15f0105008e8af8022808b012c2c081068047008c014c00d1e0d008e0068de7011a020c044800d08e200a40118ebf037a15b40558f671066124a011c089011a008c014c43d08ce02843348617090a01148fc81f30a3e011c7f6827d1aba00a403886df267a09943034023811a020c006802304fa01dc2ba92f503b6025c55e4023801a0234787808300463b8c3f7809080473b8c04180910332008c7108201051e1e2c0cf87d9163102462b681bd1ca202443dd40ab851e481204bc1b5037a393a046c08d001a3af2046c00d1bce0034046803f0106063c78a40919ece008e787828f004502362388083001a0a3c6d58571209902160068da480ef0124099406d88da11c46f4404380860804199809101be0432014c0a10c2e119c24281f30cd247e4022843d1fda00a46ae854900e242e436f850a808f01147f690be805319a430b80451fda04dc31d401b8096028c037822d269200a2006c01b000a011c6d687fd1d8e01b46f5800d1a9a01ac002872d1ed63e0477b400d800a119c746806d1bd601ac23b87fd1d8e276c77288a7051e08043c587a90fb200341368e55065a08bc0cf406d800a276c77284891d1a03446a6806d219e3bda036c0050ffa3b1c12b8065078e119c334861708463e043b987790ee21f1c3df902510422adc15685850512357433187030b7a0cdc2088e5508e608bc7904047800a006c0238deb000a43ec6ad8ef6808f001400d80a30912011c6a68065000a33c467680ef0cd2185c310864700da3b1c2d180771dee108c8878147190247f43be878104a61aa44108775180e)) (q (ReplayFast.packedGroup 6 0x8c07a923f092620e444188350fb240241078005017e03d477e407181ea04bc77c4037963e4acc2188009025e486c26285bd01ea48fc09880370ad6066a01bc0f5092620d441c883320121f1c8128037105e0a2481181b30a8a150436384430a2a144c09f8e7d00e239fa09fc023027e095c81886270c4a48e415a86a30b1206ea09fc0f51d6e07bc75c413181ea48fc73d8eb5013603d412b8839204a0ad41e78f02806f220c81280f50046056c0ba4009825e001401184372552389c4408585006603cc09f9241106a20dc3e38775006e3af47108257043205340048c60806710dc02a80230c42337c1138032825f035c8b4812f000a2e6c6d240bf9eea2bdc3518213017e304a097c0f5000a04bc77740bf840602fa097d2a9026200140978f12827b336464b4131973600146d280f5000a008c0448eef08ca325c21b92a92252220464e813d18a102fe2bb85c680e311bc03881d68047008c05f81f5000a02fc01180f51a76433c00680bf0046352c07a8d3b2622342c0988d3321be107c40e4131817e008c685800d0b72352a05fc00500463c4405f8195001a00140118f1300460014097c0951d7902fe01180f50271004e00980be804704bc0118d54825f03645e78156825b2b9c59640bd829204c2011c02301ad023614881ec804701ec0ab88150046055c06c816b011200ce2328483014610b4440882b2436481c2d085db0bb20424013822309be038c0b780bc8047055c5e7815708c605640b5815708c600342418c2501460224216812d0e5220ac01985bd0b9a04bc0f9808d2626057479b8dbb1e7e15ac011415d812a05746c7416b8856055e06b80f51df603d40068efd02d611bc0ab80f51df236a487e416b88de07e2098c46f03fa2072082c431214503d6082816b01ea04c40028d571a8a4ad429c8c76817f12042e7916b086202fc8554105820a03d46aa416b81ea041400e8d0e81eb03d402f8471084e4832094c56d1bd903d609480f5020a0074002803b084e04c40b58df11bce37646f6846d03aa124496a8d63106e16148b5877503be09dc87941df906a40240f38af682d7041400e8005026230ac6f84129820a04a2098c2050402041400e81df0262191c5f1816b1a6a081c69c8277054e19ac589420797c6019c4208d58840b041400e81df1a1d08060ef81051aa9077e0988105003a1a5409480050d2a379c07a84270d2a191c6ec843103be377c13b82a705222c3a0efc427242620d434a9009144904a61f7812882632b14082c005020a3514098800d020a355a083c291098e041c29d829c826304140ef8d530262119c10089db1a3234a492088350f521f6489e8d1f15322fec69a4201820a077c6a98d391a520f1c2cc924083fb107c5eb41f989ae11fc03d8673083a107c6c441dfa2d2035a098c00d020a355c0828d0d020a04c429c81d983b243f2098c04108de077c20f828b214504160fc81fd000a0034789820113b6001401d84270c420f8423792130262170441a88390d52220c102820f1c42334c1488104840b109c90988370eea276c04180051d7a22347104201800a00347898083000a109c9098839204a361c77141fd83f207f40c94105895a04120fcc205001a08046f881f9084e0f4a102c1fd001a01ec10082051b7609f40068427218a045c862843116650816100807b03fa00346dd8eeb1d36369c1e38427001a124409888390b0a409415a82b3049e095c1448ed52046441c13d82290862221459542018076109c31083e108de484c09885c1106a20e444187d917f61aa4308820109321ffa100c7d905224b6408241fd840207f4002800d1e25080610081fd0076109c00687091be108068b4800d262638ba082c201020a1ffc327864d0dd615e486142018d8e1b2432841fd884e077a05fc05d017d07ee20e85e1082d07e6238846f1be107de0f7802683eb00146a440f781ee335c3cd4037807200dc70941f18ad206240fe41a18da606820c8c1911b6d07be03880f8817f13147b3882f017e14fc1448bf883db37440068dd282fb148c0be41eb9c622c320dfc005037e3c420f1c1e3012107a62f185ed2072111c80c41b588da06d20f3d0431bbd076e2b581da826f1c8409b41e58cfa1a2426182de83c706fc0c941e1800a3af20edc10d0925075e2b5849281f703ec5ae41cf800a379a0dfcde708e209ba0dbc0051e2506d62388bea80030a6c23e8611039218343c5800083431b4420d419f984a32ea0cec263008d066e2b68e7e831f081495640c38ada030a072d08b0b6a03940f0418b875221c40048c0481fb35dc87e4027804e3cf2061c0fd21f900060008f86804f009c0618efe82eb498475b40c39e4e3ce400e8d0907c211b400281611b9e30f46208de70ada49048af8835107237c48049025246e3fac0618af71b0e161c2c692ae82c3038c63b413b87c204ec63a400b8316002a048c0051e2101160488d648053111c6b28bc50bba40e2013cf3d004e00a40228f271e72119468e858508da4cc40414027808a119401490190b0a034402a8f271e722f448af8027253a4064217840500fe0fbc8b18161175610a441388a102ea13ec2f88c32804f15b474d8c8d004e373a014cf27008a00a495480051a8a3af421b803904ae063c440418b985e14ec5714029808a3c9c79c846d085a00a49538880808b) (ReplayFast.packedGroup 6 0x3c0068009002603446dd4013802a004c007800d1be1005600a801b017a0054013800502aa0f3c78a40278036020c05e801480374b4400ac013001e002400a80d10036009c02589db00ee490441a87a9006d012e0138009002a0344009801b248220e48128d871bbd009e013801a806f371c89e8dc88037002400d9173002a03440098dec804f006c004800f002a034421e846f002618846ea8071006d006e004801501a200140098de6802b002421e846f032645cc0c88015105616f407e40159ac6004e01380090036013405d800f011200342d68267087a0a9c65781730142441c13d823b208e08ac8778229181e08240af861d002a18f497692e302da186c02586030bae45cc0fd811709d2004a013c00f001a02ec004801b054e099c2d68027009a022414d843d195e05cc050910704f608ec11590ef0452411c1048c0f0c3a4bb40b6861b0096180c2eb91730aea4bd4588404b8dbe13ec27780f0804f003c00d80bb0012035413d9107010601d421981a1009a16b46078267045608a40ff861d02da18f4971861b03f613542228e77051a3a7200dc01b004e012c01f8471092620cc7b38471001e00345fa8f368097009c002800f001a00248b98f12807f003c0068126804f006c2388027007e4bd40d5403f804e11c40d5800922e6018c00d40278036002406181e122e63b4200dc00f001a009c00d8e971d360f847358471020d006e0118e78801f003c00d801d1bde002401f80670096457c0078f3501863cea033c00f001245cc048403f88e200240078083086645cc74f915f1d460a6c01f404b801e024201fcea5006f076c004401b801e008c77d400f801e029c41f800f014e008c00492d100de00fc00d81c7009645cc8b58b1f0b7a00dc05e8e1c8097002405381c7004600140cf806f01123864810877f106a4904778804b1de64d2404c404b80ce408200dc03f0012003c968806f0046006c8b9916b247e012c3bf88352482026a01bc023247e00f401b81790ada3c0200dc03f0046003c00292d1033e00240378eaf237e1e143c1877f204a0cc441a92411de2121c03e8ef3003638640cb80851de901f68df80678efe20d4002802301f23bd2025c00f004646fc759403f8046003c96880830096002401f804d0046020c8b98e7b001e4b4403784330906105c26d84c5000a067c044819d13ea025c0d98e3f0a2e024c73f403f8046002404191731cf611b4219800f25a201bc24184190b7a31e463e800500fe399401f91bf03aa1e14441916b085239f441286091b5e042c325858f0b120f943938888809702f473e40378c1211bc002800900fe00f48108197259605e48198785018215b4441842902b6192c41282990e55003e004803700ce01f4025915f086a03440da8ded0c16373c0949241246a20d48048af70d4637c430588350fb203ac8048af71072220c8128291001e084c6c3852f021a1454289818e809701f4025801d039d01f601b816080db0024041915f1d35019e41f8037004600246cf846d1afe490400288391066366c441915f086a36840058bd71ac100de01b800922e6001400e8de718ee00248b9808300c7001460b404b804604e201bc005004600248b98eee804f00248b980828047002401b80090112008c02580a7000a009c037843b19b2018c75e913f0132071c60789f52692038404b83af09f613d478a80e3065606b40a840638012009c011804b000a020c66c848900de46fc3c287830efe4094198883524823c3c00d8e21032e305c08f8f14809700240c980d1004f00146f3806300960014013404b80c602ec0258023001a06fa025c0630326019c025800519aa3c3a033c005011204f4011404b8012012c0114063801200de8af8022804f008c0068f108047008c0db8005004e00dc0688008806f008c6d28083182e0762013c023039e06dc0138023000a3c440f18465000a334c00480671c5a4572013d0d70011008e00490d7004600dc79d8f351d32009c03181f6804f008c01b8f3b1d323cd46f780d518ea01b47b38027106603e2038c29b011900de01b80d5004600dc0da8621001210bc440858500da009c06e923680db00242179207110201d40f485d92076138c3f34063801210bc415806300ea178c2ec8171207500de0119313001210bc01180d1006e02f40118009085e034401b83ef1e6e3a6c2b6924102f22abc41a803d1daa1dfc71b80ad20b2031201bc82b0b7a36ec0c880fc804745cc004c0f5001234fc5cd802300120502005cf67001500ce147818b1ee9008e06b8009085600cc686400980120362009c12d162100260098009025e00dc03680f50046332477f406d81ea3be201bc0f51bc1004e004812f0046004c0368437255222042c28183000a008c08e8dd6802710b444085af216a119402a8009014204bc01b85cf090220540768aa900ba128c73a8b4b02320a2403880130ad637cc08a8ed68027002421680370b9e120440a805d0ca6119490388810b5e0284097807d155201542518b4b01da39d4288929f0bda42d427085a102121bcc37c8119051201c423684931066004c6ec8df304ae02d2038ced1022a37b201bc42d1102161485a8009025e06d401b8095004604746ec4037825e002421681b511021614011811d1be1002600480f5000a3bbc01b92b3001204bc07a80711b52))) (q (q (ReplayFast.packedGroup 6 0xeec663856709ce13a43358573049e00fc00a8f5d013100fe14180fb02ed00c60278025087242a433082830cd615d40718b4c804b404c00080d1001a0a0c0378f4d053e15fc21c800100de028c0278031007e3d3414f89f5006a1a4c1fe809f089622f40128ba502690096000806f09123d344fa85e90cba3a147bd8563004a038c5a38b51169e2cb43a38084807f00040378f4d053e12244fa80350d26013c04e83fd0802113413483050bda47e201ac00100de404c21c815f0ae617c46c9843902be1364285401f8e4211e42b788528007000c03a40098a460744243800d0146159c8b3818701b2007c233927b00b61cda001c023007e18840298001003a020c954809305221884000801d010610e4036806f00a6013430481c90fc60ac41278fa30ae601f40838145203a467401a85850f020b24200879700050006000800880a70004004800f052236443b28785237e008201fc0010012008c01f86470122020c03680d10126443c3c290250eca014c1488f7d1b0e03ac0ff80c5009a16b413c822a80a7093c314403fa1ae0242010c0d10125000602f802100ea00fc01181030b7a00040448053020a009a029c05f004201d401f8023149e003c0b9829b205a1e44812808d0962031413b805301d100fe046806d004201d4000808922e601ac0134033807e07ca005d18501050006005808300024aa4007806d037a008414e8074801701b402f80c10186008403a847b00ba31d409d800b0f16144c28a900900662bdc2c3933a80170f1c0054001804200046dd8d8500ba36f2005c05f1596002c3f0407786060bc40b3808a80bb31d414d805c80bf05cc02f809100da008403a8077004601e4010814f00e901de0108075053601b412b80f9205a05343c8807d204a276c07e80c480bf003c0488173004201d402f802300da01dc7be87650f2201e663a88ab011245cc013407783fe09ec02985ad20dd01ae14d83cf1ff901763c788550f22220c23e87210ade06f4638907c807f071401f855c80b3095c07e403f8a421bdc0f94029805242ea000c001007d015e2b7868c8093023c046403f804201d201ac0ad006a1e1201bcbfb002500d6148901b204a1d948ae82b11efa161455a4021804200fc01a92b501e500d601a8037004641443c29025051e4b3c046403f801a02443b38036806b00848b98037001a0434048402180da022401b8035004206f401f8057022a012202bc4bf00b2039c02b818901c20494062802305ae4ac4077800e80af06f4024c47b009100fe01b803f022a012c7a4877d23d500fe01080352176112c25f90130872058c01b80590176039c0d380e50246062405c8fa300ba434c88c403580da022401b803f00ae01dc01a90ed2561015e0de847b032e01264598022807f01b401b807d011219bc035810a806f017c09680230126008421c80211176003403c4021810600340248173004201fc6844021806e008401f80230122058c1338d8b01e202cc0934021804200fe95a8078804300dc8da81cd03a602ec0d28e0f090a029401f809501ba10f405b8020807f148c01b80e7034a061419680bb1c1e4ad402b9191007d015e24280a5236a07340e9843d016e0354010c16300ae098c7d1802123e90126024805f80fe02ec06b4049801a008c04880890182030c085808d00d6012201bc00d0106024403e805f006e4ad4013852b0c8e01b421184770076053461d87990ee61dc40dc88191ece20841fa83f31ede47a436b85870295017e044803700be030c060808d009311ec1f081171f0a428409080330a2a144c1e483c30b1a161c4054037806e04b46a280371a520a3c45582251ab100de041812d006e012487d8e20809300dc0968119025a00dc02490210f0a409478a828f259d012687d8037825a00dc048812d009201e2093c0c50e320f64093843e825f022489e804a809301b40138049018a0f1c035847702410126024827701d301ac23b88ab24ba00cc3c5824f0b0a1f6411581ff22f500de01b806b08ee026c14788a70f224094074411b8332046a096d15f004504a697782c302fd049e383808c822f182c1478116823b182c8194119a1f63a0a08bc47b0a2e33840e040798122009c03c800e822b0634025410d8ece009a085d15f004d04264ed817c8017213c0054107832e01f2077cf69237d002e23e800a804b009407740fd878e0ab207cc03900be095c3c440c984ae004a002c005019103d6002817a8167001405940f1800a05a2076c005041503ae002931c81c3001498f40dd800a33da06ac00519e103160028ee48187001467740c1800a33aa05fc0051d2502f60028cf8816b001464240a9800a322204dc0051b0502660028db4812b00146a84093800a36b2048c0051e4502360028f26811300147904085800a3cb2041c0051ded01f60028e2880ef001468b4075800a3c92038c0051d2901b60028e8c80cf001472c4063800a390a025c0051ca901060028e5a807f00146a14037800a368a013c0051e0d008e0028d4c803700146934015800a3b3a009c0051cd1003e0028ec6801337ac002c015001e00340098005001210f403780231e264314415801b178a178c0478f3e80370054007800d0036009c0028f130026002403790c5262600fc01b804101524baa01bc0150046003c0068efc804f0054036401b802a) (ReplayFast.packedGroup 5 0x403d90c508ce185c4ed8075011a01b403e8089003e012c54c802b001d00460008467018a09f40088c2522d210c490d882b09aa173400b8643094602aa00bc5d91fda023c05e40118002034401189db04fa119c050801700220064024c08300da01f4013812f029a1eac3ba81a28023003403a86430e220124251800d00ea121c0f9851f010600ec1f0806d00fa03540258027029a1a5c06f847500ca108c0d187730ee2004441081ff21d1012642d806d00fa012c0448057011900660a1851f094603547f64017800203444ed827d08ce028409981a9002e0064655804f0a4a013402885eb0091014631f86430aea128c2f087110b061a5c18182f11cda0792026c525009a18fc321857509461c44088807725de160c2ef88a4809b14942d4859f215e0134369830305e239b46fa404f83e603340c0404d8a4a4bbc09490af05ee0ba44318dfa800f001c937403f8846034c0d1403d801a031400281af00fa012c03a910701ee003a010c29100cd001600180230002008401e80230002003400e8083000a12fc03e403d80460004037800d003a020c21c804f0912001425f8107007e1e1481287810f2e1e0c0268331007a12ac025911b2056047c046404d801a02440118001000a003400e8083097e041c01f80d50f021e5c3c29025007a029c00a80c5023a41fc38185850002003400e8083087201bc04b8005097e013c07684ab014601342b9814522b613ec08080db0162180a026c00100de025c00680ed003a020c0278005049e0ac415a8289077e126c0e582630506044c1cb4015802a008a023c4bf000900d69548082802b000401a800f002a0004037834d00a100fe057803d00f900d6107834d004600040028003001a007404184bf0a5203d403e80d1033206c41438a5c80632fec1488f930fc20162003c14d0f961f3438e877901fe001c6304015802a0092015c479026d001603f80050005009603f8002800b00140008015801a0074041400597ee013c00a8005202610e41fe8447089a000403f800301964492002c015077a1b3c01a80010d2641a400080150d9e10e4349804f07fa032c85486610506112c80983bd006a01bc2b98fa322b605947d8800503ba00942ba8505077a1cec0238068804b0a0c1de85db231a40140398397005603140d882d102a500161de800103a2154c2ac87f7035a14148028004802b0004027806f004a42a480984390b0a0ff433084470896033c0188015047a09242b9804d0abe13bc01f404d80020094027843907fa00c40378447019e42a480985850cc2005411e85730492140401fc66b0c090056000844700de033c2258061054a)) (q (ReplayFast.packedGroup 4 0x3148ec832f092e04ac2df83348003006c00680bf002e026c88787850eca000401b401180220ad2000c1c30001006e00e800080332c7c000401781a2000200ac07b0001004601c87e30fca1f1c9504009811e01c2003d1690001000e03680110002001c001800d069a028400a83c70012019c010803100c6441c13d818907b207ac06385ad021e007c0204009802200345ed8074800f00440038003069a06bc8834007800600348678011000e01f404180bf1c7e004c08d83e119460b2c02187db0f2e1f2404080250035001e0088003069a00f2001c003001a433c000808308ce121c06880090212008c26284d700ea01b403e8027029a00fa001c001001a004400181a501a2441c011806d00ea00c40074003801a433c008801704f6000c00c8006803f07fc146401984ae003a003c083007601b403e800f01ea001a00bc011069a02cc2ba80e307b22cb2008d0cf00220314233870f0c3609f43218641001a000405080170cee006200bc48700b50046008861708ba11540628017003e009c000808301a2008c211806513b601f4036814d0076119c03a80a1010e1dcc3b887770fb22084198808d17f6488c1e7800f098a441c0f88032803f185c00cc00101a2008c23389db00ea020c0248a9900da01f4013800f00ca108c01784c0802f) (q (ReplayFast.packedGroup 3 0x1b2000c06d000e00140a68000800f002c00d80830012119402a8005086e0ffc2c28007001d002e00d803480130f3c046400784ae0042000c07d000e000401340078016020c00d8007000619c2003c019000e002c041801b002a008c00284b30bc60022005c029230a0362000c00b230a0002005c0830036000c000c0930002001403f8b9a80030004041800b013600340118017002603240224017800235bc041400d8002011c041400b8016000600d80010006026a000c0010046108c00d800d017e11d405480b521c23204828814723fa004c2c286a90f0a1df43c0824f04b2094c3b288210eea00b498386d70346) (ReplayFast.packedGroup 0 0x433880048003000c0004005800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30283 : (runProg 6 (evenMask 217) (s30283,get4 s30283 0) p30283).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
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
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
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
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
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
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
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
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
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
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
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
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [58] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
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
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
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
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h22 h24 h38 h46 h52 h56 h72 h80 h85 h104 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s30283 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3579,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4692,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1762,Z6045,Z1762,Z1762⟩,⟨(R u116 Z2696 116),(R Z7192 u80 80),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z149,Z3823,Z149,Z149⟩,⟨(R (R Z1143 u85 85) u88 88),Z5127,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u101 Z1996 101),(R Z6314 u80 80),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2932 121),(R (R Z7453 u80 80) u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z481,Z4184,Z481,Z481⟩,⟨(R u91 Z1391 91),Z5400,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2268 108),(R (R Z6666 u46 46) u110 110),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3155,Z7761,Z3155,Z3155⟩⟩,⟨⟨Z666,Z4448,Z666,Z666⟩,⟨Z1541,Z5595,Z1541,Z1541⟩,⟨(R u121 Z2529 121),(R Z6937 u80 80),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3642,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,Z4939,Z924,Z924⟩,⟨Z1819,(R (R Z6080 u46 46) u110 110),Z1819,Z1819⟩,⟨Z2753,(R (R Z7259 u46 46) u110 110),Z2753,Z2753⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3863,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1194,Z5165,Z1194,Z1194⟩,⟨(R u121 Z2096 121),(R Z6370 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2950 57),(R Z7481 u80 80),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z508,Z4250,Z508,Z508⟩,⟨(R u91 Z1423 91),(R Z5445 u22 22),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2316 101),(R Z6779 u80 80),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3219,(R (R (R Z7803 u46 46) u104 104) u110 110),Z3219,Z3219⟩⟩,⟨⟨(R Z695 u46 46),Z4508,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u27 Z1564 27),Z5730,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2570 116),Z6999,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3713,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z971 91),(R Z5038 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1880 37),(R (R Z6147 u46 46) u110 110),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2803,Z7310,Z2803,Z2803⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4059,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5220 u22 22),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2163,(R (R Z6546 u46 46) u110 110),Z2163,Z2163⟩,⟨(R u121 Z2982 121),Z7536,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4308,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1483,(R Z5478 u22 22),Z1483,Z1483⟩,⟨Z2404,(R Z6847 u128 128),Z2404,Z2404⟩,⟨Z3267,Z7846,Z3267,Z3267⟩⟩,⟨⟨Z739,Z4572,Z739,Z739⟩,⟨(R u24 Z1614 24),(R Z5849 u56 56),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2613,Z7029,Z2613,Z2613⟩,Z3473⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3780,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u116 Z1025 116),(R Z5091 u22 22),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1904 101),(R Z6234 u80 80),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2853,(R (R Z7386 u46 46) u110 110),Z2853,Z2853⟩⟩,⟨⟨(R u1 Z415 1),Z4124,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1357,(R Z5316 u22 22),Z1357,Z1357⟩,⟨(R u108 Z2252 108),Z6590,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7695,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z605,Z4380,Z605,Z605⟩,⟨Z1519,(R Z5507 u22 22),Z1519,Z1519⟩,⟨Z2431,Z6891,Z2431,Z2431⟩,Z3322⟩,⟨⟨(R Z775 u80 80),(R Z4636 u56 56),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6000 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2679 116),(R (R Z7131 u46 46) u110 110),(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3595,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z866 65),Z4708,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1773,Z6058,Z1773,Z1773⟩,⟨(R u37 Z2703 37),(R Z7199 u80 80),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z164 u8 8),Z3833,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1148,Z5132,Z1148,Z1148⟩,⟨(R u101 Z2000 101),(R (R Z6319 u80 80) u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2937 121),(R Z7459 u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z485,Z4200,Z485,Z485⟩,⟨(R u27 Z1395 27),Z5415,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2272 108),(R Z6710 u128 128),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R Z3181 u46 46),(R Z7771 u104 104),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z671,Z4464,Z671,Z671⟩,⟨Z1545,(R Z5634 u56 56),Z1545,Z1545⟩,⟨Z2548,(R Z6943 u80 80),Z2548,Z2548⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3661,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z931,Z4967,Z931,Z931⟩,⟨(R (R Z1842 u44 44) u52 52),Z6093,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R (R Z7266 u46 46) u104 104) u110 110),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3873,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5175,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2112,(R (R Z6380 u46 46) u110 110),Z2112,Z2112⟩,⟨(R u57 Z2954 57),Z7512,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4260,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1427 91),(R Z5453 u22 22),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2325 u110 110),(R (R (R Z6787 u46 46) u80 80) u110 110),(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨Z3233,(R Z7809 u104 104),Z3233,Z3233⟩⟩,⟨⟨Z705,Z4524,Z705,Z705⟩,⟨(R u27 Z1571 27),Z5767,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2578 116),Z7007,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3721,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z980 91),Z5065,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1890 101),Z6178,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2824,(R (R Z7347 u46 46) u110 110),Z2824,Z2824⟩⟩,⟨⟨(R u72 Z333 72),Z4072,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1307,Z5235,Z1307,Z1307⟩,⟨Z2188,Z6558,Z2188,Z2188⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7541 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z567,(R Z4324 u22 22),Z567,Z567⟩,⟨(R Z1498 u85 85),(R Z5485 u22 22),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2409,Z6853,Z2409,Z2409⟩,Z3274⟩,⟨⟨Z749,Z4588,Z749,Z749⟩,⟨(R u24 Z1621 24),Z5963,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R Z2619 u52 52),(R (R Z7062 u46 46) u110 110),(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3786,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u116 Z1035 116),(R Z5096 u22 22),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1958,Z6258,Z1958,Z1958⟩,⟨(R u116 Z2886 116),(R (R Z7403 u80 80) u104 104),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u65 Z441 65),Z4136,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1378 91),(R Z5321 u22 22),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2256 108),(R Z6600 u128 128),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z3112 57),(R (R Z7720 u46 46) u110 110),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z618,Z4396,Z618,Z618⟩,⟨Z1527,Z5521,Z1527,Z1527⟩,⟨Z2435,(R (R Z6911 u46 46) u110 110),Z2435,Z2435⟩,Z3331⟩,⟨⟨Z783,Z4648,Z783,Z783⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6008 u46 46) u110 110),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2684 116),Z7140,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3613,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z892,Z4724,Z892,Z892⟩,⟨Z1788,Z6068,Z1788,Z1788⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7207 u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u72 Z174 72),Z3840,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z5136,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z6327 u46 46) u80 80) u110 110),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2942 121),(R (R Z7465 u80 80) u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z497,Z4222,Z497,Z497⟩,⟨(R u27 Z1399 27),(R Z5424 u22 22),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2276,(R Z6749 u80 80),Z2276,Z2276⟩,⟨Z3202,(R (R Z7784 u46 46) u110 110),Z3202,Z3202⟩⟩,⟨⟨Z676,Z4480,Z676,Z676⟩,⟨Z1549,(R Z5689 u56 56),Z1549,Z1549⟩,⟨Z2560,Z6954,Z2560,Z2560⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3670,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z935,Z4995,Z935,Z935⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z6110 u80 80),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2794,(R (R Z7271 u104 104) u128 128),Z2794,Z2794⟩⟩,⟨⟨(R u72 Z284 72),Z3877,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R Z5189 u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨(R (R Z2139 u44 44) u46 46),Z6494,(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,⟨(R u121 Z2974 121),(R Z7523 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z534,Z4276,Z534,Z534⟩,⟨Z1450,(R Z5462 u22 22),Z1450,Z1450⟩,⟨Z2388,Z6796,Z2388,Z2388⟩,⟨Z3252,(R (R Z7816 u104 104) u128 128),Z3252,Z3252⟩⟩,⟨⟨(R (R Z723 u80 80) u110 110),(R Z4540 u56 56),(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨(R u91 Z1586 91),Z5782,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2582 116),(R Z7013 u104 104),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3750,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z990 24),(R Z5073 u22 22),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u101 Z1894 101),Z6200,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2831 u56 56),Z7367,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u72 Z380 72),Z4084,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1331,Z5255,Z1331,Z1331⟩,⟨(R Z2195 u44 44),(R Z6572 u104 104),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7552 u46 46) u110 110),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z582,(R Z4344 u22 22),Z582,Z582⟩,⟨Z1503,(R Z5493 u22 22),Z1503,Z1503⟩,⟨Z2416,(R Z6860 u104 104),Z2416,Z2416⟩,Z3283⟩,⟨⟨Z765,Z4604,Z765,Z765⟩,⟨Z1629,Z5986,Z1629,Z1629⟩,⟨(R u116 Z2627 116),(R Z7079 u80 80),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3810,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z5100 u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u37 Z1962 37),Z6286,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2916 57),(R (R Z7410 u80 80) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z462,Z4152,Z462,Z462⟩,⟨(R u91 Z1382 91),Z5340,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2260 108),(R (R (R Z6608 u46 46) u104 104) u110 110),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z3136 121),Z7736,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z630,Z4412,Z630,Z630⟩,⟨Z1533,Z5550,Z1533,Z1533⟩,⟨Z2455,Z6922,Z2455,Z2455⟩,Z3351⟩,⟨⟨Z793,Z4664,Z793,Z793⟩,⟨Z1726,Z6033,Z1726,Z1726⟩,⟨(R u116 Z2688 116),(R (R Z7161 u46 46) u110 110),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z906 u22 22),Z4909,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1814,(R Z6072 u104 104),Z1814,Z1814⟩,⟨(R u101 Z2732 101),Z7248,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u72 Z184 72),Z3859,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u24 Z1157 24),Z5146,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u57 Z2070 57),Z6362,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2946,(R (R (R Z7476 u46 46) u80 80) u110 110),Z2946,Z2946⟩⟩,⟨⟨Z501,Z4232,Z501,Z501⟩,⟨(R u27 Z1403 27),(R Z5433 u22 22),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2294 37),(R (R Z6758 u46 46) u110 110),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R (R Z3208 u110 110) u128 128),Z7789,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨Z683,Z4496,Z683,Z683⟩,⟨Z1553,Z5705,Z1553,Z1553⟩,⟨(R Z2564 u52 52),(R (R Z6986 u46 46) u110 110),(R Z2564 u52 52),(R Z2564 u52 52)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3694,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u27 Z954 27),Z5000,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u108 Z1859 108),Z6134,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2798,(R (R (R Z7282 u46 46) u110 110) u128 128),Z2798,Z2798⟩⟩,⟨⟨Z298,Z3883,Z298,Z298⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5213 u22 22),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2147 108),Z6534,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2978 121),(R Z7530 u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4292,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u21 Z1461 21),(R Z5471 u22 22),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2395,(R (R Z6833 u46 46) u110 110),Z2395,Z2395⟩,⟨(R Z3260 u128 128),(R (R (R Z7836 u46 46) u110 110) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z729,Z4556,Z729,Z729⟩,⟨(R u91 Z1596 91),Z5829,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2587,(R (R Z7024 u46 46) u110 110),Z2587,Z2587⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1006 24),(R Z5084 u56 56),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u101 Z1898 101),(R (R Z6210 u46 46) u110 110),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2839,(R Z7375 u104 104),Z2839,Z2839⟩⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R Z4108 u56 56),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨Z1351,(R Z5288 u56 56),Z1351,Z1351⟩,⟨(R u108 Z2203 108),(R (R Z6580 u46 46) u110 110),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R Z3074 u52 52),Z7559,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4364 u22 22),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1510,(R (R Z5499 u22 22) u56 56),Z1510,Z1510⟩,⟨Z2427,(R (R (R Z6873 u46 46) u110 110) u128 128),Z2427,Z2427⟩,(R Z3290 u56 56)⟩,⟨⟨(R Z771 u80 80),Z4620,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5996,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u116 Z2674 116),(R (R Z7089 u46 46) u110 110),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3816,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1139,Z5107,Z1139,Z1139⟩,⟨(R u37 Z1972 37),(R Z6309 u80 80),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2925 57),(R (R (R Z7447 u46 46) u80 80) u110 110),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z472,Z4168,Z472,Z472⟩,⟨(R u91 Z1387 91),(R Z5359 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2264 108),(R (R Z6626 u104 104) u128 128),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3143 121),(R (R Z7754 u46 46) u110 110),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4428,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1537,Z5588,Z1537,Z1537⟩,⟨(R u57 Z2490 57),Z6930,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3357⟩,⟨⟨(R Z801 u8 8),Z4676,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1755,Z6039,Z1755,Z1755⟩,⟨(R u116 Z2692 116),Z7178,(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z4696 u56 56),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1763,Z6046,Z1763,Z1763⟩,⟨(R u116 Z2697 116),(R Z7193 u80 80),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z161,Z3824,Z161,Z161⟩,⟨(R (R Z1144 u85 85) u88 88),Z5128,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u101 Z1997 101),(R Z6316 u80 80),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2934 121),(R (R (R Z7455 u46 46) u80 80) u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z482,Z4188,Z482,Z482⟩,⟨(R u91 Z1392 91),Z5401,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2269 108),(R (R Z6667 u46 46) u110 110),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3158,(R Z7762 u128 128),Z3158,Z3158⟩⟩,⟨⟨Z668,Z4452,Z668,Z668⟩,⟨Z1542,Z5596,Z1542,Z1542⟩,⟨Z2537,(R (R Z6938 u80 80) u104 104),Z2537,Z2537⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z927,Z4940,Z927,Z927⟩,⟨Z1822,Z6082,Z1822,Z1822⟩,⟨Z2758,Z7260,Z2758,Z2758⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3864,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z5168 u56 56),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u121 Z2100 121),(R Z6371 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2951 57),(R Z7486 u80 80),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z509,Z4252,Z509,Z509⟩,⟨(R u91 Z1424 91),(R Z5448 u22 22),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2317 101),(R Z6783 u80 80),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3220,(R (R (R Z7805 u46 46) u104 104) u110 110),Z3220,Z3220⟩⟩,⟨⟨(R Z697 u46 46),Z4512,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u27 Z1565 27),(R Z5734 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2571 116),(R Z7001 u104 104),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z973 91),Z5059,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1885 37),(R (R Z6148 u46 46) u110 110),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2804,(R Z7312 u104 104),Z2804,Z2804⟩⟩,⟨⟨(R Z326 u5 5),Z4060,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5221 u22 22),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2168 u110 110),(R (R Z6547 u46 46) u110 110),(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨Z2998,Z7537,Z2998,Z2998⟩⟩,⟨⟨Z560,Z4312,Z560,Z560⟩,⟨(R Z1494 u85 85),(R Z5479 u22 22),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2406,(R Z6848 u104 104),Z2406,Z2406⟩,⟨Z3268,(R Z7848 u128 128),Z3268,Z3268⟩⟩,⟨⟨Z742,(R Z4576 u56 56),Z742,Z742⟩,⟨(R u24 Z1615 24),Z5943,(R u24 Z1615 24),(R u24 Z1615 24)⟩,⟨(R Z2615 u52 52),(R Z7030 u128 128),(R Z2615 u52 52),(R Z2615 u52 52)⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3782,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1029,(R Z5092 u22 22),Z1029,Z1029⟩,⟨(R u101 Z1937 101),Z6238,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2855,(R (R (R Z7387 u46 46) u110 110) u128 128),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z417 1),Z4128,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1358,(R Z5317 u22 22),Z1358,Z1358⟩,⟨(R u108 Z2253 108),Z6591,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3105,(R (R Z7699 u46 46) u110 110),Z3105,Z3105⟩⟩,⟨⟨(R u108 Z606 108),Z4384,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1521 u22 22),(R Z5508 u22 22),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2432,(R (R Z6895 u46 46) u110 110),Z2432,Z2432⟩,Z3325⟩,⟨⟨Z778,Z4640,Z778,Z778⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6005 u46 46) u110 110),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2680 116),Z7135,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3596,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z872 65),(R Z4712 u56 56),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1775,Z6065,Z1775,Z1775⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7204,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R Z166 u8 8),Z3835,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u24 (R u21 Z1149 21) 24),Z5133,(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨Z2016,(R (R Z6320 u80 80) u104 104),Z2016,Z2016⟩,⟨(R u121 Z2939 121),(R (R Z7460 u80 80) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z488,Z4208,Z488,Z488⟩,⟨(R u27 Z1396 27),Z5417,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2273 108),Z6722,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z3183 u46 46),(R Z7774 u104 104),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z672,Z4468,Z672,Z672⟩,⟨Z1546,(R Z5659 u56 56),Z1546,Z1546⟩,⟨Z2551,(R Z6944 u80 80),Z2551,Z2551⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z932,Z4979,Z932,Z932⟩,⟨(R u108 Z1846 108),Z6094,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2784,(R Z7267 u104 104),Z2784,Z2784⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3874,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u24 Z1206 24),Z5177,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2117,Z6389,Z2117,Z2117⟩,⟨(R u57 Z2955 57),Z7513,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4264,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1428 91),(R Z5454 u22 22),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2382,(R Z6790 u80 80),Z2382,Z2382⟩,⟨Z3234,(R Z7810 u104 104),Z3234,Z3234⟩⟩,⟨⟨Z714,Z4528,Z714,Z714⟩,⟨(R u91 Z1580 91),(R Z5770 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2579 116),(R Z7008 u128 128),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z982 91),Z5066,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1891 101),Z6190,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2827 u56 56),(R (R Z7356 u46 46) u110 110),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u72 Z334 72),Z4074,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1324,Z5236,Z1324,Z1324⟩,⟨(R Z2191 u44 44),Z6562,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7543 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z570,(R Z4328 u22 22),Z570,Z570⟩,⟨(R Z1499 u85 85),(R Z5487 u22 22),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2411,Z6854,Z2411,Z2411⟩,Z3276⟩,⟨⟨Z761,Z4592,Z761,Z761⟩,⟨Z1622,Z5966,Z1622,Z1622⟩,⟨(R u116 Z2621 116),Z7066,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3789,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1036 u88 88),(R Z5097 u22 22),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1959 37),(R Z6262 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u128 128),(R (R (R Z7405 u46 46) u80 80) u110 110),(R (R (R Z2909 u88 88) u104 104) u128 128),(R (R (R Z2909 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z443 65),Z4140,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1379 91),(R (R Z5323 u22 22) u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2257 108),(R (R (R Z6605 u46 46) u104 104) u110 110),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z3117 57),(R (R Z7721 u46 46) u110 110),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z621,Z4400,Z621,Z621⟩,⟨Z1528,(R Z5528 u56 56),Z1528,Z1528⟩,⟨Z2443,Z6912,Z2443,Z2443⟩,Z3337⟩,⟨⟨Z784,Z4652,Z784,Z784⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6010,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2685 116),(R (R (R Z7146 u46 46) u104 104) u110 110),(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z898,Z4728,Z898,Z898⟩,⟨Z1789,(R Z6069 u104 104),Z1789,Z1789⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z7209 u46 46) u110 110),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u72 Z178 72),Z3841,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u24 Z1154 24),Z5138,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z6328 u46 46) u80 80) u110 110),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2943 121),(R (R Z7466 u80 80) u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z498,Z4224,Z498,Z498⟩,⟨(R u27 Z1400 27),(R (R Z5427 u22 22) u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2287 37),Z6754,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R (R Z3205 u110 110) u128 128),(R (R Z7785 u46 46) u110 110),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z677,Z4484,Z677,Z677⟩,⟨Z1550,Z5690,Z1550,Z1550⟩,⟨Z2561,Z6957,Z2561,Z2561⟩,Z3390⟩⟩,⟨⟨⟨Z35,Z3689,Z35,Z35⟩,⟨Z936,Z4996,Z936,Z936⟩,⟨(R u108 Z1853 108),Z6114,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2795,(R (R Z7278 u46 46) u110 110),Z2795,Z2795⟩⟩,⟨⟨(R u72 Z285 72),Z3879,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),Z5191,(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨(R (R Z2140 u44 44) u46 46),Z6498,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u121 Z2975 121),(R (R Z7525 u46 46) u110 110),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4280,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u21 Z1455 21),(R Z5466 u22 22),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2389,Z6797,Z2389,Z2389⟩,⟨Z3257,(R (R Z7817 u104 104) u128 128),Z3257,Z3257⟩⟩,⟨⟨Z724,Z4544,Z724,Z724⟩,⟨(R u91 Z1590 91),(R Z5785 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2583 116),(R Z7014 u104 104),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3752,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z995 24),Z5074,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u101 Z1895 101),(R Z6201 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2834,(R Z7369 u128 128),Z2834,Z2834⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4088,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1344,Z5256,Z1344,Z1344⟩,⟨(R u108 Z2197 108),(R (R Z6577 u46 46) u110 110),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7554 u46 46) u110 110),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z586,(R Z4348 u22 22),Z586,Z586⟩,⟨Z1504,(R Z5496 u22 22),Z1504,Z1504⟩,⟨Z2418,(R (R Z6869 u46 46) u110 110),Z2418,Z2418⟩,(R Z3286 u56 56)⟩,⟨⟨Z766,(R Z4608 u56 56),Z766,Z766⟩,⟨(R (R Z1653 u80 80) u88 88),Z5990,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u116 Z2630 116),(R Z7080 u80 80),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3811,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R Z5101 u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u37 Z1969 37),Z6288,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2917 57),(R Z7434 u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z463,Z4156,Z463,Z463⟩,⟨(R u91 Z1383 91),Z5341,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2261 108),(R Z6610 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3137 121),Z7739,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z634,Z4416,Z634,Z634⟩,⟨Z1534,Z5559,Z1534,Z1534⟩,⟨(R (R Z2458 u44 44) u46 46),Z6923,(R (R Z2458 u44 44) u46 46),(R (R Z2458 u44 44) u46 46)⟩,Z3352⟩,⟨⟨Z796,Z4668,Z796,Z796⟩,⟨(R Z1734 u38 38),Z6034,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2689 116),(R (R (R Z7162 u46 46) u110 110) u128 128),(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z908 u22 22),Z4910,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1815,(R (R Z6077 u46 46) u110 110),Z1815,Z1815⟩,⟨(R u101 Z2734 101),(R (R Z7251 u46 46) u110 110),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u72 Z185 72),Z3860,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u24 Z1158 24),(R Z5153 u56 56),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u57 Z2074 57),Z6366,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2947 57),(R (R (R Z7477 u46 46) u80 80) u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z504,(R Z4240 u56 56),Z504,Z504⟩,⟨(R u27 Z1404 27),(R (R Z5439 u22 22) u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2296 37),Z6769,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R Z3209 u110 110),(R Z7790 u128 128),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z685,(R Z4500 u56 56),Z685,Z685⟩,⟨(R u27 Z1554 27),Z5710,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2565 u52 52),Z6992,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3696,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z964 91),Z5005,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u116 Z1860 116),Z6136,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2800,(R Z7298 u80 80),Z2800,Z2800⟩⟩,⟨⟨Z300,Z3888,Z300,Z300⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5214 u22 22),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2152,Z6536,Z2152,Z2152⟩,⟨(R u121 Z2979 121),(R Z7531 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4296,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1470,(R Z5472 u22 22),Z1470,Z1470⟩,⟨Z2398,Z6839,Z2398,Z2398⟩,⟨(R Z3262 u128 128),(R (R Z7840 u46 46) u110 110),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z731,Z4560,Z731,Z731⟩,⟨(R u91 Z1597 91),(R Z5839 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2592,(R (R Z7025 u46 46) u110 110),Z2592,Z2592⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1013 u52 52),(R Z5088 u22 22),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1899 101),(R (R Z6212 u46 46) u110 110),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2840,(R (R Z7376 u104 104) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z406,Z4112,Z406,Z406⟩,⟨Z1352,(R Z5294 u56 56),Z1352,Z1352⟩,⟨(R u108 Z2205 108),Z6581,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7560 u128 128),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z593,(R Z4368 u22 22),Z593,Z593⟩,⟨Z1512,(R (R Z5503 u22 22) u56 56),Z1512,Z1512⟩,⟨Z2428,Z6875,Z2428,Z2428⟩,Z3317⟩,⟨⟨(R Z772 u80 80),Z4622,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5997 u104 104),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u116 Z2675 116),(R Z7094 u128 128),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3817,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1140,Z5110,Z1140,Z1140⟩,⟨(R u37 Z1973 37),(R Z6310 u80 80),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2929 57),(R Z7448 u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z475,Z4172,Z475,Z475⟩,⟨(R u91 Z1388 91),Z5360,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2265 108),(R (R Z6628 u104 104) u128 128),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3144 121),(R (R Z7756 u46 46) u110 110),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4432,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1538,Z5589,Z1538,Z1538⟩,⟨(R u57 Z2497 57),(R Z6932 u80 80),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3359⟩,⟨⟨(R Z802 u8 8),(R Z4680 u56 56),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1759,(R Z6041 u80 80),Z1759,Z1759⟩,⟨(R u116 Z2693 116),(R Z7180 u104 104),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3591,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4700,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1765,Z6047,Z1765,Z1765⟩,⟨(R u116 Z2698 116),(R (R Z7194 u80 80) u104 104),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R Z162 u8 8),Z3825,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1145 u85 85) u88 88),Z5130,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u101 Z1998 101),(R (R Z6317 u80 80) u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2935 121),(R Z7456 u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z483,Z4192,Z483,Z483⟩,⟨(R u91 Z1393 91),Z5402,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2270 108),(R (R (R Z6670 u46 46) u110 110) u128 128),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3160,(R Z7767 u128 128),Z3160,Z3160⟩⟩,⟨⟨Z669,(R Z4456 u56 56),Z669,Z669⟩,⟨Z1543,(R Z5613 u56 56),Z1543,Z1543⟩,⟨Z2541,(R (R (R Z6940 u46 46) u80 80) u110 110),Z2541,Z2541⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3652,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z929,(R Z4956 u22 22),Z929,Z929⟩,⟨Z1825,Z6090,Z1825,Z1825⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z7262,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3866,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5171,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u121 Z2102 121),(R Z6372 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2952 57),(R (R Z7487 u80 80) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z510,(R Z4255 u22 22),Z510,Z510⟩,⟨(R u91 Z1425 91),(R Z5451 u22 22),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2320 101),(R Z6784 u80 80),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3221,(R (R (R Z7806 u46 46) u104 104) u110 110),Z3221,Z3221⟩⟩,⟨⟨Z702,Z4516,Z702,Z702⟩,⟨(R u27 Z1566 27),Z5736,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2573,(R (R Z7003 u46 46) u110 110),Z2573,Z2573⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z977 91),Z5061,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6158,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2805,(R (R Z7314 u46 46) u110 110),Z2805,Z2805⟩⟩,⟨⟨(R u72 Z331 72),(R Z4064 u22 22),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5223,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2170,(R (R Z6548 u46 46) u110 110),Z2170,Z2170⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7538 u128 128),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z565,(R Z4316 u22 22),Z565,Z565⟩,⟨(R Z1495 u85 85),(R Z5480 u22 22),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2407,(R (R Z6850 u46 46) u110 110),Z2407,Z2407⟩,Z3270⟩,⟨⟨Z745,Z4580,Z745,Z745⟩,⟨Z1616,Z5954,Z1616,Z1616⟩,⟨(R Z2616 u52 52),Z7034,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3783,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u116 Z1030 116),(R Z5093 u22 22),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1938 101),Z6250,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2856,(R Z7401 u80 80),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z434 65),(R Z4130 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1374 27),(R Z5318 u22 22),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2254 108),Z6595,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z3106 57),(R (R (R Z7706 u46 46) u104 104) u110 110),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4388,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1524 u22 22),Z5509,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2433,(R Z6902 u80 80),Z2433,Z2433⟩,Z3326⟩,⟨⟨Z780,Z4644,Z780,Z780⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6006 u46 46) u110 110),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2682 116),(R Z7136 u128 128),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3599,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z878 u85 85),(R Z4716 u56 56),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1786,Z6066,Z1786,Z1786⟩,⟨(R u37 Z2712 37),Z7205,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z167 u8 8),Z3837,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u24 (R u21 Z1150 21) 24),(R Z5134 u56 56),(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R (R Z2032 u38 38) u56 56),(R (R (R Z6325 u46 46) u80 80) u110 110),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u121 Z2940 121),(R (R (R (R Z7462 u46 46) u80 80) u104 104) u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z489,Z4212,Z489,Z489⟩,⟨(R u27 Z1397 27),(R Z5420 u22 22),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2274 108),(R (R Z6725 u46 46) u110 110),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3184 u46 46),(R (R Z7775 u104 104) u128 128),(R Z3184 u46 46),(R Z3184 u46 46)⟩⟩,⟨⟨Z673,Z4472,Z673,Z673⟩,⟨Z1547,Z5671,Z1547,Z1547⟩,⟨Z2558,Z6950,Z2558,Z2558⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3666,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z933,Z4988,Z933,Z933⟩,⟨(R u116 Z1847 116),Z6095,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2790,(R Z7269 u104 104),Z2790,Z2790⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3875,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),(R Z5183 u56 56),(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨Z2126,Z6391,Z2126,Z2126⟩,⟨(R u57 Z2956 57),(R (R Z7516 u46 46) u110 110),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u27 Z528 27),Z4268,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1447,(R Z5457 u22 22),Z1447,Z1447⟩,⟨Z2385,(R Z6791 u80 80),Z2385,Z2385⟩,⟨Z3237,(R (R Z7811 u104 104) u128 128),Z3237,Z3237⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4532,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u91 Z1584 91),Z5773,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2580 116),(R (R (R Z7010 u46 46) u104 104) u110 110),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3724,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z985,(R Z5069 u56 56),Z985,Z985⟩,⟨(R u101 Z1892 101),Z6194,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2829 u56 56),(R (R Z7364 u46 46) u110 110),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u72 Z335 72),Z4076,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1329,Z5247,Z1329,Z1329⟩,⟨(R Z2193 u44 44),Z6564,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7544 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z576,(R Z4332 u22 22),Z576,Z576⟩,⟨Z1500,(R (R Z5490 u22 22) u56 56),Z1500,Z1500⟩,⟨Z2414,(R (R (R Z6857 u46 46) u104 104) u110 110),Z2414,Z2414⟩,Z3277⟩,⟨⟨Z763,Z4596,Z763,Z763⟩,⟨(R u24 Z1623 24),(R Z5970 u80 80),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u116 Z2623 116),(R Z7071 u80 80),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3791,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R Z5098 u22 22) u56 56),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u37 Z1960 37),(R (R Z6270 u46 46) u110 110),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2914 57),(R Z7406 u80 80),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z455,Z4144,Z455,Z455⟩,⟨(R u91 Z1380 91),(R Z5325 u22 22),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2258 108),(R (R (R Z6606 u46 46) u104 104) u110 110),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z3118 57),(R (R (R Z7722 u46 46) u110 110) u128 128),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z624,Z4404,Z624,Z624⟩,⟨Z1529,Z5529,Z1529,Z1529⟩,⟨Z2444,Z6915,Z2444,Z2444⟩,Z3339⟩,⟨⟨Z789,Z4656,Z789,Z789⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6018,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2686 116),(R (R Z7158 u46 46) u110 110),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z903,Z4732,Z903,Z903⟩,⟨Z1812,(R Z6070 u104 104),Z1812,Z1812⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7238,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u72 Z179 72),Z3854,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u24 Z1155 24),Z5141,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z6338 u80 80),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2944 121),(R (R (R Z7467 u80 80) u104 104) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z499,Z4226,Z499,Z499⟩,⟨(R u27 Z1401 27),(R Z5431 u22 22),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2290 37),Z6755,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z3206 u128 128),(R (R (R Z7786 u46 46) u110 110) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z679,Z4488,Z679,Z679⟩,⟨Z1551,Z5695,Z1551,Z1551⟩,⟨(R Z2562 u52 52),(R Z6958 u128 128),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3690,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u27 Z941 27),Z4997,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u116 Z1854 116),Z6126,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2796,(R (R Z7280 u46 46) u110 110),Z2796,Z2796⟩⟩,⟨⟨(R u72 Z287 72),Z3880,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R Z5193 u22 22),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨(R (R Z2143 u44 44) u46 46),(R (R Z6510 u46 46) u110 110),(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨(R u121 Z2976 121),Z7526,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4284,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u21 Z1456 21),(R (R Z5469 u22 22) u56 56),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2392,(R (R Z6800 u46 46) u110 110),Z2392,Z2392⟩,⟨(R Z3258 u128 128),(R (R Z7834 u46 46) u110 110),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z726,Z4548,Z726,Z726⟩,⟨(R u91 Z1591 91),(R Z5798 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2584,(R (R Z7015 u104 104) u128 128),Z2584,Z2584⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3754,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1000 24),Z5076,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u101 Z1896 101),(R Z6202 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2837,(R (R (R Z7371 u46 46) u104 104) u110 110),Z2837,Z2837⟩⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),Z4096,(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨Z1347,Z5266,Z1347,Z1347⟩,⟨(R u108 Z2198 108),(R (R Z6578 u46 46) u110 110),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3052,(R (R Z7555 u46 46) u110 110),Z3052,Z3052⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4356 u22 22) u56 56),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1506,(R Z5497 u22 22),Z1506,Z1506⟩,⟨Z2420,(R (R Z6871 u46 46) u110 110),Z2420,Z2420⟩,(R Z3288 u56 56)⟩,⟨⟨Z768,Z4612,Z768,Z768⟩,⟨(R (R Z1654 u88 88) u128 128),Z5993,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2639,(R (R Z7081 u80 80) u128 128),Z2639,Z2639⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5103,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1970 37),(R Z6294 u80 80),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2923 57),(R Z7435 u80 80),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z465,Z4160,Z465,Z465⟩,⟨(R u91 Z1384 91),(R Z5348 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2262 108),(R Z6612 u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3138 121),(R Z7740 u128 128),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4420,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1535,(R Z5562 u56 56),Z1535,Z1535⟩,⟨(R (R (R (R Z2485 u80 80) u104 104) u110 110) u128 128),(R (R Z6926 u46 46) u110 110),(R (R (R (R Z2485 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2485 u80 80) u104 104) u110 110) u128 128)⟩,Z3353⟩,⟨⟨(R Z798 u8 8),Z4670,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1735 u38 38),Z6035,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2690 116),Z7165,(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z918,Z4925,Z918,Z918⟩,⟨Z1817,(R (R Z6078 u46 46) u110 110),Z1817,Z1817⟩,⟨(R u101 Z2738 101),Z7255,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u72 Z186 72),Z3861,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u21 Z1164 21),Z5156,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u57 Z2076 57),Z6368,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2948 57),(R (R (R (R Z7478 u46 46) u80 80) u110 110) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z506,Z4244,Z506,Z506⟩,⟨(R u91 Z1421 91),(R Z5441 u22 22),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2299 u46 46),Z6770,(R Z2299 u46 46),(R Z2299 u46 46)⟩,⟨(R (R Z3210 u110 110) u128 128),Z7794,(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨Z688,Z4502,Z688,Z688⟩,⟨(R u27 Z1559 27),(R Z5713 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2567 u52 52),(R (R Z6995 u46 46) u110 110),(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3707,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z967 91),Z5010,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R Z6145 u46 46) u110 110),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2801,(R (R Z7299 u80 80) u104 104),Z2801,Z2801⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3891,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5215 u22 22),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2157 108),(R Z6538 u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2980 121),(R (R Z7533 u46 46) u110 110),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4300 u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1476,(R Z5473 u22 22),Z1476,Z1476⟩,⟨Z2401,(R Z6840 u104 104),Z2401,Z2401⟩,⟨Z3263,(R (R (R Z7841 u46 46) u110 110) u128 128),Z3263,Z3263⟩⟩,⟨⟨Z733,Z4564,Z733,Z733⟩,⟨(R u91 Z1598 91),(R Z5847 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2594,(R (R (R Z7026 u46 46) u110 110) u128 128),Z2594,Z2594⟩,Z3470⟩⟩,⟨⟨⟨Z88,Z3775,Z88,Z88⟩,⟨Z1018,(R Z5089 u22 22),Z1018,Z1018⟩,⟨(R u101 Z1901 101),Z6222,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2841,(R (R Z7383 u46 46) u110 110),Z2841,Z2841⟩⟩,⟨⟨(R u1 Z408 1),Z4116,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1355,(R Z5313 u22 22),Z1355,Z1355⟩,⟨Z2222,Z6583,Z2222,Z2222⟩,⟨(R (R Z3077 u44 44) u52 52),Z7688,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u108 Z595 108),Z4372,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1513,(R (R Z5505 u22 22) u56 56),Z1513,Z1513⟩,⟨Z2429,Z6876,Z2429,Z2429⟩,Z3319⟩,⟨⟨(R Z773 u80 80),Z4624,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z5998 u104 104),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u116 Z2677 116),Z7118,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3818,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1141,(R Z5111 u56 56),Z1141,Z1141⟩,⟨(R u37 Z1974 37),(R Z6311 u80 80),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2930 121),(R Z7451 u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z478,(R Z4176 u56 56),Z478,Z478⟩,⟨(R u91 Z1389 91),(R Z5369 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2266 108),(R (R Z6664 u46 46) u110 110),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3149 121),(R (R Z7757 u46 46) u110 110),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z647,Z4436,Z647,Z647⟩,⟨Z1539,Z5590,Z1539,Z1539⟩,⟨(R u121 Z2519 121),(R Z6935 u80 80),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3372⟩,⟨⟨(R Z803 u8 8),Z4684,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1760,(R Z6042 u80 80),Z1760,Z1760⟩,⟨(R u116 Z2694 116),(R (R Z7182 u46 46) u110 110),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3593,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z859 65),Z4704,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1771,Z6048,Z1771,Z1771⟩,⟨(R u116 Z2699 116),(R (R (R Z7196 u46 46) u80 80) u110 110),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R Z163 u8 8),Z3830,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1147 u88 88),Z5131,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u101 Z1999 101),(R (R Z6318 u80 80) u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2936 121),(R Z7458 u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z484,(R Z4196 u22 22),Z484,Z484⟩,⟨Z1394,(R Z5413 u56 56),Z1394,Z1394⟩,⟨(R u108 Z2271 108),(R (R (R Z6672 u46 46) u110 110) u128 128),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3173,(R (R (R Z7770 u46 46) u104 104) u110 110),Z3173,Z3173⟩⟩,⟨⟨Z670,Z4460,Z670,Z670⟩,⟨Z1544,Z5616,Z1544,Z1544⟩,⟨Z2547,(R Z6941 u80 80),Z2547,Z2547⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3658,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z930,(R Z4964 u22 22),Z930,Z930⟩,⟨Z1831,Z6092,Z1831,Z1831⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z7263,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩⟩,⟨⟨Z247,Z3868,Z247,Z247⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z5174 u56 56),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u121 Z2106 121),(R (R Z6378 u46 46) u110 110),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2953 57),(R (R Z7488 u80 80) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z511,(R Z4256 u22 22),Z511,Z511⟩,⟨(R u91 Z1426 91),(R Z5452 u22 22),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2322 101),(R (R Z6785 u80 80) u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3225,(R (R (R (R Z7807 u46 46) u104 104) u110 110) u128 128),Z3225,Z3225⟩⟩,⟨⟨Z703,Z4520,Z703,Z703⟩,⟨(R u27 Z1570 27),Z5760,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2577,Z7004,Z2577,Z2577⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z979 91),Z5062,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1889 101),(R Z6174 u80 80),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2806,Z7343,Z2806,Z2806⟩⟩,⟨⟨(R u72 Z332 72),Z4068,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5231 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2181,Z6550,Z2181,Z2181⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7540 u46 46) u104 104) u110 110),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z566,(R Z4320 u22 22),Z566,Z566⟩,⟨Z1496,(R Z5481 u22 22),Z1496,Z1496⟩,⟨Z2408,Z6851,Z2408,Z2408⟩,Z3271⟩,⟨⟨Z747,Z4584,Z747,Z747⟩,⟨(R u24 Z1620 24),Z5961,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R Z2618 u52 52),(R (R Z7047 u46 46) u110 110),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3784,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u116 Z1031 116),(R Z5095 u22 22),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1941 101),Z6254,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2858,(R Z7402 u80 80),Z2858,Z2858⟩⟩,⟨⟨(R u65 Z437 65),(R Z4132 u22 22),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1377 27),(R Z5320 u22 22),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2255 108),(R Z6598 u128 128),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z3111 57),(R (R Z7718 u46 46) u110 110),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z612 u80 80),Z4392,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1526 u22 22),Z5510,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2434,Z6907,Z2434,Z2434⟩,Z3327⟩,⟨⟨Z781,Z4646,Z781,Z781⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6007 u46 46) u110 110),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2683 116),(R (R Z7139 u46 46) u110 110),(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3602,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z883,(R Z4720 u56 56),Z883,Z883⟩,⟨Z1787,Z6067,Z1787,Z1787⟩,⟨(R u37 Z2714 37),Z7206,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u72 Z172 72),Z3839,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z5135,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R (R Z6326 u46 46) u80 80) u110 110),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2941 121),(R (R Z7463 u80 80) u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z491,Z4220,Z491,Z491⟩,⟨(R u27 Z1398 27),(R Z5421 u22 22),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2275 108),(R (R Z6742 u46 46) u110 110),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3193,(R (R Z7782 u46 46) u110 110),Z3193,Z3193⟩⟩,⟨⟨Z674,Z4476,Z674,Z674⟩,⟨Z1548,Z5684,Z1548,Z1548⟩,⟨Z2559,(R (R Z6953 u46 46) u110 110),Z2559,Z2559⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3668,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z934,Z4993,Z934,Z934⟩,⟨Z1848,Z6106,Z1848,Z1848⟩,⟨Z2792,(R Z7270 u104 104),Z2792,Z2792⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3876,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R (R u24 (R Z1223 u22 22) 24) u56 56),(R Z5188 u56 56),(R (R u24 (R Z1223 u22 22) 24) u56 56),(R (R u24 (R Z1223 u22 22) 24) u56 56)⟩,⟨Z2137,Z6394,Z2137,Z2137⟩,⟨(R u121 Z2973 121),Z7522,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4272,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u21 Z1449 21),(R (R Z5460 u22 22) u56 56),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2386,(R (R Z6792 u80 80) u128 128),Z2386,Z2386⟩,⟨Z3251,(R Z7815 u104 104),Z3251,Z3251⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4536,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u91 Z1585 91),Z5778,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2581 116),(R Z7011 u104 104),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3739,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z989,Z5072,Z989,Z989⟩,⟨(R u101 Z1893 101),Z6198,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2830 u56 56),Z7365,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z352,Z4080,Z352,Z352⟩,⟨Z1330,Z5251,Z1330,Z1330⟩,⟨(R Z2194 u44 44),(R Z6570 u104 104),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7545 u104 104) u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z577,(R Z4336 u22 22),Z577,Z577⟩,⟨Z1501,(R Z5491 u22 22),Z1501,Z1501⟩,⟨Z2415,(R Z6858 u104 104),Z2415,Z2415⟩,Z3280⟩,⟨⟨Z764,Z4600,Z764,Z764⟩,⟨(R u24 Z1626 24),Z5974,(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨(R u116 Z2626 116),(R (R (R Z7076 u46 46) u80 80) u110 110),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3792,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z5099 u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u37 Z1961 37),Z6282,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2915 57),(R Z7408 u80 80),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z459,Z4148,Z459,Z459⟩,⟨(R u91 Z1381 91),(R Z5326 u22 22),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2259 108),(R (R (R Z6607 u46 46) u104 104) u110 110),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3132 121),(R (R Z7735 u46 46) u110 110),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z628,(R Z4408 u56 56),Z628,Z628⟩,⟨Z1531,Z5536,Z1531,Z1531⟩,⟨Z2445,(R Z6917 u80 80),Z2445,Z2445⟩,Z3341⟩,⟨⟨Z790,(R Z4660 u56 56),Z790,Z790⟩,⟨Z1712,Z6022,Z1712,Z1712⟩,⟨(R u116 Z2687 116),(R (R Z7160 u46 46) u110 110),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z904 u22 22),Z4905,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1813,(R Z6071 u104 104),Z1813,Z1813⟩,⟨(R u101 Z2729 101),(R (R Z7242 u46 46) u110 110),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u72 Z180 72),Z3858,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u24 Z1156 24),(R Z5144 u56 56),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u57 Z2067 57),Z6358,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2945 121),(R (R (R Z7474 u46 46) u80 80) u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z500,Z4228,Z500,Z500⟩,⟨(R u27 Z1402 27),(R Z5432 u22 22),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2291 37),(R Z6756 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R (R Z3207 u110 110) u128 128),Z7788,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨Z682,Z4492,Z682,Z682⟩,⟨Z1552,Z5699,Z1552,Z1552⟩,⟨(R Z2563 u52 52),Z6982,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3691,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u27 Z945 27),Z4999,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6130,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2797,(R (R Z7281 u46 46) u110 110),Z2797,Z2797⟩⟩,⟨⟨(R u72 Z289 72),Z3881,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1254,(R Z5208 u22 22),Z1254,Z1254⟩,⟨(R u108 Z2145 108),Z6526,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2977 121),Z7529,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4288,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1457,(R Z5470 u22 22),Z1457,Z1457⟩,⟨Z2394,Z6829,Z2394,Z2394⟩,⟨(R Z3259 u128 128),(R (R Z7835 u46 46) u110 110),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z728,Z4552,Z728,Z728⟩,⟨(R u91 Z1592 91),(R Z5819 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2586,(R (R Z7022 u46 46) u110 110),Z2586,Z2586⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1001 24),Z5077,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u101 Z1897 101),(R Z6203 u104 104),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2838,(R Z7374 u104 104),Z2838,Z2838⟩⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),Z4100,(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨Z1350,Z5276,Z1350,Z1350⟩,⟨(R u108 Z2201 108),(R (R Z6579 u46 46) u110 110),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R (R Z7556 u46 46) u110 110) u128 128),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4360 u22 22),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1507,(R Z5498 u22 22),Z1507,Z1507⟩,⟨Z2424,(R (R Z6872 u46 46) u110 110),Z2424,Z2424⟩,(R Z3289 u56 56)⟩,⟨⟨Z770,Z4616,Z770,Z770⟩,⟨(R (R Z1655 u80 80) u128 128),Z5994,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2646,Z7086,Z2646,Z2646⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3814,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1138,Z5104,Z1138,Z1138⟩,⟨(R u37 Z1971 37),(R Z6306 u80 80),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2924 57),(R (R (R Z7438 u46 46) u80 80) u110 110),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z471,Z4164,Z471,Z471⟩,⟨(R u91 Z1385 91),Z5352,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2263 108),(R Z6620 u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3142 121),(R (R (R Z7742 u46 46) u104 104) u110 110),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4424,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1536,(R Z5568 u56 56),Z1536,Z1536⟩,⟨Z2488,Z6929,Z2488,Z2488⟩,Z3355⟩,⟨⟨(R Z799 u8 8),Z4672,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1737 u38 38),Z6037,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2691 116),(R Z7171 u128 128),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z920,(R Z4937 u22 22),Z920,Z920⟩,⟨Z1818,(R (R Z6079 u46 46) u110 110),Z1818,Z1818⟩,⟨(R u101 Z2740 101),(R Z7257 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z191,Z3862,Z191,Z191⟩,⟨Z1193,(R Z5161 u56 56),Z1193,Z1193⟩,⟨(R u121 Z2093 121),(R Z6369 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2949 57),(R Z7480 u80 80),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z507,Z4248,Z507,Z507⟩,⟨(R u91 Z1422 91),(R Z5443 u22 22),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2313 101),(R (R Z6773 u46 46) u110 110),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3211,(R Z7795 u128 128),Z3211,Z3211⟩⟩,⟨⟨(R Z694 u46 46),Z4504,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u27 Z1560 27),Z5723,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2568 116),Z6996,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z970 91),Z5020,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1879 37),(R (R Z6146 u46 46) u110 110),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2802,(R (R (R Z7301 u46 46) u80 80) u110 110),Z2802,Z2802⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4052,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5219 u22 22),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2158 108),(R (R Z6545 u46 46) u110 110),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2981 121),Z7534,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4304,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1477,(R Z5475 u22 22),Z1477,Z1477⟩,⟨Z2403,(R (R Z6842 u46 46) u110 110),Z2403,Z2403⟩,⟨Z3265,(R (R (R Z7842 u46 46) u110 110) u128 128),Z3265,Z3265⟩⟩,⟨⟨Z734,Z4568,Z734,Z734⟩,⟨Z1606,(R Z5848 u56 56),Z1606,Z1606⟩,⟨Z2606,Z7028,Z2606,Z2606⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3776,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u116 Z1019 116),(R Z5090 u22 22),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1902 101),Z6224,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2850,(R (R Z7385 u46 46) u110 110),Z2850,Z2850⟩⟩,⟨⟨(R u1 Z411 1),Z4120,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1356,(R Z5315 u22 22),Z1356,Z1356⟩,⟨(R u108 Z2250 108),Z6589,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R Z7691 u46 46) u110 110),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u108 Z600 108),Z4376,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1516,(R Z5506 u22 22),Z1516,Z1516⟩,⟨Z2430,Z6881,Z2430,Z2430⟩,Z3321⟩,⟨⟨(R Z774 u80 80),Z4628,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1659,(R Z5999 u104 104),Z1659,Z1659⟩,⟨(R u116 Z2678 116),(R (R Z7122 u46 46) u110 110),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3525⟩⟩,⟨⟨⟨Z141,Z3820,Z141,Z141⟩,⟨(R (R Z1142 u85 85) u88 88),Z5115,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u101 Z1995 101),(R Z6312 u80 80),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2931 121),(R (R Z7452 u80 80) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z480,Z4180,Z480,Z480⟩,⟨(R u91 Z1390 91),Z5381,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2267 108),(R (R Z6665 u46 46) u110 110),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3150 121),(R (R (R Z7758 u46 46) u110 110) u128 128),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z665,Z4444,Z665,Z665⟩,⟨Z1540,Z5591,Z1540,Z1540⟩,⟨(R u121 Z2523 121),(R Z6936 u80 80),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3373⟩,⟨⟨Z830,Z4688,Z830,Z830⟩,⟨Z1761,(R Z6043 u80 80),Z1761,Z1761⟩,⟨(R u116 Z2695 116),(R Z7191 u80 80),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3578⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30283 ok30283)
