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
private def s37887 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539285) (lf 57349) (lf 57349)) (node (lf 55528894275619) (lf 1008900884195442732) (lf 55528894275619) (lf 55528894275619)) (node (lf 35738221944865) (lf 1112477078286237708) (lf 35738221944865) (lf 35738221944865)) (node (lf 1957999) (lf 720654011073822734) (lf 1957999) (lf 1957999))) (node (node (lf 918828892453707908) (lf 3539327) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 26941055082509) (lf 9297996766251510611992) (lf 26941055082509) (lf 26941055082509)) (node (lf 184724396580936) (lf 87964957171744) (lf 184724396580936) (lf 184724396580936)) (node (lf 16443547829) (lf 1071941381092048922) (lf 16443547829) (lf 16443547829))) (node (node (lf 12416458905) (lf 878304193193394216) (lf 12416458905) (lf 12416458905)) (node (lf 132503030849681) (lf 864776895194464284) (lf 132503030849681) (lf 132503030849681)) (node (lf 12839366271999406669852) (lf 12013142076) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70927023841345) (lf 8707854084876131860516) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 105014166282395) (lf 16107724872) (lf 105014166282395) (lf 105014166282395)) (node (lf 12416622761) (lf 9150620980841263448104) (lf 12416622761) (lf 12416622761)) (node (lf 16443547813) (lf 8707502790911056789516) (lf 16443547813) (lf 16443547813)) (lf 3457321))) (node (node (node (lf 1597603) (lf 3440993) (lf 1597603) (lf 1597603)) (node (lf 8412526040113757855906) (lf 105562780532800) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1859779) (lf 135799081926668) (lf 1859779) (lf 1859779)) (node (lf 9372026984762366017710) (lf 8117360104038119899150) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 9731956877) (lf 126456924602470) (lf 9731956877) (lf 9731956877)) (node (lf 97318390243469) (lf 9150296715071022415900) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544308438262509879364) (lf 87969520574496) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2039993) (lf 792721499374354464) (lf 2039993) (lf 2039993))) (node (node (lf 837756402579759250) (lf 954870334929666092) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1466419) (lf 9371954881531346681884) (lf 1466419) (lf 1466419)) (node (lf 9298167940976811278492) (lf 129749620391987) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3326211) (lf 96765613735984) (lf 3326211) (lf 3326211))) (node (node (lf 53328528793629) (lf 1135024766928781398) (lf 53328528793629) (lf 53328528793629)) (node (lf 1126004372998078618) (lf 9298113870836938735660) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16712081637) (lf 8707583855704349605900) (lf 16712081637) (lf 16712081637)) (lf 3359031))) (node (node (node (lf 188423) (lf 3244397) (lf 188423) (lf 188423)) (node (lf 15503515783) (lf 6862891440528599253016) (lf 15503515783) (lf 15503515783)) (node (lf 647179) (lf 806234502782550030) (lf 647179) (lf 647179)) (node (lf 2023669) (lf 1071934784022380558) (lf 2023669) (lf 2023669))) (node (node (lf 10403111059) (lf 1135014318682636312) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 1080958479038251036) (lf 11879702695) (lf 11879702695)) (node (lf 16711852185) (lf 1062947929356861476) (lf 16711852185) (lf 16711852185)) (node (lf 2072701) (lf 1071944679626932256) (lf 2072701) (lf 2072701))) (node (node (lf 2214830093) (lf 878307492533633076) (lf 2214830093) (lf 2214830093)) (node (lf 134152768102578) (lf 6641602572536254922782) (lf 134152768102578) (lf 134152768102578)) (node (lf 70925010313249) (lf 129749620490291) (lf 70925010313249) (lf 70925010313249)) (node (lf 3178773) (lf 130849266335804) (lf 3178773) (lf 3178773))) (node (node (lf 123708011454623) (lf 1144040762276560998) (lf 123708011454623) (lf 123708011454623)) (node (lf 33538661785629) (lf 864790089333997620) (lf 33538661785629) (lf 33538661785629)) (node (lf 13355992209000642732130) (lf 8781442889593360089100) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3309885))) (node (node (node (lf 106507) (lf 3252619) (lf 106507) (lf 106507)) (node (lf 12416524453) (lf 8264898033328603856920) (lf 12416524453) (lf 12416524453)) (node (lf 15906480269) (lf 98415821193230) (lf 15906480269) (lf 15906480269)) (node (lf 8121131109) (lf 738675006653104154) (lf 8121131109) (lf 8121131109))) (node (node (lf 1677910023) (lf 1135014318951071772) (lf 1677910023) (lf 1677910023)) (node (lf 26941189365801) (lf 810733699665920028) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832853203) (lf 990888681219186736) (lf 14832853203) (lf 14832853203)) (node (lf 139105000128732) (lf 8781442902787499622436) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 990879889489084556) (lf 1144021520219095098) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 2023615) (lf 6641611585233067819048) (lf 2023615) (lf 2023615)) (node (lf 59930162520133) (lf 1071977664975962163) (lf 59930162520133) (lf 59930162520133)) (node (lf 3490077) (lf 129750962896964) (lf 3490077) (lf 3490077))) (node (node (lf 8265006124671490523280) (lf 864776900026302492) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 8523341883) (lf 1080987068756918336) (lf 8523341883) (lf 8523341883)) (node (lf 1639370194860933164) (lf 76974404534284) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3227975)))) (node (node (node (node (lf 155655) (lf 3473751) (lf 155655) (lf 155655)) (node (lf 55528894308389) (lf 864786795630952494) (lf 55528894308389) (lf 55528894308389)) (node (lf 70922862469153) (lf 1112479277309526028) (lf 70922862469153) (lf 70922862469153)) (node (lf 13503584176538449985582) (lf 720654014295048206) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 9961593105863866925062) (lf 107212853870620) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 59926672416781) (lf 8486529178191163850776) (lf 59926672416781) (lf 59926672416781)) (node (lf 6107586579) (lf 98417028661280) (lf 6107586579) (lf 6107586579)) (node (lf 1040503) (lf 1071941381092147226) (lf 1040503) (lf 1040503))) (node (node (lf 32437673631771) (lf 963877533915988008) (lf 32437673631771) (lf 32437673631771)) (node (lf 106114751766673) (lf 9150449837458353291292) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510733455517) (lf 120958292295740) (lf 121510733455517) (lf 121510733455517)) (node (lf 70926889590881) (lf 1062939680603734052) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 105014166282383) (lf 963886881576763476) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953526425) (lf 810742495758942252) (lf 12953526425) (lf 12953526425)) (node (lf 7449927779) (lf 6051225687487578062860) (lf 7449927779) (lf 7449927779)) (lf 3359023))) (node (node (node (lf 2483134469) (lf 3391845) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113757855876) (lf 1135012668878323776) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1459212463588810756) (lf 1112510063635562508) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 9372022478413690945710) (lf 78069889466382) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 11879456911) (lf 139651064135806) (lf 11879456911) (lf 11879456911)) (node (lf 1062946280693858444) (lf 8264898035527627112476) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1761367) (lf 1112485875990003748) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 8707655924293503942688) (lf 8389615675) (lf 8389615675))) (node (node (lf 981886983952621714) (lf 1135014320024813612) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 417811) (lf 9298185919634883772444) (lf 417811) (lf 417811)) (node (lf 17114603679) (lf 130849266237491) (lf 17114603679) (lf 17114603679)) (node (lf 3178765) (lf 96765613834288) (lf 3178765) (lf 3178765))) (node (node (lf 53330676293661) (lf 131956429316192) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723839311931) (lf 8412553062806469427246) (lf 68723839311931) (lf 68723839311931)) (node (lf 136355549855972) (lf 738667308729532428) (lf 136355549855972) (lf 136355549855972)) (lf 3506487))) (node (node (node (lf 1368199) (lf 3162479) (lf 1368199) (lf 1368199)) (node (lf 31339370061861) (lf 8486204919017992585240) (lf 31339370061861) (lf 31339370061861)) (node (lf 1679555) (lf 98415820636174) (lf 1679555) (lf 1679555)) (node (lf 2056439) (lf 990869991937769486) (lf 2056439) (lf 2056439))) (node (node (lf 5704458259) (lf 878300893853155356) (lf 5704458259) (lf 5704458259)) (node (lf 105015240155279) (lf 6862972507520915324956) (lf 105015240155279) (lf 105015240155279)) (node (lf 1117015867253227672) (lf 90168544387108) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 68727731888189) (lf 1071944679627030560) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 51129505521677) (lf 1026927929504596020) (lf 51129505521677) (lf 51129505521677)) (node (lf 516119) (lf 7084360459103108497438) (lf 516119) (lf 516119)) (node (lf 1585337444088905760) (lf 130849266335795) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 3293461) (lf 120954869743676) (lf 3293461) (lf 3293461))) (node (node (lf 106113677893777) (lf 1135043458626453624) (lf 106113677893777) (lf 106113677893777)) (node (lf 95509714830349899919687724) (lf 131953475518516) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1941739) (lf 990868890009960460) (lf 1941739) (lf 1941739)) (lf 3408193))) (node (node (node (lf 1206980094170578948) (lf 3473785) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1450153) (lf 6862972505321892069400) (lf 1450153) (lf 1450153)) (node (lf 7449747535) (lf 98416625942554) (lf 7449747535) (lf 7449747535)) (node (lf 8389566549) (lf 792718201376342042) (lf 8389566549) (lf 8389566549))) (node (node (lf 10268893331) (lf 878300893987373086) (lf 10268893331) (lf 10268893331)) (node (lf 11215908654132681343016) (lf 8412526031313100505116) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 2056411) (lf 1062947930162167856) (lf 2056411) (lf 2056411)) (node (lf 2089087) (lf 1062939679261163556) (lf 2089087) (lf 2089087))) (node (node (lf 120957017759884) (lf 1008913531800387648) (lf 120957017759884) (lf 120957017759884)) (node (lf 1515577) (lf 810740296735686696) (lf 1515577) (lf 1515577)) (node (lf 59930162274341) (lf 120958292590684) (lf 59930162274341) (lf 59930162274341)) (node (lf 3178785) (lf 120954869743696) (lf 3178785) (lf 3178785))) (node (node (lf 10699552943005363372067) (lf 131951865495580) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 12953575583) (lf 1135039060378615872) (lf 12953575583) (lf 12953575583)) (node (lf 139104127639725) (lf 8781713105571002810380) (lf 139104127639725) (lf 139104127639725)) (lf 3260747)))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 1204357) (lf 1204357)) (node (lf 88255274414894044227608610) (lf 98965710766132) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115288670369) (lf 76969840893964) (lf 106115288670369) (lf 106115288670369)) (node (lf 140203907735783) (lf 738668409583337486) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 113810124972175) (lf 107214061830190) (lf 113810124972175) (lf 113810124972175)) (node (lf 59927477723149) (lf 6346391615862070296604) (lf 59927477723149) (lf 59927477723149)) (node (lf 1744981) (lf 87968916832288) (lf 1744981) (lf 1744981)) (node (lf 2089207) (lf 6493992592248802672672) (lf 2089207) (lf 2089207))) (node (node (lf 85232590957989897477251082) (lf 131954482937896) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 132504104607913) (lf 8412670146501176623132) (lf 132504104607913) (lf 132504104607913)) (node (lf 139103322218653) (lf 12013535292) (lf 139103322218653) (lf 139103322218653)) (node (lf 14167680482238421467232) (lf 990888681219260464) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 105014032031887) (lf 131955624009812) (lf 105014032031887) (lf 105014032031887)) (node (lf 1531963) (lf 8264979109117012951084) (lf 1531963) (lf 1531963)) (node (lf 16040911015) (lf 8117261023746805940236) (lf 16040911015) (lf 16040911015)) (lf 3178801))) (node (node (node (lf 4630814725) (lf 3408231) (lf 4630814725) (lf 4630814725)) (node (lf 3154436131) (lf 16107307080) (lf 3154436131) (lf 3154436131)) (node (lf 6912925769) (lf 1112518859728715788) (lf 6912925769) (lf 6912925769)) (node (lf 16175177905) (lf 78073915998222) (lf 16175177905) (lf 16175177905))) (node (node (lf 97317584773261) (lf 878304192119652376) (lf 97317584773261) (lf 97317584773261)) (node (lf 34637904994319) (lf 9297915703657241051164) (lf 34637904994319) (lf 34637904994319)) (node (lf 15101255893) (lf 90164517298212) (lf 15101255893) (lf 15101255893)) (node (lf 8255135803) (lf 87966299422752) (lf 8255135803) (lf 8255135803))) (node (node (lf 33537319477275) (lf 954870335063883822) (lf 33537319477275) (lf 33537319477275)) (node (lf 1466515) (lf 1135039057962696732) (lf 1466515) (lf 1466515)) (node (lf 1008926177661403294) (lf 8590491699) (lf 1008926177661403294) (lf 1008926177661403294)) (node (lf 3293453) (lf 1062946277673500720) (lf 3293453) (lf 3293453))) (node (node (lf 10625756967207516225564) (lf 1035953271707844708) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 33539064438813) (lf 8486529190285791756334) (lf 33539064438813) (lf 33539064438813)) (node (lf 136355549855912) (lf 8707601870102859120652) (lf 136355549855912) (lf 136355549855912)) (lf 3440955))) (node (node (node (lf 11342585989) (lf 3342703) (lf 11342585989) (lf 11342585989)) (node (lf 1333096279248805926) (lf 6198817661073102192664) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 1794255) (lf 98415820800014) (lf 1794255) (lf 1794255)) (node (lf 2056403) (lf 720660606801412122) (lf 2056403) (lf 2056403))) (node (node (lf 5704687645) (lf 954870333855924252) (lf 5704687645) (lf 5704687645)) (node (lf 16040452263) (lf 8264925057125391384604) (lf 16040452263) (lf 16040452263)) (node (lf 1794139) (lf 96761587064880) (lf 1794139) (lf 1794139)) (node (lf 70926889361469) (lf 8781713116566119088160) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 6241624093) (lf 1144021519816441908) (lf 6241624093) (lf 6241624093)) (node (lf 1515687) (lf 9150395795362336374814) (lf 1515687) (lf 1515687)) (node (lf 15101304993) (lf 8590590003) (lf 15101304993) (lf 15101304993)) (node (lf 3473689) (lf 120952453726276) (lf 3473689) (lf 3473689))) (node (node (lf 123705863905425) (lf 1026904287588679704) (lf 123705863905425) (lf 123705863905425)) (node (lf 95509714830349899516968988) (lf 8265006138411358617658) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1925347) (lf 76971183210508) (lf 1925347) (lf 1925347)) (lf 3178821))) (node (node (node (lf 95118293082253) (lf 3219847) (lf 95118293082253) (lf 95118293082253)) (node (lf 12550774947) (lf 8412526029114077249560) (lf 12550774947) (lf 12550774947)) (node (lf 7449731087) (lf 1062947928685772826) (lf 7449731087) (lf 7449731087)) (node (lf 16980582645) (lf 84666959233050) (lf 16980582645) (lf 16980582645))) (node (node (lf 7895918115861830975622) (lf 1026927928028200990) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1369129474381430824) (lf 7084387479601361141788) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 68725987057755) (lf 96765613596720) (lf 68725987057755) (lf 68725987057755)) (node (lf 14093889002893577470014) (lf 990882084149559332) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 18144022421519) (lf 1116999922857476160) (lf 18144022421519) (lf 18144022421519)) (node (lf 8120639541) (lf 9150422822457658785832) (lf 8120639541) (lf 8120639541)) (node (lf 13134568224772871192612) (lf 130850474541107) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3326241) (lf 8781713149551467921500) (lf 3326241) (lf 3326241))) (node (node (lf 1368227) (lf 783713206245113886) (lf 1368227) (lf 1368227)) (node (lf 17114325179) (lf 16576380979) (lf 17114325179) (lf 17114325179)) (node (lf 132507057627309) (lf 6051225688587089690638) (lf 132507057627309) (lf 132507057627309)) (lf 3211601)))) (node (node (node (node (lf 1335431) (lf 3277149) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 864793392700719162) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115624206496) (lf 76973800456204) (lf 106115624206496) (lf 106115624206496)) (node (lf 132507191861423) (lf 738668412804562958) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 927828394321764486) (lf 13087408200) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 15906250925) (lf 8264852999531353325596) (lf 15906250925) (lf 15906250925)) (node (lf 64327672045637) (lf 1112518861070893088) (lf 64327672045637) (lf 64327672045637)) (node (lf 1693423836756623476) (lf 8117306070738196004896) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 120407194837147) (lf 878297596391964716) (lf 120407194837147) (lf 120407194837147)) (node (lf 8855301943827497320616) (lf 8486511165991677591580) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 139103053652125) (lf 120952453627955) (lf 139103053652125) (lf 139103053652125)) (node (lf 3162371) (lf 96762392510512) (lf 3162371) (lf 3162371))) (node (node (lf 7010483411371519295630) (lf 1008923977362178134) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 94905178124558541550665754) (lf 8265006130714777223212) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15504023721) (lf 720652910220017676) (lf 15504023721) (lf 15504023721)) (lf 3391797))) (node (node (node (lf 1105927) (lf 3539303) (lf 1105927) (lf 1105927)) (node (lf 15503532199) (lf 131956428898400) (lf 15503532199) (lf 15503532199)) (node (lf 1468229559387799558) (lf 98415686975500) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 1007699) (lf 1071934784022282254) (lf 1007699) (lf 1007699))) (node (node (lf 221203) (lf 1008913529116033048) (lf 221203) (lf 221203)) (node (lf 61027123585039) (lf 774704902646890524) (lf 61027123585039) (lf 61027123585039)) (node (lf 15101255833) (lf 98417297195044) (lf 15101255833) (lf 15101255833)) (node (lf 17114816731) (lf 87969520648224) (lf 17114816731) (lf 17114816731))) (node (node (lf 6241361947) (lf 1116999921649516590) (lf 6241361947) (lf 6241361947)) (node (lf 4094074917) (lf 6641584558137745408030) (lf 4094074917) (lf 4094074917)) (node (lf 1144034166482518174) (lf 120952453726259) (lf 1144034166482518174) (lf 1144034166482518174)) (node (lf 3244303) (lf 130849266237500) (lf 3244303) (lf 3244303))) (node (node (lf 106113677910173) (lf 1144039662764933220) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738221977629) (lf 8412553066105004310580) (lf 35738221977629) (lf 35738221977629)) (node (lf 7315742819) (lf 792710504794947596) (lf 7315742819) (lf 7315742819)) (lf 3178813))) (node (node (node (lf 92368641507460) (lf 3424627) (lf 92368641507460) (lf 92368641507460)) (node (lf 11879653543) (lf 9150296712871999160344) (lf 11879653543) (lf 11879653543)) (node (lf 1925339) (lf 990869991333789710) (lf 1925339) (lf 1925339)) (node (lf 1728691) (lf 8707583863400931000346) (lf 1728691) (lf 1728691))) (node (node (lf 10182981059645553131524) (lf 1026927927893983260) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 131403384938639) (lf 9297942725255005323292) (lf 131403384938639) (lf 131403384938639)) (node (lf 6107586587) (lf 96762392371248) (lf 6107586587) (lf 6107586587)) (node (lf 139105067180253) (lf 792723698934480932) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506840682651) (lf 1008913531397734458) (lf 121506840682651) (lf 121506840682651)) (node (lf 1466535) (lf 8486529181489698734110) (lf 1466535) (lf 1466535)) (node (lf 6913024035) (lf 1062970465587003443) (lf 6913024035) (lf 6913024035)) (node (lf 3244315) (lf 1062970465587003460) (lf 3244315) (lf 3244315))) (node (node (lf 8264866511433774596240) (lf 774704907478728732) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 4362592287) (lf 1080980471687053376) (lf 4362592287) (lf 4362592287)) (node (lf 59930565189677) (lf 76974404435980) (lf 59930565189677) (lf 59930565189677)) (lf 3293509))) (node (node (node (lf 774704907479523460) (lf 3359103) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 128655344107682) (lf 8264979098121896673304) (lf 128655344107682) (lf 128655344107682)) (node (lf 1513262256791076936) (lf 806234503990509600) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16980549861) (lf 84670985764890) (lf 16980549861) (lf 16980549861))) (node (node (lf 1261038684137005078) (lf 1144021518340046878) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 106114751783081) (lf 8486340029205837201436) (lf 106114751783081) (lf 106114751783081)) (node (lf 53332555767837) (lf 12013043772) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114718399) (lf 990882084149657636) (lf 17114718399) (lf 17114718399))) (node (node (lf 10551816850933027127318) (lf 117660831105096) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 3825541145) (lf 1008898681950765096) (lf 3825541145) (lf 3825541145)) (node (lf 15369789605) (lf 639588116927201292) (lf 15369789605) (lf 15369789605)) (lf 3260709)) (node (node (lf 29139809902627) (lf 131952670801960) (lf 29139809902627) (lf 29139809902627)) (node (lf 1581121) (lf 1112467182681440268) (lf 1581121) (lf 1581121)) (node (lf 8855504637150434525356) (lf 6051252710184853962766) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3342673))))) (node (node (node (node (node (lf 155653) (lf 3359063) (lf 155653) (lf 155653)) (node (lf 29140078370853) (lf 1026915282704957484) (lf 29140078370853) (lf 29140078370853)) (node (lf 70922862567473) (lf 738667308125552652) (lf 70922862567473) (lf 70922862567473)) (node (lf 69826438291503) (lf 8117288046444081840142) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1171471) (lf 3211649) (lf 1171471) (lf 1171471)) (node (lf 59926672416805) (lf 1080969473886257176) (lf 59926672416805) (lf 59926672416805)) (node (lf 5839167571) (lf 98417028595744) (lf 5839167571) (lf 5839167571)) (node (lf 16443416757) (lf 84670985830426) (lf 16443416757) (lf 16443416757))) (node (node (lf 1319065) (lf 878307491728326696) (lf 1319065) (lf 1319065)) (node (lf 106114751766697) (lf 7822284264148849655836) (lf 106114751766697) (lf 106114751766697)) (node (lf 12839492374438441861148) (lf 7986610236) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70927023808609) (lf 8781641061171104284708) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 10805829787) (lf 136352529055816) (lf 10805829787) (lf 10805829787)) (node (lf 12416622745) (lf 7084333445201925619756) (lf 12416622745) (lf 12416622745)) (node (lf 134706081079461) (lf 8781289767206029213708) (lf 134706081079461) (lf 134706081079461)) (lf 3506473))) (node (node (node (lf 873787397950718084) (lf 3490145) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412490009117514285188) (lf 1008911879311720512) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55531042054213) (lf 990868890009886732) (lf 55531042054213) (lf 55531042054213)) (node (lf 8855513644349823500462) (lf 8707655914397899292686) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 88520417992845) (lf 16107724944) (lf 88520417992845) (lf 88520417992845)) (node (lf 130304007577765) (lf 9297870667660967264284) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832804051) (lf 98417029152800) (lf 14832804051) (lf 14832804051)) (node (lf 2056315) (lf 792721499911225376) (lf 2056315) (lf 2056315))) (node (node (lf 981871590655615122) (lf 1008913530458210348) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 434227) (lf 8486529180390187106332) (lf 434227) (lf 434227)) (node (lf 9298154428528259072156) (lf 129754385449028) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3514795) (lf 990888681219424304) (lf 3514795) (lf 3514795))) (node (node (lf 35736342749209) (lf 1144031966183538774) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738222026805) (lf 9298185928430976794668) (lf 35738222026805) (lf 35738222026805)) (node (lf 16175112361) (lf 8781370831999322030092) (lf 16175112361) (lf 16175112361)) (lf 3408183))) (node (node (node (lf 319495) (lf 3260781) (lf 319495) (lf 319495)) (node (lf 8486285992611741450374) (lf 7084252369413516525592) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876635) (lf 792711603165724686) (lf 876635) (lf 876635)) (node (lf 2056437) (lf 78073916162062) (lf 2056437) (lf 2056437))) (node (node (lf 14161240211) (lf 1144021517937393688) (lf 14161240211) (lf 14161240211)) (node (lf 12819243183) (lf 9150359765465805717532) (lf 12819243183) (lf 12819243183)) (node (lf 16711950489) (lf 1071946878650048548) (lf 16711950489) (lf 16711950489)) (node (lf 70926889607277) (lf 87969520713760) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 4093911069) (lf 107214463893556) (lf 4093911069) (lf 4093911069)) (node (lf 1098979476296319140) (lf 1080958479172468766) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 70925010214945) (lf 129754385449040) (lf 70925010214945) (lf 70925010214945)) (node (lf 3195157) (lf 8590590012) (lf 3195157) (lf 3195157))) (node (node (lf 88521223381137) (lf 136355549569144) (lf 88521223381137) (lf 88521223381137)) (node (lf 68723570810909) (lf 8265006135112823734324) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040960235) (lf 792710508821479436) (lf 16040960235) (lf 16040960235)) (lf 3326269))) (node (node (node (lf 122891) (lf 3375481) (lf 122891) (lf 122891)) (node (lf 12416524453) (lf 8486258962213521129496) (lf 12416524453) (lf 12416524453)) (node (lf 129757137707148) (lf 806232304564568090) (lf 129757137707148) (lf 129757137707148)) (node (lf 8121131093) (lf 8117306067439661121562) (lf 8121131093) (lf 8121131093))) (node (node (lf 5838675991) (lf 1144021518205829148) (lf 5838675991) (lf 5838675991)) (node (lf 35737416622125) (lf 7822230220953321111580) (lf 35737416622125) (lf 35737416622125)) (node (lf 16846135515) (lf 990890336124108848) (lf 16846135515) (lf 16846135515)) (node (lf 139105000063196) (lf 90164517371940) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 120957017759898) (lf 107215269199936) (lf 120957017759898) (lf 120957017759898)) (node (lf 1368215) (lf 6862972514117985091624) (lf 1368215) (lf 1368215)) (node (lf 59930162520101) (lf 1071977669606621276) (lf 59930162520101) (lf 59930162520101)) (node (lf 3408159) (lf 130850474541124) (lf 3408159) (lf 3408159))) (node (node (lf 1335331) (lf 85771571232796) (lf 1335331) (lf 1335331)) (node (lf 4228243487) (lf 9298167925027583557696) (lf 4228243487) (lf 4228243487)) (node (lf 1639378441399517228) (lf 8707854071681992327180) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3162443)))) (node (node (node (node (lf 286739) (lf 3490135) (lf 286739) (lf 286739)) (node (lf 55528088969221) (lf 95667175882798) (lf 55528088969221) (lf 55528088969221)) (node (lf 96716463925156082222497824) (lf 792710503654096908) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 13503584176538181550126) (lf 6493992582353198022670) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 9961593105864873598986) (lf 107212988088350) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 33538124849165) (lf 9150620972045170425880) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698586323) (lf 135800424005664) (lf 14698586323) (lf 14698586323)) (node (lf 974951) (lf 84670985928730) (lf 974951) (lf 974951))) (node (node (lf 50031738740763) (lf 1008913530189774888) (lf 50031738740763) (lf 50031738740763)) (node (lf 132504104607917) (lf 9298023790048298139676) (lf 132504104607917) (lf 132504104607917)) (node (lf 139103053766813) (lf 129754385449020) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889590849) (lf 1071946879858491428) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 10805829775) (lf 1008922877850550356) (lf 10805829775) (lf 10805829775)) (node (lf 16711688377) (lf 8264952087519248678956) (lf 16711688377) (lf 16711688377)) (node (lf 7449927719) (lf 693631312455745548) (lf 7449927719) (lf 7449927719)) (lf 3408175))) (node (node (node (lf 4630618117) (lf 3457381) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 116557896908872) (lf 1368103) (lf 1368103)) (node (lf 1459221259681832964) (lf 1062926485121556492) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 16175194349) (lf 78070694772750) (lf 16175194349) (lf 16175194349))) (node (node (lf 97317584773263) (lf 878287699444989976) (lf 97317584773263) (lf 97317584773263)) (node (lf 1433647) (lf 8412471988117571960860) (lf 1433647) (lf 1433647)) (node (lf 1540295949585891350) (lf 90163980427300) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 8523833451) (lf 8781442900588476366880) (lf 8523833451) (lf 8523833451))) (node (node (lf 1286173) (lf 1144021519279570988) (lf 1286173) (lf 1286173)) (node (lf 1482931) (lf 9371972895929856196636) (lf 1482931) (lf 1482931)) (node (lf 17114554583) (lf 130853897093188) (lf 17114554583) (lf 17114554583)) (node (lf 3195149) (lf 8707854091473201627184) (lf 3195149) (lf 3195149))) (node (node (lf 53330676293657) (lf 1117015865977405536) (lf 53330676293657) (lf 53330676293657)) (node (lf 33539064504365) (lf 1080966176827719726) (lf 33539064504365) (lf 33539064504365)) (node (lf 1117024664420122792) (lf 738667309266403340) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3522871))) (node (node (node (lf 10134610055) (lf 3211631) (lf 10134610055) (lf 10134610055)) (node (lf 10920724719606218145828) (lf 1080949682676662296) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1794253) (lf 98415820701710) (lf 1794253) (lf 1794253)) (node (lf 2023651) (lf 1062927585975828494) (lf 2023651) (lf 2023651))) (node (node (lf 3557007385) (lf 878304192388087836) (lf 3557007385) (lf 3557007385)) (node (lf 131404458762415) (lf 7084333436405832597532) (lf 131404458762415) (lf 131404458762415)) (node (lf 136353804877976) (lf 96761050193968) (lf 136353804877976) (lf 136353804877976)) (node (lf 70926889558125) (lf 87969520812064) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 51131384602653) (lf 131954483036212) (lf 51131384602653) (lf 51131384602653)) (node (lf 93696104730989123072213014) (lf 8264952079822667284510) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1843421) (lf 130853897093200) (lf 1843421) (lf 1843421)) (node (lf 3326229) (lf 1071986461069115452) (lf 3326229) (lf 3326229))) (node (node (lf 123705863938193) (lf 1144050657881211000) (lf 123705863938193) (lf 123705863938193)) (node (lf 95509714830349899919687708) (lf 1135006070465953844) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 16040943843) (lf 1062926485121630220) (lf 16040943843) (lf 16040943843)) (lf 3440961))) (node (node (node (lf 1206988890263601156) (lf 3506553) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1515689) (lf 6862999526919656341528) (lf 1515689) (lf 1515689)) (node (lf 5436465167) (lf 98416626008090) (lf 5436465167) (lf 5436465167)) (node (lf 8389566517) (lf 792718202181648410) (lf 8389566517) (lf 8389566517))) (node (node (lf 10671562903) (lf 878307491057238046) (lf 10671562903) (lf 10671562903)) (node (lf 11215908654132681343016) (lf 8486313007608072929308) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1794203) (lf 1112518862144634928) (lf 1794203) (lf 1794203)) (node (lf 70927023825007) (lf 1071946878650122276) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 1302559) (lf 1026927930309902400) (lf 1302559) (lf 1302559)) (node (lf 4362543157) (lf 8486313014205142695976) (lf 4362543157) (lf 4362543157)) (node (lf 64328208785445) (lf 1071986461069115443) (lf 64328208785445) (lf 64328208785445)) (node (lf 3211553) (lf 1071986461069115472) (lf 3211553) (lf 3211553))) (node (node (lf 11208532131) (lf 1116978479159509020) (lf 11208532131) (lf 11208532131)) (node (lf 17114341567) (lf 131956428505160) (lf 17114341567) (lf 17114341567)) (node (lf 139104396091621) (lf 1062926486464200716) (lf 139104396091621) (lf 139104396091621)) (lf 3293515)))) (node (node (node (node (lf 1335429) (lf 3178845) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 1008905282241953844) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 869299194036617376) (lf 98415686418444) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 132507192058031) (lf 8117306060842591354894) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 113811198713999) (lf 107214464483380) (lf 113811198713999) (lf 113811198713999)) (node (lf 11068316686594672459788) (lf 6420178592157042720796) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 51132995625029) (lf 135800424103968) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023655) (lf 738678303845810208) (lf 2023655) (lf 2023655))) (node (node (lf 85232590957988797898440714) (lf 1116999921246863400) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 132503030800529) (lf 9150539909450900865052) (lf 132503030800529) (lf 132503030800529)) (node (lf 139103053717709) (lf 16576938044) (lf 139103053717709) (lf 139103053717709)) (node (lf 14167680482238421467200) (lf 1062946276330930224) (lf 14167680482238421467200) (lf 14167680482238421467200))) (node (node (lf 10671579279) (lf 1117009268907638868) (lf 10671579279) (lf 10671579279)) (node (lf 34638710399003) (lf 9297996777246626889772) (lf 34638710399003) (lf 34638710399003)) (node (lf 1108016365720846502) (lf 8707556834106585333772) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3211569))) (node (node (node (lf 1155205) (lf 3424615) (lf 1155205) (lf 1155205)) (node (lf 3154436103) (lf 136349106503752) (lf 3154436103) (lf 3154436103)) (node (lf 1468229559387799624) (lf 1071933684510515212) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 132507124990128) (lf 78070694838286) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 11879587985) (lf 878307490654584856) (lf 11879587985) (lf 11879587985)) (node (lf 61027123601455) (lf 6641602571436743295004) (lf 61027123601455) (lf 61027123601455)) (node (lf 16711868629) (lf 98417297096740) (lf 16711868629) (lf 16711868629)) (node (lf 17114833147) (lf 990879885126238240) (lf 17114833147) (lf 17114833147))) (node (node (lf 51129505521691) (lf 1008913530592428078) (lf 51129505521691) (lf 51129505521691)) (node (lf 1482805) (lf 9298275991627431346204) (lf 1482805) (lf 1482805)) (node (lf 1144037465285902494) (lf 12013535300) (lf 1144037465285902494) (lf 1144037465285902494)) (node (lf 3326221) (lf 5369266236) (lf 3326221) (lf 3326221))) (node (node (lf 10625756967207516209176) (lf 131956697751652) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723570860077) (lf 9298194936729743179822) (lf 68723570860077) (lf 68723570860077)) (node (lf 136355549839528) (lf 8781388846397831544844) (lf 136355549839528) (lf 136355549839528)) (lf 3473723))) (node (node (node (lf 11342651537) (lf 3482023) (lf 11342651537) (lf 11342651537)) (node (lf 1333096279248805924) (lf 6862900447727854010392) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 1925327) (lf 78073312182286) (lf 1925327) (lf 1925327)) (node (lf 2056371) (lf 720660607338283034) (lf 2056371) (lf 2056371))) (node (node (lf 10182836931263069306884) (lf 963877533110681628) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 12819226767) (lf 8412499009715336232988) (lf 12819226767) (lf 12819226767)) (node (lf 6241869907) (lf 98418102403120) (lf 6241869907) (lf 6241869907)) (node (lf 68727329366109) (lf 1062937481580478496) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51131384569869) (lf 878307492936286266) (lf 51131384569869) (lf 51131384569869)) (node (lf 1515671) (lf 9297969747952281223198) (lf 1515671) (lf 1515671)) (node (lf 6913040483) (lf 12013535312) (lf 6913040483) (lf 6913040483)) (node (lf 3490073) (lf 129749620490308) (lf 3490073) (lf 3490073))) (node (node (lf 123708011454617) (lf 131951597060120) (lf 123708011454617) (lf 123708011454617)) (node (lf 1564735) (lf 9150611983537613340730) (lf 1564735) (lf 1564735)) (node (lf 2056427) (lf 990868890010025996) (lf 2056427) (lf 2056427)) (lf 3195205))) (node (node (node (lf 112710479126669) (lf 3375485) (lf 112710479126669) (lf 112710479126669)) (node (lf 102266259734690) (lf 8486313005409049673752) (lf 102266259734690) (lf 102266259734690)) (node (lf 1958095) (lf 1071941381091909658) (lf 1958095) (lf 1958095)) (node (lf 16712114405) (lf 84667764539418) (lf 16712114405) (lf 16712114405))) (node (node (lf 1253401) (lf 131954482855966) (lf 1253401) (lf 1253401)) (node (lf 1369129474381414440) (lf 7822257242551085383708) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 51133398294557) (lf 98418102894640) (lf 51133398294557) (lf 51133398294557)) (node (lf 14093884496544902529086) (lf 1062939679261229092) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 34636831121423) (lf 1135014321366990912) (lf 34636831121423) (lf 34636831121423)) (node (lf 4362543145) (lf 8265006128515753967656) (lf 4362543145) (lf 4362543145)) (node (lf 13134604253569890156580) (lf 5903597691702104670220) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3457315) (lf 1062970466929311836) (lf 3457315) (lf 3457315))) (node (node (lf 1859747) (lf 810734804009386014) (lf 1859747) (lf 1859747)) (node (lf 12819226783) (lf 639588116323221516) (lf 12819226783) (lf 12819226783)) (node (lf 139104127590573) (lf 693632412504244238) (lf 139104127590573) (lf 139104127590573)) (lf 3244369)))) (node (node (node (node (lf 1597575) (lf 3293533) (lf 1597575) (lf 1597575)) (node (lf 125906229469349) (lf 102264245649466) (lf 125906229469349) (lf 125906229469349)) (node (lf 869299194036617376) (lf 135799081828364) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 140203773485287) (lf 792711603769704462) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 927837190414786694) (lf 116561319952468) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11611185293) (lf 8412426952121298173980) (lf 11611185293) (lf 11611185293)) (node (lf 6241820741) (lf 1071944679626792992) (lf 6241820741) (lf 6241820741)) (node (lf 13872528070710259515448) (lf 8707601881097975398432) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 102814874558611) (lf 878300894926897196) (lf 102814874558611) (lf 102814874558611)) (node (lf 8855234388183685070992) (lf 1080987066340999196) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9298167940976811344076) (lf 120958292295748) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 3195139) (lf 990888681219326000) (lf 3195139) (lf 3195139))) (node (node (lf 1318945) (lf 1026938375871692886) (lf 1318945) (lf 1318945)) (node (lf 11585104751532957909018) (lf 1080969475228434476) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16712081639) (lf 720652910756888588) (lf 16712081639) (lf 16712081639)) (lf 3473717))) (node (node (node (lf 1543626759) (lf 3359083) (lf 1543626759) (lf 1543626759)) (node (lf 15503515811) (lf 138554572406908) (lf 15503515811) (lf 15503515811)) (node (lf 5436416069) (lf 806229005224329230) (lf 5436416069) (lf 5436416069)) (node (lf 1007667) (lf 78073916063758) (lf 1007667) (lf 1007667))) (node (node (lf 679955) (lf 1026927927625547800) (lf 679955) (lf 679955)) (node (lf 11142112670088899641358) (lf 7822194192156302082076) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 16711868569) (lf 135800692539428) (lf 16711868569) (lf 16711868569)) (node (lf 17114816699) (lf 87966299488288) (lf 17114816699) (lf 17114816699))) (node (node (lf 33537051025421) (lf 1135014320159031342) (lf 33537051025421) (lf 33537051025421)) (node (lf 93091568025198314593337380) (lf 6862945487022662680606) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1843297) (lf 120958292295760) (lf 1843297) (lf 1843297)) (node (lf 3260687) (lf 8590491708) (lf 3260687) (lf 3260687))) (node (node (lf 106113677910169) (lf 131956831969382) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723839311925) (lf 8486340042399976734772) (lf 68723839311925) (lf 68723839311925)) (node (lf 8255283307) (lf 792710505600253964) (lf 8255283307) (lf 8255283307)) (lf 3195197))) (node (node (node (lf 92369178378372) (lf 3473779) (lf 92369178378372) (lf 92369178378372)) (node (lf 1384615) (lf 9297870665461944008728) (lf 1384615) (lf 1384615)) (node (lf 1053962173398220994) (lf 1062947927880466446) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 9224480056518695862450) (lf 8781370839695903424538) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10182981059645553180676) (lf 131951864545291) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 131404458745999) (lf 9371729701549977747484) (lf 131404458745999) (lf 131404458745999)) (node (lf 8255135771) (lf 98418102501424) (lf 8255135771) (lf 8255135771)) (node (lf 139104664527069) (lf 792723699739787300) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506572230797) (lf 131954483085370) (lf 121506572230797) (lf 121506572230797)) (node (lf 1466519) (lf 9150620975343705309214) (lf 1466519) (lf 1466519)) (node (lf 15504023779) (lf 1062970470351863900) (lf 15504023779) (lf 15504023779)) (node (lf 3277083) (lf 1071977664975962180) (lf 3277083) (lf 3277083))) (node (node (lf 8265006124671624773784) (lf 783712106733486108) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8523358271) (lf 9150539929242110165056) (lf 8523358271) (lf 8523358271)) (node (lf 68726792478765) (lf 990868890010124300) (lf 68726792478765) (lf 68726792478765)) (lf 3342661))) (node (node (node (lf 918820095555379332) (lf 3383707) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 128655344124066) (lf 8412553050711841521688) (lf 128655344124066) (lf 128655344124066)) (node (lf 1513262256791076936) (lf 1112479278651703328) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16980549845) (lf 84667764604954) (lf 16980549845) (lf 16980549845))) (node (node (lf 10805780631) (lf 878296496611885096) (lf 10805780631) (lf 10805780631)) (node (lf 132503030849705) (lf 9150422815860589019164) (lf 132503030849705) (lf 132503030849705)) (node (lf 68725987057693) (lf 7986511932) (lf 68725987057693) (lf 68725987057693)) (node (lf 1148555360443678910) (lf 1062939679261327396) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10551816850933027094542) (lf 123158389325896) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 8120639529) (lf 1144006672785145896) (lf 8120639529) (lf 8120639529)) (node (lf 130307497681061) (lf 639588117464072204) (lf 130307497681061) (lf 130307497681061)) (lf 3309861)) (node (node (lf 55528088969251) (lf 810742500590780460) (lf 55528088969251) (lf 55528088969251)) (node (lf 35738356162593) (lf 806229005090111500) (lf 35738356162593) (lf 35738356162593)) (node (lf 9298240007368015970476) (lf 6493974567954688507918) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3375445))))) (node (node (node (node (node (lf 286725) (lf 3408215) (lf 286725) (lf 286725)) (node (lf 24741763391493) (lf 131952939237420) (lf 24741763391493) (lf 24741763391493)) (node (lf 70922862567457) (lf 806234502648332300) (lf 70922862567457) (lf 70922862567457)) (node (lf 13503584176538450182222) (lf 8707583856803861233678) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 9961448981879698046982) (lf 3309953) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 33538393350157) (lf 7896161310237346398232) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107603027) (lf 135800423940128) (lf 6107603027) (lf 6107603027)) (node (lf 9298276040562678857908) (lf 990876586591518746) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1515673) (lf 107213658587176) (lf 1515673) (lf 1515673)) (node (lf 97318390276241) (lf 8265006121918684200988) (lf 97318390276241) (lf 97318390276241)) (node (lf 12839492372788973043740) (lf 16576544828) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70927023808577) (lf 990882086565675044) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 88521357582479) (lf 138551552344136) (lf 88521357582479) (lf 88521357582479)) (node (lf 16711622837) (lf 6862999537914772619308) (lf 16711622837) (lf 16711622837)) (node (lf 1099008066820260004) (lf 639588121490604044) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3522857))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 8412526037914533249156) (lf 1026926277821235264) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55531042021381) (lf 990890333708189708) (lf 55531042021381) (lf 55531042021381)) (node (lf 9372026984762365821102) (lf 8781442890692871716878) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 97316511015053) (lf 136352529252472) (lf 97316511015053) (lf 97316511015053)) (node (lf 130304007577741) (lf 6346436651858344083484) (lf 130304007577741) (lf 130304007577741)) (node (lf 16443482325) (lf 792723697793630244) (lf 16443482325) (lf 16443482325)) (node (lf 8523849851) (lf 792721500716531744) (lf 8523849851) (lf 8523849851))) (node (node (lf 981886983952629915) (lf 1026927928967725100) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 483379) (lf 1080989265364287516) (lf 483379) (lf 483379)) (node (lf 9298167940976408625308) (lf 129750358917188) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3547567) (lf 1062946276331094064) (lf 3547567) (lf 3547567))) (node (node (lf 53328528793625) (lf 1026943873429831776) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738222026797) (lf 1135039059036438572) (lf 35738222026797) (lf 35738222026797)) (node (lf 16711983273) (lf 720652914783420428) (lf 16711983273) (lf 16711983273)) (lf 3424567))) (node (node (node (lf 1171591) (lf 3309933) (lf 1171591) (lf 1171591)) (node (lf 1384489) (lf 702645109585575960) (lf 1384489) (lf 1384489)) (node (lf 1486246157188972554) (lf 806241099852414990) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 2007267) (lf 8707854072781503954958) (lf 2007267) (lf 2007267))) (node (node (lf 945853788618670227) (lf 878288799225069596) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11879702671) (lf 9297933718055750565916) (lf 11879702671) (lf 11879702671)) (node (lf 136354475983060) (lf 1071955128611618852) (lf 136354475983060) (lf 136354475983060)) (node (lf 68727732019293) (lf 990879885126402080) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 6241394717) (lf 954870335466537012) (lf 6241394717) (lf 6241394717)) (node (lf 134152566751396) (lf 1080959578684112926) (lf 134152566751396) (lf 134152566751396)) (node (lf 1585337444088905808) (lf 129750358917200) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 3227925) (lf 1062970465587003452) (lf 3227925) (lf 3227925))) (node (node (lf 106113677893785) (lf 138554572824700) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723570745373) (lf 1080969475765305396) (lf 68723570745373) (lf 68723570745373)) (node (lf 15906726115) (lf 76970377838604) (lf 15906726115) (lf 15906726115)) (lf 3350935))) (node (node (node (lf 221195) (lf 3408249) (lf 221195) (lf 221195)) (node (lf 1384613) (lf 9150341748868272947224) (lf 1384613) (lf 1384613)) (node (lf 1695823) (lf 806234503587856410) (lf 1695823) (lf 1695823)) (node (lf 8121131061) (lf 8781388854094412939290) (lf 8121131061) (lf 8121131061))) (node (node (lf 2080563219) (lf 878294296917508126) (lf 2080563219) (lf 2080563219)) (node (lf 35737416622121) (lf 7896017197248293535772) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832853147) (lf 990888683031461936) (lf 14832853147) (lf 14832853147)) (node (lf 1139548161054703836) (lf 90165322678308) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 990879889489084556) (lf 954870336271843392) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 2023575) (lf 8264925063722461151272) (lf 2023575) (lf 2023575)) (node (lf 55531981545509) (lf 1071977665580089436) (lf 55531981545509) (lf 55531981545509)) (node (lf 3440927) (lf 1062970465587003472) (lf 3440927) (lf 3440927))) (node (node (lf 2617548835) (lf 954848892573876252) (lf 2617548835) (lf 2617548835)) (node (lf 12953575611) (lf 1080989267780206656) (lf 12953575611) (lf 12953575611)) (node (lf 13429788191944845590572) (lf 8781641047976964751372) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3195211)))) (node (node (node (node (lf 9518673074317735018500) (lf 3539287) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 55528894341157) (lf 837768496401563700) (lf 55528894341157) (lf 55528894341157)) (node (lf 96718788228421268288241696) (lf 806241099718197260) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 140203907735787) (lf 738668408241160206) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 81605370723245044522893318) (lf 107213659177000) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 59927477723173) (lf 9298194924635115274264) (lf 59927477723173) (lf 59927477723173)) (node (lf 14295916691) (lf 87966299349024) (lf 14295916691) (lf 14295916691)) (node (lf 974935) (lf 8781713113267584204826) (lf 974935) (lf 974935))) (node (node (lf 85231410240267290920763402) (lf 1026927928699289640) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 132503030833297) (lf 9371810766343270563868) (lf 132503030833297) (lf 132503030833297)) (node (lf 139103322218709) (lf 135805524607036) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889394241) (lf 96761587138608) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 12819112095) (lf 1026937276360065108) (lf 12819112095) (lf 12819112095)) (node (lf 12416524441) (lf 9297969755648862617644) (lf 12416524441) (lf 12416524441)) (node (lf 13208400242012121219110) (lf 693631312992616460) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3440943))) (node (node (node (lf 303109) (lf 3539301) (lf 303109) (lf 303109)) (node (lf 3154452519) (lf 123154966773832) (lf 3154452519) (lf 3154452519)) (node (lf 1459221260487139332) (lf 1062947927746248716) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 132507192107185) (lf 990869989521588238) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10805715085) (lf 878294296514854936) (lf 10805715085) (lf 10805715085)) (node (lf 26941189316623) (lf 8486258964412544385052) (lf 26941189316623) (lf 26941189316623)) (node (lf 1761491) (lf 98417297031204) (lf 1761491) (lf 1761491)) (node (lf 8523833435) (lf 792721503937757216) (lf 8523833435) (lf 8523833435))) (node (node (lf 2214830107) (lf 878307492130979886) (lf 2214830107) (lf 2214830107)) (node (lf 1532083) (lf 9150620974244193681436) (lf 1532083) (lf 1532083)) (node (lf 17114521759) (lf 130849870561348) (lf 17114521759) (lf 17114521759)) (node (lf 3244301) (lf 8781641067768174051376) (lf 3244301) (lf 3244301))) (node (node (lf 10625612834976808796184) (lf 1135030264486920288) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 33539064504349) (lf 9150422825756193669166) (lf 33539064504349) (lf 33539064504349)) (node (lf 131956832239784) (lf 738667310071709708) (lf 131956832239784) (lf 131956832239784)) (lf 3359035))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (node (lf 1333091880732508196) (lf 9150287705672744402968) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1925325) (lf 135799216046094) (lf 1925325) (lf 1925325)) (node (lf 2023635) (lf 6051252716781923729434) (lf 2023635) (lf 2023635))) (node (node (lf 5704491033) (lf 878307490923020316) (lf 5704491033) (lf 5704491033)) (node (lf 131403519221903) (lf 7822203199355556839452) (lf 131403519221903) (lf 131403519221903)) (node (lf 136354475983000) (lf 98418102337584) (lf 136354475983000) (lf 136354475983000)) (node (lf 70926889492573) (lf 8707854082677108604960) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 4093878285) (lf 1116999922052169780) (lf 4093878285) (lf 4093878285)) (node (lf 1515699) (lf 8412526032412612132894) (lf 1515699) (lf 1515699)) (node (lf 15101304993) (lf 130849870561360) (lf 15101304993) (lf 15101304993)) (node (lf 3375385) (lf 129750962896956) (lf 3375385) (lf 3375385))) (node (node (lf 123708011454621) (lf 1144052856904466556) (lf 123708011454621) (lf 123708011454621)) (node (lf 95509714830349899919622172) (lf 9150620987438333214772) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 16846282987) (lf 1071933684510588940) (lf 16846282987) (lf 16846282987)) (lf 3522881))) (node (node (node (lf 1206988891270258698) (lf 3539321) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12550791341) (lf 810731500642664472) (lf 12550791341) (lf 12550791341)) (node (lf 909391) (lf 98416626106394) (lf 909391) (lf 909391)) (node (lf 7852564565) (lf 8707655920994969059354) (lf 7852564565) (lf 7852564565))) (node (node (lf 10268893319) (lf 954870333990141982) (lf 10268893319) (lf 10268893319)) (node (lf 1369121227842879528) (lf 1080962877084827676) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14698569883) (lf 1071953475719815216) (lf 14698569883) (lf 14698569883)) (node (lf 70927023726655) (lf 90168543903780) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 18144022454295) (lf 1035935129564659776) (lf 18144022454295) (lf 18144022454295)) (node (lf 3825639465) (lf 9150395800859894513704) (lf 3825639465) (lf 3825639465)) (node (lf 13134604257418382426180) (lf 1071986465699643500) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3244321) (lf 129750962896976) (lf 3244321) (lf 3244321))) (node (node (lf 1351843) (lf 1134992877669023772) (lf 1351843) (lf 1351843)) (node (lf 12819325103) (lf 1135030259721961544) (lf 12819325103) (lf 12819325103)) (node (lf 132507057823917) (lf 1071933685718958092) (lf 132507057823917) (lf 132507057823917)) (lf 3342667)))) (node (node (node (node (lf 1597573) (lf 3195229) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 131953476108340) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115624272048) (lf 76970377764876) (lf 106115624272048) (lf 106115624272048)) (node (lf 140203907735759) (lf 8707601871202370748430) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 113811198828687) (lf 107214867136570) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879686309) (lf 6641539521041959993372) (lf 11879686309) (lf 11879686309)) (node (lf 6241820755) (lf 990890335050367008) (lf 6241820755) (lf 6241820755)) (node (lf 2023639) (lf 738678304382681120) (lf 2023639) (lf 2023639))) (node (node (lf 87421711769747) (lf 1135014319756378152) (lf 87421711769747) (lf 87421711769747)) (node (lf 132504104607889) (lf 9298113862040845713436) (lf 132504104607889) (lf 132504104607889)) (node (lf 121510330736797) (lf 12013142084) (lf 121510330736797) (lf 121510330736797)) (node (lf 14167680482238421270592) (lf 1071953475719888944) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 10671546511) (lf 1135023667417153620) (lf 10671546511) (lf 10671546511)) (node (lf 67624059232283) (lf 864785691287486508) (lf 67624059232283) (lf 67624059232283)) (node (lf 16175128805) (lf 6051252709085342334988) (lf 16175128805) (lf 16175128805)) (lf 3309873))) (node (node (node (lf 1351813) (lf 3457383) (lf 1351813) (lf 1351813)) (node (lf 6912598055) (lf 138548129792072) (lf 6912598055) (lf 6912598055)) (node (lf 1468220762757857286) (lf 1071955127001006092) (lf 1468220762757857286) (lf 1468220762757857286)) (node (lf 958563) (lf 990869989521653774) (lf 958563) (lf 958563))) (node (node (lf 792721505079378060) (lf 107212584845336) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 61026184060943) (lf 6862963500321660567580) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430150809) (lf 135800692441124) (lf 14430150809) (lf 14430150809)) (node (lf 16980599019) (lf 1062937480237908000) (lf 16980599019) (lf 16980599019))) (node (node (lf 1946378253) (lf 1035935128356700206) (lf 1946378253) (lf 1946378253)) (node (lf 4094107701) (lf 9372062967922403770396) (lf 4094107701) (lf 4094107701)) (node (lf 1144037465285836958) (lf 8590909508) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 3162383) (lf 120952453627964) (lf 3162383) (lf 3162383))) (node (node (lf 88521357631641) (lf 1117018065000661092) (lf 88521357631641) (lf 88521357631641)) (node (lf 68723570860061) (lf 7084387492795500675124) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925227) (lf 738667313292935180) (lf 1925227) (lf 1925227)) (lf 3506491))) (node (node (node (lf 756688309946728580) (lf 3359091) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 11342766245) (lf 8264852997332330070040) (lf 11342766245) (lf 11342766245)) (node (lf 1794243) (lf 135799216144398) (lf 1794243) (lf 1794243)) (node (lf 1859795) (lf 720660608143589402) (lf 1859795) (lf 1859795))) (node (node (lf 10182981046451145162756) (lf 1008913529384468508) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 16040583343) (lf 8486285986010308657180) (lf 16040583343) (lf 16040583343)) (node (lf 8255152219) (lf 96765009756208) (lf 8255152219) (lf 8255152219)) (node (lf 68726792364093) (lf 1071944680835235872) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663781805736280076) (lf 107214866546746) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2023609) (lf 9298113863140357341214) (lf 2023609) (lf 2023609)) (node (lf 7181475939) (lf 8590909520) (lf 7181475939) (lf 7181475939)) (node (lf 3162395) (lf 130849266335812) (lf 3162395) (lf 3162395))) (node (node (lf 123708011454609) (lf 711654512695427100) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362592315) (lf 1008911876090298432) (lf 4362592315) (lf 4362592315)) (node (lf 1941613) (lf 1062926485121695756) (lf 1941613) (lf 1941613)) (lf 3227973))) (node (node (node (lf 112711552868493) (lf 3416479) (lf 112711552868493) (lf 112711552868493)) (node (lf 128654538801314) (lf 9297969744653746339864) (lf 128654538801314) (lf 128654538801314)) (node (lf 1695887) (lf 1071955127940530202) (lf 1695887) (lf 1695887)) (node (lf 16712114389) (lf 990876586591354906) (lf 16712114389) (lf 16712114389))) (node (node (lf 2214797335) (lf 1116999920575774750) (lf 2214797335) (lf 2214797335)) (node (lf 106114751783085) (lf 8264979100320919928860) (lf 106114751783085) (lf 106114751783085)) (node (lf 68725718605853) (lf 96765614153776) (lf 68725718605853) (lf 68725718605853)) (node (lf 17114816751) (lf 1071946878650187812) (lf 17114816751) (lf 17114816751))) (node (node (lf 17044242358287) (lf 1144021520621748288) (lf 17044242358287) (lf 17044242358287)) (node (lf 4362543129) (lf 9150449844055423057960) (lf 4362543129) (lf 4362543129)) (node (lf 13134604257418382180388) (lf 6051171644292049518604) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3195173) (lf 1071977666184069212) (lf 3195173) (lf 3195173))) (node (node (lf 1351717) (lf 837756401773658142) (lf 1351717) (lf 1351717)) (node (lf 17114325167) (lf 806222408020246540) (lf 17114325167) (lf 17114325167)) (node (lf 9298240007368016167116) (lf 693632413309550606) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3260753)))) (node (node (node (node (lf 1335443) (lf 3342685) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 1008908580776837178) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115221553312) (lf 98415686582284) (lf 106115221553312) (lf 106115221553312)) (node (lf 140203773452463) (lf 792711604306575374) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 927837191354318991) (lf 123158389719136) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 15906218149) (lf 8486213928416270598172) (lf 15906218149) (lf 15906218149)) (node (lf 7852499029) (lf 1071955128343183392) (lf 7852499029) (lf 7852499029)) (node (lf 1693419988264583224) (lf 8781388857392947822624) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 102815008776339) (lf 878307491996762156) (lf 102815008776339) (lf 102815008776339)) (node (lf 8855301943827497320592) (lf 9150593952646429409308) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8265136760400524181660) (lf 120954265763908) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3227907) (lf 1062946276330995760) (lf 3227907) (lf 3227907))) (node (node (lf 18144022470681) (lf 131955758227542) (lf 18144022470681) (lf 18144022470681)) (node (lf 12819325083) (lf 9298023798844391161900) (lf 12819325083) (lf 12819325083)) (node (lf 16175128745) (lf 720652911562194956) (lf 16175128745) (lf 16175128745)) (lf 3506485))) (node (node (node (lf 2617368583) (lf 3178861) (lf 2617368583) (lf 2617368583)) (node (lf 11745419399) (lf 6346382606463792283672) (lf 11745419399) (lf 11745419399)) (node (lf 745551) (lf 806232303759261710) (lf 745551) (lf 745551)) (node (lf 811091) (lf 990869989521752078) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 131954482806808) (lf 1812127763) (lf 1812127763)) (node (lf 11142328850567662002214) (lf 8264916049926136627228) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16711950549) (lf 990890335318802468) (lf 16711950549) (lf 16711950549)) (node (lf 16846119099) (lf 990879885126303776) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237069837) (lf 1144021519413788718) (lf 51129237069837) (lf 51129237069837)) (node (lf 134702591025317) (lf 8486258965512056012830) (lf 134702591025317) (lf 134702591025317)) (node (lf 70925010313297) (lf 120954265763920) (lf 70925010313297) (lf 70925010313297)) (node (lf 3293455) (lf 120952453726268) (lf 3293455) (lf 3293455))) (node (node (lf 106113677910161) (lf 1117019164512288870) (lf 106113677910161) (lf 106113677910161)) (node (lf 35738221912093) (lf 9150422829054728552500) (lf 35738221912093) (lf 35738221912093)) (node (lf 7449960547) (lf 8117360102938608271372) (lf 7449960547) (lf 7449960547)) (lf 3244349))) (node (node (node (lf 92369178460294) (lf 3506547) (lf 92369178460294) (lf 92369178460294)) (node (lf 11879653541) (lf 6641584554839210524696) (lf 11879653541) (lf 11879653541)) (node (lf 15906611405) (lf 1112518859862933518) (lf 15906611405) (lf 15906611405)) (node (lf 2007157) (lf 6493992588950267789338) (lf 2007157) (lf 2007157))) (node (node (lf 1677910035) (lf 131954482839580) (lf 1677910035) (lf 1677910035)) (node (lf 8781505959783715618958) (lf 6862999529118679597084) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12765696388745191374874) (lf 96765009854512) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1139548161054703836) (lf 8117360116132747804708) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 121506840682637) (lf 1116999922454822970) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564839) (lf 9298194927933650157598) (lf 1564839) (lf 1564839)) (node (lf 8634112179769926238370) (lf 1062970466325332060) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3293467) (lf 120954869743684) (lf 3293467) (lf 3293467))) (node (node (lf 8265006124671624773776) (lf 810733704497758236) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4228341807) (lf 9298113881832055013440) (lf 4228341807) (lf 4228341807)) (node (lf 68726792429613) (lf 1062926485121794060) (lf 68726792429613) (lf 68726792429613)) (lf 3162439))) (node (node (node (lf 918828891648401540) (lf 3408255) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1417261) (lf 8486340027006813945880) (lf 1417261) (lf 1417261)) (node (lf 184723389923400) (lf 792721498770374688) (lf 184723389923400) (lf 184723389923400)) (node (lf 16980549813) (lf 990876586591420442) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805780631) (lf 878297596123529256) (lf 10805780631) (lf 10805780631)) (node (lf 106114751783057) (lf 9297996768450533867548) (lf 106114751783057) (lf 106114751783057)) (node (lf 68725718556701) (lf 16576446524) (lf 68725718556701) (lf 68725718556701)) (node (lf 70927023841401) (lf 1071946878650286116) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 88521357615255) (lf 125357412614216) (lf 88521357615255) (lf 88521357615255)) (node (lf 8120639513) (lf 8486511172588747358248) (lf 8120639513) (lf 8120639513)) (node (lf 16443613413) (lf 639588118269378572) (lf 16443613413) (lf 16443613413)) (lf 3375401)) (node (node (lf 29140078338083) (lf 864785696119324716) (lf 29140078338083) (lf 29140078338083)) (node (lf 35738222010417) (lf 1112473779751305228) (lf 35738222010417) (lf 35738222010417)) (node (lf 9298226494919463764140) (lf 720654009731645454) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3391829))))) (node (node (node (node (node (lf 90119) (lf 3424599) (lf 90119) (lf 90119)) (node (lf 55528357437477) (lf 1135001673762045996) (lf 55528357437477) (lf 55528357437477)) (node (lf 70922862534705) (lf 738667312688955404) (lf 70922862534705) (lf 70922862534705)) (node (lf 13503516619794991923246) (lf 8781370833098833657870) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9961593097067773902854) (lf 107212585435160) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 59927477755949) (lf 8412679151501408124952) (lf 59927477755949) (lf 59927477755949)) (node (lf 6107619411) (lf 87965494042656) (lf 6107619411) (lf 6107619411)) (node (lf 991351) (lf 1062934181703188506) (lf 991351) (lf 991351))) (node (node (lf 1269787) (lf 954870334661230632) (lf 1269787) (lf 1269787)) (node (lf 132503030833321) (lf 1080969474154692636) (lf 132503030833321) (lf 132503030833321)) (node (lf 12839492374438441811996) (lf 120952453562419) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70927023611969) (lf 8781713118765142343716) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 10805829783) (lf 139651063988296) (lf 10805829783) (lf 10805829783)) (node (lf 12953526441) (lf 7084360466799689891884) (lf 12953526441) (lf 12953526441)) (node (lf 1892455) (lf 5903651734897633214476) (lf 1892455) (lf 1892455)) (lf 3457325))) (node (node (node (lf 106501) (lf 3375461) (lf 106501) (lf 106501)) (node (lf 8412526040113556504708) (lf 131954281414720) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1459221260487163973) (lf 990868891822161932) (lf 1459221260487163973) (lf 1459221260487163973)) (node (lf 9372026984762097385646) (lf 792711608333107214) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10805715087) (lf 138551552508028) (lf 10805715087) (lf 10805715087)) (node (lf 130303739076749) (lf 6641584557038233780252) (lf 130303739076749) (lf 130303739076749)) (node (lf 134155184283858) (lf 806241101328810020) (lf 134155184283858) (lf 134155184283858)) (node (lf 8389615707) (lf 8117360113933724549152) (lf 8389615707) (lf 8389615707))) (node (node (lf 981886983818403986) (lf 1116999921515298860) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 417827) (lf 9150611967044938924060) (lf 417827) (lf 417827)) (node (lf 17114603735) (lf 135805524607044) (lf 17114603735) (lf 17114603735)) (node (lf 3383707) (lf 1071953475720052784) (lf 3383707) (lf 3383707))) (node (node (lf 53330676293663) (lf 1035951072684589152) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738222026781) (lf 8486313017503677579310) (lf 35738222026781) (lf 35738222026781)) (node (lf 16712081577) (lf 6493992581253686394892) (lf 16712081577) (lf 16712081577)) (lf 3473719))) (node (node (node (lf 1237127) (lf 3342701) (lf 1237127) (lf 1237127)) (node (lf 26940786663461) (lf 7895909108658213191704) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695949) (lf 78069352521742) (lf 1695949) (lf 1695949)) (node (lf 2007219) (lf 8781641049076476379150) (lf 2007219) (lf 2007219))) (node (node (lf 3556974611) (lf 774704900767711243) (lf 3556974611) (lf 3556974611)) (node (lf 16040468655) (lf 9371720694350722990108) (lf 16040468655) (lf 16040468655)) (node (lf 123159665344664) (lf 1112519960850972708) (lf 123159665344664) (lf 123159665344664)) (node (lf 68727732019261) (lf 1062937480238071840) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 33537319477261) (lf 1008913530995081268) (lf 33537319477261) (lf 33537319477261)) (node (lf 466983) (lf 6862999530218191224862) (lf 466983) (lf 466983)) (node (lf 1585320401323032608) (lf 135805524607056) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3277077) (lf 1071977664975962172) (lf 3277077) (lf 3277077))) (node (node (lf 123705863938201) (lf 139654084452478) (lf 123705863938201) (lf 123705863938201)) (node (lf 95507501207548606221221916) (lf 9298023803242437673012) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16846266603) (lf 76971183144972) (lf 16846266603) (lf 16846266603)) (lf 3375425))) (node (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 12416589993) (lf 1080958478769815576) (lf 12416589993) (lf 12416589993)) (node (lf 663631) (lf 792718200235491354) (lf 663631) (lf 663631)) (node (lf 8389566565) (lf 792718200839471130) (lf 8389566565) (lf 8389566565))) (node (node (lf 5838725143) (lf 878296495940796446) (lf 5838725143) (lf 5838725143)) (node (lf 35737416605737) (lf 8264952078723155656732) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794259) (lf 1112510066051481648) (lf 1794259) (lf 1794259)) (node (lf 139104597410012) (lf 990882084149493796) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 120956816408716) (lf 963877535526600768) (lf 120956816408716) (lf 120956816408716)) (node (lf 9076653869361316282518) (lf 6862999535715749363752) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 64328745918501) (lf 120954869743667) (lf 64328745918501) (lf 64328745918501)) (node (lf 3490079) (lf 1071977664975962192) (lf 3490079) (lf 3490079))) (node (node (lf 6644080675) (lf 1026906486611935260) (lf 6644080675) (lf 6644080675)) (node (lf 12953575599) (lf 9150611986836148224064) (lf 12953575599) (lf 12953575599)) (node (lf 1639378441399468076) (lf 990868892426141708) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3244363)))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 1106053) (lf 1106053)) (node (lf 88253503491431971867082756) (lf 864790094165835828) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115691323553) (lf 792710508217499660) (lf 106115691323553) (lf 106115691323553)) (node (lf 132507192090799) (lf 738668408778031118) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 96217938927759) (lf 107213927612460) (lf 96217938927759) (lf 96217938927759)) (node (lf 59926403915789) (lf 6198817663272125448220) (lf 59926403915789) (lf 59926403915789)) (node (lf 8043744303020015894674) (lf 98417028759584) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2040055) (lf 1062934183045595162) (lf 2040055) (lf 2040055))) (node (node (lf 85232590831888008332066826) (lf 1035935127954047016) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106114751733905) (lf 8265096193911231774748) (lf 106114751733905) (lf 106114751733905)) (node (lf 123709890928797) (lf 130849266171955) (lf 123709890928797) (lf 123709890928797)) (node (lf 70926620958785) (lf 96762392444976) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 87421577519247) (lf 1035944475614822484) (lf 87421577519247) (lf 87421577519247)) (node (lf 9150449853405299277976) (lf 7084387488397454164012) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16040911075) (lf 693631313797922828) (lf 16040911075) (lf 16040911075)) (lf 3457327))) (node (node (node (lf 565253) (lf 3359079) (lf 565253) (lf 565253)) (node (lf 6912548903) (lf 125353990062152) (lf 6912548903) (lf 6912548903)) (node (lf 5302198279) (lf 1062926485860220940) (lf 5302198279) (lf 5302198279)) (node (lf 16175194289) (lf 1062927584633257998) (lf 16175194289) (lf 16175194289))) (node (node (lf 11879456909) (lf 878300893584719896) (lf 11879456909) (lf 11879456909)) (node (lf 61026184060967) (lf 9150341751067296202780) (lf 61026184060967) (lf 61026184060967)) (node (lf 1761431) (lf 135800692375588) (lf 1761431) (lf 1761431)) (node (lf 8523833403) (lf 87965494116384) (lf 8523833403) (lf 8523833403))) (node (node (lf 18143888236557) (lf 107214061240366) (lf 18143888236557) (lf 18143888236557)) (node (lf 1466531) (lf 9298194926834138529820) (lf 1466531) (lf 1466531)) (node (lf 1144037465285902542) (lf 135805658841156) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 3260685) (lf 990888683635441712) (lf 3260685) (lf 3260685))) (node (node (lf 10625756950164884652056) (lf 1144037463741677664) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723570860085) (lf 1008901980485648430) (lf 68723570860085) (lf 68723570860085)) (node (lf 136354878750888) (lf 8117306059743079727116) (lf 136354878750888) (lf 136354878750888)) (lf 3391803))) (node (node (node (lf 10268844167) (lf 3309935) (lf 10268844167) (lf 10268844167)) (node (lf 1333096278779019300) (lf 9297861658262689251352) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1695939) (lf 78070694699022) (lf 1695939) (lf 1695939)) (node (lf 2056419) (lf 6493974574551758274586) (lf 2056419) (lf 2056419))) (node (node (lf 5704687641) (lf 107212853280796) (lf 5704687641) (lf 5704687641)) (node (lf 11745419407) (lf 7895990175650529263644) (lf 11745419407) (lf 11745419407)) (node (lf 136354475966616) (lf 135801497681968) (lf 136354475966616) (lf 136354475966616)) (node (lf 70926889492541) (lf 8781641058972081029152) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 6241361933) (lf 1135014320561684532) (lf 6241361933) (lf 6241361933)) (node (lf 1564857) (lf 8486313008707584557086) (lf 1564857) (lf 1564857)) (node (lf 1843361) (lf 135805658841168) (lf 1843361) (lf 1843361)) (node (lf 3424537) (lf 130850474541116) (lf 3424537) (lf 3424537))) (node (node (lf 106113677861009) (lf 702645114417414168) (lf 106113677861009) (lf 106113677861009)) (node (lf 95509714816837451367415836) (lf 1135039059573309492) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1958123) (lf 76974404370444) (lf 1958123) (lf 1958123)) (lf 3547567))) (node (node (node (lf 9887652997285959254020) (lf 3187075) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15772016813) (lf 7896017195049270280216) (lf 15772016813) (lf 15772016813)) (node (lf 647183) (lf 990890334647713818) (lf 647183) (lf 647183)) (node (lf 7852564533) (lf 792718205402873882) (lf 7852564533) (lf 7852564533))) (node (node (lf 14429708439) (lf 1008913529518686238) (lf 14429708439) (lf 14429708439)) (node (lf 1369129474381430828) (lf 9150395794262824747036) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1810525) (lf 1112519961656279088) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186634747966) (lf 90165322743844) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 18144022454287) (lf 131954483134528) (lf 18144022454287) (lf 18144022454287)) (node (lf 3825639449) (lf 837761894499958824) (lf 3825639449) (lf 3825639449)) (node (lf 13134604257418382426148) (lf 1112519965682810988) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3277089) (lf 130850474541136) (lf 3277089) (lf 3277089))) (node (node (lf 15235063971) (lf 1144000076923781148) (lf 15235063971) (lf 15235063971)) (node (lf 12819325087) (lf 9150621013826612281444) (lf 12819325087) (lf 12819325087)) (node (lf 139104396091565) (lf 5903651735997144842254) (lf 139104396091565) (lf 139104396091565)) (lf 3178833)))) (node (node (node (node (lf 1204359) (lf 3244381) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044227608580) (lf 1135006071808557108) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115624272032) (lf 98415686483980) (lf 106115624272032) (lf 106115624272032)) (node (lf 140203907735727) (lf 8781388847497343172622) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 783713206245908614) (lf 107215269789760) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11879686285) (lf 6862900449926877265948) (lf 11879686285) (lf 11879686285)) (node (lf 5704933445) (lf 1062947929088426016) (lf 5704933445) (lf 5704933445)) (node (lf 2039929) (lf 738678305187987488) (lf 2039929) (lf 2039929))) (node (node (lf 102815008792731) (lf 1144021519011135528) (lf 102815008792731) (lf 102815008792731)) (node (lf 7084346957107568115856) (lf 8412724189696705167388) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 139103053717661) (lf 16576544836) (lf 139103053717661) (lf 139103053717661)) (node (lf 14167680482238152835136) (lf 96765613670448) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 12819095695) (lf 1144030866671910996) (lf 12819095695) (lf 12819095695)) (node (lf 11585104751533025091634) (lf 7822284272944942678060) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16711999717) (lf 6493974566855176880140) (lf 16711999717) (lf 16711999717)) (lf 3326257))) (node (node (node (lf 11074117765) (lf 3506535) (lf 11074117765) (lf 11074117765)) (node (lf 11745435815) (lf 139647641436232) (lf 11745435815) (lf 11745435815)) (node (lf 1468229558850879494) (lf 1112519959240359948) (lf 1468229558850879494) (lf 1468229558850879494)) (node (lf 1007715) (lf 1062927584633323534) (lf 1007715) (lf 1007715))) (node (node (lf 1204243) (lf 954870333587488792) (lf 1204243) (lf 1204243)) (node (lf 61026049777679) (lf 7084324429206577840156) (lf 61026049777679) (lf 61026049777679)) (node (lf 16711950551) (lf 90165322604580) (lf 16711950551) (lf 16711950551)) (node (lf 16980598971) (lf 1071944679626866720) (lf 16980598971) (lf 16980598971))) (node (node (lf 4093878299) (lf 131954482987054) (lf 4093878299) (lf 4093878299)) (node (lf 3825639461) (lf 9372080982320913285148) (lf 3825639461) (lf 3825639461)) (node (lf 1144037465017401502) (lf 16576938052) (lf 1144037465017401502) (lf 1144037465017401502)) (node (lf 3211535) (lf 129749620391996) (lf 3211535) (lf 3211535))) (node (node (lf 88521357631633) (lf 1135032463510175844) (lf 88521357631633) (lf 88521357631633)) (node (lf 35738221977645) (lf 8264979113515059462196) (lf 35738221977645) (lf 35738221977645)) (node (lf 7449976939) (lf 792710504258076684) (lf 7449976939) (lf 7449976939)) (lf 3522875))) (node (node (node (lf 83572548485252) (lf 3391859) (lf 83572548485252) (lf 83572548485252)) (node (lf 11342766245) (lf 8412426949922274918424) (lf 11342766245) (lf 11342766245)) (node (lf 1925315) (lf 990869989521514510) (lf 1925315) (lf 1925315)) (node (lf 1859763) (lf 8117288053041151606810) (lf 1859763) (lf 1859763))) (node (node (lf 10182981059645553180690) (lf 1026906483658555403) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 16040452239) (lf 9150368772665060474908) (lf 16040452239) (lf 16040452239)) (node (lf 6241869851) (lf 135801497747504) (lf 6241869851) (lf 6241869851)) (node (lf 114852675792889672658288700) (lf 792723698397610020) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88521223397517) (lf 954870335869190202) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564851) (lf 8486511167091189219358) (lf 1564851) (lf 1564851)) (node (lf 6778806307) (lf 16576938064) (lf 6778806307) (lf 6778806307)) (node (lf 3195163) (lf 8590590020) (lf 3195163) (lf 3195163))) (node (node (lf 7084274890716363292816) (lf 756690508969213980) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 4362592303) (lf 8265096213702441074752) (lf 4362592303) (lf 4362592303)) (node (lf 68726792478821) (lf 1071933684510654476) (lf 68726792478821) (lf 68726792478821)) (lf 3260741))) (node (node (node (lf 112711552966797) (lf 3539325) (lf 112711552966797) (lf 112711552966797)) (node (lf 128655344124076) (lf 7896044216647034552344) (lf 128655344124076) (lf 128655344124076)) (node (lf 16040714383) (lf 84670985691162) (lf 16040714383) (lf 16040714383)) (node (lf 16712114357) (lf 1062934181703024666) (lf 16712114357) (lf 16712114357))) (node (node (lf 3825475609) (lf 1135014319085289502) (lf 3825475609) (lf 3825475609)) (node (lf 132503030849709) (lf 8412553052910864777244) (lf 132503030849709) (lf 132503030849709)) (node (lf 68725987057749) (lf 4563894323) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114816703) (lf 90168543969316) (lf 17114816703) (lf 17114816703))) (node (node (lf 34636696870927) (lf 116561319460936) (lf 34636696870927) (lf 34636696870927)) (node (lf 8120705081) (lf 9371810772940340330536) (lf 8120705081) (lf 8120705081)) (node (lf 15906676963) (lf 6493893502061884063756) (lf 15906676963) (lf 15906676963)) (node (lf 3227941) (lf 1071986462277091436) (lf 3227941) (lf 3227941))) (node (node (lf 24741763391523) (lf 92368640999464) (lf 24741763391523) (lf 24741763391523)) (node (lf 17114325151) (lf 639588120886624268) (lf 17114325151) (lf 17114325151)) (node (lf 9298240007368016167084) (lf 8707556835206096961550) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3293521)))) (node (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 1135009370343440442) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1728707) (lf 76973800554508) (lf 1728707) (lf 1728707)) (node (lf 9372026984762366017742) (lf 792711605111881742) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 927837191354310790) (lf 125357412974692) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 15906218125) (lf 1080950782456741916) (lf 15906218125) (lf 15906218125)) (node (lf 7852433477) (lf 1112519960582537248) (lf 7852433477) (lf 7852433477)) (node (lf 2040053) (lf 738678308409212960) (lf 2040053) (lf 2040053))) (node (node (lf 120409073901723) (lf 107213927022636) (lf 120409073901723) (lf 120409073901723)) (node (lf 8855301943827497287824) (lf 9298167905236374257692) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 9298167940976811344028) (lf 135804450734148) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3252619) (lf 1071953475719954480) (lf 3252619) (lf 3252619))) (node (node (lf 35736342749213) (lf 1117010368419266646) (lf 35736342749213) (lf 35736342749213)) (node (lf 16845856923) (lf 1008900880974020652) (lf 16845856923) (lf 16845856923)) (node (lf 16711999657) (lf 8117288045344570212364) (lf 16711999657) (lf 16711999657)) (lf 3522869))) (node (node (node (lf 122887) (lf 3195245) (lf 122887) (lf 122887)) (node (lf 15503581351) (lf 6641530511643681980440) (lf 15503581351) (lf 15503581351)) (node (lf 876623) (lf 738668407637180430) (lf 876623) (lf 876623)) (node (lf 111830139851395718072385586) (lf 1062927584633421838) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5570256915) (lf 1116999920173121560) (lf 5570256915) (lf 5570256915)) (node (lf 11142328850567594819598) (lf 8412490002516081475612) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15101239449) (lf 1112510065246175268) (lf 15101239449) (lf 15101239449)) (node (lf 9372081034554964132026) (lf 1062937480237973536) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 51131384569883) (lf 878304193998700596) (lf 51131384569883) (lf 51131384569883)) (node (lf 101167217918116) (lf 6420241643651337650206) (lf 101167217918116) (lf 101167217918116)) (node (lf 53332555735073) (lf 135804450734160) (lf 53332555735073) (lf 53332555735073)) (node (lf 3326223) (lf 129749620490300) (lf 3326223) (lf 3326223))) (node (node (lf 123705863954577) (lf 1135033563021803622) (lf 123705863954577) (lf 123705863954577)) (node (lf 68723839311901) (lf 9297996781644673400884) (lf 68723839311901) (lf 68723839311901)) (node (lf 8255299691) (lf 8707655913298387664908) (lf 8255299691) (lf 8255299691)) (lf 3277117))) (node (node (node (lf 92369178460292) (lf 3539315) (lf 92369178460292) (lf 92369178460292)) (node (lf 11879653541) (lf 6862945483724127797272) (lf 11879653541) (lf 11879653541)) (node (lf 14832738445) (lf 78073915924494) (lf 14832738445) (lf 14832738445)) (node (lf 8389599349) (lf 738675005847797786) (lf 8389599349) (lf 8389599349))) (node (node (lf 2080579607) (lf 1116999920441557020) (lf 2080579607) (lf 2080579607)) (node (lf 1450033) (lf 7084360458003596869660) (lf 1450033) (lf 1450033)) (node (lf 1810651) (lf 135801497845808) (lf 1810651) (lf 1810651)) (node (lf 139105000128748) (lf 8707655926492527198244) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 87971467575436) (lf 1135014320964337722) (lf 87971467575436) (lf 87971467575436)) (node (lf 1564823) (lf 1080958479843557416) (lf 1564823) (lf 1564823)) (node (lf 1876069) (lf 1112518865097424988) (lf 1876069) (lf 1876069)) (node (lf 3326235) (lf 1071986461069115460) (lf 3326235) (lf 3326235))) (node (node (lf 8265006124671624741008) (lf 837755302262030364) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 4228341791) (lf 8412724209487914467392) (lf 4228341791) (lf 4228341791)) (node (lf 1639378441399517284) (lf 1071933684510752780) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3211591))) (node (node (node (lf 918828892453732493) (lf 3441023) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 33538393350181) (lf 9150422813661565763608) (lf 33538393350181) (lf 33538393350181)) (node (lf 184724396580942) (lf 806241101060374560) (lf 184724396580942) (lf 184724396580942)) (node (lf 16443547861) (lf 1062934181703090202) (lf 16443547861) (lf 16443547861))) (node (node (lf 1253527) (lf 878300894658461736) (lf 1253527) (lf 1253527)) (node (lf 132504104607919) (lf 9371783744745506291740) (lf 132504104607919) (lf 132504104607919)) (node (lf 12839492374438441861204) (lf 5369200691) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70927023841377) (lf 90168544067620) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 88521357615247) (lf 126456924258376) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953526453) (lf 9298185926231953539112) (lf 12953526453) (lf 12953526453)) (node (lf 15906676901) (lf 8117206980551277395980) (lf 15906676901) (lf 15906676901)) (lf 3424553)) (node (node (lf 55528357404707) (lf 94567664255020) (lf 55528357404707) (lf 55528357404707)) (node (lf 35738222010401) (lf 806232303625043980) (lf 35738222010401) (lf 35738222010401)) (node (lf 9298240007367613317292) (lf 720654010268516366) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3490133))))))
set_option maxRecDepth 524288 in
private def p37887 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x437a879c43f1d8e3b2c6ce82870d9e178c422881f0e620534220806c8f1b04c42008441087a0a1483487310e521cac40f886f10e21e543aa876b05de0bcc0878111035a08b41ee80bd06f20afe1a5878d057d43c686a865aa11f050c20082ef0556119484783cca1df01c458350eda0d2363c0989012a1d7157c2f050e98dea196a873c8150fe143960b1807aa1c720fc43887f0a1c30aac17750df97360aa416b85cf03da09ec83e862503263e023a1c8710e850d7e1af8412a1bb0e441e350db81b21d164308744a1b31d5443787d0900f219c40350d783da089286ac4210ba2116a869c5d30ba2196a868c0450142026a867c2d7212140ae26f902aa19b011401980a100b11dc63e287708b9b17342e5865aa19710040d850c984f6006404f50c7803209ea862c2ab013e064c0af50c389be3fb429a50c1883a05444f650bf89d6049285ec1f304f542ee37c8534a17300d4080826100bd425e01b9096a16f116c85ac4210cb542ce2e790aea1630ce41e8508ba116178a857c29b16ed42b60f68272a15707b410f50a382ae428c03d47bb90e21eea854c83f0bc5429e1c38414a14b110421e883d108a21bc40f87550e62043c001806ea147112c09150a188b209ea84fc037210307b4840509d89d604a284dc84d0f7d1cce3e28732a027110421e9012a0d3110483450998032026a84bc29b01011dbe426876ea12b1e4c1775093808a028481f508b888210f484550538b9e09ec8298276902b21c440a50918b9e1892847c391211b173c13d802108b5422e41e886f0eaa404a844c0a305ae0272843c00f0131421600d90838b9e116a840c29b043d41fe26f8534a0fb011404f507b85ae41e62e78b76a0ef153422f815d09be14d428e85210dea19ec36f5075808a028404c50738296140a838c0e7100541be02280a7013141b61c8906b8b9e09ea834c14700d9419e2758122a0cb2e740388a28a0c7057403d5061a07a1fda82fc6950d2214e282ec6950d2214ba82dc44d059e07c413a5059859a026a82bc06b0e5221bc3aa8135202541561998224a01f04bc81c80b9201d1d6e426875aa0a707b4154505183da09ea827c1ed04454136822806aa0971b5414881531f13178c7c4806ca0931124823c331065e008a822cf890bc5410e07981ab00b6410612282f2a07f0b5c04d503d903e1e52805c02b201540ee23080809f6b11747da503980c2009c0a08068a06f06140c483669ef308bc7bc5035804e01bc7c485e08a6f207c42245338a6e1144299503388a6116429850318c2a183422d502f8d6e1b7a816c32b07060d02815c54d0a411fb63f68444a0531f4c3f85027805601ac812c47b20471ccc3e287f8a0430fac20a4ff38922146a43ccff310f1407e39b901d90e220fa1ccc32502120e6280dc325073140661a9834f0331405e43d8878a02b072420c50138172043a808d00700d51f4e43887d2a01f043c806cf8d0e51402e03490098852401e39987c50fb50d8e1b1819890ef1a2c7bc47cd8f9a1f3c43b47ad90f61eb2802c7c90815400e2bb865aa003040c02b4fc5864a0f7c084868706fa037c7e24fff8206076a7fec4a30cb53f8634383711fc13f9633c8fe49ff70e1c1f583110829200e34386631f061a747f988029ff319f41a14fc582f20d2c7e287648f3f05446c847258e4a1e7a3fec8750ff93fde6cd843b1b393fd6195837f0cfa0d027f9c87b10c53fae1bd86871fd51e0642987809fe317bc20e4fe3876e3f8a7f7c0f90e4621aa1a2c32b06893fb635986de9fd7094434e8fe98f02214c4344fe786560dfc1a04fe58bd61b7a7f1c37b0d0e0c8c33282031fc31a7419d879910c93f7e39588710ed53f7633e86e09fb70fac20d474f90ce1d3a42ac809106b214c41a47278e4e215431f479990ea1e623d0c7270f420d2a3bfc8670efd20be43d882e9f2f0d2c7cb874c9f373e6c7c14fd98ca60d9a3a8c37904a203e43c088530ea11f1e3e3840a8ea7040c02d47238e461d4a7ebc32d0d221aec32d434386560d0a7eac6a9072f0c941cb4fd3840e092a7e8c87b10053f3e35986fa9f9b17245bbc1ed04e91d1e3a380d496eb07ac12147478fae1b9e42687468dc71394091433f86560cfa20ec6e70c861b8a20cc41d069e10625b9cb7716e61c0c5ba4fcb854e118401b807c9f9321043eac8610fa93f1e1ae84148f1b1e347e2c8670f493f0e150807c8f1f214c3c74fc180520a0403582ed1f7f1cac43887929f7b0b1c3114fbb80d61c7e396871f0faa10aa7dcc84d10313ede2b480310855122e245865a9f6b172422d4fb38b86116a7d8c29f0bf13ebe3ec877b903e1dea7d6c49b0a093eae273865a9f5300fc7d3c2b501113e96275845a842700a4109806b80c201aa044c06301113e8e162809a9f430064009826900b13e7e1c4841a9f3b12ac7cdc63f100a3e6643a88568fbb21bc3ee4f9790f61e827cac25d00b13e4e01f80889f23099402c4f8f8e521cd6437873481f703ec1b34f8d90de1d527c5c75710e21cda7c4c845103e1cc2109c2131f0f1cb43bbc8610eed208e41288229f0b0f5419283a5072d3e0e24184aa84731a4c11c83669f030fc435d83a09eff11dc04f461d8d2218747bec23f0b253dee03881c302d10c1618280710551099e1b58323041a0edc19d425984ce09641b34f798aa6163234cc6870d31) (ReplayFast.packedGroup 6 0x138c8885141888e114428e484f903e213a89fc475013107e60fc80d2a0b311dc82c51318162117c898513da2463c3a89dc411225d44e6015828f0ad23eea89bc6b704f144be023912ea26b0914899c5870b5944c614b807ea24f02b4893512f80920d9a831c45f20c5279e2b489e6a25b157c2f3512b88e6137c2a68530a25310ac7e485e0a24f117c0ae9125806601ea891c0b3223144860f69116a23b10ec015911d08f9447e0ac86e2a23b1fc43958068a2370aac13a51198206017e134805d80ba003c02f51178b9e0b1c13a4f99869618fc7cc87a28453098c1b342218452004c1105115809a0b6404d5113831e0d9a888c4e10cb5443e1358366907f443c0a3883ea21f367409d8e548f570d2c3e787aa8eaf21c43ab510d853641ea85ec5d12179442e2d985b10ab6164a884c39102d634f2883c6710dbd44161328228a20700d413290d6a2030ccc86b5069881241a287ac4eb032643d287fd0ff1b32362c0998dc8a1ff43fc09781491ce943fe759813d1ca143e614490f88e5721c439550fd883e116a87dcf350d9a3cea87cc27d050641ec6d450f784f63e061968f80909b25a44ba870312e1206640c884d0fad43d60918017013143ce36a85e284df09bc22d50ef9f7e0bba86fc2d306cd0e8619683ef074142a685481470262052c6c850c985ae3dfa854d0a902a604fc6c350a99b3e04ec72b491991f624741728918a14b01c444b508b8a82140a3dfc32d07411c4e43886c12151110620082ee857f174c32d40bf888202fc233846508de0afc7154441817e11bc23387131c7e11040c18df5026e119c23781831bea05ac143843f0f7e38f436a908a8f7f119c23787bf030637d40b58287087e117c0ae902b0d82422a3dfc1831bea05ac143843f1afa42942f186cf1c851106236846f08ce1c4c72080bf08ca11040a68d7d20ee054471e444188de119c3898e3f050e11b472080bf08ca10fc21e84411afa41dc71e86d50bc6210c42687bf1032140c29d80ad21be0fe486450df8206077a864c3cd07a20e442e7906506723842849c4030799419614d875583da09e2220c287088210fc3aa8e429067219c419504b8b9e09da389c713017d3e260a681511bb51e5e3e2879683bb07740ec8d55871210523aac6cf1f111c4e23282bf831641ba05fc0bf08ce0afc2378e2b08da1c4c7a043798a823d0a05fc467057e3ac46e3814108ce0afc6e38f3f051211b47a0846f1c56110421e806d0e5221bc3aa90df02d6064c739810f022202f405f837890af3cf4422c6cd1e851e562e7905086f310fc1448eb1088201b4398881f108a178c35485e10cce1cac438876b0f2a33fc6818f4308120bbc17981ad045a0f741bc834b0f463ccc43a85610f1b215c31f42bf8f1a11b4237846708ca0afc71f90931ed532468328b0a857f1e3415f846f08ce10fc21e82871922355471e86d5029643226aad04b08ce064c6aa813102963a126aad04b032605ac23290931aa943b608283669aab0a1c2368467087e3d9c36a85e3107a21bc3aa8d54a0970a1c2378467087e10f40a1904b1c7a1b54864c5e31086213440c85030a82390a825c46520e9354600c822299230a1c15f846f08ce10fc7628e010daa178c41e884310de21343aa87bf192205ac0c98e55027e404a648c46708da3b242378e01057e3b14232815119220f341c88d3d85ae173c8644c9188ce307e2018eca8f1b0afc2378467088210fc3c68d7d1c7a412c71f478d88ce11bc15f8c1f080211b42328d5108ce0afc2378c1f08da10fc1438c9102d6064c3c686d50bc620f4422886f103e1d5439890ec8f1b34f469c8ddb0f1a3a12648c46708da0afc64890df88ca423e16b907c8ecf20943b34c91888210fc7b3904b1bbd307e220843f1d8e3b148258d9c857f152c15f483f8262363a15fc46d08de119c16f8465087e106460f82bf1c8238fc7008e43050e100436785e3107a210c437884d0eaa1efc648816b0286119c23784df08da39046288c5508be11941e68391202620fc6fa5069919a116a648c4df08be14d464883cd0256148428e867b2185324622f83910b9e423422d861712dd20fe0ad8b0b119a049c28e845b018619ec2e642bf983e0afc233846d1ed61c4e2329092857f137c60f82df083210fc14382bf0e26178c41f884310e221343c987bf028632426aac46d08ce404c7444c918802117c16f8883211e18ca441ca2721de2e6a389c46d08ce119436790931edd0afe1438c1f05be1064236846708ca10fc7658ec90d9e100c2f1883d107e210c4378871109a1d543c988830f7e1c4c0b581931caa119c64882f305de04dc15f471389be117c29a86e90e261a5c26f853505e60bbc12282ab013e006c22d90310c362fa42d586792185307e2378467087e307c6be8e3f1c02390c14486cf208a41a260fc46d08de119c23284df21e6100460f8d519a8235146ee828520d21cc440f879505de0aac83e816b03261e347434c1f880211b42378467087e0a1c86f816b0326354436785e3107a20fc421884510de21c4426881f0eaa1e4c3df873120d20bcc1778c1f1b1e04c415fc22d08da11bc220843d079a0f44192836d07ba043c05e82be9aa337846aa8d510f1a3a2a86fc28708020b7c236846708ca10fc83e85350556437c36785e3212b20fc4389094a1bf10647b78d530c2e)) (q (ReplayFast.packedGroup 6 0x1b16155809e89eb1c4c79e8f3f09ea11c47a0912122de10fc2388f4122421b1227ac7131e7a3cfc27a912110ae45a48b7411189ae04428b6cf430d9a14128b4c7291e7e1c4c79e912102d601848b6844322d1215e79f84f522421c4c79e885722dd22063db8880a2430a248908f0e90af1c4c79e814f10ad42e62f184430a05215e85c8f0f1e7e0a243978fb90e6214dc3898f3d10ae178c221850509363cca8bbc01304e9215e79f871310ad45d624d842ca17313d43898f3d1e7e053c79e91210d8a16ec2dc844322ea42e473951758e5e3ee489087291f1a1cc429b8cff1a06216c8b58177072e1ec442285e70a0a19b424a87c4a17300fc85c51718a76211428150b98e521f7439885371a023414239854f09d614c441d84a91e861b342f3855f095e18bc12c85ad0b0e10e2362c7310a6e451a27ac7131e7a3cfc0308f410b6e1b140b5917121723c3c14482b500da022c39b901d0f5213d42f150b9829e45c42db806122da20f485c806ca2e7060c73951718b6e0184394916d830645b473950b98b6e09f41478ee5006a09740f682230abe21142ef46c59e7e3d043898f3d19fe340c85c8f0f05121b148b7c14f00d91b1615a82890b6e1cc43948537207a213c39a85e305da0bbc86786070112022c36686c5045e0f641b986f100761dcc43f50b98a9e42e28b6c4d70f4945ae26b91618172044a85ccf411e7e1c4c79e90b922c1459e88d8f92a17304ac85c806d01663404682827d051e3b9401a825d03da087c1118681205a077c02a913b881e44ea85cc5b70e6214dc85c9147908a178a85cc28f1dca097c05980352172451a43dc18b1c551c4e8b3816b10f61c4c21e91698306216c73951678e26459c715887590ea02fc787516788de1c4a8b2c28910a1448613e828f22423b928b1c5790b1e15728b0c0b3227b040c0ec488584021c62389c7131c56062c44250c788a609d2442c55110f621443898e2b227a21ec4428f3f218e3d048afc47720dd431e398853709de066c2db85e30bc21b04333915f0556431c37184e5002e1484223809ea2bf213c81e82ef05da18241ed83730e021a9420687cd8f9a1b5a863c2ab09be11d429a902b013e3e0422690c68e2721ec428871302d61ca48aec73522a5456e1b391598b22090a389c87b0e26454639b90f18e562146013806a8e2721ec89e8f4321e2066c67f8d030e2602240458001007a00ec0358731207a0bbc1ec840706961d9c09a81788e27153426f8f3f110a21ec89e87131e8211cc29a853105be019c15585cf20a63e043718f330022005c015806b0e521f748a8471389be15342db82b50e2614d437490cf10962144395873f22af01ac00080888e27111c8a7902b0e261cda878c87b00da1ca439a90f102d6454e01f8086a1e33cfc89e887b00da2214398884f0e521cd43ee90f11ce613943718011002e454a8aac26500b5454e2a6914f0a6214d437490cf1e82173c8a8c4a9007e3e4c21c82ab0b0e3ffc081805b1ff6188a8a7c4731e8243e615a8f92a1eb002404350f1a27a21ec2a684df020e01b43948061004e02e47bc50cf8b6e0ad430450c382d6041c7c090bb8a9a137c2398534a0171ca439a8088910b221478780bf2016415e71590358316403e23a906ea017221443d81590a9a01840138e73017204ac03787291e1e137c7bcc735007e3e4c38c808705560ad40f1816b1ef23d027f0cf810a693f163ff84a09f07110c2db81131e8234f61c884771a7907a60f487e69ef311cc41d906b0a6a1aec3df488585be44f243ac46501560274166887490f73cfc144913c90eb11b47a04871865a43c2437c4732185219e030900a90c30194807485f80c240d242ec02b1f75216e013905690b30a1c87c4853833a3f12424c6651fc120ee23990ba90571a2c7bc458d8d1616321cdc325073512ae34684aa904b1a347c1469b8d0e1a6a34ec6870d391bc634486f08de71a2437946ef8d121bba086c0650219044e032811282230194088410f80ca043a045c06301150cee191833a810b018c042408d80c60232043c063010d01a6030806880db0184036406f80c201ba3f4c477219d1f3e23a90f48f6f1f3c3db47858f9e1e123e2c8670fd11dce43387728e431f1439047c38f8a1f0a3afc7c50ebd1d2e3e2874a8e7f1f1439f47a990e21ea2006c87100191dd6438877489bb209426e480b904a202a3ffc8250ffd1d86412876083d3214c0f4482990a620aa3c3c8530f0d1e3643a878c8fcb21d43f2481f90ea20a23d7c8750f5d170643d85c08f1321ec3c44811903e22123e0c81f0f811c76430871c8fc321843f047a590de1e9238cc86f0e31203e43788488c7f217c31f47eb90ba18fa3f4c8590c7d1f9e42d863e8b8320ec2e044dd902213723f2c80f09b911163f484448fc71f9c22247a98fca11123d3c7eb08891e963f1844486971ea41a547a38f4e0d2a3b9c7a506951c6e3d1834a83d31dcc0f4400d8e360032390c72100191c7638e800c8e331c640064f9388de018c7c94fcf8d223f3a37dc6910df5123e20f848e818b0cc4062434186560d027bec6931ef9164e349859284cf19bc133455d8842157288ac47722293f3614e8fcca29b124428e505780c2415a8a5c01d04e2049a8a4c29516ed451e680827d03da088c10f86810681451614a8222a287087c3408fe6a223) (q (ReplayFast.packedGroup 6 0x47860538045207f11dc81f51df8aa207628eec7370e5601aa2e3c5c723b7171432d51d98d020d128ebc21f0446160c1a051d5886e474e15585870c454746888865b0b8e116a8e2c62b0b8615fc8e251cf85ae09ea8e6c6710dc1472e14c85f8a393007411151c7870a0d028e2d1632371470e27184e50f7d47062e4829904e946fe13e806aa37b0b5c7e651bb9062207c2b751b988ba17d48dbc6db21fb1b6488890fd0cb5426613e82c5213209d28dac45d0afa15dc88885210a3a1b647fe51b3826a236a8cfc5c30546467a8d8c14f0936219a055c4f5015646be2308033015a46b614f807ca30711dc83a5057853209a4318831a815702ac82b448b853a07b4132918281573ccc6e3802b015604ac03781030e521f7439a84f50b923404682846f007e448c78780871f2605ac15582b51e8218ac8d681cb08e645a431186f50b0e163c21c84a9098e13342988675091546b627a91231e1e02ac0958dc71e6600ac03787290e6a3e4c15a8f41055617243ee846f007e021c0b5810300ba09ac239854f22d2077c37c8414a35734046828019225e09ec1f884730c4946a67c78f92a34f1cdc395806ca3431a0c1a051918c5646448d085f4a00715f480147e78ade20a43f351a5888e114c2fc51a3906a1e8a8d0c6c10a09467e31685f8815713d413e80ab08c200cc056807c8203170c31585f8815713d46808d05020238ac0558045014e00d47e682d3059e03ec43a519d82060152055c1011c56371c13e84f51dca0a0478785c9058a02ac13a8019012e06e4318831c8203371c13e84f51e6604048ce82811e1e445c31682c70032004c059831d038a015a8cec4f5005604ac7729199a33201a28cdc4d7022546663948735232b3f348c3c2ab1f2504066e391871dca0a0478780b31b8e461c772828122323c3a07dc10101f546263ed873300d1461e041827d09ea17247e681ed04f20fb48c1825d04aa0b728c1c035230315fc111517f8c6215fc2fc517d85563f328bcc3ed0f7d45ce33d86e0a2e300fc03080690e521cd438c80892237078c88d516d893610a286cc2831dca173c8328b7708b60b5427487bea0ef43642ed4a07806e0a8403c487584ca015227aca071c56062c43a84f4940f11bc27a487b883a281a222c4450eb6176e05c8139021d13d62ed887b09ea371c056917d1e7e13d46e390771e6600cc03c829b1dca00c42b49175007e176c0b587d121131cd404350778bb645f483b816b09ea371c844803f02d644f63ad873b010d4226095815711b639ca83bc4d722e51b4e39b80868bb713d46e386d322da111c2ed90891c55176e27a8dc71e663cfc83b802f0bb646248c0827d05363b942b491750fb214dc7a18ba18d9a179a2edd0771e6600bc27a8dc70bb63cfc5d08443006602b403c829b1dca15a48ba87d71f7245c489e49e79e7e276414d8ee5232a279a5d1c0b1052e464c009807897433ccc01785db1e7e41dc27a8dc7006602b403c9183230d176e8b6844d1e6641dc27784f51b8e3cfc095815700ee39cc26b849b22f217642ed916b072209e483281f31dca3d0c20e85690d9a2e8c5d0867f0b09176e24d802f0eb23e343ea881322ea175e2eb85048bb3126c01785db0bb2141440c9174a2f33cfc83b8f33025613d46e381571ce6135c031917f22f1436686c9174a32f005c02b519589de126c4f2867f094e19542c2516d9e663cfc83b84f51b8e00cc056807b00fa04ac0ab829b005e126c7398ee509ae15a48ba87d71f7245b28c9c297222d3e962398fa4a32313448c7c47308b54636044873d207a0bb28c2c2ab0111421e36685e29f1741945bb82ab072202247c58112a0ef1b4c27a8dc710963cf246dc0b9021d235e3ee8434909711cc83b46d3909638ac27a8dc701461b4c095803320ea111c03d48c78ad20a6c77246d3909638ac27a8dc701463cfc84386d31e66461446388db05363b942b488d70b46462e081805ca30b3cfc7a085b7230a3cf44258e2b09ea371c05190870da63ccc8c587a5107a17842b491471dc9462e26b87cf1ce51b4e84384f51b8e3cfc8c28f3d1e8216dc0cd81571ce6019426b80b90fda1e943a5875f107a043c2f185e10da63ccc017849b0ad2035406c80df06de0cec3ce872301f1421e8c28f3d09ea371c4258e2b01463cfc7a085b704fa3ccc8bf807f00f2111c843517f89ea371c0ab8e7300ca45fa8c2c4f5224e371a425cf3f1e8245f42db84f51b8e46148c4884b23023ccc01791878536461a8c4c4f5015a371a425c84b230a3d0479f917d0b6e13d46e38f33005e451c8c3cee50ad217847e49174a28f00cc14d8078909713d46e38f3f1e8245f48a38f0f230a055c73982b509ae018c2db87a90fda1e94425875f107a18248b585e30d5e0f84366839711021bc28c2cf4122fa3cfc2db84f51b8e02b48c151479e7e16dc8be84f51b8e02c48c18033228e0a5c03c514789ea371c79f80630b6e055c73984d70f4a20f48a38f3ea2f31e948bc518380c613d46e3827d1e664604019807922ff00bc8bf5181825601fc03c844b0022048c09c8e72a2ff3cfc27a8dc702ae39cc26b849b0f4a1f4440991750bba14128bec4f51b8e449c79e516383de458a8bdc6f906cd403e34f85cc89eb13d4715818b09ea403c7155179907a451a8b4c6290a6644862c38857895210e2389c4750139) (ReplayFast.packedGroup 6 0x42de26f845d0a96147429084a509461b642e390b6a213371c05c8f9500521bdc7158569051e01bc39887290e5a14dc7c687d5085a124426f854b0a3e1b042f284430b6e216c08991091e813e0e6e392191f2a00a479f828f1f0601ba82bc2c520ad484e26f8fb4a2031d2c40e4f959e663e546e3802b1dca00d437b8e2b008a02ac758814120721cb43a287d524263cf424d91750abe099402d80f32202036a909cdc70dee38ac772802b006a0114132805b01e603fc0829212a44f108c4b5521384ca13940558eb11b8e40e43968745028200d437b8e2b008a34046829227244a484c0118225089e112422b834121be129433e809f04f6045c2915227806a1bdc71580451a0234142bc8581244e484c011841f08ae196c86f839f04f5489e00e80c30cb60e7c2e990df04f5484e37b8e2b1a0234140f59212a44b007405b82250666034a911c6330b653e567728f331b8e00ac0558eb11ce604bc034872f1f721cb43a287291f1a02e47ca8f3d09ae126c2ed90698a02069406a4f9581563ac47398dc7025e057c90c86f71c563e547878d011a0a137c2a5922308ba147425284a30b8e3d0c20c9068a44702ac7588dc7005639cc09780690e5a1d1405c854b09be057c3ea87310a6e1bdc7158f951e1e00d40228f3f0512099402d80f301aa034c24883330a3e1b0491184230bcd488e215855f21ad488686f809ea43f0b6416d8366a43b152c28e50df859e437a90dc195032e0d9a7cac035008a02a47ca4f838e521ccc7c684d71e7e371c0558eb102921bdc715804500c202e42ed816b013202a478780bf1f061fb27d1c0a91f45486637b84751c551ede3db863ea42f16dc42f41f983f21c6290ac2db20f9484e1b3819124230e7409451138322444a907c7ff0fd51bde6e380270ded483631880b48def02ac7588dc70dee3cf40a480690e521cd401f91fb1ce613ac237808702d61cb43ea874500c205a40918011002e02dc799849b22ea035444280f322aa3b92905c4d702de44f4087520980320892128c7a10efa0942903c39d073e1bea902c6250b2a18a2901c16b010d48063b7873aa2e303dc0d6836b01a5404e0b79013010d43a605c80d48def02ac7588dc70dee3ccc874903908de00fc8b880ab1d6200ac8fd8e7309ca117403087290e5a1cd43a28f93010e45f40b58ee502821b8c05b854b0a3a1244442842ca2e302ac75887db0e6640e2874c0ab1d6200ac8fd8e7308ba3404682812b00d21ca439687350faa3e4c87491711e820ad478791ff8b920a6431885f8a2e311742e1862b08e63e9421091b8a1d3152c272845d0abe15f42bb842d0922146c36c865b01864216256848e8def02ac7588dc70dee280e8f987368def02ac7588dc714063ccc01591fb1ce6139401f846f1a0234147c9808702d6050481c86e3024a1cc4394872d003a02dc06185370fba1f54842854b088e1134298853509521aec21c85870dee45c42ae90e90552196c134869f0b5d47f618685aca3f700fc237816f025e47e60438f8f00d1280e6e38f3f007e11bc0558eb1010604ac799802b00d21cc4394872d0a6e1cd43ee87d51f26137c04382ab02d605bc739854b210a111c22685310a6a12a425684390b0e1bdc8748ee5051e15a48768f410c4618bc05a82a9140543a66808d05006a09948fd85af1e821a7c8b190e88def161c2a58531095e12b429a82ab1b8e3cfc0558eb101063404682855f0dee3b9414790ed1e82188c7a1862f1e1e02d41548419081227f2876c5b70bc11bde01a85810af209947eb865b02521bdc00b805b16ea43b2842c54b00563cfc8fc90851dca0a3c2b4842d0922146c36085e6a10b00fc237803504ca47ec7a084730a6212a421c90850b0e016c25d85aea3f70ad4787914583da45128fcc02b1e7e157c21684910a361b0433c886f1e8247de2db85dea3eb170c7d2471f8e3e01a28f9c72b207147ae2e78fa489eb09d413c823707da0b720ebc46123d502ae05581d709ea47c623091ef806602b403d51ed88c20a9c01b8080a3d70a7c04051ab88c202c4152807e83af040c0eb5191a00e45d2861c6e70e5d09c6140806a83af02ac6808d0523d609c47158045014e0174135825b03ad132e0f9855c84e347ac7878dc70996099477282811e6600ac035872d0faa1d1439487350e621dec135824500c202ac237803f1f26021c155816b21863cf40a7849b22ea157c44280b7001602e41078e73018e048451e88ab04e24642442c88501b1430e05584f51a02341422e84df0aa2076c28e8521094a128c36c865b082a0f9485e44cb9b8e13d479991eb1e1e00ac8f68ee5050201ac39687d50e521f7439a90c3007211bc7c982ab056a3d042e4862b23561a842d885b30b0e157c21c842d0952124426550c3a3d63c3c6e384f523da3b941408f33005601ac39687d500b60044009801521863cf40a7849b22ea157c8c8c72f1f721ca439a84f5015611bc01f8f93010e0aac15a816b1e821724315919120d6111c225862502463e02861cdc705023ccc015806b0e521cd40098011015611bc01f8f93010e137c15582b502d6048c7a08e73218641aa8f6c0350afe45f402d8f33003200ac111827d23bb47747c951eb8166017a43ac03510e947a61608274a3cf1e843a680f883af40dc04b81d723cb0f9c20a51e3814e11dc88a903720dd)))) (q (q (ReplayFast.packedGroup 6 0x5144388e731e7a1cdc22f84e50fa602048b8829f1dca3cfc799921d1a013c3e2af905490e304740fe812b006602ac75881451e7a117c03d80af1e1e04b44388e72a2e304740fe812b01563ac48b89096940f02bc503517188be45c28e7c5c30c49231e34088c6a38b173c8e75171828a3cf28a9c0a12359453e2af86c10bf9436635b87be9a0b0a0c68250b788c246b2682c5b71a0a371a7bcc0a5052e0b1403e809b089a006413a4f4189d248ba682c5370f4d340e3d5886c9a0300c42b4842c99ff00fc237808693cf1eb41cb48c7843a0d0a0fec1fd10df04746828d010ddb011401980a100b2015c07f910f08ea0d260cb907483fb0d24739811d03fa118422f8f3d1e661bb413e807700ea279a376cf33023a07f422f8f3d0936118479f8e2b006600bc37687370e861f4c8ba855f0ad2231c77246ed88de00fc226844b023a00cc6808d05010e3e4c0b582ab04ee09d41ce801d0032048c039805900ae03fc88743499c5604740fe845f1e7a135c237834886f30d3c3df434981563ac405c816f021e1d6c39d915283fb38ac0fe83491e7a3ccc017811d24323c3c37688710e6e1d0c3e9881522ea21bc2af8f3309360474019802f118e3b942b48f3f0b9202ac75885fd0d820de428348c784ca08841118333003248ac06d487189d611bc01f811d0112211404382ab1e8205ac2e78fa5003e0084091807104e91bb679992191e1e126c08e8033005e01f437687370fa645d4437d237118e0472376c4eb08de00fc08e8d011a0a453c044884505563d0414f829b21aa42342e78f3f1dca0e7c7d28569083e226c44f867f0cb50d260fe8e2b08de00fc08e803302b601ec0578f0f010209f427280631e6634142a5921d0a3a148425184a50dda1cdc80e8349016e049c35b8871053e425c2398f3f1dca371c7a046ed8a963404682914f010e211485b816b10de3d021a4c11d00663ccc01787430fa6003406c842d03c60d220fece2b08de00fc0558eb11ce602e40fe920b1e7907f673980b91e6638ac2378063023a00cc01780ab1d62137c2a592191e1e3de436987410fa2078c0fe80d9085a0d2619982010abe3b94132822483fb02ac7588e2b1ce605bc05c803f08de018c799834909be152c90c8f0f010e1cdc3ab810d0722043c221802f1ef21da43a09171107a1b4c08e80331a023414248849f0846487428d86c1248201c492386ed1e8233fc79f86db0b8647147a1841908b63b941a28409128207f448e4cff823a179414190d91dca115c83246ed81563ac40b780b9007e11bc04387370eae043c26d84d908861cf44278cff1a060ad47a18409245a18240d6858b0b121bb4924c0f51f31491e1c881e308a609e2920c11d00fa09f42f29236a43304747d3c033243121162388fa6869304741a48845246a38aa422cf33023a00fc2379247023a49040578f0f08de00fc1a48f332492492c79e849b22da1f443eb87350fba3ee42758087011210d40b582ab056a12a47a085cf108a116c79f8021053e09d2925d24d0692139408e815b007e49040578f0f249211bc799802f249e1b8c0b5924b010d493e272811d02b63404682801f0186116c91ec5cb0a9648f2926c34909ca04740ad9241015e3c3c799802f1e820ad47c9924b8e6e1f4c214921d89224872924cf3308a200bc08e914f0e6e1f4c8b684291e7a12440ad921ca48311bc01f8f33023a4904923c4470896117c2308f3d1e7e126c8b687d10fae1cd43ee8fb9086a12a49018844a48b1b34921c5410a0d2116298853b108a141a920c349023a00cc799807b00fa056c13e8f3d22da1f6429b829f05363cfc7728f430ad22e821a4c3491c5611d41a48e2b023a41d40508045006649040758056a483047483a90d107e6028402280331a0234148878058a47f0284022803300ad0d267398f3301563ac467f8d03069115660198f94869305bc237803f017200bc36980870e6e1ce43ab87d30fc204340878437086a136426d85590852127c3c687c5100a1ec42558349072d48f6290851d0cf61ad432d523b8d760fc437d516d805e45b291cd23502c548de14f8f3ea46b11d40c99074a46702bc918c2a500f948be2e9845aa45b05bc238808b0c0e213c39e5219815e3e5614b807c8da7019401f816f001a1b4a6e3c56921d904766e380ab1d62050408e4f838a96146a48cc45d0bf11bde0cb907c823b371c7ca80290dee38ac02280ab1a0234147c192191e6648b4787828100d21cc439685370e8a1f5408e89191e7a05a424d9175032613ac04f8123024a0b4c05b80c104da03648878209154924662728fb5002a107c00f845d21aa172484c8919011e04a41cf826d0cb61b6c2be85fc923313947da8021083e172422e907d04f60e7c08b88710db61294291411d9f2a371c7878281015607d437b8e2b1a02341479f82a90ad243b47a085cf05ae09d4009804520fa063c0c8910f00b604142098367123207c4011811d04e548b637b8e2b1f4701147d1522b81e6016a887c25b221d48a608280ff06cd442608280ff21bd4266022805700b2041407f825b21be0d9c0c88096a0af02a482b50699f4209d27c1cdc71f2a00a40558eb11ce6057c05c92191e66442479e84d709363e0c84c806f10b61cb439787451f7241a284ccf950dee38ac6e382811e1e17240549098a213340468291091e7e) (ReplayFast.packedGroup 6 0xfc71f48d789524b74394846f11ad3f7e3958f3f8fe24ab25f3c86d0d392dce2a583c10db619ec3388fdf16e600bc05780b301523cfc5edceb50a864bc497a4b738ce219ec36d83c10a963f7c5b98405087602cc7634b738ce219e433d86db0782152c7ef930f05be19ec33c86710c8a197418983150c5e16bc2c9822b06ba3f3c5b98feb17b6108c5f3530f899e014c2d94fdf899e03cc79b80af016637547a992e51d7e10142a181b31fbe40e2932cdd525ca39fc2729264a61b0ce413f8ab2a61740545c35309861e429a983c73f08fd4c1612f8220a60748040d8530184964bfe7f4869ca5fb435c1544b01862a106255ccb0125de2ae297dc76f0fea11ea97cc72b237d4bde17e8274a5eb02ac6e58e2f00d211ac93c52f38fe211fa812d02500d14bc60a081431b954b9679b81431d7d3e662a98f98a5bf0e2420b50898d3a207c4324f09840e08241e84e8f867227725dac00f24112bbe234847c948701c496f49cf88022c021e0c6db1ec219c433c86db0cfa273c1e08bb501e63d340178e8f1bd60534521806f0e621cb4395877b0e8a1fc45778e4b008a016401a8f090672034c06d800b042a108c5084e8f805e117c893803300f63b4c02c812b02b6006401c80451d1e089472580b902de3c24237833901a642243a04bb59ec22ed46f580a11eda392c2d7846b0b0e00fc21d84371dca11f25dacf61009e03cc7a68a43176a040c7694bb59e9a0534017806f0e5e1dbc2d98bb51c9602a47988633080216bc30981ad02d63dfa5dacf4d029a00bc037872b0fe22bbe7b68ae988d621ae21d847c87834b941e045498cf619c426743c195d21b6c7a6867b0782053409b8deb1d1e13942a8926487831b6c33e89cf0cf20f045da8a3e87831b6c33e89cf0cf22ed4574819b0cfa19ec33884ef15c62bbc1be83c110d61544411854915cd2ba636d8f4d0cfa19ec33c8ed325ca050c9788ae315d23d842118ae0a5e31b6c33e89cf0cf22ed2977c30908312ed65da8f4ca5cb19ec33892e4a5db05bc08652e9803a08925dac339258a3c22521c27d0516088478449cf8db619f433d8671176a290c4e7845f00664b9403d49cf8db637ac33d8bb50ce24b944e749e588de4a124e7c67b0db619f47a68bb5029a19c452189cf13ba033c4f24a439e9a3d845218deb029a37ac9748ed3014e3db472592eb88d6018488e52e9848a3d341348f31080237ac01580690e6240f47a68f31050a0bca521cf4d224e02bc7698f310832050c20092e514862b7c0678b02a5cf11ac23d52e58a22133a971c4df02b61472970c4df24c94b7e26f851ca5bb053403452db829a4b3e145806e976b1b6c7a6867d1eda3d84029843b14220ce41328f088783198c34d43bd8d0e0df406f877287630ef41e083b117692e165c292c315660e8c55b52c3970a0e9c1d68b86971f02e401392c302252e1655a8b8507722e3a960c339194d2e7696792c097274b6c5ce8b8d07462e4a96dd2db171e0ebc5c352db87520eec5c252d986460eb442452d79f021892074c0ed01d2008a96ac02b00d54b4e2358088a5a30b4416a8366a59f0a2477452cd8fde11f2965c7ef08fd4b2639587f108f9279e35483df13ce218a963c6950d1e132238fc02b0e3d444619781f322214b160f6803504494b0e3ad872f00dd3b5e148828f1dad3ba67748f1305163b7a774c28505023ba2960d2b11b9609fc6d852bf87e60fbc83552bd894a444295dc03f01094ae6235847ca56f40a423e52b5805e10a2959c47d005e49ca958c28905060a1c6d452af8056404421452ad88ce11f2955c45908a24aa634986910c3d43c687887929ce70bbc05f903d1ce54a9e5518a95075e2a5a952c2ef254721bc7c952a19f26316a94fd12f00b503c6008800f01e14a762db84690f494a6e8448728a5330a242f1529782d614c294ac033015a015a949d277252310ec947c7f1251b1f4c8b6528b89ae140a292c03f086d147e28f844b0a494a26097828900d9047e22c811f04f54876015921ca50f015c02c8237245148ce0199232a08b41140375285807e10d2941c4eb030614c2940d16b01b20ebc282527f8daa14122edc4d70bb549f614f927b8b9209e240ec8190a091d7e3af881ca4f3408c23f527788763cca93ac027029e01a2939d029085149c60158068a4671184919526f88ee4342936c5a1044517fe33086988bef17dc22685fea4d7037c0d280f8a4d30b6c0c4809ca4cf10ec23d526588be057428e52638b9e4522930c6b30db9497e332869ca4bb0f943df525b839a105a92cc6a50ddd495e1fa86171f9d495633e86b70f7e0d3c1f68fcd0685103638083db08190e8608b83a0a4a710fc3f9847ca4a311ac23e873f0111493e2e185faa31f137c8c7524d8052492e147806aa48f14f423c51718e56150c8b8524188f213c42ef52378f4a20f42f14fc3806e3f0a419c833100e163431e84aa87ef40cc29783f70df548be3c0879aa45b0564272851ca43b052403451db895e03c22d5c68f0b551ad62ff85f90d6a476a90cc71d0e59062e23a818b013145c63f8847a8e7f1cfc3fc50558f4a1fba369c0b90da53cf60b780869e6714fc23d4ee58fc21fca758d02300d139ce3fb847c9c57408c035487189ae1ea2437c7350f2107f639a8cfe823b005c02d40ab90de38ac08e803303fa04ac0558eb1025a)) (q (ReplayFast.packedGroup 6 0x486403552e58a9a076a806c4d72626403403652a38d5e1bc201ec55f0e3d00ee01d803d0ee503861f48416817b038405e523d870a19dc1a14f7988de3de221ed09b0e5d02f606f80bd087a021a8d3c6831fcd457680b877ca1ab430c0374fbf8d06146a3f1c7d50fc5239e44e80228dc70e2c810455982fe055c851807b002e111c04c43ef85e63efc03643c1847e0b721c6c38d06cd03267a9846726aa156495180c9262e38dc1e08dd507de3afc26f854d0dc604ac0ac91a7007e11cc7c98087055605ac7f090528dc70fbc75f8f5308ce03242a684df26aa11cc1e08dd5262e38dc9518d231a4e040c01f88510e521cd43ee8f93010e0aac0b585cf22d214c441d84af221e239c02d801100261b8a473c01700321b8e37190f687df3d4c1e08dd508ce4ca21e0cf5308ce03249aa8d231a4e117c1f784e502b60f040b586e3003e030c91e8fa487833d4c23380c908be00cc1f7815b010201ec27291271d7e4c5c71b92a326aa156478e8d231a4e3cdc20093390556173c8a5827b073e4574239918f21aa107c32d83c10a4214ec473515da62e38dc7a9846722ba1da2473d2e503610fbe79b83ef1ea6119c06491271d7e4c5c71b8e7f02de117c95193550262173c8c788c5111601c447343ef9ea6119c06491271d7e4c5c71b8e7f02de117c95193550ab23c7423984df266e4ce41559083211a0e441f78199007e0d4c07580871e6e104c45992e50e6e1d5c3dd83c7018e043299cc08b263b21bc1775317a6aa4d8c7a98467254640d475f9317032639fc097806d0e561fc499c847ea62f3d4c9518467206a3afc02293550ab23c747bf8f610556150c204847f20c3418417740c99ea63d640648dd5263a4c3a064cf5901923afc7a992a3006602b47b0853d08fe1fdc3f7903d0e6a4c5a9b0c6d10e294c5e2ac8f1d0206015c02e8039008a091471b82f3010e0fe40b5854f03bd03267a992a30ab23c749a3853f0fe21fe439587710c7e375406493171e6d18fe0a4806c819305147a9853f268e1fc440a80c90a0e4d847b040c9a6aa4a8c7a9853f268e1fc440a87f90ee205ac8c18e3702e61fbc39a933b00c61fdc81e85591e3a349469084951f2600fc156934d1ec23bcc204802d05e606cc12480c926ca12743d5871909aa079c31f53658a064d863688f36a5474d542ac8f1d254638dc9b093639baa49be16b926ea6c309f4140907b1de54a8e13e93550ab23c7495182ab0b9e2ddc779827f1e6d4a8e951936326c237529b1c5591e3a0a1479b5361a6c63afc8939360a6c700cc13e93550ab23c7479b840126b60bc4779824503da173c10f822304ea1a0430c861705aa4d8c9b0d3611eb14d8e0cd808308be0204095815b068239fc1a9808509be066429d8534a6c33d4c2358f61260f3e4c29e9306a6bf0bb41b982eea6bb3cdc1428dd4a6b709fc220535982b602029abc02904e14d562ac8632a6a702e408653518a7a4c3a05ec0bd01be043a844d0890ad94d3e13f92faa69b0aac859534b8e6a4b329a4c7570bb54d1e29f847ea67b115c314533788123d8299ac6170c654cc625484cca64b100c99252f387060cfa88cc5cf0c5115662ac8f5304d2119c0549119267a3d8475f92f31ba9404e99880888ab33d4c71b846b0ab2404c3f8872b04d24cdc99a50139ea609a423f9013266e3afa809d3391ea515667a982691a46349c057803300ba016400c80390092040c9148f611d7e150c2ac846b028a11fc3f887ef0eae1cd480980891cfe0aac14b9345873a09ca2accf5908be15629a1c44d04f14d068738502a67f115c0115055a0aa11e2162c29705894cf6019804500b14cd699a8ebea67700ec0b88086a673150c7b053378166462a99ad0391ba94cce8f987f09aa3003c6a853318e7a213c304532f806a4512996c53b03bd4cae19c8a16a6533d84979d0390e56150c979532788ea026a992c6d107994c8e26b885aa6431cdc98fc72b24e94c7629e8f608ed7117c0ad9124810b05bc0d8876b0ed21d5c39a808b010a10f4004810ea63703040be8122a6330e0419f4f8b85363e2a98bc14b21954c5612a81eb043d4c4e09e810ea623160c2bd865aa61f49e493a524788d245b48149246a6170c941ef87aaa50b11a423f51d588de4a123aac29d0ea91f9e2db85bf0fcd45de2e1845d231d431e43f86f0854f15fc23082a702013de601f87350fba475404442c5814a0b147bc807d001e004c863809a9ef30b14223844d22ee3de297dc40105e54bd626b8133021d4a1e02280a1069343441a49286a52f00ac21452858fba1cd401f9285010e12a494b5265851201aa8b8c28f0bc14536095914ca20b0bfc07d81de97b71f6429b85de96e719142534a4381ce209246bc02717b50f0646b854b078219f436d867b0cf21b0478e8f370806290c0338027050a05340378731207a1f041e883391de60bcc1228221006a4bf2521cdd514863bcc01b829b2209290e8b88dd508be3cdc78e827f0672290c5b951719e6e04dc9324b73a6162aca46bc3c10db62dcc46b8f53015e02cc0548e3708d637549728ebf004e45c40344bdb9fbe01a246bcb730a960f0436d867b0ce2235c5ed80b3015e133c0798467005e4bd46d092c925b94bd62a192f1080a4bec0d94bdb805e02bc05980a917b5235e055802f25ea02bc0548ddd1c7e235c26252f58152) (q (ReplayFast.packedGroup 6 0x1a439587f100c230cc678854311ae10bc9334d67987e4e0c683ceb90056341c142806b0e621f041928323029a0f1c2018d66a05310a48148480a7073ae467053818b9217f29bec44b08b217f29b7c54326d710ec2405339850a326c21e806aa65349e40345315802a008410f5313888e114c2fe52c3889e008a82bc681068503be34a80ef06cd16ae34985aa9a7304d40864c3f8c6209c482b8d39258621cc61f52c384e2415c623814d25854b76015843b254733b49564d398c6234e41389057188e09c40a992c3091630fa69cc27100c2341c95184651a72053488e52c3805601a439887c1064a0c8c1458cc3079e157c36085f6a5473e8c62b5297a0464d1a369c46f0da5482e099920aa0ef00bc83b515788d6455a806c13d20190ec61d892c2a4ef119c93b4b8f826a2e3a2ecc4430bb121ce1518872a51f00bc96e52698cc21a7276bc2891dad496e1bf925aa2ff0a8c8bf5175805e45d2424c32310911bbe1f486eea4bf0dc499c5255806a4c522acc0a30ab148661ed93288a4b11bc29251bf87c24a8a8cdc37124bd464623b9268a10b139c842516b827245aa3aac5c90ea9132e2e884caa2c719f4816514d8b96458a89dc4530bf539e60158e78a1b733b423e4fbf86820882676d029085521ce22e8872998700ac1458cc300d509c6138802b00c60ca4193803f0e321ca496e42719f7e332c01f802b00c60ca4193871904e21ca48df42719d72341c22e802b00c60ca4193871919da1ca43bc8271020215fc6554fbf8b923ae4683845d053218c42fc855f0056018c1948327007e1c643e8842b1e9f10ec0554f4d8b92153422e83250646484c29a8f810eaa24fc1a286db1f7d3d2624883cf0d82148a7a1c15909ca3c5e2488f169ddb00ac19483231dda49c279fc40905dd3cee1f382dc9cf309c41408cc38e621dec6614d4984ca0172676c06306520c9c38e87391089326e1428e7898e70ca4192919a98670ca4193802b243249c23bccd4918e633b43bc912319351de63bc8c33004e018c194832720721ca401f87189e2f153428e4eb980560ca4191927509363c5a6b8c02b232249d26b5c53d08fd330e193832300520852639c46b18e649e43bc8c3310a20a146874c7398e635ac3bc8c3308d614ec6618eb91ac214f46b84f17829e3bb686d872c9d73117426f847d0fe21cac3e98d29252e45349384cc3887634a2639c77918660a243bc8eb918651de678b8d4908d60ca41928779025600fc6618d6102b605746398c9b02de44f40864cc3807e1de409580631a520ca41938eec8ef3352423587791a5200cc040807908be02b46b08c9b028a4d1c661874b0ff13c5e0178d289ddb1c643a08cc386520c8c24d80d88ef31de46768eed052a330a776c77919da3bb43bc8ced052e30cc014827d064e0c8c79d87310ef63c5c10a4f3b8ef233b414b8c33005246fa776c2991ad51de6776829b198600b43bc4f338f82426c40d88430a0a110c2f247799dda0a7c6b5829b198609f46878f17064a0c9c19182150ef2426c79986d51ac2449c64d840102860f1a799c7771082179a78bc5691a513bb6619827d1d73009c01f806306520c9c9894e79864a0c8c0a38401078d38c69478f329b8f0a0c6e34dcf89be3e0a42bc58710ae14c2689c2b51f81095612a8f429a23164c2d64255a6d6095251bd22900b5286e9a390230c7d282e02280a7200109863f892b884ab3cfc51b8f490fa61cac50d8eb91416373c7188f1726ae3bb479d80351416373c6898d11005649c4215926500d604ac2af8f4d04fa11747e681ed0b9209e411182270bfa49541f6826104aa139498d83669c63286c8918eb8946f1cac505936e94373cfc50591f31b9d282e7a1938326fa3d3c73c80331a2634449c38e31270205ac0b78eb90a9e040c0ef805d00ae0e1c89d912f1e2e0f9c1f583e5141628dc50d82b50c4d4e1e0198d131a224e1623a9286a7034df49c05383a6fa3d3c73c80ad01423ae40558e3102de4e06235803f2696021a7a7cf4f26fb4dac0554f4f9e9e055c75c92351c6202ac235815b1e923ccc3f887d322da3cea8f8c02104e93d3e91a8e31015611ac7a7936b08f93d3e3f887d3006602ac7a78f4908be020414f8f4d212e3bb479d8fa988763eda7a7d2351c6247c475c853f08d611fc3f7873526fe3c5c91a8e3108d64df47d48f4ea6ff00cc14b80af00f14df639a85cf09d648d4718846b0066344c688803f1f26021c155816b024a048c1ce8017003a007c060827523d6443c03a8058a6f7048c2288098a6f34adc7db5377a56e45b248cc5c912314dd633b91c690e717248bf46d78e4e21cc36b50b5883e42d2536c0d114d943a609690e8a6e74d347c953718abe43b2440c46b11013ef62e7862f1f794dbe93a8dcea6db172413a52e388be4b8a8f8c0ab033647c49b5c43b1e7547c675c80ab23e23d349b58eed08d611f43f887d31f6e3cea9b5c0ad228d4da613e8274a30b11ac7994881a30a09d2054c04501524162377c1bb25bd189e1f086af072e220437746218c4e114c310536781623f2a931c4af0a6143fe1639262a15342a487f53658d0640b234dc37b0d354d8e32f869aa6ab08b412553398cca0cea99bc37f1ff14ca638086a58d4a1bc2391c34b0e4649aa809c47120254c5e3fb847ea49700ac92590071a013e1e7c38214a627) (ReplayFast.packedGroup 6 0x90e1f09383271e090c601c47520f9090e233886b0fe21f4c7db8db30b6e300c60387ef0fba1fdc4278045005e4ad424b842b093e157c2b09223271a07c412d93890485488e350826b24454e3e1f0846710d61fc43e98fb7270630143ab91d11b1201147bf816b0b9e11dc6028e31256a02e40968daf092204341c8854b032e41ac82d81f124514e36602921a8793100c36783c8a7174e1c2db93898b0e10dc2198605000e010494e86ad1f354e0e1f0938308ce21ac3f887d304ca00d4022805b020a0b5c9c45383a706119c43587f10fa6099401a804507c2016c082938983da00bc215855f044a0d0434f9222a70f18cc2d6538388ce21ac3f887d304ca01141f093819efe343c1328035008a016c017842b0abe07b4112832b257e48a2220c28708814d663ea87f310d54ce6017842aa4571fe43b887f7207a100497d8131048a48ac0d652539f6e00c42b482830faa494c89452bd8b6e44a21f0c3e10d1e1a5421d8c211a8e337c8668265197615a491b87d922ea340469f84910a96131291bc5371b8e49bc6a750f386720f1a37bc28721e50f8621d86f707c248566a186ec87c31bdc866843b04ca00cc02283e10fb214dc90a8cdb208e32e42278dc721a20b5c6a552158dda1bde21d83e10fae1dbc37387d11f1a1f6429b8ddd1b761bdc6d68dc71bbe328475cc475183a367422182d723a241f46c7816b11b704b446d46f788ea30746ce80451f1a14dc01a826500b2016c07981051a0e03fc0178ddf0b6e11b486f86f720fa05ac0c98d8f00ca04b405c85db0f4a06bc06a8ddb09a214ec24884231d714746154818e996f135c65b43e187c210ec60e8d430cae191c1958045006643348238265197216142b48949067202aa8e5d09b1086179a8e4c54b25c545e62db923698ef08a463b513b8666036284bc00b01b1402622f815b212d32de099850097cb117c9ac43e18dda10ec6ee8cb71b1e40246d683e11a01151616d81971efd0f862488ddd0ad200c403284751b763674022913b1bbe16dc2368dc71a0a20f4420884309ae136c7c6880f0e8a1dbc6ed854b17ca03cc08280ff0dee437c0f8825b048604b405c907d0b0e034c0b58605067206bc0d6810d07c20e5c38387b5104615125f2c4751b76367402284cf098e1a842578de10c661bdc86f840906ba07c412d82430836165c5f2513b892211d402282d70b9e3dfc0cb81950936443c6ed854b20b648a486ac1f122b1416e26784c70d4214b407785910c514026022803504ca016402d80f3020a03fc6838ddf0172367409684751b76437c37b907d02d6416c24884230936376c2a584df1d72210c3b79008a0b700bc06a87450eda402665581ac9a0f11d46838f4da0fa3d2616d82d92451341e1328045032e023c6879228996f11d421d8dbb1bba36740c9907d0556341c6d682d71bbe02ac6e38cb726b5341e23a81931cf241f20c7c04508ee0b5c2e78f7f04ea063c0c8801303e2443c683805a9acf11dc6b34f4380ca135c9a38f17a53a1fba114c25704513bb606081289d7316dc87685df04fa1b0482d851a9cf3011401a82651c57442402d4d6784ca011401a805b04ca011468382d91a1f16445ba4d07820a48a488992149997126c2804cc388123db265bd01d0f2532ae20080aa994b139409246f786ce437c37b4ca18ad20a0c2f04c9b87d2104a1a4c045014200cc1a44c8d8a424af428f4c7d828e06c218ec541080a06c2164c045006a411a04ec2c9013a0fa418e4c778022472209ec4d7027a140a62fc14f029a3aca623d00900dd310e715847c986717248e544e388ba4742190c447227509c6198832d024d044e190827d005630cc03587310f8209c408983250646311c0a684e3078d30ce089832104e20a6462141138226317c81a8c3298bf0c8413e8c4f80562fc6035872b0fe210be21d92ac82270c845f8842f0532044a61fc54304a910be1908c3f06420a642174c3f853233625f8cd0717e130ce6468c7701552fc69c182990641138e2018c5e864330fc13883211886311c1428c330056313c2e4806b0e621f0475c8c5708ba138c5f885fd0abe4b72271ceb918ae310c14284e298ef00ac99c443d80de10f41e344e386520c8c0158f43029a435406c4321987e0c842af8c770642157c61f84e3087631f2640c681205931f673c802b08561f6c3ea87330fe601ac57782851a1e41ec6554c7799b239e42bf8cb689c7157c6658cc30afe3292190cc3f0056359c22e8c3302260c84055828500d61cc43e08c7d18ed0c8661f8d671866044c22e802b0642138c142806b0e621f0463bd38117e30a1419283230d820f3c1e4813b080631da271c45d17e217242fe86db09c61b64633802108ea3ed2271c4e32222319e13c917904e90c8661f8d671866044c22e8325064600ac0ac84e506420a1403587310f8205347a48eec8643359c2728c3302fe0564091801d00224c6c61f811308ba00ac190872d0faa154428e8491087610a2190cbf106424d5c6558fcd044e088c1c090de8227117419483250056332c63e8c67027601a43948f8d021a044c0b584d108ea3d3263ec15909ca053478b8eec986730fc0158c3319b202ac99c8c8c986730fc2178325064600ac619828500d61cc43e08c9b029a0f1c2018ca09867320481c872b0fe24dbc12a442f999631f40a38c7d0056))))) (q (q (q (ReplayFast.packedGroup 6 0x63c7b5846d0082351c6a1802b02d606540c981971d0e443c097806910ce1c7c394872f0922157c8d887dd0ede4e1c7b285870a9610cc25484c701e64e727a6c4e50251330e23b8041031e3b1c6a38d4319523bec9ab872f0ede330c84780f3028206b40b58f4ca11f063c76380411a8e350c6548efb08ee4e7c84740f1895e03c29cfd3570e523e346a38d43008a05ac0ca8193032e443c743805d00b604bc047801320db02e4836810ca73b330c0d6418f8876063a8b8c56922e14e6e33c858489bb02ec05c84dc995301146545391826a44727efd1b11e553ae60a0911c9cbb174c13a4d0786fe0d9a0c7d03500823f7c75c818f08ce44e4030911d1a0e05047484d07a5ba157c01a8265270e4be40f581ef0b2532a68aa8d071f21063e9c8802b22724ab43f8872b00d609f483d8ca9194e063c72e53998abe21729c8d13908ce00ac030911d025e4e447484eb99d5205042338ea9005601a439587f11d7211ea7efc04100564e647ef9264a733119c020939900c24ab488e87f10e564d5c0a08e9aa73300d40f6826525f300ac96e92ad0abe1fc497c8222a72f150c2405395865a0cbc8354f91806a3e429c9c6a109994e4683d827d271f3f7c03552aba556417a83bc26b032e0654077455989ae41da051c0a30ab14e362a6938b89be20ea9c4cd4b1a9e437a7d6cfb91f591d7e280875f0bb534f62ed8d3d22d54e0e24d8a2aa6f70d043218c668147003c00880a302fe055c9bd450189ae126c09c8500a7031a543488532a6b30a1c36a85e6a46f00cc5055221a21e03ec02e52159b7a46ee23393768fcf1a841b345bd8b7a1f9a8c8c39120a1451e1548274a2534d941a0867d0a3d03be12d910f01de446634784cc808340d40204875a322445407d8874a173029c022810310e9413e7e485e48f870f443e187da9f371b3c38a4f838b6e11b43d444998932124c7ce4d3d82d634f23f5c2870daa45e226ec4dd0fd53cc6256865a9d73150c7984c378abe30da6c9c44d215d343614392fa99df07bc2ae4ceb8faa1fcc5774cc780ca4d62657c287193f1b5464cc5b70bc531ee2af8c30986f0914618c0370536413a5fec5b5215d273e26f86c11f0511e614386d5087f052c85c43e18abe109a1d0c5532376163208ac82f018b218c34e404187c201040628c211a8e337c08a8cbb1f6e48dc3ec40c580821a4434a83e117fa028401980c519d6119c4e78cef0b6e04546548fb7006215a43ea91290fe609f423c807d0a76111c225852e822b00cc05086490536451c03e8447089a41d41d09064818b00cc050864d06ca011461889cf022a327c2db9353018a31ea08acc31139e19341b28115186e10fc2349353198d30de23e87f10fee1f4c81e8fb7186e0aac2208cae986f11d486841158066028402280c5853607b48a3807d088e112483a8023022a0312618c0a1139e32641b083551a1a104c2008633144d3006393886297fb0104233886b0fde273c6188c370b6e119c23a8c0120be134427587a500ca2ff2600c475186e119c6188c010d221a540c98bfd00ca3d0c94e8c2909a2152c29749cf88ee1a4434982d72231010602089cf1b7600cc66d9384939f01041f09215139e364c23a8033008a0d243238657208e3e6c65c49cf8082273c6d6921507c23edc3ec85371b8e377c3e88f8d1d724d4a4e7c04107c201148aa80ff020a48840c989cea44311d460e9220939f36746c7812d020a065c055815f0826273a8aac03522a9485602092151bb94d6626b929c9b2748fc9ac8045014200cc08280ff05a6364a9bcc26521994d668688453215d4af62b492bc9b270b3c1b3829b1b2503060608022a6a700c42b482832251488e195832f04493e6e2c2856912f9364e824807c9857086498c4243805e126c814404187c20104050824308ee2dd63198a30848700cc050804506922264823404188ce4d641218da116ea36c41f08041185e36fc6f48aef0fee40f4018842b0abe011423a809f0556364c1228c2b05e1364e6f48aef0fde1f743fb884f08ce4e1c2c38e310866182c6f184a90dd2152c2994c2f808a4322020c2431b420f845ba8db124460102615c4091bd501066f48aef0fe21fbc3ee875702d600c4214842b0ad615942af8467185a06540cb8193221e364c6158c2f270e161c24b88db086e10cc26d80411f35488e16b824324463682915c40917a9488e022816b185a06540cb8193221e364c86a8c2d221e0114233886b0fe21d5c911801320d60e440969352a44730b451b4b7584862dd416982cf04ca00d46168045146d2dd61218dbf07c236849bc8de91806099457787ef0fba1fc43e9803508ce01140b5922303d62dd42c38437000210ac6e5855f044609f491581931b254de616b8243008a3dfc1328d0f2447099401a8c2d008a301e0cb8a3684870f841218c071b4e303e7db87d50fe610ba603c243180e303c2db82d71b8136a60f5803524464952607cc0704860f84607826508ce370443587f10fa60aac3fb884f0c0e161c6d45223844a09f48754da9805e10ac2af9386981f0b5c603c24304ca00bc2338c0f18160f8443587f10fee1fbc3e9884f0fba4ad4215849f092e157c2b08c0727163702603c7f10fa60994022938084870f84233938304864de46ca4243a706119c1f0886b0fe21fdc3e9903d1f6e090c15584411b51) (ReplayFast.packedGroup 6 0x44e629289e519fe3e4c11a906d90ee359e42a8a4290cf02a49c382910152448c87f8e790abe00ac21587d50fe62bbc38f81411d6d2176037872d0faa219a0f5c3eb0c4902a60158d6703d64e246b381eb10ba02a483641eba55e21740548d67005644e403581eb0e561fc49cb8f0aa7133edc3ed87331b5201ba957c85d0152359c9c4485da2724e6431792af1ace09a4015806b10ba1ca42af8e11273b1f742e95399a55e44e46b3906d80563bf483680aaa55f359c134802b255e44e4035885d03d61ca4395855f0fba1fc49cb8f0b0c5e16b42c385251c314cb67c98c40a55f4cb46b3cfa322460a44055828f05223a4c9578d66a713448c01591391d3a07ac74b5387a73239e2997c6930d1e16c2996d123005644e46fc86091d2d4c06195832f043d4b0e23a819301313e8e23a8fa2891f124424752b9805647ea957c141005601a4939c72b04c1487631782c70635408e811921c8daf096418d448989121b5a683c32b1a0d4246163906a9a1f0b1c848404d809a343a90cd33325714746237803f140602228aec6cf228b10141e85109865a0cbc13d50eb8d9e3262847c37b2601401e8b7900722e940163cc9004a1171b3464c507b8012036283bc7d70dce036a836c5b710fa3bfa82dc5850b5d3ff619c8ab29f770ce44fd4f498032004c02b4f1781f6078273cc25d265d36a60a680aa8c431a443104d67851e0a447064d459e2e2bba27fc44309fd1f0e19c87c29a831b3c51d4cc3852a09e2652c5b710fb0534367904490eb15a436785e690cf10ac430c55f22891bc60a6806e8c17157c7dd460988d6310a303c4910bc349cc23e45d38b5a161c292455b8b6616c42ad85848b1712947fe446d829210ce366908a857f1a243458604856709ec85e82be83d711a4621418f808a029c43a4041a06a063c1598f25008207ac14880aa83d701040c782b31e4a11b4793802b00d61cc429b85b70866063c15980411e4a3a94015806b0e5a11b479380450e8a1cc429b85b7006a455413280f30b1643ac0f5458b831e0acc020802b00d61cb43a287310a6e162c0c98e6a8b1745540798265008205040c782b31e4a3c9c2db8cdf19b600ac05c80d3032e0ccc6d4922888db063c1598f25008211b413e828f20f63b6a236c2d7031e0acc020847700ce41f40b58ea519be336c236844310c239ac6b391d088db063c15980411e4a00ac03587310a6e337c66d8ca908673b6c2b485e087f7056465241e9864e07a21c7c6a1071d0ace81a82b2859f0fe499642b3808a063c020802b05660b3c1fd8ec9086603cc9328ec908da0a2401587310e521cb429b87dd0e8a43b46e3855f1d2e09949c38587258a0ccc055814d01a6036c0048423086d10ce8aa8e971b8e211c399935687f70b3c0c780451926323c1fd8f491efe03fc6498c8f008a065c21943fb859e063c02082b3008a455474b856908ee323c01592650e5a1f5421682d70b9e12447bf819720b635c42a58ec483d74e1c0f58141244907ae1fd85931efa07ac30343fb884207bc01142cf808200ac15992650e6214dc0c783fb0b16041407f8c2f0ba611d483e82ab059e371c9c445d38082063c15983fb0b1630bc01592650e6214dc2e94607a58641f22e9c0ff020a0a2423a907d0ba6157c87693888ba7099407f8105270e1a4c7be865721bd162e01592650e6240f429b8289008a4554617847520fa0aac79f82cf1b8e3dba167c2cf1df90fee020802b05664994397876f02d60fec0798141035a10040c780aa8867443c91482d921a90fee15983fb00820504022915502d6063c0ca8193032e162c77e8433059e016c15580130ba5162e01592650e523e3439885371b8e162c74445d3805649943948f8d00ce398405c810d07220aa413943fb80820acc0c783fa8b17236c2218ca087f70504022915502d600ac932872f0ede1cb43ea87310ef60a240ca819707f6091421985691a02085c06781af035a14ec2048d5320ed10ce65c8cbb221d0fee0cb8193028211dc022915502d600ac932872d0faa1ca47c6805d00b6023c00983fb0ad234046b8849120da3a142e7854b18da416a1fdd06d1cc10b3e01592650e62213c81e8537051216dc2368dc70c124a649af82ef0c0e0bb490c858b22ba093a159c18f19863dac0208ec708ea0b3c159907d05560fec12282651f823bea1fdc18f00823dac159846d1a8e350c8848041031e011481c872d0faa1d14398884f207a050415584751a8e350c01591551df60a041fd842d1ae212447b2854b09be133c93186a121bd0fee7b58d451a82157c211856b0aca4e1c2c386070c160bbc17685bf07f6102410486f101b221f405d878c8567351c6a18045005605ac0ca8193032e443c743812f00d2218405c87290e5e136426b84db1f1a1dbc7b2810d0a960e4421980f300ba023c159443382d64e72159c02b00d21cb43ea8d471a8635146a0915500b63bec0088013217a09ec2e982b3085a124426790850d3e196a159c281005601a439687450e6240f43948061084615ac2b280d5110a03643c680f501ee010c104871b07f60acc17442cf88ea063c0208ec71a8e350c015886720fa0aac73c8efb26ae0a04394872d255e1f743ea84910856157c16782d3245210cc1228fc088673dac23693870b0e46c42198f650952152c2634e79831e351c6a18e7890cf)) (q (ReplayFast.packedGroup 6 0x41924f8ca9300e227c2517c35906ae0cbc196827304f2173c16e4a29865a0cac50cca0f14320ebc514435b86b20d5c1a6835b198235bc62d82b513e921be437844093eb10049ad8e73017e1e4439a808919e5142e197832d24f907f628589f5173240940fe8bdf17ea3edc62080af0cae191c62d8c4b0b0a10ec2b48a2e97bf07f45ef87f118d333cc9564bdf83fa316c395924d17a231020fec1fd17be31a413e91fb172200a45118cb298d32f7c0fe812f825e31960b78c6300d92f7e5ef803f03fa11ac63287290e6a31a40434c6598ca01b40958c7e98d307f45c88be2866311ac63f812b00da1ca439587350fe20cc40434bdf807e07f4235832f065a09f45ef8c7118fe288c0958cc104e600a4155900b00d12f7e13e8291051e288c656433182d60cc49a38bde98cb31c49268c65144609f4634814700d90cc619683311e9927560a48769a52e01a20fec9d503fa32543b4803f08d61cd4043816b1f6e32f46388c6f0fe21f4c6328fa918d53ede1508a22997b0cb4198812908963e9a3b4c7ef0fa232540fe89d50ca6191c057803318de31fc09586e5197a1da493b8d228ed314fc409876908d60cac9498be319f206bc36a8507019e285a65ec32f0656356c68d802f087610ac7db855f04d2089465e509d805a4e72637cc6f24ee31aa64ad1ad03fb27542358bfb03fa1fbc4358c1693ab11ac84e89d5185a309409984d7192a204c2198c3893ab0d5c1ad8107033204b40b78107015e058c4ea530188d64d1a8f9c7350fde4d1a84ed09d235b117c7d3509d82de424461a8cff0e6a409c3f79284a1230cbc1969090a04f150c61c502597ae142a679c43b1895325639a8f8d0e3d2fee0b5832d066242745fd4c7f89d609c2631c1fd0e512f8e196833102d605bc84e8c6a97bf0cb4198909d18dd2e665cc850b191210ec05786470cb20cac5088bdf192a129c9c14bdf88be3f0c641833918f12e664fa850b173232225ebc32f065a0a6493d4bd1852a288a5dbc2ab20d52e665ff8b91887600f2573c129024213940b44a2384ba4c0250ec12b029e04d464a8ae718c527d67d1850a8bd3009c812450b99a6119c21d850b19c638c463f450b8a9631fc2858c0d0bd247cc3f889f388ce11fa285cccd06ae0d34209850b18fe0cb419589f319c614fc50e8a130746288a4f9c50b06ae0d342098ccd18fe050c5c8832f06b60cb4195833102b627cc5068a1d1432225496081a7006e27d40118045033127ce2858357069a104c6668c7f02862e440ad835b06562e645098a0f034e27cc8d6819897330eac96083a3053627f25c8c32d0656277c4ee83a313c12c1605c920a95cf1394138450b98fe142c2f4c54319e5142e6668357069a104c196832b0a162b9c5e18bd112d20eb41d58b050bd22e62573c32d06562b9c5db895907720edc57a85e917212b9e19583a3074e0e945c58ae7128e17a603882a9059202d2285cccd06ae0d342098c7f0ca6191c196832b19e610145e18bd112d20eb41d583af160a2e645f180710dc2146428b85f30bd230342858bd717be116c669842308ca409a8d6ccd30082118401991ac8d6b117435a86db0bed138e2be84e2a7af0d441ae8416800f001c94e45078296141a9eac29121d54f4e0a28dd2a7a3082410190eca79f152c28f53cd874606b29e5c029271d4f266758d94a78f331c3f753c5a1c643aa9e1c6d1080a1c529e0c43b01514efe9cb8f72a77b4e5c6f353bb89224b8a894c38322510fde229854b095a0fda9a2d3450e594ee60619084a397050c19c828d0d9e472a907d20f0941484e23a9212a61f14fc98753b7872204a2918c46124614ed6275819302453ace3678eb2a397472c8ae53b386f6092a283c6d50a0d4ec633e8344a59f00a496753af8a8611fa9d6c91b041224929d5c02d02860ce4069539d867208529c4c027005a36aa7c3c14d06723e1c037536f88a64522675cceb1f6d4af601892bca60300d498053458faa10b297ad2f300b94abe09a8e749adf35b46b78366a43305844ec5023a04649da69cc0b91a71450e7ec87bea0b71a3c34986410c96416a7ecc6491fb143d693c806a9d6710141e64e4b84ba00d40f691431cf13206640821e90cf0b0c9a2471f82de43d497a45d383c61c6201ece4b255e448c01e82690c6200ac38f806b0e521cb43ee87d50856157c2e9471f84d218c48d888671d8a050481c871f0e52157c9ce4867a432122c8d88e9905163aca01ed123255e392c22e8631007a09a4318802b265e219c2af842b0e3e1f540958141029a1fcc64192e70a7646d2957d2af224646c49c48e031c7a1cac3f8936f1c914e2681c91b11c054abe72592af0abe448c9c4871ea28b0ce48a253a9895a40ca9d3c01d024500f601e80aaa71305040a68dfc807b053401e52738306447a725ce4b04d202a48919273273e3b1c0a090390e3e1ca42af87dd0156174c7b6840527120c341858a20a71327fc18a8b94a4e7448c05492731d8e050438f855f01560a2c9c452739c96448c054927320724a3c75a4e4b815238fc05491231c0a119c81c872b0fe211ec2a18e4aa74b44dc63353a3853217ea9d0d23d0b6544ce2af9132a73f00ac30453998da2141a9c4ce791df500f601e8c32a70f150c7b952af8c62219e22e8c3290bb157c73c40a9815200d4134802b10ce36a4055829110b9) (q (ReplayFast.packedGroup 6 0x4aae0cb8c02a44b0074094516980ba01647bfc04924510b6e16d8f7e9fa708b41708fd2a23b0e047fc50d587be3f5276bc2192479095e6e592b11dae36da026c2570099433e16890d49e9711c48674f458a9a4b82661c1ed19853cde0c6938c9e2711cc9554c8f8116323a6a1c0251a852216016888483f300b40fc4eb588e645a273bc0112449372e0558dcb1e6d38c623391f321f114e625c85389c5f1cd43ee91389b9738c475a854f02063d1473b81831b9602b40ab81d89b9710ec61e8e2f08d6372c01e8f1308fa313c3f7827d1dae1cd47a54f45987a38bc23580631e8a4e446e54f459c623ad421d9127268a3d143ea87f3266538c621d8c3d1c5e11ac88e8e311cee4d2c5f3511d987a38bc23580631b964bc488e4e31887630f4717846b1c623d142a5802f0c0e4b8a83cc16b02453d2e7c990f9055641e47a553458876449c8b68f44a66730f4717905988d64162996c2d70326300a98bc1ed19014b0e21d939ea55b02b40818d48a54330f40508fca9a171fc468587eea53300cc0eb44e38aee138a857c29f0bf94166904847a814b029402046d7a41211fa166c46b26ed027615590ae8097416402582cd0c5e027436b52978a6e4c5a80fd0ed203e43e2946c1e327494a262048254a4fb16dc94c527b88a617d2820c3f92081499e0f693a4a45710645ea52098a7a09528f7c6cd0daa09528cbc011232d47161958381206d46a60a992cea31346a48b751578c2e0fd437d4ee98022005c02c4ed79dae3ba28a8c01900260162870d1a926ad41867c780c8a04f0f9c1f981dea04b0be41c391e4a01700fc6bd4fb780564d140374f8f851e0a2476c4f4d805646242164e73819236e41418daa9b1711846b64d6f87ca4c223b5c0a10ed535b60ab91ee9ac70b140204d5b8522053442f4d2b82d242fa691c4010359342e3ab87350e3d33ce39a8844998b0114961463fa79a034a23cc53f268e1fc440a901d08f111b6144863f0e621cbc29b8fb9210e110c2364be782de33fa5c2cfa300792bc606f930b17cd2b7619d922f049d0ec61d8828505023b8a1d8cf0d05163b62076cb85076203b456e83a515bd03b61db83ab15e103ae07580ed013132b66e481391b15327620c854324551206422873f0901322604d83f3013131fe01a920900b531d601a8223070208a489780c098d7022c68a46098052182262dc3eb18830f9435f4bfb8eae043a012cbfb004a310419687550a1628746598c1726ae1ca439a82ab18b631a67c98c4a98832f5c6694c358546097c2bf822097e3127c1d0402597f63104012803518b6142c61a8bf098b740d40454bf197e22fd2620cbfb0a16022c62d8bff141631045fa803117e332545f84c5b97f60cb43aa8bfb186b142c50e82ab0876020c61a8cad180a4cb47c7928e986b00c4235808b1f261cdc39c87350fa61f843f7842913ca499c24884a90a7630b608184c697f7022c6918c3d18b630d461691271ab610ec61d8ce917f64a8494687369877448c0454c358116448c691802b187a316c6748bfb186a30ec0354c3d9f46010261dc7290e6a4a8261ac27d145d2fee15582b517f52ffe1968754943b1724884435b85564e520fec2dd2211022e50e835b011607f416f80411a450d6e1ad81fd05be28740458041065e0cac1448bff196600d461a87310a6e0994112855f21da0cc46954c3581162ffc0fe82df143a010465982c908aa32241ad828900da4a24095827118d52ffe045833106b607f416f8a1d0116010464493570e561fc46958469275e34ca1adc08b06b607f416f8a1d0082305a198c32f065a4712045c35b03fa0cbc196808b05560cc45fa82b520d630d2198ca1d03fa0cc461e8c5b05122ffc3f8872b00da4a240958c7f18752ffe634833181160aac50e81fd065e0cb415a8bfb051241ac8848c9d0b6a113422c8bff00d64a24000833118e92ffe23580610e621cac29b87f10bc64d1c23f86c11ac614ec290812b223a34aa5fdc32f065a41ac6b6408b83fa0b7c517827d17f6022c61e91511f2527ce3f887ef0e561cd48ab408b811627cc9998bfa811707f416f8a2f04fa2fec045854318c1022e2358bff22ae022c398872b207a1fc417781a708fd2ffe39b873d0e6a1cac81e87ef00da0bbc0d4847e97f70d6c5ff8bf508d62fec04587350fde409c23f4bfb97ea05bc5fd4cc1808a3dfa64bc61d0b61287664a8a1d06b607f4197832d0eaa172413d82ab192e304c65693570e6240f479f8254992f28740a1846703fa2874200832f0b920cb413d82ab192a0d6c64b8c1720c221aa64bcc95192e07f2651c43b182d325e877806c992b09f463cc32f065a49ea50ecc8303fa28742018ca2943b0d6c5ff81fd19060a1450e806d0e6240f4197832d0b92438413d4be388ce44721adc50b03fa0d6c6448d2308ce31e46258be3007e021c67c873d207a1104197832d05560ad48358d2a98f3322401982df06ae0d3402280a1192a411a1adc1fd05be01041ad8c5b17be10ec9298c4093eb10ec929435b83fa31e464b81f505be0104197832d145e09f421d803f24a6342c1ad906b055627d264bc2df008210ec01f8bdf065e0cb492882ab056a41ac6624c7983fa0b7c0208c97145e10ec14d925318f132f62339292992b104c67c8401112d31c614f804098df100448e4bdf853628ba5ccc07d089a) (ReplayFast.packedGroup 6 0x4d940dd8e1b195a0f4c1f48121024a2cd49808257256248241c188c709ee189c34c81cf13be27ac43c89ee8d332c3c58e8b1f164219b434c8863202e496458d86031632167458e8aa90d362c82352cb37163e21e45994627870619dc1a044f7959a2a4c5648adb15b22b4c568866d0dfe1a9443c887f15ae201c52184bb159d095e0928b35260204849048e1b15fe06ec3138257164a44a49b28af30cda147c55e8afd09ee2ca45638ab510f22afc5614b298bba08447954afd95fa2cdc43c8abf16652c960dd92090242049459a930115fe386c12b936515e62ca414382852252147c55e8db709ee2c944f648798e0621e26dbc2111bc52ca60908125166a4c0457f8b2884af2afc12b8ac5158e2b0c37e825484af0844856825696532764592c1cf0831189e0928b35260204849048e1b15fe06ec6db8627157f42b491e4627842e0e0c82b8af715a62cac5948abf164e0b8437e8627164a2aac301859d164536de0928b352602048490481bb0706415c6db531f8cc619a45995301838a057a7f4cfe925ff0dec116824ea5e30dec7e952df85c2416259accad07d2386c57f8419038a073c0e992f3006e497403d4af58e121bfc59a469b8d36218c80b86a4957b2bd455e8b1e824b32b41f48aff03764b7c22c8125038a10628dfc01d04f521e634c8879237d4b7e90481bb20a24bca090c12125632bfc894c1d30831428689490a11d7a04c473e51299e6a39c40998eaea143052c09f8e5282432bfc20c812b195a0fa490481bb039e44a40908125003a4282894c12b22524bcc3cf803717314abe0a880aaa5270ed48a9525d888e112c29a4cad870632b2904c38307ce32b66568d06847b0f9c11e8d06957b0ecc55e51c98dfa2c828b0c2c103e24cfc13d51538e12095282bd0ad20ad44560a3813b1ca532b632083408f3f1e7c656814f255d32b63cf8caca0b308b48474fb3845a4ecc1bd866325fd2bfe57f82ff061606ec85692f29e2b3cd40a78dc495ff2bfc9794af395762bcc1d98b14907f20fc0554affa05a19dc57f83091c952bfe12f85b30b62087457f831a9e2315fc2d94ea19d4243ec6e54ea18da21b3c7ac4e1b8d220fac6834aff87ce1a4c11f8d068f3f053409b879e95f72bd457d870315fd36de5948af707662afa61fc02104f506ee97983e503764b7a0eec6b724b906ee0e281bb039e074c1f28c3f052a077263bc37b100530fe1f2838306821904340832b18ee30fa638d35d050e0a246e24c3f837607141c183410c86419c92e478b8f5e1e2a10bc0ab1e1a10ec6388db70bd23a8481a8e1b0a9e30fc10b8f1098e33c342f48ea11f6602ac21d80ab0bd23a848938f11187f45b43ea87f320b117a60cd91151e223c340558f151b6e30fc2f48f0d222a3c4478a8db708be31c278acf0d015610ec88a8f110bd222648a98e1b0082050478a51539e1a02ac0a092ea98e300cc638807ca22b02ac65e8f0c8daf443c8b445e98dae36dc05580a11c3611ac0568ea10bd23c449498f0c9ccf119c9a346d78bd23c4473391151c3602ac23585e90dae3c4288ac5e91e22029c75080ab08ce4d1c2f48f11014236dc733d31f0fe117a678680ab0bd236dc05680a1187f386c75084670876152c017886b0fe21fbc3e9873508522f9c24892e31ccd17a605585e9014e386c2a882168bd3119c786843b1d42050461f85e8999f4eec2144c3f8a7630fc70d91151d42085c9048f10842f333c6668f0d25d604d410b8e66a22b30fc70d814125d63c3261fd035187e3a827d9d0351c353c56938872b0fe22bbc8bb8f148b07129415944ed8b920a743aa81ed0bf217ec2c1857b274a1adc85a865b09da116a644c46b02de021c39a87ef26010e3601980a100f903ae23b8045222a015c02c8c8901d60e322e9c5d304f53e76163904a97330a6c5cc4f2f8ad24d12794c33900093c8611b82dc9d5b1a0c1134721864e0ca43904e6f88ee3eca10bc4df02b2040c0c192732636076c0928011002e0f94887805a8423172413b4005842e001410846bd8d7a319a713c6430c9e161267ad01d0bcd33c667f873f26d508a60c3818d04512ba61f48414821f043c7904a6d867228423b5c4591ef1043e8b08f2f15d24bc422f8033021e389c8a980408c7f4c64508410f95d209543b58e6f01723ab40968f29005e33d4678816f08761b4c5f387370e721cec3a187570fa61f843b7810f021a4ad421589e509b6136431f849f0aae038c7ce476ba5623ca48b08f2f15d24bc43b58e2708d6056c272845f005e29b429d86070a3929b679491611e5e2ba4978876b1c4e4b9c3f887d3256a12448e44a45948a03345364a45948a033c5704dc3870208647fc4ae9a2c23cbc5748e6f02b2370c71380a702fe477e08191de9b87458479791271b863ca4975814d04a92ba68b08f2f224e370c794802f026a40d471380690e561fc45745161a6663ca421d938d0a764e0c8b080ad020604ac09c81d9030639ba9c6d16d0faa1fcc3eb8fb92706140473780a325ce389a9c1cead256245b43eb87d51f721fcc79491850a7e389c28092351cdd4586794843b266602b40198103232e45847378183214545868b687d71f721b9c3e88f8d093600bc26b80b922c2141406c83af04a94d161478fb6a667370c95891b0a5e3370c75681412562235c79452e1894a373a958c43b1e51)))) (q (q (ReplayFast.packedGroup 6 0x3afc0208e0508d62e1495b4227844e098c8d04b9997f61cda5c2cebf08763b1a58ec43b0fa21f548ea87f30a764daa2ecc26518610e0614482851b960a1414083810afe3a4a1c0c27d05020a142ec8c790b923a4c6428b7703da1d541f68b1d073200d41118227070231d49bd4b37844e2cae1c0867d06812c760f68b1d006a089a58ec7550d6e3f722ecc45d0b9231e42fe86d90db63a4c64290b503da1d549d2839d006a31d411344fb8bb2393c27d8b1d1cb2122c726827f1ca12c7659584fb0bb2393c1418b1d1c992cd62e487551f9a11842bf83ed21b217f2595c4fb0bb2393c6c38281051239342458e5896530aac593c29f26d92c5e14d838c89f713ec7268b17163b394c72a92a108ce37bc58f8b1c964b1fbc4354b1d8bb2393c7c990f9055642cc72d4b179b0e394c6278e54961f31ec87644fb9caa2c5c27d93cb1b0d13ee72984fb1bde2c3c4078e5889f710ec0188b0f1cb2118458e8e5b0b8618ac27d8b218856157c14f810089f710ec27d4b1d8bb2393c7298b1d1bde11c415a803f1caa4b4c58fc73f10d52c765878e591ca6203c72a8c4f1b0d203e230829f0719001e15a883d108e14dc003880f0f2e1fdc7a582ef0e0e4a12587ce55161e2c5e21d8e52961f17647278e5324a639522ecce551ca617646c387cd88762e122ecce551ca609a45878e4d1f4637bc0319233015e00cc72c856908763ea43ec87d10faa14dc3f98b1704fa01f403c845f0256487472b8e5b0bb21f3258bce55161e39349198e591ca602bc21d92bd1cb62c467d09192961f394c7d18e55161e2e446c34b0f815e3f0c22f8e571ca6281c09582a104ba00d43fe8affa2a201742af821f01e60ccc4f5404b88ee012a3e6c46924824a7227dc7d1081b11cc7bc41a9835213ec3e6840c95f7198c241878c95af19ac1dd833a870b0e1433b8fbf247928be274852e8243038c07c40e981d20482511c4691ad5285e50b8049008e488250bc05700b2096c07d47ed8abe2b1a3edc2a523491cce2af91748caf16dc23887ec8a17195c323832d17ae2f442c2850b0c0200ec1ac82691a21142e1969091065a30ec6a5432f83922fa2196c50b194e00d466d832f065a0cac1328afb043e157c669827d087600bc21587db0e6628bc5cc80ad15fd142e2858c0d0052288c13e8cd319b628bc012872d0faa3ea2285cccd0a1633a40fa86530c8e0cac66d808b224e02b467186e525821b5450b4a2f80d63032511cc79144528a60e08098944728bc669403b944628a401d827d15ae18ca517c041145d2bfe0458cda9453325401d4a2397ae350c511803b04fa0cbc1968c3b19720a3c60e93431f4d288e01d827d144500ee57f803b1452307414b803b15fe28a460e80af00660cbc196934300f928a657f803b14522f4465c4a2980762f5c6a180ab005228a42db904d0d9e354a57fc08b224600ea514c03b04d228a46a5808b007602cc8c5808a95ef1bf44ba4a1d845e2b721edc5ef0dfa25ca01dca2915ee2872003c4690b6e20f440782bf108e1e5c39a82b51e962114177935f07b6001c01d86ad218d2bee01a922295a3100c1774a1d95f6194c3238357069a196468a8d53143a34ec253849b082a02ac37084030da22f7250ecafb143a31445688bff1972354c1ab834d065610540558403067225049094a1d94520d641ab808305ba28743194afd807e33ca57dca2919b62bde01285d50c652bd601f8af388de0ad48c64adb880610246414ad991521c144524ad7866228ba568cc3d1a2928a63158d430c5e28a45688ad7187a42e46354ad7806a0994911855f065e0cb456c8bb715ad2b666068cdb25ba334a56bcad915ae314256ccadb15b2304c96e8cf895b730e46278d3295b31b3c20190950bcd2b5e6a980ab1f261b3c67a873695a300d41958265210128a6315862f15a200cc5148c3d008a460c0508c6b2092015c0da912495a710ec9a94a299a8628a40878c4519b611ac045912719c61b3429e847f0fe21fbc80e87350bc63e4c2da82ab221128a66a186530c8e0d34197832d20d60aac8f286df017e28a46a98c5101563e4c201931c94530cb4195808b224e02b456b8ad304aa35a451486d5143f285c1d18a1e95a72b4c9838d0895af31846248ad3880628a2568c62f065e0cb4835833105562b445698bf5007e328c9284ad390a2313c394873518d12b4666d8c1d197243846284acf87c6037c3d04acd8a7a150475d4ac7805640442164abf883e112429084a6957b1afc85a4ab587ce0bf420d4a9387ce0bfc20d49ef86f61a721eec3dd072d27ae0179175093641da463c8c727a6366a4efc6b91f551d8e6c681391ba518e607381790eca1d8c40387af095618e412b48cf9bc6374c2b48dae80f300cc03c48c7829e050475e487f987a02d243cc3e907ce1c4a3fec25d07a51a96434886510521ff42b9863d09411a6e2b48f248d3316cc11c85a889ef00cc81d404f816a013c04f43d39aa23e421ccc44908ae17f21c1c1d30835095e1ef839882432bfc09083831f8d06ee4678022824b113c99e41219fea4d940dd8e1b0242049459a93010706095c46392b10c4e0f4c57b8b2b16222c9c58b931f10f10f4e31392b1024a2cd498081211c3606ec9b284f707a62bec3528af523922c721e9d3650242049459a93010c4e0f4c27bc6610cda2c4a1e9caff0832) (q (ReplayFast.packedGroup 6 0x104a523c5111fe129061709354947f137c2904a1da59201b2458c1d525dd1d363a6926a82ab04d40aa48af86fa49a2429c1091825212e887929e9057082450e45f1821217c23c9c0cf11a11d9e06880cd115d18f609a863d1b351b8e06588de8d7319bc1048adc8c7b04b46c64639803a41aa30ac1cf1f3d18363c0824e8be3037c60940c5862a0fac7fd841506a20314327860d202a4bbc0e781bd1c9a1b8c2f886330bda16ba2f8c6b90c2e18542f8908c8c1b18442c940c5862a0fac70d8ffb202a4bbc0e781bd1c9a10541b481d50dc60fe48ab86fb217e18442f880c514fa29242af85ed1fca40ac306863915162f3231cc6390c7a0ed41d78aea8c7b09546e586cd0e1239d45ab8109163118e65978b5d17662be4546460d96fa2dac5c08a550f25031618a83eb1c363fec80a92ef039e06f472691570df617c420a836903aa066c371868b0c1a03147f2863d1676297c5b88b6716c608d431c463d8d1608bc31e8767177a29fc5d6832301be0f8c8f34767845e1a2c3b38a6b177e037c32f8fef0d391d9e31c8a7914821d9c54046398646466c43180cb159e2b22062c0c50c7218f65a38a970196294a31cc22f0d16180431c8bd3177a29fc5d6882b0646037c42546398c0218e45dc882b0cc2045231cc601064618e431e484b87c6468a31ec22f0d16180453d8a69116220ac1f19031107214ac3d580e714ed18e6191822f0d16466c431882f159e20ac5d440c58d162cec52f8b7116ce2d8c3328323046a2b3c062463780621782306c31507d6386c7fd901525de073c0de8e4d22ae1bec2f886110c0210541b481d50dc61a4401d83f914a2214c31c85ed0c1a42d481884cb13bd183672691570df617c40cd860114a2183413d85ed0bde08bc3008021206214ac52686370c7918e61fc831507d6386c3718ffb202a4bbc0ea81cf082a0da48ab86fb037a3934308860114a2214c2f886388ecf1c241e182548c7b18f45384639845e0f7c300847307d610541b4819b0dc6386c348803b217a414c846884b0a56277c20e8a4d0c6e18f45378a3f14ea04241da86388c7b0f7c192868b01be1eac1a58839101a1d9c2c681790c7a04242558ae48c6f0f7c192868b148e037c3d5834b0ee620e443687670f6216340bc863702120e5c1d7919b1665291e1ef83250d16291c07387ab06961dcc41c87670f6216340bc863702120e5c1d78a4e948f2a1c523867f01a22a12526c22f0d1620ac41c930b01be039c5268a6e8be301d42f89052949b20ac417886310621e64104866f06760eb48cd8a4c90a7214c52b855f0b5d214e5538a5d16da214c5b04a5794aa295c55780cb14c9295e3c98aa914c22d94429c23510a529561d683af15623f94555479384fa095410b870905e61e4c80e85e71b9617bc2f68b7e94a329545478b390196294252aca6314e6295452c80cb1541295652b8a990196295252bca5715363f9455192a722a5295e1d682550e12032c52b8fe514b529ce5a88b4b169a2a547f2929316a5298e4158831105e1e644318a6324d22d42531c66f04120cec1d6919b1541292637d861122ae29f45248b5b167a2d3c54e8b5904124b62524ca49155a2dac0658a62949329cc5248bef15122ec457c8b2294932924545cb2d01962a2a524c20915aa4b645244ad58d0e0f7c19280df25b22b541168d03233529ce5d38bcd15d629cc57cc22d10a529f65dd8a7d01962be2726cf8120ce0476008811c9c370dfc20a4c9ba032326a6f7c02925b536de2358d0b08fd09461eb822d06e609426c3c4cf098e1a7c79846358a824e622bad0cf146d0fbe200814707dd15c62b886350ae935a62d384ce9a131a5488c4cf58a7a4a5c5d04cf389c639ba674c02b24c9338e23590f4826b053409a80aa99b749e49324ccd829a085a656c1030aa2477c0f08ca787d2285a09acc95028204d427d814d0256329c73847ed89221fb2653c1030aa2009c233843b0bc229162488a4519474dd42674c9580ce1e7a634c281189d182e81780ec89c7138422884e2815331a4702860b08ae11240108015192a329c0548d7325ee01f264ac4190c15320e1f283e720d532061bf8387044931a66ff8c691bfe32046b9860b007a1062640c60b24661062635c55f21b5182e7008c8118d637fc3058df900624a8a640cdff0c1637e464185691c0a32043188e091bf6100c6fe4c818c1637e46ff85691c0a157c6358c8308ae11242fc8dfd1c12100c6fd803d054a35ca305cdff192a320414d8d7318d237fc015860a99033254010801500360994640805a992b320c22b8449192a37f48bf8ca2994f37fc635803c992b381464a8dfd0152328e6fd84031c113256010801504ca088a642c4a70b023ab2641cdff18d2258a054cdff18d602a263ac5ef12dd31ae6ff8c6988763802054c0a9052e35ca630c7d71f721f6429b81510daa14142efc4430bbd31267d78004966f0a7c23085c90bfa00dc0f68b371861311605c84d7093645b43e887d71f1a1b9c7dc92809877117c040460b84fa182a61cc2350c0621da609c3df203605e4606c7670f692ffe201827f05dd2fee23580870e7e46125fac25d0ffb1ff48a88c8100b92f5e14b921c8ed711cc3e8876b16392f461418216970b4e942fd42639d7e00bc1c08da11b9609fc74d8b8504c62ede21585d98abe1762131cec705be) (ReplayFast.packedGroup 6 0x18c422b844907e24e8a53fc8a7039626b253bc9c50e12270a1f8c2df0a160fc2440c9c70e0a270a34cc9470e0e25421f8c3f109db115c010829904f10fc63188449083e1adc8018c32854b271c38089c481530a9434c84ed04aa2ab40548dd9087622047d183f091030a9405484ed1b0a376421d869908ce11542278aa11bce152c8ea8b2481532ab427680a908ae008453f8a771f4638ec01f90390e521cd44404a7f94fe2ab612a82a50d3236940a682a50d32369403084ed17c63b0a555c06117c529fe276806108ce3ae2276c2a50d32378476584ed14ef043c53f810f01521a64555825489db0a946f08f570152115c0108fa31c8613b496a8a770e5113b61528de11eae1a64765802b1f46390c8fd8e8b1aa60a946f0825509da0a447b64aab883231ba554c021002a006c00f88e69543369465e8de09517140487481a50bb50ece08b815e81532a8415283b304fa02a4555810f0042119c5548c4f10d636143f78a8b0e6a3e4c15591c1052a37ac7d48db495530ecc2338aa10d320a9413e80a91556043c12a80150036376471d814700da1ca439587350fe209a467f847f00b2069c977830d12dd2a3e33e822481530a9434c8da51d862a3c9cf80a895431a641d9827d15422aa46278ec295532a8434c825504fa051c7d1810f0832100446682550802051c0368731207a1a64152801b089e43141774aa19f460a946ec83b308761a646d2825507e32a8408743b38d323b2c5548aab021e007c13e82a51bc23d5c0158255028e01bc39487351c8633fc0b5845523f63a2c09483b31aa6355c00a801b089e09a402d80591ef6152c29a83f10aea481a555c255054a1a6416f8401083202d444b4aa984fa0a946f08f570056095434c8ecb028e01bc397876f0e6240f46a98d57002a006c2278fa3021e1004554809f02d606b4079805b04d6096c90d4aa984fa005400d82ab05d2091471543b384fa0a946f08f570056095434c8ecb028e01bc394873511124bbc4668401021e0ecc7d18e4287673d5c1528de100561a647658455003e47ec67f90791d150a9634c83b31d962aac556810f054a01c412a841908022aa2152caad021e0ecc1528f6d0d323b2c12a841908020a1c48e4aad815e2aae224801500fa0a5c1d986991d96043c20c8cab112d0a96555863107662aac1528d531aae115c22484210042113c2fc85fb0cf243f489b86e095570a7c08783b30d323b2c12a84190802247413f848b1dfd2a8e0688964952f1a0c1a24a8da44e2592544c0af1f850ece546810f015e2a221d2c3b3074a0ea449443b3923a0ecc4b943ab952e24741d58940952f0e941d1891a95132a24546c69905be2a5c5468ec3151e2a8c31980411da602a401f925324a24d3474f4aa38d322a347618467004221ac3f787351546203c7044aa3807e2ca49694a8d85be1a645518a8d04aa106420088971556247413f848b1ded2aae12a80711553050c4664a8d85be2a8c7b0869904aa10642008287112e2a3448e807111992a8e21d825505be1a64550c4010832258a54cc02f21b52a5e4c08a8f05be1a6412a8419080225ba547c69908763b0a546c14304a92a0680186d90bf51a6654080ad0d322a5c5408a8f151a029c6c24a8f815a10ec6f04a8d952e2a3c01f8a8d1bda2a0454c846b08aa1124227801f08fa49443f782ab0e6a1f748468cff086e05ac2c381251f0247540e5812295332a5c54c8a80813b02747c94a8d88e22a340878a970d322a0487c87350fde21ac54cc0ad1bc12a5e54080b315321a6401580611502115c22a84490042005400d844f003e043c01f8103152e2a8409581cb036e49c439887290e5a1dec39a87451f2643e41558f6f211a09d413e82551546447c7b4849b200e016c12282651dfe0ce44428aa78016083a551c455089e3f82550ca97153200fc237810f0d3200ac22a8449089e007c550927123f21ca40b5873502463e4c87c82ab1ede42342a78fe095432a5c6d44a9d819e22ea54dc28118852a665408a97014e390a54bca8101661a645348c4e8d331a64081801b22a92a3e0568a808d332a0434c80ad1bb11a6677b8a8d021e34cc540845708aa112401080150036113c9ab8729014e1cd471d8f9319fe43e4155816b1ec6423413a810300b609ac54786230c4a167c2cc83f10d32153c9314a8f80ce18ac1544a8d81662a02545c455089e2c721c7c0fb071d13b612a8d5708ae11240108015083e113c13e828b1dfe452466184ed073e0bec98882229513043c22480151f292a1e0819294950b091407980549503005400d900094ff0b7c5344a7d826e00bc6224a7b80560a1494d806a94f323344a983b512e529de39a916694eb363c09c8dda94e714f49cc4a71a402432a537d0f90e7e2bba52bc351068249520bec17d1dd9295652b814314a9207640e917494d7162c8424a6984aa0a140874a6586120c0c02e4a63a37e049a27fc2d50b9e451a119d01d102a14f436684ff210d08c611982310e39038680c80e094c31acc8834a5f8a2e45ca52ec38706223f6a52dc2ff23c929660a68d9a94af317c52a81511b3d1b9635b86e4927324ec385893894ab29540a081451b91295662f8d988183011c0604a538cc61a72528c0df07b21e8217cc3e705f2106a520c66b04060cec9178a40949f01c405a4a4d838a3e7a524c3870606))) (q (ReplayFast.packedGroup 6 0x41847394af78616115c0108a2f85fe09d2514c55f25f91d8e55a82748b5332543b145718ae216a44d786fd135916a63818709139915c64e489cb0dfe26aa2b6c01b089e075451443f191de23544ac85f11171062e1f885a903150f6e4498887019622221ccc94b117a032c46e437d8102072403e42e18cf6129a157c94b117a033c4c8425391d614b44b3418b88920abc00a83f1145e24740c5824506fa0ec4040825312de18ac170892d0b3225b4345803b0baa02a422b802104f20e644b585fd040e154c2b89257274a1adc5b18cb11dea209c4ba8be514be25c43758ef112ca198424a87268733108420f85a10bd615f44b889731fae2bda1bec021002a4602157c2af06fa0a7491e8b3b145e02a44b989710e1225a432f818b06f61a1c1cc896b07b62ab42ea826d0b32254c4b68b59064a08bc2a9852711d615b44b383df1052039c3d14b3b945e02a41be82af053a48f41ed8aad08ae008413d8b651f01166621086131ef90df65178c74855f28bc63a8a2f1282062c122837d145e25cc0c5836d04a6175422b8449073225ac2fa82091dc615c431583af105a3bd44a9878504da093c157892c873328bc2f6896e868f04247384253945e062c12283f10152115c224859916960e642fa827d0c563c6412981f5167625cc4b582090416250491e897116b21c241a384210036113c6718e1d013e3df42d74347853e36e2129c3f10b322d2c1cc829d1db10936129834704992d2e2cc83f1145e062c59d8c7512d609140108015044624741038ed884074eb4101820712912cee1f885a98b5210622ccc3f119ae334c22b8021083e400c2cc85f3226d16661f88cd319ae107c8018a2f031602a42cc897312de16842ca897115ca197c1178fea965710c425b89668b330fc40c582450b32115c22a80150036016402d83890c2a3f6c6204b299302168456a4a2f831609142cc83f1145e02a45a88f0c945f02a420184090b523aba4f3c9e7139a1c1c4d649e78e1a1c044d745a98b52062a4dec70d0e1e27223a9cb3b13921c3c4d645a9848a166600a801b0ea50e16261805a86fb008400a857f0449062e1f885d50152113c2cc818b06fa16a43478671070a12f425989e7216a1acc5174385870a26f448385a713210e1691e857f16522dac1c24b299dae2d2a4dec68f0ce226f42d3859f165242d435989c7130226ec3838431135212dc4ce4b2999a6100c67c49bd91fe220448584c3019e22b2440c7071222495c48b45a9831616642108881137a495c30e85a8937b22041be818b0b3217540548421165218ac7be8b4d122626f44e58707130626ac218899f097212c445f8993019e2cac4a64b4d86ee1c144dc89c10cc2154c8444b2988ae11242fc8b61138522061be818b015217ac440818b0be615f422b84210042107c480cfd704f10df60c58599120202a422b8449083e240c5948b4b06fa1a4492b86b30bf231e4801437d92e217544ba896f0e0617ac2ce896912d6258c4b686610aa615b440f88650cc21a741be88b3086212e44b34b29920231d40c5c90101522ca45a68b57155a167456a8ae5031625c41ed89730e1225a45b3c5270862259a0c5c0a916522d5c5a6818b16c208de4e587011391062e1f88599165208dc5a680a912022d5c556862b04da0aac00d83f505ba1d5414f8b6d16a22d9c0c54b6d9dc637147e08f0c96cf029c5a84b298b322404054842112062454594870d0c3a242c48789050a4e10c44844599920216644818457004209d413d8b6716d717bc4884b6781522ca47c0891116cb18ac9034b638d1e115c2248421089e1adc8db91cc8b33115c2108021089e442413d85990d1e169c2d28b5723721adc8e6459988ae008413d8275120202a42cc83db1f02481c315896e87b725c44ba83db12dd166622b802104ea02a42cc8b611396270c38085ef13912d863858705139a17bc4e3459988ae008413d8fcd0152108420f8f811fae481c3158599223a19ec4a589c313221c3c4d4919b0a52149c43188f3133a2d767e88a4296b702a459d870b0e0214a44e54b59815225cc4b886fd0e1225d4294896896af115c22485a70b4a17d25a9cb511e1a10247574b51880610147514b4f914e2cbe38588a492030fc422b802112020e1c597459988ae1124227862b0c4616642fa4b4d88ae11242fd85a307312d2e22b84490b4e16942fc490187e2240459949e7804a3452480c90107e202a41a7838b06fe244c20c89110892005431585ef1f9e23ec98a891707621c0c03e81d5121524061f880a9122a24443158b4b12261bf4384891712160fac37d85290d762394480902106fe23fc1d789e723352d2e1f8838b16652d1e488838712dd2cf60e588a496771c2c38689aa967322fc38588b29667115c0108b2fa3ca2cbc20a409b8036113c04d81bd013d2cbe1f2827a965b0d447e34b29922a1c0448b4b2583aa228a591c6910d6642d256bc36b15ad0ec61d88dc51b7209fc6d54b199306261437e898695f324e44964aeb95d62452572cae5137d2bae481870b12252b964de870b12d92b564b189830e162612566c9c713861c144b743f18c6202a422a844f07e20d541b0868f0d22271c4e187030e0a26a44b7905f0382105a564c30911452ac65668f510a863af2557c45708aa0e2c62d8416955b27144e1870b12dd29de53b89a887e3) (q (ReplayFast.packedGroup 6 0x272411b894d0d9e455c49c8a41124e2cb445243058152062c12988c5055e1c2c4a78b4b1fc624a2129c1b50136062c05484550892108436582530b0a231433c867f12c625c44b98aad0a361bf42ca89bd12e9094e36581b509de0abc04d818b015225ac3d0825312e6144428b896912ca19b41d589030b3a169c4b689710e0625d492b892d060a08d44a0919b10c61a94417820d10ee2474300879b860e18ca1d5c09b12d6026c15781b504a625cc28b89650cda14444b486cb09de0c144a08209075629fc4b843ab8d96026c1298973055e06d42888969060a25041048ee30f42062c22b80210ce21b7c35b8953075609ec17b90a505510c1604d818b015219f491e86df12e21acc381897484a7062c3d080c90d9606d4157809b0152199c36786c30bba24743cd89710d0e1bf4384897512d2143c4b2830512062d441bd892d045a3b8c67b85630412250497988b30d3a218c4328acf15f6094a414c3f50c2e3c82182c6cb055e026c0c58305112d1e6e04d818b0f42032405486cf0d961e6c2d389028f373b8c91e820912811b2e04d86cb12d607d40da84ef055e062c05488cb12e6199c3d080c90d9e177448e8a8f12e21c244b4850f12ca1e6c10c89030d4a27ba3cdc96b03ea008400a8941044a497c2ce879b12da20a44554a8f91961e8436581b508aa11240108015151e146c33a91c70b4e0892547c09b0f42166c4b68b2b12c5232e36581b509de0abc04d85110a2e25a44b288cb12dd29fe352919a9197026c4b5866d03ea062c05488cb12e21c0c4ba86a50d66466c36f867d1281232e01080150b4e1f2e9ba82248d9706d4157809b031602a436585110cf21b7c4b486b312ea1c0c4b785a112e11b2e04d896f013625cc0c580a90842107c06486cf0d9633ec2c089630b4616842ca890312e225b437e870906f608bc218897512d2259c7eb852d09721f2c4a941b5836a026c465879312e526f64b6809b16cd1f2e4758af111651e8604d896e836b02a40c58ea103691dfe21889ba836b1e4c0da82af013602a455683a514fe2a3c5a943a58152272438289cd01362ab422b802116ad05b649481f50152272438289cd0d220ddc343809b155a00ec4de89ad0842008400a841f122a088c10f82e70d0242d47eb85950d46257c572832507aa0e94117824b0efa1dfc3d687a10f96406c205816d0a5223da5abc27508ae00848ab86bb04f12d4617b9334969b006c227852901312d2e054809b155a062c4538b2d80e20c341544a7f937a29fa592c9bd135a2ab45968b250396229a596c409080a2a3c2f44b259d5e2d44547c30d114d06d6157879311c648f447188d3129e062c46289b7122a08247788a8f0152115422784c3135a12ec2a08e95036a14c2547c41f151e2b2633a84a6951f23040678994918b108446248e39192008400a9375044a234e2d389c4919316844e248c58ce61612455c5530ae51e4e0c5841c8c9310842c285a526290abe04d818b01522334157864911be1e4c386870711c2238c33892608f271e4c464864926ea237a3c9c8d50c92237c157841f118a22ac46988e10ce2129c3c948d3855e232e0c58ea10151231632484c311bd1926157809b119a062c05483770e161c3c38288e111aa238c93085290cf62314468852720e2234a157c09b119a02a422a801b089e007c157864911be1c3c38288d511c62374286869124ae14a4359803b11a2027c09188c5216a3e0433e88cb11920e8c7388e29019e05bc455888903a23aba324c09b119a0abc0c580a90c9223543838a6111c5192604d88cd055e143426188d111564dd406788c8855f02a422a84490a422384291870b097a237a04dc09b151e2c9415743c39386271c37e89c4855f026c05483c31592192459682af1352271c28b86ff13892cb604d818b0152107475089c4855f2a3c1e18ac9038a026c9ba82ae9593026c54783c3038a062c0548a77083a145c7fa82ae8c932a3c0c58a6108920f0c0e481b90152115432484b30a363a84453464988aa113c29845f18e06270a1e1ca8f0336026c0c5845508920f0c20e8ff50a3a19ec36f86a30d6e19240de81cf11ba252c4ad88f3117a0eb42f8464988aa0f0c0c58449083a147433d86df0ca61924547801519590f0e04d80a908aa112400a8a770a424dd4564807b11ba27144a583c31e292b26054809b14ee4dd454781cf07312afe22a8675157d2a3e22b8021151e09d404d841905fa228a547c41901362b22517c021002a19e4547492b841a21220f5c3e703d515b6010911686fb22f4065894a8137026c57b84188137026c2d38015003601640e7805a81372d2c1be818b015228bc04d856d05fe0f9c81291e506fe4c5459d892712461c0c5a68617125528be5a58457004228bc5964b4d8e061c244958fcf12512cb65a5837d031602a400a8b2d169a40948f28f3b06fe185c8558b3b111e249c49581d50e06248a5a6cb4b08ae47c21bec449002a0df25a5c30b031618cc5a5841d169a06f406290ba969b0c2c0c58633169610742a880a90042005400d801f20c60aa464188a511ce10543818c8111521acc7f24b4b8616062c05484570892008400a8633169615c41f58ffb018a185c70d8b4d00f6055c87b4b4d88ae10840108015083e0aa497e827b0b023f5a5a5c0150036075489480568b5316a42a8863c9677) (ReplayFast.packedGroup 6 0x23aa10ec95302561154224810904ae39f43da85230ec205540ce8081897e22ca03dc18b0152026c0da8aad02da04ac22b8449004200543a981bf04360874040807b061a18cc30b90f6843b05b409580a9036a1d4c0df85a90437115400f8529024506fe11b870b0e0a27320dac16d0256062c0548455003e06d4129832b0cfa086c0938b23043a1c144498961138e16a4195867d164604ac2248015010201ec18682af16a606fc47c421d865619f4591816d0256026c0c580a9089200544ba870312d20cec0408dc3120610741a2837b09de14340fa821d12ca25ac52986630d490cee04d80a9065619f459189750e0625a400f816d025611540c5821b024e16a20e8c1d1112d0c1634886b3007642d2129c16d0136107c1298941060a03441708964860b02a404d816d060e0c144ba870312d214345514307807625ba182c6b30d2242d433d8aa284a702a4210841f0e1e1c14129867b094e143444989a90d221acc01d858a84a71e4c0b6812b08aa112428e812b08aa007c10c852902463e0412982af127e03444ab42af874e0d1a129c8e901a223b210cc99701a225420dac16d013602a44b882190f2614344c981b5015205b404d8971043214344c99163019a22fa10dc67d205d086644989ab0d221acc3cd803b216a19ec33e8993036b03444a6416d8136062c05484570892008415781b504a60c14183816d0436144428b88930d221acc19d89ab0f3600ec92b90b5145e097c10c433b8152062c04d82af036a094c182830702da086c28888930d66145c0fa84ef06ee1c3c4d4898b0cc63f9436586a50d39086e0fa8021002a2ab43a980c90a1e086c575822506e61654572822f06761c2c4ca894f0cc6423c2018848867725344c989c90cd21b3c56e421b955a168c2ce8ae5043620b440f872510ca0cec4a68ad713910cee385919b129d086e10d870b132a26dc2a986630ae5086e4da89c90cce22aa10ccb53245a43da0b6c2190152094c183818b055e06d419d875301362ab41828021002a05b434082230942229c05482af04a60c1c04d818b036a0cec5568753060a08640b6801500421a0411184a1165d08660c580a9060e026c15781b504a60cec55680c9060a086c10c83a50e1626d42ee892682db062c054830701360abc0da825306762ab4064830503ea108420f8aeb06e60e8c10e859502da2b9438586c3045e08dc4938fd705ce2574125877d0f5a3e121d1caad004200541d182228943072c1868b5287471d4c2a88b53061a2d3a183c3050042005418383a30b421f2a1d1c253036a0abc0c580a90746144453087a087470c1c18281f504a6008400a9375044a238c2cb89bb12962444117836b077619ac56e430784a602a422b84210042107c2d38801054a0c1c76b867712010c1e05485a704a620042d2830503ea06d427782af11c61c344a589a9136619bc56b850f096e1e744c8899d0ffe120c2504305860a48f41828253036a0abc04d818b0152115c01083070e161c1419d8aad164a2d5c4e6433b867602a2183c30504a606d4157818b01520c1c19dc5110cfa3fb444943078152062c04d8aad04a61d4c1578457004222940e58b2d16a60c0413a430584a606d4157809b031602a4210841f060a157c19d86df155a1d4c064850f0d0a0e8c4e4894d046e17743678fd7124e2cb45a68ee304122bac22b8021060d0e8e19d83050abe1b7c15781b50152094c3a9850f0d0a026c556818b0842107c3858705129e27347eb895f0746232a183c307105209ea465cee30412083448a88cb12511b7e19d8253036a0abc05485110dbe23164d4879b8e1e270a36fc0a904a60cec15781b50a22145c182818b0f361c3c4a688c50412083436f892711970c1c154815d16a5231644984491dc610141d18e9512ba48b47c0479b807602a444986910d6642d432e9257128e26ac499879b1216082417290588f37495c499803b0d221acc85a865d031616744d382350b3a269c1b5869d10c62194417879910ee099c300879b1245224e44989af0e0a26aa449c70f0e0e272a36fc90b0e1e244a19dc253036a0abc0c580a90676144436f8a611002169c4858707122d20060c58a61055e06d4288825301521e864e3870713511b7e19d8671055e06d4288830504a6062c05486990ca61b7a34cc6710d1e42d453086b70d32082477183a312b21c1c4b0433b860a094c05487a1129e0dac33788d3122a08244e2859b137e08bc2a98573105a1c943c2833b0806092a3d0c30504a606d415780a90f422004054818b01921b3c18285dd055e231448d8b2d112523161048ee29003199c38684ef129626a425b82090a1e267456b899109063f143ce47a184a602a438681b5055e1e844a589a90a1e26443fdc0cf098622f23d0c3050cce094c054870d036a13bc157818b01921b0c2d388ff12160c8c28784b7120e2424346848309421fec40087270e4a158c56b430584a606d4157809b031602a43d08305119623144db89490e1a269428784c3123b2a744c648cb955a2bac2d189b70e1626d23d0c4210a220eac9cd86cb934a1c3c4da43ab918a26943838a6113710c1612981b509de0abc0c580a9060a26dc4a4870b0e1a19ac4d989b5134a143c25b898d1336120c44f84a1165a2004101872515ad0c161298373055e026c0c580a91c4e231455680c9060a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x92c4df8307038e2452183c0a9043a1ba41e1807b0b4626dc2118b188497087405486e9078601ec2ca824a854b075420d424b936e108c4c241c7843a2724332822f01521ba42b88feb05be013c4b980d1019e238446081c7083108769ba80a9043a092c25e89910ff6252a125c9c50dfe26a210ec5a1043a26dc374807b08aa113c4c28423132a0a94183421d8b4202a437f821d134a4dd426185a1129212f448e421d81521bfc3748455089e087412582a513160c1e259852e854b12f425b89890862166c4c7424b92f612f44bb421d843a0e2c03d84230b36169c4bf890526ea250c104836d045e02a437f807b084625ec1528785019e092c45a82df22510a9641c8c3914b624ba10ec6e9009e01ec0548307097a25bc4b285a112d606fe2118962809f01ec05483f9009e1ba43808307037e0a9425e85a1130a038e4ca8423136d013e02789cd0152038c3a983f913920ddc10e89b715aa272403d80a908462654934886310da20bc19d852911ee48ec4af8373096226821b9c68701ce4c2c115c0a9084208ac2c9843115c90cee55686010c2e184457c8ae5046a21da10ec0a907f2038c02789cd155a1654572875315aa149c1574121955a08bc1168ae50b322be2071c04f1192013c03d80a9136e038c090821c81c7013c4db807b01c626b4090c985084612f44ca40e3809e27342cd89bf136e01ec210841f0b4e24544c28423132a130433a88c11fae06ac4af822f0d160f5419284c111820dd425989a101c63e5c090409b8cea471a027c0a908421c3404d804f06760e144f3821d0c3a455c2d089a70c861aec4d285a712b2242c1d48373045e1ae48e38946870b0cec04d804f00f612f41c283dd0b320eac25b91570d461aec26185a707ea0e9c4c7843113110e9e21183a713610fd6482897712fa22d44bc895512fe0dcc117866901c61a34241832507aa3e621eec38500f60f5e0c58980870b02a41fc85970b4226ec25b899d08622ca219dc09b009e02a403d833b070a12f429482a50b420eaa1d1c931120e263c45b898912ae0b9434580e307450eae4c389b90846265a1c2c0a90e1a279c2968999015208742cd89a7086225ea19dc09b009e02a43868385043a24cc47785a712160b94054821d13ce108420f859b134e25ec345833b098219d445c8fd701be25641d1c32504a10e1604d838507450e9e218899a8747013c0548421083e0a9449b88f3097a12dc1eb8991133a1a341d189b30b4a19cc48884c31fae0dcc11682e5117a256c0d18325075229443e343a380f6108c4c043858136013c2d382f686d7168425e89250846248217bc01500360e1215dc8f1084623b207cc74f01f105ee4bf859d1209013e054870b07f2006c22788df155a1d4c0df8b5b009e257435d9157013e05ec4938b3d114a0c34527417b88ae00849b4404f96b602a41fc870b08ae00841c886a907520e8c59c804f06e60dac575894d185609e2027c0a907561d4c192839107f206fc1d388f507b22ab40278527133e039c15d892705ee0e5c3d8877302f610242f442bb88ae008413e8278809f0eac3a981c7064a23d41ec83f9155a10842278af9114a013c49382e307ba1ec43d987af0f1e1f2420582bb045608d42c98ae485771dcc0b882ba87571d4c0e388f507b206fc1fc8aad089e1804308861715ca2be411a88a5009e249c17183dd0f160af2027c30d00e2013a1d1c3a90d520c941fc80a90e161d4c0df83a716b623d41ec8aad06ea068c06f83a30ee60bee0bd86110c2e2b9411a8af882f708ac0548aad0842164c5728235045e2be457583f505f60b74041817b181a0e5a1d3c68d0a4e267a1d1c0a90e162d6c47a83a907b21ec47ea433b80f602a410e898b0b42086e21189a4831726cc21189908137026c9ba80a90e160fe403d818b0436264c0668b39205a1a044da825388462b5210dc41f04331a0c253418b8152152c3a9409b825602a4386818b013605b4261894701a2262a0c5c70b07f21d4c4a680cb01a22ce425f899282db1d9c4a280cb116d026e25e8abe80f702a404d816d00f6094c10d818b060e0cec25e8218867702a40c5833b02da086c380894f0746032c46043a380f602a4129818b0136130c183433b82da01ec10d809b1282032c06888b309822592183c9e712ea25cc37f89688317086c129807b0d1e05b4095809b031602a422b84550892008400a86710f260e8c28e833b09820c1c85a86b7074a169c2d0822504f60e9c1d5869911010e9e4a080cb11650e963d0896e860f00ec3d083068747152c3c9437d826a371409b8d8c86771e4c10d807b02da04ac22a84490a3a251c26080cb11710abe21889a084a7026c157825312e601ec0b6812b031602a419d8ea0855f01ec0b6812b0316115422486710d662c8c36e832b0076152c28e84c106f9094e03d816d0256062c22a844904a6130429183a3055e03247ac84fd13210e8e0b6821b00f6094c260894f068f03444ca425384a605b4095807b04360cec0c582af01920df219dc4550892148425e8522855f05b41df90fa84a705b410d88c10196253a10ec9c50e1a26a210dd37500f506d6449884c80f705b4095809b015206d403d897112e61bf4384897512d2086c7c0816d0256026c03d80a9036a25cc4b8870912d21bf44ba821b03162ab406486cd0d861b3c10e823796b2) (ReplayFast.packedGroup 6 0x7461848274838b048445241c18842325a04dc081038e03344e383eb0136013c32f810905be105c2108b471fd608b411789370c3a26ea084c08101361062066c1210102026c0e3807b007603341c3831114ba167417c841b1396270449e83e907ca0abc343865f046a23e44b085a307561a0c4a8837115e2074a066c1210102026c0e081d10b2a0334489890f0212197c3438fdb04060da41c4837f11fa22b447f823506461a744318acf0a522392066c595038a0e245498fdb05be0c54452865f019a3faa101cfdb06a2115c01091570c2e1aec79d8279018a2d320e8c0810136071c0e8893d05fe10620e8c1c70242245c4e5865f0102026c11681c50712105c1bd868707d20f9447c89610972268c4f780e7261621b20e2c0150036016a0e0c03b0242020404d81c700f607044e583ab1372245c32f81c5152624f411681d112a21a0c157841b05be3faa0e8c20903a2074e25f88c283a33fa445741c59372272c48b838906fe230c4a888af041221a42d787810b324bfc49e41c1802a006c040809b024207041c4805a83832a4c7ed830b062a2294446889f111e224432f820725bd06fe101890d11fe083447d4121824212f40e381bf26ea265c4a884c3019e230a0dfc09b010204841c58fdb05ee12f403d85a5061e055644f88990846226a090c121013602041c581c702aa271a0cec21b13150486040838b013616840e3807b024213041d5815587d6105a090c081013600ec347812100761a3c21086430cea361a090caaf2169042618a888c819b08b411789348103071c027807b0842107c4ba8081128203344b785a10b3607444b5896d11660dbc084842312ca19d47eb85a712a6240c1d7822f0d7104260278962819b013c05489710e1225a404089410cd6071c4ba85270a52259c47580cd11662b54027897106460dc40848953009e25c434380a9155a071c4ba843112da2bc4308822a8213039c02789710d0e02a455681c712ea108420f86bb1fae48ec8ab86010c222be457283e3046a1e8c1a58835101621dc412896b0cfe2592066c04f038e25d405489710e1225a429389670a5223ac073808112820dc425f880312c902060e3804f12ea1a440548421083e0cac06689710cbe1c244b48109119a048485a8fd70d46254c53c815512ce14a4475808104ae039c0ce87b11166201c25f882512c9055620f8421038e013c4ba81211fae03344b8865f01521c244b48109119a14b425c88eb010206744594121809e0334054807b0d061a044b2825312d504260548ad5009e048408489648243107c28782188213013c0e3897500f6108420f842312d61a047eb8953021240b4459410981522ab42d18aeb0242013c4b8837b0d0e2bc411b40cd809e25bc0278015003607442d3805a8137071c0278155038225d4066896f0b3625b40e8809b03b614b44b3843112c5026e02781c102aa25bc2d0896b00f6042404d81be8213013c0aa81c1128204240e241d18b4225ac03d84c1037d07164b785a112d601ec0e281bf837e2592084c04f03820554066896f0b4225ac33381c712ea166c4b684550892146c0ac84c11f0222cc2d3895306de240c1d7882a819b013c0e081090382013c0aa84bd03a223344b280cd116507062a78455089e07041f581cd87d214d20e0c1c102aa0e2c20a41c5883e2b220e0c1c1038e2bdc4e3840f02aa0e2c00a801b003e071437d81cd22c23f620e6c455089e061c93141c588ae15b417a8c3f0383071c57b89c708aa008400a801b003e3e0491d8183222e048c1848303038a01520aac0a9039a05540e9821d0e12071c0e08aa883a70c540ea8a7682ab013c10e80a90e1205520e6c0a9043a1c2402781cd02ab153c4b441098396225a040c01f08aa04a402788eb12a61aa4054870912d2233453c825702121ec43da876102aa13f44b2808107be0c940e3804f12ea02a455680df05f60ef20e6c0a9043a1c240cd81c708aa008400a801b003e073409581c10ae229dc47383eb018a06f430a892302460f147c089590d520fc20e0c0a90e120734095819b08aa007c0e081d503a6048c44588a9110e092c7c088948497037c354824a839b0dcc0e681d511110dce01080150036007c46a81c911cd0cee1f28e1a843b071c027897113960fac10e837f082a013c4b880a906760e0c53b421d809e25c410e83850676237c4a6804f12e202a453b81d306e508760278971129a0dd410e88be870b07244524375809e25c40e389cb07d6355210ec8a503921b8a0e3c04f01521ba410e85710786071c37e897106ea0e0e0ea88a486eb02a437e833b08310dce06588be86770c54452424b876a214a0e3c24b132a013c4b981c706fe02a410e86e9078600ec2b8807b1632108c4db8681055e496c18381d3082d0c1e4708995019a2302125c21d009e25cc05486e90786092c18a88a684971ba4054821d078600ec0278973038e1a0c157857106fe092c20d42af88ae11541b083e51579092e0ea88a6838f08744e4804f12e602a437483c30ae2253c1b881c7070e0c442ce89bf0b4626dc9348863105e30e449d83e705f20e0c0e688c1019623820e3c21d129e013c4b980a90dd20f0c0e38915136e27241b885710b5e49a42cc886912761e0497889291162229a0e3c1c7132a087405486e9078615c42ca89bf163212c415741c7929e)) (q (ReplayFast.packedGroup 6 0x3440298671164602a4062816d01a203b4029868f0ce2108420f865b0d6e031400f809b08ae008400a801b0b4e3d3c305830d0c66016c867827b05aa48a2076c05301a219c4062868f003e108420f81cd0cb606d40df86b70bde03b47a741cd8baa02a422a850b033e0094647827118da10244668131015506fe054805301a219c40628b23036a05b61d284c3097a05b446e41b58d1e19c4210841f0cb61adc276841881a3014c0e3804f07d60e2c20b40cb8bfa16842fd40c5a6ea014e029809b0152032c56680d103aa03141878418818b014c06580c50152034404d8acd03aa115c227841905fa48149eb81d0833f0d341ab82f68197031402981c70bd610742a580ca82f70ad40aac02b23b9032e02980a9036a02a406580d18712271a065c09b08aa113c18a8419037a14d2062c053019603140da80a8818b032c062805308aa113c06884b50a5d034606580530136115400a801b089e016c0e69308819703141ba8053038d031600f83d700a60eac0aa809b018a2a3418a80a90e0608bc0ce40c58e0a02a2029c0cb018a014c06885b30136013c0bd83eb061e0a92065c05301a2032a0bdc04f070e16ca08ad10f0b65034620f80d105c2031402983d681a303441fc8053076a02a2068c6910d660494029811501a2252a092c421083e0caa08ac053138503460628053003e03441b4818a81a30dc428582df0c8e0d5c1a680530152105406840c580a60314112834d06ae142c16f8115082a25ba08ac0c500a60fe4112850b01520ed4204854f191d034620f83b50a52149c475896701ce200c4b2850d094d032e53b80a8818b02044e2805380a6020404d831507d6185406888c1018a253c065901511c1031604d80c5062a115c010833b04f1034604d8053018a115c010925704e9014e01d801f01360494027925716460da411285290cba19f415d8155151a0ddc1ec830500a625144c6893101a223440cf817b12420c342f786330c0218444c78235022a21da0bdc2e3200a099a068ca4712562482029c01f060a19f404d8423077a212406783c301a205ec5238053037d0c1633e8311084625141db83b9060a2482188c3bd076e0ee44928305948e05ea0ddcd011f9232820bdc8d108462362092c03b024a08940274125824a007c01d896b084605ec4b241258076007c09281bb01521d4c112c679164506ee01d89a50846262c0bdc369009d049601d80a90ea61c3c591867b0cf20552066c03b0375007e4c0803b003e05ec066812503770e14027412582f6007c4b1897b0622260a066c96312f6261c38380a8803f05ec04d8305019a007c1f58615130200ec2a48b22803f0334182817b12f6108420f8987130200ec054870313061a3c2d3838b0b4219c42cd865b0d6e3fd44aa897d120a008400a8943044a08244bf89870136008400a801b003e40548f281bb125e04941d686031dd5033604d82fd019a026a0bdc17b13010c16040898485ef142c16f841a82f705ec48282f713060dec04d80a901022614182897d0cc21a74434878106260e0c2f786330b5e18444c387051162258a1c1c983120a25f448f92f1125e16642d7431381360c04186892f1fa6247a0bdc17b0b4e260a0bdc09b062602044c2830512fa05ec117896282f719840408985015209140bd809b062600ec1bb87050d3a261c431886524ae2c8c4178799125e19f411a894310ee099c300891f0bde18ca182c09b007619e40548b23130e1c144b18315045f075420c4155878a264a04dc8a3060a0554117889b114600ec04d867b16460e0c56c80a882ab12f40aa43c59306108c4da43c3916a108c45d43bd8cf219f44a4432b865619f432d43738d664732188c70f01510c160548311060a225c1b9889c876b23144b74305813619c4182889c875f0a1c13143838622225a182c311112e026c38388a3060a22a21b9c70f11490dbe0208dd08623026c117889b0cf60c4400a80210036007c1b7850d11ce0dcc1a78b3286e7026c117889b0cf60c440548415069a0e2c59188a50e0622a21b7c41f094d0d561aa836108250c4616f809b0a160dcc33d8b2311520e0c45183110616026c1b980a9002a0dbc0108703114a1304936933707b50e0e1c1889c871317c44d443858ce22c8a1c1c22f1136026c1bac41f05c314341704373845e226a1b7c22f0136226c11bc67b046d0da633d8b22846f107c28b84a6845f228c248836f013610840aa88a506f60da433c85eb0b0a16540fa88a1046e08bc306886886d312441b4415580f616840aa436f8922223445185a306d3055403d434b89e21ea2192c0411c490c8e0208db8863b01047a9430387da1d5217dc69b1e310be670e843b1c3d0bd676d843b1db1013e027808112e5071e04081c7139908662708218840700b410141d38522074a16cc6730c910abe14d8b3484af0dec9b142538d22277a090c0270241092e1c58fda846f198c4f7404d85b20132040c6c1010108ae00990b6843b10ec97c40ef84d603ba10dc32909b9086632883f684070a2c7c341d3804e21f20e8d32f2215071623493ae83830a54725412185223292084c14b0639026e4538081810202a4090809b14ee042418a8021002a006c00f88a50e12239a066c4570042074204dc1090242026c06682691225033609080cd0136071c4e3808108ae008412281c1038a) (q (ReplayFast.packedGroup 6 0xc14019829f17ca0abc20c8e0905ee100c5ca424b8876303a120ca43055a215443b423b80c608ec39b87350fde10bc75f8f831d8108ee031846705c243e4189400380063a8c21d8ea708ce11f49488ea28007000c11d832b05ea0c54235824108763afc1ae86d50fe2205480e86f70886092c0a8850284831804235847d0fe21f4c80e83af04821b5437b844302a20d1a18ac03f1d5e372c21d925306a50bd61708dff027f119c09f423b85c20bd4170834d08ce0c1418a843b047610ba18acec1190e0c5475f434d88ce37f47038dff1c0a21ac8718cae8007000c17182e106760bd41a6843b1d8243e439a87ef14463b0a11dc7f10fde1f4c39a90f904750d36233934b21f23b0424581cf1d390bd623382f48677119c1708e031bfe04fe21d9376800713ec17080031bf63a9c10b8ea309ae04fc21d810f05cf1b4429e934125cd000e17382e106220cac27d833b08ce13ec00190a11d5e3afc36a834d06bb092c23f434d89ae1fc440a824b0a050d1e233834708f9000e27d8003069a00c421d84670c020d66217863721b60d5e71787ee869b10ec01f860106ae0d32001c5cf087600fc23384d704ca42cc61882ab0abe3e4c39b87350fa61fbc215842726d6000c27c8f8a869b10ec26b8e9b069a3a4a1abc263050e0d4e928934d1d250d3609f86d5085e0d1e3f887ef102a40742828e2f0bcd0cee6fe8dff087629f2195c2e11d7a380c766843b007e494c928934d1d310c9e233843b0062436a173c4fb06220b9a18accaf050e001a173c2e71d563a9c7518ea9278e10ba173c46705c2019417a830509ae0c4c3f58ebf05ce3812189ce071d823b4401f843b24a610bc928830f0fe20aac5fe87a8862300cc0b181d6861f29bc74e430987e60d8c16e43078d7a09e2182c3051bf90bde17b830504fe3a741738e94860b3adc1738eae822344f408842f79bfa09fc6fc42f59d7a380c76782e7963e43e2170c2c524de0b8208cc01523061184737811922490b8e00a846123e90b8617085d5008202847518ec105c63af4137c01508be0e3423a84df04de4342171c0331916022c171909909f50b8e2db8cc7107a1bdc75742e1901e30f475f42d98b922e1215dcd9b0ed63ea2152c6930c41099e5588ec2849714f47614241a2da3afa11dd16d1d8108de0bc8765100e12aa117d0ff1d81089674e8ed10c663adc20c828708060a6c5cd41fda1b6178433683a083ab0e049c741cf893618da0e6c3391429072e00a85c308ee117467991b8838f00548bb41c38702310a0dfcc7b21b506d62bf8b368357157c3ed41a988e6343a0cec5c904f5062e053871282db0c9c1948718824b0e0496a40db8672425c84e40d781b6000c06b40ed807e11bc905800323f5038e75881c481a341f405a40cd802a08ec120802281970a1c77140c5851a2f42059c0d501b206ac9e882f280f7119c8ea92cc802b005403d40a9a66210e204dc46726d63b9421b4081877e06a2027c7ef085d005600a804e80a70d4c1af4021862a405200fc02f085645b4467401b804a32e200ac01f00a6005400d80cb00b6169c2d2802101a2014a010c053002a006c065805b0b4e115c227859f0c3e026c06280b3014e19c43478081216a1adc010841f04b602a41d28f3b0565032e08180c481030314029809b0a16029c08182df00760d641ab8457002a006c227805b0b3e187c0fe401f803e014c0278671018a1a3c3598b23024a040c01d8398803f014c062809b002a006c0e1801f0b4a016a00fc0c50136072c0db81c3002a006c02d8053003e115422785a70a6212cc0c5404f809e1154062809b039211240ea8521039e014c20f8081019619dc2538081060d032e4708053129e2afc1a340c580a6026c04080c5038e013c12583151389031606280530136115c01080e301960e2c3b140cb818a038c029867108ae11240ce80cb0d6603342fc81cd0a2e1b72065c0530152067407685a70b36032a076c0ed00a5032e0ce8021018a038c00a8223003e014c33880cb0d1e026c210841f0b5a00ec32d86b7036a2a340b6836b096e0e9c4c689070746081c173830105e906d611b80c4833b03140718053003e16842cb819d0ce22c8c63c8a60833b02a41d284b70efe2672071c0a900a6026c977819d01c617cc2d0841d14c214441d2419d815212f452f85170d663fc41d240e381364bbc02986710152007c54680e3164605b452383d681c72b6c28540cb80a6007c26080e3019606742f985ef0315067604d81c7009e0c2412540cb81c6014c22b8449019619c433985fc81970674071805308ae112426184bb0196067c22a844f164614ba0cec0e300a61304054804f0ce2130c63c8b2302da16841d240e380a6130406281b5037e038c0e6819c81c7014c26080810d1e007c210841f033e189c32d82d90ce2038a0e6c0530d1e007c02780cd024a0b640c541bf8d1e026c210841f00e221fc16f83090a16013c338865a836b014c2608081003e026c3298643033a2c8c02780e30496189c18482d8833b014c26184c10152026c0e3916302da168416c92ef074905b6054801f01360eac0ce870703162c0454640c58152031401d850b033e323c204896e81db0e94068c4bd07ad031602980d10ce22c8c07680c50136115c210844f02da0e2c20c8ab5062a0c3c97784170c4a0b641ae8d1082db) (ReplayFast.packedGroup 6 0xe0e13f84011572278a120d2770fde1f7439a843b007e2fec7c9852504822792010c003070610ec2338385004221ac2f090db0fe21fdc3fc866d0aca1eec81e877107120e662a18de68713125c6de8c23184e0e246e440218876119c001839918d6000c21d84670bc200841d0c543021d008621787ef0fba1cd46708ce519ce00cc230843b08ce0e847108cf126763e4c4f2817305560adc52185c9053e42dc0eb8277101a085c2fe85f90d6e1eac19c80211fba0ffc5e043a181161bb21ccc43b08ce0c4c43585e121b61fc43fb87f90cda15943dd903d0ee2125c1cc8543101e39221ccc80f18ae31641c48e2c87170714087438580060e0c79683851aca358421d936b0fe21fdc3fc87bb0fa640f43b8842b085215ac2b284971e8e0e2613f840102860ce49a7935b21960f1c0d983d1049208b41f186a924910e162a18f74870732f42338daf1e063b74230831310d6384c3fb838d219a40f413e824525f63b9a032c06510e103462398346813311d4022808b048a09ac12d82ed24360aac068809886f714e441d4379826e13ea1bac9ed276227721b8c0b902d640320e7c019039d0c3e29e9328846f00fc031846715de0c3c92887f10fde0ae47c187350fba134c67f843501ce08da1b5c16b05563ad2060d32121f1005600a80c081d300540744369802a47d21b1c01524250b2600a82c886bf0054841435d802a47aa1a9c015208d0d3600a918e868f00547a0432b802a3e9217ac0151f690aee00a845a804700540114263a6921fc20eac24504b609ac17691130d89039684590e31445000e00180e503aa098a130c531095212b421c85870b62403c311422f8116486c66041d583aa10ec75782bb04c20bd411742619f4637fc1348e95005237bc39887290a6e1cd467f816b1d860984760862f0522322c04586cf19c6179c29d8ab10abe16cc2d684730352137c350859124c645ea15dc1d508763abc645808b1d460aec01a826505ea3b0419580b522d2454416a8a5920d60e740af89d71906278417289da8657099401a8c8b008a01342a28a3685eb048476142bb83aa10ec75185d51d5e0a441548e9505763b0417a80b508323b0c20189fc85eb3abc7618ea326ae1cc43e0903d0a6e0a4436784030bce0bcc784932d22290aee21d8ea31d2a4d5c39885371d5e09869ea8ec283ab07549e08eaf05220aec11793c11f4637fc130901d26e239e215dd3c11f4637fc14886091d29075623381d51d5e0a4452c8a1c83ab00ac62781d50522085a131c0e500063fdc13182bb08ce366c73c855f15310aee6cd82632792368c2ea8c3d1ae6365431782ba84cf097401a87fc84c7366c2ea8c3d1ae600fc6cb831313ea10bc9288da31b2a1fc415585cf0f2a40743dd8b77072209f46cc80351b2e17541328da50d9e0f242f383331451073e13491170387004c2ba40e581ca070c2458ebe838703940e187cd091601047548e0504c64b0a0e1c0e50006122c6d040e588ce000c0e181cf1b363a5475f8eaf14b24e247d192cf067237fc396803f0e8a47e4133845d0c620bd406f80e501a50bd6967872d0e8a1cc43bd833905160b7c619855f0406001400581e50ea2034a133c267039f070c00187cd1b423654195843b08ce073c6cf41c388ce000c04581c31b36322c7518e951d7e3abc52c938906720bd41a381cb0c5602d4994834d14290d1e00a8d9b1d2a4d5c39487351d8243e49098dfe85eb070c133c0031b363abc9c48a5908ce099c99441c388ce000c21d82f5004e0d1c0e1434d8a7608ea1a3c02708764e3c0ea828b042d070e0e18e9085eb0bd46d0433ba6324bd217acd991b2a0ce4018843b08ce0cec31582f48397005431585c308ba39bc0e584e30c8a163c888855c867700546cb833b1b460c4c9098d728677366421d8a551b3e126c8b687d71f7229cc550432b853210ec23380310c6231ac48c42cd8a7a026a139c2690609001e37c86288007000c8d6800680070b341398b1100050c5620e932a859b09cc001833b0066022c1668c8b04d20a5c9bf8163060b3e8402c805d10ce3dfa166c03324620c1421d82cc861f4f1c5774305807e3af47678ecd087633ac9288e9905560b866c98fa684e702bc00342258abe4ce2003c0071d46005400382e11bf6000c22f8033060a3aa413982251d5509ce21d803f006633ac748925104ca07b414d82ab1862427c1398e5d17ca16041bc8340860b00fc031845f053e2f9427d802f0172172421d8467085e436c3f8855f001a4a342fe42f7856a494217ad0db1792157c98c93a084770d1491e92f3094a133a003c0150006001c22f82258b9e463a003c46705c20c1417a830f075e0c5411d844305ee08946438ec115ea001c61b90ec844b07d401f843b24a20ad41128ed485ef0c541d782f715a6321c760800721d63b0a18aced11d7e0c4e87c873f085d0c3e17a82e100660a7c0eb8be50916117c14f85c90256119c18282f7061e13ec01f806308763b0487c80b9005a0ce439b800d0e86078c06c84df0a960c4a187c5c909f604ac01f8063061e3b0487c8481017200b419c87370a7600343a181e301b2137c189d3a51fe50c3e0188467085e18dc86d87ef0e6a1f7487c913885ef0c3c21d8e9485eb0b8423383051c0e37fc21d886b0fe2407417a83af1c0a4af487685d91bf10bd62338dff0876)))) (q (q (ReplayFast.packedGroup 6 0x35fc0eacc3d1ba506be02281d480ef008400a800300eb378c65e8dd480b30dfc19f40158482000c02c81af002a01d41db807708ce0a3436a853f268e1fc440a901d087d01de0d7853f042e09a40578fa7052e2f5c2268f39250a1fbc39a8f93055641a203accbd1db200fc6448e5f04d202bc65a803301160a5c1824015800614fc2338e3108f211fc3f7873519fe3e4c0b582ab04a20edc17684eb0066022c79c8cfd0b9e0d7403a83f300ee452c5319067002a0e748878ee887e7173c045904b04ea0e740f883dba4523d2203ac07500e609d400e906685db000c233803f08f23224738425188ce11e465e8ee2835f06bc12883db077248d470e80af05da0a3436a829710f50f6e1dc83db0772119c70e8df3015e09a47a18bd71c710f6e23380a11f4601147348f43207e3c7a1dcc5690771094665e8e0f1f463b620d7c46708f209444fa81af05db48d471441af84a227d4141853f08ce11fc3fc87710fee40f43f88757102a11e40a281af09ae176c0328cb722d631cc28184330b7216ec24a849d21aa1ec469a87c4835f37cc23a8033014201148689075055605ac1768a85035d094629f846708fe119c23c825107b648d470642518fe220543f7813309ae10cc1f98cc704a10fce1f9926f1c1d0fce61e8e1887b737c461e8e5e84a33bd461e8e168483000c02c83db07e6090429f8467268e1fbc3fc87350ee23e4c99d83b7019234846928f1d015e09a40a289f904a206cc079805e876f119c9a387ef0e6a4cec7c987dd007e018c29f843b077200c404d902913ca15940b6868b046a209424c880909aa20d41db90548483000c12083f287eb32f47af42419c6214fc23393470fee1fbc40887351f260aac12080c91ebe11cc2e786251b961ba47b0840126c10906718853f08760ee4018824120510fce65e8ef287b7016400183db197a0f7671b8fa31e390f6e0018467268e1fdc81e83db197a38dc866824525f6372a1edc08b04fa0f6c2238cbd006638dc693928687b70e341d6ccbd1c6d0d1e70a8c3d1de50166001805907b509de2398347075901661ee83f304ee00cc045824b1a3e3c6c05782691f4e0a5c2268fa100b2017413a8049058648a218bc5390a6909de01f8033011632fc7788edd087602bc1348fa7052e113492882ab04ee09d418b83e5003207c451b43f387e627d42338f3507ea0fdc1d3c3a708fd0fde4fa81070802346468e828308ce1fc43fb87ef0f7640f439a8441269e4cec15882ad04921dcc3d8833902860f441e386c707350fd679a8e7d21422f9c0b7873b0ede0e9c86543f3807e0b7c0418ef10876015c217847324a21fdc3f782ab10221f742e785250b0e18a47828ee70dd210242a18f9a87bb0f7478040db805a09fc06d43f1a1f20ad439e903d26b6372a1eecd5d1ab2119c7ac843b00620f7479580af04d20f9c3f887f70fde1f4c40887350fba10a42158f93267614944f2855f0b0e209440485af13ee3dcc41a869704a2150c61c871687cf10ec9df43dd9eb20c4c1acc43b0062119c1ac43db87ba0f6c019808b0496347c9c28e3487bb384c61e8ef087b700cc0458d5f270a39121ecc28d193d0f5e36a907281b7050c06d43bda1f20ad443743b78b7e16320e7c0411c8a27d4710402180420edc0018cbd077a32f4233808b039e4d1a1eac4730b8618c4134923319fe3e4c0b582ab239e188c37c8591078a48a408e43c582d2419a0e7cfa3246635ec31887ef0e6a3e4c1558473239e1be414c8c1b039e445a1ded2331bae119c00183bd0787288c6ec43bd9f4648cc6bd87ef1a161cd46c68cff1f2605ac15584eb238205a49d343b9887649dc0188cec876f008400192331b5e18c46e9803108763e8c6bf803f04d2119c9de87f10fde1f4c3ee842b226610da1dac33901ad0e8e0a58634865711842e48fb080af3c0c76e83131c25013e200928880430084027800300ae374c6e2814b1b721004315816908322c1a02bc62b0b86022c1d180570656387410b846106d239a40878be702de04269008108875b11cc9548fab05750cae045862b0b860e8c02b83ad08c20cac0a5827f08020ed2195c4671c5200fc582832b1ce10eb623083ac876b18ac20c8882875b14fc70783691b6e397a02bc08b0c56170c1d184611e3638d41d38f350286015a1d3c5431eb9015e1b48e7d17ce05bc538404f8042119c001804f1ba614fc23f87f10f76231c6dc8dab1b8a10041d58dd8809f000c045804f1cce015a1c1ca23021d015e7ad8f1b1de2015c71a90f9056a1cf481e935b1e69015e68f803308c2028402290cd071a015c12d8c2b1e6a48a4200833910f2283a027c03308ce022c3f887ef0eae1cd4027838319ae203c70e871f1f2633fc73482ab02d60a7c5938211003a00640f8839d146e443c91491da87071cd43dd8033074e203c1c18e3103ae04ac71d87bb081238a41d5c27f06721b441e84383870638e21d3cef51c620e964078e0e87073e4c155829f03ae3ce4108812b080209fc1c890f2809f1fbc39a8f5b1e3643e44078e348043000c010804f074a32f46de843b14aa05a41c18dc8874b32f46d74389881a35d2027c04f085e00c41c443a388ee4aa4075404f8c56022c65e85c3087632fc0758e1308e63de402740eb80660284075438988c210ec3f887d316410e161558f3e804300bc0018cbd0041) (q (ReplayFast.packedGroup 6 0x152c23381d7089a4b2c6bd847309be175439a87dd19fe3e4c0b582ab0a6212a421c85870c4618bc05a8b3b05522802178c00308ce3e8c6dc8283060a3e8c6dc847f0fee1fe481e87711bb206c62048f3f0556300c0b581930c7a06c215cc171040f071c6ea41cb88ee072a0b8c171040e150c1258db4840f175421d936b0fe21fbc3e987dd1f5230f46ba8cf113ca05ac25484df08e6152c298417182e2150c0e38dea82e3022c1038031087618049b581710fe21eec3e9842b0abe0ae46c0845d0b8618ac2fa8d850d8235e4202819904d216cc91e814306723c245b44199816a066215cc477187a072e2e1862b2552072a103c43b1b6230242e1862b1b6a150c9b587ef03960e220d7c077002a000c10382b91bae36ac6e2828d035e376215cc43b0baa13bc23382f100c60ae457787f10fde1f4c7c187350fba137c2a58be7267627948ea84a9090e111c25592b5100a12443f28dcf098a1a8c88342f18876175415c8c3d19d635d215cc24b1b65081e10380771baa005403b82071bae0ae4001808b1b560bc46dc82fd060b150c6ec42fd983618c422e854b004237646e28a39080a2f8414c8c3305fa17ec2bb82750db20074535900285e30ad487c873d207a4d6c6e24207857201dc00a800308760bc46f48db106260c9c2a58dbf04d237ac2a18a2d16f22fac103830d173d0bc61788305064e157c189845d0876020c8ff80b50a96043c2a18a2c860b05c42a18dec85e310ec6d983130a96369c6da86310a862faa15cc003002a01dc15c8d7b011611d41208dd4857310ec2a582931b0236142a18a2d241a2faa149c363187909062a584df04174174102c45d0576008622e80e5004101de00a81f700ed07ee21790db06ae17820fbc45f03af173c1a6407780ee00540eb800309de07dc120829303f6117c1028be70e6a1fbc0e28fa7021d0816120829308be3e9c27781fb0baa39a42a582170672050c10241fb8b6e00fc0318283056a43e41de8af3203e404c39b873d0416158c2b381fb0d1240747c1903d001a32643568f3f06521222149c45f05263e9c76c4293a1f21cd43f781c51ded090622f8ef504823e9c78f4241805a175422f82df0506152c79c83390802050c1028e8117ce02e439b87430f7603641e88491139d08160ad92e3094a0d143198aec83ef07dc22f82051f4e3872102c08b1f46335c37641f7800607dc102826f050638a40d78e3a840b022c7078cb50dd907de0458e391a5e1bb20ebc077002a13bc23380030876075c031803f03ee16dc1898aef19d649443f887f70fde0ae415b901d0f763e0c42787350fba0afc5f3933b13ca121c2558809100a20343c387e50c761a9c35887ab0bc60a4c1ff833502860f2a0fbc24b0a9600bc21d8467085e17843f784910e6a4b8c5f38e6483af10ec2ea845f03ae16dc5778ceb0fe240743e98c3d256a00cc2488dcf1c1a1b042f1827d050e01f40578e0a83af175422f81d713ea3e9c19241d78baa358c70b4077802a000c120807703ae3d7c22f8ef307e23e9c78e41d788be3e9c001824103ae07dc01883130a960e8421d8cf126d605bc3f88e6d0fa6333a0fbc31308be3e9c76f41d79e0e05c42a18f7680ef01dc00a41998832288203bc241000601dc0cc92330006075c14f803309ee2f94095826303ee043c734854317ce05bc98141f7856a43e439e903d26b60bbc1788e71040a07dc36942eda07a4d6a0ebd23300663ce478f829f03ae2f940958e811ec62f9c0b7854314e1066621d800300ee119c0458637092206620b8c43b007e00c4678936b013605c43f887ef0fa61cd43ee842908563e4c4f28565046a209442a858c80ef01dc77a923300663b6415a90f91dc61cf4200903d05de09f427b8be50256397c04281ab8a863bda03bc45f08ce022c21d82ed0c6200bc07280770356436a176c43b05da0c4c087854b0a8610641318bd485db10ec7708f0b0a963272120c24100060d1c17683051c6e028406490cd1b96073698c81cc860b09f41a3845f08ce10ec6b182971c46372c43584010fe21fdc31b83270f7640f4248934f0412050c4e783d085db090422f82ed071a38da176c241068e117c001843b1ac63e9c7118dcb08020ce413f8b9500b22e22131c04f021e101410b424180060904131800308be0d8c2a580e5068a38a471d84050672150c91984191785098e018843b08ce022c30381998a96117c0728363053e17246e792e30db24e9400e81f3210a196c1b2836103324e02120c3a508760d8c2a58e190a86383420292332455086643c8a488387100451040e58db64b8203bc54b09be117c82e82bb004308642e34015800603940e18021002a01dc12082630772094401f8c891b19098e01f8c891b120946231835c8483000c03b81c30042005412083b90a7e375c94287f1203a0f646e242418006070c0108015197a36aa0e1c021002a01dc6d7824b1ba506be9e281c4832333fc7c9816b055618e4094411fa09609e416a82d107b5039612080770042005400180e51aea0ee46bd40e5804200542318003048201dc61e80e51bae11dc1af853f1b56119c7d18db9008a43240b582d708ee11fc3fb903d0506306c045826304a206bc08f81910385098e29f846704c611fa072c24100ee008400a8c3d1f4636e46d5828301ca3762128cd8d07723622120c021002a) (ReplayFast.packedGroup 6 0xaac143809d21662c3c71c41d780ca0c1c182845f055e39fc61e8df70626075c746430783f60bc2182c06503f60c1c178845f08ce0a6c1c682af060a38da183c1fb00060b7c033846701062f9c0b787370e721cd43ab87e10fde279425480b9025a236c086801509a20e4423d853b053642b483284530b9e0c2429841fba24e0192058c47306be173c183406580ce012c03281fb05ce0c6c0198f35015a0a5c0588fa71de2113419c828d13f64bcc98c834500aa190c00c8c66863707ec03280ad00660c6c194d0351c690c6e2338f1b08fa1fbc3ee803f05ee49442928f5b0556161c18d42e7815a00cc85b8f5880cb019c025912300c902c60588fc3089a0a840f68c670c86097c84f902d1a910196032817980ce4ab4025406583f6019c0258065015a0ca476c406580ce012c0fd806502f248dc6f9417980ca019c02581fb05ce119c91b813909ae38dc714847d0daa1fc440a85030a7a38ea032c06700960194233847d0fde1f7439a803f05ee066c0bc42e780ce46bc025406580ce012c0fd8033015a42dc09c84d7007e0bdc23380651b960b9c7b0406588fa49443f887ef055a0ac440a875700ca1f742ed916b0b7616e429289e50b1a20c441b87af10160e5c521927e8637173c88484730c521a4437c8a1683f7019c0fd804a846b00cc050846121c907ee956831b2376448c2ea8041046a07ec0e78e12846b1754020860119d6015a0fdc467005e07ea0bcccff1f2614944f283e3046a039c0bc88330ec90c6e18d91bb06b24d9c01780b11f86112c223803705424a8412e8e45163a10ac2af8d5123390d668dd831b006e00941ac80411e56357c72280ad06263dc485982d5142d0d6618d834b815a3f2a18dd12308ce0c6c9bb80ad1dba0ca6194821686370c6c4078040864b1b041e7431b864a00cc056834b063642dc6fb434b815a384c7168329867218fc8c5432586260c948dd83591cc50c96056831b235e3c048c58dcb263229b218dc0ad006629f485b8dca85fb02b485b42f180ce0052115c29f0b9208ac5c242e1a1fe38e215cc28304fe372a128d0b31d01090662e80250a76078465381d8846f018c2db846721f21cdc39a901d0fde11fc1a58c9904fa02b403c41b5833608da0d7c1711bd203ae6ea8dbf06263602052c41904c6288204dc55f06664c1203ac4750481012e001809b002a01d40258467268e43fc05287ef0e6a33fc0b584671a16020c1328035011602d4075843b00ba306c6c6916909d611cc37c837a81d7029404180b50fde1cd4233933b0fba099429f89e500ba28b44fb84c3097e28cc63b8a2a814b03ac87f80a505c103ae24580c382e23602052c5d508ce010415c409b802a01d40258003013602943f7842f1ba502966bf80a50e6a2f9c1288d90814b170c31583991ba610ec9b5840d0fdd026e00a807500963e8c8de80411ba5012e04d8003018643fc04d8003009632f4052910d1c3902962338479221a38a204dc0030096026c01b808b01d610ec68f8265035e3c6c05780a5059645a20d7d0b305563e4c39e903d036903ae01f934d24a1026e045809b087638d468f80ea813706bc04d41b588823cd20d7c2650651026e8868e348097000c025809b0187119c8f99372814b0994150862f015e0c6a04dc2a70c0207d49c3803f1eb210ec973809b0fe21fbc3e987351f2608d401792b517e210aa025d10d0006022c02582a70759012e02582a71c89012e1538f591abe01dc05282a1009501de0208f5880eb0054001807700ea06bc04582f101860bf4132803506c214fc94287ef0e6a119c99d85b70fee213c15f80630fe23e0c26a87dd0fa6407440a87f9007e0c9421d809b13ca16241b28507036a1264212872086cb304424c83e11cf10d8629f92850fde1cd4233933b0b6e1fdc42782bf00c61fc47c184d50fba205401f8e311b72302c21d809b042e27942c484990a0d0c966e2886103690bf665e8dd6818700fc0318c291bca374c21d8313085e49446de87f10fde0aac3e98f830e6a1f7414a81ed1cf213445f389e51cba157c2c085791b2212a421380c30cb50bc66bf82e1997a35ea0d7c00305fa0bc429f81af1c624a143f887ef102a407439a8f93055609941708c310abe06d410b41af85e2119c65e81af058a3c7a178c2fd006e0c9417883611e360a840578bf486c343e439a87ef06af07147ae432988ce06fa061c0c3091d0c962338f5b08760c1613281bf805e06fa17ec2fd058a119c65e8e1d08f238a217ece351c8e0bc6132843b15de08963f887d3013b08946184075802a01dc04e800300ea122c00a409d813a000c24583f5197a38dc7188f1d058b0a840eac0af04cd0276001848b1ee239147ac83131e5602bc1f38fc30fde113439a809c82e330f46ea4077800607540b8801500ee17542338c3d1f460ae66dc84791b8907560b885d5002a01dc0ea4171802a01dc0b8848b1ba905c600a807702e232f400141718916378a03bc00300ee05c4162853f0baa119c02093470fe2205415c847907ae48d426b8e688573119c2ea804105723d0c91a8e70857311d40458d2f069105c603b8fa30baa11d4045804102e106d636a85df07ad06be23c8f3880ef4a8403b41719a3e0d2203bc475011606d46938348802b000c00a8077035e0ae40b88dab05e2000c00a8077035e05c4001900b060a))) (q (ReplayFast.packedGroup 6 0x3d7455881b084e340d4001853f02924e2499442259c6a383c9ab872b0fe235ac71d4177802a03bc0328d7b182e306c09ec0a723c609ac8c540ef827a03bc0bb8225038e3c72112c08300ca089405a81c700ca3bcc064828105522812112c467038e0892137c1790e51089677980c926ae069e39485cf02f105de077813d00ca119c2ea8f8f02ee0cb466b8ed900524934394873519fe05ac0878ce30a86000c2e7825102f105de0778f8f0baa020c032846702ee000c04580b5044a4d5c01487310e52336c81e873519fe069c179824520b6094e02e9151020a03fc27f8240844b3bdc2a1822482ef03bc233813d0baa019408185511a1205dc9ab87290e6a33fc0b585cf02f200ec12842078b16361a0fcc1f9159e1d320bbc5510206342423385d500ca32cc2e7938924ca1ca439a817919fe05ac12840ef827a019400a82070aa2040c0328c1b1b72305c6d5803f00c617541418f37271205dc128816b030e060c67f80ef1b1a1cdc8c581bd017200340f1824106a21a841c78a97099d094679b847309be173c2a881032176498c30b910f055209d4123c0190026016a0bbcc171e6e4e242a88103183600fc031817702d6061c0c18cff01de363439b918b037a02e400681e304820d44350838f099e1a0c2ad4241a5a244bc8ad41779e6e11cc26f85510206066c60d8db9182e305460c8dab24c6443c08e92731b1a0aa45338b4316be037c0bb8249048e479a0bcc473007e1cd43ee808919fe0aac0b58623224244aa09ec13d02f23c6c77885cf26ae1ca439a8cff02d6119c01f808905561f7414080291a36347c1208f590c5611cc31286230df2161c2c78591087248a467184a90a76073a120d3570e521cd467f816b08ce00fc04482ab0fba00a468d80650baa336c231853b08e63ad415d8f5d09ce14ac5588103039e2dcc26342398a86338a112c02719c504f609e817908ce4d44087413d82f204f401f806308ce08e49ab80290502089439487350fba022467f82ab02d63d842e1862b08e6188c2c384390952075c74184eb0a6214ec671423982f2119c9a88ef6827b119c1448a1b000601942ea8463020604f49ab80290e52336c11bc53b08e6173c1af81cd09ce14ac2638ac9099904f61ae8ef71cbe14f4366847f21ce04f2112c281005214f467141d789ae2e3c05c83910ba505e60328db900ca374c0bc81d7002907ee833931b221e04720ebc025007e01942338dd90a7a11fc3f787350fba022467f82ab02d637542e1862b020611cc2a78eb50c46161c2c784390952073e29884cd0d3e094a0bcc1790029073601f87350fba02241b58cfe82f3173c2ea803f00ca119c0bc853d08fe1fc43f787350fba022467f82ab02d6118c6d58283020611cc2a78eb504660d7c24881bf8a56131a0bcc0651bb1046e187810e81470a24621406580ca117c0518a8900ce046c032806702ba005208dc015014644c403240a380ca019c89380150146117c8048b17022307b414d803304ca088c84f85810682295c1a782dd1cba1efc85640cb89224aca051c1f700c901de03b8e4480f307b47e6875502360e74011804905b901960bc806700ca10ec025807905ce01e4032843b00ce012c056918b1eba3bc42ea8f3526323a8418a407980ce012c891806700ca012c065807900ce0194025843b022202b401985d51416462c71493190145044691b8e0e80f3019c032804b00f2032e0568033087642dc0568dcb1de603240e6918a80f300fc0338065009610ec2338033015a01e45438017021e1b3429e847f0fe21fbc40a8735010e05ac8518e6902724a2a03cc0650876032c0338065009602b48c59319087601e408840cb818a032a088d18b048a040c7a4803f00c6119c57a918d055606fc26b8111072209ec83585b50f4e14dc37b8f38822304e48b581110eba1d6c0b5903d0fea0bcc167847e837f175472f8e7101471b5418a4079815a462c1358a87008e040c8cb803302ae35b48518079046e111c225844d030209c40938a17047209b434886291a5d01960fd81d7037e0194033804b0146055c0e791ab1c6a39146758ba31c8d073e03280670096028c0fd81d7037e362c0e78e3483f7075c0df806500ce384c051804a83af075c03280670096055c9bf41d7837e0194033804b0146055c0eb80331b1602b40fd8e3722da1f543f9810304824daa0fdc06500ce012c05181fb00ca019c0258157015a362c05189f51c521b5486041fb849638720ebc06500ce012c05181bf08ce4ddc70741bf80ce012c233847d0fde1cd467f816b00ca00cc05690a3013b005c5434065860e019422f8a8903ae0274183846704ca06fc73441d783f6075c032845f151209420fdc1fb013a019422f8307053607dc112838d15de1fc43e982af1c3909460cd82f0844b09bc71241fb83ae066c04e806508be019c5f387350fde00549cb8a89021d075e0fd8002813b0c1c233847d0fe21f4c04e81d7055e39c20ebc065060e117c58b81d708ce11f43fb903d03f6000c22082ab060e08946f9803f05ee0942112c1d708ce11f43fb903d03f6000c6868245044902760fd846708fa1fc43f78735060e1f4c045800317ce027418292a108ea33f41a443059c520abe0178bb6813b119c0eb847d0fde1cd40fd800317ce1fc4032901d0fee40f418387d308be34342208245162e) (q (ReplayFast.packedGroup 6 0x10ec16740e7813210bc3f787dd0e6a1fdc81e843b00620c9c2b2824701ce086c0fe809900ae005421787f7207a119c21d80310bc2019412480a7055e0942124c4670876178403282be843707f404c842f0fe21f4c21d805700ca007a0fec099064e157c21787ef048e10ec9298057002a01940fe827d04fe086c22e81011b99086e3ee8735087601946f4819719fe27940b584a9225507f604c842f0fde1f7439a87f7207a10ec01883270aca091c0fe80e780c600fc7c98cff0a4a27940b682ad05621a2c2c680e710721eac12482f3080e0ff412a41fd8132015c00a843b08ce00c42f0849103fa086a123c0990876494c018805700ca0c4c193855f032e091c13e827f041a0054233843b0bc2019413882bf059f029c8c58a1104d6096c1a18ff90c824c4c8e2906e857f126c6bf4271892210ec03281fd1af1091e032809900ae10ec9298313032e0054123846710d61fdc81e843b00621784189806504a209c405382afa31628c44ff82450b4e17bc1798a330e1628d2138d2471afd094624d8de6848f026402b801508ce10ec01885e1092207f4189821b88ce10ec01885e110d60c9c10d87f7207a01946bc840305e6091410484910aa2040c8c584cf247a29140e48bc08437124421d80651b0a07f605385510206462c6b48a30832f01046c0405780ae02640cb8c6903fa0a14123821b0006408c773424788ce10ec01580a303f1086e2338099087600ac0518057032e31a40308aab25ba10bc2f087f10fee1f4c408821b0cda0094128824709fa13cc82a85550ade209c40f85c110ca1aac388871506ee1a72123cf03197e091a128c103092214ec27c92c71e06091e09e8e12843745b478241fd989e02620cbc0570132065c0fe845d189e4b7413e82850abe040477541fd88ce10ec01580a3068e07e621d8467085e1fbc39a87dd1f26149415681fc832f119c04c843b00562a6a02bc467013210ec0158c43050221ac3fb88110bc24b745558313014601841a38113032e015c0d5c1410005015e33680990876119c02b849309f213f427990550b7a1a2434387111991015e300903500ad065e1898467087600ac0518c4305020d1c14283631c1902ce09580e2813302cc04c8f1f032e01946dc8f1b24ea1cac3f88382832f019476c8f1f032e000c1d880651b7200a4035872b0fe20e2a0cbc06507623c7c0328db91db240d470e803f09de00a40308cd519a2335c196846700d61cc4394872d0a6e1f0439a874501120aac66681771e3a117401082170672065c38e80d903c6124413d8dcf07220c920cbc0b7017249cc7344177a53a43b464c86a70ac6159c128821b110902ce0bb819726ae1cac3f881f9250a14ec394873521f2026416780b3004a06ac00181c51ec201d471d41ab804a4d5c39887c1207a0a0408182711a1240d40108e3b1c522ffc201814d06720aac17983c7048a0e44123827a816705dc0cb81f9059e13bc9ab872b0fe24a1414084670e521cd487c8731109e40f429b8061013217542db929d21da326415f86a70abe158c2b381ab055e000c698825101650b3e9ab872b0fe24a1414084670e521cd487c82cf00062ac450d8f5c859f0ca451182afa06a38ea138d0351c6d02ce14093570e6214dc87685670ac63264353872b0fe24a143968745207a00a40a0821b01650946242920e83f302640bb819704a24d5c39587f108ce11fc0fc80030a863d8a0fcd3570e5a1d1439487350e6240f41408103206a38e401f808919fe0ab40fc82f304e23d8a0fccd291a5a01841228249023a49cc7408135017207e2138c4031e71094604c846702ee065c9ab872b0fe208967ad8d6b1ec506ae319870d0dfe0bcc89a8604832f05dc04c8ef500ca06ac77981971de2089477a8cb30e521cd487c80751c1d08961d88850832f119c93a930f0e52000c39a90f9032d06ae77a806508ce02040cb81ab0005065e81a8e0e810316dc144806108ce00fc87c82b5203e1cdc39e901313e61cac80e8f83207a11fc0368c990d5a0bbc9af86ff0cce02020bbc099002a05dc0cb80651836305c2a88103044a029c8c5818b84d6096c81b818b03be409c20a422580ca375c6bd90f9056a1cf481e8dd917fe37120e5c5b700ca119c6bd900b21f20ad439e8735202640f43f782ef08fe1c1c6ec41b189c2146a0cbc015013201946eb8dd3206a01946bd90f90e6a1fbc1e1418985a606240c5417780ca36aa077c5d5004a072a04cc17701de119c0d88099065a3b6470e81cb1e3a493439587f1032e000c0fdd3af021d065e04c8e1d065a335c09e409980ca119c0fd91e1000608949ab82810e621ca4395903d1f1a1fc423f853b0a8634dc04c8d37008a022c16b932d2192433c1178e8302d6065c08286a11a7228dc26783910026128c2c142258116072c77981aba71206ac66d41fb88ce383c01481fb000608942a18e3a844b336c0e38e3683f7383c9ab87290502019471d81c71c6e3e340fd816b030637cc8d9844303a638a20fdcc4d1896040c26f8f3703f6040c6268c4b1e6e11cc2a884df24c6443c08e9273231642ec37a825106be0aa456085190476072471487bf172507ee0958135030607ea0d8c17703623c6c19680ef1c3a335c09e80030292119c76c80290ed106c6077817700ca119c1129035000609c4778935705021cc4397903d0ede) (ReplayFast.packedGroup 6 0x1940618fa30096152c2ea8015006a0994022805b1f2204140cd86331bb2150c2048be10c2a2ad495541718baa30f2010c0c30096039c0cd808b002a01940b88bf91b0235ec22e8021087645fc131819882e3152c26f817108ea082a061c04b01ce066c045801500ca137c06181970876152c87f8265006a306c04180b5036b45a48a892bf1075065e06184730369030e073819b0116005403280c3087635ec60d8ca88187005487f80c2827f01940738beb0a863612061c4670186019409f818708fa1fdc81e804b09be039c0cd808b002a065c5fc80b51af210046868245006a152c8b4883b07d228820cbc13f01ce066c045801500ca010442c8c1b1b8a4bec0268245006a01146038196818704fc03280c2836b012c26f854b00f5065e60183851bb104fe00a804b08ba01942bf919f01ce066c20c8263237a02d43158a268097039c0cd804a81d743fc00a40e781ce005487f80ea81cf000c07380eb027e07f400180e700ca04fc0758551182e306c00a803502064534132811d08e6137c79b9273253e363435080b9099e1294251858b0b9a1bd4068907f0a2605ac35f8cff07221cdc3ab837d0219061e1918d76827f04fc2ea80e701d6000c00a8065036a35ec21787ef0fba10ec128413f80ca005400180eb030e040c2bf82650c563c449ba8c7e81cf04fc075801500ca039c6de8dd304ca379c21787f10fde40743dd87351f260aac2e7848b0f2a2ddc6f183911b9209f436783c90bce0ccc2af92c481cf04fc03281970396039c6dc41cb8baa01940758003002a119c1328103039610ec6ec8d6b0fe21fbc80e87bb0e6a3e4c15587950722371463893590792157c1998c7e8397019400a80eb0b9e00fc300846724a211f415582ad0fe21fbc5bb87d30e6a1f7413e8cff13ca14940e58cf520da08ca0e5d16d1bb1065e09f803f01d6005403281971b7e36e42bf862b04ca10ec2d6824b021d065e03282491baa03ac300801503ea091a0c3c1971ba904fe0758003002a01940c381cb027e35ea125c5870599072e0758003002a01948de81b58082305c60d818e830f30a4612818f1afd03ae0019123049203ac001818700ca119c6eb843b008210bc6c187ef007e1f74125418780ca03ac0c3843b1bad061e03280eb1bca119c23e87f10fa645b46eb40eb81660924001801500ca061c0da80eb1aee36e401f843b085e49443f782ab0e6a1f7467f89e502d612a42a690330a6648ec82840eb81d60194130843b03950986032846708fa1fbc39a87dd21f235ec128c01508ce040c8aa8039049710d425492b3092203ba075c06501d506d60c38065036a10ec1258db9039731c40e5424b80ca119c6f18dbf1b0243e439a87ef1ad637aa0dac065030e092c1288dbd036a35da128caef0fde1cd43f887d300ca43e46bf916d1af5092e0328d81007e36fc17b8d808493122c00a423980224ba210dc5c519dd061e85c801482ef05fc8af416d8f9a3d7a07ecb9107b903c65cc8cfe80af02e409b80d8803f03f40c380f0802b007c02b91230029015e00f87cd00ae05dc0b64215803a47020bbd03908ce1cac3f893af1ded052642b862280af007c0a4805702ed0716134932f06320f9451b417782ee00a4233912313aa000a0bbc02900ca448c0bb8f59038a231c03441c58052448c00191fb1cfa347c16f850b0e521cac39a87f107aa0d5c7ad4177a246000c233924d0e561fc41d3414980ae007c0b68fa3029205dc16f850b189a38e40d0c2690c620a6416391c11f3a0c6400c801307ca15d20a4c0291f4638d40a480e31c7505de16f83dd043649320b6c01f0167448c001405780ae007c0b6828b04fa022c001802902ee47ec0598cfd1ce209a4163911720960064009839d0ae902ce014828b051e09f46e5863108ba09a4997854b004217e479c8255016646d20bbcfa31c5105b6014806b0e521cd402b8003003e05b40bb8f930556071c0d041b3823a4eda0d0c63108ba00a4035872b0fe21cbc3b787310ef6152c07281a10a86071479c8147080a0d140d9833901e62f0c5328b8a8343095414c891923820ce42af81e3042905de0b680570006007c014806b0e561fc47d18e3b038a071c71c416d80ae022c001801f049200a403587290e6a33fc0b58f93055600fc0b6862f0e521f74233826920b6137c2a5847304c105b6014806b0e521cd467f8061007e05b439587f10e5a1d143988537047213bc7b08f631a6a4a140d081768493015c001801f005201ac10dc72b0fe2119c9d7821a84873e8c0e28e3a84373e8c71d409981e601d619c814d01ad015e891801f80ca026400f8057002a01d410d8dbd01cf10ec073421b80ca35dc0328da70876119c21786370fde12443ee89e5095203be2a88c2c80eb026400f805700ca10ec03a921481cf043c29e824280eb01946d380e701de0cb403a40e780ca092c6df4057803e026410b814d1555007e04c805701ce007c0328015043636cc12480651812301409e42499aea1754123c02f03f1086e0328313206a35d200fc0e700ae026403280411aea10ec032842f062636cc3f887d3002a007c0fec43b085e1fbc3ee89e509521cd467f816b2255039e04c832701ce083413e821b03fa10bc3f787dd0e6a119c21d80310bc215942af824700ae00540328249057e3e4c67f852513ca0ab46b3858c8493))))) (q (q (q (ReplayFast.packedGroup 6 0x942458dad0106367405a81451bc202ac0b483390da20dd2012c003004a376c71e80cd235e08d2012c0e30006009401982fd08c218ac2e1823518a2315423980d10576139c07e4025800600940718d7d184230746d68d8f14ea04f40018dd1093602e40168dbb1b3a378420485410a021d7c40d881702d640f43a287d5198203648ba82ab0412083417440fda0060caa073c0031ddd038e001932d05c635f2066c0a10231009600182a71afa000c1538c1d184218ac0228265031e00d46e880250936051406681611e22016c040841909822c0a066c003054e00d4132804d008a3074610819305b628da061cd9d160a363a059c33307a1028e359852b06e645cc26440818156098c60f8ea480ef38045458df480cb11841c640259b3a4a8475d402185220a2410b40158afe2462001c0030166030c03b802120721ca439a8f9308ce009439587f1275e050401f802723f205cc0cd8003278200540328295055605ac051808102be139473c855f0b02485c066862f1ec5033652b82df0a16097401a83191fce087c00e8019038a04a2061c4670042009481c872b0fe24ebc03b87290e6a3e4c0a0803f004e47e40b9819b000600540328169052a028e12e808105be07d4552824d0efa1e143c4886d0146157c2ff930526ea2b0a051caa5045a0b7c90b82bc81030a4412a40778006008401293c11f4638a4013814d00d202cc39587f100063e8c01080252782005412182e0809303342c940038042000c666804900ee000c0128021002a0a240d58265029e04d40a688510e521cd467f816b1e6a040c08e911e80ef01240018021002a01dc85c814d1c5101de00181ab0041012600180250042119c21d802b01463332001c025002a00d4010806103ea0194233826500ee00fc9758049065a335466b802700d247e439887290e5a05ac29b87351f26020478d80030206047488f8e6901721c64118808b1e3e4a7426c84db042e0a448768c990aae199c0f4408b8aa2453485d86f5040d000e0b58cd7065a020c00180b51e7a3ba48b480e71cd10206010802708ce046a024c02500ee0084975803f002a09942ea803500ca119c040828900da1cc4394872b0a6e1cd43f88cff08fe030c04580e3020645540248f630c66074479c93750d9e44b496240e3802a4534012846700420a24036872b0fe211fc29d87290206038a075c6cf2125038e684873519fe05ac85d86f50b9e05e401d8206811714ec0b580830006022c05a8f3d275e3ba40718d2f1d02039c8b440e39a6e4e2c8b440c3804a119c010828900da1cac3f8807701024bac1128077004a0084040828900da1ca439a84670e561fc423f80650baa118c0618003020608da065cf810399030e01092eb007e119c79e853f1cfa0d747ad4077802a0084233807701860be485c8027000601a439587f103f5030e03b843b002a009401080c321720a2403687310f8240f471d8e290d9e100c0e983cd05de16d41c882ab20a1030e012846700420a24036872b0fe201dc21d801500064ebc71d8027051201b439587f108fe1cb43a28731207a14dc1328035008a410c06190ed0abe39dc09f40c3851201b439587f1006a0114132805b275e03fc0828f63275e34dc026808b018501de46b8020804b008412480251f462e4400a825d05be03f403b80c9004e01a439487351f260aac14a81c106310096012824900ee0082012c249004a005401080cb1e3a009c03487290e6a43e471b90b90006038c7b040cb9556008203dc60f0c320aea03bc14d1b950096012824900ee05b4010407781d6009600a803500420194233826500ee01ec1248f1d01923d7c0658e371b9631c401281a710a1009671b8d27004a000c05a814722a23ba48b48c651cfe4afc073c4e52421032e693801504ca009401a818f009a011402d80ff020a030e90f822e80f700541328015006a00840f6821c80ef0084032846700ee092478e8f59029e31c4036872b0fe235ac7b04077849201ec010802b002a07d40fc8249004210ec8d8807680f7008421d8fde80970a144ec40218196039c00a806508ce01ec0b8825d018610ec01087350fde4ebc6ec40218096039c010807b019601940b8801504ba030c21d854b1836066c0458f9319fe0aac0b58e79229216049d490d281870b7c0738021007e018c061804b09de00540fa846715de351492887ef0e6a1f745f3933b13ca149424386030956202440287810fca09343588b7b24762dba0b8c0e7004201ec065801500ca09940b8843b1b720ef46e2417181ce066c010808300ca02d401f80cb002a07d42338aef05ee27dc3f78db9049a1cd43ee92b30efa33fc5ae89e480f70054025806502e221cc03d8dd482e3030c00a8065091606ba065c0650186375c065804b00f7008401f843b0a96137c00a925100f60aac9b740cb818601946e0804b01ce008401f843b0a96137c00a8467085e494403d80cb0fe20aac22384532282146c82887bb16ee04ac3608dcd072209f420083cc827f07b401140218042012c032854b02e235ec0c3801504be0b7c03280c31b0610ec57787f710222fcc5fb80e703ea119c01792b3027e436c24f84970ac236142a18a2d16f20c04186824d175e2e7c3be8fb30bba1c9c3758710830f039c0cd8065016a030c21d85d516e905c601085d500ca05c47d1818701ce) (ReplayFast.packedGroup 6 0x14dc81e87c110224f542f185e705e60bbc1e885bb041208b4158836d049e1df43c18785202e208c43686f30a8e466c38b424380fe02ac3678403047207662a781030306056407a81d8847310740cb8a3b02cf0cbc59841618936053c104907a82af0c0c1e0409d899e131c35084af03824b448978367221e004c8ac407f8006059c056807f02ce3d5c8938f691eda02ac8f78151013a3a2c26b81610ad24ab477f409d82ae060c04e9066846f126c630917482cf043c6f08da902cd08ce00d8f6f1c860ad4114416782ce006c81a8e431ede3d5c938823195fa1ca20f2c1e51ea9059e0878de102ce40d47b68f6f1c860a240bd8f56845f0ad414287370e7a407481e927d077e0bba0fcce891bea05ec73d4191a2de1ca439a802700c23904744803f03f1059e2e78167206a043c7b68f691bc2390c144846f04de0642115c10f1eda37847218e8b05120184013916f007e1ca439a81f9a30e075a0b3c5cf09de11cc2a790350456059c9418de11c8629a4254846f22de00fc39487350fba07e2115c473206a009411282ab1bc2390c5349188804b153c08184eb0306048c0128fff214e0472114cf571bc2055472142258b9e4b5c829421d815a01fa0f3c28102f5079678c90f91c65076e0018f2481ef056488f81db2082047207ac1030aa2056488f83fb1ffe35bc08e4077817204b42b48339213a4eac1e381e503ce03dc07a8395072601da10dc2a906763eea0ddc5b70375083681f8f548417053c6b8849b0bad081e1a882dc83fb0ce477c41fb90f229320fccf9323a610e20f4c283051236b20f0c48d1909077e06c91010a09074e2e48299150224620c5c0a70aa2462c081818a80ef1c6c0188339017201dc06c40a387f60e440a680a2817b0ce40a68def0e5a1d143948f8d0e6a1cc43bd80310172034c06c80bd0846001410181e50ea10746223927a82ef2adc0bb8a9080870a1402140eb850e03aa0e5c5412785071e22e82d881630d7405841af8cb206ba072c45d01c907162bd821a83831a5442541b7805e2a2a0d7c64d14d506ae14283ee834f018c32b41a18aa2040c2c584ce8333040c2a7822903bd065e7c480aa832b2c3458586fd161106467ab92d51bc1063e11c8128831b076457481e0830f00ac62341819432287c1d483bb141905f66f08f691ae23d5a0bbc1a3147905c62008c7c82db45d440c8cca82c3126c40e41198672053408c413f85160a0410b412788060eaa08dc49b0672046655380d8822b126c018900700de1ca408a872c80ff118414f811902ae01fa08cc461045504563a288848037006c16f850b0c5a0b1c15281a0820311741a286830db6148a07ec14306f1033601580cc81bf009c37840d588ba17d43f6851a819b45f48ee40c3a6ea2ed2051c3390879006e0e3801a8087054c9924025831a20ea00dc003004a02ac0a6801b0006009479180a31c7a122c77c802705024774155806100ce4d5c39687290e6a033467f816b1a7618ac0618042819b00fc31585c300063a1405c871d03c611cc13d8f81239d028e001801b1a7e34ec16b80450a8a11dc31585c30c46473c04f85910a52486c2969229272501de24b849f0f1901360228265006a013451b401b800601dc78c80030036009403b92750e521cd47c9814f05561cc43e08027007e01842e18fcd1dde0a040eb8e7b0156000c2758191019a3d5a03bc01b004a49d439487351f260d6c155802b08de00fc0a791f902d635c42af80670c5601dc06a81030c56170c2398f130a9e473c07e8119014617d206ac083016a05844f440778036009493a87290e6a3e4c1ad802b08de00fc0a791f902d6030c03b40cd87224c92061c62b1e26033203bc01b004a053c04180670c56010e05a816913d1006e001801b1e32000c00d8e1f19be0cb401292750e5e3ee439687450e523e34013849b027a3a94545932d1cd5006e01292750e523e34001801b1c664cb469e8e7a8037009493a872f1f721cb43a287290006044c6b8848b00360a040808077206a126c7c68027029e01846298df509ae02e442d850122d6221406c80d501be0f7c02183370e4501de080849b24ea1cbc7dc872d0e8a1ca47c68027000601dc0618c8f151631b203bc49b00ed030e31585c308ee4aa46b8855f0fd20b5c61786f90c4606540614101829e126c93a872f1f72000c08a810102ee3154066411586623142080d32d1c02390c31a80aa819b0da42a7818301f9030e2c887e70229006e24d92750e5e3ee439687450e523e3401385d51c22006c65d813d1d2e2a2c9968e60804b000c0128ddb0006118469d862b0b860cac2bb857d04ed009601280c300660bf400182e3255e00fc23780cd1cf62c1475d40cd88c2170c23982bb09a20a7c24d862b249e0404360855f1039030e012803f08de18ac2e180031842307406680c31b1e29d426b80b901e205ac081854f01fa046427384e9200617d437091730c8a361a08cc473057503f6239862b0896497441d853124c61bd4256910f200616b42d985910fcd033600180251b76122c6d680cd06d2000c6e88c1d007e11bc31585c3088e112c08180ab01fa1cdc3ef8f9319fe0aac0b58623239e161c2c784390952153c0e740fd84fe0ce40a8802f0936307461087430f76036405b80e307224c946f040e38252049c0be81b70302443c8c540cd8006)) (q (ReplayFast.packedGroup 6 0x37447778029002a006c06492650e521cd4398903d00c238cc59d85cf1f2600fc67f82ab02d603dc73d80b90e32078c8a3401f803e006c0038015224e0aa42a881030b9e00ec8c5826b0b4e34247a4811f031a133c27f91472386145403d401f8006001c893801b05522e7400a80690182173c01d8551014e3cdc23984df20ba004c00f805118ce09d41208e270c261a842d740c18b9e006c6ee8e3f1d0e018401592d50172055401f872d22361c72053c007224e006c5ce82a90156005401d8f37069a037c2488515094a144c1a280a71b1e36b409b930c814f04d47978ac50d9e3bfa034c007004b056401240078006001a021c6330029001e02180ad006642dc00a80430c66005401d80ad23161674543804704d6040c01985cf08e6153c68486d725a2001a021c0c100863744053802700d2005468b803b027a18ca053c0431ba2029c00d848b1dde4d5c394873503c9029e0218e331ba2005406084630c663d4c7a882890206029c77780ab0806054c952806d05561cc43ca87c101f1029e7a885cf08de0a2401d93570e621ca429b8735174233fc2af816b08e6153c15d81cd0c2214ac26581ce808740d40214069814e040c8c58f49048a096c1358189014e02ac0cb8403050a01bc398903d05d60aac389819d030a05fc8a1404380d2122c03480431afa0054060863308de377423185cf0156100c14392a505561e541c8854f06ba065c7c080eb039a1ee2034c043018235f46ed80690036377c15a90f90e7a40f409d80aa80d336b46ee81e90ad22e8442087d522e9010e021848b0086006c03481751c7901a6021801b019a0a047088efd046201a2066c0c1019a384409392d4819b0304021817b01c5010e0158015018218cc06680431eca38f4144926502aa173c39882ab0f8241441c880ab029a03aa021c0cd002a0304319810322aa00e406e814f1c7e49c423787310e521f0439a85cf011202ac15591910085037601582890d9a0372066c0150c66118c01580cd02c23d9471e8ef924ca15a423785cf0e522b1c248810308e6153c15d81bf039905860668015018218cc231802b00c2058477d8e3f26ae00fc0aa87290556173c1ae81d71d0d058606686cd0056037696a904d0e5e110c7dc820a819b07a41408efa81833d5c81a8de10182006c0158f691c863dbc15a847109163bfc68993570e521cb439a874502fa058404440c1802a030431940c59c2205ec77e40c1a3c2118c7b4835d0b9e08aa00ac0030182005478c80c5206a45f470f803f08de0d2c6dd80890e6e1cac6d49270817b02f473540c18006005478c8edb033236ec0608f23018a3b6c09f90351c3e172426f854d01aa1b6c10b819b068a076419c8e6b017a2f22060d0351c3e031400d8f2700eb053c93887290e6a3e4c15b872d0e8a1cc43bd8031007e018c0cd8217027e35c424d8885023601d406e875080d3009c9ab8069029e3be200ac0030029028e14290f105dd01fe2488dce802b01fc06280c10156100c26f854d224e40d400a8d7d1c660a1496a87310b9240f43e080d505de1b041558fcd1c220534858401580fe031406080ab0806449c05180cd056a43e439e903d05de09f400a40cd80363d546ef82850199028e03f80c5018202ac201912701460ad409d8afd0f2104ee2018bff05de0a146d640a38156137c2a6912700363d5477e8ddf00560a046f7803f08de17243988a7b01aa1f040b586c101463a2409d90b08183000c060848b018906e60159198818303040ccc21d01890306062807f206a006c06081919b5a35f46ef90f9056a1cf481e8bff0155030603f90350182384471e9357024f1cc43e0814f024e02aa060c0c500fe006c06081759ea23be40f38f6681830304071416784624d5a071c0610a9e040c684903500363d5477e8d4b05024d5c01f814f0b921cc408a81910f8202dc27580e3015603e61c8804281df15a411b40df8aa2040c07784cf095e1a840e040c58006037c07c8f25255a059c0628eda82cf02ac8938f23015a3c64956918b1db6091417d8339189245d207acbdb22e9037e03f80f902ce3c9478c8dbb004202ac06f87290e6a1cc43bd8c3d020603d402e8d49048a3b6c17d8f2881eb387c03f8f251b7602ac0908f2719fe3e4c0b582ab01ea05d20b3cf251e3236ec01080ab01be1cbc7dc81211e4e05343678f2308c6126c282847309a20d7a07cc0f9224e059c7b2807f01561b44893841d015a28ea0b3c0f9015a01fc89380ab083a350207cc0f902ce0c7471f416781f2059c1b78d7c82cf01fc05586cf050e100c07c816703b204d40bc8e33014e0114090820c82f330f4015806f0e6214dc3e085e707a2157c2b48333220638420b3c07f01561b3c20e8ba50552065c367810302ce352207cc0f91bba3d4c23780ab03320a14947817b0e523dac1ae85cf02f2118a0cccddd01560a140aa817b05563dac0bac473044903e603f854f00c6040c05580bf08060a1c36782390412307461081d91b1e04dc07c805d02ea06640dc8387204a28ec20a81dd1e6e377c15a9179168a042c5d54199973606641544175960e0e1c0c640f9826e13bc2a7816701f2072428b8a8317b2133c0679375178903e609b819b160e292c58d81bd1fea151c54f8aed104205d419a80f8841301fc0558403050e1b3c11c84ef0336090c09a806d0e62) (q (ReplayFast.packedGroup 6 0x427a103c0b9025a4bb2023c08317be081c106814501561b5405890b305a20b5491485cf20ca00cc1328575057a352484f8047047a0cf403986e504c62c2a13bc06309ae05bc222421b83ee0376000823308de00fc06e820308c62c1413b40dd800221fc003824101ba05ec141821b0155037601a824702ce03720f5c09d21fe0b04057803301bf0b7c285862f04d2017c06f916905960c7c1f586ef08e607ac22c8316858309040bd82030ad245d43eb8fb90936448c1198145057f49141174075a2ea1f5c7dc849b00ea49140c4409d85be142c04e42bda25e28da15dc20d050605f215bc17b01de080a158c0af04050abe0e080ab01de05e2156c6cf0daa07a2153d0ff02fd0a9627282ba850303440bc416582ca42a44f0412f825e068213dc18903ba4ae4117427786ba08c20c5c18b004e47ea138d1fb032909be96d80aa84d720642164261806a030e2e4829d0eaa3f340f684f507da030a113c121021d088e2b48d01051a413a03bc28d00ed046e0a8811a817b0a6405e4119851604620f8c403044506be32881ae822b07c48f440bf88c202fa030c0610229046e017811a8233009c08c404d85920132111c151075506de24d81b683fb089c11141c788e2018c2db87e31a01065e3db839a829b065c1da80aa81a7053401e8def2186034a098c299038d03ee0808ab280ab066c0b7813101f6326c02a4003800607f20cbc003032d0206001808084ab000c41f4251800636a2127c0031a9909360018f6a8497000c6a34249800634fa055c0030155091e0018c1c8487000c6ef42418006377211cc0031d9108de0018d4a8467000c6ce42318006363a117c0031bc108b60018d4e8457000c649422980063152112c0031df508760018f6c8433000c763421780063c9a106c0031e45082e0018cdc8413000c66c42078006337a101c0031bb507ee0018f6483f3000c69d41e980063da20f3c0031ea507960018f5083bb000c7ab41d980063aea0ebc0031c65073e0018d14839b000c68b41c980063d520e0c0031ecd06fe0018f6e837b000c75241b580063b2a0d4c0031d8906860018e7a8333000c6fa419580063a1a0c8c0031d1106360018e608317000c742418980063a2a0c3c0031cd506160018eda8307000c77f417f80063a5a0bec0031df105ee0018dac82f3000c77e4175800632ea0b6c0031ba1059e0018c2082c7000c7204161800638020a9c0031c2104f60018e3c8277000c6284135800635f2099c0031c7d049e0018e42823f000c70f411187220aac03d41038006000475240fb93e22cfa07cc14d01a501a6368806881ef05bc8fc40d3867200ac06b80d30846002c10140cd88be139406640e38e6630c203ac49b00e9037e320864b0b0a16aa06ec4df0a9609940da409d8c5e11cc26f854b20ba3ef40d485910b1e1bd437c858b24520272068c03305362f9408840cd82b61482065c0af08be3f0a064c25d006a39e414a9316816307b414d80b0818b4df428d40c3840e475a060c0b7227500e600b80392406419a05fc5c9215d02f68e0830105b1029e053839d24e600742a681832702056426f931b23820b0407d836708224b92053c18307f5022e2da914880f70a6410840798c62097c7889375186901d605c802f09ae04cc0b691750ab206943a3406988321074648405597062b2c0388a088087011410c81fb00a900a665782b5108e1e5c2204025956e01cc4fe4021832634ac1368c02803f47b401a807902c5001e0018dba800340d40038001002b000c78c4007800e02b401990b7000e02b4000810f255a0054893821706761074010801f1dba14f421d854f17d9007e19c801e80431b3c3688f2a803f10ec5e54015800e02b401990b70002001c9568edb224e3c8c79282fb093645d46308216800f000c00080070042007c22e8dbb042e005424585511db604fc0a68339030e124411d8b890bde373a00fc0011c3e001c000848b003e3b6a010c43b000236ec0038e1f042e066c2458edb027e007c0ec80bc803f0004791801b1e4e01d46dd4007800600046dd8001002a085c7928021000e3c8c0158e1f19be00ec03587310e5214dc39a810f0c6621d476d8cff0206010a003c02b02a61b5403790450e5e110c7d640018052000c0039127004a007c00a8e3300d23d546e8848b01920a24118926500da0004422822f015501a601280071c66005400f846f007e449c68b8dd10076040c0558027029a010c8fc4025803e01a4001801f002a122c3198025000e449c6be8025000e005400f91271bc202ac201848b1bba0a1c8a68265184200ec08185512316455495282ab0f2a01ec26781a10d6e03441cf86bb011614546c781bd026e065203dc5a101850096012801f00d3122c0204051850a0a246e5402580060092021c16b0115009600f8015091618cc00f848b0086009472180ab1c7e100c367814d02f1010e14280aa804b4b54398903d000e449c055802505562b441144025803e173c8288007091602fc96a87290a9a0094065401f803e00a600380150076040c2a88d090315007e0018007224e00a47778dd11c66007c0b38f548053007c0038029224e378489381908053001c00f804308ba00ac89380ab050a4b5406287310e5a053419c87c10e8a08cc0ec840303f20f4405c86c100fe036200fc003000e1544081801f224e) (ReplayFast.packedGroup 6 0x340798d4922aa02d46a882a304fa0904845822e801b099401a849b005e10b42af80d71cee01cc19981ef22a2088402491fd0169002e00b849b005e022c39b87d3085a157c68082410e8603ac11988150eea05142778063010600fc0a680f3001a036400580c7041e091402e80b50532026a063c017046609f404d800704fe02aa04dc6310bee1b04921822e801b00bc06382010019022e075808903ea005c0078243007e11c400b823309de2c1467f8f93046205ac15580ab02d20adc8338215048102260078017048643e4003408784d60e8a03dc2a1013501860308f4c80e7126c8ba80619e1e035a00cc4a32771005e0758019002e1cdc3958061024a0762030ca03002f006487c8019002e00e614280aa802f003c0758239039240e439487350282019c041801905be02d400b81c101da0644237803f19fe05ac01c817900c202dc1e240399f2205a401c4017801e03ac11c81c920721cb43a2822d046e019c041801905be02d4039816b02de0644272854b015601ec0bc80351f2209948b48017242101ee0fa83390676284450981a501f101ce00780eb024608e200cc00f01d6006411c90390e521cd467f800f0032085c04181c9007a09a405580eb047240e43978fb900f6070439487350e621f0429b814102d605bc0c884e51f260aac039817905160ce40aa80d280e7139413480ab028201e412682910116021c7a6855f037e457403983330722063a043c0ab049a0a4421185e50d9e06fa03dc49b01ea06fa00cc50b01d601ec0de8087011203ac01f80ab04a208ac238802700ce09a403c817f259e1ca439a91f91f26172414c816b055603dc13a81150031021e07580870155022607580ab010e03ac27d80b900ce057c01f80ab04a20764044817f05160ce403081a90532137c07d408981d609440dc81d8810f086409081b480f701ec044850b001e020c04390390e521cd4075802700ce0a642e48115232a05d48fd8f9319fe0634155816b04d203dc8e08019873a00640098a36810f09840c2407b80f640e439687450e521cd4044814101d6009c033808303ea021c05a91fb1f2633fc0c382ab02d613ac19d80ab027e03c419c8391142210f40d180f8810f01ec0fa90390e621f04044814101d6019c04180ab05160ce404380d302460a642e4811c8247318c81c411d82d6068c86e80f784f200745734087828203ac033808302be0a64559833f25e640641bf817680f702242388027002a03dc073826f0b920a6401391fb034200fc0a080eb00ce1cc4394877b0f821cd47c98087055605ac8e0807b09d600740f183910156048c145833902d242741e7845d229d03de8be91d081130224055814f03cd022601f847120721ca439a80890556009c0a091f902d61cb43a287310f82142c04180f709d605440ed803d04d202ac08e8225051603e419c815581e6068c0d983c6823b09a41258e79019245242af85790b0204748698d71035e07ea0a8d0390e6214dc0aa80ab02a2089a0aac5b722e1054605581210b6e060c73c855f1ab503de23880f700ce0654055812104f5053e09081dc81ef050401380f682930a2c055412f801e43e4126412d8c6204c2084c00f039103c6912819c81d7448c00040df83ce32bc0e440b3a13602cc84f40dd960a065204ec10919fd01ce0a38eb280a7106404089fc80a30a1c0408052801f006c0074025817204b40b780f0801f003c04181e7004a000400a81d900a205b405a80270512499409787290e6a0d740a4846280a3009400081d903ee07940a28015000207640f3807301550096012809d02da0144231802723f60d740d0405180a2027689181d880a3009c01f846f039e07340a0903923f21ca40b5847309be152c931883b04b218bc06e4025815e00cc16280de801f00940158067001e118c0288001013a01440008151020606a46748289029e126c39881551e5e1f04155817f0f2a02ac1c880eb03690546028802b23f6019c231835d0316061c236827a80a3019c231802b00a2448c04ec21906ba09c2028c06708c6448c02881a9029e126c79782a680a340e43978fb90282019c1ae818b04f6126c922400f804a0274033800110fe00ac007824b1a86076c10c846f007e09c40a084e523f205ac239854b24c620ec028808108321b5c4fe80350551003e033800110fe05440818c8f045633a4394873519fe05ac23984df0a96498c41d86d7221e003c02e90cf24510546033800110fe40e4394873502933e4c67f82ab06b605ac23984df0a964e04931883b221e45a402e9151001e456491440dd8e6a33fc0b5932f08e6137c2a5853501ba14c437a85cb0c3612b432d869f0b61037601f846f0e6a1f7467f8f9302d60aac0a4402583d6000406e821b004a07ec0ed8219028a054411280698572076c10c80ab080207ec034821c82a34dcc24d8737102a087407ac3a3015502c620086d5079900960008025016205fc0d480ef015502c601280010156050c05880ef030a01ce1438072816302ac0a1820d057601ce20080538156107420c82ad1921009600080250456040c64781a901560ebc36a81510b9e42cc83280b105aa0b44914829b04ca352484f8c3100e61a043728ac4808f157c07a402580020a6c85982ab05aa0b440238f930e7a40f405580b102860a1c20082e9004a09141aa80531a0e)))) (q (q (ReplayFast.packedGroup 6 0x1d0c3ba87bb005100fe006800f003a0b7c00082390286100414384df0a96117c0418a3f0a3a1b0424882810f863402017c01d077a003200ec055002a02ac017803f00aa003402f81850ad201442db801d037a472c087405f805e00fc02a800f0106034200ec45f02ba3d1400e902a80ab00fc8d6802f802e001c017805504be00fc2a5803503da0a540648ca3043d00be02a801702da00bc0068051092202ac42e842d0fb214dc11786cf23ed015600b817b001a005c0b68569224608cc05591cb045d014600780170486003c10b91ad007f00fc0058017040500fe01f800b041a02ac006800b00a205f414685d5002e0ac402f92f3000607a4156841d080a2f3c5c6830b178d0146150800b002e0ac4133403f8016083489181a8805301dc0bc40198832006200fd2e3019a007624886c1044500660a1833915be01c45c3400d801a005c00f8241002e003c1218019000e0074044873d207a08cc15a8050803b000400cc00b002e080c00c8233048e029c00b802902d6002c1018019046602ac19c803f01ca00b422e8167048e018c11880b900aa00740f181f30e3206bc32d87410db201fc02b40558b920a6408a855108ba04c413a80bd05864412014c0170016080c00c8233048e02ac016803f014e08c401481e3025900a60078017048611c403180b9026e1c7439c8759011a04440864019802e08bc00c823102de066c005820309be02ac20282550156002c00b820303ea020c0af810106722b7c0708a948033002c00b820302ce091c00c845d0c62074a00fc00d003e48cc0058029001e070410690f90052002c106800f03820ad48d781a90e7a40f4028d35b015500a601492988093106456f4029805202ac0ad9233001e01240c8818704fe1004045404981560ce401681f5008e00a40ad815d246605bc024841901022d22024c00f01060c2459381e30da5011e8ec93b1017d00a6055815d2466003c11c81bd04fe0204045401f801e0934006801f052e076c05582b50002086409782ed0e79007e00581fb003e06540198be4803f00cc00581fb08be01f461d800b03f6057410c816f001a02ac19c812b020e003c12681f5010602bc0ed82b508020ae402a8085061214ec11d8b40801b003400f800b03f6005c1208025801e020c06580d0803f003c00580170106007c101824702ce11742e4829d00520094023857f0bf900962a88fcd0eaa0fb40f6829d0caa07142bd80250d6a055c11f815906020bfc78b40298016005c00f8203001e3f340418029038a21cc0ab4029803e005c005820302ce091c023854b0051011e14e85c90db61b64933865b0b164ee2014c755053a11746468029073e057a01bc0010169007e01b800f01063f2c056801e806f00dc00780830196030a014c58b0362162c98880c4804b193c2e88c66801b005c0bd8225246600340bf800f002e05ec005817d007e05e40318185108a1cdc39c8757004a056c0c680b9040e0e4414f85c904f2039c0f1802f0e3900962a580ab02fe0614200814308be28fc20c8b070bde13da006c01702f6002c893817c8017002c075804703b2009402380490b6e00a427d80b90272135c006847100c600bc24d81a70f4a071c3a587d102fe036403d9174808f00a40a2800d004a11c405780490b6e09dc0d0826900ea157c2b4818d05420f4a014c00d008e0092006c00d01d602ac012847100a2076c0de85b7005209dc0c34029815603ac0288025005206f2028c051107a1cd487c802480a300946578048804b003c01280510321009600784d701d6009411c405180d2003c0758239001602ac0a580490baa13bc0398051042d01ce03993b9001e03ac11c800b0156052c02486d5045a08dc2ea84ef04ba30c484f855f06661a047f390d30392330c24d89eb0dca2f7458a81a3022e2d52039c00b001e03ac024823900e60ccc132909e80e707b414d803703fa157c24880ab02961b54162821708020a1c79983d080d3003c02484ef055e0422023c00b01d6012401485b70156076436a80ef02fe097c0234029809202ac014800b0a1602ac0348073002a03bc0c240738baa01cc134905a80d302ac36a85b7058a00541328047808e30c2024c00b00920a6c0ea800d03b604bc39b87d30016012413280e303cd0126006824b01d608646a1800b09de089402480ab029601cc03481da80e700cc14b80af04e50126006800f049a00fc075821908e20372006c0eb001613bc18880eb0016012403980ab010e05fc91981bd04fe0032043c00b009201cc9198087030a43e439b881501ce02ac24d809b8746060a043c00b2466012403980ab0296041c0758063005a0ce404d827f0412082c01f80c7002a126c08783a30da20274043881b102605cc2b5856503fe1f04408871903960f2c05d86af032d031e91980808137002c91980eb001b02040558339001648cc075829f0116005424d800c81170ad49524073801603ac00784ef0106007a024c00b001e03ac2778083003e0124084401fa466007a024c00f01d6002c11c9233042e02ac200817904fe0a7c24d8339001b10645c38a97172d002e00b816d01d6003439b8089002e002c0bd8017093608cc0a280490fae3ee473c857f057e0902024c02f09362174216400d802e002c0bd802f093603ac1198145001e090c041901d0e861f4c216855f04ca) (q (ReplayFast.packedGroup 6 0x9b409481810022010a007c0010a2e139417a8095022e08440ce8013001d00660408048802b0784011400b802e039c00a816d26f2002a00ac01701ce122c0ec800b1f46005400b80e700320724000849103ce4594398872d0a6e40f43a280ab004e05040058fa3002a00d4022840103da00a406080228033002c022801701ce00640e6804c8033151400540178016005c7d18014802f02ac13f81d90802000424881cd039e002c01681430672011400b80f3003205b403787310e5a1dec3e08745078e046402b80d9072209140d080b700ba016c009801b03ca139425184a50252023c159401b801613bc0b493b4803348fc005401781560ce40a1802d01ae1d243738745207a1cbc3b6800b04fe100403781ad02da05ac050802f0e25002e00581d68003005c0028019003630f40b68fa3000207640a080ab000a0064617816b05ae005c00d8c3d02da3e8c00a81e7051200040ec806d0e5e1dbc39887c1080205c4829853b072202c41e681e50d820ecc28f4019802e00640028fa30002007c0b440258da208ba00fc01f002e0094002401f8156001400e8c3d03ce053c0e4401d86c6001200cc017003a00147d18001046605b400c80ab02861004015800309362c0c00f817b06720164571401f800a005c00e801f02d900ae0028017003a0096149816c803b00940fa801901560a1400e802b000a0944037872d0faa1d1439887c10ef630f4089803700060ce40f8811b093645d406c8ae30ad6159405d93b1247a2c5458986c90d0e300412b4037800a0a4c00e402f85564d6a012c01901560a1400e802b000a3e8c000825100de1cbc7dc872d0e8a1ca47c68c3d002e00940bf83630006126c0db8abb00420632012c005003a007e2458c3c803b00640558285000a3e8c000825103b20724200802700de1cc429b903d003e039c01a8025000600741998029850a028c17982ab048a3f3486b937103cd009624580de803f094400c80ab050a009c03787310f820ce400e800303e2077200ec0ab003200147d1800103b210041428251004e01bc39887c107a21b049e74019800a3e8c00a8c3d06c6000c00c848b030900660028fa3002a126c00b8001187a0d8c0b48007020602ac0a3813f00522aec394872d0e5e00847c687451f7206dc0c34017800a005c4078c3c802f00140e6804500660d4c376400f80860602002c00b024e002c00b81330032001409a80ab0016003c0008161003a054c00f91ca803b002c007800102c2050c367811f050e1024618855f0bce02cc42140198016005c099800f000205841328153003e049c8e580aa800b002c0eb800b001e019c01b80170266047c144822902764b5439885370ef600640a985692496371c0b18253048a096c109800503c613fc91480cf13a2168c4e940198016003c08f800102c2005c099828925aa1cb43a287310a6e019c01b8229027600d40f682651a9245a4079810501fe0504030801921da058c2e792d119064144055839d0802057c4f0401983da157c21190d7015603a40e14017801602ac007811f002e04d41428001006e058420081d725aa1cb43a28019053a054c20c80a5144e06ac2f68245144a017421180988033002c055811f050a014a00bc00b006642dc007811f0002058405584010036030c0a9804704fe0062007c00b003a04d40eb803d002e04cc318802502a600ac007802f0abe108c09380ab0016050400d822902760a2c9678339080a1cc4396872f0f821d147dc83d100ae0e8c3608199027a07442728204805f002c00b8133004a054c00e813503ae00ac0078141005e01bc7db90070e62124409e87c108ba049c6e786c1228a02aa017c00b004a054c00e8149026900a60a392ce804b002c00b80790265005e005802502a600a442e80168053002c00e8135052202aa00bc00b004a054c00b8029003a217c09a4017801616dc00b40298016007409a8141001d0096012800b003a04d4398924c804b1f04055800b003a04d40078141051e0ce48ae8126803f002c2b481d6803b002c00e8153246604cc055801f235a04f200fc00b01de075a00ec00b015e00cc12e80cb140e0a840eb813d02562bfc1e94017a1fe058a007c00b22460582006c45308a20c8413e80d48007000c106800b1f4604f2001c0030016175409e8c3d03c9000e005813d001a07ec0f280170142080c96a8731207a0074050820305be00040d492d50e5a1d14398903d003e000c00782ee8007122c0be820305be00040d48045028200ac15582e502d202ac001843d07220674009805b01e64bcc07c8ae0803f06ac055401d85be00040d48245001e0bca00bc0451f2205f400b8245008a203c1018fc105564c9a00bc03105be00040d4824903f2433402e820301e603fc082806b02821cbc3b790df0e2605ac69180aa801f10240f4400d801604f400682df00820792006c03904fa0194101400b803a002c00b82df000206a4006800f03820ef40554017803e005c00e82df0002003c1218233005e02aa00fc0ab003a0b7c000801f0052007400683bd03b1007e893801d00520ad400685b708e2152c22f806301560a1c017802502fe34146e381bb0672007c41e8843092213ec07e87352136373c95d86c102160f3a014c0ab02120034007801d05be000411c8401049e1de4041803f02b606445f3873701a2) (ReplayFast.packedGroup 4 0x2840bd828522de1cbc7dc809a801300147d18185080205f40a2819b001205a40bd89e1009600147d188791f3e292402e4009800a066c91c801e800f00440fa819b000a00040228a97001630f4003803b0a160d4c0cf840102860ce40198adf048e14242878517001a0bd2003c0050336002c61e880f028600140cd8011001630f400b815f001e172419c80170336057c002800b187a11741528091012600140cd800b187a117400b815f054a119400085170a1e14247d18013006212440788391073e00641e387b90f7a1f043ee87450eee1cc49388167000e035c06c80db0b1603cc004855f0bea132c2c3859b01510066002819b1f46020200bc005033607d40008a971f460ce400c4011800600140cd80110142005c00d8001092246a43978fb907461cb43a287291f1a066c0b480051f46004c0a58023036e00840c4402383ea000454b8ffc8037066c0b480051f46004c0a58001000e100419c802d00362acc8d38ab6803700042488005004208c426b80b9004a077a008c19b002200140cd8cc50035007e00291250016118461e401b800a08d461e8016802300440fa816906763a3a008c1470296080a007c143000a002c61e833903ea000425283451f46004c00c800f0021004e09f827f000d004600084e50032145c022809713f6))) (q (ReplayFast.packedGroup 3 0x22002c025003a000400c827d01d60084002802903520dc427d4025803a03ac0b4401d803a002e012800a80530004119401183360042007c00f004d002e075800a802f03ac00b84fa804f0004013400f870208ca004c00f0011009e0078102800b44fc0024025987a0012011d03f000900863e78004803f027c002401b801e18ca00cc0450009005e0c98004802b0284002401388ea0012008c00f0832013c0b2400f9f460012006c00501d605a43e7400988322fa2003c80f000900060558001000a066c149800a8003066c0028007001200d40228001001630f40f6829d002900260008491000a3e8c0c2817d0012) (q (ReplayFast.packedGroup 2 0xc01384030155000e00180eb000a00740018019002a00a40138001002606a4007801f24ea0aac8774005803a05ac00080150352005c00793230051000e075800b000e009c001800f003a003400840038016001c001801d001a1e7c90c4003803a009c00c8005000e008c055841d0036000c20186d101d6) (ReplayFast.packedGroup 0 0x80eb036a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37887 : (runProg 6 (evenMask 217) (s37887,get4 s37887 0) p37887).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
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
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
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
  have Z4129 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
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
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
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
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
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
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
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
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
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
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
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
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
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
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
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
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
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
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  intro h8 h10 h35 h38 h47 h56 h68 h74 h85 h94 h98 h104 h108 h111 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s37887 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3715,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z892,(R Z4806 u8 8),Z892,Z892⟩,⟨Z1620,Z6044,Z1620,Z1620⟩,⟨Z2806,(R Z7074 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R Z298 u69 69),Z3886,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1107,Z5000,Z1107,Z1107⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z6305 u94 94),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2981 121),(R Z7360 u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z608 68),Z4268,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1237,(R Z5138 u100 100),Z1237,Z1237⟩,⟨(R Z2351 u38 38),(R (R Z6502 u94 94) u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3268,Z7554,Z3268,Z3268⟩⟩,⟨⟨Z753,(R (R Z4576 u56 56) u100 100),Z753,Z753⟩,⟨(R u91 Z1422 91),Z5409,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u116 Z2582 116),Z6898,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z931,(R (R Z4849 u8 8) u100 100),Z931,Z931⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6072 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2854,Z7112,Z2854,Z2854⟩⟩,⟨⟨(R u68 Z380 68),(R Z4032 u8 8),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1133,Z5070,Z1133,Z1133⟩,⟨(R Z2138 u44 44),(R Z6345 u128 128),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z7423 u94 94),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R Z665 u69 69),Z4336,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1254,Z5177,Z1254,Z1254⟩,⟨Z2379,(R Z6557 u98 98),Z2379,Z2379⟩,⟨Z3327,(R (R Z7651 u98 98) u128 128),Z3327,Z3327⟩⟩,⟨⟨Z781,Z4644,Z781,Z781⟩,⟨(R Z1496 u94 94),Z5479,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u116 Z2684 116),Z6943,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3572⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3813,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨(R u91 Z982 91),Z4909,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1881 37),Z6114,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2930 121),(R Z7150 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4116,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1175 85),(R Z5098 u56 56),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u108 Z2265 108),Z6390,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3158,(R Z7451 u98 98),Z3158,Z3158⟩⟩,⟨⟨(R u10 Z682 10),Z4428,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R (R Z1356 u74 74) u94 94),Z5209,(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,⟨Z2451,(R Z6617 u104 104),Z2451,Z2451⟩,⟨Z3412,(R (R Z7710 u94 94) u104 104),Z3412,Z3412⟩⟩,⟨⟨Z813,Z4708,Z813,Z813⟩,⟨Z1517,(R Z5598 u100 100),Z1517,Z1517⟩,⟨(R Z2722 u21 21),Z6980,(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3603⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3854,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u68 Z1029 68),Z4945,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 Z1941 101),(R Z6166 u128 128),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2948 57),(R Z7312 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u27 Z520 27),Z4184,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1202,(R Z5117 u100 100),Z1202,Z1202⟩,⟨(R u101 Z2307 101),Z6469,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R (R Z3207 u94 94) u128 128),Z7510,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R Z719 u74 74),Z4512,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1389 91),Z5327,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2547,Z6665,Z2547,Z2547⟩,⟨Z3456,(R (R Z7767 u98 98) u128 128),Z3456,Z3456⟩⟩,⟨⟨Z829,(R Z4757 u8 8),Z829,Z829⟩,⟨(R u27 Z1566 27),(R Z5734 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7015 u104 104) u128 128),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3721,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z898,(R Z4815 u8 8),Z898,Z898⟩,⟨Z1626,Z6048,Z1626,Z1626⟩,⟨(R Z2830 u56 56),(R Z7081 u128 128),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R Z323 u8 8),(R Z3980 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1111,Z5042,Z1111,Z1111⟩,⟨(R u57 Z2083 57),(R Z6310 u98 98),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7375 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z621,Z4284,Z621,Z621⟩,⟨Z1241,Z5145,Z1241,Z1241⟩,⟨Z2362,(R Z6510 u94 94),Z2362,Z2362⟩,⟨Z3276,(R Z7565 u128 128),Z3276,Z3276⟩⟩,⟨⟨Z758,Z4592,Z758,Z758⟩,⟨(R u91 Z1426 91),(R Z5433 u100 100),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u35 Z2606 35),Z6918,(R u35 Z2606 35),(R u35 Z2606 35)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3776,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z935,(R Z4857 u8 8),Z935,Z935⟩,⟨(R (R Z1734 u33 33) u38 38),Z6080,(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,⟨Z2858,(R (R Z7118 u94 94) u98 98),Z2858,Z2858⟩⟩,⟨⟨(R u68 Z385 68),(R Z4048 u8 8),(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R Z1147 u94 94),Z5081,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2170,Z6356,Z2170,Z2170⟩,⟨(R u57 Z3112 57),Z7431,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4364,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5181,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u111 Z2418 111),(R Z6561 u98 98),(R u111 Z2418 111),(R u111 Z2418 111)⟩,⟨Z3372,(R (R Z7666 u104 104) u128 128),Z3372,Z3372⟩⟩,⟨⟨Z793,(R Z4660 u56 56),Z793,Z793⟩,⟨Z1504,Z5526,Z1504,Z1504⟩,⟨(R u116 (R Z2694 u100 100) 116),(R Z6948 u94 94),(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,Z3578⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3818,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1000,Z4916,Z1000,Z1000⟩,⟨(R u101 Z1890 101),(R Z6126 u94 94),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2935 121),(R Z7162 u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u10 Z463 10),Z4140,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1182,Z5103,Z1182,Z1182⟩,⟨(R u108 Z2272 108),(R Z6399 u128 128),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3168,(R Z7466 u104 104),Z3168,Z3168⟩⟩,⟨⟨Z686,Z4448,Z686,Z686⟩,⟨(R u27 Z1372 27),Z5236,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R (R Z2458 u44 44) u47 47),(R Z6621 u104 104),(R (R Z2458 u44 44) u47 47),(R (R Z2458 u44 44) u47 47)⟩,⟨Z3418,(R (R Z7722 u94 94) u128 128),Z3418,Z3418⟩⟩,⟨⟨Z817,Z4724,Z817,Z817⟩,⟨Z1522,(R (R Z5613 u56 56) u100 100),Z1522,Z1522⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z6986 u94 94),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3615⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3862,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u116 (R u68 Z1034 68) 116),Z4967,(R u116 (R u68 Z1034 68) 116),(R u116 (R u68 Z1034 68) 116)⟩,⟨(R u37 Z1961 37),(R Z6250 u94 94),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2952 57),(R Z7333 u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4204,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1222 u8 8),Z5121,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u111 (R u101 Z2316 101) 111),Z6482,(R u111 (R u101 Z2316 101) 111),(R u111 (R u101 Z2316 101) 111)⟩,⟨Z3211,(R Z7519 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z4528,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨Z1394,(R Z5342 u100 100),Z1394,Z1394⟩,⟨Z2560,(R Z6670 u128 128),Z2560,Z2560⟩,⟨Z3469,(R (R Z7807 u104 104) u128 128),Z3469,Z3469⟩⟩,⟨⟨(R Z852 u21 21),(R (R Z4764 u8 8) u56 56),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u91 Z1585 91),(R Z5748 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2788,Z7034,Z2788,Z2788⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z905,(R (R Z4828 u8 8) u100 100),Z905,Z905⟩,⟨Z1649,(R Z6057 u94 94),Z1649,Z1649⟩,⟨Z2837,(R Z7087 u104 104),Z2837,Z2837⟩⟩,⟨⟨Z335,(R Z3996 u8 8),Z335,Z335⟩,⟨Z1115,Z5058,Z1115,Z1115⟩,⟨Z2117,(R Z6319 u104 104),Z2117,Z2117⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7399,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z642,(R Z4300 u56 56),Z642,Z642⟩,⟨Z1245,Z5159,Z1245,Z1245⟩,⟨Z2371,(R (R Z6530 u94 94) u128 128),Z2371,Z2371⟩,⟨(R Z3285 u56 56),(R Z7637 u94 94),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨Z764,(R Z4608 u56 56),Z764,Z764⟩,⟨Z1447,Z5447,Z1447,Z1447⟩,⟨(R u116 Z2627 116),Z6926,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3786,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z947 27),(R (R (R Z4864 u8 8) u56 56) u100 100),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u35 Z1773 35),Z6092,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R u116 Z2898 116),(R (R Z7127 u94 94) u128 128),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z393,Z4076,Z393,Z393⟩,⟨Z1156,Z5086,Z1156,Z1156⟩,⟨(R u108 Z2250 108),(R Z6361 u98 98),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z3124 57),(R (R Z7436 u94 94) u104 104),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z674,Z4388,Z674,Z674⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5188 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u111 Z2430 111),(R (R Z6565 u98 98) u128 128),(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3378,(R Z7686 u128 128),Z3378,Z3378⟩⟩,⟨⟨(R Z801 u8 8),Z4676,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1508,Z5572,Z1508,Z1508⟩,⟨(R u116 (R Z2698 u100 100) 116),Z6956,(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3825,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R (R Z1014 u4 4) u52 52),Z4921,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R u101 Z1895 101),(R Z6138 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2940 121),(R Z7296 u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u10 Z478 10),Z4156,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u85 Z1187 85),Z5108,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2276,(R Z6453 u98 98),Z2276,Z2276⟩,⟨Z3174,Z7486,Z3174,Z3174⟩⟩,⟨⟨(R u10 Z690 10),Z4468,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1380 91),Z5244,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2474 108),(R (R Z6625 u104 104) u128 128),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3436,(R (R Z7742 u98 98) u104 104),Z3436,Z3436⟩⟩,⟨⟨Z821,(R Z4745 u8 8),Z821,Z821⟩,⟨Z1526,Z5656,Z1526,Z1526⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z6993 u98 98) u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3632⟩⟩,⟨⟨⟨Z287,Z3868,Z287,Z287⟩,⟨(R u85 Z1073 85),Z4985,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1974 37),Z6282,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2973 121),(R (R Z7343 u94 94) u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z560,Z4232,Z560,Z560⟩,⟨(R (R Z1226 u8 8) u56 56),Z5127,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2332,(R Z6489 u128 128),Z2332,Z2332⟩,⟨(R Z3234 u47 47),(R Z7525 u98 98),(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩,⟨⟨Z729,Z4544,Z729,Z729⟩,⟨(R u27 Z1398 27),Z5360,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2564 u52 52),(R Z6709 u128 128),(R Z2564 u52 52),(R Z2564 u52 52)⟩,⟨Z3475,Z7840,Z3475,Z3475⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4770 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1592 91),(R Z5910 u94 94),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2795,Z7054,Z2795,Z2795⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3746,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z920,(R Z4838 u8 8),Z920,Z920⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z6063 u98 98),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2842,(R Z7094 u128 128),Z2842,Z2842⟩⟩,⟨⟨(R Z348 u69 69),(R (R Z4012 u8 8) u100 100),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1125 85),Z5066,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2134,Z6340,Z2134,Z2134⟩,⟨(R (R Z3073 u44 44) u52 52),Z7405,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z648,Z4316,Z648,Z648⟩,⟨Z1249,Z5173,Z1249,Z1249⟩,⟨Z2375,(R Z6545 u98 98),Z2375,Z2375⟩,⟨Z3317,(R (R Z7644 u98 98) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z771,Z4624,Z771,Z771⟩,⟨Z1470,Z5457,Z1470,Z1470⟩,⟨(R u116 Z2677 116),(R Z6935 u94 94),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3564⟩⟩,⟨⟨⟨Z88,Z3792,Z88,Z88⟩,⟨(R u91 Z971 91),(R (R Z4885 u8 8) u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u35 (R Z1791 u33 33) 35),(R Z6098 u128 128),(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨(R u57 Z2924 57),(R Z7135 u98 98),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4096,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1168,(R Z5092 u100 100),Z1168,Z1168⟩,⟨(R u108 Z2256 108),(R Z6370 u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z3143 121),(R (R Z7443 u94 94) u128 128),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u10 Z678 10),Z4412,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u10 Z1324 10),Z5195,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u111 Z2434 111),(R Z6605 u104 104),(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3385,(R (R Z7695 u94 94) u98 98),Z3385,Z3385⟩⟩,⟨⟨Z806,Z4692,Z806,Z806⟩,⟨Z1512,Z5592,Z1512,Z1512⟩,⟨(R u37 Z2706 37),(R Z6972 u98 98),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3598⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z3837,(R (R u68 Z190 68) u100 100),(R (R u68 Z190 68) u100 100)⟩,⟨(R u116 Z1022 116),Z4934,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1901 101),Z6147,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2944 121),Z7304,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u10 Z484 10),Z4168,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1193,Z5113,Z1193,Z1193⟩,⟨(R u37 Z2294 37),(R Z6461 u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3192,(R Z7502 u98 98),Z3192,Z3192⟩⟩,⟨⟨Z701,Z4488,Z701,Z701⟩,⟨(R u91 Z1384 91),Z5298,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u57 Z2503 57),Z6661,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3445,(R Z7756 u98 98),Z3445,Z3445⟩⟩,⟨⟨Z825,(R Z4753 u8 8),Z825,Z825⟩,⟨(R u27 Z1559 27),(R Z5721 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2760,(R (R Z7000 u98 98) u128 128),Z2760,Z2760⟩,Z3639⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3880,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4995,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R Z2032 u38 38) u56 56),Z6294,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u121 Z2977 121),(R (R Z7352 u94 94) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4252,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1232,Z5133,Z1232,Z1232⟩,⟨Z2342,(R (R Z6494 u94 94) u98 98),Z2342,Z2342⟩,⟨(R u111 Z3257 111),(R Z7540 u104 104),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R Z747 u47 47),(R Z4560 u100 100),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u27 Z1402 27),(R Z5375 u100 100),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u116 Z2571 116),(R Z6890 u94 94),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3493⟩,⟨⟨Z885,(R (R Z4795 u8 8) u56 56),Z885,Z885⟩,⟨Z1606,Z6032,Z1606,Z1606⟩,⟨Z2802,Z7068,Z2802,Z2802⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3716,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z894,(R Z4807 u8 8),Z894,Z894⟩,⟨Z1621,Z6045,Z1621,Z1621⟩,⟨Z2824,Z7076,Z2824,Z2824⟩⟩,⟨⟨Z300,Z3888,Z300,Z300⟩,⟨Z1108,(R Z5008 u56 56),Z1108,Z1108⟩,⟨(R u57 Z2067 57),(R Z6306 u94 94),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2982 121),(R (R Z7361 u98 98) u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z4272,(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨Z1238,Z5139,Z1238,Z1238⟩,⟨(R Z2353 u38 38),(R (R Z6503 u94 94) u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3270,Z7555,Z3270,Z3270⟩⟩,⟨⟨(R u111 Z754 111),(R Z4580 u100 100),(R u111 Z754 111),(R u111 Z754 111)⟩,⟨(R u91 Z1423 91),Z5420,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2585,Z6899,Z2585,Z2585⟩,Z3514⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3762,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z932,(R Z4852 u8 8),Z932,Z932⟩,⟨Z1726,Z6077,Z1726,Z1726⟩,⟨Z2855,Z7115,Z2855,Z2855⟩⟩,⟨⟨Z381,(R (R Z4036 u8 8) u56 56),Z381,Z381⟩,⟨Z1134,Z5071,Z1134,Z1134⟩,⟨(R u108 Z2144 108),(R Z6346 u128 128),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z3105,(R Z7424 u98 98),Z3105,Z3105⟩⟩,⟨⟨(R Z666 u69 69),Z4344,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5178,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2380,(R Z6558 u98 98),Z2380,Z2380⟩,⟨Z3337,(R Z7661 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z783,Z4648,Z783,Z783⟩,⟨Z1501,Z5497,Z1501,Z1501⟩,⟨(R u116 Z2686 116),Z6944,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3574⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3814,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨Z985,Z4910,Z985,Z985⟩,⟨(R u37 Z1885 37),Z6121,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2931 121),(R (R Z7151 u104 104) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4120,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1176 85),Z5099,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u108 Z2268 108),Z6393,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3160,(R (R Z7452 u98 98) u128 128),Z3160,Z3160⟩⟩,⟨⟨(R u10 Z683 10),(R Z4432 u100 100),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R Z1357 u74 74),(R Z5218 u56 56),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2455,(R Z6618 u104 104),Z2455,Z2455⟩,⟨Z3413,(R (R (R Z7711 u94 94) u104 104) u128 128),Z3413,Z3413⟩⟩,⟨⟨Z814,(R Z4712 u56 56),Z814,Z814⟩,⟨Z1519,Z5601,Z1519,Z1519⟩,⟨(R u101 Z2729 101),(R Z6981 u128 128),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3604⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3858,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u116 Z1030 116),Z4947,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z1957 u98 98) u104 104),Z6234,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R u57 Z2949 57),Z7314,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4188,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1203,Z5118,Z1203,Z1203⟩,⟨(R u101 Z2310 101),Z6470,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R (R Z3208 u94 94) u128 128),(R (R Z7512 u94 94) u98 98),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R Z4516 u100 100),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R u91 Z1390 91),Z5328,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2548,Z6666,Z2548,Z2548⟩,⟨Z3462,(R (R Z7768 u98 98) u128 128),Z3462,Z3462⟩⟩,⟨⟨Z830,(R (R Z4758 u8 8) u100 100),Z830,Z830⟩,⟨(R u27 Z1570 27),Z5736,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7024,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3722,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z899,(R (R Z4816 u8 8) u100 100),Z899,Z899⟩,⟨Z1627,Z6053,Z1627,Z1627⟩,⟨(R Z2831 u56 56),Z7083,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R Z324 u8 8),(R Z3984 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1112,Z5048,Z1112,Z1112⟩,⟨(R u121 Z2096 121),(R Z6312 u98 98),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7376 u104 104) u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z634,Z4288,Z634,Z634⟩,⟨Z1242,Z5146,Z1242,Z1242⟩,⟨Z2365,(R Z6522 u94 94),Z2365,Z2365⟩,⟨Z3277,(R Z7566 u128 128),Z3277,Z3277⟩⟩,⟨⟨(R u111 Z759 111),Z4596,(R u111 Z759 111),(R u111 Z759 111)⟩,⟨(R u91 Z1427 91),Z5436,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u35 Z2613 35),(R Z6921 u94 94),(R u35 Z2613 35),(R u35 Z2613 35)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3780,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z936,(R (R Z4859 u8 8) u100 100),Z936,Z936⟩,⟨(R (R Z1735 u33 33) u38 38),Z6089,(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨(R u116 Z2886 116),(R (R Z7120 u94 94) u104 104),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z387,Z4052,Z387,Z387⟩,⟨Z1148,Z5082,Z1148,Z1148⟩,⟨(R (R Z2193 u44 44) u47 47),(R Z6357 u94 94),(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,⟨(R u57 Z3116 57),Z7432,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z671,Z4368,Z671,Z671⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5182,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u111 Z2420 111),(R Z6562 u98 98),(R u111 Z2420 111),(R u111 Z2420 111)⟩,⟨Z3373,Z7675,Z3373,Z3373⟩⟩,⟨⟨Z796,Z4664,Z796,Z796⟩,⟨Z1505,(R Z5528 u56 56),Z1505,Z1505⟩,⟨(R u116 Z2695 116),(R Z6949 u98 98),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3820,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1011 u52 52),(R Z4917 u56 56),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1891 101),(R Z6130 u98 98),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2936 121),(R Z7171 u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u10 Z471 10),Z4144,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1183,Z5104,Z1183,Z1183⟩,⟨(R u108 (R Z2273 u100 100) 108),(R Z6449 u94 94),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨Z3169,(R (R Z7467 u104 104) u128 128),Z3169,Z3169⟩⟩,⟨⟨Z687,(R Z4456 u56 56),Z687,Z687⟩,⟨(R u27 Z1377 27),Z5240,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u111 (R u108 Z2462 108) 111),(R Z6622 u104 104),(R u111 (R u108 Z2462 108) 111),(R u111 (R u108 Z2462 108) 111)⟩,⟨Z3420,(R Z7730 u94 94),Z3420,Z3420⟩⟩,⟨⟨Z818,Z4728,Z818,Z818⟩,⟨Z1523,(R Z5615 u100 100),Z1523,Z1523⟩,⟨(R u101 Z2738 101),(R Z6989 u94 94),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3616⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3863,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u116 (R u68 Z1035 68) 116),Z4979,(R u116 (R u68 Z1035 68) 116),(R u116 (R u68 Z1035 68) 116)⟩,⟨(R u37 Z1962 37),(R Z6254 u98 98),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2953 57),(R Z7335 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4212,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1223 u56 56),Z5122,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u111 (R u101 Z2317 101) 111),Z6484,(R u111 (R u101 Z2317 101) 111),(R u111 (R u101 Z2317 101) 111)⟩,⟨Z3213,(R Z7520 u94 94),Z3213,Z3213⟩⟩,⟨⟨Z724,Z4532,Z724,Z724⟩,⟨(R u27 Z1395 27),Z5347,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2561,Z6701,Z2561,Z2561⟩,⟨Z3470,(R Z7815 u104 104),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z859 65),(R Z4765 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1586 91),(R (R Z5770 u56 56) u100 100),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2790,(R Z7035 u128 128),Z2790,Z2790⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3742,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z906,(R Z4831 u8 8),Z906,Z906⟩,⟨(R Z1653 u94 94),(R Z6058 u94 94),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2839,Z7089,Z2839,Z2839⟩⟩,⟨⟨Z336,(R Z4000 u8 8),Z336,Z336⟩,⟨(R Z1116 u21 21),Z5059,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2122,(R Z6320 u104 104),Z2122,Z2122⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7400 u94 94),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z643,Z4304,Z643,Z643⟩,⟨Z1246,Z5162,Z1246,Z1246⟩,⟨Z2372,(R (R Z6532 u94 94) u128 128),Z2372,Z2372⟩,⟨(R Z3286 u56 56),(R Z7640 u94 94),(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩,⟨⟨(R u111 Z765 111),Z4612,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨Z1450,Z5452,Z1450,Z1450⟩,⟨(R Z2646 u99 99),Z6929,(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3546⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3787,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u27 Z953 27),(R (R Z4865 u8 8) u100 100),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R u35 (R Z1786 u33 33) 35),Z6093,(R u35 (R Z1786 u33 33) 35),(R u35 (R Z1786 u33 33) 35)⟩,⟨(R (R Z2909 u104 104) u128 128),(R (R Z7129 u98 98) u104 104),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z396 68),Z4080,(R u68 Z396 68),(R u68 Z396 68)⟩,⟨Z1157,Z5089,Z1157,Z1157⟩,⟨(R u108 Z2252 108),(R Z6362 u98 98),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3132 121),(R Z7438 u94 94),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z675,Z4396,Z675,Z675⟩,⟨Z1307,Z5190,Z1307,Z1307⟩,⟨(R u111 Z2431 111),(R (R Z6566 u98 98) u128 128),(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3380,(R (R (R Z7689 u94 94) u98 98) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R Z803 u8 8),(R Z4680 u56 56),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1509,Z5579,Z1509,Z1509⟩,⟨(R u116 (R Z2699 u100 100) 116),Z6957,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3830,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R (R Z1015 u4 4) u52 52),Z4925,(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨(R u101 Z1896 101),(R Z6139 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2941 121),(R Z7297 u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u10 Z480 10),Z4160,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u85 Z1188 85),Z5109,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z2281 37),(R Z6454 u98 98),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3175,(R Z7487 u128 128),Z3175,Z3175⟩⟩,⟨⟨Z691,Z4472,Z691,Z691⟩,⟨(R u91 Z1381 91),Z5245,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u57 Z2490 57),(R (R Z6626 u104 104) u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3437,(R (R Z7745 u98 98) u104 104),Z3437,Z3437⟩⟩,⟨⟨Z822,(R (R Z4747 u8 8) u56 56),Z822,Z822⟩,⟨Z1553,Z5695,Z1553,Z1553⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z6995 u98 98),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3633⟩⟩,⟨⟨⟨Z288,Z3873,Z288,Z288⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4986,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u111 (R u101 Z1998 101) 111),Z6285,(R u111 (R u101 Z1998 101) 111),(R u111 (R u101 Z1998 101) 111)⟩,⟨(R u121 Z2974 121),(R (R Z7345 u94 94) u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z565,(R Z4240 u56 56),Z565,Z565⟩,⟨(R (R Z1227 u8 8) u56 56),Z5129,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2336,(R Z6490 u128 128),Z2336,Z2336⟩,⟨(R Z3237 u47 47),(R Z7528 u98 98),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z732,Z4548,Z732,Z732⟩,⟨(R u27 Z1399 27),Z5366,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2565 u52 52),Z6886,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3483,(R Z7841 u128 128),Z3483,Z3483⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4771 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1596 91),Z6029,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2797,(R Z7058 u98 98),Z2797,Z2797⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3747,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z924,(R (R Z4839 u8 8) u100 100),Z924,Z924⟩,⟨(R Z1657 u128 128),(R Z6064 u98 98),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2843,(R Z7107 u94 94),Z2843,Z2843⟩⟩,⟨⟨(R Z349 u69 69),(R Z4016 u8 8),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1127 85),Z5067,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u10 Z2135 10),Z6341,(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R Z3074 u52 52),Z7408,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z650,Z4320,Z650,Z650⟩,⟨Z1250,(R Z5174 u56 56),Z1250,Z1250⟩,⟨Z2376,(R Z6546 u98 98),Z2376,Z2376⟩,⟨Z3319,(R Z7646 u98 98),Z3319,Z3319⟩⟩,⟨⟨Z777,Z4628,Z777,Z777⟩,⟨(R Z1473 u21 21),(R Z5460 u56 56),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u116 Z2678 116),(R Z6936 u98 98),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3801,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z977 91),(R (R Z4899 u8 8) u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u35 Z1819 35),Z6106,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u57 Z2925 57),(R (R Z7136 u98 98) u128 128),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4100,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R Z1169 u21 21),Z5093,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u108 Z2259 108),(R Z6372 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3144 121),(R (R Z7445 u98 98) u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z679,Z4416,Z679,Z679⟩,⟨Z1329,Z5196,Z1329,Z1329⟩,⟨Z2435,(R Z6606 u104 104),Z2435,Z2435⟩,⟨Z3386,(R (R (R Z7696 u94 94) u98 98) u128 128),Z3386,Z3386⟩⟩,⟨⟨Z809,(R Z4696 u56 56),Z809,Z809⟩,⟨Z1513,Z5593,Z1513,Z1513⟩,⟨(R u37 Z2708 37),(R Z6974 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3599⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u100 100),Z3839,(R (R u68 Z191 68) u100 100),(R (R u68 Z191 68) u100 100)⟩,⟨(R u116 (R u68 Z1025 68) 116),Z4935,(R u116 (R u68 Z1025 68) 116),(R u116 (R u68 Z1025 68) 116)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6158,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u121 Z2945 121),Z7305,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u10 Z485 10),(R Z4173 u56 56),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1194,Z5114,Z1194,Z1194⟩,⟨(R u37 Z2296 37),(R Z6462 u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3201,(R Z7504 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z706,(R Z4500 u56 56),Z706,Z706⟩,⟨(R u91 Z1385 91),Z5304,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u121 Z2516 121),Z6662,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3446,(R Z7757 u98 98),Z3446,Z3446⟩⟩,⟨⟨Z826,(R Z4754 u8 8),Z826,Z826⟩,⟨(R u27 Z1560 27),Z5722,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2762,(R Z7010 u104 104),Z2762,Z2762⟩,Z3641⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3881,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4996,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6296,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2978 121),(R (R Z7354 u98 98) u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u68 Z596 68),Z4256,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1234,Z5135,Z1234,Z1234⟩,⟨Z2345,(R (R Z6495 u94 94) u98 98),Z2345,Z2345⟩,⟨(R Z3259 u128 128),(R Z7543 u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z749 u47 47),(R Z4564 u100 100),(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R u27 Z1403 27),(R Z5381 u100 100),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2574,(R Z6891 u98 98),Z2574,Z2574⟩,Z3495⟩,⟨⟨Z887,(R Z4800 u8 8),Z887,Z887⟩,⟨Z1614,Z6038,Z1614,Z1614⟩,⟨Z2803,Z7070,Z2803,Z2803⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3718,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z895,(R (R Z4809 u8 8) u56 56),Z895,Z895⟩,⟨Z1622,Z6046,Z1622,Z1622⟩,⟨(R Z2827 u56 56),Z7079,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z321 u8 8),Z3891,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1109,Z5021,Z1109,Z1109⟩,⟨(R u57 Z2070 57),(R Z6308 u94 94),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2998,(R Z7371 u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),(R Z4276 u100 100),(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨Z1239,Z5141,Z1239,Z1239⟩,⟨(R Z2354 u38 38),(R (R Z6504 u94 94) u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3271,(R Z7556 u128 128),Z3271,Z3271⟩⟩,⟨⟨Z755,(R Z4584 u100 100),Z755,Z755⟩,⟨(R u91 Z1424 91),Z5431,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2592 u98 98),(R Z6900 u128 128),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3515⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨Z933,(R Z4853 u8 8),Z933,Z933⟩,⟨Z1732,Z6078,Z1732,Z1732⟩,⟨Z2856,Z7116,Z2856,Z2856⟩⟩,⟨⟨Z382,(R Z4040 u8 8),Z382,Z382⟩,⟨Z1137,Z5073,Z1137,Z1137⟩,⟨(R u108 Z2155 108),Z6353,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z3106 57),(R Z7426 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4348,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5179 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2381,(R Z6559 u98 98),Z2381,Z2381⟩,⟨Z3339,(R Z7664 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z784,Z4652,Z784,Z784⟩,⟨Z1502,(R Z5504 u56 56),Z1502,Z1502⟩,⟨(R u116 Z2688 116),(R Z6945 u128 128),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3575⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3816,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z989,(R Z4911 u100 100),Z989,Z989⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z6122,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨(R u121 Z2932 121),Z7160,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z455 u74 74),Z4124,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u85 Z1177 85),Z5100,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u108 (R Z2270 u100 100) 108),Z6394,(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨Z3166,(R Z7462 u104 104),Z3166,Z3166⟩⟩,⟨⟨(R u10 Z684 10),Z4436,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R (R Z1358 u74 74) u94 94),(R Z5231 u56 56),(R (R Z1358 u74 74) u94 94),(R (R Z1358 u74 74) u94 94)⟩,⟨(R (R Z2456 u44 44) u47 47),(R Z6619 u104 104),(R (R Z2456 u44 44) u47 47),(R (R Z2456 u44 44) u47 47)⟩,⟨Z3415,(R Z7720 u94 94),Z3415,Z3415⟩⟩,⟨⟨Z815,(R Z4716 u56 56),Z815,Z815⟩,⟨Z1520,(R Z5604 u56 56),Z1520,Z1520⟩,⟨(R u101 Z2732 101),(R (R Z6982 u94 94) u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3613⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3859,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u116 (R u68 Z1031 68) 116),Z4949,(R u116 (R u68 Z1031 68) 116),(R u116 (R u68 Z1031 68) 116)⟩,⟨Z1958,Z6238,Z1958,Z1958⟩,⟨(R u57 Z2950 57),Z7318,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u27 Z524 27),Z4192,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1206,Z5119,Z1206,Z1206⟩,⟨(R u101 Z2311 101),Z6471,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3209 u94 94),(R (R Z7514 u94 94) u104 104),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z721 u94 94),Z4520,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u91 Z1392 91),Z5333,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2551,Z6667,Z2551,Z2551⟩,⟨Z3463,(R Z7805 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u1 Z833 1),(R Z4759 u8 8),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u91 Z1580 91),(R Z5739 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2778 u38 38),Z7025,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3724,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z901,(R Z4826 u8 8),Z901,Z901⟩,⟨Z1629,Z6054,Z1629,Z1629⟩,⟨Z2834,(R Z7084 u94 94),Z2834,Z2834⟩⟩,⟨⟨Z326,(R Z3988 u8 8),Z326,Z326⟩,⟨Z1113,Z5049,Z1113,Z1113⟩,⟨(R u121 Z2100 121),(R Z6317 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7395,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z639,Z4292,Z639,Z639⟩,⟨Z1243,Z5147,Z1243,Z1243⟩,⟨Z2367,(R Z6524 u94 94),Z2367,Z2367⟩,⟨Z3280,(R (R Z7633 u94 94) u98 98),Z3280,Z3280⟩⟩,⟨⟨(R u111 Z760 111),Z4600,(R u111 Z760 111),(R u111 Z760 111)⟩,⟨(R u91 Z1428 91),Z5441,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2616 u52 52),(R Z6922 u98 98),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3539⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3783,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u27 Z941 27),(R (R Z4861 u8 8) u100 100),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1737 u33 33) u38 38),Z6090,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨Z2889,(R Z7122 u94 94),Z2889,Z2889⟩⟩,⟨⟨(R u68 Z390 68),Z4060,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1154,Z5083,Z1154,Z1154⟩,⟨(R u111 (R u108 Z2197 108) 111),(R Z6358 u94 94),(R u111 (R u108 Z2197 108) 111),(R u111 (R u108 Z2197 108) 111)⟩,⟨(R u57 Z3117 57),(R Z7433 u128 128),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u10 Z672 10),Z4380,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5184,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u111 Z2427 111),(R Z6563 u98 98),(R u111 Z2427 111),(R u111 Z2427 111)⟩,⟨Z3375,Z7676,Z3375,Z3375⟩⟩,⟨⟨(R Z798 u8 8),Z4668,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1506,Z5529,Z1506,Z1506⟩,⟨(R u116 (R Z2696 u100 100) 116),(R Z6951 u104 104),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1012 u4 4) u52 52),Z4918,(R (R Z1012 u4 4) u52 52),(R (R Z1012 u4 4) u52 52)⟩,⟨(R u101 Z1892 101),(R Z6132 u98 98),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2937 121),Z7293,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u10 Z472 10),Z4148,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1184,Z5106,Z1184,Z1184⟩,⟨(R u108 (R Z2274 u100 100) 108),(R Z6450 u94 94),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨Z3172,Z7476,Z3172,Z3172⟩⟩,⟨⟨(R u10 Z688 10),Z4460,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1378 91),Z5241,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u111 Z2465 111),(R Z6623 u104 104),(R u111 Z2465 111),(R u111 Z2465 111)⟩,⟨Z3432,(R (R Z7731 u94 94) u128 128),Z3432,Z3432⟩⟩,⟨⟨Z819,Z4732,Z819,Z819⟩,⟨Z1524,Z5644,Z1524,Z1524⟩,⟨(R u101 Z2740 101),(R Z6990 u94 94),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3619⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3864,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1070 85),(R Z4981 u100 100),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 (R u35 Z1970 35) 37),(R Z6262 u104 104),(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,⟨(R u57 Z2954 57),Z7340,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4220,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5123 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z2320 101),Z6485,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3220,(R (R Z7521 u94 94) u128 128),Z3220,Z3220⟩⟩,⟨⟨Z725,Z4536,Z725,Z725⟩,⟨(R u27 Z1396 27),Z5349,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2562 u52 52),Z6702,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3471,(R (R Z7816 u104 104) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4766 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1590 91),(R Z5772 u100 100),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2792,(R Z7036 u128 128),Z2792,Z2792⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3743,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z908,(R (R Z4834 u8 8) u56 56),Z908,Z908⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6061 u98 98),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2840,Z7092,Z2840,Z2840⟩⟩,⟨⟨Z346,(R Z4004 u8 8),Z346,Z346⟩,⟨(R u85 Z1122 85),Z5060,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u10 Z2124 10),Z6326,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7401 u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z645,Z4308,Z645,Z645⟩,⟨Z1247,Z5163,Z1247,Z1247⟩,⟨Z2373,(R (R Z6538 u98 98) u104 104),Z2373,Z2373⟩,⟨(R Z3288 u56 56),(R Z7641 u94 94),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R u111 Z768 111),Z4616,(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1457,(R Z5454 u100 100),Z1457,Z1457⟩,⟨(R u116 Z2674 116),Z6932,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3550⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3789,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u27 Z954 27),(R (R Z4866 u8 8) u100 100),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u35 (R Z1787 u33 33) 35),Z6094,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,⟨(R u57 Z2916 57),(R Z7131 u98 98),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z403 u104 104),(R Z4084 u100 100),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1158,Z5090,Z1158,Z1158⟩,⟨(R u108 Z2253 108),(R Z6364 u98 98),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z3136 121),(R Z7441 u94 94),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u10 Z676 10),Z4404,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u10 Z1319 10),Z5191,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u111 Z2432 111),(R (R Z6567 u98 98) u128 128),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3382,(R (R Z7691 u94 94) u98 98),Z3382,Z3382⟩⟩,⟨⟨Z804,Z4684,Z804,Z804⟩,⟨Z1510,Z5587,Z1510,Z1510⟩,⟨Z2700,(R Z6958 u128 128),Z2700,Z2700⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z188 68),Z3833,(R u68 Z188 68),(R u68 Z188 68)⟩,⟨(R u68 Z1018 68),Z4930,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u101 Z1898 101),(R Z6140 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2942 121),(R Z7299 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u10 Z481 10),Z4164,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u85 Z1189 85),Z5110,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z2284 37),(R Z6455 u98 98),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3178,(R Z7488 u128 128),Z3178,Z3178⟩⟩,⟨⟨Z695,(R Z4476 u100 100),Z695,Z695⟩,⟨(R u91 Z1382 91),Z5283,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u57 Z2493 57),(R (R Z6627 u104 104) u128 128),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3441,(R (R Z7746 u98 98) u104 104),Z3441,Z3441⟩⟩,⟨⟨Z823,(R Z4751 u8 8),Z823,Z823⟩,⟨(R u27 Z1554 27),(R Z5710 u100 100),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2753,(R Z6998 u98 98),Z2753,Z2753⟩,Z3635⟩⟩,⟨⟨⟨Z289,Z3875,Z289,Z289⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4989,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u111 (R u101 Z1999 101) 111),Z6286,(R u111 (R u101 Z1999 101) 111),(R u111 (R u101 Z1999 101) 111)⟩,⟨(R u121 Z2975 121),(R Z7347 u94 94),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u10 Z566 10),Z4244,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1229,Z5131,Z1229,Z1229⟩,⟨Z2339,(R Z6491 u128 128),Z2339,Z2339⟩,⟨(R u111 Z3251 111),(R Z7529 u98 98),(R u111 Z3251 111),(R u111 Z3251 111)⟩⟩,⟨⟨Z735,Z4552,Z735,Z735⟩,⟨(R u27 Z1400 27),Z5370,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2567 u52 52),Z6887,(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3489,(R Z7842 u128 128),Z3489,Z3489⟩⟩,⟨⟨Z883,(R Z4772 u8 8),Z883,Z883⟩,⟨(R u91 Z1597 91),Z6030,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2800,(R Z7060 u104 104),Z2800,Z2800⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3749,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z927,(R Z4842 u8 8),Z927,Z927⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z6070 u104 104),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2850,(R Z7108 u98 98),Z2850,Z2850⟩⟩,⟨⟨(R Z350 u69 69),(R Z4024 u8 8),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1128 85),Z5068,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u10 Z2136 10),Z6342,(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7409,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z656,Z4328,Z656,Z656⟩,⟨Z1251,Z5175,Z1251,Z1251⟩,⟨Z2377,(R Z6547 u98 98),Z2377,Z2377⟩,⟨Z3321,(R Z7649 u98 98),Z3321,Z3321⟩⟩,⟨⟨Z778,(R Z4636 u56 56),Z778,Z778⟩,⟨(R u85 Z1487 85),Z5462,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u116 Z2680 116),(R Z6938 u104 104),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3810,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z979 91),Z4906,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1879 37),Z6110,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2926 57),(R Z7146 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z417 1),(R Z4108 u56 56),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1170 u21 21),Z5095,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 Z2261 108),Z6378,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3150 121),(R Z7447 u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z680,Z4420,Z680,Z680⟩,⟨Z1348,Z5203,Z1348,Z1348⟩,⟨Z2449,(R Z6607 u104 104),Z2449,Z2449⟩,⟨Z3388,(R (R Z7706 u94 94) u104 104),Z3388,Z3388⟩⟩,⟨⟨Z811,Z4700,Z811,Z811⟩,⟨Z1514,Z5595,Z1514,Z1514⟩,⟨(R u37 Z2712 37),Z6976,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3601⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u100 100),Z3840,(R (R u68 Z192 68) u100 100),(R (R u68 Z192 68) u100 100)⟩,⟨(R u68 Z1027 68),Z4939,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u101 Z1939 101),Z6160,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2946,Z7308,Z2946,Z2946⟩⟩,⟨⟨(R u27 Z515 27),(R Z4176 u56 56),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1199,Z5115,Z1199,Z1199⟩,⟨(R Z2299 u47 47),(R Z6463 u104 104),(R Z2299 u47 47),(R Z2299 u47 47)⟩,⟨(R Z3205 u128 128),Z7506,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z712,Z4504,Z712,Z712⟩,⟨(R u91 Z1387 91),Z5305,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2537,Z6663,Z2537,Z2537⟩,⟨Z3447,(R (R Z7758 u98 98) u128 128),Z3447,Z3447⟩⟩,⟨⟨Z827,(R Z4755 u8 8),Z827,Z827⟩,⟨(R u27 Z1564 27),Z5723,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2771,(R Z7013 u104 104),Z2771,Z2771⟩,Z3642⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3882,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1095,Z4997,Z1095,Z1095⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6301,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2979 121),(R Z7356 u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u108 Z598 108),Z4260,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1235,Z5136,Z1235,Z1235⟩,⟨Z2348,(R (R Z6496 u94 94) u98 98),Z2348,Z2348⟩,⟨Z3265,(R Z7544 u104 104),Z3265,Z3265⟩⟩,⟨⟨Z751,(R Z4568 u100 100),Z751,Z751⟩,⟨(R u27 Z1404 27),Z5398,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u116 Z2578 116),(R Z6893 u104 104),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3508⟩,⟨⟨Z888,(R Z4802 u8 8),Z888,Z888⟩,⟨Z1617,Z6040,Z1617,Z1617⟩,⟨Z2804,(R Z7071 u94 94),Z2804,Z2804⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3719,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z896,(R Z4811 u8 8),Z896,Z896⟩,⟨Z1624,Z6047,Z1624,Z1624⟩,⟨(R Z2829 u56 56),Z7080,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z322 u8 8),(R Z3976 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1110,Z5030,Z1110,Z1110⟩,⟨(R u57 Z2076 57),(R Z6309 u98 98),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7374 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z618,Z4280,Z618,Z618⟩,⟨Z1240,(R Z5144 u56 56),Z1240,Z1240⟩,⟨(R Z2355 u38 38),(R Z6509 u94 94),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3274,Z7564,Z3274,Z3274⟩⟩,⟨⟨(R u111 Z757 111),(R Z4588 u100 100),(R u111 Z757 111),(R u111 Z757 111)⟩,⟨(R u91 Z1425 91),Z5432,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2594,Z6917,Z2594,Z2594⟩,Z3531⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3775,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z934,(R (R Z4855 u8 8) u56 56),Z934,Z934⟩,⟨(R (R Z1733 u33 33) u38 38),Z6079,(R (R Z1733 u33 33) u38 38),(R (R Z1733 u33 33) u38 38)⟩,⟨Z2857,(R Z7117 u128 128),Z2857,Z2857⟩⟩,⟨⟨(R u68 Z384 68),(R Z4044 u8 8),(R u68 Z384 68),(R u68 Z384 68)⟩,⟨Z1140,Z5075,Z1140,Z1140⟩,⟨(R (R Z2168 u74 74) u98 98),Z6354,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u57 Z3111 57),Z7428,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4360,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5180,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u111 Z2414 111),(R Z6560 u98 98),(R u111 Z2414 111),(R u111 Z2414 111)⟩,⟨Z3341,(R Z7665 u104 104),Z3341,Z3341⟩⟩,⟨⟨Z787,Z4656,Z787,Z787⟩,⟨Z1503,Z5516,Z1503,Z1503⟩,⟨(R u116 Z2691 116),Z6947,(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3577⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3817,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z990,Z4913,Z990,Z990⟩,⟨(R u101 Z1889 101),(R Z6125 u94 94),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2934 121),Z7161,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u10 Z462 10),Z4129,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R u85 Z1178 85),Z5101,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u108 (R Z2271 u100 100) 108),Z6396,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨Z3167,(R Z7465 u104 104),Z3167,Z3167⟩⟩,⟨⟨Z685,Z4444,Z685,Z685⟩,⟨(R u27 Z1364 27),Z5235,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R (R Z2457 u44 44) u47 47),(R Z6620 u104 104),(R (R Z2457 u44 44) u47 47),(R (R Z2457 u44 44) u47 47)⟩,⟨Z3417,(R Z7721 u94 94),Z3417,Z3417⟩⟩,⟨⟨Z816,(R Z4720 u56 56),Z816,Z816⟩,⟨Z1521,Z5606,Z1521,Z1521⟩,⟨(R u101 Z2734 101),(R (R Z6984 u94 94) u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3614⟩⟩,⟨⟨⟨Z247,Z3861,Z247,Z247⟩,⟨(R u116 Z1033 116),(R Z4962 u56 56),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 (R u35 Z1959 35) 37),Z6245,(R u37 (R u35 Z1959 35) 37),(R u37 (R u35 Z1959 35) 37)⟩,⟨(R u57 Z2951 57),(R Z7332 u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4196,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1212,Z5120,Z1212,Z1212⟩,⟨(R u111 (R u101 Z2313 101) 111),Z6472,(R u111 (R u101 Z2313 101) 111),(R u111 (R u101 Z2313 101) 111)⟩,⟨(R (R Z3210 u94 94) u128 128),(R Z7516 u94 94),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4524,(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R u91 Z1393 91),Z5340,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2559,(R Z6669 u128 128),Z2559,Z2559⟩,⟨Z3465,(R Z7806 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u1 Z840 1),(R Z4762 u8 8),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1584 91),Z5740,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7026 u128 128),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z904,(R Z4827 u8 8),Z904,Z904⟩,⟨Z1640,Z6055,Z1640,Z1640⟩,⟨Z2836,(R Z7085 u98 98),Z2836,Z2836⟩⟩,⟨⟨Z334,(R Z3992 u8 8),Z334,Z334⟩,⟨Z1114,Z5057,Z1114,Z1114⟩,⟨Z2112,(R Z6318 u104 104),Z2112,Z2112⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7396 u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z640,Z4296,Z640,Z640⟩,⟨Z1244,Z5158,Z1244,Z1244⟩,⟨Z2368,(R Z6525 u94 94),Z2368,Z2368⟩,⟨Z3283,(R (R Z7635 u94 94) u104 104),Z3283,Z3283⟩⟩,⟨⟨Z761,Z4604,Z761,Z761⟩,⟨Z1446,Z5443,Z1446,Z1446⟩,⟨(R u116 Z2621 116),(R Z6924 u104 104),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3540⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3784,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u27 Z945 27),(R (R Z4862 u8 8) u100 100),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u35 Z1772 35),Z6091,(R u35 Z1772 35),(R u35 Z1772 35)⟩,⟨(R u116 Z2892 116),(R Z7125 u94 94),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u68 Z391 68),Z4072,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨Z1155,Z5085,Z1155,Z1155⟩,⟨(R u111 (R u108 Z2203 108) 111),(R Z6360 u94 94),(R u111 (R u108 Z2203 108) 111),(R u111 (R u108 Z2203 108) 111)⟩,⟨(R u57 Z3118 57),(R (R Z7434 u94 94) u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z673,(R Z4384 u100 100),Z673,Z673⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5185,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u111 Z2429 111),(R Z6564 u98 98),(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3376,(R Z7677 u128 128),Z3376,Z3376⟩⟩,⟨⟨(R Z799 u8 8),Z4672,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1507,(R Z5544 u100 100),Z1507,Z1507⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6953,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3824,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R Z1013 u4 4) u52 52),Z4919,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R u101 Z1894 101),(R Z6137 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2939 121),Z7295,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u10 Z475 10),(R Z4152 u100 100),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u85 Z1186 85),Z5107,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 (R Z2275 u100 100) 108),(R Z6452 u94 94),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨Z3173,Z7477,Z3173,Z3173⟩⟩,⟨⟨(R u10 Z689 10),Z4464,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1379 91),Z5242,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u111 (R u108 Z2468 108) 111),(R Z6624 u104 104),(R u111 (R u108 Z2468 108) 111),(R u111 (R u108 Z2468 108) 111)⟩,⟨Z3434,(R (R Z7732 u94 94) u128 128),Z3434,Z3434⟩⟩,⟨⟨Z820,(R Z4733 u8 8),Z820,Z820⟩,⟨Z1525,(R Z5648 u56 56),Z1525,Z1525⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z6991 u94 94) u128 128),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3620⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3866,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1072 85),Z4983,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 (R u35 Z1971 35) 37),Z6270,(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,⟨(R u57 Z2955 57),(R Z7342 u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4228,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5124,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2329,Z6488,Z2329,Z2329⟩,⟨Z3233,(R (R Z7523 u98 98) u104 104),Z3233,Z3233⟩⟩,⟨⟨Z726,(R Z4540 u56 56),Z726,Z726⟩,⟨(R u27 Z1397 27),(R Z5353 u100 100),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2563 u52 52),Z6704,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3472,(R (R Z7817 u104 104) u128 128),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z866 65),(R Z4767 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1591 91),Z5854,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2794,Z7053,Z2794,Z2794⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3745,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z909,(R Z4836 u8 8),Z909,Z909⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z6062 u98 98),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2841,Z7093,Z2841,Z2841⟩⟩,⟨⟨(R Z347 u69 69),(R Z4008 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1124 85),Z5061,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u10 Z2126 10),Z6338,(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨Z3052,(R Z7403 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z647,Z4312,Z647,Z647⟩,⟨Z1248,Z5172,Z1248,Z1248⟩,⟨Z2374,(R (R Z6540 u98 98) u104 104),Z2374,Z2374⟩,⟨(R Z3289 u56 56),(R (R Z7642 u94 94) u128 128),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨(R u111 Z770 111),Z4620,(R u111 Z770 111),(R u111 Z770 111)⟩,⟨(R Z1469 u21 21),Z5455,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u116 Z2675 116),Z6934,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3791,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z967 91),(R (R Z4867 u8 8) u100 100),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u35 (R Z1788 u33 33) 35),Z6096,(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,⟨(R u57 Z2923 57),(R Z7134 u98 98),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z406,Z4088,Z406,Z406⟩,⟨Z1167,Z5091,Z1167,Z1167⟩,⟨(R u108 Z2255 108),(R Z6369 u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z3138 121),(R Z7442 u94 94),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u10 Z677 10),(R Z4408 u56 56),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u10 Z1321 10),Z5192,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u111 Z2433 111),(R (R Z6568 u98 98) u128 128),(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3384,(R (R Z7694 u94 94) u98 98),Z3384,Z3384⟩⟩,⟨⟨Z805,Z4688,Z805,Z805⟩,⟨Z1511,Z5591,Z1511,Z1511⟩,⟨(R u37 Z2703 37),(R Z6971 u94 94),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3596⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u100 100),Z3835,(R (R u68 Z189 68) u100 100),(R (R u68 Z189 68) u100 100)⟩,⟨(R u116 Z1019 116),Z4931,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1899 101),Z6145,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2943 121),Z7301,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u10 Z482 10),Z4165,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u85 Z1190 85),Z5112,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z2285 37),(R Z6456 u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3181,(R Z7501 u94 94),Z3181,Z3181⟩⟩,⟨⟨Z699,Z4480,Z699,Z699⟩,⟨(R u91 Z1383 91),Z5293,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u57 Z2497 57),(R (R Z6628 u104 104) u128 128),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3443,(R (R (R Z7747 u98 98) u104 104) u128 128),Z3443,Z3443⟩⟩,⟨⟨Z824,(R Z4752 u8 8),Z824,Z824⟩,⟨(R u27 Z1558 27),Z5718,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2758,(R Z6999 u98 98),Z2758,Z2758⟩,Z3637⟩⟩,⟨⟨⟨Z293,Z3879,Z293,Z293⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4994,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z2000 101),(R Z6289 u128 128),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2976 121),(R Z7350 u94 94),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u10 Z577 10),Z4248,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨Z1231,Z5132,Z1231,Z1231⟩,⟨Z2341,(R (R Z6493 u94 94) u98 98),Z2341,Z2341⟩,⟨(R u111 Z3253 111),(R (R Z7530 u98 98) u128 128),(R u111 Z3253 111),(R u111 Z3253 111)⟩⟩,⟨⟨Z738,(R Z4556 u100 100),Z738,Z738⟩,⟨(R u27 Z1401 27),Z5372,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u116 Z2568 116),Z6889,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3491,(R Z7852 u128 128),Z3491,Z3491⟩⟩,⟨⟨Z884,(R (R Z4789 u8 8) u100 100),Z884,Z884⟩,⟨(R u91 Z1598 91),Z6031,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2801,Z7065,Z2801,Z2801⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z930,(R Z4847 u8 8),Z930,Z930⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6071 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2853,(R Z7110 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R Z352 u69 69),(R Z4028 u8 8),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1131 85),(R Z5069 u56 56),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u10 Z2137 10),Z6344,(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R Z7410 u128 128),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z660,(R Z4332 u100 100),Z660,Z660⟩,⟨Z1252,Z5176,Z1252,Z1252⟩,⟨Z2378,(R Z6548 u98 98),Z2378,Z2378⟩,⟨Z3322,(R Z7650 u98 98),Z3322,Z3322⟩⟩,⟨⟨Z780,Z4640,Z780,Z780⟩,⟨(R u85 Z1493 85),(R Z5466 u100 100),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u116 Z2682 116),Z6940,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3570⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3811,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u91 Z980 91),Z4908,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1880 37),Z6113,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2929 57),(R Z7149 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z424 1),Z4112,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1174 u21 21),Z5096,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u108 Z2262 108),Z6380,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3155,(R Z7450 u98 98),Z3155,Z3155⟩⟩,⟨⟨Z681,Z4424,Z681,Z681⟩,⟨(R (R Z1354 u74 74) u94 94),Z5208,(R (R Z1354 u74 74) u94 94),(R (R Z1354 u74 74) u94 94)⟩,⟨Z2450,(R Z6608 u104 104),Z2450,Z2450⟩,⟨Z3390,(R (R Z7709 u94 94) u104 104),Z3390,Z3390⟩⟩,⟨⟨Z812,Z4704,Z812,Z812⟩,⟨Z1516,Z5596,Z1516,Z1516⟩,⟨(R u37 Z2714 37),Z6979,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3602⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u100 100),Z3841,(R (R u68 Z193 68) u100 100),(R (R u68 Z193 68) u100 100)⟩,⟨(R u116 Z1028 116),Z4940,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1940 101),(R Z6165 u128 128),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2947 57),(R Z7310 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4180,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1201,Z5116,Z1201,Z1201⟩,⟨(R u111 (R u101 Z2304 101) 111),(R Z6464 u104 104),(R u111 (R u101 Z2304 101) 111),(R u111 (R u101 Z2304 101) 111)⟩,⟨(R (R Z3206 u94 94) u128 128),Z7509,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4508,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R u91 Z1388 91),(R Z5323 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2541,Z6664,Z2541,Z2541⟩,⟨Z3449,(R Z7766 u98 98),Z3449,Z3449⟩⟩,⟨⟨Z828,(R Z4756 u8 8),Z828,Z828⟩,⟨(R u27 Z1565 27),Z5732,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7014 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3644⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3883,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1106,Z4999,Z1106,Z1106⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6302,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2980 121),(R Z7359 u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z4264,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨Z1236,Z5137,Z1236,Z1236⟩,⟨(R Z2350 u38 38),(R (R Z6501 u94 94) u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3267,(R (R Z7545 u104 104) u128 128),Z3267,Z3267⟩⟩,⟨⟨Z752,(R Z4572 u100 100),Z752,Z752⟩,⟨(R u91 Z1421 91),Z5406,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u116 Z2580 116),Z6895,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3510⟩,⟨⟨Z890,(R (R Z4803 u8 8) u100 100),Z890,Z890⟩,⟨Z1618,Z6042,Z1618,Z1618⟩,⟨Z2805,(R Z7072 u98 98),Z2805,Z2805⟩,Z3713⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37887 ok37887)
