import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s33570 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11677491246) (lf 57349) (lf 57349)) (node (lf 128104984289445) (lf 1026930677881012270) (lf 128104984289445) (lf 128104984289445)) (node (lf 15101206729) (lf 8559982879317617229832) (lf 15101206729) (lf 15101206729)) (node (lf 8389599349) (lf 8707854084876131860516) (lf 8389599349) (lf 8389599349))) (node (node (lf 11543879812) (lf 98967589650476) (lf 11543879812) (lf 11543879812)) (node (lf 105015240155279) (lf 1080990369707769956) (lf 105015240155279) (lf 105015240155279)) (node (lf 69825498701915) (lf 8559982881516640485388) (lf 69825498701915) (lf 69825498701915)) (node (lf 9445872510601273245884) (lf 9445777909713082318918) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 102265051635858) (lf 138553766936676) (lf 102265051635858) (lf 102265051635858)) (node (lf 2023575) (lf 1044933529370951694) (lf 2023575) (lf 2023575)) (node (lf 13134604257418583777316) (lf 7305649321597894688782) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 3211535)) (node (node (lf 123708011454617) (lf 7084333443002902364200) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738356162593) (lf 14765416540) (lf 35738356162593) (lf 35738356162593)) (node (lf 132507057823917) (lf 9445795899922336022554) (lf 132507057823917) (lf 132507057823917)) (lf 3244363))) (node (node (node (lf 1335443) (lf 131956428505155) (lf 1335443) (lf 1335443)) (node (lf 3959791651) (lf 1026930678283665460) (lf 3959791651) (lf 3959791651)) (node (lf 16376365269) (lf 8191093033839028895752) (lf 16376365269) (lf 16376365269)) (node (lf 16443416757) (lf 8560181059691454447664) (lf 16443416757) (lf 16443416757))) (node (node (lf 945853788618670227) (lf 136351119769646) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1369129474381414440) (lf 738665113665699848) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 6510338141) (lf 8191147079233580695564) (lf 6510338141) (lf 6510338141)) (lf 70927023808577)) (node (node (lf 103914386186381) (lf 8486258962213521129496) (lf 103914386186381) (lf 103914386186381)) (node (lf 12416524441) (lf 936847139521822752) (lf 12416524441) (lf 12416524441)) (node (lf 61029808365639) (lf 129751902421006) (lf 61029808365639) (lf 61029808365639)) (lf 3178785)) (node (node (lf 55528357437477) (lf 9297996775047603634216) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115288670369) (lf 15972884590) (lf 106115288670369) (lf 106115288670369)) (node (lf 1648386740300070958) (lf 8707655924293503942688) (lf 1648386740300070958) (lf 1648386740300070958)) (lf 3342685))) (node (node (node (lf 2617368583) (lf 92369446043676) (lf 2617368583) (lf 2617368583)) (node (lf 59926672416805) (lf 1008923977697722454) (lf 59926672416805) (lf 59926672416805)) (node (lf 1549304248956272724) (lf 127552476479496) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 9445854497302812360888) (lf 114362497499206) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14429659287) (lf 136352327729216) (lf 14429659287) (lf 14429659287)) (node (lf 1080969475564863656) (lf 1153019920025387016) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8657838161) (lf 8117459182130410602508) (lf 8657838161) (lf 8657838161)) (lf 141304224751809)) (node (node (lf 86441664369572614550798358) (lf 1135017067461705752) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139100906021037) (lf 1062947929356861476) (lf 139100906021037) (lf 139100906021037)) (node (lf 66527500754985) (lf 7674584209669826576410) (lf 66527500754985) (lf 66527500754985)) (lf 3178801)) (node (node (lf 8412526037914533249156) (lf 9150548923247225389096) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 1062977067421630568) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507057856721) (lf 8191291205416773091360) (lf 132507057856721) (lf 132507057856721)) (lf 3309933))) (node (node (node (lf 92919001325701) (lf 123155906297886) (lf 92919001325701) (lf 92919001325701)) (node (lf 1062952877763625100) (lf 9150611997831264501844) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53332555767837) (lf 8781713103371979554824) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727329366109) (lf 130856648556636) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 87971199107208) (lf 136353669906516) (lf 87971199107208) (lf 87971199107208)) (node (lf 1098981675319574692) (lf 1112516660705427468) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9445746397716005126304) (lf 8707908114877520871436) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3326211)) (node (node (lf 53328528793629) (lf 1080980469271134236) (lf 53328528793629) (lf 53328528793629)) (node (lf 4228341791) (lf 1540215) (lf 4228341791) (lf 4228341791)) (node (lf 132506789159081) (lf 130852219371546) (lf 132506789159081) (lf 132506789159081)) (lf 3440955)) (node (node (lf 26940786647049) (lf 1035937877001551916) (lf 26940786647049) (lf 26940786647049)) (node (lf 1958097) (lf 8559919828922833928200) (lf 1958097) (lf 1958097)) (node (lf 2056437) (lf 12617809956) (lf 2056437) (lf 2056437)) (lf 3424633)))) (node (node (node (node (lf 155655) (lf 1966147) (lf 155655) (lf 155655)) (node (lf 101716705222793) (lf 1080980470479093806) (lf 101716705222793) (lf 101716705222793)) (node (lf 6107619411) (lf 6051252706886319079432) (lf 6107619411) (lf 6107619411)) (node (lf 8389566565) (lf 9445804912619148918820) (lf 8389566565) (lf 8389566565))) (node (node (lf 25840603750407) (lf 125355869110316) (lf 25840603750407) (lf 25840603750407)) (node (lf 1071953480082833550) (lf 1135043461646352504) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 69825498701855) (lf 6493992581253686394892) (lf 69825498701855) (lf 69825498701855)) (node (lf 115457138711704186634616894) (lf 8560289163674697580624) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 18143888236557) (lf 16913399932) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120639541) (lf 806234503587856410) (lf 8120639541) (lf 8120639541)) (node (lf 134706081112293) (lf 96766553096206) (lf 134706081112293) (lf 134706081112293)) (lf 3326223)) (node (node (lf 1008911880453079196) (lf 9150368779262130241576) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 11806492703664705503264) (lf 14899634270) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1135039063399366828) (lf 90170691190816) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3211601))) (node (node (node (lf 73733) (lf 85772107743256) (lf 73733) (lf 73733)) (node (lf 1342130966160048162) (lf 131954818678848) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 5839052823) (lf 7674638242969750470664) (lf 5839052823) (lf 5839052823)) (node (lf 974951) (lf 8191345257408394657840) (lf 974951) (lf 974951))) (node (node (lf 5704687645) (lf 16107601972) (lf 5704687645) (lf 5704687645)) (node (lf 106114751783081) (lf 12013600776) (lf 106114751783081) (lf 106114751783081)) (node (lf 6510338129) (lf 12617613324) (lf 6510338129) (lf 6510338129)) (lf 70926889394241)) (node (node (lf 121506840682637) (lf 900814493674995736) (lf 121506840682637) (lf 121506840682637)) (node (lf 1531963) (lf 103366106841124) (lf 1531963) (lf 1531963)) (node (lf 131407277777123) (lf 8560181040999756775438) (lf 131407277777123) (lf 131407277777123)) (lf 3195173)) (node (node (lf 88255274378863047984037892) (lf 9298023796645367906344) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9445602264933595545776) (lf 936857586157355078) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1144046262788341934) (lf 108862389141536) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3318163))) (node (node (node (lf 9597689991) (lf 116558702215196) (lf 9597689991) (lf 9597689991)) (node (lf 97318390243469) (lf 1117015866312949856) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376104027) (lf 8117459179931387346952) (lf 6376104027) (lf 6376104027)) (node (lf 8523849851) (lf 129755660517446) (lf 8523849851) (lf 8523849851))) (node (node (lf 1253401) (lf 14362935382) (lf 1253401) (lf 1253401)) (node (lf 417827) (lf 806232303625043980) (lf 417827) (lf 417827)) (node (lf 123710025212113) (lf 9445624755439914237964) (lf 123710025212113) (lf 123710025212113)) (lf 141303956250817)) (node (node (lf 122606352326811) (lf 6420223628153316507676) (lf 122606352326811) (lf 122606352326811)) (node (lf 139100905971869) (lf 11811577904) (lf 139100905971869) (lf 139100905971869)) (node (lf 132506789404901) (lf 7674638252865355120666) (lf 132506789404901) (lf 132506789404901)) (lf 3326257)) (node (node (lf 6912548903) (lf 1080990365681238056) (lf 6912548903) (lf 6912548903)) (node (lf 128106595147913) (lf 1112519965682810988) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057660081) (lf 8560280130087163756576) (lf 132507057660081) (lf 132507057660081)) (lf 3244399))) (node (node (node (lf 900803497552822404) (lf 138549069316126) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3288719375) (lf 8486511197877514797142) (lf 3288719375) (lf 3288719375)) (node (lf 12839366271999406669852) (lf 6493893502061884063756) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067180221) (lf 130856782774366) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 101165808427144) (lf 16107880534) (lf 101165808427144) (lf 101165808427144)) (node (lf 1564857) (lf 1071933685114978316) (lf 1564857) (lf 1564857)) (node (lf 7181492323) (lf 846761401870663694) (lf 7181492323) (lf 7181492323)) (lf 3211529)) (node (node (lf 10625756950164884652056) (lf 8264898036627138740254) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8523341855) (lf 135804451520604) (lf 8523341855) (lf 8523341855)) (node (lf 9150666052578913616040) (lf 8117504225823265783834) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3375425)) (node (node (lf 57727649128457) (lf 8486529189186280128556) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630351) (lf 5682236760618164142088) (lf 1630351) (lf 1630351)) (node (lf 2056439) (lf 108862657576996) (lf 2056439) (lf 2056439)) (lf 3219847)))) (node (node (node (node (lf 548883) (lf 837761894164414504) (lf 548883) (lf 548883)) (node (lf 6789194545579406164104) (lf 9150611976940543574062) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 117661972979858) (lf 8560009900915381501960) (lf 117661972979858) (lf 117661972979858)) (node (lf 16980582645) (lf 120958090969136) (lf 16980582645) (lf 16980582645))) (node (node (lf 1215997190170861574) (lf 98967723868206) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1450033) (lf 2023475) (lf 1450033) (lf 1450033)) (node (lf 69825364418591) (lf 8117306059743079727116) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445881521099733975230) (lf 8560289170271767347292) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 51129237069837) (lf 139654889193596) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120639529) (lf 16577151002) (lf 8120639529) (lf 8120639529)) (node (lf 1099008067021611234) (lf 12617629710) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3326229)) (node (node (lf 303139) (lf 7084360464600666636328) (lf 303139) (lf 303139)) (node (lf 106115691323553) (lf 15570231400) (lf 106115691323553) (lf 106115691323553)) (node (lf 1957999) (lf 8560027928508030550048) (lf 1957999) (lf 1957999)) (lf 3342673))) (node (node (node (lf 303109) (lf 105563317338136) (lf 303109) (lf 303109)) (node (lf 1417261) (lf 9371954901322555981888) (lf 1417261) (lf 1417261)) (node (lf 1108003719927611542) (lf 8707655911099364409352) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023655) (lf 13960183888) (lf 2023655) (lf 2023655))) (node (node (lf 10182981059645553131524) (lf 16107651130) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 132503030833321) (lf 999873890375589896) (lf 132503030833321) (lf 132503030833321)) (node (lf 53332689952801) (lf 108861046964236) (lf 53332689952801) (lf 53332689952801)) (lf 141304359002353)) (node (node (lf 990895282853224588) (lf 9297933715856727310360) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1126004373065261234) (lf 16577232932) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9076870068535266394310) (lf 8707800029585975410702) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408169)) (node (node (lf 125905692598437) (lf 131954818482216) (lf 125905692598437) (lf 125905692598437)) (node (lf 9445602263833815416992) (lf 999913478498795600) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 132507192107185) (lf 127554087092256) (lf 132507192107185) (lf 132507192107185)) (lf 3391845))) (node (node (node (lf 1122313) (lf 136349911810076) (lf 1122313) (lf 1122313)) (node (lf 130304007577741) (lf 1117018065336205412) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376087635) (lf 8560226073697495678984) (lf 6376087635) (lf 6376087635)) (node (lf 8255135803) (lf 122059750096976) (lf 8255135803) (lf 8255135803))) (node (node (lf 270361) (lf 1966280) (lf 270361) (lf 270361)) (node (lf 1466531) (lf 9395658764) (lf 1466531) (lf 1466531)) (node (lf 123710025113761) (lf 8191345237617185357836) (lf 123710025113761) (lf 123710025113761)) (lf 9482770506747171569856)) (node (node (lf 7010483411371519295630) (lf 9150341751067296202780) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9298023808194401697948) (lf 936847140595564592) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 136905372803301) (lf 1044938477978583066) (lf 136905372803301) (lf 136905372803301)) (lf 3522869)) (node (node (lf 11745419427) (lf 9372080988917983051816) (lf 11745419427) (lf 11745419427)) (node (lf 1044949476249747592) (lf 5682227753418909384712) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 141303419117745) (lf 8560289137286418513952) (lf 141303419117745) (lf 141303419117745)) (lf 3482023))) (node (node (node (lf 900812294652502148) (lf 13423149096) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 4228243471) (lf 1144046261109768278) (lf 4228243471) (lf 4228243471)) (node (lf 139103322218653) (lf 8117206980551277395980) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224522429) (lf 140753058660456) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 50031738740763) (lf 126458870415456) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564851) (lf 806241099852414990) (lf 1564851) (lf 1564851)) (node (lf 1876069) (lf 846764700405596174) (lf 1876069) (lf 1876069)) (lf 3326217)) (node (node (lf 10625756967207516209176) (lf 8412724190796216795166) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114341567) (lf 13289021510) (lf 17114341567) (lf 17114341567)) (node (lf 909419) (lf 9445723842328297963546) (lf 909419) (lf 909419)) (lf 3162439)) (node (node (lf 89464347826474012186542088) (lf 9150395804158429397038) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1071978771065127054) (lf 8117206978352254140424) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2056419) (lf 127554355527716) (lf 2056419) (lf 2056419)) (lf 3441021)))) (node (node (node (node (lf 1204357) (lf 131953072824366) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034123400) (lf 9371981913024715604014) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 134155184283858) (lf 846766899026231304) (lf 134155184283858) (lf 134155184283858)) (node (lf 16980549845) (lf 130853695766576) (lf 16980549845) (lf 16980549845))) (node (node (lf 221203) (lf 123156980039726) (lf 221203) (lf 221203)) (node (lf 11215908654132681343016) (lf 806222407751811080) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12913288357932668993566) (lf 96766418878476) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 70927023841401) (lf 8781713149551467921500) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 6241361933) (lf 6420178589958019465240) (lf 6241361933) (lf 6241361933)) (node (lf 16711622837) (lf 806234503990509600) (lf 16711622837) (lf 16711622837)) (node (lf 1099008066820260004) (lf 114358739402766) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3277083)) (node (node (lf 15235063971) (lf 7084387486198430908456) (lf 15235063971) (lf 15235063971)) (node (lf 106115557171361) (lf 15838666860) (lf 106115557171361) (lf 106115557171361)) (node (lf 69826438291503) (lf 7674638256163890004000) (lf 69826438291503) (lf 69826438291503)) (lf 3178845))) (node (node (node (lf 1105927) (lf 125354526933016) (lf 1105927) (lf 1105927)) (node (lf 3020201997) (lf 1008922878186094676) (lf 3020201997) (lf 3020201997)) (node (lf 8120885333) (lf 108860778528776) (lf 8120885333) (lf 8120885333)) (node (lf 141303956283625) (lf 15839232108) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5838725143) (lf 123158187999296) (lf 5838725143) (lf 5838725143)) (node (lf 8855301943827497320616) (lf 1044909888327450632) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6510321697) (lf 127552744914956) (lf 6510321697) (lf 6510321697)) (lf 141304358904033)) (node (node (lf 52229017165847) (lf 954873082366558232) (lf 52229017165847) (lf 52229017165847)) (node (lf 106115557187741) (lf 990890335318802468) (lf 106115557187741) (lf 106115557187741)) (node (lf 9076870067985174806694) (lf 8781695092272004923406) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244331)) (node (node (lf 125906229436549) (lf 9150539916047970631720) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 1153035865829670992) (lf 1630279) (lf 1630279)) (node (lf 141303419363537) (lf 8117459193125526880288) (lf 141303419363537) (lf 141303419363537)) (lf 3539303))) (node (node (node (lf 9740061028098481635332) (lf 95668115193886) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130304812884109) (lf 138554572865660) (lf 130304812884109) (lf 130304812884109)) (node (lf 68725987057755) (lf 8560289124092278980616) (lf 68725987057755) (lf 68725987057755)) (node (lf 139654890217658) (lf 140751448047696) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 2214797321) (lf 117661971955796) (lf 2214797321) (lf 2214797321)) (node (lf 846777897163571364) (lf 891811141905858572) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 141302345474209) (lf 8560289126291302236172) (lf 141302345474209) (lf 141302345474209)) (lf 3162371)) (node (node (lf 8191210140077751713934) (lf 1080958479038251036) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592315) (lf 1062947930162167856) (lf 4362592315) (lf 4362592315)) (node (lf 136904835899561) (lf 120956614574106) (lf 136904835899561) (lf 136904835899561)) (lf 3473719)) (node (node (lf 15503515783) (lf 8412580083304722071596) (lf 15503515783) (lf 15503515783)) (node (lf 876635) (lf 76974940848136) (lf 876635) (lf 876635)) (node (lf 9445818464106941382832) (lf 7305703376888051138596) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3539315))) (node (node (node (lf 147337511141389) (lf 126455112319016) (lf 147337511141389) (lf 147337511141389)) (node (lf 61027123585039) (lf 1144046261780856928) (lf 61027123585039) (lf 61027123585039)) (node (lf 138553499295900) (lf 8781289767206029213708) (lf 138553499295900) (lf 138553499295900)) (node (lf 9445872513900345131228) (lf 8191291226307494019142) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10404369013426366930962) (lf 139653010145376) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1564823) (lf 9530433550) (lf 1564823) (lf 1564823)) (node (lf 13134604257418583777378) (lf 8117288046444081840142) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3260685)) (node (node (lf 123705863954585) (lf 8412490009113151242280) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819226783) (lf 13960110160) (lf 12819226783) (lf 12819226783)) (node (lf 68726792429613) (lf 9445732849527552720922) (lf 68726792429613) (lf 68726792429613)) (lf 3293511)) (node (node (lf 97318121824393) (lf 8486367060699206123566) (lf 97318121824393) (lf 97318121824393)) (node (lf 2752593) (lf 6051225685288554807304) (lf 2752593) (lf 2752593)) (node (lf 1859763) (lf 7674737337554715590692) (lf 1859763) (lf 1859763)) (lf 3408255))))) (node (node (node (node (node (lf 155653) (lf 1638467) (lf 155653) (lf 155653)) (node (lf 101716168319113) (lf 1035937877135769646) (lf 101716168319113) (lf 101716168319113)) (node (lf 16174948553) (lf 8707556831907562078216) (lf 16174948553) (lf 16174948553)) (node (lf 8121131109) (lf 8781641061171104284708) (lf 8121131109) (lf 8121131109))) (node (node (lf 11544002701) (lf 13423181868) (lf 11544002701) (lf 11544002701)) (node (lf 131404458762415) (lf 1117024664285020260) (lf 131404458762415) (lf 131404458762415)) (node (lf 53332690034719) (lf 8781343810401557757964) (lf 53332690034719) (lf 53332690034719)) (node (lf 2089087) (lf 8191345275000580702288) (lf 2089087) (lf 2089087))) (node (node (lf 102265185853586) (lf 16108011622) (lf 102265185853586) (lf 102265185853586)) (node (lf 9076653869361316282518) (lf 1062947927880466446) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 130307766132963) (lf 7674584203072756809742) (lf 130307766132963) (lf 130307766132963)) (lf 3244303)) (node (node (lf 864779649745649816) (lf 8264925063722461151272) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 35737953509409) (lf 14764925020) (lf 35737953509409) (lf 35737953509409)) (node (lf 139104396091565) (lf 9445804907121590779930) (lf 139104396091565) (lf 139104396091565)) (lf 3260747))) (node (node (node (lf 89070240841860) (lf 139654083887171) (lf 89070240841860) (lf 89070240841860)) (node (lf 7181131821) (lf 8265105214304626065460) (lf 7181131821) (lf 7181131821)) (node (lf 1761367) (lf 8707601867903835865096) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 8117504237917893689392) (lf 2023543) (lf 2023543))) (node (node (lf 1946361875) (lf 139649654702126) (lf 1946361875) (lf 1946361875)) (node (lf 97318524526761) (lf 806241099449761800) (lf 97318524526761) (lf 97318524526761)) (node (lf 53332690051153) (lf 8560081960708442816524) (lf 53332690051153) (lf 53332690051153)) (lf 70927023611969)) (node (node (lf 121506572230797) (lf 9150341748868272947224) (lf 121506572230797) (lf 121506572230797)) (node (lf 16711622825) (lf 1062947929088426016) (lf 16711622825) (lf 16711622825)) (node (lf 61029808136231) (lf 130851414065166) (lf 61029808136231) (lf 61029808136231)) (lf 3211553)) (node (node (lf 55528894308389) (lf 9371783751342576058408) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197695649) (lf 16577839214) (lf 141300197695649) (lf 141300197695649)) (node (lf 16175194343) (lf 8781442900588476366880) (lf 16175194343) (lf 16175194343)) (lf 3162463))) (node (node (node (lf 4764852231) (lf 94568469331996) (lf 4764852231) (lf 4764852231)) (node (lf 59926672416781) (lf 1035945575461994582) (lf 59926672416781) (lf 59926672416781)) (node (lf 1549291054145634328) (lf 129751499767816) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1153058410315284664) (lf 120959567364166) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429642899) (lf 138551351017536) (lf 14429642899) (lf 14429642899)) (node (lf 1466419) (lf 806222408020246540) (lf 1466419) (lf 1466419)) (node (lf 6510223393) (lf 8191246158425383026700) (lf 6510223393) (lf 6510223393)) (lf 141304224686305)) (node (node (lf 88521357615255) (lf 8265096191712208519192) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557138605) (lf 1071955128611618852) (lf 106115557138605) (lf 106115557138605)) (node (lf 66527500738601) (lf 8191093043734633545754) (lf 66527500738601) (lf 66527500738601)) (lf 3211569)) (node (node (lf 8412526040113556504708) (lf 9150593959243499175976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575462789254) (lf 1071984266676387944) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 132507057856689) (lf 8560226086891635212320) (lf 132507057856689) (lf 132507057856689)) (lf 3342701))) (node (node (node (lf 110511187370117) (lf 125354929586206) (lf 110511187370117) (lf 110511187370117)) (node (lf 8707709976289488437388) (lf 1117024663211278420) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 68725987057693) (lf 9445804897225986129928) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020102025499227619436) (lf 140752253354076) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 101165808427158) (lf 138552693194836) (lf 101165808427158) (lf 101165808427158)) (node (lf 516153) (lf 1062947927746248716) (lf 516153) (lf 516153)) (node (lf 1153045214564843680) (lf 8781695091172493295628) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3547567)) (node (node (lf 53328528793625) (lf 9150539909450900865052) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523341883) (lf 2023612) (lf 8523341883) (lf 8523341883)) (node (lf 9150666052579048063144) (lf 140747824168986) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3506491)) (node (node (lf 57727649128485) (lf 1117002670294368300) (lf 57727649128485) (lf 57727649128485)) (node (lf 1712271) (lf 8707493781512778776584) (lf 1712271) (lf 1712271)) (node (lf 2007267) (lf 891816091318796324) (lf 2007267) (lf 2007267)) (lf 3449251)))) (node (node (node (node (lf 286727) (lf 783709902542848024) (lf 286727) (lf 286727)) (node (lf 128105521225897) (lf 1080981569990737966) (lf 128105521225897) (lf 128105521225897)) (node (lf 14430150867) (lf 6493974564656153624584) (lf 14430150867) (lf 14430150867)) (node (lf 8389566549) (lf 12617908272) (lf 8389566549) (lf 8389566549))) (node (node (lf 148436083138566) (lf 126455380754476) (lf 148436083138566) (lf 148436083138566)) (node (lf 1071961176731410574) (lf 1144050660901109880) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 69825364451415) (lf 90169349013516) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304358887647) (lf 8781650092559614853200) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 51129505521691) (lf 17047617662) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362543145) (lf 806241100657721370) (lf 4362543145) (lf 4362543145)) (node (lf 130307766132901) (lf 7305703364793423233038) (lf 130307766132901) (lf 130307766132901)) (lf 3178773)) (node (node (lf 1008911880453079192) (lf 9297942731852075089960) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 11806492703664302850080) (lf 16577708126) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 131957302001836) (lf 7305649331493499338784) (lf 131957302001836) (lf 131957302001836)) (lf 3244369))) (node (node (node (lf 2483101701) (lf 86871619387416) (lf 2483101701) (lf 2483101701)) (node (lf 1342130966965370924) (lf 1080987068756918336) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 103367511432038389123694614) (lf 8117360100739585015816) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 974935) (lf 8707854091473201627184) (lf 974935) (lf 974935))) (node (node (lf 10182836931263069306884) (lf 116560715481146) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 132503030849705) (lf 9127780360) (lf 132503030849705) (lf 132503030849705)) (node (lf 8657838175) (lf 891816089708183564) (lf 8657838175) (lf 8657838175)) (lf 70926620958785)) (node (node (lf 121508719763613) (lf 8264916047727113371672) (lf 121508719763613) (lf 121508719763613)) (node (lf 11585104751532957909018) (lf 11006271524) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 128108608643271) (lf 8781541969884674048014) (lf 128108608643271) (lf 128108608643271)) (lf 3227941)) (node (node (lf 125905424130211) (lf 9371810772940340330536) (lf 125905424130211) (lf 125905424130211)) (node (lf 9445602264933595545760) (lf 999907980940656710) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 132507192107241) (lf 114359947362336) (lf 132507192107241) (lf 132507192107241)) (lf 3342687))) (node (node (node (lf 10134560903) (lf 123155772080156) (lf 10134560903) (lf 10134560903)) (node (lf 130304007577765) (lf 1144037464077221984) (lf 130304007577765) (lf 130304007577765)) (node (lf 6241869907) (lf 8560181037701221892104) (lf 6241869907) (lf 6241869907)) (node (lf 8389615675) (lf 130855172161606) (lf 8389615675) (lf 8389615675))) (node (node (lf 1677910025) (lf 15034024032) (lf 1677910025) (lf 1677910025)) (node (lf 417811) (lf 806234502648332300) (lf 417811) (lf 417811)) (node (lf 141302345490653) (lf 8117504218126684389388) (lf 141302345490653) (lf 141302345490653)) (lf 141303956119745)) (node (node (lf 88521357582479) (lf 6862945485923151052828) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100905906333) (lf 12013928496) (lf 139100905906333) (lf 139100905906333)) (node (lf 128108608659625) (lf 12617728026) (lf 128108608659625) (lf 128108608659625)) (lf 3391797)) (node (node (lf 6912598055) (lf 1117024660258488360) (lf 6912598055) (lf 6912598055)) (node (lf 128107132035209) (lf 1153051258992459884) (lf 128107132035209) (lf 128107132035209)) (node (lf 141303419314385) (lf 8707854082677108604960) (lf 141303419314385) (lf 141303419314385)) (lf 3285391))) (node (node (node (lf 900812293645844612) (lf 139648580960286) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7449485359) (lf 1080987070233313366) (lf 7449485359) (lf 7449485359)) (node (lf 12839492374438441861148) (lf 78074720927756) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224719069) (lf 140752387571806) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1269787) (lf 136353804124246) (lf 1269787) (lf 1269787)) (node (lf 1515687) (lf 1153019920293822476) (lf 1515687) (lf 1515687)) (node (lf 15504023779) (lf 84671925010446) (lf 15504023779) (lf 15504023779)) (lf 3227913)) (node (node (lf 87046201075363972919820312) (lf 6420241643651337650206) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 12953575611) (lf 127555966754920) (lf 12953575611) (lf 12953575611)) (node (lf 7449976939) (lf 8191291202118238208026) (lf 7449976939) (lf 7449976939)) (lf 3408193)) (node (node (lf 57728185999369) (lf 9150611975841031946284) (lf 57728185999369) (lf 57728185999369)) (node (lf 1958111) (lf 5903597689503081414664) (lf 1958111) (lf 1958111)) (node (lf 2023651) (lf 114360215797796) (lf 2023651) (lf 2023651)) (lf 3375485)))) (node (node (node (node (lf 548899) (lf 864783491928686632) (lf 548899) (lf 548899)) (node (lf 8560118009301034123428) (lf 9371972905825460846638) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1744981) (lf 8707583853505326350344) (lf 1744981) (lf 1744981)) (node (lf 16712114405) (lf 122057602613296) (lf 16712114405) (lf 16712114405))) (node (node (lf 11745353871) (lf 105564793733166) (lf 11745353871) (lf 11745353871)) (node (lf 26941189365801) (lf 630578718045208584) (lf 26941189365801) (lf 26941189365801)) (node (lf 12913288357932669026390) (lf 8191093036038052151308) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 9445881518900173848766) (lf 8781650099156684619868) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 2214830093) (lf 6420169582758764707864) (lf 2214830093) (lf 2214830093)) (node (lf 12953526453) (lf 990890334647713818) (lf 12953526453) (lf 12953526453)) (node (lf 9003074085041039229092) (lf 891816089842401294) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3162395)) (node (node (lf 319523) (lf 8264952085320225423400) (lf 319523) (lf 319523)) (node (lf 141300197744817) (lf 16577790056) (lf 141300197744817) (lf 141300197744817)) (node (lf 69826438324327) (lf 8781388857392947822624) (lf 69826438324327) (lf 69826438324327)) (lf 3539287))) (node (node (node (lf 9463472261) (lf 13423018008) (lf 9463472261) (lf 9463472261)) (node (lf 3288703013) (lf 1117024661869101120) (lf 3288703013) (lf 3288703013)) (node (lf 1108007568553853078) (lf 12617580552) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023639) (lf 14765490268) (lf 2023639) (lf 2023639))) (node (node (lf 10182981059645553180676) (lf 136351925076026) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 132504104607917) (lf 999873892053663752) (lf 132504104607917) (lf 132504104607917)) (node (lf 70925010329633) (lf 114358605185036) (lf 70925010329633) (lf 70925010329633)) (lf 141304359002305)) (node (node (lf 1302559) (lf 9371720692151699734552) (lf 1302559) (lf 1302559)) (node (lf 1126004372998078618) (lf 891811143516471332) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9076870068535266394278) (lf 8191345238716696985614) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457321)) (node (node (lf 125906229469349) (lf 1117002670025932840) (lf 125906229469349) (lf 125906229469349)) (node (lf 581699) (lf 1044949474772582480) (lf 581699) (lf 581699)) (node (lf 141303419363561) (lf 129753110380576) (lf 141303419363561) (lf 141303419363561)) (lf 3457381))) (node (node (node (lf 9740061028098481635332) (lf 138548935098396) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 103915460010125) (lf 131956832010342) (lf 103915460010125) (lf 103915460010125)) (node (lf 8255168603) (lf 8707800026287440527368) (lf 8255168603) (lf 8255168603)) (node (lf 17114833147) (lf 127557308317776) (lf 17114833147) (lf 17114833147))) (node (node (lf 3825410057) (lf 16644636792) (lf 3825410057) (lf 3825410057)) (node (lf 1466515) (lf 12013633548) (lf 1466515) (lf 1466515)) (node (lf 141302345490593) (lf 8560280119092047478796) (lf 141302345490593) (lf 141302345490593)) (lf 9482770506746634698944)) (node (node (lf 8191075032088930599054) (lf 9297915703657241051164) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9298023808194401632412) (lf 990890336124108848) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 132506789388489) (lf 1071960075742855194) (lf 132506789388489) (lf 132506789388489)) (lf 3359031)) (node (node (lf 15503515811) (lf 900815594528817196) (lf 15503515811) (lf 15503515811)) (node (lf 127556839325832) (lf 5903588682303826657288) (lf 127556839325832) (lf 127556839325832)) (node (lf 9445818464107210014928) (lf 8781650066171335786528) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3359091))) (node (node (node (lf 1155085) (lf 117659019165736) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 1080990369439334496) (lf 7449600047) (lf 7449600047)) (node (lf 138553499295956) (lf 8190993956846249820172) (lf 138553499295956) (lf 138553499295956)) (node (lf 139104664527069) (lf 130857722298476) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 50031738707987) (lf 16107962464) (lf 50031738707987) (lf 50031738707987)) (node (lf 1466535) (lf 103366106660878) (lf 1466535) (lf 1466535)) (node (lf 59930162520101) (lf 87970459942926) (lf 59930162520101) (lf 59930162520101)) (lf 3178765)) (node (node (lf 88521357631641) (lf 1080987066475216926) (lf 88521357631641) (lf 88521357631641)) (node (lf 12819325103) (lf 13288529990) (lf 12819325103) (lf 12819325103)) (node (lf 1007723) (lf 8560289133987883630618) (lf 1007723) (lf 1007723)) (lf 3211591)) (node (node (lf 89464347826477860678582280) (lf 9297969756748374245422) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1712209) (lf 8190993954647226564616) (lf 1712209) (lf 1712209)) (node (lf 2056403) (lf 129753378816036) (lf 2056403) (lf 2056403)) (lf 3539325)))) (node (node (node (node (lf 1335429) (lf 123158724870211) (lf 1335429) (lf 1335429)) (node (lf 8560118009301034107016) (lf 1135039059170656302) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14765695186) (lf 90169080578056) (lf 14765695186) (lf 14765695186)) (node (lf 16980549813) (lf 140749300564016) (lf 16980549813) (lf 16980549813))) (node (node (lf 10403111059) (lf 125356003328046) (lf 10403111059) (lf 10403111059)) (node (lf 1369121227842879528) (lf 806229004821676040) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 140202833862815) (lf 7305703363693911605260) (lf 140202833862815) (lf 140202833862815)) (lf 70927023841377)) (node (node (lf 88521223397517) (lf 6420223625954293252120) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526441) (lf 12013797408) (lf 12953526441) (lf 12953526441)) (node (lf 1099008067021611172) (lf 120955809267726) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3326235)) (node (node (lf 1017911383462019235) (lf 7822257249148155150376) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 106115557105825) (lf 16577822828) (lf 106115557105825) (lf 106115557105825)) (node (lf 1648386740300103782) (lf 8117360113933724549152) (lf 1648386740300103782) (lf 1648386740300103782)) (lf 3195229))) (node (node (node (lf 1006706695) (lf 16107372568) (lf 1006706695) (lf 1006706695)) (node (lf 7315234853) (lf 1026937276695609428) (lf 7315234853) (lf 7315234853)) (node (lf 8120967255) (lf 114358336749576) (lf 8120967255) (lf 8120967255)) (node (lf 136905641238713) (lf 15973449838) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10268893331) (lf 125357211287616) (lf 10268893331) (lf 10268893331)) (node (lf 1080961229026328744) (lf 1112516660436992008) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 70925010313297) (lf 129751768203276) (lf 70925010313297) (lf 70925010313297)) (lf 141304358904001)) (node (node (lf 34636831121423) (lf 1008916277895102488) (lf 34636831121423) (lf 34636831121423)) (node (lf 139101174472891) (lf 999897534573559844) (lf 139101174472891) (lf 139101174472891)) (node (lf 1908841) (lf 87971265249306) (lf 1908841) (lf 1908841)) (lf 3309867)) (node (node (lf 6641602578041397330052) (lf 8265105207707556298792) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1468229559387742274) (lf 1153042462899437660) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 141303419363505) (lf 8560181050895361425440) (lf 141303419363505) (lf 141303419363505)) (lf 3309929))) (node (node (node (lf 1188972293469052932) (lf 13423067166) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1062952877965025444) (lf 1080987070099095636) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 53332555816989) (lf 8707863076682223829000) (lf 53332555816989) (lf 53332555816989)) (node (lf 2072701) (lf 122060555403356) (lf 2072701) (lf 2072701))) (node (node (lf 88520954929289) (lf 123159530176596) (lf 88520954929289) (lf 88520954929289)) (node (lf 9002857885867424759972) (lf 936847138179645452) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 141302345375905) (lf 8707863078881247084556) (lf 141302345375905) (lf 141302345375905)) (lf 3195139)) (node (node (lf 1318945) (lf 7822203199355556839452) (lf 1318945) (lf 1318945)) (node (lf 4362592303) (lf 1071955129416925232) (lf 4362592303) (lf 4362592303)) (node (lf 128108474212521) (lf 122056126218266) (lf 128108474212521) (lf 128108474212521)) (lf 3522871)) (node (node (lf 8486285992611741450374) (lf 963880282963492908) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 181426532859970) (lf 7674476113383164837896) (lf 181426532859970) (lf 181426532859970)) (node (lf 9445818463007429755056) (lf 7674638258362913259556) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3252619))) (node (node (node (lf 1206988891270258692) (lf 16107503656) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 91277957943850287122137102) (lf 9298276029010826690656) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 138553297895580) (lf 9445372553860781031436) (lf 138553297895580) (lf 138553297895580)) (node (lf 9445872513900345131196) (lf 8560226107782356140102) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 837756402579759250) (lf 126459138850916) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2023615) (lf 891811142040076302) (lf 2023615) (lf 2023615)) (node (lf 107598678076773038304280612) (lf 6493992582353198022670) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293453)) (node (node (lf 106113677893785) (lf 9371720700947792756776) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114325167) (lf 13959618640) (lf 17114325167) (lf 17114325167)) (node (lf 1639370194860933164) (lf 8781695098869074690074) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3342663)) (node (node (lf 128104984289447) (lf 1080969475362652206) (lf 128104984289447) (lf 128104984289447)) (node (lf 22549364817) (lf 846761401468010504) (lf 22549364817) (lf 22549364817)) (node (lf 1728691) (lf 8191246171619522560036) (lf 1728691) (lf 1728691)) (lf 3441023))))) (node (node (node (node (node (lf 286725) (lf 14227767363) (lf 286725) (lf 286725)) (node (lf 128105521160357) (lf 1117002670428586030) (lf 128105521160357) (lf 128105521160357)) (node (lf 132506252353737) (lf 8781343808202534502408) (lf 132506252353737) (lf 132506252353737)) (node (lf 8121131093) (lf 8781650068370359042084) (lf 8121131093) (lf 8121131093))) (node (node (lf 94568470126724) (lf 116559775957036) (lf 94568470126724) (lf 94568470126724)) (node (lf 855780697969049742) (lf 1117024664419237990) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 69825498701911) (lf 87970325725196) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023726687) (lf 8781641085360360095824) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1286173) (lf 136354877866086) (lf 1286173) (lf 1286173)) (node (lf 4362543157) (lf 1071955127135223822) (lf 4362543157) (lf 4362543157)) (node (lf 128108474425509) (lf 8191093037137563779086) (lf 128108474425509) (lf 128108474425509)) (lf 3260687)) (node (node (lf 1008894837821505688) (lf 8412499016312405999656) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 70922862469153) (lf 16577691740) (lf 70922862469153) (lf 70922862469153)) (node (lf 139104127590573) (lf 6493992592248802672672) (lf 139104127590573) (lf 139104127590573)) (lf 3342667))) (node (node (node (lf 1089541) (lf 1135043453861691459) (lf 1089541) (lf 1089541)) (node (lf 7181033507) (lf 1035937877941076026) (lf 7181033507) (lf 7181033507)) (node (lf 5839151175) (lf 96766150443016) (lf 5839151175) (lf 5839151175)) (node (lf 991351) (lf 8191291214212866113584) (lf 991351) (lf 991351))) (node (node (lf 3556974611) (lf 13423247412) (lf 3556974611) (lf 3556974611)) (node (lf 106114751783085) (lf 103366106611720) (lf 106114751783085) (lf 106114751783085)) (node (lf 70925010329693) (lf 8707655913298387664908) (lf 70925010329693) (lf 70925010329693)) (lf 70926889590881)) (node (node (lf 121508719730843) (lf 9371702677753190219800) (lf 121508719730843) (lf 121508719730843)) (node (lf 16711622809) (lf 1112518861070893088) (lf 16711622809) (lf 16711622809)) (node (lf 108203214782563847118798886) (lf 140747018862606) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277089)) (node (node (lf 55528894341157) (lf 8265006128515753967656) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197630113) (lf 17181335680) (lf 141300197630113) (lf 141300197630113)) (node (lf 17114734831) (lf 12617777184) (lf 17114734831) (lf 17114734831)) (lf 3211615))) (node (node (node (lf 4764917767) (lf 95667980976156) (lf 4764917767) (lf 4764917767)) (node (lf 59926403915789) (lf 131955758268502) (lf 59926403915789) (lf 59926403915789)) (node (lf 1549304248956272664) (lf 130851011411976) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 1121531563521933496) (lf 122059079008326) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14429708439) (lf 139650862661696) (lf 14429708439) (lf 14429708439)) (node (lf 434227) (lf 806229005090111500) (lf 434227) (lf 434227)) (node (lf 8657838113) (lf 8560181039900245147660) (lf 8657838113) (lf 8657838113)) (lf 141304224686273)) (node (node (lf 88521357615247) (lf 1080980469002698776) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557138589) (lf 1153019921904435236) (lf 106115557138589) (lf 106115557138589)) (node (lf 1621361843598311464) (lf 96767358402586) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3244337)) (node (node (lf 8412526040113757855876) (lf 9298167911833444024360) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 128107132035271) (lf 1153049059969204328) (lf 128107132035271) (lf 128107132035271)) (node (lf 141303419347153) (lf 8707800039481580060704) (lf 141303419347153) (lf 141303419347153)) (lf 3162479))) (node (node (node (lf 110512261243017) (lf 16107421726) (lf 110512261243017) (lf 110512261243017)) (node (lf 1433647) (lf 1135039061720793172) (lf 1433647) (lf 1433647)) (node (lf 68725718556701) (lf 5682236762817187397644) (lf 68725718556701) (lf 68725718556701)) (node (lf 14020102025499227619420) (lf 127558247841886) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 101165338640520) (lf 123159664394326) (lf 101165338640520) (lf 101165338640520)) (node (lf 93696104730989123072213014) (lf 1071933684510515212) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1153045214430625952) (lf 9445777877827245113356) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3383707)) (node (node (lf 35736342732825) (lf 1080987066340999196) (lf 35736342732825) (lf 35736342732825)) (node (lf 4228243487) (lf 108864269082694) (lf 4228243487) (lf 4228243487)) (node (lf 8855486620552901755048) (lf 7674737332057157451802) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3522875)) (node (node (lf 31338833158153) (lf 9371909854331165917228) (lf 31338833158153) (lf 31338833158153)) (node (lf 1827015) (lf 8781280757807751200776) (lf 1827015) (lf 1827015)) (node (lf 2007251) (lf 990895283121127460) (lf 2007251) (lf 2007251)) (lf 3473785)))) (node (node (node (node (lf 548871) (lf 774704902311346204) (lf 548871) (lf 548871)) (node (lf 128104984289417) (lf 1080987067548958766) (lf 128104984289417) (lf 128104984289417)) (node (lf 14295916691) (lf 87970057289736) (lf 14295916691) (lf 14295916691)) (node (lf 8389566517) (lf 108863462883376) (lf 8389566517) (lf 8389566517))) (node (node (lf 148437156880390) (lf 16107536428) (lf 148437156880390) (lf 148437156880390)) (node (lf 8781505959783715618958) (lf 1144052859924365436) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232909938719) (lf 7305649320498383061004) (lf 52232909938719) (lf 52232909938719)) (node (lf 9445881521099734106334) (lf 9445732879214366670928) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1946378253) (lf 138555109113976) (lf 1946378253) (lf 1946378253)) (node (lf 8120705081) (lf 103366106759194) (lf 8120705081) (lf 8120705081)) (node (lf 134705812644005) (lf 7674638246268285353998) (lf 134705812644005) (lf 134705812644005)) (lf 3195157)) (node (node (lf 1008911880453062808) (lf 9371729708147047514152) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 106115691421873) (lf 15570108467) (lf 106115691421873) (lf 106115691421873)) (node (lf 138554573168812) (lf 8117306070738196004896) (lf 138554573168812) (lf 138554573168812)) (lf 3260753))) (node (node (node (lf 106501) (lf 92369177608216) (lf 106501) (lf 106501)) (node (lf 1342130966965354530) (lf 9150593972437638709312) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1108007568553951430) (lf 8191147077034557440008) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2040055) (lf 8781650074967428808752) (lf 2040055) (lf 2040055))) (node (node (lf 10182981046451145162756) (lf 123157785346106) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 132504104607919) (lf 936847137911209992) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510338081) (lf 990895281510514700) (lf 6510338081) (lf 6510338081)) (lf 14167680482238421467232)) (node (node (lf 121508719730829) (lf 1080958478769815576) (lf 121508719730829) (lf 121508719730829)) (node (lf 105016045559963) (lf 12013830180) (lf 105016045559963) (lf 105016045559963)) (node (lf 128108608413863) (lf 9445624756539425865742) (lf 128108608413863) (lf 128108608413863)) (lf 3326245)) (node (node (lf 99517413499043) (lf 1026930677478359080) (lf 99517413499043) (lf 99517413499043)) (node (lf 9445602264933595480224) (lf 1044943977214443590) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 141303419363565) (lf 120957017227296) (lf 141303419363565) (lf 141303419363565)) (lf 3514795))) (node (node (node (lf 11208302727) (lf 125354795368476) (lf 11208302727) (lf 11208302727)) (node (lf 103915728511117) (lf 1035953272043389028) (lf 103915728511117) (lf 103915728511117)) (node (lf 8255152219) (lf 8117504215927661133832) (lf 8255152219) (lf 8255152219)) (node (lf 8523833435) (lf 140750776959046) (lf 8523833435) (lf 8523833435))) (node (node (lf 18143619768329) (lf 15302459492) (lf 18143619768329) (lf 18143619768329)) (node (lf 1482931) (lf 806241099718197260) (lf 1482931) (lf 1482931)) (node (lf 123710025212065) (lf 8191291194421656813580) (lf 123710025212065) (lf 123710025212065)) (lf 141303419248833)) (node (node (lf 105014166282383) (lf 900812294920142876) (lf 105014166282383) (lf 105014166282383)) (node (lf 7084401006900703232156) (lf 11812134960) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 132506789404873) (lf 891816090647707674) (lf 132506789404873) (lf 132506789404873)) (lf 3424565)) (node (node (lf 11745435815) (lf 9298275998224501112872) (lf 11745435815) (lf 11745435815)) (node (lf 127557309112518) (lf 1153052358504087662) (lf 127557309112518) (lf 127557309112518)) (node (lf 141303419314353) (lf 8781641058972081029152) (lf 141303419314353) (lf 141303419314353)) (lf 3309935))) (node (node (node (lf 7379454317793297612932) (lf 95668786282536) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61026184060943) (lf 9150593984532266614870) (lf 61026184060943) (lf 61026184060943)) (node (lf 12839492372788973043740) (lf 7305550241306580729868) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224653533) (lf 129757942218856) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 32437673631771) (lf 139652339056726) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515671) (lf 806232303759261710) (lf 1515671) (lf 1515671)) (node (lf 15504007331) (lf 8559982882616152113166) (lf 15504007331) (lf 15504007331)) (lf 3260681)) (node (node (lf 10625756967207516225564) (lf 8264916051025648255006) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953575599) (lf 130854501638254) (lf 12953575599) (lf 12953575599)) (node (lf 893035) (lf 8560280126788628873242) (lf 893035) (lf 893035)) (lf 3440961)) (node (node (lf 89464347826477860678582308) (lf 9371972904725949218860) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1826959) (lf 846754804398145544) (lf 1826959) (lf 1826959)) (node (lf 2023635) (lf 120957285662756) (lf 2023635) (lf 2023635)) (lf 3391869)))) (node (node (node (node (lf 9518817198302440767492) (lf 1116985074618228776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8560081976655523119240) (lf 9150620984139798331438) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 761941) (lf 8781370829800298774536) (lf 761941) (lf 761941)) (node (lf 16712114389) (lf 127555160834096) (lf 16712114389) (lf 16712114389))) (node (node (lf 95668115988614) (lf 13423198254) (lf 95668115988614) (lf 95668115988614)) (node (lf 35737416622121) (lf 806221308240166920) (lf 35737416622121) (lf 35737416622121)) (node (lf 12913153249393756520478) (lf 8707601870102859120652) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 9408965512754617893054) (lf 9445732885811436437596) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6241394717) (lf 7822122132363240767512) (lf 6241394717) (lf 6241394717)) (node (lf 12416622761) (lf 1112511164086730778) (lf 12416622761) (lf 12416622761)) (node (lf 1062977070778040484) (lf 1071960074937548814) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3195163)) (node (node (lf 811043) (lf 9150395800859894513704) (lf 811043) (lf 811043)) (node (lf 141300197744801) (lf 15838576691) (lf 141300197744801) (lf 141300197744801)) (node (lf 61030076833839) (lf 96767761055776) (lf 61030076833839) (lf 61030076833839)) (lf 3227993))) (node (node (node (lf 11074084997) (lf 116558433779736) (lf 11074084997) (lf 11074084997)) (node (lf 3288702989) (lf 1135039060378615872) (lf 3288702989) (lf 3288702989)) (node (lf 9076798001593970114710) (lf 990895281242079240) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8658034793) (lf 14899707998) (lf 8658034793) (lf 8658034793))) (node (node (lf 2080579607) (lf 138550948364346) (lf 2080579607) (lf 2080579607)) (node (lf 132504104607913) (lf 1044909887320383496) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510321745) (lf 120955675049996) (lf 6510321745) (lf 6510321745)) (lf 141304358969585)) (node (node (lf 18144022454287) (lf 7084333434206809341976) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115557187765) (lf 936847139790258212) (lf 106115557187765) (lf 106115557187765)) (node (lf 9076843046387410583718) (lf 8560280120191559106574) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3162411)) (node (node (lf 99517413499013) (lf 7896161319033439420456) (lf 99517413499013) (lf 99517413499013)) (node (lf 680003) (lf 1062963873282097232) (lf 680003) (lf 680003)) (node (lf 132507192074449) (lf 130852622024736) (lf 132507192074449) (lf 132507192074449)) (lf 3408231))) (node (node (node (lf 1188963496369373188) (lf 92369580261406) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 130304812884133) (lf 1117019164847833190) (lf 130304812884133) (lf 130304812884133)) (node (lf 6376087579) (lf 8781587002582412951560) (lf 6376087579) (lf 6376087579)) (node (lf 16980598971) (lf 129756331606096) (lf 16980598971) (lf 16980598971))) (node (node (lf 204809) (lf 16913072252) (lf 204809) (lf 204809)) (node (lf 1482805) (lf 9396215820) (lf 1482805) (lf 1482805)) (node (lf 141302345474257) (lf 8707854071681992327180) (lf 141302345474257) (lf 141302345474257)) (lf 9482770504547611443392)) (node (node (lf 8191210140627843104910) (lf 6420241642551826022428) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9298010295745849426076) (lf 999897535378866224) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 132506789388457) (lf 108861986488346) (lf 132506789388457) (lf 132506789388457)) (lf 3408183)) (node (node (lf 11745419399) (lf 8412499018511429255212) (lf 11745419399) (lf 11745419399)) (node (lf 127557309112456) (lf 6051162634893771505672) (lf 127557309112456) (lf 127557309112456)) (node (lf 8892402629997261095088) (lf 9445732852826087604256) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 3391859))) (node (node (node (lf 147336437276676) (lf 123156577386536) (lf 147336437276676) (lf 147336437276676)) (node (lf 7449468943) (lf 1117024664016584800) (lf 7449468943) (lf 7449468943)) (node (lf 123160135106716) (lf 8559928838321111941132) (lf 123160135106716) (lf 123160135106716)) (node (lf 139104664395965) (lf 140753327095916) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10404224882845128286226) (lf 136354475212896) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1466519) (lf 9529876494) (lf 1466519) (lf 1466519)) (node (lf 59930430971941) (lf 7305631307199385174030) (lf 59930430971941) (lf 59930430971941)) (lf 3195149)) (node (node (lf 123705863954589) (lf 6420241649148895789096) (lf 123705863954589) (lf 123705863954589)) (node (lf 12819325087) (lf 16577511494) (lf 12819325087) (lf 12819325087)) (node (lf 1941613) (lf 8707863086577828479002) (lf 1941613) (lf 1941613)) (lf 3227975)) (node (node (lf 97318121824421) (lf 8265006131814288850990) (lf 97318121824421) (lf 97318121824421)) (node (lf 22549364817) (lf 8559928836122088685576) (lf 22549364817) (lf 22549364817)) (node (lf 2056371) (lf 130852890460196) (lf 2056371) (lf 2056371)) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 1008922871206674499) (lf 1204359) (lf 1204359)) (node (lf 3154485283) (lf 1144046258425413678) (lf 3154485283) (lf 3154485283)) (node (lf 16376307922) (lf 7674584199774221926408) (lf 16376307922) (lf 16376307922)) (node (lf 16443547861) (lf 8117459201921619902512) (lf 16443547861) (lf 16443547861))) (node (node (lf 14161207443) (lf 126455514972206) (lf 14161207443) (lf 14161207443)) (node (lf 1369129474381430828) (lf 738665109102297096) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1144037465621446814) (lf 7674638245168773726220) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 70927023841345)) (node (node (lf 103914654638235) (lf 7084306412609045069848) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953526425) (lf 16577200160) (lf 12953526425) (lf 12953526425)) (node (lf 1892455) (lf 122055320911886) (lf 1892455) (lf 1892455)) (lf 3440927)) (node (node (lf 1351717) (lf 8264979106917989695528) (lf 1351717) (lf 1351717)) (node (lf 141300197728433) (lf 15972810803) (lf 141300197728433) (lf 141300197728433)) (node (lf 1648378493627318318) (lf 8191147090228696973344) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 3244381))) (node (node (node (lf 4764803079) (lf 139648178307096) (lf 4764803079) (lf 4764803079)) (node (lf 7315234829) (lf 131955624050772) (lf 7315234829) (lf 7315234829)) (node (lf 6510272537) (lf 120955406614536) (lf 6510272537) (lf 6510272537)) (node (lf 141303956185273) (lf 17181409408) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10671562903) (lf 126456722931776) (lf 10671562903) (lf 10671562903)) (node (lf 1080969475564880044) (lf 1062947927477813256) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 53332555735073) (lf 130851279847436) (lf 53332555735073) (lf 53332555735073)) (lf 141304224751857)) (node (node (lf 52229017165839) (lf 131954818351128) (lf 52229017165839) (lf 52229017165839)) (node (lf 139100906021045) (lf 1044933530847346724) (lf 139100906021045) (lf 139100906021045)) (node (lf 66527500755045) (lf 90170288537626) (lf 66527500755045) (lf 66527500755045)) (lf 3326251)) (node (node (lf 8412526040113757855906) (lf 8412679160297501147176) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1468220762288046086) (lf 1071978769118249054) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 132507191877809) (lf 8707755003485306273824) (lf 132507191877809) (lf 132507191877809)) (lf 3178861))) (node (node (node (lf 92919001325703) (lf 116558836432926) (lf 92919001325703) (lf 92919001325703)) (node (lf 1062946280693858444) (lf 9150593983432754987092) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 68725718605853) (lf 9445732839631948070920) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732019293) (lf 127558113624156) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 101715631349897) (lf 125358553464916) (lf 101715631349897) (lf 101715631349897)) (node (lf 1098981675520925874) (lf 990890333708189708) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1153045214564942032) (lf 8781650055176219508748) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3227907)) (node (node (lf 18144022470681) (lf 1026930676673052700) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523358271) (lf 1540147) (lf 8523358271) (lf 8523358271)) (node (lf 136905372803273) (lf 127553684439066) (lf 136905372803273) (lf 136905372803273)) (lf 3359035)) (node (node (lf 1384489) (lf 1008916279237279788) (lf 1384489) (lf 1384489)) (node (lf 1712327) (lf 8117197971152999383048) (lf 1712327) (lf 1712327)) (node (lf 111830139851395718072385586) (lf 8117360116132747804708) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3375481))) (node (node (node (lf 94568470126724) (lf 136350717116456) (lf 94568470126724) (lf 94568470126724)) (node (lf 97318524477583) (lf 9372063005305799114848) (lf 97318524477583) (lf 97318524477583)) (node (lf 1826911) (lf 846761401736445964) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345000124) (lf 8191345269503022563398) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86871888846994) (lf 16107995236) (lf 86871888846994) (lf 86871888846994)) (node (lf 1368215) (lf 936847138313863182) (lf 1368215) (lf 1368215)) (node (lf 13134568226422340206628) (lf 846766899428884494) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3326221)) (node (node (lf 123705863938201) (lf 6641611585233067819048) (lf 123705863938201) (lf 123705863938201)) (node (lf 17114325151) (lf 16577593424) (lf 17114325151) (lf 17114325151)) (node (lf 1639378441399517228) (lf 9445777885523826507802) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3162443)) (node (node (lf 128104447402121) (lf 9298023799943902789678) (lf 128104447402121) (lf 128104447402121)) (node (lf 22549364817) (lf 84671522357256) (lf 22549364817) (lf 22549364817)) (node (lf 9224480056518695862450) (lf 8117504231320823922724) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3211649))))) (node (node (node (node (node (lf 548869) (lf 15033172035) (lf 548869) (lf 548869)) (node (lf 128104447385737) (lf 8265096203806836424750) (lf 128104447385737) (lf 128104447385737)) (node (lf 131956429430984) (lf 9445426594857286320136) (lf 131956429430984) (lf 131956429430984)) (node (lf 8121131061) (lf 9445732855025110859812) (lf 8121131061) (lf 8121131061))) (node (node (lf 1171471) (lf 123156845821996) (lf 1171471) (lf 1171471)) (node (lf 1071961176731410598) (lf 1144046262183510118) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 53332690001951) (lf 7674566187574735667212) (lf 53332690001951) (lf 53332690001951)) (node (lf 115457138711704186634747966) (lf 9445723872015111913552) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 2214830107) (lf 16644964472) (lf 2214830107) (lf 2214830107)) (node (lf 3825639465) (lf 1153019920428040206) (lf 3825639465) (lf 3825639465)) (node (lf 130307497681061) (lf 9445471634152094990350) (lf 130307497681061) (lf 130307497681061)) (lf 3293455)) (node (node (lf 8265006124671624773784) (lf 8486285992607378423848) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 11806492703664705568800) (lf 14898937907) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 138554573168868) (lf 846766900636844064) (lf 138554573168868) (lf 138554573168868)) (lf 3178833))) (node (node (node (lf 872488965) (lf 1144050653250650179) (lf 872488965) (lf 872488965)) (node (lf 1342104577880981538) (lf 9150539925943575281722) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 6376054855) (lf 7305703361494888349704) (lf 6376054855) (lf 6376054855)) (node (lf 1040503) (lf 8560226095687728234544) (lf 1040503) (lf 1040503))) (node (node (lf 5704458259) (lf 126455917625396) (lf 5704458259) (lf 5704458259)) (node (lf 132503030849709) (lf 9127223304) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332690051105) (lf 8781442889593360089100) (lf 53332690051105) (lf 53332690051105)) (lf 70926889590849)) (node (node (lf 103914654638221) (lf 6420241640352802766872) (lf 103914654638221) (lf 103914654638221)) (node (lf 9150449853405299277976) (lf 806241101328810020) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 108203214755541699262988326) (lf 8117459183229922230286) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3326241)) (node (node (lf 88253503491431971867082756) (lf 9150449844055423057960) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7121298999747529801888) (lf 17181892736) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 17114718383) (lf 1071960076145508384) (lf 17114718383) (lf 17114718383)) (lf 3277151))) (node (node (node (lf 4765048839) (lf 13423050780) (lf 4765048839) (lf 4765048839)) (node (lf 103915728511141) (lf 1117010368754810966) (lf 103915728511141) (lf 103915728511141)) (node (lf 1549304248956256280) (lf 140746616209416) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 1153058410315186360) (lf 127556637229126) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 7895918115861830975622) (lf 14228717652) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 483379) (lf 1112473779751305228) (lf 483379) (lf 483379)) (node (lf 70925010214945) (lf 8707754992490189996044) (lf 70925010214945) (lf 70925010214945)) (lf 141303956250849)) (node (node (lf 105014166282395) (lf 6346436651858344083484) (lf 105014166282395) (lf 105014166282395)) (node (lf 139101174472885) (lf 103366106939440) (lf 139101174472885) (lf 139101174472885)) (node (lf 1621361843598295080) (lf 7305703371390492999706) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3309873)) (node (node (lf 3154452519) (lf 1080989266169593896) (lf 3154452519) (lf 3154452519)) (node (lf 114912455614601) (lf 1071986465699643500) (lf 114912455614601) (lf 114912455614601)) (node (lf 141303419347121) (lf 8191345248612301635616) (lf 141303419347121) (lf 141303419347121)) (lf 3211631))) (node (node (node (lf 756688309476966532) (lf 136350046027806) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 4228259887) (lf 8412724221582542372950) (lf 4228259887) (lf 4228259887)) (node (lf 12839492374438441861204) (lf 6051171644292049518604) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139105067180253) (lf 129757271130206) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 828750302635278472) (lf 125358687682646) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1515699) (lf 1071955127001006092) (lf 1515699) (lf 1515699)) (node (lf 6913040483) (lf 9445804899425009385484) (lf 6913040483) (lf 6913040483)) (lf 3178761)) (node (node (lf 10625612834976808796184) (lf 7822176178857304195102) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8523341871) (lf 120958896988252) (lf 8523341871) (lf 8523341871)) (node (lf 9150666052579047833768) (lf 8560181047596826542106) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3350935)) (node (node (lf 57727112224777) (lf 1080987067414741036) (lf 57727112224777) (lf 57727112224777)) (node (lf 1958087) (lf 9445363544462503018504) (lf 1958087) (lf 1958087)) (node (lf 2007219) (lf 1071960076413943844) (lf 2007219) (lf 2007219)) (lf 3187075)))) (node (node (node (node (lf 286739) (lf 954848888547205148) (lf 286739) (lf 286739)) (node (lf 128105521160329) (lf 8486529190285791756334) (lf 128105521160329) (lf 128105521160329)) (node (lf 14430134419) (lf 7305631303900850290696) (lf 14430134419) (lf 14430134419)) (node (lf 7852564565) (lf 114361021104176) (lf 7852564565) (lf 7852564565))) (node (node (lf 148437157003279) (lf 136350985551916) (lf 148437157003279) (lf 148437157003279)) (node (lf 1071961176664227982) (lf 98418102820912) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 69825364451359) (lf 7674584201973245181964) (lf 69825364451359) (lf 69825364451359)) (node (lf 9445881521099734106302) (lf 8781713142954398154832) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6241361947) (lf 139654620758136) (lf 6241361947) (lf 6241361947)) (node (lf 3825541145) (lf 12013748250) (lf 3825541145) (lf 3825541145)) (node (lf 134706081079461) (lf 8560081961807954444302) (lf 134706081079461) (lf 134706081079461)) (lf 3227925)) (node (node (lf 1335331) (lf 6862999535715749363752) (lf 1335331) (lf 1335331)) (node (lf 106115691421857) (lf 15570722920) (lf 106115691421857) (lf 106115691421857)) (node (lf 138554371768492) (lf 8191093047033168429088) (lf 138554371768492) (lf 138554371768492)) (lf 3293521))) (node (node (node (lf 2483134469) (lf 95667712540696) (lf 2483134469) (lf 2483134469)) (node (lf 1342130966965370914) (lf 9298167925027583557696) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1108007568553951382) (lf 8560081958509419560968) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2089207) (lf 13289095238) (lf 2089207) (lf 2089207))) (node (node (lf 10182981059645553180690) (lf 125356808634426) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 106114751766697) (lf 990890333439754248) (lf 106114751766697) (lf 106114751766697)) (node (lf 70925010329681) (lf 1044938477039058956) (lf 70925010329681) (lf 70925010329681)) (lf 14167680482238152835136)) (node (node (lf 990879889489084556) (lf 9150359763266782461976) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 855787295844221082) (lf 11006828580) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 131407143297191) (lf 8560226076996030562318) (lf 131407143297191) (lf 131407143297191)) (lf 3375401)) (node (node (lf 125906229436579) (lf 1035937876733116456) (lf 125906229436579) (lf 125906229436579)) (node (lf 9445602264933327044768) (lf 1062958375723958342) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 132507192107217) (lf 122056528871456) (lf 132507192107217) (lf 132507192107217)) (lf 3375461))) (node (node (node (lf 13355786375) (lf 16107405340) (lf 13355786375) (lf 13355786375)) (node (lf 130304812916909) (lf 131956697792612) (lf 130304812916909) (lf 130304812916909)) (node (lf 6241869851) (lf 8191291192222633558024) (lf 6241869851) (lf 6241869851)) (node (lf 8523833403) (lf 120960238452816) (lf 8523833403) (lf 8523833403))) (node (node (lf 2214797321) (lf 15436677222) (lf 2214797321) (lf 2214797321)) (node (lf 1532083) (lf 103366106644492) (lf 1532083) (lf 1532083)) (node (lf 141302345490641) (lf 9445669791436188024844) (lf 141302345490641) (lf 141302345490641)) (lf 9482770506747171700928)) (node (node (lf 122606218076303) (lf 7822176177757792567324) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298023808194401697964) (lf 891811144321777712) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 132506789404841) (lf 990895282450038810) (lf 132506789404841) (lf 132506789404841)) (lf 3473717)) (node (node (lf 15503532199) (lf 9372062974519473537064) (lf 15503532199) (lf 15503532199)) (node (lf 114362699792520) (lf 5239505895649074839560) (lf 114362699792520) (lf 114362699792520)) (node (lf 132506789224625) (lf 9445723845626832846880) (lf 132506789224625) (lf 132506789224625)) (lf 3342703))) (node (node (node (lf 900812294652502150) (lf 105564391079976) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3154436111) (lf 9371954913417183887446) (lf 3154436111) (lf 3154436111)) (node (lf 12839492374438441811996) (lf 7674485122781442850828) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304224653501) (lf 130857453863016) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 50031738724379) (lf 125359358771296) (lf 50031738724379) (lf 50031738724379)) (node (lf 2023609) (lf 806234502782550030) (lf 2023609) (lf 2023609)) (node (lf 126459139874978) (lf 6493974567954688507918) (lf 126459139874978) (lf 126459139874978)) (lf 3293449)) (node (node (lf 10625756967207516225560) (lf 9150539910550412492830) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953575583) (lf 13288128563) (lf 12953575583) (lf 12953575583)) (node (lf 8255299691) (lf 8707854079378573721626) (lf 8255299691) (lf 8255299691)) (lf 3547567)) (node (node (lf 89464347790445215167578120) (lf 7084360467899201519662) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1958031) (lf 78074452492296) (lf 1958031) (lf 1958031)) (node (lf 2023603) (lf 122056797306916) (lf 2023603) (lf 2023603)) (lf 3416479)))) (node (node (node (node (lf 1106053) (lf 1134999473396146216) (lf 1106053) (lf 1106053)) (node (lf 8560118005452542083208) (lf 9298194936729743179822) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 958549) (lf 6493992579054663139336) (lf 958549) (lf 958549)) (node (lf 16712114357) (lf 129754184122416) (lf 16712114357) (lf 16712114357))) (node (node (lf 1204243) (lf 116559910174766) (lf 1204243) (lf 1204243)) (node (lf 35737416605737) (lf 630578722608611336) (lf 35737416605737) (lf 35737416605737)) (node (lf 12913288357932669026334) (lf 8781388846397831544844) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 2105473) (lf 8781695135152958406748) (lf 2105473) (lf 2105473))) (node (node (lf 51129505521677) (lf 6346391613663047041048) (lf 51129505521677) (lf 51129505521677)) (node (lf 12416622745) (lf 1062947928685772826) (lf 12416622745) (lf 12416622745)) (node (lf 1099005867797004452) (lf 108861181181966) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3244315)) (node (node (lf 11208532131) (lf 9371756729744811786280) (lf 11208532131) (lf 11208532131)) (node (lf 106115557171377) (lf 15839158380) (lf 106115557171377) (lf 106115557171377)) (node (lf 69826438324271) (lf 7305703374689027883040) (lf 69826438324271) (lf 69826438324271)) (lf 3277145))) (node (node (node (lf 11074117765) (lf 123155503644696) (lf 11074117765) (lf 11074117765)) (node (lf 7315267629) (lf 963886881912307796) (lf 7315267629) (lf 7315267629)) (node (lf 6510272597) (lf 1044938476770623496) (lf 6510272597) (lf 6510272597)) (node (lf 113643749955258445950943288) (lf 15570796648) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5838675991) (lf 13423345728) (lf 5838675991) (lf 5838675991)) (node (lf 864788446912544936) (lf 1044933528968298504) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8657838173) (lf 122055186694156) (lf 8657838173) (lf 8657838173)) (lf 141304358969569)) (node (node (lf 52229017165851) (lf 8264925054926368129048) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557187757) (lf 1112503468176310308) (lf 106115557187757) (lf 106115557187757)) (node (lf 9076870068535266164902) (lf 8707854072781503954958) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195179)) (node (node (lf 125906229502117) (lf 8265096200508301541416) (lf 125906229502117) (lf 125906229502117)) (node (lf 811075) (lf 1071971072536854608) (lf 811075) (lf 811075)) (node (lf 132507192074417) (lf 140748226822176) (lf 132507192074417) (lf 132507192074417)) (lf 3457383))) (node (node (node (lf 1188972292462395396) (lf 94568603549726) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 130303739076749) (lf 136355549610104) (lf 130303739076749) (lf 130303739076749)) (node (lf 1810525) (lf 8560280116893024223240) (lf 1810525) (lf 1810525)) (node (lf 17114816699) (lf 130855843250256) (lf 17114816699) (lf 17114816699))) (node (node (lf 31338296188937) (lf 17047289982) (lf 31338296188937) (lf 31338296188937)) (node (lf 11363716797751741530148) (lf 16577036300) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 123709890896033) (lf 8781641047976964751372) (lf 123709890896033) (lf 123709890896033)) (lf 9482761497348356702400)) (node (node (lf 8191210140627843072142) (lf 900814493943431196) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9298023808193998979228) (lf 1044933531652653104) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 136904835899593) (lf 114359544709146) (lf 136904835899593) (lf 136904835899593)) (lf 3424567)) (node (node (lf 15503581351) (lf 8486285994806401679404) (lf 15503581351) (lf 15503581351)) (node (lf 876611) (lf 6493884492663606050824) (lf 876611) (lf 876611)) (node (lf 9445818464107209818288) (lf 96768029491236) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3473779))) (node (node (node (lf 147337511018500) (lf 125355600674856) (lf 147337511018500) (lf 147337511018500)) (node (lf 61026049777679) (lf 1135039062526099552) (lf 61026049777679) (lf 61026049777679)) (node (lf 1135030266232471708) (lf 8707502790911056789516) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139104127525053) (lf 140753461313646) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10404368998033204142098) (lf 138553498501216) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1564839) (lf 12013649934) (lf 1564839) (lf 1564839)) (node (lf 64328745918501) (lf 7674566188674247294990) (lf 64328745918501) (lf 64328745918501)) (lf 3244301)) (node (node (lf 106113677910169) (lf 7084324435803647606824) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114325179) (lf 13959299123) (lf 17114325179) (lf 17114325179)) (node (lf 68726792478765) (lf 8781650062872800903194) (lf 68726792478765) (lf 68726792478765)) (lf 3260743)) (node (node (lf 92919941079177) (lf 8412580084404233699374) (lf 92919941079177) (lf 92919941079177)) (node (lf 22549364817) (lf 8707502788712033533960) (lf 22549364817) (lf 22549364817)) (node (lf 1859795) (lf 140748495257636) (lf 1859795) (lf 1859795)) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 131955623100483) (lf 1335431) (lf 1335431)) (node (lf 3959808045) (lf 9298276001523035996206) (lf 3959808045) (lf 3959808045)) (node (lf 134155184283858) (lf 8117306057544056471560) (lf 134155184283858) (lf 134155184283858)) (node (lf 16443547829) (lf 8191246178216592326704) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161240211) (lf 16107552814) (lf 14161240211) (lf 14161240211)) (node (lf 1369129474381430824) (lf 806234502379896840) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1843297) (lf 8117360102938608271372) (lf 1843297) (lf 1843297)) (lf 70927023808609)) (node (node (lf 121506840682651) (lf 8412471985918548705304) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711688377) (lf 891811143248035872) (lf 16711688377) (lf 16711688377)) (node (lf 61029942616135) (lf 127552879132686) (lf 61029942616135) (lf 61029942616135)) (lf 3490079)) (node (node (lf 29140078370853) (lf 9150422822457658785832) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197728417) (lf 15973376110) (lf 141300197728417) (lf 141300197728417)) (node (lf 1648386740300103726) (lf 8560081971703559094304) (lf 1648386740300103726) (lf 1648386740300103726)) (lf 3277149))) (node (node (node (lf 1543626759) (lf 86871887822876) (lf 1543626759) (lf 1543626759)) (node (lf 26941055082509) (lf 1117009269243183188) (lf 26941055082509) (lf 26941055082509)) (node (lf 8120967253) (lf 122054918258696) (lf 8120967253) (lf 8120967253)) (node (lf 1153058410315284712) (lf 1044943977818423366) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10268893319) (lf 16107700288) (lf 10268893319) (lf 10268893319)) (node (lf 1080969475564880040) (lf 1071955126732570632) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 70925010313249) (lf 140746884644876) (lf 70925010313249) (lf 70925010313249)) (lf 141304224751841)) (node (node (lf 52228882915343) (lf 1117002668952191000) (lf 52228882915343) (lf 52228882915343)) (node (lf 103916399599773) (lf 1112516662316040228) (lf 103916399599773) (lf 103916399599773)) (node (lf 57731273498665) (lf 7305649328194964455450) (lf 57731273498665) (lf 57731273498665)) (lf 3440943)) (node (node (lf 8412490009117514285188) (lf 1080981569588084776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1468229558381068294) (lf 1153057309192093790) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 141303419347177) (lf 8117504229121800667168) (lf 141303419347177) (lf 141303419347177)) (lf 3195245))) (node (node (node (lf 110511187370119) (lf 117658348077086) (lf 110511187370119) (lf 110511187370119)) (node (lf 1062952877965025420) (lf 1080989269122383956) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 68725987057749) (lf 8707908112678497615880) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889492573) (lf 129757136912476) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 828750302635278472) (lf 16107864148) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1098979476296319140) (lf 1044933529236733964) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1013431976714698912) (lf 9445732841830971326476) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3318163)) (node (node (lf 35736342749213) (lf 8265096193911231774748) (lf 35736342749213) (lf 35736342749213)) (node (lf 4228341807) (lf 1540275) (lf 4228341807) (lf 4228341807)) (node (lf 136905372803241) (lf 129752707727386) (lf 136905372803241) (lf 136905372803241)) (lf 3391803)) (node (node (lf 31339370061861) (lf 1026930677746794540) (lf 31339370061861) (lf 31339370061861)) (node (lf 1827025) (lf 8190984947447971807240) (lf 1827025) (lf 1827025)) (node (lf 2023669) (lf 8707655926492527198244) (lf 2023669) (lf 2023669)) (lf 3408249))) (node (node (node (lf 10470137988) (lf 95669054717996) (lf 10470137988) (lf 10470137988)) (node (lf 131403519221927) (lf 9372081019704308629600) (lf 131403519221927) (lf 131403519221927)) (node (lf 53332690034775) (lf 84671790792716) (lf 53332690034775) (lf 53332690034775)) (node (lf 9445872513899808129212) (lf 8560280150977884684358) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 102265185861787) (lf 136354743648356) (lf 102265185861787) (lf 102265185861787)) (node (lf 2023591) (lf 999897533097164814) (lf 2023591) (lf 2023591)) (node (lf 13134604255219359170596) (lf 90169483231246) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3162383)) (node (node (lf 123708011454621) (lf 6862972514117985091624) (lf 123708011454621) (lf 123708011454621)) (node (lf 1581121) (lf 14764703795) (lf 1581121) (lf 1581121)) (node (lf 139104396091621) (lf 8781713113267584204826) (lf 139104396091621) (lf 139104396091621)) (lf 3195211)) (node (node (lf 97318121808009) (lf 9371810776238875213870) (lf 97318121808009) (lf 97318121808009)) (node (lf 22549364817) (lf 8191047997842755108872) (lf 22549364817) (lf 22549364817)) (node (lf 2007157) (lf 8191291207615796346916) (lf 2007157) (lf 2007157)) (lf 3309953))))))
set_option maxRecDepth 524288 in
private def p33570 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fa43b94ff784fa076a7fac14501fa062400e809b07220e8404a827d06051f363d487cc9fe71a142cf46f58fd21bd27f8c3a11fd502de02183b30dd21c043b9805500ae022c04683bd016e0d940e3830e8deb1bd47f741858dd21c0402a808b019204cc0c24feb80963faa7f7c23d00ed3fb61c88283057d3fae02683029fd315ac2cf430f9ee601540f6c30f03d93f9e11e807a9fcb00a47ec4fe382523e7a7f0c0271fbd1bc63b386f09fbf01d437ec6fd0ece1e441fc4fdd8f122da403a4fdb80ea1bd43f486e91fb3035402a4071841a01be037801700e13c2601e8f729d8f00f47e141c585ca17747638754837b071400d81bc8eb7003c07c420f841e0c0a392c2e50ede1d6a38ac7e90e291bb637687248f3711ac0b88f090f353f5e2b4856709d614e231cc6390dad3f563748b698fd21bd25b3cb6716d20c0a7e9c0d901c220ea7e8c0291da13f3e01e8fcd80523f0a7e5ce330cbe38f27e4c3851c793f1e4e689c50d3e27427e2c41501593f0e06c80549f83231445c869f11811d263b387488fab1f542ee47ad803e06fa38fc7ad0e3d3efe278857a8ddb1f2c3764fbd8836237a7ddc41508d13d7605e8f5c9d73042409b84ad1d713ee6068802901593ede06881709f6b3e2c3c447bf8f7e1fa43c44fb38dd21c363f4870c8dd71f6c375805a9f630344056470f8fb61c3a7d7c09901f13eb606a805b8052016a198c2cf06611c4e38987e70e413eae024803300d53ea63c887278ece1c9a7d3c395060618f436b4fa5846e15f27c9c1291f253b0e02b8ec30f7d3e8e01a80dd040601c27d0c65506613e7e019807e9f3b033c0294f9b863a0e9a7ccc4a508d53e5e77087bc9f2b00a402a4f9380fe020c01b825a9f231d9c37e4f8f8f961c927c6c74305391cd639a87e70e813e2e3f4879a886318cc2184f898f123e1e26183fe9f0b12ec1ff4f83898e0ffa7c0c6190cf53dfe26083fe9efb04a403f4f7b804e01da7bcc7470f1d3dde3c483fe8a670bcc2fc85329eeb04ac0c64f73804e015a38cc7cb0e313dc62618c849edf130c6d64f6d83c63b9a7b5cf6700ed0e8e12382b6872b0e541d183029ed30b4c16880229ecf3a942be4f65896a130c6e34ee5804e07a477247478f521d1a7b1c79107ed3a1e7b18e87095212d474a4e879ec63a1c2508e8c9ec712ac26084b71d053d8600c80849ebf00b408980749ebb01ac034832101c53d6e0a5814d06053d6625e83fe9eaf00b403d8ea50af51f063d487c09eab030c2174f038c5e0ddc78146918c5e1a427a9c3410caa19ea7a8c2cd062e0b727a7c0550dff1bfc3f386e69e9b0bb417481589e97133423c4f4980763d1e03b86f50fd21ba402a47858f0a0f6a7a2c0771e870fdc7a0c6fd0ece1e42321c62d0c853c463ed86ea8c8f18b432347f59e221fd279fc57d0e023cf63f487be9d9b18b47664f3b864a3b32195c2c701da0caa79cc2c706553cde17480e29e6b1da43fbc7f70fe93cce31683230c813cc622a813f01ed3cbe17c83ae9e5b026407b4f2b8cee11e2794c0f71e4f3aac3794f25805a01d2791c2fd02a13c863ba87db0e053c7e3d187e70f0d1d363f1874c8ebb1fdc3ae4f1d839e14d278dc5030bf93c0631683231e013c6631685590c813afe3168f008ea3157c3e941ed83da0b9475f872e8dc71b8c3a84f178c5e194c3464f15821e34ea789c2cd068e0c4c30d82dc9e231fdc3ee47338fa21cca787c76d0fc31f8c3f042e1859a0b82786c581038105563a587de82a7054c17c81549e171bd4784c7e90e453c1e30d867c8f6f1f443db47d38c5a185c18c86408dcb1b943e985dc9e0b13ac29a474b8fde1d2a781c6570d211d4e372875305c93c0630886409dff17d41814efd8c3e0b7a16dc2cd05b50b7e16682de9df7385c32f8e109df308e411d8ca49bbf377c11e8c889def15b42be428b8ca61a3a144c28905ee0a2a4dbc0bb01c9076e0cb81da8d03102c20e42d9859a0b6233fc6810bc219fa28dc62d0c262702197c2cf065d145631689b6876318c40e984ed0a6503a628a85e30a35038607482ed01c10eb61d882e907593bd64d589a50d3e269a544c66d0dae11cc19186150c8928ce5198a890d3a2a2a3ddc61d0a211b7e36f87ba9de7095c778c03701013bbe17b83a88e7f0c7c323427b84f60b9439f87e30ead3bae31683230c8d108677582f90d25106e20d85e508413bb612480809dd718bc21785f30d19086e0e78536842b0854175821a93830c8c32249b9864a191a4dbc3250c8926d64da89c1138610dc4dc49b5936a26ec21c89b6936b10ec21f89b49dd3184c31f4ee7805e08fc772c0771dc70a6c37a87e90e853b863f3873487570c4c1d54edf8df21e7e3e5879e9dbb00ac0f380568e771b7c39d4edb8636084239bc7e90e6d3b660218ed784da023276ac08d1d4f3a9c39b4ed383c23b4601e80569d9f15c413582289d9b18443214ecb803e006c764c20d00d53b1e3f787d48ee31f9c3b84ec58e523b0e3f486e89d8315b42bd4ebf8fee1d4a75ec36d051d3aee0ff806a9d73033c0b44eb78e6a1f9c3794eb580860232759c20700d53ac63798eaf8fce1bfa756c0db06053aae3f387129d531c54753c7e90e013a963e087a90df51cae3ed872a9d4713d42bd4ea18c62073c1814e9f83ae14e24e5ca850a7e272a74ec20b03f60c0a74dc4e70a49) (ReplayFast.packedGroup 6 0xdde32b83770d1d449680981a70e05448e76a852ea243048c03f511f84a20202376c6ed02d1447613a904ca1e704f425390f2a23700f4014902520c63f0a88cc79f07b5445e79e9110a22b14bc7538eb4a1df00a401d8fc30dce3abc8774f5d9eba01a2889c09706520402878d0f1011d1c5e3ba8716a0af0ecc0218135002a415a062c0c5086544462b5857a841f07f41075037889e44142538eab206d443e22a87568f431c443d0510d846a3b3a055c021012e070416a80aaa217012480e5109806a012475d5107881e10c281dcec7007a109c81d50d9804e436476345dd9e721d942ee5105826e440e22a80f69fab044c7ea8fc2a20315c411450ff889e04d407b87138e2605a282cc44f026a416407b50fd803e07027d8c4151f6143ee753808ea1f308e403d50f7827a05a287ac13d095a43ce875816921e33e3c38250e981a243a2877c135011543b604c80aca1d704f404550e981c220ca873c043026a0424872c08b1d6201d2871c3750ecd438607080cf1051437e0f38ed0a1bb0c5c07350db81b2407a86cc6e921af2da47af41a79e223f0a052c1910466069c05286dca1ab095c869c037010943461288082a19f08fc03b50a78c2e429a3e5c13f0f95417e01a905ea19b185c16e50cb884e4302864c01f2179431e09f808ea18b115479650c389b211e2860c51f07752a2e31a8a8aa17f02640868f30a17b06ec0df850f05b942ee2e390b98cda163285bc2691d6a1c045b48235204d1e763ba879ca16b109c1de50b38e6e42c611c852f8ae2064429750af846a15c47bd8f910f0942b63ac87a4a15715c43ac50a9a0621bfc02950a78632190a852c021037d428e18c82dca143009c380909f96d2427611a8076a13300ec01390989e5b0434796509b846a3dea7edc02702323f6a7eacfd500e941de1259076a13309d480480d51e9d425e09f808aa12b08e4849cf7b0de64246757900ca11f1f64379508d96d201ea845c00b077d422633685868fb71bec379873b1d5e1f6a843c02f032201ec842ceb71d9d40461259010a1071f5c3808b6900f1420636c8f1aa0ff078406a8058a0fb3b8478dc6f300f51ede1bb86570d2914262848f1a85cb1edc172507b9e223eb283cc40b085d41de2d8858aa0eb00cc04050738e320f6a838c5ab0b1541be3108f50a0db00443cc5011806a16c40ff82bb1fda0b0413f90111d5b037475650478892411a835c63514b941a62e1850b0b15419e24a90658f4e1dda831c7710dcd418601b824900f9417e1038066a0bb026408780f6a0b73abc04550598e321c1404550578e02022a82ac1470202414e198876720a317cc827c5e1083a11ea826c0911d4e08a2825c129010541260c88228a08f128423450458db21b9c02b50439d520242820c04f004540fe11b8269202a1c0404650158e6e15b413490150eb140f62b681910dc31b843c2503b8dce1dc41de50398eae1ef2819d033045140de3cc8468a06b3fac03350338e7a1e12818c03b1dad40be13082c089df0664277502d874a062a815c20d057d14be13a822883b714bc0ed502981b61fb2008ceab089e004407b5027823201e2008c0110ead3ebe2278faea04b147c1df50238b3a40863e68778a03b00d480e501f8076015280ec1ff00cd3fc61c88ff0a037009c03a5019884e1fa280bc4550f9540560098228a02700ec04550119fe2019a807c2431ef514a612190048a0b08f47bd44ef8a0a14a4277500d8076402e13a808ca01300ec0464fd980763f62803cb69200b00b403b500380ee3e86000808c9eab09a40474f298ada09a41154e9b827e3cc43ffc00901151fbe2b5826d0b3d1fb60fc820906051fa602183bc8fcf00ec37987e39d5e02323edc08d001608a23ecceaf0faf09a475a47d580761f46134808c861f009c18747cb805a3ca23b7c2331df1108631784208c6f18a474d45278c52149a292c6290a4910ae315842a8c4b189431b46898c4e1a22343c6270d0d0eee1d983ba877f0ecc1df42d7858a0b5a1dec3b307791d9e1678fa08ecb1dbc3b247558fc61d52370c7670dc11cf63b3873c8e5b1d9c396471b8ece1c6a388c7670e211c263b387088eb31fa43ac40158fd20052394c7e90e511ece3e887b28f8b1fbc3ea47b18fde1fb23d4c7ef0f611d7e3f7875e8f471ea43ff47978f961e5a36ec7db0db91e563ed87948eeb1f6c3ba47578fce1d5a36cc7e70db11e0e3f387c48f031f9c3d145dd8fb217723bfc7d70bb90f6e3c183da8efb1e041ed47598efe0f6a3abc77d07b50b963ac82e48eab1d5c17246db8eaa0b9200ac6db00291b8637080148dbb1b7400a46d98db2005279dc11b00fd3c763168f3a9e3318c478e4f05881e3d52145c62f05150c8e1918f189dd318c478249b98c5a26e274fc62d1dd11cfe316873e938318b44e0421b8c62086a346c62f0d190cce16783328d2b18bc34a468f8c5e1a3a322c62d0c89190631686408c7f18b431f46938c5e1a4a050c2d301410b7616682dc8a6b18c429a45598c623a7a29cc6310a7114c631885308a6f18c429b419b85a2066a216c633085910d63198434885f18cc21744338c6610ca299c5ef0a65146e2ac851a8f4f1f2c3d34f29821a0264794807aa00303547ffc0270076015437a86e895171a145454ffd8c6a241a7fdc20903f2051c0a183029ff3109c1ed83bd0efe)) (q (ReplayFast.packedGroup 6 0x4a3462186ed1a420fe4014803b0f163c447ce46ed8dda32ec784928f87d23922784c3f922d23c22376c081002e02541f68133019e020c733805b020a12c437641a7834e1e2a946c1ff0ea2395415884c31be60fec3c48b69117a41d465d4ed18242357c09a809924c922f601788a7847201da445c51f079a233a3a8c2b505620aac0ee85cf0ba216f47368e751ce63b44724821b0a3e22f4445928d188607fc6f980e911f606944538751120a1aac4788405119d4a361048025004e020465d528b87c63482768c3e31a4239cc7688c43078e4a2613a88949da339cc1f18d2103ba00ec7688cbb0102009402b92878dce3d6e757900a9da339cc7b990910dcd082601e8ed120c640920fcc049041207e47ad8094a50b3b8c03c5283846a32ea940d1cd0e013dd61cd8f74a4ff049c126807c8287026c0a180fca4fb0c5416c527b824e01f293cc1f7032e06ea928c1ff0581143e2b892508a0f143c28385fc87fb128c1fe527784ea3d3a93ac3d507ba0f4a939c31701c949c60e4852789ce149a908c13d242149be26180d9247d49b633b84d7025611e23fdc7fb0d1149ae285825720e149a612c8082a283406402191410ef5499e01e842720ce0ef2932c44f021603da931c2370ada49861fd91a78f7e15ea31bd1a70c6d497e01e83bea4bb090c03b524b870a492a92dc50b0b11490e26180d924860ffa92cc66f0b11495e2659166a3df47bc03c427b84f608b292ac027247d3f7e0168fdea4a7048c23a443587ba0f7c21a52518d0a166a7eac03b1fa914063988500a49f173c2b4524da2f60fea925c4c502e149263c683f6a48f3d0c03a524580763f92921d16900b549063d487dea47f00ec91ed19700a943f600b90fca47700ec7a3c0271e8d48e6428843f109546c68d883bea46f00840e0523589620fda919d0fd00cd48c60688834a45f158410a522d827e404a24dc49b06fa1a4a915ccff1a4213d468f4431825a0212217c43107ca10ba914c24b0b19484601d905b00ad03e604c802d242203e290fc2cf059a487a31cc66b0c71489e0958352a44b02f40ac40bf817e02ec0114f4f80763d3c046522395de00ec54f5221825619c423b521f82560e7c3388350a43b1e1c1fc521b89ea32e274dceab1d5e3a6a90cc7190f19485e2d6858ca11b431c8fe87010006423290ac0432379484e0e085e305b9484638c86f900f5470631082de8ff319248e086650f621fe2907c4f5135948360218090a417394409f8d18a41312a41fe512d8c0e44b2903c75d0fd5309e021803b184d481601d8056a40713d45965201813247f28ffc29d22a23ad28fed0c723f73aa479851f99362293c2a18a56a3ef10548f851f58ad61d5a8bcd17907f547ce121857ca3e304648e591ef9dbe11a28f6c78907f147ae2248758a3d3010c1df51e7896a0fda8f2c109048601e28eacb691d5e475403a51e38066447a8f0c685092d477e09691dd849a020a8edc01900fd3d9e7b3807aa3b30e6c15e51d7823e03f282ec5711fe54156227905ca08f1054823430f812a09f47564293a0aa03f20e3c027007640240458f7300aa0d9405a8293038e0c3a8eac0010115474e2b6822ca3a30e6c0c451cf87ee1e248e6cb69239700b408c8074a39300f41de51c78d261a3417485e10c851a1e0118f6903a20c0a1b3c3670d0d4716135822a9d4b00bc27a8ea4a387193c79c51c18c921a1a52ac69d14a30d741c349b38bbe17b420e49af94a226cc4d7853d1359294652885430a822932528ca550a7e29428dfc3f51e3e124a8dec3f922f602328ddc6530d213e662248f98a37304fc22a9149011546de017824500ed45c61d99170a36b00f48d9d0252363458c1fc51af822e3f747ac51ad8cb616328d5c123010546a63ab87bd0af93bb601b8eeca34f064c0e582288e9f1ccc3a74ff5823e3fd28d2c11f08e9468e1328eb48e631ea439851a1812e03f286bd0d70f11467e37f9012a33b045c03a4f77804e3dda8cdc0292333130c7639197a2d20fda8cac12921a1464e32d8478a3233c447f2518f807a3f9282dd05b0dcd0f6e1ed879f08cd46363168562a3173c4c0de51898402461e12582c0a10308e40c89080a30b047c8c05119a08e112488c5183874a46060a481889eef01dc21ecb691eee00f437986f70ee23c4421e517f8322005221ec055087a0ef28bec3a5058145ee3848790a2f31d5c3c351778f0e3abc80951758132113c81e5173847645ca82bc09920ad45ce2b684f50af64594396c72d0f8545c6812856b0ef945be3c383f4a2db00ac86f916b87f245a63788790a2a715b401e83f90f121e1c3c58f3d0ee23c442bd9153077d3f560138fd4a2cf19b42395165832206a28b1c7750f1545862bd915f8f7e0fe28aec56d1e7a15ea8adc78f07f13a962bd8ea500ed45660138f4187f23d0403b5157889e1d620d3c029034d401e1fc90070f11455601491538a7e3b428a8ceaf0e81453e1348eaf1dc23b5c8a6c00b2271452e18b80e2a2931c243c25147805640ea8a2c427092909ee1af827aa287010c045477d8eea1df28a0c70921d544fe2b68758a27b0a244ad513b84da023a89cc56d046e08a289bc269226b15b411450e38202438c07e513380664482898c65f097e11ba897ceaf225544b61848624a25709d475a512985fa0a1a893c0ad0012015232bc0992209) (ReplayFast.packedGroup 6 0x202951c03700fd4a7612980849257038449551c58ae2471294dc7190f1a0fe2401c803006e02041298e38a52b0fac7394803802e200c70b8df303c2014406a8833224a21c2784c03d1e11449619080e505fa0842401cdf3224a100c72a8803002e385c01581e11f3948be1f48d20a30309a414d5125802e014491791251be50b6618b82d8a24b00ac00b8e1703c221d42028e5507fe1e2c7888057007600f49478d20a1f303440b450c58ae2064411c859d0f9e08a27dad29501193b46027806a92c7010c812484d80923e7c0b980948ddb105444b4017802e38e20f9cfb508d5005e86281f31976005c4b18e550dda0934768812720c2210c4208df3034221342a980e89da309346d990f9025a048472f8d5f1eb202643c487151da244147ca8d20a1f336cc03e803321c2310a862c1f3197604148ee8e389fb300ec8924a6d8be6178420e41f3802e258c72a81f31a420fe43c487870f162da47578f1114da310c0138fd894db3d7c6d989630dda2e5c5cd802d2396401403a8e5f046204140868d5f1c720e6c15b82651d6a023c72481330792060c0c480ff09b20dcc2e9827f1d5907ce4b18e5503e629a60b28db29377109c47248c9a1ae0ffa0f9c9631caa1bb45cb8b9b03e6127c4648c4300920fd43c48b690e2a26ec04a82ad050209f4756910b00ce060c6f98025020a43e24ddc3ed14d2399a464c01700a2258c1f483ce83e7258c72a81f3004e23241ff87890f162da4788901b1376032402a803d251d26ee08292a3031907ce4b18e5507da399c25489631caa310c00b83f50f121c540f983ed1cce01244dd8a69826605148628d5e9377062c156809483e7310c1f78e7307da399c4b186ed0522036c1f48e49079a10cc213853b0aa615742a68a6714da26ec53486030622148c29081f30e6213e20b2d0d707f1005e0b28db3002e258c72a84c31195402e30b8f5082cb005c0b28cbb11962324690900b1cbe412c7f18f7d02520acc6218025031a062401d80c90266416e82d8054a017258c72a8017096a232a0b2c01712c6059472a480390063482464c8c91f2b0fb473348c992c612a472a480387da0efe2548e6682cb232c1fc878916d200b426084a900ea39d47338105021a0e948c08d5e82bb00ec01383f90f121e1c3c58b691d5e3c4480d808b00aa041409980c9030d005e4b18e550dda057473685b7002e348424f83ff0f0e3abc7398165201a310a0b2c49f07fe1e1c757878916d20efc035803502c90efe73980392015005e24f89631caa0ffc3c48b690dda005c6218049221201ac0b2cdf3006622f465d4017893e258c72a83ff0f122da400b8db31006397c0ae8e6d0b9a16dc1df88b702ca38e4423901b025a32ea1dfc49f12c639541ff87870ee2057473685b71ce61734156889507d2392401e83bf0b32235c1b883ed0d25059673a815f02ca216c419849b11ae1a8434e88d31e3a2352401c01702ba39b42e6896308ae1392275c5710b3d005e24f89631caa0ffc3c48b6902ba39b42e685b7002e32ec27591cb1cbd13ae73a8e73099a399c34288d708420fa446484271c91005e24f89631caa0ffc3c4815d1cda16dc73988031cbe3f8c7be8c43002e035427588329007200c1f6857123d6399a275c17902fa0254153808282bb258c376815d1a420fbc275415d92c639547ca8cbb093e0ffc3c48b6902ba310c29d86ed10e24a6c01c800100d601dc01a8df301d20684466529b92c6395424f83ff0f0e3abc046929b04ea39ca94dc6ed02ba310c037853b25393e5624f89631caa0ffc3c3877102ba310c29d86ed006601ac03788710072013c7249025077e39cc2a085bb1372234a0aec49f12c63954376929b1a4200ec1ff87890f0e2da4757808d04ca05740828f95203632ec43882b703ce09246f952a580763f327cac15d12c6395494d8d210076127c1ff878b1e2205fc7e68db282bb4a6c690803b12c6395424f83ff0f0e3abc045878b1e223e54064813302ba36cc0c192a3873638e2950c21d014600520aec15d108d3e5601d8f94a53f04d46af529d8b7626e43a88e7489d714ec275529b87de14ec4b186ed09d7174c363853b10e2234c2a18541119a233c27583e90a614a6634288d692c7258c62185bd1ce6174473a929925271a1494947ad802e1eb294cce7307c63484806857104ea4a5638387cd0b3d437e01590dea047408c92f49638b7a39cc1f18d2104ea0f8c69086ed0b7a39cc2e78e6d252a4a6465d896300de0f1c7248043204a1dec384808ca5333bb483a8df3046209d42b8852f252f16743e7c73d0f9d4a5628f83dd1c91258e2e785d11cea39b44dc863512c636cc26288d31493101447a49639cda39d431a89b912c6397c20184d714914a4e1ef8e6694bb13ac298496388ae39d473680dd0c8e106c08c84b70c6a105452e817d12c5418e11c90b11d6e409a3a8c63511a51bb637687511ca93a76831805894930f7c52484ab1ccd1bb674e8c430dda32ec0ff8df3252300bc1fc928d8f122da445346ed8dda36cc74e8c431fc300cc93f8e389d3b1bb46d982b503ba2e5c5cd928d1a420fa4724803d1fc20fe43c3878b0ee23c4494881830296053474e8e6d204a0fbc73952918192016a7f0c6ed1b6604147f08cbb024e38e2946c1dd00523e7601d8f0987f245a402b46ed85620aac0ee87511caa))) (q (q (ReplayFast.packedGroup 6 0xb0299ec2dd03794cee02783c71d754bae13a92eaa66b08342e180350a1606f483b81bf032e06642c4866d2676007c99a533b879214e48538562a66b4cd40365339823e11e299bc17923ad4cd678e8568a6670e1414e53318cee4c9a997c20700dd4cb609981028b2f1124251859707fa3c7c24b52db806a4b6a96bc3cb00e2173c10692d7080d4cae0a3839103114ca6019807ca64f049423d5029a64e01a4814806aa64f01340258ead0fda01ba992c149023a03f2991c25901014c8600487230e1a02b28a2c4ad22893aee01a8eba8acb190c2f186130a72159298fc3250c854c7628f8902a637130c87c5219a46a486432b51fd84da47f23ecc7d90f0d45363c38eaf0f121cdc134914d0fa14c6627088caa62f47d48b75315a27e1e220c2c03b03094c4e224846a8dcb1144332c6e50fd6199232bc1070cad4c467b186f10e22449a987c0cf21db041c876530780564c1a986c6150c7d4c2e7c58f3d08d20f642bd46f58dea1e22984c3b325e54c1e0f39172a60b3c443c591e6a60700f485a5191a3221bda924c4690f3e4922980d1691f594bfe0f3802b1f3945de8bb8f58a5fb078497dc03b00564be402b519fa33e3f3297cc6e71d5e1f42958c03b25623b5a97bc5cf080d45c60219170a5eb102c21652f388921d5a978c23f00f54bbe1368438a5db026421c52eb827a43ea0aad2e102aa44b2974c6931e060dc41a952e78c961992972c10d021e3352301c6030a8618961888624a5c70dcc14252e18c0e0b5a96fc61b05b54b76360831f1d994b6e0ff81bea5b3184431f52d783020b0296ac37b0d254b4e34e86898c921a22968c373066545d601891748eb73b84755822b044e0f643ad52cf8cca1ec43ef50fba1f614ba966d17b218d4b2e3e6878f07f5400e3c4878716d23abc80152c98ce211e2963c2fd051d4b163278688a5870c5430f81b305bd0c6630b8318808300fc020875486330c64322422384723d12110c22104461b82960c6770b194afe006808ca57b0e6c33b9226a10708d484152bb822601e2022c63511e9005e02283e31a420f7472480171c2e0f847398ed907be181473352b98c2a1452920ce491cda3cc676c80431e42409246cc41b082a236a401c9b91dd601ba302c7030eea406221cc13f1e623aa490640459caa011465d80171c2e10e446c8d2107f2157e3c4878716d23abc1349002808b23646908605008a200c6218fe31b66157c72a86051006310c7f18db311b2348421c80171c2e3d543838eaf0e8e1e1c134829d24824aec1fd5151811e454414e5241870a39d471c8671099604b423c509b8dfa01e2482c4b1119123661f780448c0b395472f8605197621be25a91ce8c0b397c302886e90eb1f5c70b486f9caa479c3c48f8b1abe113c25a886f020a3eea437c8031f3e310a302ce5f0c0a36cc40187e598861ebe08d8f9e8c0b395400b8e171eb212f43c38eaf0f0218147aa8d2107d20fb47248e670892451235cc11700f1181602283ef1a42157e09e92a8887310e465d8231100613f683a8c428873005c11a8e16877f00cc93d40459caa39cc02283e91a420efc72f91e70f121e1c75784fd0871140614d830b053913f600b8e171dae00342b891ea877f005c70b83e91a4209b427e8db30a020efc1fd4523805a42721dfc3e5077d14064018c431fc632ec00b8e1707d234843c4878716d23abc11a900289fb005c70b83e91a4213e613684c307f61e1c757808f027a10e61f28e66885304b494e442582460212022ce551ce6005c2ea8e490bae01146908043002e385c0e2c26d237901164018c430092392484d8cbb00664a4c0228db307da3f8c06d8e671cbe106c2198427082a2362022c803188601240199293019214ec00b8e1717322e540e28df3040e3eac2a9855d0a9a4ae426183ff0f0e1e2c3b88795084a148c2908045088a23d447f84290d9a13f446087af07020e0c3a940458d2e181421c83bd008a13e4366850106224af2280c6250fba1f943a98733070207c443744f990ea23bc188850103e107164018c43009200cc94980c90d2e14ec00b8e1717322e542af85530ac215742a692b909860ffc3c3878b0ee21e542128521038a21d447a88ef0622181427c92410c49071634b86cd0d861ae40e24425920a10e41dd41c58a46148495f8425085210e443e88c1121e23fc486830b0702192430781c4a57f0ef422280450c0a4afc31287dd0fca1d4c3d9838109f222ea95fc1df257b0c34437455fa57a200c6218033009214ec00b8e1717322e5403585550a9e157c26188d3119a233c1ff88cb118e181427385230f0e1b3421c84f90ee222dc1de87af07020e0c0228752a57b104c95c52bb8962399a95cc8031886012401992930192130c1ff878b0f2a110c2138f94a52701a42b08066a137426c8f6510d83223b3a867c02f219d426e39b8b69002e385c84d80052219426e00b909d1c2d200e00b8e17100632ec013909b1caa4a2e1fc909fa13e1e2284dc0171c2e426c134928aa137005c70b92931cda07a484d8803197608d414d5293802e385c2da85cb1ce639d41f18d21007609b42b892931f694ade1f78d20a1371d0c5b480171c2e200c84d8cbaa55740c413692aaa56b3abc90e52b387c239ca958d1910e054abe13492ad8fa24aae8a8829aa5530fac733529d806e4a72953c03704a6) (ReplayFast.packedGroup 6 0x19dc9fe54878ae23c6aa42c2450ad63d5a19fc67127f90ce608180fd06720cfc1605483824a4e1a74ac4bd1d29520625f8e829dff17a477f4f8188ea3e0423c40bd8092025415f80bd28ff0c740714a539632045c59c49b194ae294c2a089b097f704345fd47bb8f7617dc20e535389824d4a530c63514c151f604b9324a8f7051c19693ee8fff04d43ff9264a49f04cc82d46bf82560e6c127867706ae4da4961933e8ab3170c2c386bf249d140e2e182bb28c2163428186bf0ab2159aa3cc09f083951de34381d5060551d615c947385d651ca19ec1bd214a0cf296ec24f28bd3c7678e92dd031951ce174828ea8e30bfc147546f841a170c127933ea8db49d4203546b86524d0aa34d3690ece161aa33c427095629be3428a6ea4b3093c92c546586d60afa2b2c40728ae13541f085651fad518e7c48074883317b420c537589761be43cf9374a8c3170c2c551e188aa04fc8f053678b864d9aa2fc6770b1d517609e9142a8b70c9407153b78a3a4eda309d0a70c86184c0e0545184fe51427c4cb691f1151662678406a8af18c43168566a8ab0e741605453859a0b440dd545185060c0aa27c4d50da5513604f85fca897079c8b254499d9a190c30a847aa88f0e5c15f4313859a0c4a7a4c6f1203d058e03b8b690f121bcc7578f492026058c1fb5445848e0494a21d0a501f951063b886f2a87f08f47a0543d873a0af2a1dc6831f821a8435188f4a87307fc01a9364a86f0e942e6902aa86b04740c15433874a174415e43a387360e8aa18c5b7057550be25783f4a85b197c9d8542b83224132a14c13301fd1f9e3f38f7aa84f007c00d806888db1e7c236507388aa41cc85f5425840200d476843c3809e0f0a55dc6851f692ade55d8ab70605508e26b8478a0b700ec82d54218892119a19ec33d0201507e32f8908a83b0fe48bd808ea8370ca4913541989a2101aa0bcf4300f5505613282b68c370e6c30d54138c5a18bc36a5411a82206320edc27f03b5504605e8188a81f1744a03540d87aa2342a05c65b0d061b4aa04c2750fb71f6c03b540789b6101a9f3c0770df61bcc39d8eaf27cd50161e58406a7cf4f9c0464ed187923b42a01cead2069186e12382c08a1b143430d81bca8030bac07253ff8c4e18a42cd53fd824a11e29fdc4c908e54fe60868074a7ef0b540dd4f1b821a443c78d53f5895a4e6a9f9c10902d14c4e2539312a6f719c49bd53f180923aca9f7c11f01fd061e1cf811d030d4dc608f93709cf3046432f8f669acb04cc0a28d65202e39e2053c0a700a9370e73d8dc321b231429f6c1e90411083e59a8b37041d15be2b784530ead4fae0eb85369dc73b8c92e53e9825611da189c31306053ace01a8eb2a4f700dc93d53dfa7be3cea9f3c00b22694f9606a810f01594f8e26c85d6a7c315ac2ce53df8032051408d80fca7bb08cc70053db896a4eb48b753d9a412458c85a527b84a649ea9ebc6330c5e12729eac65b082611da9e9c26b0ae2064481953d1841e3ab403753cf8d660a2a9e6c14523ad4f2e3c59208a793187c16e53c7a0de0b7430d8476a78b12a44795357806a03749ab53c386da0ea29e0c7712605441638a9104a77f15ac3ac53bd917e242c9ddc3710d254ee6227913ea76f09942d453b5826e115424b4fa58ada3e929d9c1dd03814ec62b5857c814f029c36c53978e761dc49cb8228a15b11548569382a75f038c03353ad889e47d2894c2f922514eae135889ea7530e14263816ea74f0b3416881c09c5312f471453a580663e7c040812d04b54e8e16682d10bce17e428881c0a7430bf417580e2a73f147c9be4f5d879a3d729cec20303ee0c0a9cdc42727054e662b5910ea72f002c85a5395817a0c0a9c9c56d047641229c8c78f0f9a4df29c7c4b11ec94df62b8937ca71b00840dd4ec1846e3b02234c44f08d14e2e135859ea35315ac8d45389801e02c2234c10b08d14e1e05e809b01f94e162278f5923ea1e1a9c1c13708aa12523afc45520e6195a36dcf390ebe1b6a9c0c12301fd4dfe7cb8ecea6fb09ac2ce537b824a11da150c3850541469e8d39234a6f3012401a8f68a14b00648525377859a0b440e15375889e0444235537387360d5a9b8c14501fd413e0a2811f01fa03fc00e809f26de0cc43b3904e9bcf08e46f3536f8502053404a536d87360e9471e536b8742082c1605369849e4d9e33b85889bab128c25d8dd4a6cb0f340355363849e4b02880c19122014d8622485710ead4d7e2e1925aa6bb00f4812535b859a0b3c1aa535985a60b3c0804e958962131c74a53578406019a9aac78907f94d4e31a8446a6a3186c16e473d8e7a1e4216dc61f05b54d3e2f085f10a2d4636318918ca69b19dc0958f4aa6971e0c3c34a878a3e1a1454353498d0a242a9a3c3cd22114d169848786a10300bc84050598216416287fc10b21fd405611b9014a5d33c5c97450fb84ea43ea3e5c4550f9503e608680f89d4b09147525037821640da843c235210d4cd612593349d930f2c7644155861205528c4c5c3231141a612590689e5308dc7944ecb87963b2a970c30925c149e601a9278a5a70d7496952c586c64b12938c53f24e1488626c9220a3870d8c8e14faf821e3eba35fc6bf1e39470618b91c09e0b18cc78243238c260c8a9a1c57104594d0624f847892231a14462c90f118a1a9c488533f8736)) (q (ReplayFast.packedGroup 6 0x40be279866493830aa415589c0944715ac3cf8093292a32e451183e907da3994729804926de0f3472390290766006478d92091aba1e249e691eb1cb91e7e1f1879e9f4f00c48b94f5d8f7a15ea3cfc0930f3e00cc7d38f5c8f3f0f8c1f4879f19621e7c0498cb319720fb4536ca67196d1eae9c1871b8e361eaa3cfc79f14da36461f48de894db1e7c04983ef077240bc6c8816507da29b2817cdeb0f3f08e43cf4d9182ca36427e2c4b11e85299e78f90ca94433e2403b479f87d21e7c0498a2119720fb465b8cb10a3e0ecc64292350f121e3c3c387cd0ee243042b890ab0916166a510c79f01260fb45108a671b5224147224a2187da28827d5c571252e44023cfc3e9196636ac04994951c820fb472881130f3e394a7cac3ed1ca129b66c78a6d1e3f1dd49e54a679e8200048d94a4b847608f46454a23997209146f84a21997236c44828e6492f313d44bc479f884e01eca2090c0861f17cc33d40bd89ea5212049c049041a024c0198067017a4dbc140cead04fa213205ec093006602f4118808084c308ec6f540bd841a0124049803300ce032476891e304c237cc00b8e49006202f42b8819104ca08a439c870f0eea0a0471c824d23be01f472f81051f890a0600490b51f290986049803304c20934040426181260fb402480331d9208347688fab00ce0b6471880c11c6a15ac10680331da2098489982811b5248646aa4281876648243c3910f1a95098626f841b24121e2471783b304c217342a9855d23d637b474384271446299a130c4a9084e29aa060c0c10865024e049856b05020fb41f183e904c232cc65b8cb1076648243c3910f18fe0b846544261812608f4049828107c60fb41f4856b292a0984170830f07da0fa4024879f144239ac6ad84c1021a505a510c73d04ca025409990171aaa358c25484271efe1a1478f84988f3f0fa41f6943704ca1cf46f78d5b2202043483e473d8f3e1cf469e479f821a3c6c03d83b30df61ceca4b473da2021cf4904430f9ca239048568d5685c30e6c024936f028a0c3c1704261850201249b780930aea5254106879f14963ab413e82611441292e02483e907da083403380190ad638f473c8e351c5e38cc1d993cd1e36352a3cfc20d074a1734817428181261e7c645823b01261e7c6458ca905020fb42e68cbf07c632cc6428cb709c6292c77fc3e91961292e34284c301a215ac1d984270ebe50bc8df8c7f0f121e2c2248f3d0f2a32d49d88443024a4f52520ca4b08422902140c3ed041a0a041f18cb3190a130c1f78cb7290e3bfc1ce933f197d521e39d878f24691e7e1f18093292a521c3cf8deaa68706449a1479f87c615ac1228dab022601ec37d873b07da394437983e91c824c2472786f90f3e3aac718949b0b9a3d9c32d8dab1ca2138c32b93fd1aad526e1f18eff073a0fb46d58e51095a195c8238d571c9e049427189649dff083477f82bea9330fa47205487a92a50fc049533f8d0a1a4c2718a78813709146f04093a92a083404983ed07d2026c65d80171cce392406383b31c720e6c170933f1abe08c4a4342a596d21e24904409ba8de026c65440c780924dbc756827d0549026e024946f07da0fa49b79495013609f475680c702d650f611c8de082d738d46a58e2f0ae242b204dd46f0b8601241f6820d012a0aec0998145046238d480b8d4a81270f8c0498e551b66059465d409387c6026c65994950125026ea4a816b041a50f4768809aa87b52641f1943d19655266a4a943d02d5525e8808de882d7170c02483e3041a36ac6f582390226034403d86fb0df21cec7c7910104ca025415f83ed02660dfc72884ad02d552560168031191550f60128092a86b0ecc3af50ad87663c6a049c3e907da170c024820d013632dc6428cb10962109c2b883b3215a31fc0498ca8813705942b883ed0b8601241068daf1b1236a411c83b31e3634ec6d28093849e026c04982ba8f7f1efc8884ff784764592511c427136a068c51141f980660bd418081f9054602022a6c1ff221644240248ff704fa153415253af849a0aea96fc79f208d3e9e019804907d20f3404082a300d53d7602483e91eba02524aec04926de051404a810312ba4d3c32a858f054e161a563cac7158a0c0a063c049028a025406380709f0300d4a2944978e2a1e9424b4339867204c407e4eff84ca440204dc24f06720b0400c809b072e4eba6c9d06925be44226a7c2d900dd0a060248281012a0dbc15f497993d225e42a089ea979304346a74a6d9b16363c8658d928aaf01249b794372442487c2e6867109b209f44d98fa6885b2f1c5e48302864f3e04536847485c30514a1a42a5809202540bb82be818f09f4106804900ce00642e1946f079241a49b783ed028a50f44ae87670be617842c68587085a0b841528557018e0c9c77f5493874a13640c65491884e0eeaa47c68511f12c9611c8b4096472c8c5928302a5bf0fa41e642db85b64b7c2c4548d849e523aa1ec09302052cfe12785c72879145611883e900924dbc88483ef00de288413e85370a2a2cfc756823916792886024809502ee0ada4e0d3cd028a062c26e895d0206178432a87b713821b3a4aec10301fa04741984515a9223ab42f385f90a2a5232054ca2112ba02a451d4b3f84722cfaa48c5df0bd618b4a46548f8b8e5152a46c517135d522e1ba8332a913) (q (ReplayFast.packedGroup 6 0x1e248f583ed187d2576067895c97a712f48b74b93a3be30ca5c2c0931865031e52680c71bd529367768261949a09846594b31862e4f1a130ca4d012630ec1308a4d0772024c6d5911b1b850986526809318764364526826120d2371411e8a91807a03547a34a4d949a2a44588c09317b12a468cd8a4d01262f4c537c03d138129360b28093149a3032527c02d287d29365268027287e36ca526d1b504c241a46d849e59e3e4c0a4e0d16b1fc926fe3368588892f04dc32b8455092d26f625a8f43204d188e09b901684c3024c1308c1b1b1243646454261a92a024c130803d018e188c64280cf00aa3c443c58f59196a3e0c65f8c85019e0ee407083cf098640ec49d84cb196d188ea4a843d114d09860498c3b181a05945ec41ef884e4c0c34287770f4e124a063c1ef1caa031c12880831376393c0498c3b005636ac06782611ca6170c08283ed1ca20ecc8d686229377477c71840c7812632cc0638daa841300ac104495d877203843e4c3cf10651ecea168e6a8413079c104477f876611243be93028e6709342a6c1210105098601e81e71d3a40920f7c54d03de024c07083b907c60982311d3610f324c4a130c093079e32cc06882611252093471841ef83de15361f18daa83df024c1f180c7a1b230ea049c3ef018e2e8c04980c707de2e7c2a6409383de031c04983ef1b6a05947768cbc83df031c1f783e31cad031e06383e916ea07bc39983f3018e0fa404981ff006a01249b29069173507be39983f30766024c885804907da031c1f48623221207fc01a819d00a20a445488b8b26ca12a490487890f0e1e2c89f879503dd1cce06383e316f917b62b5859d0f8e1f2439b8775211644d2063c093018e4de42a6c09322160fa4024936f03fe00d4756854d07c64d92063c0c7012626ec0498eed0bda024c063895d07e6364c65d45ed8126031c2f68eed1dfd17b62f683b312ba031c049910903fe442c0ce805105223bb456a8ad109860fd43c487870f164efc3ca81ef082f0fb465b41ef8ee214ec1d983b9019211f4213856f08a242d406083bb0886011c29084170efe1ecc39984ff03de26f42a989be93773bb4642495d818e024c4dd895d26763bb465849bb818e26ec2f6c3b90bd926ee049803500923b244aeceed1965031e06389bb07d236a2063c0c707e6024c4ae81651b2636ca4aec95d13760fb46d749bb82ca031a4aec0c7047a48243c38771216a12660008f40818f031c1f19498818f031c24c45ed87c617b2482d45304964e8a2f6d347012512661f18f94818f0ee40499109018e0f8c1e640c7812600d40248ec91b56031c11e90691ca9031e25685710092031c04a8133257615c421386fb0de61cec3b88781216a0eec24c800b0b3208a2063c265005a044c03d86fb272e1bca049c3ef0126031c5d145eb9f1222f22a2c6df0a89155e0a280a0818f024c063855715ae00cc93f8b628aaf024c06383ed17160f8c5be83e916ea2cc42ab8a671725155e01783ed17160fa45ba83b30c5e17b42ef83010c661074213857104723c6c39e8b11170a4dc4827946f0aae4c9c5d38f530a331a144f240c781260f8c59885eb0bbe2c740638ad723c614644828b7d23c62e6c58e84b112ba09f45c9495d96fa2c74258847d07d22dd43178633041a46342e6842709c629bc5d340c78126031c482c3ed1715031e04983e316fa2cc4017928d2469024e1f78093173e031a3d5c02f251a4822063c0c701261e7e1f783e91c951d7e396857a84fb08ec13e42a38f56195a13ec56d09ea4982063c3ef0126031c65e803304fa36d493f8e3a84fb0fbc8f18e7304fa15b41d9875f1ac23e7c0908e3a818f0f8c1f780931bea395c11c83ef054636d41f68e69018e398439ec119204e0b8696f86f8818f0fbc1f68e6900924dbc1708d61202e04cc04a80c71c750b86170904e85470fbc7af8b690f1248d413ec3ed1cd1024e049827d05030fa45b8427d80922cb41f1827d15a600cc7b4427d96f209f41f68b8884fb0ecc16782d304fa2c3c1408b8105462c6c28ac14502050a8e1d98f5f26c21bca140c2cf120a4dc458d427d806215c411c8f1a83f3109c24c417382123f1403a416b89be26ea0a5c4df1195024e024879f26de024c019814b0502019a0a5c04926de07e43f6409387c6024a054c10d1ab1024e0548d910f3e02a40a58eff00921e7c1f6809307d2025409981451c8a355411c901681270994018879f07da024c1f483cd1c8a15c411c89c10e79052e018804907da32cc2b881910472052c03d86fb0e7608a413283e91aca02520a5c10d1c620b846ab40a9829602a44ae83ed14ce37ba0a5c0a91bd5031e13e839b02563ab40c140a981261e7c1dc83cd13822574a4a83ed009202a40b9814b018e02520a5c51f077201249b783ef04fa3ab429b806f054608e44f040c780921e7c9b783ed0126052c3f6806f0a2a3ab4063817704fa005c15b824f02d505ce65b8a67196502a628f83b900920fbc2ba823b09ea03a452789df149a0ac415385370a6201bc04a82eb0bee178c0b9841d05be02a24e0c04926de40a400c83ed07de051404a827d1d5a2704037495d92ba024c1f48e4692bb024c4ae8df0a15b11c42c64a238b0611e24aec3b30772288c024879f26de0fb40499495197239b473283cd205200642b882391e3625746ae507d89ee) (ReplayFast.packedGroup 6 0x294e1358aec916322a45b487890cc62c6c04488b100c20fec263826b17990186044829105e20b9c1d788a916d21e2437d873b0e8e198c5af896b16360b3c1669333179a44040308b450cee09541a748b191522da43c48b5f0cde2c6c91a86fb0e8e198c4b58089059e0b34529834f06fe0a741f688b094a722a45b48789163648d437d873b0cc62d7c4b5808904aa0fb45de8b3b220222c61358bbc9153039c5af896b163602241488079219e294c08281092216467c12a8b088cc70fbc044857516be2d945dd86970cde16b4820859101ce25ac58d82cf059a223445888a9113e242412a864b0c1a2bbc33190cf0fd62da43fb878906ce48d4485868b15fd4106134889e97772eec044829105e20b9c1d782cf059a2d7c33b8351020a2e944b580e700f22da43c48f8316352eee58d8a5316d21e24030c3fb1eb2131c5dd405d80c201740114a5381ce2d7c4b58a5301113de67bc93329f13132c44c4a53852201e4867810514a609548cf4b33975a078c5994b6585e6022414882f1050e0fbc1424aed84d22c124b5c96b01cf039c569496b846a0222073c0e7158e02248db896b163e2574576496b81ce46dc5638b6512d641048298b7115ee2c3c5c0804320f125ae5b2896b1f11498612b90749f133bcc5944b658112039c4b591b7158e498482b8b651f122bca930cb4122e62bba82bc0330bf2179c16882cd04a6070c0dd82070a2125ae073808912d6415a8eac033264525ae119829105e60bc417a8b1b236e2bdc142826925be2d7c820825902a225aa8dbc033236d415e0738ac70066022458d8b9716e215b482b8af7236f01247b450578466064413492df008641327c4caa50fad039e5549057165a415c04482e705e60a4410881e116360b9c17a80e71f1146be0f08b2ca33f0bc417382cf059a0d341aa866f075d415e82b8b5ea2e745341fc5057806e0b3416882530376070c17982e701120a4410c855b0aaa2342820c12126b1404e75393929f1303644164ec580522c960f48f08912709a44494b17850a2b76134886c9537015c762916492bb09a490a47c990fa14f443c40f58bf2179c16882cd049200dc38c8511038502265a587c9163603d40448af68e33092401b926082c7091459240898e32022409a81091f0e1e248ea878681131c64044804315ba25740b18b171535257656e87191f12257403c810526b12c5e16782d326b2041403c86f31d5e4aea56ec71904624c4c11e8abd1f022c92044c71901122b749898a9a95bb1c649ac81051ebe1be47c7935b02664c6a0b1c02702c5022638c80890de625749ac810500ea01e4012802f046241047c08b3292bb2c5c8db8b091f02091c58640899d5e3b8482b871900162b74099808912ba08f489a4add8e32404c00082f105ea05449ac8105265a01d24aec2cf05a6040c58b47198e322b4c56e895d006641048b9804316e145ce7579057811604cc809d35b161d2abe1248f8092bb2b74757895d0e32415c55792972025415e56e905722e600ec55451739d5e0b3c16992baa0af1c6454d8b138076069a56ec78712ba3d645c0495d95a61c648b98b0e8e33257438c47ff8ffe2f4a38cc13501322e0493287190f1a3d62563c03320812a9675787871f0d257656991df12ba00cc776904116522d940c8803120ad257609a8aa5202605b63828f8f025f041c98d40f596361f245a582f105ea0b3c166919f158e03ac0a880f5158604d40978acf049e19dc1aa834f020a0dfc1ce8aeb098e05b43908eaf26a904be09a80eb15ba042c097883e81eb03d4084895d235e2a624aec109264e2bbc017946281eb042417882f501d6054407a823112b903d609a81091ebe1bcc7578eab011e022c00480f5043e215a3ffceaf1d561ffa563d19f16362b1c99f8ac51ebe2da43c4936f1eb22c4a9b7c13326b70b3c1698102958b04cc16782d302062b1299fd33f15a54d56047914304ea2b641f38ae6a67f044c99f53478cde0d3a563cb1b233e2b1c9ac812516bd4cfe7af932d8df23e3c98d4ac785e60bc417382f502ca2b1a993c24b1f014c4e013926ea33f1f2458d919f16954a5e0999296a33f478c57b8aa90076467c96fc2cf05a604cc09a8103161d4aee996808aa52f0b3c169810316254a36757878723cd498610094529f0307fc7c047c98f922c6a8d7c4c3235d1f265a5809305ea0b9c06f83e91552033c1f987c8a463045482351bf805a491a8d7cf432035410616882d3208145ce0919358a2df00f40d3c1a71eb1458620a9230a21704949ac51098c1a4b9a86cc4c31171422e12c8084a0f3026482c5053825a19dc12c935a8693093c100850b26be0d240de504f848e19dc9af4fc5801a47d27cad07908f53c7e78f80c707d205946584f53822a32d27a3c73d1f293c7e06394989dbf3b7c2374e9da2be4ec2526c02f235d25767c480788dc3086c52e83b1037d15362b5916084c309147a040c78126031c6068261149a031c2a68d89005600f41d9895d0ae206440418da523be04846d68d3b0132113c3704dc387da364c6d7495d84a236ca1bac1232242006407e810106ea414a2a6c0c7012630340638a4d04c2362401e83b312ba370c6d28dad22ea153469d4dc3a3be36926b2c78f07f925761268da4818f031c130809312ba35926c9d1eb26a935961d980930ae22e4c61e84bd07ea))))) (q (q (q (ReplayFast.packedGroup 6 0xe442788317036a0acc16e85df0626065c96d80e4836b05ec0bb839109e20b641988317138e18c418981d7032e076415d81b5004603fc4e5c2dd0bca02824e3c9c713962a0a1b5c46508c6236a198c31706d60b742f0833088bf1184425845f1091118642988e308c223daa6cce39048632a21b3c64f0fee09ac1b353e5805210549f2548f8956523aa6bc1051e4953561fc91630fd1290e1dc851f084e14dc0608a429e4f11547934eab9d561c8487c5067827a129c22490669f33197c7cc54d3a28a38d2990c13d21ea4c8487c54d1827a416aa67c04323653ac675890ea8c7f18fc74f86110b0d45368a683faa99b04d45e9cbd30115532e39b913f28cb09ac0099138a89704f489d5449a2861fa424383f6944b2da451247bb8aa61eea220c427095611029cdc31f2891447627a8e5ca20b15c488e506584ea525a3d2c4ad08aa04dc9cd90650f4a00248824a81a8ca36c24e4c02b2895271e54089c70a7a2722540c5430a822a02a32cdb309ea3622197c32f06e651927fbc2f705d20842396cff70e5a3b02a64c02720751e763ce9046a97b026422780292979531e3de8ee10a5d1efe3df83faa6230454988523d807a48f2903c96322c60ffa8bac13d21f1449e06890ec9e1f010c8ba4ef9881a04021c5c6f71e221c3c8934389a40e3ce218ac2cd062a0c0a171c38b05c60e224bfcf0f22590d6e1ad835912fd377e77c8ddea98b010ca615045876600f482254c3a1d645ec91a45458a8a1de2769c02b1da553060f081e91be11c4e09b871294671a0c5194a2f8d4228ba9fcc02d27f14d9e1279366a71f0ecc887535f82b64e3a6eac4bd1ba942ae1d990aaa21b08cc88648b1824e22c207acef301e949662e39258a20f092c9af40c38186441a590c06116412ed61aa8bb49513504c54451278052449a055c01901551bbe06790f28dbf1b7c37751ef897247baa5fc0d1088d52f620a8fbb0f424f927ddc4b51f7548fe01484b501aa48faa5dcbd31db152e6013843d20354bde1e292f691b33abc3ab800d21d51c4e32b84b1020e033c38941759f3e52ec6d287af1fc6352c20d8cad11b213440ba8e3507c6217409f8d1091b352ec6d28fe31c66236425094b8a97752ec1f18d10a9770f7471780d11f3e041402190f529730f7c71a48d988ae23628fac3b323e94166088813500221bcc8ce800100064162a5bc0010fa14e4628f939107f141fe015907ea48707a492154b5804e10f2a59c71d02813b1e11b8ecf000a3b1aa58c1e1248552be1fc9169203d42461fc90910f0d52b60f08f08a62300a425a80d5262140e62b59039222152ae12081a8a3e715ac8f954a984da3db2a53c075294b1bec39d90b0a6bb010c7ed4fe59fca4d72a51c23d281152864b1877b0e1244aaa03c3cb0b96501aa4fc0fd0f963562a4ec23d0e79298e31a8a62a937105446f5499805e01da790cf210fd1525e4b19021a042521e28f93e0a90b1054708521b9a8a384c09f8d08947f322c90d8a3a9473486c6454a37947228dc21d8a3ea8c7006400e806aa44b0de4912401b803e006c0355441996e32c465f856b094211241d9865f082a0f6aa0bc23f048638029f4d3e9002d2a3620a8cb483170db41bc818a946b2314519ca33146a1a845464a358d3228d2546c6a7151928be34c869f145d4f0e154831b27855006658804318d54fa612282431bad4f9e00b8c990482322a87cc4ad21f143ce08a90f29d5304fc82a8ea92285231e20a841b118d0b868e5811905c14f563808f54a28b00f49818fe58ef61bc47f24f2d889212a48fb4f27805a3cb479393f8a0cb42d48329144a48b1e2c7889244a7a700b484f83faa79712a41fb916320314f1e33690c2814f00a405353bf848609a49f35397811a4e0e000811500123ec2753cea7045d4de612c8430a62310549884bd39d5e2f4a9bac14923ad4dc612c866f242d4dbe25c91f6a6b7009c03d44ed82424a720e9c1d309da14d29aac13522854d1e11993d2a0cf109c83387e8a67f1a9c0aa474f85ae1d3c0f853339c1608fc6f04cad882a38ca63eccad021e31f2461c69911854cb6a1d88f8a5bf0bf4a00524da49a3b5a95dc66d242d4a5e0888074881f103c06180a0a4cb01845bc519f847a456257fc3550aea01842fa85e7059e0b341cd8aff048e04ac33c834ea0470fe43c48b6906aa289611e900484c300bc130421f944a087c81140f78e2a03da1aacb9700c20d545698b6516bd2b1609390d486ab2e5c03082cf059a401c118823504722d2c5af8b2d264e0d541cd919f15522e041a78ac5020a0474013865b174a01d49ba8b0ea3b3001476751b787d62e7a8cfc2cf059a0e6c127834c86ab093c1aa489b859e0b4c44d50538496080428581bca08319dc9f44bbda2f644aa5ddc3f922f640c25b2c12724d12cf611a8b569677047c9ac4b0987f21e2439b82330a5d2bfe16782cd0736091c1a648b1859e0b3412688b095db00a406a8f4e958b0b3c166824f268d25ae14782b691630e6c1a648a9849e476244dc14902050d5616782cd0cee04ac1aa45159d9e09ac073c7350535022616782d30a2901860308b970112039c448c243200d126624c91bc8cc72b0c09a8ac4834708d4571406181120b344b58b5f16ca198c45486fb0e8e22c4529829b00c2227c43f88910b7e160412a8533113622740d1853f1679) (ReplayFast.packedGroup 6 0xf843488bb5035e16ec2488adb152a2b7c983843e8923408c5bc446187c21a440d78b4b0b7612445da846115b512461f08bb50ada06bc1f08bb520462ecc75284911669211ea4c8b2c8ff300b49df47f5806a4e8a3f8cec10f7a1f0c7578f91296e4972352c5bd16951a462ba85b10d0f0d545a846338e86189639b90488c3f0d545bc460b8aea0d5416882cd03ba078c59a80351e1a06ea301d15f1d8117fe43e88790a7a21da2dac1dd274512467c082471c61118656f8aeb098209f421fcacb15fe2b3a21bd265081f22c45af434587663c3a195c355155a16bc55e42d9a9820bcc17882e705ea2adc0f18a9e837300dc9d341af835e16dc1f78b4b15ee16ac2da9173176906d606a94ae836711548bc41af8b6a2de20bbd159154503ee1d9857d0f7a4c243ab8b55089e226c58540f384d2404c3eb40a184d22bf2032c737032244fc00ac01501e6474a031c5c90b19017e93981b301420d141a384790836028403180650366452c1cf83171dfa06bc0dc92c3071e05dc1a28335068e0cac07d805f08c103ee166806b28c601347f580fb036a0b6202fc05f081e217446f88e1086e22aa207c40f11ea22b44798861086f154c07680ff0921103e21b843f11d6008c07f840e8acf36743fa8d9a891332ec0898db2883308dc11e8c9886871634074433186e21a4216ec3311ea63212031d27301420d0c03191c10c420b7418b82cd06d6038c1c784191d590dae01a836a8713045478a41ada29a347a031c31701c602841a2834703020cac031407d846e377a031c0a1073606b403e82dd00c6122493d8388891308dc64f40638142018c1a18882835b01f403182dd035a02841a1914b0302220c1cd8345068e159c93d832b0911159e1958cd489134f747154389846e08ec6ee43318232044c6d6407d836601f2189c36f06da272a03ec06501420d0c24480a1068a0d1c195806500c60b740d680a1068a0d1c465884711aa01f40bb83130af2159c47f431385ba06b40898dca80fb0d1419a83130af203fc039807c862723fc45788630d4a18041c4407da5ca35ba032c61701420c5c032406381420c5c031861700cb180c321406380c6182c16e80a1068612240c084e5080a2232031d27300ca06cc18982dd035a02841a1834500c601f41988e2b047a327a198c3170661159e21f88dc862702841a283470655019618b80e50142452c1c781770302182c1a18345066a0d1c03280630bfe42942b380fb036a0b6418945ff81420d0c8a583bf03020b740d68345068e122419594170bfd182e05083170c070e7c07145ff99aa09046484489910e223c21f888488ef0db434344658d321fe222fc03308610b760d982dc872b08d46ef42dda4e602841a2834708ee47041a1803505ba0dae0fb856685bb02841a28347066a0b340da914b02ee0e3c756839f27de0b669eb862d0c66121458a8bbf05ba0b62198c0a10736038a195c36b08bd0b7616e832b01da212c3528852865722d435288ac85bb2184352886885b3214445980ed10cd06b605083470686163a050c317072a028416c81f701c902867898317219a06b416e833111660c5c050839505ee0e9c0c08331087e22b216ec1ad062e02841ca82f7074e060459883a90d2e05dc24484650c16192c97387f10fd61f843ae82dd0c3e0cac2ff843f12d2180c4b845ff81420c5c1ca82f7074e05dc433432b86c20caa244c31701420e5417b83a7030223dc24481ada0de238c18b80a1072a0bdc1d3817b030241bc23b88db16620c5c050839505ee0ea434b83a702ee0cc48378463035a25bc513836101da192c79c87650fe60b742ff92e6835b2cc4231831701420e5417b83a90d2e0e9c0bb818105fe0cc483782cd0c02259c3128e0b03c607a46f28c351fd600d40d646258d2e118c30086250fbe1ec497388aa92cf259c4cd838986c203b4325838925cd2cc680580a1072a0c5c17b83a702f60604837846188c2212a4e5c049012921ae285856288c321ac424439588c202848378395075a06040bd8849214e48e2435c43f10a10e5618b82cd13960bec1ca80e28feb129c2518d988ad31fd49624461862e15a4230485f89523d920ebc4a3229906b60828b3105b203fc0ec81d7035a0212230c10513960dbc19880ff020a2cc416c92a303ad0dae082836b08c112466b686351ae1122621f890c890b1244244886b090a217a541ce3d1c6a12bc7184489890e122447649cb862e437418941d586da075418941d9862e272a0d9c3170ad1028618b80e515060c5c16e85e50142187c0d982d900c6017c071839103b206b60d6802295070c5c071833102ee05ec07f45698302038a2b3c197037d075e63e8119179106ce0d98f50836f15aca5141b38366187c15a82b3062e0b643d68ebb01c906ce16c81b31ea2185c71b82010ad2159c0db81d70575124647c88e509222182317c50b0ad10c567e58e38836714ec18c8317279206ca0dac62f06e20c4a0d9c31701ca0c5c16e85df03660acc16c92db032e0c4c1c880e283670c5416c81b3057606d40db88fc862b0c540d982ad03ae21ec2a0890283af0db431881d706250c560da8f510c3e23fa0d9c2d903660ad447e81b585b20c5c0da81f515060e4418a90dd8bbe0b72541c1b505b207fc86e41b5836a452a0ecc317059a0b7407285df1d5a065c96d41b585b2)) (q (ReplayFast.packedGroup 6 0xbcc14682c311290b8e04483dd05c60c1c18243098bce0b9c321430781420b0c178808905e60a341e58894860b02845e18b01175a37c4886873b0e0e3b62171c08900a203bc050803502ea514c2c082e32746067417982f1051a17d42f382e7059a172c2a883a90cf60c34184898113de27e44fe830706090c26166832b06160d2c4f98a1f142e181c184434b86160b3421f8a1513e20c160e48304865725f44c4933f13150c365b6826d15e50c260e4874e860b18343a742e381de05d401a94530b0213c41298af701420b8c5738ae30ae2453c7ae42e38fe2005a161ca5316b609d457842819406274c50285810a7a28020d7c03704a64dda077c0a101120f740ee8b4b173e2bdc0d78b7081132de4050808906aa15d42ea856105e60bc41438b4b173e09ac44a408981422d2c5bc83550aea175c34b80ef173e02241aa82c3243a3abc3c18281158e0fe43c4878f16d23cf43a3900527620a64561428195ee3b645b8408986aa01841f68b8901122c3c90484550f0e47d414042d78ad61ef43c193ff0f861d24757826d0fde3b5c047829d0a020d747e2848f008219343fd42998ad64ffc757826d0fde3b5c047829d0a0219241ae8fc5091e01043fd4175806a4e9a07dc4e701f31ed43d484fe81df02845bc8b4b01de03e48d78aa881f30d545cf80f5037213c42a640f5955200a47a08ad281df028416782cd01ea1a5c0778b5b16a201841aa856b1c16487c1cf8b5301f20d441a6865b27621ef43e18ee11f2205d41298b270a5e03ec57883e9169d05d68138acc81f3382c1aa856b00c2056c54782c3020a049c08e8acd1616113c8138f57005a03e43798f67275a182432583b7076a204c3e2876b05c503be07a80a116f20d542ba85d501de05d41358b9e82eb2d7c0ba806102b61a5c17982f1073e0a1c16782cd130225d41ad897d060a0d2c1c3898b0eda18343a682d682eb0d542ba806105e60bc40ce8b5f024e0a1c12e897481df0d542b6853b0d2e0b3c16680ef02ea26644c7894b0d761b2436286cd1346267c4d0899d0c92181c8968463259d05d6077853b06aa018434b80a1061a116c195817506120d7c1b182990e861cdc1ac89a70d76273a1acd04902a90cae34b865b0d8a1ac435e857d102626ac4d387bd238644b48878568861303bc0508061061a116c29d83550aea1a5c16782cd02ea0cac184912d02aa1f743ef874b06b225dc4d483510b710d6634b80a1073e1aec5b6835913a216e44bd435986ce443439a829886571a5c4d3881506b2273435d87eb0c96273c3fb83671e721a2414c910f0e8105d634b86c90d6a1b1c4d589a502ea0cac3f5445b8a761a5c3b087650fc21fcc896817506b3269c362835882eb1a5c36486c702ea269425a910886b31a5c4d38951139a1b34884846313850c361668991073e0d62077c06102b6028416782cd06fe03bc4c7830d06a20d665b682f305e20b34135828712f90c361ac86970d861ac435e8993132e265418683870ed20cae3fb84a9258903be1bf853b00c2056c1aa8697060a0cac1ac83870eda1da43b5874d0fc21d743fb87b1225a03bc32d86b10d7a15f440a89cf0f7a470c88792c481df0d5434b80a1059e0b341a88b6d08b644249ac881712a62c3407791a888b715d422d864b0b723ce4087894688b7205c4a989cd23521b1c22d89c48b73183416b819d04b50cae1bf853b00c2056c05082f305e20b9c17a82cf059a252c19589a106a217fc2dc8b668bff0dfc167806102b614ec19589a1060a1a5c26c899d0bfe1ad44d184a925a63cd452845ff89b217d417886d11e961a522dcc2cf1022118c22e917886570c1434b86b10d7a268c4cf897f14a106be021817784da4ab20bac6c90d7a26a207ac0a10bea0bcc178868f0bae15d41aa8bb716a22ee4143826b01ea25d459a82551c6103d605082f305e209ac886828712ea263477085830e82262c34e8298814317e42f382f305ce06bc0bb80a101ea15d42d885af0b5a0d541958ef304322d443208bb305b22cd41f385351752437c37487290f92272207ac0a1035e179c17982e701ea2ed419585bd0b7208643208bcb17822d640f4863510f903d60ba85bd01ea49922dac1e709ea2a6a07ac1af05ce179c0ba85bb0c8205dc2fc85f5116203d433d851316d616d4444890111fe0acc21f88ba8b6b13d45944175835e2e3c0508aa902ee02840d78b4b05ce0bcc10c81e90bf2179c0ba803703723da427880391d8200a4761446189ea21da21fc6a71c7905d6289920310ed028605086a5014205dc0d78691087e02843488bb50bf206bc1798177158e14d42f382e716a22ecc2dd8aaf0c82144c59a84f502e910fe030843f155e49ec5a3443f976a2e3c1fc920322ba1e220bac8fb111223fc15885410bfd02860bb8ac7035e10fc043817508c215d41aa8bb317520284305804325591186019846104d2021c14882f305e20a1443f884b0b6a096a425d2ad00723da2230cbb520ae11845c781e322e62cd2230c29105ce0bcc109808705e22c5a0bac43f010e0a440d782f302ee0bc417385af02ea084c1428add158e2ccc2308bc101e637c2230c1e3165905d682b8174887f0fbc57b417787de2bdc0bb83ef07c210fc5bc826906aa15b49df800500023b54114443f95b62b0c8b9835482ef0f84230843f16a205dc566443f88c2) (q (ReplayFast.packedGroup 6 0x546050808904620bcc1738219060903d60448231006a514c10380df014202241188b3d20ea2b7a06fc08901be08d40508b4a81df090c0d140df8a76037c07781510142022411882f305ce08dc56680f5164d0546050808904620bcc1738b4115c603d61829075043103be06f80ef01422b347798b2681df037c07785af01ea2b9c1ee83e315b23cc456140f58a760b9c2f385c50c820bc42d780a1011208c4179828720ea08647798b43168a0b641358635131103be2ba835506b22b6a06fc0a10112037c2ba835501ea03bc1198b5081eb02840448233168d03be06f80f516ca03ba07ac0a1011208cc56640ef8a760b9c06f85c505e217d42d7868f0142022411882f3050e14cc0ce8213059e0b341d7834f0afe03bc1f182c281df0b341ae81a1034a25f206fc0a10112085c1198b588143022407a85c902ea028406f823b15c5037e04480f50b9202840ce8162814303d42e782e70bce174432082f10bea16f434785c9011208c417982f5059e0b340778bcb16823e041828abd056a38e4050834f069a2c8c33c847101be0c1a077c0f50ba217242fa85e7055a19e4156817501ea17242e7808904620acc7c08305055603d4077910b011208c42e485d101420542183c0cf287620f20a8c2f505ce037c0ba82f101ea16f4044823d15ce2a5456480cf07c62b0c0a8866304ea2462156c17501ea17242e7808904620b3c16682ad060a0ad41a7823d159d0c162fc85e7059a14440de42ad82ea0acc04441759dda2cb40ba8217847602220bac0f50b92005a07ac0890bea179c17982f105ce0bd407a81750aea170c2d885c706aa14cc5db868f0c822ee45d98b3504722b6c71891e311622ab410b8b2101be079c0678921124a248c2cc86a112360ab448e42b3847a2b2a0bacbb501ea02240ba821e81430e6c050421f886e2b4a0bac245165903d604480f50b861c640ba8bb481eb087c2d8853301e9087e5da8089046217e42f382d1059a14440e1803702eb08f456940f5811208c47c082cf0aea16c41aa834b176e2ecc07a8ba907aa2edc17982f107d22bf4147928881eb15c41dc851f07a2087a077c5f50bce17242e8867a814317d42f382cf059a0d3c1a6812b0cf1022604480a1012603bc5bc830d01e903be1f180a1860a022405085f90bea179c17882e701de0cac2e785c90ba214cc347864105663e042898017174a05d44f489ed13d6166435089d5055a2762159c32b014202242e7853307ba0b9c2f385d10c820bc42fa868f0b920c1415382b3060e2c0c5e58bc1175e147c13a89f914321a8450a4307860a0c1c13a8af6860f022415882b3054e0cac07780a10b9e14cc17885f50ba21a3c2e483070bf2179c289817506bb0b9c2f38641130a27dc5088a13141e1a842a08bc486570cac5bc435b84ca1f9a077c0ef060a2aa4569909315ed03be195808901de173c5bc40ef811202842fc85f50bce0bcc17882e70a662de45548b8f0b9217447768511172e1a3c3208ba5042e2cb44bc89af03ce0acc12684050cf603ba1accef316690d2e55685c915790cae195902315a50cae044830d87e610da185c96316e10c1e01a8904860b02845cf40ef9dea3f1c34e86a70d5229f2044c08907c603ba171c685084e23b2140c02727d906e627a872c82eb480c5c740ef96960bcc17880a1051a02242fa85e705ce0bd418282e30a76294c0778175085a1714347864106162f320bac089060a0b8c1ee82811e622dc2077c0a1011203bc18282e303720f741408a530a760bcc178828d0aea0c340ba8033060e212c9d18b32860f147c44e41758aea14ec2fc85e70a222dc40ba851f060d0c362ba853b05e60bc4146830d02ea13c419587f115cd0cae01993a2861b15d429d85f90bce144c5a181e309ea2612140c089060a06e41ee82e301de0bcc17880a1051a2bec52980a1160a147c4c389d703c62bbc0ba84f10b022c0ca4391170f8d06e618282e30a7603bc17982f101420a3404485f50bce0b9c0dc830d16062a642e281e90d1e190458382c3131a0a044c484050d3e260a186c30505c603bc17982f101420a3418681e9058621b2186c1b9060a0b8c29d82f305e2028414680890bea179c1738abf157a09b42e2868f0c822b04185c281080a2264450869f114506e618282e3014206e457b8aa903d200ec0bb8ae714a63b920dcc30505c614ec050857501de0bcc178828d0bf2179c185851103710c2e29d80a105b22bdc18584f51686488c0bb430b814215d429d85e70bf2144c16c8a5313090c1657b808901420bcc2fc85390a6617042a4851d01de0c145638175060e2f1c1348ae3218a2d02183c0a1173e09b42b5859d0f8e2da44238ad2860b2aa417880a1011214cc2e585c101de0bcc146830685c703bc04480a105e60bc417382f505c60c142e58bc316022adc136903100764ab438082d916d23dec56f803728a6094c5b5430585c602840448305080a0c2c17982f1051a179c17382f50b822f0c5808ab70c822f14161803b0ae22264450869f1f690c2e04482e301de028457b82f305e20a345548307973e00ec1368177060e0a740f090310e021c1c5b48f3d0f9a3dec1858b4516820e14a1687ef16322ce435184d711310c2e185856b0fde0c345758fbf03710c3634e93b086172b8c01b8e3904a6514a183c03b0fc61d02182c0a105e2) (ReplayFast.packedGroup 6 0xb5e16b93b0862f080c01a806f00360c5c0dd46798dc61e4a157c31b055e0ea2331c17b1f350e9e18d82af074d0c8e19185888c9b078401d92ae8c2b185416640ed81da0d82325c0a9190a041c63f4633849a41d230bc1d30045183672f911d1bd9182e2df89be8c0f0f7c1ee8e44872b08c483a807d80fa0e543b78c948bf7026497742c3a59a0ff20e6c1cd058517b612a85888ac3063c9d943338266060a18cca7514ee1a9c51540a9866604340548bfc854b136496440a9815215841528113021a34ec2a4802d020a0c642f685fb1abe358c26086f507f517ee3388d4a8bdb041408681131a761524861810d1ac6041408681131a76152415283190c0e00b42fd85ec8c0f0e6c6a545fb820a04340898d3b0a920a9418c802d09823d14853823126e608f471c45ed8bda130430384cd0bf5181e47b88f50d4e22e22fdc4c11e060ffc3c48b6900ee08c49138fef1c7117b64628a330bf616dc2f68d5c8bf72314a1d84cd1ac224446ad43199a9619dc9a686bf073651bc127837306ae489c2e387b7063217ec6b98d7b122235f22fdcd630bdb18d4462890d0d3a2302152c5ed054a043401685fa8bff3d0c86745fb9abe17e61218f408beb3d0c92e42a5821a352c08681131a76152401685ed269a356c152909c8bdf078c8b245ed821a35122a0c7c71fe502a608c80a9021a0ccc2a08bfc8bcf3abc2b58757001a3b5a2dcc189282215467a680e48a83044c0868d3b09ae04142a0940707be1544a114569884e12ac3428a408aa30f8478b85508a8304342b485408b2740848654569820a04340898d3b0ad20f7c2c983dd09ae15ac6a58d551aba356c80c8f310a3e45c421387790eee35143e687971eea11d42cd80c9082612042214593821a164a2b4c113021a34ec08285690b72357c1ee84d707c2508c33b866d1e3a35446a68d531c7a18d47988e0b0b920f7c53a84ab1c6916e61998113021a34ec08285b917f6160460145b989ae0f2ca0383e107be101c2e094231b0235fc6ba8f17291d16661e585c1080d110631a84408b0319dca11455584d23b9a199c5490666044c0868d3b0aaa16046ab459387c235822c0c0d51a9649b47ff8d5e8af718d425584448ad304342a04561821a355a2aac333021a15046ab45519ab63584a478d628a830f8c6754333821a0ccc2a0454d94fa29fc3538a3086e716c42c64333a00e04340898d3b0a6604146a28d4b04620ccc016943f1abd0cce06a833303ba45ac02d43338cee0e6c913905106660dcc15b4549821a150608c8d588a6700b494545138cde16fc2c4451185da0ba40ab44ff8772147c52e8a84892715b411d857a892318cc14d435984660d62242c1e100560c32238c2f705d20862235c23921f50d861b08f3902821c7c3b1436f86de055a04ad3cd028a007404a44638d0a3fcc2d083d90a3a124c21183c287b711241ed445b9f1646b4235443f80564662032c03100c910de2518449249110d613a823b222910b61f58e34883f15ac11e82750fb600140008ed52269103e2b58ea48817090c88887bd0f863abc7c88ed7000249721c3d4a91c1501b602783c900d90d9e1208e0a86c70784955435fa56a450a07bd22d027e115404c80f70e010d7628f835984d63eaa1a6c51f04d617b21a5c0350657081c768431f8b7e42e2073c0e722190c3601d92050dfe3b5a185c3f906131e24183c73722190c1613687bd0f861f0416b87830e921e3c3f7829d0d460fea17ac6fb0e764432179c4b504f902fe05f80e285e300ec4e042e78b624d8a16cd0b10e721dd44b142d18f9a3fca167c23523b24272166c31f0c810b0e1bc9394856b185c85142b3881610ba156cf170b190aae0198287841a3b4210fc12d1e55085e09692688427109c1ec84a904261e9c24985932412458c1dd42138f1a48220f7c1ef009a012c9e841ef80d201ac0fe8eac834712ac0f74159834617d417885fb05ea084c26b8b3b07c20f8c1ef84350d2a05642428b8884272e040308aa90bce0b9c2fd82f5083e039420a80d5106906be04c90fe834b15ac3c2406180c216445a5809301120bcc17885ef034206bc99d81ff034a0f2c7eb828f042d06be0d78ad3169606840498af700c2164404482f305e217bc596828f04260f2c10683dd1fae085e20382bf0d960c22109d0b10e721dd45c783dd061506be5a59075049a2d7a0d0cb4b0922087a030d1b700c206840d1c1a309222b4a0d1c40f169506861f08b9e80c301840d081a317620f745d541a3834649920d2cb4b264e07fc3fa41a38346068417a8b4b01260bc40ab8af716e204f41e3885a8347068459083dd163d068658d8b8922822d2c0498af682eb4a5c37b870f02c702649f2415180763f6a07ac51f1f5503c6342849681df20843ac40df88924c52032c0990476064481e80650dba1c0439c808b01e2474a050c2310a5d022605080ef01ea2d6406f8b57011208c40a88b27047a2b347058037035e1554a29415181de028407a821716b103d605080df01de2d5c2ba85c10d0d03be044823301ea15d41aa80ef01be37c42e08b3481eb022411b80ef011208cc5a040ef811203bc2ba8ef306aa03d42e0823515b503d606f80a101122cf456f40ef811203d403980ee81eb03d40a8808904620b4416681750aaa058c0e14175811208c416882cd0376058e01b823715c5)))) (q (q (ReplayFast.packedGroup 6 0x4504459489d84de237c44e84bd197a322c4568c98913b09bc44e8033097a3d643c48f8b11c623ac705908b290a048445048eba3aa3d643c48737221a38ea471c0332646378244ec26f11c6227421f8c2491c709bc7ac878b1e2222748c78c16913b09bc44e8f5891c30c247c348df91563e1a45dc031224d052e1f5814a9173530c1f58cd0916b41e46ad48b387d6396a458d16f183522be7ac91691da522b618483fa8fbb1f7469148ab8f121cdc7308e11221a37b2450c4691a89227613788a10f163c443c48737113922863c58f111f9e306a44eced3221a3112137c26f1b5121b606493528db7091ca2a463789523d12301c56d27263e5c751448789ea180a1dec241076644349a3873b1dc21e3c3de83fb08b24ec2137c6db0c6e21b41378c0d012633cc44e8db5144a010c38087730f12450c1de848707ed2276049841f19e521f614782fd00be49e231bcdb304de21b46d286db181a21f46da85b126c636b48e78dad094618da43ec09319e6533c6d8887d0e0244aa43ec09319e62da48598d89266a472c6d6484b9baa373a137c26f10da212c6ca487784aa496a425c02d109521b61378c848fb31e24167cb690e6e0b3a392c1ff0126092c2e1850b23120aec1b58ebc890f121c31b4653a4fa353a274cee10ee241249db91e886c314bc7cb93b081eb09d407a426f89d209bc32986db1b523bb41d98c0d2266478c69d8db319e6010c0328d8884df36a4274872504de22747cf812d0aea1f64705426f89d21c947cf812d020a44cc69d865304de0d846794525a3f6425a1b0c3eb1c1638d413492ec84df13a43928f9f025a00cc040865306c233bc2928da3008609ba274cda90e4a00cc274911f1b4a093499481211a7636b42278db3076621a2274c4e9113a21b44508d9690db365443e84e99b523654274889d00861c9401980810aea21b4292826f1b4521b632988ab10da366a3afd2b522550f5e30287d686c3194c43b40b98ada0ecc1fb87890f0e1cdc89f91eb1d5e1dc4116844d22861fa405c83608353004c1eb875f035121f643e88ab911e2272451c7891f161b22450d1731b791f668b98e3889d322746d483eb09d21f641fe8f6507ed22763298cf291371e243c387371d5e3b3c0058ed6911f4a343eb486d90da36e2444ce9b0f0d21f63298cf922e6372a43cc3791e460a3243bccf10d7a369a436ccf90d7a3732329c6db0ca6024c6064869a27e47b2329c3ef0ca51c9636d8c0c8ca7194c36d8da91b6a3034392885d9f3e04b46d247b9846e0d32392cdad0ad60ecc6e146538db61ee4392885d1f3e04b46da8e0b0ca644346c347b99b521ee442ecef31b651ee66da87b91b2a15c41d983f91b261e2439b910d07da363a3dccd9b06163632392cc0b182a304c77983f906123022329c73b22b516562df90888417082ca2345259b423bcc6c24365805600f41d9878705961e1c1b287710c52497a274d3cb1b8d09e6126843084ef08e48ac41e580560ecc3c487871d5e1dc475a914324be472478482770b2a09e405c81e50eb24bcc42e4365805600f41d987890f0e1e2c75787711e223ad48a1925f2392015c0e58365017207943aa87250e3a1ee429284e90eb247ac22781408c6f0fac6d745a7807a1e1c3c586371e220fac2d3865300ae077415c86b3066121763aa844f2965216e014915290a709d45764637807a3abc3b8808d276e497a273c029016903e627380f90c6d1b6e5378da884f7064411d856d04f64e4a328c737047644049a190ab04e6194436d484ba5163212423c02b1649152e9828ed284df08c40f6c275224502d601d87870f163abc788808d0116481480f827104de02d40f640e784d6078411980e685970b2416586d8839f073c2a58ee8907b010ca664111827e0444872481789be23ca059c69d0d422432057c415086d000e0598003015d20568bd944a90273f747c1481186f651da3fdc8fd0a86241a3fbd1f91dd226c23fac02d015201ea3f9c3b308923fe23f8c1e318351fae13292148fc70e7c36b47e1812638323efd36119691f763588eb48f932ef48f347b18242422a176c26b04ea343210cc2ed05fa0862152c12b0549184608794bc83b31a5c3d840bb81760762166c61105991cae1b893ce814b1cac05247c5805a3c6a3e1c02d1cf1083e103820e8f6b515c7eb47b187e63a1a3d4c1151f611e4e0ad8f1e8f1b4c9c808478596763fd23c1c13f1a751dbe0548ca88edb08ec6eb476b88324a0c70b43ab868e0eaa32cca4b0cb11d969f493e68cb332ec11c8df28a1338e411e8ca886fb1964284428b86fa0a2a358c6b104ea09ac68447639c160e146d2476185d63bba3aece0d0e9f08d4658474da66632a23a5c51f19791d2673782751a3d1cd69488df4816f009c7bd8b69016d1cb60138f4e8e3f06440f090448e3307a41864717824e01fa37ad0bf0e2e4062371c2ed1e5d1b361fd87870d973abc2f2c275011d10ee4ee89db0876278a187c5e5061d1b26227810f1f751b1620d84108d8304740a480fe8d7f034492746bda56a3b62169c2d3013e141a35dc50b19711ad601a850b0afe1ad4a3686a5006a142c1ea46b58d4a00d4285840107a90b3636082cc8d6338641348d228d4b15fc46846a3889240fa348d3031e921dea347c24302ee09b40008ee28d133ac47af41cd86420732343c1591635) (ReplayFast.packedGroup 6 0x2fba482c3eb04de37bc26183f70f0e1dc43c0930327ea306c8998d3c91c30fbc68e46258c4a1f5a457d13319d520f61638c1a8f9324946214651a74a310a2eecd450e26384a226cd1d0e2633aa078c0cd01e211343af844d0ca209bc21f83f30bba238436180c70f7f477c68846c39f3e04b470545dd8aea115c1d9826f07e62fbc5538aab079e038406384c30bba034449d8c2507f6175c98b84cb0d861b1c12087870d2e30fc4a0893f0f7e15bc2288601205d1946137857523360fcc06b855ba74a306a225c44b1f0d11361378df5087e31147cf812d1c75052e01594ac81e3033413780f1029639cc22684fda3be38e2226c4fd1c2d052e06680f104de11340a5855b23c603841f98c41079e170c482455b8086156c019937909864934705455b984a13f65528ed8829709bc02880e1029600ac937414b80a2010c1f9814b079e130c8a080d91276132c6f7444d889a311427bc03326f238ea225d17b26a903c613780f10896194469083f309ee024c3e444f789fa39cc12d812d1f3e2384618444b9be603c613780f109ee19b4225825104b2194441e8033115e01241f68e370b7e161c71a842711a223a42ad80c100cd20f6620826f0b7e03842eec3f3079e2412225d075089513ce39b84f288970fcc22585dd0896038413783f3005640ec41e8e69018e3472225c0e104de112c6128c410b7e08cc068892c889709bc486802b2076112c734490d81c209bc41ec4cb07e60f3c26180d9127513de13783f309ee094412c83ad115e0fb4271883c91eb3f2470548af9a122384691483d9c163f2486c44f7889a0fcc27b91e30bbb177432ec0c7188917768f18bee89ef113413783f30bba117c07083cf184a034427b45dd889a41d461944f7846624a2279cd0f221a34e2226c05101c209bc1f983cf01a220ca078cdf101e2113427982591bc1113602885bf04de0fcc07083cf01b224f2078c26f089a33fc1f68c1b226603c2279d0751835113601e826f0297052c6fb444b81ce384a1d3c313074d099e8cb907e82973f348b48f8281e3052c6fa8d3d1bee03c46f7414b898e12c470340d79bea031c67f40cd84de052c13380cd11ea0334137883d121a052c133844d0086533422591e7032208ec2b68bd30f1204cc3868737045a0ca406b444d8ebe325a225c435190509ce39b823b21564d0c88087bf089a112c13984f309ee177206bc96f020503360a5826718d6052c13380cd04de243425e883d012632646458ad515a21972066c26f0296099c0668bcf087e319a066c26f121a20f40a5826707de12f41f988af0522031c5f28ae5192e2ba401e8f5900561e243c3878b247a1cdc3b88f1101ae033492f8057039209ea457c8af17ae10fc64448af897a22bc8cd8bd4915f22bc5498a970cb924360a58267196900560c8823b0ada1cdc00a8758907b052c1338cba89d3516c3da426792462434274826f04ce37c441e8d5d12fe347c48e8e15129638da41ec97f107a347a4bfcb8d172212f4049865d1c29099e491826f121a13a4133897b12fe26044c1812112961db40c891e70f121e1c39b8eaf23a6450c19494289307099c2b689211c6a10d41f58e3a930309bc1338043299a35146a5826f008653341268435047635842db888c92ff010ca668dd71a7a25f64a58de092f72474137496f812e00c43d4426784ce0b1c4b7897b0126382c0908f9e92f734244bcc94b1a2125be1d9896f012635149c2897787de38624b7c3b31a1233ac106844f270a348c2db8191047615b48198d1104ca4eba1dec09307da384a163ccff0126375a133c4bd07f61e244b782410e6e0ecc0c883bd23a60b1c1338ba107de2be24b8cd5b07da33aa4b7c9691bde0fb467f4969876612f406f83fa8c4b08cc13486250e010a1614285a8924709bc4868923008613a444789679c2e41e44a9cd5f12a338e44a5c24d128f04849944923921a13a46f98923124b34840498e16924709bc95b8e7306123d62486c26f121a397c6f680432986396c21a83eb1cc124362748ded1a36024c70883ef06163982274c4e91be21944620465d87660fec13387888ca310fc13742cb87660b2c32844e984de243432e8b131836310c21a8c45186609bc2b68921187e08ec0798c250b6e12f41f9824d079e479c4ee878709ca1a2c2744921876611248a4945c8e2312f420a80d11ec61c44001491d897a453232ec26f121a45bc490891c84cf1cdc79e8241032215b47608fa5272644fc8e9915709e613dc32e826708961772490c3f318362fbc1f78c45018e0ef4612491d84de243448cd16f18852446163822c921b37b4137843f187923fe135913891432fdc3e4c0c718c115ce2b987588297052c45088ff0126478c1378c6b11ea024c8f18c6b0f9232f247fc14b114223fc1f7826f07d645bc61f914117dd2416068893c91ff09bc482919b11fe3112482c3f3018e311421f8df491ff2fbc45ccbbd1eb122860a5826f1172478c0498c710086228466b88fd977a3e1a45cc14b04de22e41f58ded187a451c72d48b984de0fcc44e8d1b187a10fc4298e0291430fbc45c8c70913b031c730414b84de2274450814b11f723d447bc3ef18d523d68a088df87d632da0a5c26f11be052a476c3ef1a1123ae1f58e1291bf47541f78d11228210b20a5c26f097a0fcc1e7814a9143227413783ef1a36)) (q (ReplayFast.packedGroup 6 0xfbc1188de106ba38ea345c29117de00cc328865da6f23442249c2db0772112c13742db81ae3f8c16d84931315182e7f18bfc85b729bc16d80d702523f8c1d983f90f123cf43c3856d1f4a443c32d8f4b187d0b6e16d8d5f0c16035c09490d505b62d944918d3c8c17035c09490d505b63f8c5fc830b180a0fbc30542db81ae0b6c249c0371ef90b6e04c80d71fc60b6c7be802518861c7c6f9445b9242348216dc0d71fc62d9461989231bc1088661f934d1865035e05783b91ab2035c13783f90f121e1c38a8eaf0cae4d5416d40d7815e035c019822124fe38ca110c0af1ab2035c11083b31c2221a48b9845505b71a2c68d42218066397c06f8e32802b00548f640d7815e29bc61e40af81ae02bc03983b9044209bc0aa82db1276024c6758043298622d47ac87870ee2258c1f58d6085b70a443ff844f1eb21e241d9916f227e1f22110c0af114629bc5fe803324fe352a0cfcc1b09ea310a06bc0af01ae478c1dc8bfd22de09bc5b28d4a81af02bc776844f015e09448f183f30772067c110826f071212f47ac87ff0f121e2c22d8f110b62035c86f865d17dd08861f991e3077214ec1e88251223e2d9444180250132113c1d98c33007a4a6c1108fae833f02bc03983b902aa02645b291e31866447c0128b6504a2478c1f983b91bc238dc1e781910b864dac441904505b6067c45240af931a02bc45183f90f120ecc6af9173227e11244b840af89263b140578257114641d45fe4493815e01cc1dc8155114649ec6a544878f123cf424940af931a02bc4b788a31abe121c69e498f897a09ba4b7c0af12de228c8ea8d4a92df14ec4b740af815e26364518d4481bf049c84540af8766223c45180af1abe33ac1f683f901be356a057c8a3111e152c7cf810519d60fb40578d5a8297052c5f7498b97fa052c69e4989806245fa451c8a307f1222644483fc930f17348be47ad8f5a4d924c2c3d110e1149602185248c172fa460287d7278e0fac7578c0717fe1e1ca17454b80e60ee40aa83b30a964f7c5b2860b130a382c2b883f901ce1e248ab8d3c930b2d947058b6527be248c1f78df4924700a40c881e1208a02646a5460ba7be309460d8bfd089e0fbc9a38c448a97182c5f78d090a9633fa305c15b130a1d7c491860b1c3126166128c1b0fae189475785710f0e31141fe898387d630fa4c0cde121be2fb24bfcbef22da33fa4abcf3d046e44fc7d2845d12ad25be1f983b912cf0f4410a887103d21fc24accd1104660d741f78e3a9283378486f8c32908f33fc684884717dd24fe261827c924b03a490749238b22248c1fe83eb1bde4bf470949238f0e0d9475787d71bad248697e8df2902f0fac68e46b7a68a0ff2345c3ed1cb5182e01e8df51a464be4769416b9dda09bc0b583f90852249471c878b1e221e2439b8c331d8e38ea28ecc431abe1c4c73341d5a33630ca0b5c26f1f0e10a428582570c1623d486a81050f221c9c2618fb682ab22e413781d511c205540b58cb923ce23dc1f987871d5e3ad41328771097a47a428e86b70d161394465855311e51a2e1f985b30b521a2c40b46b791ee1e1c3b891e90a3a0fcc7578eb504ca081c25e841b0d6e139454688da8d6f16cc2d485630d6e23ca45cc26f03aa3d64470826f02aa05ac3c58f111f9e2f620eac8e102aa32d40b5ceed02d5069e7e68c3282d7069c137816b03aa15b449084bd229a23aa0eaceed1171007e00f804b03aa06ea45cc1a702d60ecc1378f590f1222e42b691eb1a3e0fb473248b9834e09bc7ac878902d60ecc2b6913f22ae47ac45c88fb9c260fb468448b98f123cf47d282370cbe11744b883ef1a4a34442d982530242256207cc7890ada3cf47608fa5046e19843c387710f121cdc07c925e834f05ac0d38eed10eb45cc70841a787de346a0b5c8fb24d609bc0b588b9034e49ac7ac87871d5e3ad41328875040e0924a1841a78086069c62148b99172010ca6183eb1d2122e69358e5e82d70fbc68f926b1a410556470826f02d6248c0aa8c6b11721d7c66b415582aa09ba49dd19b17f924968cd8c2482ab0554492492d8086069c6224925924a24a63af8e60924b0ecc68d8d23270a2494494897919d524a61d9938519d63424688825302420a243588237022a2552492c4bd07f61e2c7888fcf17dd248e470816b124609bc4928c6b117322e465e492584de335c47e8c709247248c492826f1de639cc6218d21008652ec4b3492584de3bcc74c88fd1a6d248e137803d034e111a0b5c26f124623841f6816b197a32dc22484bd124a0ffa491c8e107da32d40b5c26f02d6248c0aac19d082a0552492d0ab0f11248e0b5826f07e612f47798017102d24169ec878900161cdc47f416b888e09bc1f98e5d1cc2031c72d84b1246a1e243c787870f9a1dc44828c3d0092417c060816a920b38441d991c90e2309ac89f848b1fd1111e7798e5e82ab130c1fb87891f161e2c3ca811501a244c43888155088d23ee7798e6c91c309bc06688fb0f270334645826f019a32f43c9875f18d51e4e26183f70f121cdc1f98793221a3262078c3f3197a031c64c40cd819a09bc07883eb115e23848a08f87087e30fc3c38eaf26aa44cc6ad48e1a2823e1c3c3878b1d5e3c449aa8d4302464a947cf8c20915f0fac137890509860fdc3c38781124623849fa83ef115d248e21f890d87de) (q (ReplayFast.packedGroup 6 0x34e06680b900ca005403983b902aa4f7c4bc8057802a046c86893df1a4200549ef8bef07f200ac01e801527be2bd457c829101d61e243c3878b0e6e1dc4788925f00aa015c0e480d301960b2c13d40cd8172019400a83b9019a09bc67f8093116103369ef8cfe8173019400a83b9019a06141b280330f5e09bc7ac8789017210fc22683bd07de11248558e18889b00cc22587b112b1112e00b8e39022a0484427443f897a09f205cc0151a1202e469087b11a210d960c2853b002a0fcc1dc83d1042a211c9ef826f1eb21e2c78890df12823094090811503c625320c2c18506ca238c6f94365802a0ee467f93df07da09bc4b48dee830b00541dc8cff27be22c413740cd819a005403983b90f5e0552066c0cd002a01cc1dc815527be01940a58d08819b005403983b902aa4f7c0328cfe817313d425e83f90f12090408a818480cb01cc1dc806504de055406680b91cbe0d9421f91e31cc2446c61e443f9c223cc4730436580e60ee40328155019a09bc05c804307d6530c72d41e58052534205cc0432366079405c892d23c639ca05cc1e50086530c00a80b9087e112c1f591e3187d07967ac87871d5e010c8d980870fba3d643c38eaf0086530c1f587d71c2502e602194c30171033603983b900ca055413783f90f123cf406681e5085a37b20f2c3f90f123cf400a81e5097a09f448e8dd6830b105498540cd877201941fc878b1e224a9413740658086005408d806521a203340c2836525fe48fc7004185802a046c868853b01d246c40c282db802a0fe43c48f3d03cb10b416d418587f21e2c788853b07e60ee402883d122aa2332066c0150236019486880cd030a397c00a811b21a20794225c951188507960ad8b991be639cc5ca81e51efe0fdc1fe8e75093e460c7334185819a005408d806521a2397c0668015023601948688185002a0d9608d90d10fc906162c8815b1be60d941fe92a8819b06140668928830b0334032923f0ebe0054622894b1c75033600a811b019a061422580150f5e30f2225c56d0d6e00543d78982830b06141f5822da28a396a0c2c02b0b22056c02183b306ca0fdc24f81850e6e15b411d81911312444c11640cd802a019406682db92fa306a066c2911bda00a45978b2b016a0ff405cc3eb1bdd019606680650ebe3862032c0651c22375c00a815b01d61db40c880b902d7128c47540cda2e6019603280cd1d8a4bfc6eb40cd802a1ebc4ae8c2480cb01940b58e1700ca0334708416b82d60334490416ba5fa37b2066c0510a95019600a87af1886152c61e401580ca29bc00a40659dda0b6a00ac065002a035c03983b90c1603341fc87891e7a10b469e406585b63bb40b582db00ca005406b83b9089613f48ca844d0b4e09ba226c5b107de4d8c674444b85b6005406b80730772112c470416b80ca00541dc849304de113432883b9092609bc0328051002a035c01480cf0e3e05ac93b8d7a8e3f0ee4249826f00ca00543288029019e5344043871f07d635d2328c3b9092609bc032801500e60334226c44d0b4f446c6b0444d802a357c24983b904de0b6c032801501ae09442d883eb06e64aec01480cf0b4e53447c18d78889746546af42db802a0b6c6a240658ca2005600a919b01ae112c8ef844b00ca00542268eed02b601cc1dc80cd07f21e2479e88a100660204118856d1d463782450c15b077201cc06683f90f163c445c28980889700540ad844d05b6035c03983b9114204b421480cd07f21e2479e8f9f0852112a450c2db1c15177613289ca8a3b3ea4097444b982e10b62b6823b1d4501962258015889a035c1d983b904de14747be802500ca10b401e80150a3a035c1dc826f23be04a48308de0885b477c7f18b8517dd019628e83b904de035c09480830462418422683b3008610b42ee8f4b0cb63a740328df48bbb17743af8e68885b113406b851d23be10b42eec043076615b48dc451d8a3a0b6c47d80d7077209bc7f182db228a309228ec0d705b614742148e0a8a3b010c16d844d076601946eb444d81ae1774226851d006617be13c8e388a3b11342ee88a30bde056c1f988b50a3a228488d8e728a3b17bc22683eb0a3922d6083809926aa43bc292870318b61dd44b183eb18c111362ee825123c6228c2f7815b01ae0fcc45a844d1246031c49dd1df1c75248e8f18251116a248c88d8d229247478c12888b517dd11368f183ef07d611345f748b5820e02649aa90ef0a4a1c0c75787750f0e258c7c18c4507d64aec62e45dd85b6385c16d85dd0066035c452d3791c1517762f788a305b6309488d85dd07d63862451c5ef1146056c1dc80731dda2382451c5ef02b60ee403988e105b63bcc70b45ef877209bc249c2db01ae124c7058b651c2d124e8ef91951c710b6e06b84930852352c06b82db07f21e243c38eaf092610a438a83b904de195c9aa8e3507da156e2148d1089270ee416d826f23360b6c1dc8073019a124c06b83f90f121ca42ba82910ab6090401884f50bdd1a2e29d829112cd124e06b868b0772124c16d8073019a0ee4921826e8fe304b47cf471f87d649ac67694c51ae5124e249865197fa357c01980d726f2352a249c0d705b6124c328868b88523bcc71c465185221a2c32883b900e6033429d826f020e0a441f9871f26f204b401983d1042a1fc44a6471f877201cc0668c3320ea) (ReplayFast.packedGroup 6 0xee467182cb19b10b4613d801517ca0ef400a809517c241a45eb826b0d7612a410983ff0b2a1e3c1688be684f7021c00a85dd002a09ec1128cbc84f7005421f8cd684370ee41378095002a0fcc29d827b0a960fb410d888b19b909ee1d8853b077209bc04a801507e618ac049804904364d5c31b851f04f6176467386471ff909ee23e83b904f518de13783f31206176426c84a911e118ae00a8a6717c90ec600a83b10a960fb40498cdd272232822a5c015077b0fb45ef43b1802a0ec45338cd687630ff43c38771002a1d2ca48421b80924d5c01a8a5d0dc214c41d8821b04aa484a04ac3bd002a322c04a916d0a95182e00a8cbc8bf31054a5f45dd882e31aa2a5c3bd002a2f642a585dd00860ef400a93d911bd011626080448bbb0ef404a8015294232f22a5c54b012617722a5c54b07de17761de85a7802a31aa2a5c54b077a025400a8c69194e0fb45338ca08a97152c1f683bd012a00545368cbc8a970fe43c48737077a00548868c78892308cc24844fd9e42450a245c3f90f0e1dc43c787cd0a3e15ac8d990c10b36122c7e244e7802a32ea0dac0270369124e38087730f12512222ec78916d214a213dc4a9084e09ea22cc11304dd11369e588b282ab30cc0aa8c448897279466c409594de0252223c01507da31aa21fc015044a32d221bd145196d075626e88f2812b005404a83bd191502560ea83bd002a2c4404a83bd002a10dc6708c75087e334c8f393cb0f0e3364757912b088d10fe00a83bd0772238421f934d195d111e1f58ce2887f00549e58cd8886f0ef400a8bd903aa0ee41de88e1012a005465d8273a8de32a204ac1d507720ef44708015076610dc0498a9715260fbc5f283f90f1202545ee84b527b609ca04ac3f90f121cdc04980152726099404a8bd107da06cc5ef4437877a00546358015279632dc21a83eb19790ef60b29291077a10864378dec877b4a441dc826f200e10846f983bd06ca37ba1ded29103aa4f2c1de4421a00e005452543bd99fe0fbc6fa83bd1bda15c435b83ed1bdd0ef614883b904de20f401e80151eee292c6f9836527b237ba1b9c3f91e121e1c0ee8eaf23460ae21b2d34d287906ce1d984a9042606ca1afc78501510c2e26c93c48447026429241d583aa005464c822304c321bc7084223802a32646eb802f07720c2c709826104de130c1114261802a32646eb82611c2e00bc9a6874d1e810c2e00a8c990f56375a0f9c1450bb9075629981d5002a07cc1858cbc869b005416dc03d27b2105a165c427095209ec67285d90d0a23a4210890a84f7136433688e504e34bd4239422584261ada0f9c015191507561f781f303aa34220f9c3ef03e6075467f802f047e18dc40b41f383aa066e00a88f680bb066c02e41eb804e17e20eac0f903aa4f2c47541d587d64f2c0458dee839705941374185823e4f1a07cc0152796237a075c23f005e12ec7a2408ba11e433a02bc2432135005602b808b002a00dc07c4015802a03aa0aac67706e5005602b8123002903ae1dc807302aa2384075808b1f3e0fcc4bf83ef018e31148b68df481d7015c075801482ab022c02b801502833df400c91df052503e612484250029022e02b8015226603e41dc8c250116466c137408b811603e400a93df1a1103e602b80152266015c00a81232546050400a807307e60ee407c93df0d161e4a0a0c057002a048c951814082971e2479e8fa48283015c00a91330116015c00a83b902824f7c457414181160fac0a08d1c81f3022c07c4141a28a2fba07cc14b19fd022e4ae80570116085c705408b80ae0054899808a81d70d7c09980d781fa0064890408b80ae005409192a30115029ea3c90e28117022c70b80a70d7a31841f593cb18b5029e0538e73090a37ca053c3eb228a399a045c04322e627046124057814e022c2238056814f015c77680a6815f046c83040a7811601cc1dc80af02aa029c7088d1b046e0d34069c3ef1cc102be06b93df0116346c053c8750117022c7768056811702bc053808b00ae0ee43d7826f1de6112a053c08b00ae0ee4053826f015e034c1d980eb04a6251a075cd1107da15b46c98e3481a70fe43c38eaf010e517490a86b122e623aa065c237008615b481f914d0fae116479f40a781161ebc057408b80ae3bb402b83b90116029c1378ef31231029e053808b00ae02bc9ef811b21aa3482053c057015e046c86a808b247e310a045c05700e60fcc1d983b9011609bc45c8f590a761e241e880af22de30940ea82530242255a045c15b015e029c07593df011634247628bee81170fe43c58f110f120ecc02191bd29aa18ac8b98c25169200a442d80552542022a053c057033a02bc9ef811b014e032c684828907660fe43c48f3d1a221ac41298869046e3e9422e89548197164468483f901f22fba053c19d22e6479c6128b4d1692139a045c02900860ecc1fc921523623c24a5787870f1609c40e581eb01963abc788875501161c740a084371b26089405340cd821e08ec42140658892128c0f983fc80af033402b8065002a0fcc68d93df07de2272066c01500ca015c68d93df07de0fb41dc826f115648d472d40b983c63e9a02bc065002a0fcc1dc80b9019a034c02b826f1eb21e2c78890df030a024c06383ef188906164bc8bee80af034c06680b900ca005408d805721a201444a582db1c71)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e6c1af8488837f005c0aa803d008e025400a8f7303ba186c244419982aa011c80d8105016e19dc0cc8f110f164d041fb416b837e05ac70541bf82aa011c80d8105004e02dc0cc8f110f160fdc24f909d1e56385a0ccd18f02ab007402381bf02aa310c188801d02aa310c0df83b307d609ec61f4155833206fc05b801d012a30cc125904f02aa533c62041bf803a011c0df8a4f188506fe00e8bef016e02541f9890d188a0664063906918820fe41de851f0f1e041411087cd278e143c6234199803a011c2998c24816f011c15a8199016e467c72f40b783320b8c15a8b8316fe011c04a819d037e0a441a68e61299e45ac72e80b7038e441c75787871efe38cc3378e62869b0b8c15a8199012a06fc2d883b9008e4c4c137824b004e38cc1cd83728623107c62242e3808e0ad4013819905c650fc72f42e38332346c15a81bf012a41a41f78e5d236a39820ccc047056a04640cc42b5803a0ad20e6c189031a073415e42b5877630f20ccd4b9008d03c60ff83a2803b011c5278047003a066404a829101e2014400a87c9084600b403a912f0de5066600e80470a66385a00ec0f1056a0b8c1dc80950b22066404981ff006a011c1f983bd022602a41379365003a4dd41f842e3856a03c42c88047012a0ee41de8105022602a41378143278e0c447058e1b04aa19dc9a68e131f2a4ba417142b5877202540788591037e06640ff83bd006a011c1f9811926ca00e48d98e5c837f0ef4023802d02324a2c70841998496024c0ff80350a16170c8299107037e0dac2868f1303320ae429c828f0ac60ba415a92590c8503c61de80f106aa0d3404a8015084707fc00b84890c3638e21a6c095087e4cd41de84230496024c02383b91a462e8c1a68458887f0ef4211804702323982211c423012a092c2d892c1266a011c1f983b905de1162211c3b9012a011c112845885df092c0ff80350f1a4d9417790c8882f137402243bd9fbe011a078c0f11ce60fbc69093cb25510ec6054908281e30ec407840f991da3862078c0f901e2011c1de90b71cc10ef6078888f089903c602380f11a4639841f68f2d1cd10eee437804687630c4470c83ef1a120ee402183b104de382c9a693cb1c250ec6a6188ea86230fe43c48b6902d7148c02340f99c323844023811902d646fa078c04707de21bc68d404781f203c447e804681f303e430540f1802a31ac22380f9008e056c00a83f301e232f465b80c7246a241464c429f8cee17b2078c3110a7603e4023815b012a005465d86bb197a3dc4078826b07fe1e3c3c887470e4e32a412a8513197e03441c293a9053e05c409981dd020a510c32543118622005463580f9008e00541dd83b126960fe21ddc15b07e6031c65e43b181f2005465e939f19310c4600a8cb88337225414a88b681f303e40cd42d184aa517a164c2c9122106ce2298572808f011c1f581b3002a32da13dc27b092506ce9e581b284f744fc13d83f70f0e3abc3b89143091a1fa213dc48308fe13f2112c24b0b621e340ff85df0bd245f430d867d0b1906ce00a88f7008d032e2519420808f005465e804701961d7c2d340cb802a024c1fc878717b24f0413d40478196011c1dc826f002a0ef40d983f3010e025400a83b9044a2f641f680490bba417c0608427095223a49f188e4844b005465d83f90f0e1dc43c787cd0f1232641d991c907da1c4465b41b3802a139c1d983f90f121e1c39b8cb519324f6c63f8ca9046e47149b083290d8232da065c047077209bc00a80cb03660eec06581b3012a0fcc1dc8225006a07fc8d9803926c9089600a91b3236a010c5e741b3802a024c0d9831117c106ce04982248197005406583b1019600540d983f923661e2400580430e6e23fc63441b3994a3cc463b40cb87e61754065801507720b441f68cd90366109c64088e901864f32188c01507da112a168c3f30baa02541dc91b505a200d4024931d27d614c429b8617139617dc17e855685a300545eb87b917c5032e00a80cb05a20c441ddc75f18e90c461688015012a0ecc28f91b307f246d401c80430f1e1e1c3c5831118ee31c43e68771275a1e542b5848b0b364304632901d082a31cc34184230292032424e935309a631ea168c0150766024c1128cd307f21e1c9b083ba844b00548da8be307da122c5ef40cb802a0894043804305a246cc67080cb19a50896112801518ee0b443dc8c7487770fb466c4225802a0fb41dd822519a633543dc8c9e8777336c66c87b91941011e023860a869b02541f983b9006a07fc9b28ff10fd60ada023c095069a142c023824b28c1011e023834d082e00f400a83bb0b4d105e00a8095082e1c945ec4417802a0ef62d380430777071464c434d808e00541a691b519710d3604a801507e60ee41a686bb17c200d41dd824b03fe1eb21ddc015069a0ec663a86bd19450d3604a801507e60ee428f834d04960f341d894cf179d0ec601a86e1119d0d3600a834d1e6231aa1a6c015299e31a2188c015179e533c5f042d1802a31a4a678ca2808f0d34023427b802a105a10dc019246d011e0438575077209bc04a801504361aec16883ed009209ec103905f019203042ee8015197a482404a819d0f0e1e2c3b88795084e4f642548443088a21cc47383bb008e183c188852109f61cc40f842cb8ae24e2a13dc2d101260fb413d801507e6) (ReplayFast.packedGroup 6 0xf5e06a925487474a048044373847e1cf21afca4d193105b61f783e702d90b460688442854304f46f7421da91a146c367416d8332015468b835f04de05b48f18055043a37641348f870f0e3abc047813d07d637ea10ec35f02da00cc8f18055069a09649b883b10862139470683eb02a6390c72282330439069e7bc8f8482db01546f4805506be05b42d5834d034e345c02a83d704de32c401780770de63abc7068269011e0fac09e8e44834f4d8c1d1826f1c8632c401784bd1e8905b60b6819980aa39020b6c2d106be0154137837303323764680816d1a7d06661af826f03320b4402a81a71a1634a426181e304660ffc3c4878f16d21d1c86782a118da4dc469641a786e60d7c13782d100aa108c0d38d6702db04d4134816d011d069e1af82d106e6108c0d3826e884709bc02a8d4707d6486470f437386be09bc0cc82d100aa0ec41b98c8d1bb2340426183ff046a157a1b9c055076209bc1eb83731a1631b41f8c4c30bfd0f5e11c823319350dce1d8826f00aa0dcc662802f14410dce13781a706e50ec601987b0834f078c26181a707fd0dce02a8e0c833338c402a8de300aa344c02a82d106be09bc71f84c307fe1e3c3a38e0b03c60662168c34d23c60d7c02a83731c82478c02a82d1074708e465842d185ce478c02a8cb1005e0b421b9cc8d1bf205946c5435f87ce0bec01980df069b0154717431185c237ba17dc3e700aa390402a8cb11bd208e4017807716d21e2402a920907d63912168c07716d21e248f38e4285273ba42d441c183c615520d3c78f0e8e06661199180803f07fc01a801f2871032e3c48f8b019502de2138c3e813b3fac04e8022812b047c149405587de005468c809500aa16c41f591e3002a010c05b936305c60c44727409580aa16c40cc80b726c641a404a4111808600546ab8c3b022239420ccc015196600540e082d10de63abc0cc83eb008600540d342d1917a37aa0e0c0b7038200541f78d191bd6010c08e83b3005e08e40c880770de63abc36c9143012e071e09980fc838301542d880b726c600540e38199002a0b446f5802f069a1bcc75783eb2286083c00a81c11b810b4600a8dbf1bfa0dcc6b441c7816e00541f78d1907d6005402a85b126c60254a3783ef1c9e010c1af88bd0de63abc0e39142816f005471840a59d5a01c202ac0a51de60fac02a8015199a015400a8c9d07de0f5c63740a5816e029210ec4a1041e25b205bc01500aa02dc10e82171c61087600a83ef18dd02de02a8015016e32741f58e25043a0e8c8a28c28844f3e3c87c421d802a02dc02a8c9d07d638940218d49212e1c0c3ba821d260630a205bc055002a02dc1f5822707ae0bea113c3eb002a394400a822705a20e8e01983f085a300548a08c86844f00543d7811f278e323c66784270956064411987d70c4a09a4380870507b21cdc3d38495044e04cc19493ee816f02dc1f5801505a20bee62792fd1bfd0b461d180151aad02de02a8015016e087601993791c61083e09e878280ab00541dc82fb014a087421183eb087a015459d811f02864f1c219820f046a00541dc83cd1ca2394c72c84270c6a276c5228a470b064c3423d420f833a16ac277850b0b0e083c16886730cce5134871405587de01541d8821c887b08741f7843c8747010c1d1443d802a37ac0458d188847087400a83ef07d6108c67b83d71b81108e1f583ef00aa00548a08e508777522405442fb802a0bec61d430181a220b217dc015228a0ad2107c63106020bec3168b37041e21aa0d3cdab21d63942052c0151c9e005470781a7216e025400a81a7014a388c665926b1bfa0eec97e8c4c8777005401984231ad202641f58e830a4a04148458e30814b069c00a843d016e383c04a926b07d60eec0188043002a0ecc3e892f90e0630ec0f080a500a510f60d38015016e00cc21e80df1c6110f600a84230086355c83c8daa884700cc00a83f18f6238c21dec09901aa4f947d9805a8777005460e91451bfd0e8e302909686e700bc8734095812a0054727435f983a35046ff8111804e04421a6d297233a34ea13dc79d2031071e9058d568383010c00a90eb26aa35aa04ac1c1038e16c404a801504f647343808eb504ca22a4718427b808600546d58689056907060e38095002a09ec7298015038238c2188cc3b1b561bbc72841c1816e0704171c12721a1070600a81c1187636ac6f5803103ce484415ac3eb1ca107060218015196600dc0e0427b802a478c65941c7838e087600a8e0e838f005472780151ca602540e390b7016d071e04a8043002a3bcc6f583eb1ca23aa48a090191aae36ac3bd87af0de23b7461d41c181be36ac3d890791aad06fe08b91ee834f00540ccc3ef1a3105ae1348233255905560e081d3138d028e0518c3a816f005465940a3a982389c0f38dda812b0fbc1f08055802a3462023cc990466322a00ec25520e1005600a8047296a055200ac04702aa14140aa80150dfa0fe40238f7b2036009c01e83b30f0e1e2c7578f111d6a015410e80a30db100560238155004e10f40aa8047002a406c7bd816b033214241fc82310f163c440aa803d008e009c02a80c91ee6077408280b7012a00541dc876f003a09bc68893cd028a00640108183074242f200ec155007a00740d3419982d60554023901b016e00540cc8d21037e3c443c583f7093e)) (q (ReplayFast.packedGroup 6 0x4b5481585e1091a3ccc15f41d384060a440ac869728de074a101c2930d2e0a440ac806b003a080a149c01d03b20fec3c38eaf05262f64635900d19790a4e00e86970522056403581d907f61e245b487871d5e22f4149429789ba29e214ac02f248d080e6598c3b1bd6346484a8e5683a7074c101839b003a3c5c14a42939bea33fc8068c1a84070e6c12781d3003a0aa20e9c01d03a612349dd84ee83a71cfc00e806b03a6081410184dd09cd080e14481d9052e0bb450d86a9098d074e00e824f073616249a7868d1d3e28d2035cef300d600740bfc2890525044608e80fe80d705fc00e81d320a601ac789824b0a1619dc100850d055d01ae0bf81d304960804829801d1e260ae4a399351003a05fc12581d30a16414c7898203040242948c6850d0e4a19a41a4833d0222393403585630c5e14ac1e086c50bf9044600a8111199d080e0e9824b0a1600740bf8f1700d60a52088cd190222393a0e9c17f03a619dc71e824b0b1605fc166824b003a1ad4a06839103fe080ca3882ba859b05fc125801d1e2e0aa424942af857251cc99e420387220e8410141d386ae05fc157801d059a3c5c0e942af82fe007478b824b052a0aa678094751d7d0a5e74284a51d150a5674384dd087905fe291817e85271ac444f42859c1e086600a8e0c836321ec45f8295113d05fe1a6817f025243520bfc219069a05fc30a801d03620a149dd854c83630864914801d27760d3439f858d03620a5c14941b1809e00d40d8806702f6060423c41b18362161a14bc3d5090505fe239817f08f5086610c92290527396470d8533197d086610c848c840707fc10142859cb2005472641d389ba074a112c0151c5d086674f8586840b1a4c34682e90bc21902101c51b2069074e47989070d3e242a0e7c4b90bf1050608d8140838708ec1b041bd84660d720ddce9f0a1d06ae11d8602832f012482f416d8b22290a0aac59109fd027634b831480ab18743dd401f82fa01ba00ec05507ce38bc0b6801f0a160072035d0a71d9a08140de401f87ce007c2d6809c803f05b477983ef07d60f9c0358293003e05541e6816d07ce01540d5858320ee19dc2b982cd0b461414723415587ce02761e688d0803f0f9c0d5806b0cce0a4c19886770afe080c00f87610509007e02a83e7035601ac3338293066215fc0b686b50b0a19dc16681cf013a0bbc00f409d87a2391c3fb82eb032d01ae1f5805507ce38bc02a83e7035605b414981bb03a600d4035809d02aa160c1a381c3079a509c27e81811d0e232a0aac58b04aa4f0c15783710a0e16a204ec06b02da01541f381ab052606ec0e9848b006a0b342c582550ec2391c4e381550a6a17c4783406b80aa05b41f38575052e06ac14981bb03a615fc1018b7500d60c6c04e8669075101ae2ba805507ce0a5c0d5857f0526080c0dd8b750b0a05b403581d3859a15d414b83d111a60bdc4668537130a0c6c10c84711d42233c29e844c837705b42d8824b0a9608942c5801f82da07fc01a824b0b620a4c02a83e70356080c8dd83ab0376074c2d48b75003d073e0e782a90b51152e1f385b10acd065e0cb90bc85270fac14945079e32178c2f8867c8a0b277c4f1853d13c1113673d8c4b1d023884662854b07fe009c84f429380aa0f9c14981ab0cee38ba149c4dd069a01541f381ab05263c0472685a50a090d3626e8e8711e50a4e0b683e700aa06ac2268583069a141c2ca83d110e20a4c45b444d82da0d3402a83e70356159c2ab844d1c8d155e01a87d31d7e43f419280668a0f05b42d89186833313840cc88f2813b0274283434d87ce0f341a642859dd20a121a6c6a503550bde1e886a4852f0d545d44293919a06f444187d3052e234c2a18e2084070bdc1b8836d052506ae0b683e7035609541a6406b879a01aa0d5d2170aad027601a8203035602749ce406b806a01ac18b8fea8b1f390c7968e448acf0f4446845578aae01540b683e70acd155e2ab858e8b2b00d43d645739c1608d4655455787ce05b402a85570acf095471745578aae16942c6405f806a0bf417581f724f2017c81a455780aa0f9c74f8e4d0a9b0f34241454b9cf612ec73f45379872391c0f48e0c803f05b412583e7003d148e28585868a4312a470944fd83324c62263c9fd0d3627fa0ccc199098e13f4a408dc0841f083c68e8daf026a356a107c20f19e604dc675451b81b6017c93c8eac8a270b84732450f8fa63bac0de45059f8250ec99686ab121d13f625984a51b7d131e2638dd5095e371a27dc567096238a2277c90712161a6448444e794f229dc34e8a2a8333066472c449580324e32249c8bf120e1a84485448d9212241c35388be8917160c8c5435786ae3962244c295108102ce46280b311862302241c8d511a61a6446b447f8a9a28bc53d869d145911363fd887a887f22246a5443d94f229d43508a2a86af32fc7358f2d1cc5066674a884a82db05b40cc42fb9dfa0d5a173c03b240a1bfc046416d87ce01546f483e705f605b402a844d18720b9c24142fb85f6015421f42fb87d605b402a843d00aa0f9c72183e705f6113402a847f09070fbc70681e125f6345a23fc2e307de09bc7228d17027a45da22cd30107fd032e06583fc889b0154225c3e71c5d111e26f885f119506661f38198888b1bdc7889204887f0f9c6f4443d87ce30e2211c0d52475) (ReplayFast.packedGroup 6 0x405c6ab431d89060b5c18e83790a0e14462148e3086f336ac09e8deb04820de41f390fb1cad0de66f580f31c810c762418fe30a0d0bf62588536842310a47f18123270e038c17485110c7a0c749c087b70ece1b3a0d8c2270e09055e89080372242048c00c8083020203f4288815705fa084412d833725c606c20abc15706de3fdc1bc406d840e01b21bcc3790361029e09484d924a64ce433580a689070b5c2418e550aae348400a928e8aaf00547248e5f09460f9c73983ff0f0e3abc76b800d26c114de40a83fe898f000476b448385ae120c263853681a7034c1d9854b87d2390a069d34701a514de00a8e43095245341f48d1a8a6b453468b44c785ae11242638482894f0fa41f38d228907120c16b85350a9614dc11b8c3b1b56393c25384df01b238c4129892a8a97152c29a8c3b0a9b37ac1f780e71cad152e29a8c3b1c9e0b5c2458d188a831c0400387588a7b054c42b453589060b5c29a92a71c6114de93d8e308a6b37ac120850f1b5614d472083e707d2395c9758d188a6b393c22483b301e634649a3852b87de395a291c41505122822287ce3109ff049c7cf448da02a4f52241c4ff09060b5c246850d802a32c2246c0151e5a390a0d2c1a51db1120e27f82d70a1a32d41fe8787090612346354483996a0ff43c383ef090632f2286c4ff05ae14341f487f91a35131e1fe84c70f111436251844907fa17d43c48007227d13be27785e68a0f1fe4659450599661fe468c44ff85ae32cc27ec2e11c9d13be3f7848f227513ae0f184f52955139e25485fe89c31364479425f895208dc12f89e6898f202489f445d88ba0fea252c82110d1124e981877b0de23f42246c4490ada1a8c0068756866307a419843518f6e0d420a3c4d90ce21f8a088c147065a0442189c3130cc5122e01d86a2837f11240df44838ad620249794471854a38c2231c4d902560e7c3389411031a1b5c19280e4889b07847d6443d809201a21e0c3c11cc9102e8a68d1c878313d46f742d79c26399c16b8e51075745cc68e42998f1e0a643c343a9802a39121b0c91d1d250b5e1b08e5085330b5c3a387cd05310dc637d87cd0e8e1bcc5c38d1d053239a21b0c01505ed0d7626f885f11e50b96121856b04da102c3478ed70fde3b6489d85010b3a0724938803f06d20b921a6c25d11190cc614d907b0e89069638481a4864712ac4794319870a087e1358235059e3e320ccc31901d61a5c0cc81d9043e38d20ecc3191ca20c640cc83230d2e03ac0ec8e3486470c640758daf196e356c084802d10250666075869703310c661a6835d0d2e03ac2598319003a395c3428e31092e07646ab4319869a38c4075869709c20d741a6801d063212cc34b8e0f1cae0e143428330863303ac34b84e106ba12cc1a6801d049e0c643428e5686331a5c1988a7906fe3c5c96a831906460ae21aec34d01d636aa1abc78f0f0e1f343c08462843f138c10f434d81d61a5c27184af11e50d2600a83e91c190d1e1f4826e867b4b2c7f941d989c65222075c0eb1ca203ac0ec8e3516ca32da0ecc0eb03b238d217bc3e91c89076629981d926c603ac70941d981d639440758e3501d62d9465b80eb03b2473c72d42c39bd60a5e135820281d703ac34b801d052e4eec78b814d07d2471c1e78a5714b21a9c5144297a6920a5a157c57104d60b3c2a0414d8d264b540a689ca852f007472b801d052e38ea0eac69703a90a5e14b84af003a2d949e98cbc852f0a5c00e8e3a852f007414b8b651c3232f4127823911190a5e075801d1c3237d4049906907d2159a075c0eb1ca20a5c0758b651c61080e2b8820322190a5e14b868501d61a5c2ba861f1966346403582ae852f03ac0e9c01d1cad03ae07581d316ca38d20e9c0eb0d2e15d41aa806b05ee0a5c7f18b6503a60b0c67e80e717d90b0e34284af04da0fec3c787cd09d5074e0e980eb16ca382a14bc2f701d61a5c2ba835500d60a5c1618b65095e0fec3c48737221a33f2161cb6504da38cc16183fd1a961e1c3d78eaf206230ca14bc1d301d60bdc7058685095e1a5c00e8259055a0a5a17bc0eb003a0aa65b28e3a81d71a5c2ba835500d6074c00e82a905ee384c0758c73192608cc44d8f7e81d7074c34b857506aa01ac07582a9003a0bdc709833d1a0a0bd617a90ce867b1a5c00e826d1bde08fc86785ff0df61d1c14e8a830d5219dc1448a1a85ef38b47028cdd05df13042ff42a98d2e15d41aa806b03a6007425782a905de22b417b433194f24eec5154315895e22b217bc1d319320bbc00e81d30d2e15d41aa806b05521a141498d0885df00740e986970aea0d5403582a91bae322c25782cd8fb20fea154cdf5095e38642ff8cbc852b15c46c940eb8d2e15d41aa806b03a607641fd878916d203ac7098cb7219e37ba075c1d9003a074c34b857506aa01ac07583fb0f1e1f340e9801d0d624172075ce19197a39840758df483a7074c34b801d04a20ab417182a91c69074e14a81d326c632a214ac2950d2e0a440ac806b1a32394400e8e570d0a0abe1498dea852b074c9b18e3503a64d8c34b829102b201ac6f0802f095e50f47a242938ae209d485882038f9e167a0e9c20303a638c2101c203003a0a541498cb7269232f214ac2030d2e0a440ac806b003a074c14982a903b2396c6f7811905290aa69a48e3a85271a5c9dd868d1e2e))) (q (q (ReplayFast.packedGroup 6 0x1236448838e88e30d5c1fd438f871e383a236c1190cbe409c3e186f907b211b21c7ce55071e3f8c03c86971c9e197c25b841b082a38c45328a5b024e0efc1a084dd12c21b04246438f9caa141c68c83e90a0e01e468c83ed1ca21a5c720842707de395c0a6826b0d0a29c450e91290865055e25b87c307b247da03cc15707ca01e423884fd02ae0f9403c8015071e32c2282c0151c9513f603c8157098f0f9410c4399a2e631aa1c7c53300f10c0e1cc838f060501e672c815709a601e47f18e31024e0e7c27e8e4f1fc6106c20a8849091b043c6ab40799c1e32cc0ab807907da3464241c01d06ab0d7472b40799c1e32cc72c8157091a01e474783ed06a901e60ab848302ae123471880790152131c37d852889fb052408e818880f30e7c12184d300f21bec3e087cd1cae47cca0587ee898f1cec36083291e511296269814926ea047c99c80c303121acc24e448d87d6055a241c3ed1a310d561ae8d30834b0ecc0d2415780ae00740ab8f9f1fc6049c1aa8483091a382c9d58e60891b106ca4d448387d20a221aac35502ae11c67cf812704490d8e71a8e2f08920ecc9a38de086ab143c0ab430ba1961de43e6939e84e300bc978415782ae32640ab8057003a0c2c1aa8cbf197a32dc9e384d90cda12a4082811f18fe02641b183e91962109c1388a6a86c747f4635435582ae015c00e830b197a32dc20d8a8d103e0a5465a4185895231ac1ff826d249a1e1c0068eaf218e31fc0c287de861732cc0abc057003a0c2c0ab83e906aa386c7098e191c1a084c1d986b71c22136433693391a8a0d8c3e2435580ae0074185815707d200547258e450fb248220abc05702ae0d5470d84d90cda4ce4709921b1e4e35121aac15700ae0074238835506ba34721aac30b00ae0d540ab44719cee4f1c0958e3a86ab15d41aa84a9241217fc3c48b69076e535c9e343b780d637da0abc3b702ae384a1dbc057003a0edc68e835d1cd10ede1858057003a12a416682e11cc10d8e118858c86170c2c72c435d84da15c411a82cf0fb61c04263430b88e213f472842d79a4639a43e58d60854704647194187802a163a053c77b0e124832036c4270545015e03680571c2d01b602b828507d20d7402b8e1105ae029c0c38e1b1c1e3654142806d24323512036c4a908c600cc684813d084a08c410883e700da386487d8dd6842338547058429061501b61f38033042201b21aec18700ae115c1ae8e0e830f015c70d80a71c1e0d8c1db81871c21118e6128d09248a0fda1dbcc25076e11369ef86111a890ede61283b5a47e34221b1c057014e13fc705430b84fa375a0d9ce110892128c70683b30ada4c5c3f98e19008623b20a2c2ed2245029e02b8c9900ae051405381651b29029e16b80a700ae386c64c82a502af0b84708414580ae383a053ce0b00af0b5c24180571cea39540538157025a0a946d981451abe3e7c3898c42828b39542148df3226605120abc0571c710516a588c42814f32ec3b58e55002a392491782692006482202bc48305ae06cc02b80a7028a055c185842906c636dc62394b11bed0d8e214801508ae0d8c22684b1246a1e243c38f3d0e6e1e0412f856d046e0b249318fa50c12118c9da910f0c4e19241db83b50cc9118ea588d3c889b10a46068d8901ce0fbc6da43638ce210a400a93fd093e0d8c12f83e9089752c46f4436387f61e2c7888c0d089a3622185c157014e015c0d98483028a00542b9425f87d230e20abc4830366015c0538145187638c4214854c828b055c2ab40a78906015c0d98145014e14140c3c4631f25029e16b8483014e061c152825e830f029c16b818704bf358c6928455027e12320c3c14505ae120c26c81870d620a242548a0c830f005422541479bd2345c1b18e4a814f120c02b81b3014e10a41528df7188e3494120864c814f38f424180a700ad05162418057025206cc72c92a32096118c12d40578366015c0a28c851fa62f620a2c533030d015e0c382d70366120c185825f028a015c62381eb197d015e26c805718fe115425484a480af02a402b4145828a4f340a38505802a0fa4726414789b2051a12fc1870366536412f8c4722b232fa12fc48309b2061c12f82d6869b35549cc8e4a8617061c24182d7061632fc3fc8d24863b1d1c3e68eaf05c9061e0d9848305ae396461d8cb304863dec37c8f8f030e36ac18e8eb91aad0c760d982d7090639640c38cb31c6204946d58c3b022643820c3cc3b1966090c7bd86fb0f9a1bcc26c81871aae38c4338839f0da61a0c2b6938f1c820f9c9c58e56830f13642828145279a38c40a3c147030e0c944db41b3863a120c0d9834d085200542b3857387d238ba2b3c31d090606cc1a6842905ae1176254914d1a2106ce18e82d7090612a41fd87890e6e3cf422b845d15aa2b449318fa50c12159c65e88ff002606540d94567802a0f9c65841b383661b9489f452ba29a31aa1a6c483274a14ac1a6455782a6083c432452b8482090c645431d890614ac28882d70906396418e8d190aae159c718456f832a19922b3ccb3048636ac2b386231aad159e0928113109d14ae24193a5063a34641f48deb19660b5c241831d1a32433c37986fb0f822ddc5bd84571c8214ac1d9824123ea15bc88891f308a241f22abcfe31966090c29bce3106f33f8c65984d902560e7c0c48133028a) (ReplayFast.packedGroup 6 0x11543e681f31a89017603483ed0082385c7098e0f01be017464c8fe30365037e1f4806981be01a48ea808b0082383c06f8069002a38341e480790b7e386c00e8e19193209849a68e130d620aba06fc06909fe010470b80df07ce3864684841f1931037e0208284813b04fc04c91e10e36440a045c0410116383c64c8e1500663f8c708806901be49ec70b82f31bad022e03c831d0082383c03482a504c101a60208e0a80bb01047078a4f1c2d010602e8fe301160fa40fe808b07d201747f18041002a1d7480340418116010403483e907da065c060805d00f2394472083ef046a109c72b8e31013a175c0a68e5904aa146204ec3ed06f23942034c5330082022c1f48049006a4d940fb807907da39447208e5307de395c1e6816d00d1022e020805d1fc601e404e808b002a0d2c10d8cb0813b01747f18079063a02741528ca8813b022c02e8079063a027415286b11a22034e11a849881770d9c68b409d811601e400e8891002d022e02e8fe3196634641aa8d1900ba3f8c1958cb2808f0f0c1598474808301747f1808b0082011c64583e91fc62b4456a8cb302b631ac13483e7197a15c48868359040643ec0f684911dc207241b4803f03be1d043a9829d07ca1da465b831514a1010604583e901160f9c0208cff05ea348a020c0790116017402083e70d62027405d85bf046a0d748018e7707f612bc71d934d1cd102ee1ae8df51eda39ba04ec079011601747f1804107ce005c3b280d30bad0106045807902b608d46f58b7716f6027468c83e70aaa09a472b81df0ae242c405d829308d6421c39b81450b7e0da43e3803f008239640868ff32965022e02e8fe303fa01e404583ed030a00546f484e71c89061603c808b07da07047288185003a16fc72b8e590d0a0b0a0c2c079011606141f785d68117022c00a821b9a2e1fe41ae8017003a392a045cd191c82022c6f541d38d0a080a0e0c05d1fc6074c10d81c103f9086e03c831d0ce20e7c910812b09b20fb40c692b923820fbc1a886d083a701747f181d303fb143465941d38382089403c831d1c82394c0c28deb037a074a0e0c09d002a345c6f481c11c8d027668c809d1ca507ce0f98ff2830b01747f180790eca0fb429b8e5081a71a5c7f1949500ee3d141f286f31d5e1bec3e687c101a6179c9d887ef2276123c1b840d3895239a205dc01701d6433a05cc06f28c64cda02ec185017201746f6927b1c65017602e83ed0172396c0c293df1ab2115406940b9830a01749ef8049006601e404480b91de649ec9ab8017046e2d8c1f785d50bae4a4c9f8820701b621342a9855d1c7602ec01184771022063c7cf817d0da2196c9bf93b0817702ec10d40b9830a01741f683ef07d213fc1b18e3a80d3012494983cd087901760c2803300ba0074991841b05121ac4656889680bb0614034805d24f6344202ec079030a0f64027803301720f2402e40b980d233fc03c80170172347a02eced1252607f42a780db07860f942178f050bee0172034c07900d245cc00b43d9830a00cc03483d907eb4c8c11243d980f201a400b80151c8612d429a4373802a390a0c3c0150a9506160c283e900d21434034818507da061a0c2c185196a346c1b9835d1cc10dce0c28d1b196a0cae03c801d0ff2005a0c2c069002a01e41958c6b19620dcc65e826d07b206142df83c9197e12ec7c28357077d061603c8069065631ac1b983d9197a09b418e8185096a32dc269841b151a0a2450343d9997a00546588cbb071e0efe1f28cb6871f0ff422485e70f0d0dce034832b18d600748b98cba86cf0d74725432b90de01a2157c4af08e1055e12180eb00ed01a628780691c9e32cc19583ed1ca2055c00e82af1cad055e72a824302ad0cae6598d190906346465987f91ca90a5e3428296863b176c00e85d880d301e472c8e4f196601a42df85b31caa395c1218f471966090c5bd8b771a32409c075c6fb063a1bca034ccb31c9e394c075804907da3944195801d1cae0d9c01a83e91c820f34034936486cf0fb472883731bd50cae03c82b587de17520dcc1e3037103ae6598d19090632cc72780790baa0b8415a409d838237aa034c06903ee05b203cc32b013a01e41f280ea86570cac10c8e0f0657027400e807901d60cac1b3934d07da005468980151fc614141ae8cb086cf01e404e80eb06564d34718432b813a007403c80eb07da0cac00a8289113e09a41358d2a8657027403c80eb003a0fb468c8e5704da106c2918e4e85df09b4a4b414d87de05320a5c9b9214e3bac74f9232813b027470b809d05de052c93d8e0a8297052c3c48079071e0bbc04e8fe31f0a38420a5c079071e0bbc04e8dd71fc6384425d8efb1e7a052c1df82311ded052e79e8f8b1c223bec1b3857d07b25214233409d80f20e3c0a582ef1fc6397c25d8697065634849ef83ed1abe137404e8127021e2592195c087002a39241f3817e813b1a5c74384dd0139052e1c7807905de0cac7f1869702960fb474384dd09fe027634b809d0cfe29da0a5cfe31a3612ec32f814b07e90cae260914c85df0bbc70b82ef06560e3a20cc3e91a110cae64c8419200d0bbe1c78079091a0bbc01a80151c920cac00a8e490d2e39b431a8f7f0a0e48bc2af8cba8a0f08c40dd890685df12341c7807919760bbc6f9448d871e01e424684c10a1a453427ec3e918d5)) (q (ReplayFast.packedGroup 6 0x80c61c4349802a080c724801504060fcc00e8e4b06c63bcc1a44363840602d400a80e71bd10d2610180b5002a32c43a7915884070d241018c4286a3078c1a8420386c63bcc101834907e6007405a8bef188a2c2460d436384060d241b1435586aa02d21b1c0b507e600741aacbef17b20d7462242038692080c6214351832208cc28a420386a20d241aa8ef307e6007462280b504d60fb461f8c1b221a08cc101873b1dc21a0c342878f0e82311c33680b505360a741ff81e306fe127c62085bf0da50d561a483511de630f41f68c3f016a0fcc00e8c451836443439d8d6486a30d2405a853317b10c360f4830c831b50440c4855103190d3e25a8458869302d41a4834f07d23bcc69087d51d5e1e1c1a88e6707fa397c2148e3886a30d241a78ef3252a0fa41a4834f1de602d400b82910b2205fa1a7c0b505220fa41a78cbb0ed6348413487e6869f0fcc05a829107d2007414486b110020d3c0bf857107ca0d446358cb700763ed43428cbf0b7e0f5444a4351859e0d7485787890f8e34741fd848105950d3e14886b11a4632f401d90a101190d2605a83e908b60d3c05a83f3003a0d221a7c0b5069e07841f9801d25f6348a1a7c0e701690c36014830c869333fc5dd8df481af048c06b433d897a12c4699432b860a4ec2189c26b268e080c24790fa85f7189c31485a085e304ac127867726e63dd48e09040843b093c161866f0b8e087492c42db803a093c4b5406b8b86441c336806a83170a3c17c80e503150ae61e788c685270f5420d8a3a81bf062c14740b5816a309405a8349016a0a4c1f580de852702d410c83e9016a34243588aec81bf148423140cd87aa43a205ac0b5019a30f45c980b501be088600a8c3881bf02d40668c3d07ce0fa45ec80df04420594606422197de31142b882751866088409593c7188e12bc19e40df97b2037c6224205826a0812097c135025d09de2b88292840b14741fc41df87de345a0ecd1a1131105169838cfe816b02d4066814506e6477c112414587d205120e5c0151a2d051605a80cd028a0bc43df41b59b6a077c6c4414585e2346a05ac14507de02d20a2c0b5028a06d41f9801d1a42009c7f78b690f12482440b41b5816a05141f9801d20020fac1898e66828b05140c3c0151dfd05161788c6a816b033405a8145030e06d41f4801507f21e245b4901b020a0fcc1e8919f1c92072c7238e4b07da4f1c7228e4d0c6a1a1410288d2836b05140c381b507d2072a0dac01507d2467c72490691c5e170c1cd824f02564d9c33b936b05f505161f482db196102d619580b5028a05946794145a122009c0a2415da12a362205ac0b507e603341a7832b004e0f540ae81b51a3e0fe47a0878904622da480d8105278e349431a827719fe06ec46941a1a8e619120aec02706aa0fe43c38eaf004e3d0411883f31f3a0774804826503420e6c0ae82b909b2174a0d0c5091e8102d61f981a1019a0d3c1958351173a348c5d0853b004e400473981d9033a441c33680b51efe39da0ecc5c3004e076473b93c70256379c2114351869e0cac1a8836306ca33fc8278d1086cb170c013819d03b234949e3812b1a2107661f984c103b20d947a243638b86009c1f9909506c607641db866d278e441c095835886c7170c013934d06b2092c1009053220e3c4ca3a935086b350f42b8940886a30cac013835106ab50fc6904351a1320caa1a7cd1b212239821a3cf7107fd0cae63588531979081610288d6862b05249f7431389520f5a179c24f073a2cfc17992d1069d0ace8c882b285eb09d474b42f3a5863bf4a3982b685871edc974866f06a50ace054901a819b033461280cd05660b0c22693111b290b0e066886f19310ace06683b4855f10549a941ab9d5e06aa149c2751fe50a16004808c835704f40d581f684bf053461141fb8ad609d411d81912066003482641f387fa1e1c7578275257e4d820d5c597011d065e988826e830b128c1fe881b032d05b6234810d8f4243b2066c10d02da06140f981ab019a310c1718b84819b4f7c06641ab821a05b40c281f317de15c413a81ab17fa07ec621821385c630ca0fdc44f1866093493d81271836064411d810f042506ae5f782750b2202bc08d8c1b21a2310c0e181ab0cb6197c6208c4718664db42e6824d06a60af4160832d03f60a3a0f9c1f307e6031c12f41f3981a2fbc13a8f590f121e1c3868eaf272d06160b6810d030a07cc2b8861127be0fb46ad8d9307660fa46aa4261849a049c0414213901a40ca0f9c21303e5086e0878cea8427046c86881fd1c7202bc688803b03be37820f6c14923b603f20c2c18526220d1a0efc23b03d905b608683f302da077c622801d1886084c10d80cd97fa30cc126927b024e033460d421b821a05b40ef8c45042607f4619421397de30341f9801d188615b47ac8787130607de22488d883bf04340fb816d247e077c68881fd823647720a2c1451b6907de0b6818483e748fc0efc61119d5070600a8de8832f47ac3c44185a47e4c4467940f7821e03da0b6c0150f3d053601794a5114d05169378d22821b00544378bd919620fa491f8c6a81bf2fbc20f8c42811701241d3831300cd01e634b85b300ad01a666e910d19250176075852880830104707806907da017400e8e191c2601e4290808b07d216fc7068e1b0766084c1ff91790f1e) (q (ReplayFast.packedGroup 6 0x48c41a740af87e601e4148804110be102a045c0af00f200cc1f98291008210a40a283ef20ea022c7cf4145815e10a422e83aa815f0fcc03c8291008205bc42f80af01970ad40a240af87e601e4148804102de217c06580ae82df01e401983f3052201040b790751f3e0fbc096808b8116175402b8763117d061e39484ea82df02bc25480cb835a12a48a68220817f01e41f9829106e502be03c83f3052201046d78def127e3992040c18707e601e4032829100823dc42954065821a01e41f980bf01960204057804109f6384c70884df07f61e2479e8e0b02de094c40390d3110e0414032416f84fa3852057c08100f2013c1f98093015e217c26f880702de4184124901d020a221c06483f70f221c9c101821100cb364c2bb8064842301e40498daf1a3a1ffc6ad894b1c69080e68d8e5b21ee36b20b7c3f309be01e442f809301d223bc3068a8124560f041fd87890f0e1c34757938321d502be03c8093010200cc93f816f20c202bc08283f90f0e080c688843f1c69080e68d8e5b1d3635620b7c079006649fc71b80f900f200cc93f837681f312d42548e5a810302042908210810301e47f1803307e6024c7769133010203a40a9820f10c62a04261886109c6155c15382b10b761b1c42c88550e92150c43340cb821a326465b816f196a03e4654824708362a3444280cb100a15dc6c9416f821a32dc90487910e4e1e1c75780791932024c63584a9017e018407c81ff0406321409e808f04ca32a412380d102de0dfc15b420380f207fc0868cb724121e1c757809318d62b5c02783f326ae32a480e812b073603c430d80db04ca514404785d3026613640c440f9821a32dc65c84a906d102fe086837101f202fc1f983cd088e01e407c803324fe089207cc3171c26383453393cb01f102fe03c8fe304de00cc1f983cd012602fc13c913304050dc603c8c99196232dc1b1c093279631aa086c10d06c60dc41f684b5098e0f9400a853486e701048b98cf286e300541f28e42869f38448b98d1a862f0054723427d885a375a110c27d19fd02fe12481ff00660c5c037801b017d04361a78eed069e08841b8807900660a1c00a8de906e609bc717894b021a35521b9c4b507fe01e4019927f050e38bc1d987890f5e4ee46a5437180f20d3c0198221050e0d8c1b94221869e0d8c074822106e201e41bc8e371b6237c44a5810d1ab90de625a807906f209344a5841b07120ffc3c48f8b082a2214237857911b90de625a837784fa37821b8c079006649fc11080e91c6e378425a84f511de134c33f8e3d0cbe2402110c60d1bda121c1fc410d80620432001ccb5096a321454682dd01a2073c110800324924b84204867908550da613e8c8a84070054101436386c60d3a097c079006610940978d4486c70d8c3f8807886cb048c23c436387ca0892033c1ff006a019c0718355848e07fc04982eb05d20e5c4b5434f87ca14321a6ce4b0086348a0edc04f0522018401a81ff26ae076ca01434985f24b1a195c4cd23090c562e68cbe821b1054068810d0d910b4614287a883ef15b40fb42cd826a4fca133c00f0f51088620a82d0840b16ec36d4203840638e4261820504fa34a2102c4c307f61e243c88f3d0e4e04bc2168d66840734041028d3e829319b426c8472818712949ba8149062a0ddc061849c83d702a405e41d585124eaa0cbc0ad019240b207dc4c3059902160a68df080f301e411083e7010902d60cb9208810b01e462281d501f6127c1f481eb06aa01e405a8203025211e432d82670462090404280371835099e03c8bef016a2a9c195820283d701e407d84c3181903ee03c83b901f631120eac079187a12d403c83b901f60f9c62240fb81f60fea0e0cab317e62ac402e40fb8f121e3c79e87370e8e1f3407d41978f1e1e1c3e681939d5e13ba07dc203016a08dc1359263221a4df414d853f01f501e610180b5002a01e40f5414583aa015a03cc079016a0054101829107e6051472383d103d2065c0c98e43085238ba0c9c0b5002a0514101829100f20fcc1e88e4703d2065c1b18192832f391c2ba8de9042a24920c9c197028b07040c983e90ab605120c9c193038302d48b9820283270fa468d80790326347a0a2c0791a3e05141014193816a07a41a7407986920d9429d80b5002a080c148857507e6064c1338e45038201e472684af0a69099e1f3826703260d9429d8203016a0d348b9819d016a00541018d2306ce48221a6c0b51a3a2eec734426783260d941b4834d016a0784133434d816a07840158f9d1a39064e1f7819284cf4c04904419386ca00540c983e91c8a099c214822484cf080c05a801524121e1c2548de90896099c137800d27be0d320c9c53b002a0dc41f48e4b0326390a1b8c365016a005410183e91c8a392c6f48e430952482422482671f8a1e1a1b2c3e506c90da605a820322e633fa1b3c7890f1e3cf439b87cd01f50d961f683eb0a76070605a80150406345c7258365028e09040e04365816a40c438387cd0e021cdc79e80150406067407dcec11f4a182447f80fb26f9064e00a819d03260d8e93d8e2e8327263c8f387890f1e3cf439b87cd002a080c05a926304d63e9489c937d0cc203ee0c980fa8693080c05a801503d70d240f58cb0869302d410183e90732080c0f580b481f703ec29340eb81d6403a101c0150692) (ReplayFast.packedGroup 6 0x1e1c0d583be836b01e402391e30a1a0f9465b813d21f608c418f40f980f2011c8f1815b197203e465f8347036a18d43c58cb50f2a073a0dac079008e478c0ad81b3868e1e1c75787890e6e15c413a81910bca08bc6548133026a0ca463f812501fd03e603c804723c6171c07c8a8d1f7903e603c804723c6056c1a380470f121cdc29782312175029607c80a507e6011c00e8db5035b05346c4416f874a45f4a0981cc81f303e402383f300f201042e1946f002a01e446883c91c5d03e605280f907e6011c00e873481f302940b781ad07e603e40d984dd029a0fcc023801d1bde37c46fb8685008a471c47c41b381f20fcc03c8041008e171c0da802f036506d61f9807900820e94023801d248e041410e82a2836720246f682951bdd06b60a6804707e601e4020801d1bde37c425492090f1e1e1c3c587a30f021e540d68df70d0a18d48f086ad0d5e34f432d837f023e4ce423d8413261a4d4c48780c90936060a0d6c5c709c105be052816f034f0534210416f814a011c9a6802d06b104361f98079002a0f3440180cb91a6391c31a8e4c817f011c1f98079008200741d2943709b219b431c86d306f61a542f9841d0291029605280bf01960fcc023801d1b6a36b40f98dae8197011c065807900664de405280bf1b49032e0528c85017f01e402383f30082478c1398079008e0fcc02091e3196e007465e80bf196a021c8f3878f0f9a15c413a8ff3195232fc1cd821d24b219bc08e934f05e502fe03c804707e601048f1801d197a01e402383f30082478c65b8c8b241201e402383f30082478c3c487370ae209d40c8852f045e32a411880b986524af2052c3e5014902d61a88d94814b09bc03c804707e601048f1850c811700cc93f4047808e022c65d80a507e601e4148804114d1029602380a51b663e1c02380a51b66022c86b8cba814b011c70b8079011632ec00b80a503fe186c2849006814b011c0458cbb1be600bc0528e5f096a19647a240a5808e37cc023808b197602943d58e66814b011c0458cbb1c2e005c26688f3098239d41d2832b0152213c0958e388117011c00a8e49245e011c1f9807901160a440208db3002a39241f384f91ce5022e02380791c2e01443e4808b1b6602943ff8952814b011c03c8e17006617bc72f408b808e385c0238fe100f1019603c87e11a2d011e527807907e6043403280a5008202d402380b901160f241f48d1d0ada08dc679833d246a469c3c48f3d1f4a182425382370ada1e2439b82c91e7a3e943c787cd04d6532c47f93ff06ae112422984510add022e04580b9816a029420c810d014a384c0d98047816a02e408680a507e601e4020804700ca10a4065816f07ce0fa468a83b9033a14ec0e580bf06ce48d20b7c0cb0117011c05c810d0115032e02380a5016a070c0868e130ada032a05ac07907e60294020810d02de069c05a81d7036a075c0d683e706c1075e13783e71b9a075c6e940b5816a4d7c8a641ad802a25ec73e41a782de02e408680a5008e069c0d680bf036b12c48a641ad88520fcc03c804104de0f9c6d341a7808e02e4214816f021a069c17e8e34834f05bc08680a5016b0fcc03c8041016a36ba0b7c16f002a04340528e131c1a04f491a83e70f0e1b2c70c416f814a051205cc10d014a02e40b783f300f201040ed8015035a06d400a81a7061248d20edc26f03970fa4679416f82de02e408680a507e601e402084fb1c263424708897707d238341d98449262d070e1f98079008209bc1f48cee836b005425381df1c9506b66c88cfe834f0bdc68e416f808e02949d28078819701e468483e922663834a1a8d448173029405c80cb02de12c48a6816f246a1e1c0fb8e1082df0fcc03c804104de0f9c0a28db5071e36b20a2c07907e601046ca40cb8172021c0528015019612c409e92350f0e3abc04786b107ce14d470640cb80f202941f9804104de0f9c6da807907e60294020826f07ce011c065845f046202e41f98079008236546c481b5001a0c4a065c0a5017208941f380cb09620fec04383e7027a1e1c06dceaf0d62023a065c3f300f201046ca80b51b6902e608680a5008e02e404383f300f201046f78b871c2636bc12080151c8a0f9c734830504da4ec432d80cb1cb6069c14c8f58819704b49a0840a8173043471a40a5814a011c032807900660a1c04981ca814b011c776804700ca043403c809300660a1c05280b902b604f400a8de9047638bc126894b0a7902e600a807900660a1c137927f1c5d029603c8033050e0ea2023c065021a32dc0238c85014a326491a80150f1e1e1c65887cd07ce32f40c984fc814b011c64284b100f2024c635850d027a0f9c3668cbc808f01e41f98041012631ac9e58047069632c2023cc8b008e32d4224807907e601040498c6b279632c41f38cbd151a106c2b58a4b032209d40e190330cbe0c5440f404780f20fcc02080a51962509402340a580f20fcc1b18040808f322c03c83f30082024c6358ad315ae0f9c65e804718fe115409f81fa808f0f2403880db041a047c05c8047265614b405240bf885238d2057d02903b60f32045c3f300f20a44020826f002a391491a87890e2a38bc12990d30cae04846aa40819c663e6471e4065821a01e41f9806505220104040808b10be032c04580af07e601e4148804110be02fc1fd87891f16))))) (q (q (q (ReplayFast.packedGroup 6 0x27401c8d10813b000c032c01507ca345a01fc00300f2011c019865c80130fcc03c80650126010401f8009008e00740b28db480cb002400183f3008e0074691403f80120fcc023801d00f232f401993231c7500e61f98079008e478c0208003076233ac1079054801300e42998008807300fc0048079008e00e401993231bc20d4471b403f807e011600a80031dfe31aa01cc00919160d4465c40218082000c0ed400980420024001807900a2130c01c8065008a20f2032ce1106be011c03c804f80664c8c7054039804200242618039008b00fc4648c98807f011c93080788073000c03c82c700724a4464c4039808e01e401988a4804301e402391e301260024001816518d500260a280790126000c0238d1f19e6002402780391a36479c3c58795004207fc125901d034e03241578d24804301e404980031a36011c8f1802118d500e603c8009009e024c0018d1f008e0fcc00e803919fe07fc12583e5203a069c68e80c91372349425492090c6a1a143c7878b0f461e5435686af26a6196c1bf8413056e4b5423f817d08f500e602380790126000c8f18c6b047200e403c80470126000c01f8d1d24121e2439b93430172344201fc003008e4d346884039808e01e40498003049e3442004c0790126000c68f804723c631ac1f983cd00ca299c68e80091a36479c3c38771204a00e475d8021858e08e44de400980f2011c049934d1a22000e02380790142002400a800307e600741a58e4a801300241f9807900420a440208003008e00746da4021804200260b28008804301e401f804f07e6011c00e8003001202846da8e191cde4d5c0d986471cee21bc0228f7f1cc213343c487871cd22da4010403f87e6011c00e80030a09002605080471de60fcc023801d197a000e03c80a10006021c1f980090696011c00a801d017601e4050800301da0d2c10c4009808e028477980d28007011c04380ed013a0fcc001801d0d6206ac089810c8007029404e803f0012000a01fc03f07fd002604380ed07e6011c00e86b1013a01e43c487870e1a3abc046808f0002002409a812f07621ea46ac412f8f121c343d48e32807f056c25e8f6e800703b404e801502b602840ce8c9903960d1c23e87890f1607143868795007e000a052c1b5025e03b404383f3008e0074052831d02fd04be076809d00f2028401a845f084a130c1ff812f026a352a052c0ed013a056c04381cb1ee202920dac0ed013a056c05080470462095c64c889b068d06ae7c3809c821b1e243c38b691d5e3e8403a40ed81da059404e40ed80f2011c8f180d3813a143413a815b068e1e1c757808f027a0efa065c35d1b3d027613a80cb013a03b40698d9481db032c04e83f901da21bc6d640ed8f1e1f3406580ed1b5e043413b8db6821b011c05080f9849642ea076c7871d5e1e3c3e687890e6e2da404e847d0ae209d42f2808d0b3e002c000803f045e01d432780ec81970274437804707e601e402080a1049607fc0d3801d0e4a03e40658e5d1cc606ec20b40cb87e6011c03c80410142092c0ff81a7003a1c940dd80cb009e407406483f90f121e1c3c58b690f2a00840868e6480433abc1f9807900820284023801d0e4a092c0ff81a70376032c0279357004203c41cd812b0cee0b0c13280b3283a431c8288ba70266358c0d591d68043011c05083f300f2010412581ff00e600d485e8021012a1dbc792410d808e39ac9fc93531ab6104c9988e34819700541f983cd019503e602383f300f20104050824b03fe069c00e872507ca043204ec3f300f206d4023807907e600740508725049607fc779809d08ae321465c81a7151a479c07c8cbf0f16013c3ca886d203902761f98079013a06d602080a1008e3bcc642409d8386011c050824b00f20fcc00e8725037606d4027901d23c6321465c8cb5197e4d5c1f28045098218d465b817d0302027434282c3121d070e03c81b5009e06ca0dac0470142092c03c91e303fe00541f9826f1982069c99a81bb1992391c1e68750836701e4050901d008e092c0ff808707e600742e382bb05820e4c43e41ab85a6511204ec0470142092c03c81ff006a42f4010809518fe1dbc04e41a78b8e45f207cccbf1962130490340a587e6011c00e84cb05121ac444c40a1835603e405080a507e6011c00e80791cc232f43ff80331ac21ec471d40f981f206cc05080a507e6011c00e83f11be903e605080f9034d06ce050804707e6007403c84f71979069e02383f3003a3862050c1b30142069a0d9c0a1036603e40528b09008e01e47088c990ffe00cc6a287b11c1506ce052804700f2322c6f680330ffe34f43d88de0814306ac07c80a502b6021c1f98047003a01e40da81c301420f940e5803326f2130c14486b103660eb447a84e313e906ce1f98047003a16fc0bf40a18366130c0e583ff0f121cdc050815b010e46ac107812f8f0e1e447578727227604ba0e5c15b19320d1c40a8cb68367130c0ad808707e6011c00e82890d6206cc0ad804700f20fcc01993791f120c741d688f513f5070e00a804700f232c401993791c5d06d6645804700f200cc9bc8de081f3011c05283f3003a03e46fa83f3008e007403c91e30bd632f207cc0f90357059405240f9808e029403c91e3191603e42e1850d07e606ac0da8cbf07ca06620d5c0a502b63dc42868cb507f6) (ReplayFast.packedGroup 6 0x35e65c8c9906a2322a005c1e304da0904005407f98d602e400d815b0b2201fc1e583dd0b9e083403793a1016f1ed4192856480ff02e403f80b9016e32a2062c23b01e902de05b85c926c502de0bf8cb880ff0f7465840478dd61c0a010c02b250e436a00dc0391b5a008401c807f021a02dc68d8591008e0a2406b80372546501c1ee83cb040e3e8c99783df0036007c0bd80c10c26106c4da8a3703365212023c0c5008e30f42428e1081af38449588c3c818b377406292b1183d03167cf81271bc902de010803900fe043405b8c3d07ba0f7c1168e42816f173c7cf83cb041a007c203407f996a00e6010803900fe02861ee817280ff321403f80a119e5029e2e5944e814302840b983df1f3e44cc0828d3b1b5236542fd8dae812b02546d440a19b2a4ac4606407f990a05cc1ef85910142012c03f406584a20194041404b8b9e00cc106804b1d9102861ef83cb00fd02561118dae80ff36a46d791451819012e0378045809a012c27440398042164401c80450252028426b807f25460f741ef904b0032029c2e09195278e2d9404a8475284618642c28f1d083a17dc0c687610a723b6c2b140a7a09608c409483df07ba4a8c07680a717de342467f81e10b2234742498146814f0504958814104da164409483df01da412c03f801907ba135c05380d702020d9492980c5051219541a086190cf6172c1368a0b016e30e2053cc39187e2ff480c813f014d050609483df01da412c118807f00320f7495184d7184e375c12d814102020d041b24141a436064488240ed89ae04a48ef814104420c9a050c1cd01424ac4076422182520e942dc9492808b00841108044845f181476c422180720f7c5ec83dd04410896136856b1575088621b8cb08417135ca11828b0e560622051c39b02563dd4a0892df01ca0ba4147820a8007000c051421d80060bb210cc003241508460018e308407000c62941fb800637120fbc0031d1907ce0018c4e83df000c61d41df80062dda0edc00316f5075e0018e5483ab000c72841cf800639620e6c0031a31072e0018b78838b000c5be41c38006395a0dac00318a906ce0018d56830f000c628416580063a22044c0031bd501de0018c1c808b000c63780210072214c5ed40399fc600e41e5940709ae0f741ef80450b2231b4639856918f501161e584d7080e17042e7808907be501c7f18045006a3acc997804d009632a40958475136607bc181947b03124894944404589ae101c1ef80450256508c2c88f17197e4a6465b404584c632fc65b87650956277201cc0031fc632ca010c165004200e467c8dc929420f746dc4039804205942c8804500ee00e469a8c5701aa00a401d901f0dce3abc17a808c80730f7401c81871892349c1868e1c830f061c79881ab17e1061e0d58c2a80730f4ca07803880ef31c44298bdc808b01140108046808b32d4010c16500420f7402280771b7630448a283df1ba101de0228c85030e01dc7768d891b520824606418799ea06ac5f5407780ee303c1868d9680ef3cc40d58c0a808b2174642402182ca008409492a31fc601dc6f880451a3e03ee2428c40808b011470a4077808a01dc09492a31fc6412c118859101f61ac419840fb86a2306a03bc045209608c47be802502524a8c7f184d707ba01dc1e980fb080d01168ca83dd0089008665c8165004231ac1ee8cb11e623262010c021030e31aa0d5c03d1fc9061e4298bd8814b2f646458cbf002e525401d80d50149008663580211971016625588ca80430594010803503fe0f7414884d70b22061c1ef824b00b2069c65b86e10a3e32fc25588f0830f05941ee8185996205fe8328cba8043059426b802105e232a2010c16507ba32c40108cba82cb04340b28173800636aa0b2c00301723f8c05f81651c4e34bc9588c5082cb000c2888003017e059468683511a050516001814482cb000c7f180bf01460594001802905da0b9a0b2c0031fc6051661483511839002e0bb829b0016061c3a1412f83762a2a01cceed1bda346c61e8e630062035401d86350072397c5b28e32821b000c72740fb9a1238546128dd7002e00ec2da40ed817e034e0018e0e817f000c4dd40bb8006394a05cc0031965029631a80388143000c7f18c3a813b32ec1778c6a80f3017c14740779fc6412c09484d707a6288c20340658b9242b42034059996238348ca8da8808b3f8c1e98044808f3e7c0938e32808b04a426b91df281e0c9a01cc1e709ea016436f8546804300547f18cf320ca36c200acc6b20ca32e2004ce4100070054004800307e6011c00e84a71c95002600483e90072008400a80790012024c07d8e0c80430fcc03c800901260082004c079007201dc004809d00ca0d2c02284b1000634242ff8cfe813b0fcc03c80770082000c679407780f2002400183f3008a11f403b8d1b0ae2027400a8d170792137c0c2409d80060024023807928de344203bc0790012011c99a83f3008a11f42e181990072000c6928cff005e08e404e8cf302e601dc67586fb0df21cec7c793430652044c001931b026603fc0928d10813b002402385c3017d019601c80150012000c1f98047003a342c10f81d5070a16fc69640458006019468e403f8836521446d403980f200e4023804500660fa41fa40398006011c03c83f318d6478c0208cf3007e346c7ac87890e2a)) (q (ReplayFast.packedGroup 6 0xf7407a409b88ae00e404d9095030d026e84a80dd0405023604680891b12025626b85c928d9023622b8039005a022460d8d891be6135c06a905b247604cc04d812b23a1021626b812b07363dd40c4941101ca04cc19094152419019622b8039011a025403280b501950196020808f00ca02120a1cb8d02ae39b2032c35100ca04ac0a185811c2d050e12284f522221ef4706877112c501960328e0a812b37c404a808f1b1102566eb8f311bd1023e1ee8040811b0a44343808f012a02340a386772662093c4d9814302e617241a193688287093c9988677024a0e6c0a1811128464dcc3f6862105b60bac16f414788ae00e4148868701d2051c5408457007202f46d94147824a16441cd81430656051c05d84d707ba508c1528e4708663c5c73894671cc9051e1cd81250b22051c26b83dd284646940c482a50cea4b644d98ffb083a17dc29889af0806271a0a3c0dd03ad02f612280bc81bb091427a80bda98e4442046c095017a3694108811f09ae1724a1191a5265619cc046841c817b36942c882110143047c26b9423234a186420e840d1df20c3c9ba87b7074a1744a4992b90da9025604784570072052405e80dd1a7602a4050817307be025206ec24f0cee0e6c095937306a64144a45818301ba3bf496e40bd88ae00e405e80bb1cda35741228146817b02f41ee81eb03ad02f605480bd03ae39246af83df0dea399a0a4c08f08ae00e46d285910422135c1ee815507be17240a4815f1c8e357437a8e6482bf17240af8e34829319b41d281491512422436b82bf0c3a06820afc63f1c7a18d42558a7482ab03d471b41478f960f7c73240f5815202f46af8e4907be02642928e66811f37c46c48de10112135c1ee82f11be641946f4408d8bee3be428b946880ef0f8400e405b8036008402d80f50282056c070814700ee00ec06c85910512048c358808f011a202c09981d90e0101de03b814102b603840a3859102aa30cc144826d02460344119808f124e244c099815f27020cdc49a41558246164406882750512244c047813d02c20554616408f824643ec04782310652109400c8100828f051c0bbd2b11bad051e0688591182e0a240a34155899224da0a3c26d105d03d602d807702b6038407a402b805600ec0f090a881eb056c1ef815301ea0364107882a81eb0344415813d026a2ffa036c4ad00d901de07a815b0b22038406880770512051a03bc0d10246084413c8019004a03f40808133065201dc047c57104ea0644753808e80ef416c03b4147843a20ba02dc00b02b6164402d83dd07963e7c83a913300960f7c09682311c1604be136815b02a6083c8a888650b963f2202dc00b00b602240698571046643ec312812e81e7016c04480d3048203cc87d812f801204f407dc3e503a9016e8f182ab03ae022421a80088017002c02d8d1f00b63bb40e684291de60f746848e390f72345a07ac1b321de07ba02dc4291dda011c77983dd1c6e016c032cf311c5d016e13a8e17292e3832023c4290421002e2c88065001603d407d8df11a1e2fd40f080d9008e016a07dc0f5042a33fc68481e302b6038418040f59a3e07347cf83dd025a33f468481bd1a2d011e27986e88017019407a800b1be203ec70a400b82b608542c8800b008e09b40f180e10512034448d4047984a0364015820929a238341f28e128017002c6eb8047042e3062005c12f028e002c0238c42828f04bc0748215184a385c0f38460825f375c60d804781b25304023903081eb019401980f526f204bc89983dd028e37c470a83070e023b6489d81351acd051e0a383511c15051e6eb8f311bc504be05d80d306a2022207ac0652749035e09e81b12895019606b91e301ea01940e640f5a3c603d4032d27500c903d68f18251011207bc01580f502463d8435f80fc81eb00ac7ec81350365035e3df80d70282477c0ad80e1025e03d20a0d1df06e904be0748e37025e310c06c802b253e416a097c4f51866036441c40f5a3be0dd460d90ef1a79035e019827904220f74053c275014e37c472384351cd9029e71c94971c5d01862e78201006a4cec76583cb1d924cbc203804d099e1ed4309863b263d008665a801b017201840104091855a04ba030c06118d501a664c8cbb196e089465f406180c2024401d8f5b00d102460308bd880d31b9c7e68bd880c331ac1ee806900c101e626a833e80d30f7c658822f196d018607a80350b2207fc99d80a500d2172412583df05820aec37090bb0e7e4eec1328061012231b46398a8718f5018612581ff0b920aec160836d0522018457080788123271c0488cc315163322048c04312c61dec3848091027a337c31a815480d331ac2c88069014b4cec0ff80350796173c764932f009a02da034d33b030a32e2010c01b00d231ac5ec803b0042322a03fc5d1014901a605c801b00fe31ac1ee80d7014e05041ef826d0b8216440a38069198633241c28685277901a613685911d6a1c0438187370eea406403441478b82056c26a866d063e08c40a38cc3027a12b44b98a0d10f2522465541479d6a47fc382837f0f4e1b4c3418cb7027a12b40fc414187ba03d61ef8ca12282326a053c3dd1932035c1ef80f5014e331c1178cda814f32c4120856b04da010c8ff8fb506fe0e143418ca9197e19c405340f5991a08bc649400b83c60904005800102ed) (q (ReplayFast.packedGroup 6 0x38cc71780a51c6e45c402a80eb02b6021c003933b08aa04fc13a80550b22028472194971cb904fe0ad8087000e4cec2c88d591aaa02948328d5c81d7056c0438007267600fc2c88e5b1c8a02948328e6480ab021c0ad805500e6006c01f80eb027e07540eb81ef0916034a09fc13f00a9058e93d8210827f098410840eb82de0152045c08b0421015602a82910082075c05c81db03be03ac0f7405582b2075c06980b900aa07bc065c027036d01560eb80b9007e075402a949d021901560ad8087000e07fc01a81d70ad602e40e2803f03aa1644108835501e2091c30d8265001a06cca3d903520523ab41b5855300aa48842e9400d827e41cc85f800d208500fe1ef8163019600fc0bd8211158a07bc242808882f7058c065821105c6034a0bcc1d1051d058e1ef816302b600fc23e81ef03ae40c438087071e7a1d1c3e6823704da15ac3f7857d0a020a7452a8f3525a5058e1ef803f03de084406980cb024e021c0ad80730036115c93f81d7003215ac20d9325082a06cc2278163021e1c2c407875682bb115c0eb80e9011202ec27a84150525032e065803f02b905de70b8e0d20ca385201fc3df010e056c01f816f8066010493f8210829700d40a541618b5e00720afc0770a0505761ef8155a13207ba01fc155007d050e2ba80611e622e44016814282af39747988e4280c32dcc5b7805c807f032c00a815702ba115c2c8815f09a20184a038e1b096e00fa0afc0410b221c940eb9425001200b420a811904ea08f47f386fb0de61bdc3e0873b1d5e1c3ca169135241a073c007813309a6065a0aec3df0b22010408694250e4a133406181d70ad609d40ae415787be0f940ab415d847a00b40d980a90fea3d9c37982110cb61d6c123839b2835055e05d94a100110556148814787be010201cc5d128661b6c0fa803881970f7c05c4071804e1c6201cd4730315007e26d85d102dd005600381ad190a001e04d8039002a0554038835d000e322c0a3940704da32dc0e98cbe800f007c00380cb02ae52a428941578622032e72e94a91bd9001e0108c8b197232dc22484a1000e32ec1ee8cb904da164465880cb0a3e136c2e28a7327d628320aac3df0135051e2428bd8819732e46588cbf03c6258c28f80ca80e3005401c801f9932375c8318e10800f078c12084f52072001c0d44015813600e400a814707be055c14886870b2205741ee801f00e2055484a83dd1872010c2b887f280e337bc60d8de90892128401381a324ce1a446fb81330192136c816401f87ba173c1e592d7280e51bc106807128c6106c203801f28ae06040bc8559018240ac07e858508224b54197837c82bb057420d82e1187e4d7408c841501aa3914424883502fa4bda0aec5cf07964b5ca03820d00e2518c01684070462007c0bc80fd0a9201ec37d87c10e7a1ecc733415787be051c72d8ded02ae0574a378e3282af397c122815702bb425461e41578b9e0f2c106807128c6101c00f8179293d055684a8c3e829349d4a07414787be051c8318310828f0f746f68e5d05b2390a0a2c24508d903d648392d91211039606a872c819718d42a240b787be32da00ac09b002a0f7c2e4803900422a3420d8cb70942296c2008a3c802b00e404d8021002a02dc65c85cf01960f1497b940f283232ec24f841b151a15ac65b8cbf0cbe207c1ed40cb997615ac5ec83df19621dfc65b40b5876602d205bca8d083632e42e7807f879628f200acc8b002a2a3420d8cbb0a7603a427a807f14bd005629d8a8d0836005465883c7281e200c29d80e9197628e45308cbe802b14ec00a8cba816b197c1ed40a387661df44b1409b807202e40449063021901966128aa71556055c621403988ae00e4032809b212a05da04dc457007202d4032809b181a00b460d84d7184a028c12f80b7017b0f7461c40b7847e3b643808b6900f60eec61940a3a4ba1bec37987cd03260f7c0e04065813601942c880b50146115c01c815d1819028e2e784d725ee0f7c0518c3329a638ba05ac45700720534044409b88ae00e4032809b016a02dc6c48d9507ba36a476c90b30e0102de1e584d7280e101c2e080b7019604aca1184750cea1a0426b83cb0256501ca118f1d080e170405e40dd9c26519c70640cb805a08e41318653064e0414705826d00f6220437d86f3058a1d1c3e68eaf1c720bec17240b78796135c20385c1005a02da05ec25d072a10ea05bcb2f1656375c0ab8df2816b01040b9408d841a023204dc09b08ae053401c409b80ca08342c88089011b0f2c2e783dd00de101c05b84d72741019622b803900ca023404d8df1212a00bc6088ab9156a061c61784d704da08fc0ab8c5f186e4d34a448c5901524234600409b88ae00e484c845700720194046809b016a02f406583511815032e10a859109ae0e1c09594890152309413681e30512252205ecc17181209b426b8c19269a522461080a924022fe205ad099005a02d42078351186102d660b8c2315422a740ab409b828a035410e872c811b026c032808d08ae00e405a9095012a303205ac065011a115c01c909503dd026e032808d08ae00e404d80b5017a425460840bd805e135c71b812b07363dd40c480c90266416c62040b5811a026c22b8039016a425406e8c12816b00bc26b80b502560e6c7ba8189019204cc82d8c43033e02f205ac5910142) (ReplayFast.packedGroup 6 0x1cc02c805f000e00341ee806906ba016470a80a31c1900fe0ad8087009a01cc02c805f000e003401f8c3f1c260f740348e451e62399202cc059009a054400f40598b2200fc006804d02b6021c0398007049601942e4805920d205241568c3f009a007c6238571082a046434288232231019600f8591007e00340ad8087009a01cc003845708360194250824b03de07fc2b884150232069c88c84dd10390196125845703e607fc3928415034e05940a584dd1d0e41ac0fb406184da1bb2026c591009a021c00f84570836018202fc04103dd0136006803f0b220134028805f0b920194776824b20d205240dd82ad196e32e45458cbe80cb0034026801f007e056c043801505c6434408d8e3501ee352a02fc00d00be3bcc05c405f801a056c043809b05c60842026c04d001a021c0328eed00be2f62032c00d02b6021c00a91e30425013600680b923c607ba015c04d051d007e015801f02b6021c00d8073000e003401f859100d6019435880710102039461e408182b6021c0398007001a142c2e085910d620a7c1ee8c3320121c0c3ba808480e31644043800d02b6006c0398007007e007c015806b00ca1ac4040807109ae0a24072823518660954095948901522552038cc3d00e23972040c0e5184901962c8824b0b9241a403281491cba0244731406b8056007c0ad8087003601cc003800d007e396c61f80652562384a032d069012900ae00f815b010e055400d401f801a056c043801b00e6001c0158069003e017c2c883dd00ca0954035826d051208d443f406b9c22383426b86f529123512034d4070796170428582071f4618bc766858680cb021c006815b003601cc003802b00be0f747058e2f1e6238da02fc59100b3092c2e481ff24a2186c15d83a1072201560ff824b006a05e485e402b82b6021c00d8073000e003401f8591021a072c020824b03fe01ac0d381bb039e084433b839b02564ba4059401f82b6021c00d8073000e003401f85911716075472d8b8907ba135c722801f1c263cc42cc8e64803f135c12585c903fe0b0415d83910a36017c06f400d807e056c043800d003e01cc00d80551886399c06a80f71abe3cec08d8037010637cc0158e17049a38e202ac08702b6007c039801b08ae0154006859108360164030c2890d621bb202cc3dd04c2021c0ad8073003615ac61980590efe38ba02cc03f1c69007e00f803f1cce003402a8c4307ba4514724401f803e01640068064803f016400f856b02b6021c0068055007e006c65b8bd919321124250803b206201a438084db0b9603ba02cc01f02b6021c003800d00aa08042e7861b00b2018422b8c33010219fca0f8e3c80c3016402a815b010e001c00f82010b9e186c006803f1c6a01840408e330b9e135c1918e3c810b4c0c7174081874a261c15f823106b501860ad8087000e173c100861b1865016602a815b010e001c00f82010b9e186c654401f8ad6003401f8059003e0184032c0cb0071018665b8bd9193232e422490310a821c6201cc35d1849007e02c815b010e001c0068055007e164400f8061048e00e40dd82e11cca39ac32f84b70c6a234c52480f48073091c26d803880c3007c00680cb1865007e02c856b02b6021c0038055007e164465b8cb9089212846548247003e32fc0dd865f0d0a18d435687fd0eb2209478b8826803f1284148815908ae136c2e8801f10420414546911880b300340ad80870036016411e8423005a019202cc05507ba0154030808702b6001c006808f048e02041e9940f1c8601647264081a0321dec38480850101016626b8058811f38bc02a856b001a16441d990190ee61d6422a8d4b0142020661e81ab1cb90186043815b0036003401f80cb187d0036030800d00aa1ebc043815b00e6006c01f83dd1cce357c7548e4880c301540068f9f020a00cc38b808702b601cc00d8fe3007e0184a0383dd1c6a38bc2b593090f320202030c08702b60034039801b00aa00cc38b803f07ba0372006c03f011e003465d82e11ccd0036006808f02b6021c0038055007e15ac04e9407069651040528449094202d40d28060816b15ac22b8e0d290a02d470d40a59c2639ac12187c2813b01541ee808f001a021c01f809d027e11240a180ea813b32c465c809d19310036047815b010e001c02a803f0b224cec052800d1cce39247368449014715c405140a583fe4cec01a940707960292006c055011e03042b5815b010e001c99d8457007e044407882650836105408c8177001a411c0b78799023a203c97941779c8a525c732411180aa023c0ad8087000e4cec01f80dd9c6a112471791711c6d03062b5815b010e001c99d803f196e32c4a0087f2814b3b2476585cf1f46013430987b4811f015405280c11cbe005c70b808f09ae501492040c1814a021c0ad801b000e015401f83dd022205dca0383cb265e03043fc85911c22386c26b812b041603720bbc15b010e006c052805507ba050c0bb413f8ff2384a088c15b010e006c5ae8b6100ba382a075ce1522e23832052c08702b6006c0038055007e164499d81ff01d6399c72f80171c92029430d80a10dea357a075c15b010e001c02a933b003616442b580eb027e03c4123826525ae00340b780f103fe186c1488159006a044414782ff080640a20b7cd55292e357209fc08702b60154003933b0b22)))) (q (q (ReplayFast.packedGroup 6 0x216202dc00700a60344641813502ce1c847578f5480b3014c02a81670e461c845b4852919063a6c66e4055826a04f46bb40538226041c641404d809600840088007010e0344026838500f2339c0898125052220a4a41801f01c621141908488809b008400880d10522021c418801f1125012e0038021038500e601d802903c24be4029402187c20fac1f381d522820022008c0210022001c70c401187d6008400880d1184a0794709401180420044361803900430044010804d0095013e00381c2809b001c49d404b80420036006803f800e32f2010c01100420f8405f4021801a0f8405c40118022384400880d30022001c70c83eb1c26419c0104039801a3262008c011021a001c1f08e608023001c00892b303ad004601c800d007e012c20a84b90ada00440d9894b0421012e0068039017200fe003803f0c660f8471d403f800e32f425c82dd08362a3401f804b196e09ec658933b078e03a451f404b951a106c16e85bd009607fc02684cf040a04c44af404d997232fc0a58a62809703a451c8a5e807f2a3420d8007197a16f403f4039800e00fc7308c3d01b200a4a6888b280570f84046402187ba3832006c00d07c200340038039002b0f7c734400d82263d7c37c8f8f22ea075400383eb0385001e00a8087001a006c1ae8006801b115c20d8591001a021c1448061000f003400a80071b290056043802100e6005401584571de6016a015c02b00960f7c02a404b802a0084429800d009e309200ac02100e600ac043804d002a115c005805b0852012c83a913304620f7c097404b90a6008400a845700e6021c02d842918650056026826d004200ac429800d000e164404380d100aa01641ee90750462012c0ab8e43079600548ff83851cc501660688591009630f202ac0d104da0084429800d000e164404380551f3e041402580d71cb5015661e8001187d0136010802b10a600342c88087184a385c1ee8f9f1c1a041402691331a8a0f7c04c86b10872384a026c00d0042214c6128f9f0ad63844a4284b9002235140908e0a8043021c015804d0042015408980d70226420c30340558056003402a83df1c250156043804d004200340898591027a45d406d8720809b00340038591010e013413680d1009501360068591010e32648e5802d0de61bdc757870f0f521ac4142402b90a607bc01581d7009a00cc02a810d26f2084202ac04d0056075c068885303de12e40d781b307620842026c00d01a6214c0f780b90226013405d8f310012035c07d404d8226034c0269083001101361a580688097115c20a841b112e007c41a402b83b6077c00680d3010e017405c802b021a002c015810d001a034c0ef81db00ba02e442981ef008e03ca015c00d01a6077c0ed805d017203441368591010e115c25c8115082a06bc20d81b30422048489e4001882a045406890f300020344990401fa7420a3417c8f36802b172ca2c400d803e003400a8055294202f2006c04b00aa00ac00f800d009a107c621904f1865013602a801f188100e60898f5f027a089c37c4015803e005400380390a760332025c055003e30f400f8007002a00fe070841b22c100e602a802b003e061c83480588057003401c8fd50029007e0288039000e021c2c8804d2676012c0158065003e39b2015c1ff0496172415d82c1007e0d241c6802b00cd0196a508e48809b0134006801504ea00b48e586f30dee3abc38782d0809b0434026933500b3012c0eb404d81760434006804b03ae005413a821101f2073c31a8113039e131412581bb01a201340d9812510a1013609a90f1059900e6006805900e201ac040800d002a001c043859100ca045c25c804d0b9e08341e5806f0192020c017919d0df23e3c0b8837f0071020e032800d002a01341e5820d00de03242e784070972045c0418df307ba0f7c0af82310d721be47c782a102d1020e1e5820d00de03242e79463001a0054003856b20b2020a032c00d002a37b41ef80651cb5020e25c811700e600b48ce86f91f1e05a409983391a7901c600680150b2201ac041808d00e1020e02c804d801a00540268df08103053460d405980b20f740354071809a306a035c00d002a01a6026808880b30164a508de880cb04f4235404d805e013202cc00d005a0054026c113294d00560069099009a01642e4800d00e6021c00a824b000e164460682910d0e00d40ff82bb058251cc1a4836d163a038c81a4059800e05ca026c00d213200340398087002a001c2c88059009a303400f8db080b300340398087002a001c0b98c0d267652846d44055a1320032026c00703f6012e20f800d90a60032022c83b1066101441b403f86da51cc02a401fa67607fc01a80448023042c09a906d08d100360068011003e3bb401f8bd8808b0f2c2e78ec9008a4cba01fc0071dda321499d803e803f003477680b88023021c7768020801b001c00f845700220034070841b22c23032006c0070b22012c8f183dd0c66029c1ee800c8097021c00a83dd007f32c483380b680730afca39834901c5004600f81ef000e02e40b9808923c6105408a81d70ad608444a581b3026a22ec008870a803f001c043802100b6043461e859123c60f747218ded1cbe031472e800d8796012a003c059010e013400f85910d620e8c003804d00b200e2003c01f007e11240ad8087009a) (ReplayFast.packedGroup 6 0x6cc8f2826b02121bec37b928500ca1f0439d870f03ba00d488888ff09e200140c780550045019604490870385018605c805d1f3e04b4108405d80b6001e000800680b70fbc02940599d56195a018c4b901a200c420a816c80af1a14259849680ab0344055403b8002115c01d40538002073200ec001003a001a027c00119e501360008d088097173ca02403f80720f8c000803b8b22001a01cc0011a3500ce0ad801a8043046c0f6401f8baa015a003c1cd021a001c1f480930571001e08680d3000e08440b984b90042007c09083ed09be106c20a811512bd007e003801f02e6075c0e180b9005a090c29486fb0dee1cec38782671d9d00860b984150366026481b8018803f007c0b982110042475405c4021882a106c25c80e101a2250c01084e50b7e2512010c3d51271007e0b9936f089200661f681d4800f0434108800700be034c05c804127be049c93d841b011206cc06a841503c2043c48a9125129d005e13587c10e8e1cec888829b1d9e13c42b0401581ce0222003c041000e06d406a841502320e2c8e540078422034c02f8027002a15c41358007046a427437d873b04560ca436081d4802b009c0ba81b280230fa40044007846a009c22490af213a004c8424003803a075a000c0150002054400b4001800e000c0008cbd0552004200bc003000e398402780010022000c003926d1c7500560018007002a311422b841b0006001c04380170096007a00bc04f0022000c1ee91e3007e013c1ef8003000e0464725827b1cd1005600180071cc2000c0038c45009e0f7400b80150006006200ac04f0002135c008934d2912005200bc0011fc6014a00ac003000e39a472586f51ac100460018001000e021c00880150836012c00b801f85121ac444b401784c238ea00ac003000e004400081c3002a311406a808702524a8c6fa80170072386200bc3df01d900560018007000200cc38b8e3a8023014c00880070006005402c8c448023001c00180151cc2014c08c80111c9609ec73483df0385004600a80070006398473981c300a6007c32d8001002e3864008824300aa127c01040178386012c1e38e731cc24ceca078df5028a39da00ac0530006001c0278015188a016c00380030076000426b8e4b228a0acc0618e68802b013c029801f0006001c1ee8e731c96005470c800109ae005c29491a5023e1bcc30c841d1d5e027c0e39142802b013c1ee80070006392c043834d00a600ac00a8003000e39bc00084d70dea42d46b08777014246943cb80790826110473b40178486000c003808707be0b5a008c0170006001c70c82431cc2000402582e108da39a473b85cb1cde00440a38c44803f000c026804f00b6014c0038e731c9601747308087069a007c00a405d800e000400193391ac2000c00383df0dea39a202dc3dd009d01660a88e6080ab0f1c2034053800600fa026c04f0002135c0038003009a32f473082e11cd1013e00380030385013626881c2800701dc1f081d707c2000a021c1e90779000e1f58003042100368a28008800700340218003009a013c00680030086013401d842901a602240f0816a809b16dc0268211000200ec043824d073649ec15e8265011206cc10c856d047650aa026c00103fa0842001c003008601440068001042249ec026404f8076034c08686a303a901360ae810c8007010c02883d5001a02fc02380e9042a000c4d680bb09ea0222021c1ef00020104045800c8043046420a8edf204d00361f0800c803f15b43f9400d801a02e480081d6801b003402f8000801b02e40f7800d000202ec1f381d70012010c00f8089048a0ecc2b68021021a046439e8345042242040ea947d03650086000819107ce002402181c5042208342db8fed052205641cd812b2056099413f904d1d5a0cca00fc20d0b6e186c108400d800214ec006808903ae15b4752400d838a0a440ac8035015e0a0c07882108003001c000800d1b690046013900f03d21112006c3e102e60006008804f07be0044000804f020a0f7400f4001800e00440068001009e3e7c06880e1010e0f7c02c400d8022013c1ef80010022021c0a9800700aa014c41f40018022001c00080e101a20134008804f07be0044000800d01a205040038c45005200ec00394d11f864be4716400180220004899800c8003013c1ef80071cc20004734401f800e021c0688e69069a43d2006c00d002301dc00880210033001c71d4011800e008400c80d1009a006401080110522021c00f80070836012c1348896809b106c41a804b882a398200cc04b07be0064026812d1f3e0384003802101a2021c02cc15300aa20aa00cc04b07be012c03c804d025a0044148808700b21b8c1b7938101fa0cdc00c843080b300440038021009a10a4025812d1f3e034403c805b070a038402c405b9c1200e463140598522021c14482691269013601080071ce6001c010805d00a60344026837f0096004402c805b0a521bec37b86f90e761c3c7c78167249604d4030405d809a012c01080110522001c09280790dc64e6ca3f83df01a21b8c0928457010e4eec1b780ff01fa0cb419b833b066a0ebc18d849500fa24bc48b89311266180409d8464809b013402583df00b901860168243000e360c33893fb082602b4007913680bb001c01080d10022021c0a980550522021c415801f04d2)) (q (ReplayFast.packedGroup 6 0x640044013803e0662000c001002e075c05c805d08ae15b400a800d003e00b47b5900f0df61f0476086090e761f340ef81db03aa006c0e1826b11fe0b2c7f98013032a42bc32486e4803700341f38a9100110006002800302c60224000800f001100060c88003000206cc04c800d005200541d9803d0dba1ce404240178462005c7788015046e08cc6f9401985020052006c00d000500560028014801b003402f4017801a1daa000d3df00010056069800d80020f8c00f81d50002024c007800d003100461f78000801f0fa4000400587c60006010800100720004007802300aa01242508449002247c40344001800a005400f80530092006c1ee804f00024514020400180fa014c1f08055000201a426b801907ba012c020802f0b26432c13280670ee603c479e806b048a005a00dc053002a013c9368066800b005400f80530092013c26b800500fa006c1ee80410b32451400c401b800a01f4029804d003e012401783dd00ee01041858054800b005400f8049000a01a4027804d0046015400e802f005a014c26b83dd0082432c00d8772803b0154026802d00a6135c00e940700c2006c34287c70d623fa200ec0550ad6090c016805309ae00648078f6b0df6196c39d933900e251943e2400580a60014018807c802b009403e800500d2007c00e80150031007603e804900a60f8406884ad003a00bc029805507ba010421390cb0eee1e5c221857b0826018426a9166803b014c2e0800500d2044c01580d1009a007403380710cee01e443b806100d6492c7858270804b007c0248053004a00bc0688027005601340198069022600b492e801d0df2019c0388f8f00f2492c030403380a600c600083e100a9009e00f804900a6006400a806900020154033842900d60f9c8a38040802b012402994c90029009601280690a7615d400f804902b60344013801901c2019c8ef8429009a01fc07482152982247a013c05322663e7c1ee8071020a1e940204025803e008c02a802d0226012402980750de61dc4865801480470f84029402187be014a008c011000a01f200fc3df0105007609b80588037090c5b48f3d00f647cc0829192803307bc1f18050802f015403f91108017005c00582170421005e00e800b87c6001603b805500ce001400582e3009e1ccc038825107be018c024866f00ae0182005c00b20ea01442c882891de6013400590750d6201ac11981e101aa25d489289268017096403340058b2200140054011800200ec000800b80e600cc00140018022000407380168003013400880010016019c399803100e10046008806b1dda0132008c01100cd005e00b8050802300040058017002201ac94e8105003201440388061019e113c32f84bf070a1e6a00cc01700a200040ad800b002e01c40678019008600ba00cc4570b96106c070841512890046276806a8003013c000826100cd00060008f3b006e0094010800b00d60124224804d0b220a2435881b9268e0a5c01788190b960182000c001009e019c130804c8003019c00585910522115c144804f024e000420d86b1082a256a005c01700a201cc00d80190072002c013801f00de004406c815b002e0384022893d098a172c01140278852019a00fc019002e0144073804c8033019c8ef8038802f014c1ef8017007e014c7cf810507ba15ac00c80410092013c82387af0f324e3c0384019802e00fc7cf801900d64a9c0334019806201c40908066802f014c7cf83dd00e6115c091801b07be0104024806d00e1004600887b9002b0f7402040118022039c035401180a20f2c017400f882a00e2002c457000d000e02d8007002a022400180470171000e02d81c300a6000c11a801101a5000e0b98113000607bc013805b03860014209805326b61bec37b873b0e1e3ee49878097001e06cc00b810d037e07540a7946b0205005e00181ef004e05cc089935b0dee0014209870f1f724c3c0d9800f012e1bec39d805b03860844092946b0201000e0b980150112016c0e18005002e08442ba841304aa014c04980d3000600b40898035046a15c403d86fb0dee1d1c39d870f010208a40ee800f031e007a00bc02d02e6044c029809301a60054044803500b6070c002841303ae090c29486fb0dee1cec38780171d9e0b549c44015833a05cc029801901a6005405c811307de019200ac2110032034c02d801503de1fc400340158386067400a408580a60fbc88681c28033014c1f483ef0012031c0e14005800a07bc029801900a60fa4006408387da014a008c0c70021020614d8003800609ac0e1400580a60fbc00240018002086a03fc001245501f60008d2080e30004675406f800233ea035c00119fd01a60008c6a80cf000468840618002349202ac0011a4501460008bee8093000468e40418002345a017c0011a3d008e0008d06800b014c049800501a5007e9fb80b0800b014c049804102e6001403081c30632073a002c061046a001c029809300821a5c002802303ae05cc0e182cf04d6087c39187430f8e0e0c1c0829b04224dec265801f03aa14ec9f081c90092022401793931d6e229a024c1db03be014c049804102e601440ce81f10e5e044c87c81390ea5008e003800526620842002c061000e001492b8053012601040b98061046a06cc31181d4800b08d40298093008201240eb81730386) (q (ReplayFast.packedGroup 1 0x752005c00b0026000c0b08017000a003c00a4017800a02ea006c0050019004e00280b88007001400981cf002e0a940014017800a084200ac1c3001a) (ReplayFast.packedGroup 0 0x28011000e0014000800b001a007c00780030b82002400185c1228a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33570 : (runProg 6 (evenMask 217) (s33570,get4 s33570 0) p33570).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h21 h30 h34 h36 h38 h44 h56 h72 h74 h85 h98 h103 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s33570 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3995 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1028,(R Z5545 u36 36),Z1028,Z1028⟩,⟨(R u103 Z2042 103),Z6775,(R u103 Z2042 103),(R u103 Z2042 103)⟩,⟨(R u57 Z2947 57),Z7554,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z4800 u8 8) u72 72),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1182,(R Z5853 u56 56),Z1182,Z1182⟩,⟨Z2385,Z6928,Z2385,Z2385⟩,⟨Z3210,Z7793,Z3210,Z3210⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z4892 u8 8) u72 72),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1392 91),Z6154,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2567 u34 34),Z7086,(R Z2567 u34 34),(R Z2567 u34 34)⟩,Z3384⟩,⟨⟨Z822,Z5329,Z822,Z822⟩,⟨Z1614,(R (R Z6546 u34 34) u98 98),Z1614,Z1614⟩,⟨Z2792,Z7396,Z2792,Z2792⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4659 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1047 21),(R Z5611 u36 36),(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z6801,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2982 121),Z7656,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4823 u8 8) u72 72),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5975,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u44 Z2436 44),Z6977,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3271⟩,⟨⟨Z705,Z4947,Z705,Z705⟩,⟨(R u91 Z1428 91),Z6318,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2606,(R (R Z7134 u34 34) u98 98),Z2606,Z2606⟩,Z3469⟩,⟨⟨Z896,Z5361,Z896,Z896⟩,⟨Z1649,(R (R Z6563 u34 34) u98 98),Z1649,Z1649⟩,⟨(R (R Z2831 u39 39) u56 56),Z7431,(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩,Z3749⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4752 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1108,(R Z5761 u36 36),Z1108,Z1108⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R Z6844 u34 34) u98 98),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨Z3100,(R (R Z7733 u34 34) u98 98),Z3100,Z3100⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4856 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1253 u72 72),Z6026,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u44 Z2452 44),Z7003,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3303⟩,⟨⟨Z747,(R Z5019 u36 36),Z747,Z747⟩,⟨Z1535,Z6390,Z1535,Z1535⟩,⟨Z2656,Z7312,Z2656,Z2656⟩,Z3545⟩,⟨⟨Z933,Z5394,Z933,Z933⟩,⟨Z1799,Z6690,Z1799,Z1799⟩,⟨Z2897,Z7463,Z2897,Z2897⟩,Z3816⟩⟩,⟨⟨⟨Z181,(R (R Z4777 u8 8) u72 72),Z181,Z181⟩,⟨(R Z1146 u85 85),Z5804,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2342,Z6881,Z2342,Z2342⟩,⟨Z3175,(R (R Z7757 u34 34) u98 98),Z3175,Z3175⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z4873 u8 8) u72 72),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R Z1358 u74 74),Z6088,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2485,Z7031,Z2485,Z2485⟩,Z3327⟩,⟨⟨Z781,(R Z5161 u56 56),Z781,Z781⟩,⟨(R u27 Z1565 27),(R (R (R Z6495 u30 30) u34 34) u98 98),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2692,(R (R Z7360 u34 34) u98 98),Z2692,Z2692⟩,Z3593⟩,⟨⟨Z1001,(R Z5468 u36 36),Z1001,Z1001⟩,⟨(R u103 (R u101 Z1987 101) 103),Z6727,(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,⟨(R u121 Z2931 121),(R (R (R Z7512 u30 30) u34 34) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4035 u8 8) u56 56) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1032,(R Z5555 u56 56),Z1032,Z1032⟩,⟨(R u57 Z2076 57),Z6779,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2951 57),Z7566,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z317,(R (R Z4807 u8 8) u72 72),Z317,Z317⟩,⟨(R Z1197 u85 85),(R Z5869 u56 56),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2392,Z6947,Z2392,Z2392⟩,⟨Z3234,Z7808,Z3234,Z3234⟩⟩,⟨⟨Z673,(R (R (R Z4899 u8 8) u56 56) u72 72),Z673,Z673⟩,⟨(R u27 Z1398 27),Z6238,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2578,(R (R Z7108 u34 34) u98 98),Z2578,Z2578⟩,Z3390⟩,⟨⟨(R Z827 u72 72),Z5337,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R Z1630 u30 30),(R (R Z6550 u34 34) u98 98),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R Z2801 u117 117),(R (R Z7401 u34 34) u98 98),(R Z2801 u117 117),(R Z2801 u117 117)⟩,Z3690⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R Z4733 u8 8) u72 72),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z5713 u36 36) u56 56),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u44 Z2179 44),Z6821,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7673,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u10 Z478 10),(R (R (R Z4834 u8 8) u56 56) u72 72),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1232,(R (R Z5990 u34 34) u98 98),Z1232,Z1232⟩,⟨(R u44 Z2440 44),(R (R (R Z6982 u30 30) u34 34) u98 98),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3280⟩,⟨⟨Z712,(R Z4956 u36 36),Z712,Z712⟩,⟨Z1447,(R Z6358 u30 30),Z1447,Z1447⟩,⟨Z2621,Z7141,Z2621,Z2621⟩,Z3489⟩,⟨⟨Z906,Z5371,Z906,Z906⟩,⟨Z1654,Z6570,Z1654,Z1654⟩,⟨(R Z2854 u117 117),(R (R Z7444 u34 34) u98 98),(R Z2854 u117 117),(R Z2854 u117 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4759 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1133,(R Z5771 u36 36),Z1133,Z1133⟩,⟨(R u37 Z2278 37),Z6850,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3106 57),(R (R Z7738 u34 34) u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z565,(R (R (R Z4860 u8 8) u36 36) u72 72),Z565,Z565⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6042,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2463,Z7008,Z2463,Z2463⟩,Z3308⟩,⟨⟨Z754,Z5074,Z754,Z754⟩,⟨Z1545,(R (R Z6453 u34 34) u98 98),Z1545,Z1545⟩,⟨Z2674,Z7335,Z2674,Z2674⟩,Z3551⟩,⟨⟨(R u27 Z945 27),(R Z5408 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1854,Z6704,Z1854,Z1854⟩,⟨Z2901,Z7475,Z2901,Z2901⟩,Z3821⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4782 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u21 Z1151 21),Z5818,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z2351 u38 38),Z6889,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3193,(R (R Z7761 u34 34) u98 98),Z3193,Z3193⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R (R Z4879 u8 8) u56 56) u72 72),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1379 91),Z6095,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u57 Z2499 57),(R Z7057 u30 30),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3352⟩,⟨⟨(R Z799 u8 8),Z5201,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1572 27),(R Z6512 u30 30),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2699,Z7371,Z2699,Z2699⟩,Z3614⟩,⟨⟨Z1008,Z5494,Z1008,Z1008⟩,⟨(R u103 (R u101 Z1997 101) 103),Z6732,(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,⟨(R u121 Z2935 121),(R (R Z7522 u34 34) u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4267,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1036,Z5574,Z1036,Z1036⟩,⟨(R (R Z2112 u97 97) u109 109),Z6789,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u121 Z2973 121),(R (R Z7646 u34 34) u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),(R (R Z4813 u8 8) u72 72),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1201,(R (R Z5914 u34 34) u98 98),Z1201,Z1201⟩,⟨Z2401,Z6953,Z2401,Z2401⟩,⟨Z3260,Z7833,Z3260,Z3260⟩⟩,⟨⟨Z680,(R (R Z4903 u8 8) u72 72),Z680,Z680⟩,⟨(R u27 Z1403 27),(R (R Z6256 u34 34) u98 98),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2588 u98 98),(R (R (R Z7118 u30 30) u34 34) u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3420⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5341,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1640,(R (R Z6555 u34 34) u98 98),Z1640,Z1640⟩,⟨Z2806,Z7407,Z2806,Z2806⟩,Z3696⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R Z4740 u8 8) u72 72),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1095,Z5737,Z1095,Z1095⟩,⟨(R Z2220 u108 108),Z6826,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7689 u30 30) u34 34) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u10 Z484 10),(R (R (R Z4845 u8 8) u56 56) u72 72),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1240,Z6009,Z1240,Z1240⟩,⟨Z2444,(R (R Z6992 u34 34) u98 98),Z2444,Z2444⟩,Z3292⟩,⟨⟨(R Z723 u74 74),Z4964,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R Z1495 u85 85),(R (R Z6364 u34 34) u98 98),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2641,Z7149,Z2641,Z2641⟩,Z3509⟩,⟨⟨Z922,(R (R Z5378 u36 36) u56 56),Z922,Z922⟩,⟨Z1658,Z6610,Z1658,Z1658⟩,⟨Z2889,(R (R Z7449 u34 34) u98 98),Z2889,Z2889⟩,Z3776⟩⟩,⟨⟨⟨Z141,(R (R Z4765 u8 8) u72 72),Z141,Z141⟩,⟨Z1137,(R Z5776 u36 36),Z1137,Z1137⟩,⟨(R u37 Z2287 37),Z6859,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z3124 57),(R (R Z7743 u34 34) u98 98),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6061 u34 34) u98 98),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2470,Z7022,Z2470,Z2470⟩,Z3313⟩,⟨⟨Z771,Z5085,Z771,Z771⟩,⟨Z1549,Z6462,Z1549,Z1549⟩,⟨Z2684,(R Z7349 u30 30),Z2684,Z2684⟩,Z3570⟩,⟨⟨(R u91 Z973 91),Z5417,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1867 u98 98),Z6715,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2905,Z7479,Z2905,Z2905⟩,Z3830⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R (R Z4789 u8 8) u36 36) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u21 Z1162 21),(R Z5834 u56 56),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2371,Z6895,Z2371,Z2371⟩,⟨Z3200,(R (R Z7765 u34 34) u98 98),Z3200,Z3200⟩⟩,⟨⟨Z634,(R (R Z4884 u8 8) u72 72),Z634,Z634⟩,⟨(R u91 Z1383 91),Z6122,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2541,(R Z7071 u30 30),Z2541,Z2541⟩,Z3359⟩,⟨⟨(R Z803 u8 8),Z5292,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1586 91),(R (R Z6534 u34 34) u98 98),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7387,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3642⟩,⟨⟨Z1013,Z5518,Z1013,Z1013⟩,⟨(R u103 Z2009 103),Z6742,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u121 Z2939 121),(R (R Z7527 u34 34) u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4407 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1040,Z5580,Z1040,Z1040⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6795 u30 30),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2978 121),(R (R Z7650 u34 34) u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z4819 u8 8) u72 72),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R Z1223 u56 56),Z5958,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R Z2407 u39 39),(R (R Z6972 u34 34) u98 98),(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3265,Z7840,Z3265,Z3265⟩⟩,⟨⟨(R u10 Z689 10),Z4923,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1424 91),Z6294,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2592 u98 98),(R (R Z7129 u34 34) u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3446⟩,⟨⟨(R u65 Z866 65),Z5352,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1644,(R (R Z6559 u34 34) u98 98),Z1644,Z1644⟩,⟨Z2824,Z7426,Z2824,Z2824⟩,Z3742⟩⟩,⟨⟨⟨Z88,(R (R Z4745 u8 8) u72 72),Z88,Z88⟩,⟨(R u21 Z1101 21),(R Z5754 u36 36),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u44 Z2226 44),(R (R Z6839 u34 34) u98 98),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z3089,(R (R (R Z7694 u30 30) u34 34) u98 98),Z3089,Z3089⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4852 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1249,Z6015,Z1249,Z1249⟩,⟨(R u44 Z2448 44),(R (R Z6997 u34 34) u98 98),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3298⟩,⟨⟨Z731,(R Z5012 u36 36),Z731,Z731⟩,⟨Z1529,Z6378,Z1529,Z1529⟩,⟨Z2646,Z7168,Z2646,Z2646⟩,Z3521⟩,⟨⟨Z929,Z5387,Z929,Z929⟩,⟨Z1765,Z6626,Z1765,Z1765⟩,⟨Z2893,Z7455,Z2893,Z2893⟩,Z3792⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4770 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1141,(R (R Z5784 u36 36) u56 56),Z1141,Z1141⟩,⟨Z2332,Z6874,Z2332,Z2332⟩,⟨(R (R Z3155 u109 109) u117 117),(R (R Z7747 u34 34) u98 98),(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4868 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1354 u74 74),Z6066,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2477,Z7027,Z2477,Z2477⟩,Z3317⟩,⟨⟨Z776,(R Z5098 u56 56),Z776,Z776⟩,⟨(R u27 Z1554 27),Z6482,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2688,(R (R Z7356 u34 34) u98 98),Z2688,Z2688⟩,Z3577⟩,⟨⟨(R u91 Z982 91),Z5458,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1885 37),(R (R Z6721 u34 34) u98 98),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2910,Z7503,Z2910,Z2910⟩,Z3841⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z4794 u8 8) u72 72),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1168,(R Z5849 u56 56),Z1168,Z1168⟩,⟨(R (R Z2379 u102 102) u109 109),Z6899,(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,⟨Z3205,Z7771,Z3205,Z3205⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z4888 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1388 91),(R (R Z6131 u34 34) u98 98),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2562 u34 34),Z7076,(R Z2562 u34 34),(R Z2562 u34 34)⟩,Z3376⟩,⟨⟨Z810,Z5321,Z810,Z810⟩,⟨(R u91 Z1596 91),(R (R Z6538 u34 34) u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2771,Z7391,Z2771,Z2771⟩,Z3649⟩,⟨⟨Z1021,Z5537,Z1021,Z1021⟩,⟨(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56),Z6765,(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56)⟩,⟨(R u121 Z2943 121),Z7531,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4011 u8 8) u36 36) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1029,(R Z5546 u36 36),Z1029,Z1029⟩,⟨(R u103 Z2043 103),Z6776,(R u103 Z2043 103),(R u103 Z2043 103)⟩,⟨(R u57 Z2948 57),Z7555,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z4803 u8 8) u36 36) u72 72),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1183,(R Z5857 u56 56),Z1183,Z1183⟩,⟨Z2386,Z6930,Z2386,Z2386⟩,⟨Z3211,Z7803,Z3211,Z3211⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R (R Z4894 u8 8) u56 56) u72 72),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1393 91),Z6158,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2568,Z7087,Z2568,Z2568⟩,Z3385⟩,⟨⟨(R Z824 u72 72),Z5333,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1623,(R (R Z6547 u34 34) u98 98),Z1623,Z1623⟩,⟨Z2794,Z7397,Z2794,Z2794⟩,Z3666⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z4719 u56 56),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u21 Z1051 21),Z5625,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z2170,Z6803,Z2170,Z2170⟩,⟨Z2999,Z7661,Z2999,Z2999⟩⟩,⟨⟨(R u10 Z460 10),(R (R Z4825 u8 8) u72 72),(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1228,Z5982,Z1228,Z1228⟩,⟨Z2437,Z6978,Z2437,Z2437⟩,Z3274⟩,⟨⟨Z706,Z4949,Z706,Z706⟩,⟨(R u91 Z1429 91),Z6338,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2613,(R (R Z7135 u34 34) u98 98),Z2613,Z2613⟩,Z3470⟩,⟨⟨Z898,Z5362,Z898,Z898⟩,⟨Z1651,(R (R Z6564 u34 34) u98 98),Z1651,Z1651⟩,⟨(R u103 Z2838 103),Z7432,(R u103 Z2838 103),(R u103 Z2838 103)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4753 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1111,(R Z5763 u36 36),Z1111,Z1111⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z6845 u34 34) u98 98),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R Z3101 u108 108),(R (R Z7735 u34 34) u98 98),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4857 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1254,Z6030,Z1254,Z1254⟩,⟨(R u44 Z2453 44),Z7004,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3304⟩,⟨⟨Z751,Z5022,Z751,Z751⟩,⟨Z1537,Z6394,Z1537,Z1537⟩,⟨Z2662,Z7315,Z2662,Z2662⟩,Z3546⟩,⟨⟨Z934,Z5400,Z934,Z934⟩,⟨(R Z1815 u97 97),Z6694,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2898,Z7464,Z2898,Z2898⟩,Z3817⟩⟩,⟨⟨⟨Z182,(R (R Z4778 u8 8) u72 72),Z182,Z182⟩,⟨Z1147,(R Z5811 u56 56),Z1147,Z1147⟩,⟨Z2345,Z6883,Z2345,Z2345⟩,⟨(R Z3180 u30 30),(R (R Z7758 u34 34) u98 98),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z4874 u8 8) u72 72),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u27 Z1363 27),Z6090,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2486 u108 108),Z7032,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3339⟩,⟨⟨Z784,Z5162,Z784,Z784⟩,⟨(R u27 Z1566 27),(R (R (R Z6496 u30 30) u34 34) u98 98),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2695,(R (R Z7361 u34 34) u98 98),Z2695,Z2695⟩,Z3595⟩,⟨⟨Z1002,(R Z5470 u36 36),Z1002,Z1002⟩,⟨(R u103 (R u101 Z1988 101) 103),Z6728,(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,⟨(R u121 Z2932 121),(R Z7513 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4067,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1033,(R Z5562 u56 56),Z1033,Z1033⟩,⟨(R u121 Z2093 121),Z6781,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2952 57),(R (R (R Z7633 u30 30) u34 34) u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R Z4808 u8 8) u72 72),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R Z1198 u85 85),(R Z5870 u56 56),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2394,(R (R Z6949 u34 34) u98 98),Z2394,Z2394⟩,⟨Z3245,Z7810,Z3245,Z3245⟩⟩,⟨⟨Z675,(R (R (R Z4900 u8 8) u56 56) u72 72),Z675,Z675⟩,⟨(R u27 Z1399 27),Z6246,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2580,Z7109,Z2580,Z2580⟩,Z3412⟩,⟨⟨(R Z828 u72 72),Z5338,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1632 u30 30),(R (R Z6552 u34 34) u98 98),(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R (R Z2802 u102 102) u117 117),Z7402,(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4734 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z5734 u56 56),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z2196,Z6823,Z2196,Z2196⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7675,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u10 Z480 10),(R (R Z4840 u8 8) u72 72),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1234,(R (R Z5991 u34 34) u98 98),Z1234,Z1234⟩,⟨(R u44 Z2441 44),(R Z6983 u30 30),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3283⟩,⟨⟨Z713,Z4959,Z713,Z713⟩,⟨(R Z1470 u30 30),(R (R Z6361 u34 34) u98 98),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2623,Z7143,Z2623,Z2623⟩,Z3491⟩,⟨⟨Z913,Z5372,Z913,Z913⟩,⟨Z1655,Z6582,Z1655,Z1655⟩,⟨Z2886,(R (R Z7445 u34 34) u98 98),Z2886,Z2886⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4761 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1134,(R Z5773 u36 36),Z1134,Z1134⟩,⟨(R u37 Z2281 37),Z6852,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z3112 57),(R (R Z7739 u34 34) u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u10 Z567 10),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6046,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2464,Z7010,Z2464,Z2464⟩,Z3309⟩,⟨⟨Z755,Z5076,Z755,Z755⟩,⟨Z1546,(R (R Z6454 u34 34) u98 98),Z1546,Z1546⟩,⟨Z2677,(R (R (R Z7343 u30 30) u34 34) u98 98),Z2677,Z2677⟩,Z3564⟩,⟨⟨(R u27 Z954 27),(R Z5412 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1863,Z6706,Z1863,Z1863⟩,⟨Z2902,Z7476,Z2902,Z2902⟩,Z3823⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4783 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u21 Z1152 21),(R Z5819 u56 56),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2353 u38 38),(R (R Z6891 u34 34) u98 98),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3196,(R (R Z7762 u34 34) u98 98),Z3196,Z3196⟩⟩,⟨⟨Z618,(R (R Z4880 u8 8) u72 72),Z618,Z618⟩,⟨(R u91 Z1380 91),Z6098,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u121 Z2516 121),(R (R Z7058 u34 34) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3353⟩,⟨⟨Z800,Z5208,Z800,Z800⟩,⟨(R u91 Z1580 91),(R Z6518 u30 30),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u37 Z2703 37),Z7372,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3615⟩,⟨⟨Z1009,Z5496,Z1009,Z1009⟩,⟨(R u103 (R u101 Z1998 101) 103),Z6733,(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,⟨(R u121 Z2936 121),(R (R Z7523 u34 34) u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4271,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1037,Z5576,Z1037,Z1037⟩,⟨Z2117,Z6790,Z2117,Z2117⟩,⟨(R u121 Z2974 121),(R (R Z7647 u34 34) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4815 u8 8) u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1202,Z5953,Z1202,Z1202⟩,⟨(R Z2403 u39 39),Z6954,(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨Z3262,Z7835,Z3262,Z3262⟩⟩,⟨⟨(R u10 Z682 10),Z4907,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1421 91),Z6270,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2589,(R Z7119 u30 30),Z2589,Z2589⟩,Z3441⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5345,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1641,(R (R Z6556 u34 34) u98 98),Z1641,Z1641⟩,⟨Z2817,Z7409,Z2817,Z2817⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1096 21),(R Z5747 u56 56),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z2221 u108 108),(R (R (R Z6829 u30 30) u34 34) u98 98),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7691 u30 30) u34 34) u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u10 Z485 10),(R (R Z4846 u8 8) u72 72),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1242,Z6011,Z1242,Z1242⟩,⟨Z2445,(R (R Z6993 u34 34) u98 98),Z2445,Z2445⟩,Z3294⟩,⟨⟨Z724,Z4965,Z724,Z724⟩,⟨(R Z1499 u85 85),Z6366,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2642,Z7158,Z2642,Z2642⟩,Z3512⟩,⟨⟨Z924,(R Z5379 u36 36),Z924,Z924⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6614,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2890,(R (R Z7450 u34 34) u98 98),Z2890,Z2890⟩,Z3780⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4766 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1138,(R (R Z5779 u36 36) u56 56),Z1138,Z1138⟩,⟨(R u37 Z2290 37),Z6860,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3132 121),(R (R Z7744 u34 34) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u10 Z579 10),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6062 u34 34) u98 98),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2471,Z7023,Z2471,Z2471⟩,Z3314⟩,⟨⟨Z772,Z5086,Z772,Z772⟩,⟨Z1550,Z6470,Z1550,Z1550⟩,⟨Z2685,(R Z7351 u30 30),Z2685,Z2685⟩,Z3572⟩,⟨⟨(R u91 Z977 91),(R Z5421 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1868 u98 98) u108 108),Z6716,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2906,Z7481,Z2906,Z2906⟩,Z3833⟩⟩,⟨⟨⟨Z247,(R (R Z4791 u8 8) u72 72),Z247,Z247⟩,⟨(R u21 Z1163 21),(R Z5843 u56 56),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R (R Z2376 u102 102) u109 109),Z6896,(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,⟨Z3201,(R (R Z7766 u34 34) u98 98),Z3201,Z3201⟩⟩,⟨⟨Z637,(R (R (R Z4885 u8 8) u56 56) u72 72),Z637,Z637⟩,⟨(R u91 Z1384 91),(R Z6126 u30 30),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2548,(R (R Z7072 u34 34) u98 98),Z2548,Z2548⟩,Z3372⟩,⟨⟨Z804,(R Z5294 u56 56),Z804,Z804⟩,⟨(R u91 Z1590 91),(R (R Z6535 u34 34) u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7388,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3644⟩,⟨⟨Z1014,Z5519,Z1014,Z1014⟩,⟨Z2011,Z6743,Z2011,Z2011⟩,⟨(R u121 Z2940 121),(R (R Z7528 u34 34) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4563 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1041,(R Z5582 u56 56),Z1041,Z1041⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R Z6796 u34 34) u98 98),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2979 121),(R (R Z7651 u34 34) u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4820 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5966,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2418,Z6973,Z2418,Z2418⟩,Z3267⟩,⟨⟨Z699,Z4938,Z699,Z699⟩,⟨(R u91 Z1425 91),(R (R Z6310 u34 34) u98 98),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2593 u98 98),(R (R Z7131 u34 34) u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3449⟩,⟨⟨(R Z878 u85 85),Z5354,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1646,(R (R Z6560 u34 34) u98 98),Z1646,Z1646⟩,⟨(R (R Z2827 u39 39) u56 56),Z7428,(R (R Z2827 u39 39) u56 56),(R (R Z2827 u39 39) u56 56)⟩,Z3743⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4747 u8 8) u56 56) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1102 21),(R Z5755 u36 36),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u44 Z2229 44),(R (R Z6840 u34 34) u98 98),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z3093,(R (R (R Z7695 u30 30) u34 34) u98 98),Z3093,Z3093⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4853 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1250 u72 72),Z6016,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2449,(R (R Z6998 u34 34) u98 98),Z2449,Z2449⟩,Z3299⟩,⟨⟨Z732,(R Z5014 u36 36),Z732,Z732⟩,⟨Z1530,Z6382,Z1530,Z1530⟩,⟨Z2647,(R (R Z7297 u34 34) u98 98),Z2647,Z2647⟩,Z3524⟩,⟨⟨Z930,Z5390,Z930,Z930⟩,⟨(R (R Z1786 u36 36) u39 39),Z6670,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨Z2894,Z7457,Z2894,Z2894⟩,Z3799⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R (R Z4774 u8 8) u36 36) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1143 u85 85),(R Z5798 u56 56),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2333,Z6875,Z2333,Z2333⟩,⟨Z3158,(R (R Z7754 u34 34) u98 98),Z3158,Z3158⟩⟩,⟨⟨Z596,(R (R Z4869 u8 8) u72 72),Z596,Z596⟩,⟨Z1355,Z6070,Z1355,Z1355⟩,⟨Z2481,Z7028,Z2481,Z2481⟩,Z3319⟩,⟨⟨Z777,Z5106,Z777,Z777⟩,⟨(R u27 Z1558 27),Z6486,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2689,(R (R Z7357 u34 34) u98 98),Z2689,Z2689⟩,Z3579⟩,⟨⟨Z985,(R Z5465 u36 36),Z985,Z985⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),Z6723,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,⟨Z2911,Z7504,Z2911,Z2911⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R (R (R Z4795 u8 8) u56 56) u72 72),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1173,Z5850,Z1173,Z1173⟩,⟨(R (R Z2380 u102 102) u109 109),Z6900,(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,⟨Z3206,Z7772,Z3206,Z3206⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4889 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1389 91),Z6134,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2563,Z7083,Z2563,Z2563⟩,Z3378⟩,⟨⟨Z815,Z5326,Z815,Z815⟩,⟨(R u91 Z1597 91),(R (R Z6539 u34 34) u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7393,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3651⟩,⟨⟨Z1022,(R Z5538 u56 56),Z1022,Z1022⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R Z6768 u30 30),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56)⟩,⟨(R u121 Z2944 121),Z7534,(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4015 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1030,(R Z5548 u36 36),Z1030,Z1030⟩,⟨Z2054,Z6777,Z2054,Z2054⟩,⟨(R u57 Z2949 57),Z7559,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z4804 u8 8) u72 72),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1195 u85 85),(R Z5863 u56 56),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2388,(R (R Z6936 u34 34) u98 98),Z2388,Z2388⟩,⟨Z3219,Z7806,Z3219,Z3219⟩⟩,⟨⟨Z671,(R (R Z4895 u8 8) u72 72),Z671,Z671⟩,⟨(R u27 Z1395 27),Z6162,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2571,Z7090,Z2571,Z2571⟩,Z3386⟩,⟨⟨(R Z825 u72 72),Z5334,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1626,(R (R Z6548 u34 34) u98 98),Z1626,Z1626⟩,⟨Z2797,Z7399,Z2797,Z2797⟩,Z3670⟩⟩,⟨⟨⟨Z35,Z4723,Z35,Z35⟩,⟨(R u21 Z1055 21),(R Z5667 u36 36),(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u44 Z2172 44),(R (R Z6819 u34 34) u98 98),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7662,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u10 Z462 10),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u10 Z462 10),(R u10 Z462 10)⟩,⟨Z1229,(R Z5986 u30 30),Z1229,Z1229⟩,⟨Z2438,Z6979,Z2438,Z2438⟩,Z3276⟩,⟨⟨Z707,Z4951,Z707,Z707⟩,⟨(R u91 Z1430 91),Z6340,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2616,(R (R Z7136 u34 34) u98 98),Z2616,Z2616⟩,Z3472⟩,⟨⟨Z901,Z5366,Z901,Z901⟩,⟨Z1652,(R (R Z6566 u34 34) u98 98),Z1652,Z1652⟩,⟨(R u103 Z2840 103),(R (R (R Z7434 u30 30) u34 34) u98 98),(R u103 Z2840 103),(R u103 Z2840 103)⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4754 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1114,(R (R Z5764 u36 36) u56 56),Z1114,Z1114⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z6846 u34 34) u98 98),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R Z3102 u108 108),(R (R Z7736 u34 34) u98 98),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4858 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6038,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2454 44),Z7005,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3305⟩,⟨⟨Z752,(R Z5025 u56 56),Z752,Z752⟩,⟨Z1538,Z6398,Z1538,Z1538⟩,⟨(R (R Z2672 u36 36) u56 56),(R (R Z7333 u34 34) u98 98),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3547⟩,⟨⟨Z935,Z5401,Z935,Z935⟩,⟨Z1850,Z6698,Z1850,Z1850⟩,⟨Z2899,Z7465,Z2899,Z2899⟩,Z3818⟩⟩,⟨⟨⟨Z187,(R (R (R Z4780 u8 8) u56 56) u72 72),Z187,Z187⟩,⟨Z1148,(R Z5812 u56 56),Z1148,Z1148⟩,⟨Z2348,Z6885,Z2348,Z2348⟩,⟨(R Z3181 u30 30),(R (R Z7759 u34 34) u98 98),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4876 u8 8) u72 72),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u27 Z1377 27),Z6093,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2487 u108 108),Z7033,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3341⟩,⟨⟨Z789,(R Z5174 u56 56),Z789,Z789⟩,⟨(R u27 Z1570 27),(R Z6498 u30 30),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2696,Z7362,Z2696,Z2696⟩,Z3596⟩,⟨⟨Z1003,Z5487,Z1003,Z1003⟩,⟨(R u103 (R u101 Z1995 101) 103),Z6729,(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,⟨(R u121 Z2933 121),(R Z7516 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4131,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1034,(R Z5568 u56 56),Z1034,Z1034⟩,⟨(R u121 Z2100 121),(R (R Z6783 u34 34) u98 98),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2953 57),(R (R Z7643 u34 34) u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z4809 u8 8) u56 56) u72 72),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1199,(R Z5871 u56 56),Z1199,Z1199⟩,⟨Z2395,Z6950,Z2395,Z2395⟩,⟨Z3258,Z7811,Z3258,Z3258⟩⟩,⟨⟨(R u10 Z676 10),(R (R Z4901 u8 8) u72 72),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u27 Z1401 27),(R Z6250 u30 30),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2582,Z7110,Z2582,Z2582⟩,Z3413⟩,⟨⟨(R Z829 u72 72),Z5339,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1634,(R (R Z6553 u34 34) u98 98),Z1634,Z1634⟩,⟨(R (R Z2803 u102 102) u117 117),Z7405,(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩,Z3692⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R (R Z4735 u8 8) u72 72),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5735,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R Z2217 u108 108),Z6824,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7680,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u10 Z481 10),(R (R Z4842 u8 8) u72 72),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1236,Z5998,Z1236,Z1236⟩,⟨(R u44 Z2442 44),(R Z6986 u30 30),(R u44 Z2442 44),(R u44 Z2442 44)⟩,(R Z3285 u56 56)⟩,⟨⟨Z717,(R Z4962 u56 56),Z717,Z717⟩,⟨Z1476,(R (R Z6362 u34 34) u98 98),Z1476,Z1476⟩,⟨Z2630,Z7144,Z2630,Z2630⟩,Z3496⟩,⟨⟨Z914,(R Z5376 u36 36),Z914,Z914⟩,⟨Z1656,Z6586,Z1656,Z1656⟩,⟨Z2887,(R (R Z7447 u34 34) u98 98),Z2887,Z2887⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4762 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1135,(R Z5774 u36 36),Z1135,Z1135⟩,⟨(R u37 Z2284 37),Z6857,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z3117 57),(R (R Z7740 u34 34) u98 98),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z570,(R (R (R Z4862 u8 8) u36 36) u72 72),Z570,Z570⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6054,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2465,Z7011,Z2465,Z2465⟩,Z3310⟩,⟨⟨Z758,(R Z5078 u36 36),Z758,Z758⟩,⟨Z1547,(R (R Z6455 u34 34) u98 98),Z1547,Z1547⟩,⟨Z2679,(R Z7344 u30 30),Z2679,Z2679⟩,Z3566⟩,⟨⟨(R u91 Z967 91),Z5415,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1865 u98 98) u108 108),Z6710,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2903,Z7477,Z2903,Z2903⟩,Z3824⟩⟩,⟨⟨⟨Z191,(R (R Z4785 u8 8) u72 72),Z191,Z191⟩,⟨Z1158,Z5820,Z1158,Z1158⟩,⟨(R Z2354 u38 38),Z6892,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3198,(R (R Z7763 u34 34) u98 98),Z3198,Z3198⟩⟩,⟨⟨Z621,(R (R Z4882 u8 8) u72 72),Z621,Z621⟩,⟨(R u91 Z1381 91),Z6110,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 Z2529 121),Z7064,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3355⟩,⟨⟨(R Z801 u8 8),Z5215,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1584 91),(R Z6526 u30 30),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7384,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3616⟩,⟨⟨Z1011,Z5498,Z1011,Z1011⟩,⟨(R u103 (R u101 Z1999 101) 103),(R Z6737 u30 30),(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,⟨(R u121 Z2937 121),(R (R Z7525 u34 34) u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4303,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1038,Z5578,Z1038,Z1038⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6791,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u121 Z2975 121),(R (R Z7648 u34 34) u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R (R Z4816 u8 8) u36 36) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1206,Z5954,Z1206,Z1206⟩,⟨(R Z2404 u39 39),Z6956,(R Z2404 u39 39),(R Z2404 u39 39)⟩,⟨Z3263,Z7836,Z3263,Z3263⟩⟩,⟨⟨(R u10 Z684 10),Z4912,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1422 91),Z6276,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2590 u98 98),(R Z7126 u30 30),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3443⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5349,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1642,(R (R Z6557 u34 34) u98 98),Z1642,Z1642⟩,⟨Z2819,(R (R Z7424 u34 34) u98 98),Z2819,Z2819⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4742 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1098 21),(R Z5748 u56 56),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z2222,(R Z6833 u30 30),Z2222,Z2222⟩,⟨(R u44 Z3069 44),(R (R (R Z7692 u30 30) u34 34) u98 98),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4847 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1245,Z6013,Z1245,Z1245⟩,⟨(R u44 Z2446 44),(R (R Z6995 u34 34) u98 98),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3295⟩,⟨⟨Z726,Z4968,Z726,Z726⟩,⟨Z1527,Z6370,Z1527,Z1527⟩,⟨Z2644,Z7159,Z2644,Z2644⟩,Z3517⟩,⟨⟨Z926,Z5382,Z926,Z926⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6618,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2891,(R (R Z7451 u34 34) u98 98),Z2891,Z2891⟩,Z3786⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4768 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1139,(R Z5780 u36 36),Z1139,Z1139⟩,⟨(R u37 Z2291 37),Z6861,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3138 121),(R (R Z7745 u34 34) u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1307,(R (R Z6063 u34 34) u98 98),Z1307,Z1307⟩,⟨Z2475,Z7024,Z2475,Z2475⟩,Z3315⟩,⟨⟨Z774,Z5088,Z774,Z774⟩,⟨Z1551,Z6474,Z1551,Z1551⟩,⟨Z2686,(R (R Z7353 u34 34) u98 98),Z2686,Z2686⟩,Z3574⟩,⟨⟨(R u91 Z979 91),Z5425,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1870 u98 98) u108 108),Z6717,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2908,Z7482,Z2908,Z2908⟩,Z3835⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4792 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1164 21),(R Z5847 u56 56),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z2377 u102 102) u109 109),Z6897,(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,⟨Z3203,(R (R Z7767 u34 34) u98 98),Z3203,Z3203⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4886 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1385 91),(R (R Z6129 u34 34) u98 98),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2554,Z7073,Z2554,Z2554⟩,Z3373⟩,⟨⟨Z807,Z5313,Z807,Z807⟩,⟨(R u91 Z1591 91),(R (R Z6536 u34 34) u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2753,Z7389,Z2753,Z2753⟩,Z3645⟩,⟨⟨Z1016,Z5535,Z1016,Z1016⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56),Z6744,(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56)⟩,⟨(R u121 Z2941 121),(R (R Z7529 u34 34) u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4595,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1043 21),(R Z5583 u56 56),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6798,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2980 121),Z7654,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4821 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5973,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2431 u109 109),Z6974,(R Z2431 u109 109),(R Z2431 u109 109)⟩,Z3268⟩,⟨⟨Z700,Z4941,Z700,Z700⟩,⟨(R u91 Z1426 91),(R (R Z6312 u34 34) u98 98),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2594,(R (R Z7132 u34 34) u98 98),Z2594,Z2594⟩,Z3463⟩,⟨⟨Z883,Z5356,Z883,Z883⟩,⟨Z1647,(R (R Z6561 u34 34) u98 98),Z1647,Z1647⟩,⟨(R (R Z2829 u39 39) u56 56),Z7429,(R (R Z2829 u39 39) u56 56),(R (R Z2829 u39 39) u56 56)⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4750 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1105 21),(R (R Z5757 u36 36) u56 56),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u44 Z2230 44),(R (R Z6842 u34 34) u98 98),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z3096,(R (R (R Z7696 u30 30) u34 34) u98 98),Z3096,Z3096⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4854 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1251 u72 72),Z6018,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2450,(R (R Z6999 u34 34) u98 98),Z2450,Z2450⟩,Z3301⟩,⟨⟨Z733,(R (R Z5017 u36 36) u56 56),Z733,Z733⟩,⟨Z1533,Z6386,Z1533,Z1533⟩,⟨Z2649,(R (R Z7310 u34 34) u98 98),Z2649,Z2649⟩,Z3525⟩,⟨⟨Z931,Z5391,Z931,Z931⟩,⟨(R (R Z1787 u36 36) u39 39),Z6682,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨Z2895,Z7458,Z2895,Z2895⟩,Z3810⟩⟩,⟨⟨⟨Z175,(R (R Z4775 u8 8) u72 72),Z175,Z175⟩,⟨(R Z1144 u85 85),Z5799,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2339,Z6877,Z2339,Z2339⟩,⟨Z3166,(R (R Z7755 u34 34) u98 98),Z3166,Z3166⟩⟩,⟨⟨Z608,(R (R Z4870 u8 8) u72 72),Z608,Z608⟩,⟨(R Z1356 u74 74),Z6078,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2482 u108 108),Z7029,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3321⟩,⟨⟨Z778,(R Z5151 u36 36),Z778,Z778⟩,⟨(R u27 Z1560 27),(R (R (R Z6493 u30 30) u34 34) u98 98),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2690,(R (R Z7358 u34 34) u98 98),Z2690,Z2690⟩,Z3589⟩,⟨⟨Z989,(R Z5466 u36 36),Z989,Z989⟩,⟨(R u103 (R u101 Z1985 101) 103),Z6725,(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,⟨(R u57 Z2929 57),Z7506,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3858⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4796 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1180,Z5851,Z1180,Z1180⟩,⟨Z2382,(R Z6921 u30 30),Z2382,Z2382⟩,⟨Z3207,Z7782,Z3207,Z3207⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R (R Z4890 u8 8) u56 56) u72 72),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1390 91),Z6138,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2564 u34 34),(R Z7084 u30 30),(R Z2564 u34 34),(R Z2564 u34 34)⟩,Z3380⟩,⟨⟨Z816,Z5327,Z816,Z816⟩,⟨(R u91 Z1598 91),(R (R Z6540 u34 34) u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7394,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3661⟩,⟨⟨Z1025,Z5540,Z1025,Z1025⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u39 39) u56 56),(R (R Z6769 u34 34) u98 98),(R (R (R (R Z2036 u8 8) u36 36) u39 39) u56 56),(R (R (R (R Z2036 u8 8) u36 36) u39 39) u56 56)⟩,⟨(R u121 Z2945 121),Z7540,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3888⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4023 u8 8) u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1031,Z5552,Z1031,Z1031⟩,⟨(R (R Z2063 u72 72) u102 102),Z6778,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨(R u57 Z2950 57),Z7560,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z300,(R (R Z4806 u8 8) u72 72),Z300,Z300⟩,⟨(R Z1196 u85 85),(R Z5865 u56 56),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2389,Z6938,Z2389,Z2389⟩,⟨Z3233,Z7807,Z3233,Z3233⟩⟩,⟨⟨(R u10 Z672 10),(R (R (R Z4898 u8 8) u56 56) u72 72),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u27 Z1396 27),Z6166,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2574,Z7094,Z2574,Z2574⟩,Z3388⟩,⟨⟨Z826,Z5335,Z826,Z826⟩,⟨(R Z1629 u30 30),(R (R Z6549 u34 34) u98 98),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R (R Z2800 u102 102) u117 117),(R Z7400 u30 30),(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4727,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5677,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u44 Z2175 44),Z6820,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7663,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u10 Z463 10),(R (R Z4833 u8 8) u72 72),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1231,(R (R Z5989 u34 34) u98 98),Z1231,Z1231⟩,⟨Z2439,Z6980,Z2439,Z2439⟩,Z3277⟩,⟨⟨Z711,Z4952,Z711,Z711⟩,⟨Z1446,Z6354,Z1446,Z1446⟩,⟨Z2618,Z7139,Z2618,Z2618⟩,Z3475⟩,⟨⟨Z904,Z5370,Z904,Z904⟩,⟨Z1653,(R (R Z6568 u34 34) u98 98),Z1653,Z1653⟩,⟨(R u103 Z2852 103),(R Z7442 u30 30),(R u103 Z2852 103),(R u103 Z2852 103)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1132,(R Z5765 u36 36),Z1132,Z1132⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z6847 u34 34) u98 98),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R Z3103 u108 108),(R (R Z7737 u34 34) u98 98),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z560,(R (R (R Z4859 u8 8) u36 36) u72 72),Z560,Z560⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6040,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2455,Z7006,Z2455,Z2455⟩,Z3307⟩,⟨⟨Z753,Z5073,Z753,Z753⟩,⟨Z1539,(R Z6450 u30 30),Z1539,Z1539⟩,⟨(R (R Z2673 u36 36) u56 56),Z7334,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3550⟩,⟨⟨(R u27 Z941 27),(R Z5404 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1851,Z6702,Z1851,Z1851⟩,⟨Z2900,Z7474,Z2900,Z2900⟩,Z3820⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4781 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u21 Z1150 21),Z5817,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R Z2350 u38 38),Z6887,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3192,(R (R Z7760 u34 34) u98 98),Z3192,Z3192⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4877 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1378 91),Z6094,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u57 Z2490 57),Z7036,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3351⟩,⟨⟨(R Z798 u8 8),Z5199,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1571 27),(R Z6510 u30 30),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2698,Z7366,Z2698,Z2698⟩,Z3613⟩,⟨⟨Z1005,(R Z5490 u56 56),Z1005,Z1005⟩,⟨(R u103 (R u101 Z1996 101) 103),Z6730,(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,⟨(R u121 Z2934 121),(R Z7520 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4155,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1035,Z5572,Z1035,Z1035⟩,⟨(R u121 Z2106 121),Z6784,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2954 57),(R (R Z7644 u34 34) u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R (R Z4810 u8 8) u72 72),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R Z1200 u85 85),Z5907,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2398,Z6951,Z2398,Z2398⟩,⟨Z3259,Z7815,Z3259,Z3259⟩⟩,⟨⟨(R u10 Z678 10),(R (R Z4902 u8 8) u72 72),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1402 27),(R (R Z6254 u34 34) u98 98),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2585,Z7114,Z2585,Z2585⟩,Z3415⟩,⟨⟨Z830,Z5340,Z830,Z830⟩,⟨Z1635,(R (R Z6554 u34 34) u98 98),Z1635,Z1635⟩,⟨(R (R Z2804 u102 102) u117 117),Z7406,(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4737 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5736,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R Z2219 u108 108),Z6825,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7688 u30 30) u34 34) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u10 Z482 10),(R (R Z4843 u8 8) u72 72),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1238,Z6006,Z1238,Z1238⟩,⟨Z2443,(R Z6988 u30 30),Z2443,Z2443⟩,(R Z3289 u56 56)⟩,⟨⟨(R Z719 u74 74),Z4963,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z1494 u85 85),(R (R Z6363 u34 34) u98 98),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2639,Z7148,Z2639,Z2639⟩,Z3508⟩,⟨⟨Z918,(R Z5377 u36 36),Z918,Z918⟩,⟨Z1657,Z6590,Z1657,Z1657⟩,⟨Z2888,(R (R Z7448 u34 34) u98 98),Z2888,Z2888⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4764 u8 8) u56 56) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1136,(R (R Z5775 u36 36) u56 56),Z1136,Z1136⟩,⟨(R u37 Z2285 37),Z6858,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3118 57),(R (R Z7742 u34 34) u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u10 Z576 10),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6058 u30 30),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2469,Z7015,Z2469,Z2469⟩,Z3312⟩,⟨⟨Z765,Z5079,Z765,Z765⟩,⟨Z1548,Z6458,Z1548,Z1548⟩,⟨Z2680,(R Z7347 u30 30),Z2680,Z2680⟩,Z3568⟩,⟨⟨(R u91 Z971 91),Z5416,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1866 u98 98) u108 108),Z6713,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2904,Z7478,Z2904,Z2904⟩,Z3825⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4788 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u21 Z1160 21),Z5822,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2355 u38 38),Z6893,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3199,(R (R Z7764 u34 34) u98 98),Z3199,Z3199⟩⟩,⟨⟨Z628,(R (R Z4883 u8 8) u72 72),Z628,Z628⟩,⟨(R u91 Z1382 91),Z6114,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R Z2537 u97 97) u117 117),Z7070,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3357⟩,⟨⟨(R Z802 u8 8),Z5282,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1585 91),(R (R Z6533 u34 34) u98 98),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u37 Z2714 37),Z7385,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3620⟩,⟨⟨Z1012,Z5510,Z1012,Z1012⟩,⟨(R u103 (R u101 Z2000 101) 103),(R (R Z6738 u34 34) u98 98),(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,⟨(R u121 Z2938 121),(R (R Z7526 u34 34) u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4307,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1039,Z5579,Z1039,Z1039⟩,⟨(R u44 (R u10 Z2133 10) 44),Z6794,(R u44 (R u10 Z2133 10) 44),(R u44 (R u10 Z2133 10) 44)⟩,⟨(R u121 Z2976 121),(R (R Z7649 u34 34) u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z406,(R (R Z4817 u8 8) u72 72),Z406,Z406⟩,⟨Z1212,Z5955,Z1212,Z1212⟩,⟨(R Z2406 u39 39),Z6957,(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨Z3264,Z7838,Z3264,Z3264⟩⟩,⟨⟨Z686,Z4922,Z686,Z686⟩,⟨(R u91 Z1423 91),Z6282,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2591 u98 98),(R (R Z7128 u34 34) u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3445⟩,⟨⟨(R u65 Z859 65),Z5351,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1643,(R (R Z6558 u34 34) u98 98),Z1643,Z1643⟩,⟨Z2821,Z7425,Z2821,Z2821⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4744 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1099 21),(R Z5753 u36 36),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u44 Z2224 44),(R Z6835 u30 30),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z3074,(R (R (R Z7693 u30 30) u34 34) u98 98),Z3074,Z3074⟩⟩,⟨⟨(R u27 Z522 27),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1248 u72 72),Z6014,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 Z2447 44),(R (R Z6996 u34 34) u98 98),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3296⟩,⟨⟨Z728,Z4972,Z728,Z728⟩,⟨Z1528,Z6372,Z1528,Z1528⟩,⟨Z2645,Z7160,Z2645,Z2645⟩,Z3519⟩,⟨⟨Z927,Z5383,Z927,Z927⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6622,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2892,(R (R Z7452 u34 34) u98 98),Z2892,Z2892⟩,Z3789⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4769 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1140,(R (R Z5783 u36 36) u56 56),Z1140,Z1140⟩,⟨Z2329,Z6870,Z2329,Z2329⟩,⟨(R u121 Z3144 121),(R (R Z7746 u34 34) u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z582,(R (R (R Z4867 u8 8) u36 36) u72 72),Z582,Z582⟩,⟨(R Z1329 u30 30),(R (R Z6064 u34 34) u98 98),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2476,Z7025,Z2476,Z2476⟩,Z3316⟩,⟨⟨Z775,(R Z5092 u36 36),Z775,Z775⟩,⟨Z1552,Z6478,Z1552,Z1552⟩,⟨Z2687,(R (R Z7354 u34 34) u98 98),Z2687,Z2687⟩,Z3575⟩,⟨⟨(R u91 Z980 91),Z5426,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1883 37),Z6719,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2909,(R (R Z7502 u34 34) u98 98),Z2909,Z2909⟩,Z3839⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z4793 u8 8) u72 72),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1167,(R Z5848 u56 56),Z1167,Z1167⟩,⟨(R Z2378 u109 109),Z6898,(R Z2378 u109 109),(R Z2378 u109 109)⟩,⟨Z3204,(R (R Z7768 u34 34) u98 98),Z3204,Z3204⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z4887 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1387 91),(R (R Z6130 u34 34) u98 98),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2559,Z7074,Z2559,Z2559⟩,Z3375⟩,⟨⟨Z809,Z5316,Z809,Z809⟩,⟨(R u91 Z1592 91),(R (R Z6537 u34 34) u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2762,Z7390,Z2762,Z2762⟩,Z3647⟩,⟨⟨Z1018,Z5536,Z1018,Z1018⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),Z6745,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,⟨(R u121 Z2942 121),(R (R Z7530 u34 34) u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4607 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1044 21),Z5584,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z2168 u74 74) u98 98),Z6800,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u121 Z2981 121),Z7655,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4822 u8 8) u56 56) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5974,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2435,Z6976,Z2435,Z2435⟩,Z3270⟩,⟨⟨Z701,Z4946,Z701,Z701⟩,⟨(R u91 Z1427 91),Z6314,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2600,(R (R Z7133 u34 34) u98 98),Z2600,Z2600⟩,Z3465⟩,⟨⟨Z894,Z5360,Z894,Z894⟩,⟨Z1648,(R (R Z6562 u34 34) u98 98),Z1648,Z1648⟩,⟨(R (R Z2830 u39 39) u56 56),Z7430,(R (R Z2830 u39 39) u56 56),(R (R Z2830 u39 39) u56 56)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4751 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1107,(R Z5758 u36 36),Z1107,Z1107⟩,⟨(R u44 Z2235 44),(R (R Z6843 u34 34) u98 98),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R Z3099 u108 108),(R Z7701 u30 30),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u91 Z546 91),(R (R (R Z4855 u8 8) u56 56) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1252 u72 72),Z6022,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2451,(R (R Z7000 u34 34) u98 98),Z2451,Z2451⟩,Z3302⟩,⟨⟨Z739,(R Z5018 u36 36),Z739,Z739⟩,⟨Z1534,Z6388,Z1534,Z1534⟩,⟨Z2651,Z7311,Z2651,Z2651⟩,Z3539⟩,⟨⟨Z932,(R Z5393 u56 56),Z932,Z932⟩,⟨(R (R Z1788 u36 36) u39 39),Z6688,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨Z2896,Z7462,Z2896,Z2896⟩,Z3811⟩⟩,⟨⟨⟨Z176,(R (R Z4776 u8 8) u72 72),Z176,Z176⟩,⟨(R Z1145 u85 85),(R Z5803 u56 56),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2341,Z6878,Z2341,Z2341⟩,⟨Z3172,(R (R Z7756 u34 34) u98 98),Z3172,Z3172⟩⟩,⟨⟨(R Z612 u74 74),(R (R (R Z4872 u8 8) u56 56) u72 72),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1357 u74 74),Z6086,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2483 u108 108),Z7030,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3326⟩,⟨⟨Z780,Z5158,Z780,Z780⟩,⟨(R u27 Z1564 27),(R (R (R Z6494 u30 30) u34 34) u98 98),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2691,(R (R Z7359 u34 34) u98 98),Z2691,Z2691⟩,Z3591⟩,⟨⟨Z1000,(R Z5467 u36 36),Z1000,Z1000⟩,⟨(R u103 (R u101 Z1986 101) 103),Z6726,(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,⟨(R u121 Z2930 121),Z7509,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3859⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4799 u8 8) u72 72),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1181,Z5852,Z1181,Z1181⟩,⟨Z2383,(R (R Z6922 u34 34) u98 98),Z2383,Z2383⟩,⟨Z3208,Z7783,Z3208,Z3208⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z4891 u8 8) u72 72),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u91 Z1391 91),Z6150,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2565 u34 34),(R (R Z7085 u34 34) u98 98),(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3382⟩,⟨⟨Z819,Z5328,Z819,Z819⟩,⟨Z1606,(R (R Z6545 u34 34) u98 98),Z1606,Z1606⟩,⟨Z2790,Z7395,Z2790,Z2790⟩,Z3663⟩,⟨⟨Z1027,Z5541,Z1027,Z1027⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6774,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2946,Z7541,Z2946,Z2946⟩,Z3891⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33570 ok33570)
