import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s30641 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 57349) (lf 57349)) (node (lf 1017911383462019235) (lf 10603790366) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 106115691323553) (lf 1112503467102568468) (lf 106115691323553) (lf 106115691323553)) (node (lf 137454793089250) (lf 107762877497376) (lf 137454793089250) (lf 137454793089250))) (node (node (lf 1155211) (lf 11678081070) (lf 1155211) (lf 1155211)) (node (lf 130303739076749) (lf 14362001480) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758931085) (lf 1112503470458011718) (lf 13758931085) (lf 13758931085)) (node (lf 16980549813) (lf 8707800059272789360708) (lf 16980549813) (lf 16980549813))) (node (node (lf 1677910035) (lf 1026927928699289640) (lf 1677910035) (lf 1677910035)) (node (lf 33538661720085) (lf 9371972895929856196636) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967038103) (lf 96766418878476) (lf 14967038103) (lf 14967038103)) (lf 70926889590881)) (node (node (lf 88521223348365) (lf 963886881576763476) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723839311931) (lf 1135039060378615872) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101321425) (lf 90169885884436) (lf 15101321425) (lf 15101321425)) (lf 3260709))) (node (node (node (lf 1138823) (lf 3457381) (lf 1138823) (lf 1138823)) (node (lf 125906229469349) (lf 16107503656) (lf 125906229469349) (lf 125906229469349)) (node (lf 1614019) (lf 936836691409895456) (lf 1614019) (lf 1614019)) (node (lf 9298226494919463764140) (lf 96768029491236) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1216014782356905990) (lf 1966219) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 385063) (lf 125359358771296) (lf 385063) (lf 385063)) (node (lf 14027448463) (lf 1062963869255565392) (lf 14027448463) (lf 14027448463)) (node (lf 1693419988264583224) (lf 122059750096976) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 2214797335) (lf 16107724972) (lf 2214797335) (lf 2214797335)) (node (lf 1564857) (lf 1080987067146305576) (lf 1564857) (lf 1564857)) (node (lf 136354475983000) (lf 122055186694156) (lf 136354475983000) (lf 136354475983000)) (lf 3514795)) (node (node (lf 52228882915343) (lf 1135030264486920288) (lf 52228882915343) (lf 52228882915343)) (node (lf 103916399599773) (lf 9372081019704308629600) (lf 103916399599773) (lf 103916399599773)) (node (lf 64328208785445) (lf 8191291198819703324692) (lf 64328208785445) (lf 64328208785445)) (lf 3244337))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 15503532199) (lf 17047060606) (lf 15503532199) (lf 15503532199)) (node (lf 98530627489893313900199942) (lf 936838890433151012) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1007699) (lf 936838891037130788) (lf 1007699) (lf 1007699))) (node (node (lf 10134659219) (lf 1135014318682636312) (lf 10134659219) (lf 10134659219)) (node (lf 1369129474381430824) (lf 1080969473886257176) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 131956429430988) (lf 129754385612908) (lf 131956429430988) (lf 131956429430988)) (lf 17114816731)) (node (node (lf 50031738724379) (lf 131954483036212) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120639541) (lf 1135009372222488634) (lf 8120639541) (lf 8120639541)) (node (lf 53332690034775) (lf 8707601871202370748430) (lf 53332690034775) (lf 53332690034775)) (lf 3211535)) (node (node (lf 122608365592719) (lf 85772107743256) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298023808194401632412) (lf 891811141905858572) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16443547813) (lf 96767358402586) (lf 16443547813) (lf 16443547813)) (lf 3277117))) (node (node (node (lf 4764852231) (lf 3375485) (lf 4764852231) (lf 4764852231)) (node (lf 101716705222821) (lf 16107601972) (lf 101716705222821) (lf 101716705222821)) (node (lf 1679555) (lf 1112496872717058108) (lf 1679555) (lf 1679555)) (node (lf 8389599349) (lf 11812208688) (lf 8389599349) (lf 8389599349))) (node (node (lf 83418980840616371656237060) (lf 878294296917508126) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1080961229026328744) (lf 9150422815860589019164) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1531287650685190164) (lf 7305604284502109274124) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 139104597409980)) (node (node (lf 18143888236565) (lf 1008913531800387648) (lf 18143888236565) (lf 18143888236565)) (node (lf 9150449853405299277976) (lf 1144050656337707128) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202833862815) (lf 114358739402766) (lf 140202833862815) (lf 140202833862815)) (lf 3522841)) (node (node (lf 123708011454623) (lf 95667980976156) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325103) (lf 891811142040076302) (lf 12819325103) (lf 12819325103)) (node (lf 15504023721) (lf 122056126218266) (lf 15504023721) (lf 15504023721)) (lf 3162443)))) (node (node (node (node (lf 155655) (lf 3539287) (lf 155655) (lf 155655)) (node (lf 55528894308389) (lf 138549069316126) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115288670369) (lf 891811142845382682) (lf 106115288670369) (lf 106115288670369)) (node (lf 200119438647396) (lf 7674737335355692335136) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 147336437276676) (lf 13087703092) (lf 147336437276676) (lf 147336437276676)) (node (lf 1062946280693858444) (lf 16643981384) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436465223) (lf 16577511494) (lf 5436465223) (lf 5436465223)) (node (lf 9298276040562678857908) (lf 13154385988) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 5838725143) (lf 1135014319756378152) (lf 5838725143) (lf 5838725143)) (node (lf 103916265447589) (lf 9372080982320913285148) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711868629) (lf 7674728317161321299980) (lf 16711868629) (lf 16711868629)) (lf 14167680482238421467232)) (node (node (lf 6936696433977169445004) (lf 1117009268907638868) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723839311925) (lf 1144037459110920264) (lf 68723839311925) (lf 68723839311925)) (node (lf 123709957996704) (lf 96766955749396) (lf 123709957996704) (lf 123709957996704)) (lf 3408169))) (node (node (node (lf 1204363) (lf 3457383) (lf 1204363) (lf 1204363)) (node (lf 6641602578041397330052) (lf 11678351406) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1613893) (lf 10738393120) (lf 1613893) (lf 1613893)) (node (lf 201219084435534) (lf 103365099356196) (lf 201219084435534) (lf 201219084435534))) (node (node (lf 96217938911367) (lf 17046683715) (lf 96217938911367) (lf 96217938911367)) (node (lf 3154436111) (lf 139653010145376) (lf 3154436111) (lf 3154436111)) (node (lf 1712209) (lf 135803645722704) (lf 1712209) (lf 1712209)) (node (lf 2056315) (lf 999913475076243536) (lf 2056315) (lf 2056315))) (node (node (lf 10330428900450345598996) (lf 878307492130979886) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564851) (lf 95669054930990) (lf 1564851) (lf 1564851)) (node (lf 8255168603) (lf 1062926486464200716) (lf 8255168603) (lf 8255168603)) (lf 3211529)) (node (node (lf 105014166282395) (lf 1135032463510175844) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557138589) (lf 98415686901772) (lf 106115557138589) (lf 106115557138589)) (node (lf 13134604253569890156580) (lf 129752305074196) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3473717))) (node (node (node (lf 10000375941) (lf 3473779) (lf 10000375941) (lf 10000375941)) (node (lf 15503581351) (lf 11677532206) (lf 15503581351) (lf 15503581351)) (node (lf 963883583311200390) (lf 999897534573559844) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2007267) (lf 8707863092075386617892) (lf 2007267) (lf 2007267))) (node (node (lf 7748434236364146507923) (lf 878297595318222876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 167130062790696) (lf 8264852999531353325596) (lf 167130062790696) (lf 167130062790696)) (node (lf 6107619411) (lf 7674485122781442850828) (lf 6107619411) (lf 6107619411)) (lf 9372081034554964132026)) (node (node (lf 10404369013426501156891) (lf 878307492936286266) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8120639529) (lf 1135012670757371968) (lf 8120639529) (lf 8120639529)) (node (lf 53332690001951) (lf 8191147080333092323342) (lf 53332690001951) (lf 53332690001951)) (lf 3326223)) (node (node (lf 1318945) (lf 98966247473176) (lf 1318945) (lf 1318945)) (node (lf 4362592303) (lf 12013633548) (lf 4362592303) (lf 4362592303)) (node (lf 130307497435301) (lf 107762474844186) (lf 130307497435301) (lf 130307497435301)) (lf 3375425))) (node (node (node (lf 13355901063) (lf 3359103) (lf 13355901063) (lf 13355901063)) (node (lf 828759099802173604) (lf 117660227125306) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1695939) (lf 12617441340) (lf 1695939) (lf 1695939)) (node (lf 8389566565) (lf 108864268189756) (lf 8389566565) (lf 8389566565))) (node (node (lf 117110136283283) (lf 954870333990141982) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466419) (lf 9371810766343270563868) (lf 1466419) (lf 1466419)) (node (lf 14295802005) (lf 6936696424625011425292) (lf 14295802005) (lf 14295802005)) (lf 115457138711704186634616894)) (node (node (lf 33537051025429) (lf 1116999922857476160) (lf 33537051025429) (lf 33537051025429)) (node (lf 8254890043) (lf 131953072865326) (lf 8254890043) (lf 8254890043)) (node (lf 9371954918371161194654) (lf 129751902421006) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3277083)) (node (node (lf 864779649745649816) (lf 10469572636) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 17114325167) (lf 9530433550) (lf 17114325167) (lf 17114325167)) (node (lf 16712081637) (lf 7231862355198526914592) (lf 16712081637) (lf 16712081637)) (lf 3293515)))) (node (node (node (node (lf 548883) (lf 3318163) (lf 548883) (lf 548883)) (node (lf 10773348927598900822020) (lf 98967321215016) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 869299194305052832) (lf 999897533902471194) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 139104396091621) (lf 114359947362336) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 95118293049477) (lf 1597512) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719399) (lf 16107864148) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 13959299123) (lf 6375989319) (lf 6375989319)) (node (lf 974935) (lf 8191291226307494019142) (lf 974935) (lf 974935))) (node (node (lf 10671546515) (lf 102266124656698) (lf 10671546515) (lf 10671546515)) (node (lf 134702859460757) (lf 1144001175227007006) (lf 134702859460757) (lf 134702859460757)) (node (lf 16711868569) (lf 882782501369053196) (lf 16711868569) (lf 16711868569)) (lf 3195139)) (node (node (lf 846763051944411276) (lf 1026938375871692886) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11658900736126696767516) (lf 1135039061720793172) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 8634112179769926238370) (lf 7674728321559367811092) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162411))) (node (node (node (lf 7158066364012550996100) (lf 3260781) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 1409096) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940565910645915652) (lf 1062937480976498720) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1648386739695894574) (lf 8191237164420267802660) (lf 1648386739695894574) (lf 1648386739695894574))) (node (node (lf 927837190347636870) (lf 107213927677976) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 855780697969049742) (lf 16913399932) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 184724396580942) (lf 15838666860) (lf 184724396580942) (lf 184724396580942)) (node (lf 8523833435) (lf 15838740588) (lf 8523833435) (lf 8523833435))) (node (node (lf 101715631349909) (lf 1135014320159031342) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564823) (lf 98967589814324) (lf 1564823) (lf 1564823)) (node (lf 12765696389844703002650) (lf 8707556835206096961550) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3326217)) (node (node (lf 105014166282383) (lf 1135033563021803622) (lf 105014166282383) (lf 105014166282383)) (node (lf 139101174472861) (lf 806229005090111500) (lf 139101174472861) (lf 139101174472861)) (node (lf 15369789605) (lf 7674566195271317061658) (lf 15369789605) (lf 15369789605)) (lf 3473719))) (node (node (node (lf 13221666949) (lf 3375481) (lf 13221666949) (lf 13221666949)) (node (lf 3288670247) (lf 16107552814) (lf 3288670247) (lf 3288670247)) (node (lf 44535120453701) (lf 1112496871911751728) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023651) (lf 7674728336952530599984) (lf 2023651) (lf 2023651))) (node (node (lf 29139004497941) (lf 954870333855924252) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751783081) (lf 1080956280014962716) (lf 106114751783081) (lf 106114751783081)) (node (lf 14295916691) (lf 6051198665889813790732) (lf 14295916691) (lf 14295916691)) (lf 14020102025499227619388)) (node (node (lf 102815008792731) (lf 1008913531397734458) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416622745) (lf 136350985551944) (lf 12416622745) (lf 12416622745)) (node (lf 69825364451359) (lf 7674728318260832927758) (lf 69825364451359) (lf 69825364451359)) (lf 3195157)) (node (node (lf 53328528793625) (lf 123155503644696) (lf 53328528793625) (lf 53328528793625)) (node (lf 4228341791) (lf 999897532962947084) (lf 4228341791) (lf 4228341791)) (node (lf 6913024071) (lf 108861986488346) (lf 6913024071) (lf 6913024071)) (lf 3195205))) (node (node (node (lf 4899282951) (lf 3211649) (lf 4899282951) (lf 4899282951)) (node (lf 103915728511141) (lf 138550948364346) (lf 103915728511141) (lf 103915728511141)) (node (lf 1794243) (lf 936856486645727300) (lf 1794243) (lf 1794243)) (node (lf 7852564533) (lf 114361826410556) (lf 7852564533) (lf 7852564533))) (node (node (lf 117110136316053) (lf 107213927809064) (lf 117110136316053) (lf 117110136316053)) (node (lf 417811) (lf 9150539909450900865052) (lf 417811) (lf 417811)) (node (lf 52232641470535) (lf 87970325725196) (lf 52232641470535) (lf 52232641470535)) (lf 1148555360443547838)) (node (node (lf 33537319477261) (lf 117660831105096) (lf 33537319477261) (lf 33537319477261)) (node (lf 138001394393243) (lf 1080969475765305396) (lf 138001394393243) (lf 138001394393243)) (node (lf 1843297) (lf 7305604288900155785236) (lf 1843297) (lf 1843297)) (lf 3440927)) (node (node (lf 1008911880453079192) (lf 16107405340) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 70922862583857) (lf 98415821193230) (lf 70922862583857) (lf 70922862583857)) (node (lf 136355549855972) (lf 738678308409212960) (lf 136355549855972) (lf 136355549855972)) (lf 3244369)))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 1138821) (lf 1138821)) (node (lf 125906229436579) (lf 116559507521576) (lf 125906229436579) (lf 125906229436579)) (node (lf 565315) (lf 882803943993278496) (lf 565315) (lf 565315)) (node (lf 9298240007368016167116) (lf 122056528871456) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 918828891447050372) (lf 15033983072) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3288719399) (lf 16107880534) (lf 3288719399) (lf 3288719399)) (node (lf 6375989263) (lf 999913478498795600) (lf 6375989263) (lf 6375989263)) (node (lf 2023639) (lf 129755660517446) (lf 2023639) (lf 2023639))) (node (node (lf 14429642887) (lf 116561320181844) (lf 14429642887) (lf 14429642887)) (node (lf 9002839869819446395028) (lf 1008900885806055464) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711950489) (lf 891789700623810572) (lf 16711950489) (lf 16711950489)) (lf 3293443)) (node (node (lf 52229017165851) (lf 1026943873429831776) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557187741) (lf 1135039062526099552) (lf 106115557187741) (lf 106115557187741)) (node (lf 55531981545509) (lf 8191246162823429537812) (lf 55531981545509) (lf 55531981545509)) (lf 3309867))) (node (node (node (lf 303109) (lf 3211631) (lf 303109) (lf 303109)) (node (lf 6912548903) (lf 15302230116) (lf 6912548903) (lf 6912548903)) (node (lf 1026937276495052932) (lf 1112496871106445348) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132507057660081) (lf 8707755005684329529380) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1543675923) (lf 1008889885857701912) (lf 1543675923) (lf 1543675923)) (node (lf 855780697969049742) (lf 139654889193596) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 123159329751244) (lf 1048695) (lf 123159329751244) (lf 123159329751244)) (lf 16980599019)) (node (node (lf 828750302635278484) (lf 954870335466537012) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9076653869361316282518) (lf 864793394579767354) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14698569883) (lf 6936714440123032567822) (lf 14698569883) (lf 14698569883)) (lf 3260685)) (node (node (lf 105014032031887) (lf 139654084452478) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100905906333) (lf 806241099718197260) (lf 139100905906333) (lf 139100905906333)) (node (lf 16443613413) (lf 90170288537626) (lf 16443613413) (lf 16443613413)) (lf 3440955))) (node (node (node (lf 122887) (lf 3473785) (lf 122887) (lf 122887)) (node (lf 10920724719606218145828) (lf 105565196386356) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 745551) (lf 11812134960) (lf 745551) (lf 745551)) (node (lf 1859795) (lf 114361021104176) (lf 1859795) (lf 1859795))) (node (node (lf 83417800140907063963435012) (lf 131954482839580) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132504104607917) (lf 7084333436405832597532) (lf 132504104607917) (lf 132504104607917)) (node (lf 46734814781461) (lf 8191020978444014092300) (lf 46734814781461) (lf 46734814781461)) (lf 1139548161054703804)) (node (node (lf 8043618172539944263818) (lf 1144021520219095098) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16711688377) (lf 1144030865128407124) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424664121374) (lf 882783600880680974) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3326229)) (node (node (lf 10625756967207516225564) (lf 139648178307096) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953575611) (lf 806234502782550030) (lf 12953575611) (lf 12953575611)) (node (lf 15503777959) (lf 114359544709146) (lf 15503777959) (lf 15503777959)) (lf 3162439))) (node (node (node (lf 1188989886728814596) (lf 13087522846) (lf 1188989886728814596) (lf 1188989886728814596)) (node (lf 130304812916909) (lf 16107700288) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027432133) (lf 16577495108) (lf 14027432133) (lf 14027432133)) (node (lf 16712114389) (lf 108864805060676) (lf 16712114389) (lf 16712114389))) (node (node (lf 7822230220957885309074) (lf 107213658587176) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466515) (lf 9150593952646429409308) (lf 1466515) (lf 1466515)) (node (lf 12618104422856248573974) (lf 7674584201973245181964) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 70927023841345)) (node (node (lf 103914654638235) (lf 16107724872) (lf 103914654638235) (lf 103914654638235)) (node (lf 1126003273486450842) (lf 9150593972437638709312) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 70925010214945) (lf 7305631310497920057364) (lf 70925010214945) (lf 70925010214945)) (lf 3326241)) (node (node (lf 319523) (lf 92369580261406) (lf 319523) (lf 319523)) (node (lf 70922862534689) (lf 882803943187972116) (lf 70922862534689) (lf 70922862534689)) (node (lf 136355549855912) (lf 7305757417884556427296) (lf 136355549855912) (lf 136355549855912)) (lf 3375445))))) (node (node (node (node (node (lf 155653) (lf 3408215) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 117658348077086) (lf 1351717) (lf 1351717)) (node (lf 106115557171377) (lf 12013699092) (lf 106115557171377) (lf 106115557171377)) (node (lf 1941613) (lf 8191237162221244547104) (lf 1941613) (lf 1941613))) (node (node (lf 1171595) (lf 11677491246) (lf 1171595) (lf 1171595)) (node (lf 130304812884109) (lf 15033172040) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906480269) (lf 13288128563) (lf 15906480269) (lf 15906480269)) (node (lf 16443547861) (lf 936856483223175236) (lf 16443547861) (lf 16443547861))) (node (node (lf 2080579607) (lf 1035935127954047016) (lf 2080579607) (lf 2080579607)) (node (lf 93091568025198314593337380) (lf 1135039057962696732) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430036119) (lf 7231970430594467725324) (lf 14430036119) (lf 14430036119)) (lf 70926889590849)) (node (node (lf 103914654638229) (lf 1008922877850550356) (lf 103914654638229) (lf 103914654638229)) (node (lf 33539064504349) (lf 1144046259633373248) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101321377) (lf 8191093040436098662420) (lf 15101321377) (lf 15101321377)) (lf 3309861))) (node (node (node (lf 1204359) (lf 3506533) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 136350717116456) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 1112503467907874848) (lf 1630403) (lf 1630403)) (node (lf 9298240007367613317292) (lf 8191147092427720228900) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1216014783430647814) (lf 1966275) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 4228243471) (lf 16107962464) (lf 4228243471) (lf 4228243471)) (node (lf 14966972615) (lf 114357799878707) (lf 14966972615) (lf 14966972615)) (node (lf 1693423836756623416) (lf 129756331606096) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 2214797333) (lf 136352529481848) (lf 2214797333) (lf 2214797333)) (node (lf 1515687) (lf 1117024660258488360) (lf 1515687) (lf 1515687)) (node (lf 136354475966616) (lf 129751768203276) (lf 136354475966616) (lf 136354475966616)) (lf 3547567)) (node (node (lf 86441664369572614550798358) (lf 1144037463741677664) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139100906021037) (lf 1135043461646352504) (lf 139100906021037) (lf 139100906021037)) (node (lf 13134604257418382426180) (lf 8707800032884510294036) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3309873))) (node (node (node (lf 2483200005) (lf 3359091) (lf 2483200005) (lf 2483200005)) (node (lf 11745419427) (lf 98967723868206) (lf 11745419427) (lf 11745419427)) (node (lf 98531217785703672605851654) (lf 11006271524) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 111830139851395718072385586) (lf 122056797306916) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403094675) (lf 1144021517937393688) (lf 10403094675) (lf 10403094675)) (node (lf 1369129474381430824) (lf 9371954879332323426328) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 5839167571) (lf 5903597691702104670220) (lf 5839167571) (lf 5839167571)) (lf 17114816699)) (node (node (lf 50031738707987) (lf 1116999922052169780) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362543145) (lf 105564659580992) (lf 4362543145) (lf 4362543145)) (node (lf 69825498701915) (lf 7231916388498450808846) (lf 69825498701915) (lf 69825498701915)) (lf 3244303)) (node (node (lf 8191210140627843104918) (lf 92369177608216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9298010295745849426076) (lf 936847138179645452) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15369543845) (lf 7305757414586021543962) (lf 15369543845) (lf 15369543845)) (lf 3309885))) (node (node (node (lf 10134610055) (lf 3391869) (lf 10134610055) (lf 10134610055)) (node (lf 11879653541) (lf 138550545711156) (lf 11879653541) (lf 11879653541)) (node (lf 1794253) (lf 891816092325429308) (lf 1794253) (lf 1794253)) (node (lf 8121131109) (lf 7305793462074738245692) (lf 8121131109) (lf 8121131109))) (node (node (lf 99516071190675) (lf 107213927727134) (lf 99516071190675) (lf 99516071190675)) (node (lf 1080969475564880044) (lf 9371783744745506291740) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14295916741) (lf 7674539165976971395084) (lf 14295916741) (lf 14295916741)) (lf 2089087)) (node (node (lf 18143888236557) (lf 1026927930309902400) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 1144052855360962684) (lf 1531963) (lf 1531963)) (node (lf 140202699579551) (lf 8191291195521168441358) (lf 140202699579551) (lf 140202699579551)) (lf 3162395)) (node (node (lf 106113677893785) (lf 98966515908636) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819325087) (lf 936847138313863182) (lf 12819325087) (lf 12819325087)) (node (lf 16712081639) (lf 129752707727386) (lf 16712081639) (lf 16712081639)) (lf 3195211)))) (node (node (node (node (lf 286727) (lf 3490139) (lf 286727) (lf 286727)) (node (lf 10773132748219717271556) (lf 139648580960286) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7121298999747529801888) (lf 936833392875012122) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 200119438647396) (lf 108862389141536) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 17985282052) (lf 13087752250) (lf 17985282052) (lf 17985282052)) (node (lf 1062952877965025420) (lf 16912449608) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6376005711) (lf 999907980940656710) (lf 6376005711) (lf 6376005711)) (node (lf 991351) (lf 999906878006476868) (lf 991351) (lf 991351))) (node (node (lf 10268893331) (lf 1144021519011135528) (lf 10268893331) (lf 10268893331)) (node (lf 103916265447573) (lf 1080956280149180446) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150809) (lf 107761535320076) (lf 14430150809) (lf 14430150809)) (lf 14167680482238421270592)) (node (node (lf 720662262378037388) (lf 1135023667417153620) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 68723839311901) (lf 131956696973384) (lf 68723839311901) (lf 68723839311901)) (node (lf 6913040483) (lf 7231970434992514236436) (lf 6913040483) (lf 6913040483)) (lf 3457321))) (node (node (node (lf 1335443) (lf 3178861) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855906) (lf 12081004596) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 55531042054213) (lf 16577200160) (lf 55531042054213) (lf 55531042054213)) (node (lf 201219084435502) (lf 7305793448880598712356) (lf 201219084435502) (lf 201219084435502))) (node (node (lf 113811198828687) (lf 17047249022) (lf 113811198828687) (lf 113811198828687)) (node (lf 4228243471) (lf 16107995236) (lf 4228243471) (lf 4228243471)) (node (lf 1513262256791076936) (lf 14899634270) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8523849851) (lf 1062963869859545168) (lf 8523849851) (lf 8523849851))) (node (node (lf 88520954929301) (lf 107214061240366) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466535) (lf 131953073684526) (lf 1466535) (lf 1466535)) (node (lf 6376087579) (lf 81373390077966) (lf 6376087579) (lf 6376087579)) (lf 3227913)) (node (node (lf 122606352326811) (lf 1144039662764933220) (lf 122606352326811) (lf 122606352326811)) (node (lf 139101174472885) (lf 108863664611398) (lf 139101174472885) (lf 139101174472885)) (node (lf 13134604257418382180388) (lf 9933160468) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3522869))) (node (node (node (lf 11074117765) (lf 3506547) (lf 11074117765) (lf 11074117765)) (node (lf 8486285992611741450374) (lf 123156980039726) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035941177349128326) (lf 98417297588260) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2007251) (lf 7231970450385677025328) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 878300893853155356) (lf 1220629) (lf 1220629)) (node (lf 97318524526761) (lf 8412426952121298173980) (lf 97318524526761) (lf 97318524526761)) (node (lf 6107586579) (lf 78074720927756) (lf 6107586579) (lf 6107586579)) (lf 2072701)) (node (node (lf 10404369013426366930962) (lf 107214866546746) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8120639513) (lf 1144019870012129344) (lf 8120639513) (lf 8120639513)) (node (lf 69825498701855) (lf 7231970431693979353102) (lf 69825498701855) (lf 69825498701855)) (lf 3391763)) (node (node (lf 18144022470681) (lf 105563317338136) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362592287) (lf 9396215820) (lf 4362592287) (lf 4362592287)) (node (lf 134705543946405) (lf 8707745992987516633114) (lf 134705543946405) (lf 134705543946405)) (lf 3440961))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (node (lf 19998818338) (lf 123157785346106) (lf 19998818338) (lf 19998818338)) (node (lf 1794255) (lf 16577429564) (lf 1794255) (lf 1794255)) (node (lf 8389566549) (lf 8191246184813662093372) (lf 8389566549) (lf 8389566549))) (node (node (lf 99516339658901) (lf 1026927928028200990) (lf 99516339658901) (lf 99516339658901)) (node (lf 434227) (lf 1008892084880998428) (lf 434227) (lf 434227)) (node (lf 16443416725) (lf 7231844329804901122060) (lf 16443416725) (lf 16443416725)) (lf 140204578693311)) (node (node (lf 33537051025421) (lf 1135014321366990912) (lf 33537051025421) (lf 33537051025421)) (node (lf 8254873627) (lf 1080987067548958766) (lf 8254873627) (lf 8254873627)) (node (lf 9371954918371161129118) (lf 9530507278) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3293467)) (node (node (lf 1008894837821505688) (lf 116558702215196) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 17114325151) (lf 16577052686) (lf 17114325151) (lf 17114325151)) (node (lf 16175112361) (lf 7674584212968361459744) (lf 16175112361) (lf 16175112361)) (lf 3342667)))) (node (node (node (node (lf 548899) (lf 3342687) (lf 548899) (lf 548899)) (node (lf 10773348927599102173188) (lf 102265856147496) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 869299194036617376) (lf 1112511164086730778) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 139104396091565) (lf 8191291205416773091360) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112711552966797) (lf 14228676692) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228259887) (lf 138552693194836) (lf 4228259887) (lf 4228259887)) (node (lf 647239) (lf 13960110160) (lf 647239) (lf 647239)) (node (lf 2040055) (lf 8707800060372300988486) (lf 2040055) (lf 2040055))) (node (node (lf 14429642899) (lf 107214867365946) (lf 14429642899) (lf 14429642899)) (node (lf 6936804533563976614036) (lf 1144046257351671838) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711950549) (lf 108861046964236) (lf 16711950549) (lf 16711950549)) (lf 3227907)) (node (node (lf 846764701413179532) (lf 131955758227542) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 11658900736126696718364) (lf 1144046260975550548) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1876069) (lf 107762072190996) (lf 1876069) (lf 1876069)) (lf 3195179))) (node (node (node (lf 1089541) (lf 3309933) (lf 1089541) (lf 1089541)) (node (lf 8412526040113757855876) (lf 14228488276) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1026937276964839618) (lf 1112518861070893088) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1648386739695894574) (lf 7674737337554715590692) (lf 1648386739695894574) (lf 1648386739695894574))) (node (node (lf 927837191354310794) (lf 878300893584719896) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 104465417232550) (lf 17047617662) (lf 104465417232550) (lf 104465417232550)) (node (lf 184724396580936) (lf 16577822828) (lf 184724396580936) (lf 184724396580936)) (lf 8523833403)) (node (node (lf 10805780629) (lf 1144021519413788718) (lf 10805780629) (lf 10805780629)) (node (lf 2023615) (lf 1008905284121002036) (lf 2023615) (lf 2023615)) (node (lf 14967070931) (lf 7231844330904412749838) (lf 14967070931) (lf 14967070931)) (lf 3178765)) (node (node (lf 122606352326799) (lf 1144040762276560998) (lf 122606352326799) (lf 122606352326799)) (node (lf 103915996946589) (lf 1112473779751305228) (lf 103915996946589) (lf 103915996946589)) (node (lf 130307497681093) (lf 87971265249306) (lf 130307497681093) (lf 130307497681093)) (lf 3506487))) (node (node (node (lf 13221798021) (lf 3408249) (lf 13221798021) (lf 13221798021)) (node (lf 3288670245) (lf 136351119769646) (lf 3288670245) (lf 3288670245)) (node (lf 4899528773) (lf 891811144321777712) (lf 4899528773) (lf 4899528773)) (node (lf 2056419) (lf 107763951239216) (lf 2056419) (lf 2056419))) (node (node (lf 46731190542357) (lf 963877533110681628) (lf 46731190542357) (lf 46731190542357)) (node (lf 132503030849705) (lf 810742501396086812) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430134419) (lf 7231790286609372577804) (lf 14430134419) (lf 14430134419)) (lf 139105067180221)) (node (node (lf 120407194837147) (lf 1026927929907249210) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622837) (lf 139649520484424) (lf 16711622837) (lf 16711622837)) (node (lf 69825364418591) (lf 107761669537806) (lf 69825364418591) (lf 69825364418591)) (lf 3227925)) (node (node (lf 53328528777241) (lf 16107372568) (lf 53328528777241) (lf 53328528777241)) (node (lf 8523341883) (lf 1062947927746248716) (lf 8523341883) (lf 8523341883)) (node (lf 6912794663) (lf 8191246166121964421146) (lf 6912794663) (lf 6912794663)) (lf 3227973))) (node (node (node (lf 4899282969) (lf 3309953) (lf 4899282969) (lf 4899282969)) (node (lf 97318390243469) (lf 12885491776) (lf 97318390243469) (lf 97318390243469)) (node (lf 1925315) (lf 1112503470323793988) (lf 1925315) (lf 1925315)) (node (lf 7852433461) (lf 122058407919676) (lf 7852433461) (lf 7852433461))) (node (node (lf 117110136348821) (lf 878297596123529256) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482931) (lf 8265105201110486532124) (lf 1482931) (lf 1482931)) (node (lf 52232641372183) (lf 720652914783420428) (lf 52232641372183) (lf 52232641372183)) (lf 140204243140798)) (node (node (lf 33537050976269) (lf 123158389325896) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001528610971) (lf 1080969476167958586) (lf 138001528610971) (lf 138001528610971)) (node (lf 70925010329681) (lf 7674539170375017906196) (lf 70925010329681) (lf 70925010329681)) (lf 3490079)) (node (node (lf 1008911880453062808) (lf 136349911810076) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 35738221944865) (lf 806229005626982420) (lf 35738221944865) (lf 35738221944865)) (node (lf 1117024664420122792) (lf 7231916398394055458848) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3260753)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 117659019165736) (lf 99517413531813) (lf 99517413531813)) (node (lf 581699) (lf 891811143248035872) (lf 581699) (lf 581699)) (node (lf 9298240007368016167084) (lf 129753110380576) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 918828892453707914) (lf 15301959780) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4228259887) (lf 136353804124246) (lf 4228259887) (lf 4228259887)) (node (lf 647183) (lf 1112511167710609488) (lf 647183) (lf 647183)) (node (lf 2039929) (lf 13288603718) (lf 2039929) (lf 2039929))) (node (node (lf 7895918115861830975622) (lf 123158389948512) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857884217955877012) (lf 1080962877890134056) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136354475983060) (lf 114358605185036) (lf 136354475983060) (lf 136354475983060)) (lf 3318163)) (node (node (lf 52229017165847) (lf 1035951072684589152) (lf 52229017165847) (lf 52229017165847)) (node (lf 139101174472891) (lf 1144046261780856928) (lf 139101174472891) (lf 139101174472891)) (node (lf 64328745918533) (lf 8707754996888236507156) (lf 64328745918533) (lf 64328745918533)) (lf 3326251))) (node (node (node (lf 565253) (lf 3285391) (lf 565253) (lf 565253)) (node (lf 6912598055) (lf 1966252) (lf 6912598055) (lf 6912598055)) (node (lf 8412670172895966150788) (lf 891811143516471332) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16174948529) (lf 114360215797796) (lf 16174948529) (lf 16174948529))) (node (node (lf 1812111379) (lf 1008913529116033048) (lf 1812111379) (lf 1812111379)) (node (lf 104465350049934) (lf 774704908015468568) (lf 104465350049934) (lf 104465350049934)) (node (lf 131955422773452) (lf 2023552) (lf 131955422773452) (lf 131955422773452)) (lf 16980599003)) (node (node (lf 17044376608787) (lf 963877534721294388) (lf 17044376608787) (lf 17044376608787)) (node (lf 4362543157) (lf 102266124697658) (lf 4362543157) (lf 4362543157)) (node (lf 16846119067) (lf 7231862345302922264590) (lf 16846119067) (lf 16846119067)) (lf 3293453)) (node (node (lf 122606218076303) (lf 1135043458626453624) (lf 122606218076303) (lf 122606218076303)) (node (lf 7084401006900703232156) (lf 846775145632071692) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15906676933) (lf 8707601877799440515098) (lf 15906676933) (lf 15906676933)) (lf 3506491))) (node (node (node (lf 319495) (lf 3539321) (lf 319495) (lf 319495)) (node (lf 97318121824421) (lf 12080185396) (lf 97318121824421) (lf 97318121824421)) (node (lf 745539) (lf 16577331248) (lf 745539) (lf 745539)) (node (lf 1859763) (lf 8191291214212866113584) (lf 1859763) (lf 1859763))) (node (node (lf 83418980732527781374738436) (lf 1116999920441557020) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132504104607913) (lf 1080959578549895196) (lf 132504104607913) (lf 132504104607913)) (node (lf 64327135043605) (lf 8707529812508821061644) (lf 64327135043605) (lf 64327135043605)) (lf 139105000128700)) (node (node (lf 8043618171440365453450) (lf 107215269199936) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416524441) (lf 1026943871886327904) (lf 12416524441) (lf 12416524441)) (node (lf 105785658228184424395685918) (lf 108861181181966) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3375385)) (node (node (lf 10625756967207516209176) (lf 86871887822876) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953575599) (lf 806241099852414990) (lf 12953575599) (lf 12953575599)) (node (lf 1108012517094375590) (lf 8191291202118238208026) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3211591))) (node (node (node (lf 9740205152083657146372) (lf 13087604776) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 130304007577741) (lf 136352327729216) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906513101) (lf 107764153057348) (lf 15906513101) (lf 15906513101)) (node (lf 16712114357) (lf 891820486949388356) (lf 16712114357) (lf 16712114357))) (node (node (lf 7822230218758660702340) (lf 954870334661230632) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1482805) (lf 9298167905236374257692) (lf 1482805) (lf 1482805)) (node (lf 14967038163) (lf 90169349013516) (lf 14967038163) (lf 14967038163)) (lf 70927023808609)) (node (node (lf 86322065875085) (lf 136352529055816) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126004372998078618) (lf 9298167925027583557696) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1585320401457250336) (lf 87970862596116) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3178789)) (node (node (lf 811043) (lf 11544018974) (lf 811043) (lf 811043)) (node (lf 70922862469153) (lf 891811142442729492) (lf 70922862469153) (lf 70922862469153)) (node (lf 136355549839528) (lf 103364830920736) (lf 136355549839528) (lf 136355549839528)) (lf 3391829))))) (node (node (node (node (node (lf 286725) (lf 3424599) (lf 286725) (lf 286725)) (node (lf 29139809902627) (lf 123155906297886) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115557171361) (lf 1062930883168067604) (lf 106115557171361) (lf 106115557171361)) (node (lf 24428519524) (lf 8707745996286051516448) (lf 24428519524) (lf 24428519524))) (node (node (lf 1269899) (lf 13087653934) (lf 1269899) (lf 1269899)) (node (lf 846773498580074636) (lf 15301640264) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1062963875027648652) (lf 13289021510) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16443547829) (lf 122058944790596) (lf 16443547829) (lf 16443547829))) (node (node (lf 5838675991) (lf 131954482937896) (lf 5838675991) (lf 5838675991)) (node (lf 93091568025198314593337364) (lf 9298275991627431346204) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 7305757406889440149516) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70926889394241)) (node (node (lf 103914654638221) (lf 1035944475614822484) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570860085) (lf 131955757334600) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025113761) (lf 738671711339446292) (lf 123710025113761) (lf 123710025113761)) (lf 3326245))) (node (node (node (lf 1335431) (lf 3408231) (lf 1335431) (lf 1335431)) (node (lf 125905692565637) (lf 138549740404776) (lf 125905692565637) (lf 125905692565637)) (node (lf 1728707) (lf 10737836064) (lf 1728707) (lf 1728707)) (node (lf 8523669583) (lf 8707655926492527198244) (lf 8523669583) (lf 8523669583))) (node (node (lf 1216014783430770703) (lf 16644595832) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 516143) (lf 136354475212896) (lf 516143) (lf 516143)) (node (lf 13893165199) (lf 114361222824016) (lf 13893165199) (lf 13893165199)) (node (lf 2040053) (lf 13959692368) (lf 2040053) (lf 2040053))) (node (node (lf 3825410069) (lf 139651064365182) (lf 3825410069) (lf 3825410069)) (node (lf 1515671) (lf 1135039058768003112) (lf 1515671) (lf 1515671)) (node (lf 1794139) (lf 9396289548) (lf 1794139) (lf 1794139)) (lf 3383707)) (node (node (lf 88521357615255) (lf 1035953271707844708) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100906021021) (lf 1144050660901109880) (lf 139100906021021) (lf 139100906021021)) (node (lf 13134604257418382426148) (lf 936830094944108564) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3375413))) (node (node (node (lf 4630683653) (lf 3391859) (lf 4630683653) (lf 4630683653)) (node (lf 15503515811) (lf 102266258800686) (lf 15503515811) (lf 15503515811)) (node (lf 127008023044231) (lf 12013830180) (lf 127008023044231) (lf 127008023044231)) (node (lf 2023669) (lf 129753378816036) (lf 2023669) (lf 2023669))) (node (node (lf 10403111059) (lf 878288799225069596) (lf 10403111059) (lf 10403111059)) (node (lf 167129056133160) (lf 1144046256949018648) (lf 167129056133160) (lf 167129056133160)) (node (lf 6107603027) (lf 6051171644292049518604) (lf 6107603027) (lf 6107603027)) (lf 16846250171)) (node (node (lf 10404224882845128286226) (lf 1135014320561684532) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8120705081) (lf 1008911881190768704) (lf 8120705081) (lf 8120705081)) (node (lf 53332690034719) (lf 7674638246268285353998) (lf 53332690034719) (lf 53332690034719)) (lf 3260687)) (node (node (lf 8191210140627843072142) (lf 11543969816) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9298023808193998979228) (lf 1112503466565697548) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 134706081079493) (lf 103364428267546) (lf 134706081079493) (lf 134706081079493)) (lf 3326269))) (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (node (lf 12416524453) (lf 139650057355316) (lf 12416524453) (lf 12416524453)) (node (lf 1925325) (lf 12616958003) (lf 1925325) (lf 1925325)) (node (lf 8121131093) (lf 107764756545596) (lf 8121131093) (lf 8121131093))) (node (node (lf 99516339626131) (lf 878300893987373086) (lf 99516339626131) (lf 99516339626131)) (node (lf 1080969475564880040) (lf 8265006121918684200988) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14295916693) (lf 84671790792716) (lf 14295916693) (lf 14295916693)) (lf 8658083935)) (node (node (lf 33537319477275) (lf 1035935129564659776) (lf 33537319477275) (lf 33537319477275)) (node (lf 4228358203) (lf 1080969475362652206) (lf 4228358203) (lf 4228358203)) (node (lf 9371954918371161194702) (lf 936826796409225230) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3195163)) (node (node (lf 123708011454621) (lf 102265050841116) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114325179) (lf 9529876494) (lf 17114325179) (lf 17114325179)) (node (lf 16175128745) (lf 10335813658) (lf 16175128745) (lf 16175128745)) (lf 3244363)))) (node (node (node (node (lf 548871) (lf 3162463) (lf 548871) (lf 548871)) (node (lf 10773348927599102173218) (lf 11544100904) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 869299194305118384) (lf 12013748250) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 139104396091627) (lf 8707755003485306273824) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 17985404941) (lf 12885450816) (lf 17985404941) (lf 17985404941)) (node (lf 1062952877763625100) (lf 17046683720) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 663631) (lf 1062958375723958342) (lf 663631) (lf 663631)) (node (lf 1040503) (lf 1062957272789778500) (lf 1040503) (lf 1040503))) (node (node (lf 10671562903) (lf 107214062059566) (lf 10671562903) (lf 10671562903)) (node (lf 101716973625493) (lf 954857689606422558) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711950551) (lf 8191237151226128269324) (lf 16711950551) (lf 16711950551)) (lf 14167680481138641207360)) (node (node (lf 846764701413228692) (lf 1144030866671910996) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 68723570810909) (lf 138554572243016) (lf 68723570810909) (lf 68723570810909)) (node (lf 15504023779) (lf 7305757411287486660628) (lf 15504023779) (lf 15504023779)) (lf 3506473))) (node (node (node (lf 1597587) (lf 3195245) (lf 1597587) (lf 1597587)) (node (lf 8412490009117514285188) (lf 12483657786) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953868501719538221060) (lf 1062937480237834272) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 201217473626158) (lf 7674728330355460833316) (lf 201217473626158) (lf 201217473626158))) (node (node (lf 783713206178758790) (lf 878287699444989976) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 97318524477583) (lf 138553766936676) (lf 97318524477583) (lf 97318524477583)) (node (lf 1513262256791076936) (lf 15838576691) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8389615707) (lf 129757271130206) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268893333) (lf 131954482987054) (lf 10268893333) (lf 10268893333)) (node (lf 1466519) (lf 837768498280611892) (lf 1466519) (lf 1466519)) (node (lf 6107586587) (lf 7231817309306648477710) (lf 6107586587) (lf 6107586587)) (lf 3260681)) (node (node (lf 88521357582479) (lf 131956831969382) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557073053) (lf 806222408020246540) (lf 106115557073053) (lf 106115557073053)) (node (lf 15906676963) (lf 7231844337501482516506) (lf 15906676963) (lf 15906676963)) (lf 3359031))) (node (node (node (lf 13221601413) (lf 3539315) (lf 13221601413) (lf 13221601413)) (node (lf 1384489) (lf 125356003328046) (lf 1384489) (lf 1384489)) (node (lf 1035945575395639430) (lf 846775148047990832) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2007219) (lf 103365904662576) (lf 2007219) (lf 2007219))) (node (node (lf 46730922074131) (lf 85771235688476) (lf 46730922074131) (lf 46730922074131)) (node (lf 106114751783085) (lf 9297870667660967264284) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430150867) (lf 639588121490604044) (lf 14430150867) (lf 14430150867)) (lf 70926889607277)) (node (node (lf 10404369013426501148690) (lf 954870335869190202) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12953526453) (lf 125355869110344) (lf 12953526453) (lf 12953526453)) (node (lf 69825364451415) (lf 7305757407988951777294) (lf 69825364451415) (lf 69825364451415)) (lf 3522835)) (node (node (lf 53328528793629) (lf 10201137176) (lf 53328528793629) (lf 53328528793629)) (node (lf 8523358271) (lf 16577036300) (lf 8523358271) (lf 8523358271)) (node (lf 9003074083391570215076) (lf 882790197950447642) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3547567))) (node (node (node (lf 891803995751956615) (lf 3441023) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 19998916654) (lf 16107651130) (lf 19998916654) (lf 19998916654)) (node (lf 1925327) (lf 891820490371940420) (lf 1925327) (lf 1925327)) (node (lf 8389566517) (lf 8707755018878469062716) (lf 8389566517) (lf 8389566517))) (node (node (lf 117108525703317) (lf 131954482855966) (lf 117108525703317) (lf 117108525703317)) (node (lf 483379) (lf 8265096193911231774748) (lf 483379) (lf 483379)) (node (lf 1098995421161226388) (lf 7305631306099873546252) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 140204511772894)) (node (node (lf 18143888187405) (lf 1144021520621748288) (lf 18143888187405) (lf 18143888187405)) (node (lf 94905178124558541550665754) (lf 9150593962542034059310) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9371954918370892693662) (lf 8707863079980758712334) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3326235)) (node (node (lf 8265006124671624773784) (lf 123155772080156) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 9371810785588751483038) (lf 999897533097164814) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16711983273) (lf 90170691190816) (lf 16711983273) (lf 16711983273)) (lf 3178833)))) (node (node (node (node (lf 9518817198302440767492) (lf 3375457) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 95119098552483) (lf 105564391079976) (lf 95119098552483) (lf 95119098552483)) (node (lf 869298094524989600) (lf 806234503990509600) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 132507057627309) (lf 8707800039481580060704) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 774704907278172292) (lf 14362894422) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3288719375) (lf 139652204838996) (lf 3288719375) (lf 3288719375)) (node (lf 5302181903) (lf 13959618640) (lf 5302181903) (lf 5302181903)) (node (lf 2089207) (lf 936857582734803014) (lf 2089207) (lf 2089207))) (node (node (lf 10671546503) (lf 107215270019136) (lf 10671546503) (lf 10671546503)) (node (lf 9002857885867424759972) (lf 94569274867752) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101239449) (lf 8191246158425383026700) (lf 15101239449) (lf 15101239449)) (lf 3252619)) (node (node (lf 1302559) (lf 1135024766928781398) (lf 1302559) (lf 1302559)) (node (lf 106115557187765) (lf 1144046261109768278) (lf 106115557187765) (lf 106115557187765)) (node (lf 59930162520133) (lf 7674737328758622568468) (lf 59930162520133) (lf 59930162520133)) (lf 3244331))) (node (node (node (lf 106501) (lf 3342701) (lf 106501) (lf 106501)) (node (lf 1368103) (lf 14362706006) (lf 1368103) (lf 1368103)) (node (lf 954875284410613892) (lf 846775147242684452) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16175177937) (lf 108862657576996) (lf 16175177937) (lf 16175177937))) (node (node (lf 7600842271574514024582) (lf 107212584845336) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 96768768655502) (lf 138555109113976) (lf 96768768655502) (lf 96768768655502)) (node (lf 132506252353741) (lf 1048627) (lf 132506252353741) (lf 132506252353741)) (lf 8255135803)) (node (node (lf 12416393365) (lf 878307492533633076) (lf 12416393365) (lf 12416393365)) (node (lf 1368215) (lf 131953476337716) (lf 1368215) (lf 1368215)) (node (lf 16846151899) (lf 7305631307199385174030) (lf 16846151899) (lf 16846151899)) (lf 3195149)) (node (node (lf 122608365609119) (lf 136355549569144) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100905971885) (lf 806232303625043980) (lf 139100905971885) (lf 139100905971885)) (node (lf 130307497681061) (lf 7231862351899992031258) (lf 130307497681061) (lf 130307497681061)) (lf 3522871))) (node (node (node (lf 882795696851353733) (lf 3424633) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 3825541157) (lf 139649654702126) (lf 3825541157) (lf 3825541157)) (node (lf 5436416071) (lf 11811577904) (lf 5436416071) (lf 5436416071)) (node (lf 2056403) (lf 8191237171017337569328) (lf 2056403) (lf 2056403))) (node (node (lf 46732801155093) (lf 1008913529384468508) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607919) (lf 94568469561372) (lf 132504104607919) (lf 132504104607919)) (node (lf 8043744303020015894674) (lf 7305577262904345001996) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 139104664527037)) (node (node (lf 6862900449933387776138) (lf 1035935129162006586) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526441) (lf 963886880033259604) (lf 12953526441) (lf 12953526441)) (node (lf 69825364353055) (lf 8191237152325639897102) (lf 69825364353055) (lf 69825364353055)) (lf 3277077)) (node (node (lf 10625612834976808796184) (lf 136349643374616) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4228243487) (lf 98415686975500) (lf 4228243487) (lf 4228243487)) (node (lf 13208400238163494748198) (lf 8707755000186771390490) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3293509))) (node (node (node (lf 1188972293469028356) (lf 13087473688) (lf 1188972293469028356) (lf 1188972293469028356)) (node (lf 130304007577765) (lf 123158187999296) (lf 130304007577765) (lf 130304007577765)) (node (lf 1925339) (lf 13153894451) (lf 1925339) (lf 1925339)) (node (lf 16980582645) (lf 129754989428796) (lf 16980582645) (lf 16980582645))) (node (node (lf 6641530511650192507012) (lf 878300894658461736) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1532083) (lf 9371909845535072895004) (lf 1532083) (lf 1532083)) (node (lf 12618104422856248672278) (lf 7231862344203410636812) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 70927023841401)) (node (node (lf 88521223397525) (lf 125357412614216) (lf 88521223397525) (lf 88521223397525)) (node (lf 855787295844221082) (lf 1080980471687053376) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332689952801) (lf 84672327663636) (lf 53332689952801) (lf 53332689952801)) (lf 3211553)) (node (node (lf 1335331) (lf 138548935098396) (lf 1335331) (lf 1335331)) (node (lf 70922862567473) (lf 806234503185203220) (lf 70922862567473) (lf 70922862567473)) (node (lf 131956832239784) (lf 7674638256163890004000) (lf 131956832239784) (lf 131956832239784)) (lf 3293521)))) (node (node (node (node (lf 1335429) (lf 3375461) (lf 1335429) (lf 1335429)) (node (lf 95119098552453) (lf 123156577386536) (lf 95119098552453) (lf 95119098552453)) (node (lf 680003) (lf 936836688792412192) (lf 680003) (lf 680003)) (node (lf 8855504637150434525356) (lf 10738466848) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7527046286980775231620) (lf 15302418532) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719375) (lf 138552827412566) (lf 3288719375) (lf 3288719375)) (node (lf 14027448519) (lf 1062963868517138483) (lf 14027448519) (lf 14027448519)) (node (lf 1693423836756623476) (lf 8707863110767084290118) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1253401) (lf 125357413204068) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123072213014) (lf 1080966176425066536) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123159665344664) (lf 8191291194421656813580) (lf 123159665344664) (lf 123159665344664)) (lf 3326211)) (node (node (lf 34636831121423) (lf 131956429316192) (lf 34636831121423) (lf 34636831121423)) (node (lf 103916399665325) (lf 9298276029010826690656) (lf 103916399665325) (lf 103916399665325)) (node (lf 64328745918501) (lf 891794098670321684) (lf 64328745918501) (lf 64328745918501)) (lf 3178801))) (node (node (node (lf 1409392645) (lf 3309935) (lf 1409392645) (lf 1409392645)) (node (lf 11745435815) (lf 16644407416) (lf 11745435815) (lf 11745435815)) (node (lf 1630279) (lf 936838887815667748) (lf 1630279) (lf 1630279)) (node (lf 132506990543024) (lf 8191291207615796346916) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 5570207763) (lf 1026927927625547800) (lf 5570207763) (lf 5570207763)) (node (lf 1450033) (lf 1026915283241828376) (lf 1450033) (lf 1450033)) (node (lf 1080987069898670284) (lf 1062971569863491678) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16980598971)) (node (node (lf 32437673631771) (lf 1008913530995081268) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825639465) (lf 954865387127341114) (lf 3825639465) (lf 3825639465)) (node (lf 1126021967331868826) (lf 7674584203072756809742) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3326221)) (node (node (lf 122608365592731) (lf 1144050657881211000) (lf 122608365592731) (lf 122608365592731)) (node (lf 9298023808194401697964) (lf 882803942651101196) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15906676901) (lf 738675009874329626) (lf 15906676901) (lf 15906676901)) (lf 3178813))) (node (node (node (lf 581639) (lf 3187075) (lf 581639) (lf 581639)) (node (lf 11342766245) (lf 116560312827956) (lf 11342766245) (lf 11342766245)) (node (lf 181425459019842) (lf 1062947930162167856) (lf 181425459019842) (lf 181425459019842)) (node (lf 1728691) (lf 122057602613296) (lf 1728691) (lf 1728691))) (node (node (lf 83418980840616371656237074) (lf 1135014318951071772) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 864788446912544936) (lf 8264979100320919928860) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1531287650685304900) (lf 666609719254876172) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 139105000063164)) (node (node (lf 8043618172539877081226) (lf 954870336271843392) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622825) (lf 1135030262943416416) (lf 16711622825) (lf 16711622825)) (node (lf 123710025195679) (lf 8707754993589701623822) (lf 123710025195679) (lf 123710025195679)) (lf 3408153)) (node (node (lf 106113677910173) (lf 92369446043676) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575583) (lf 846775145766289422) (lf 12953575583) (lf 12953575583)) (node (lf 16175128805) (lf 8707800036183045177370) (lf 16175128805) (lf 16175128805)) (lf 3227975))) (node (node (node (lf 1188989886728962054) (lf 1409163) (lf 1188989886728962054) (lf 1188989886728962054)) (node (lf 103915460010125) (lf 138551351017536) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027432077) (lf 936857586157355078) (lf 14027432077) (lf 14027432077)) (node (lf 16980549861) (lf 114362363281476) (lf 16980549861) (lf 16980549861))) (node (node (lf 7822230220957683957892) (lf 963877533915988008) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 33538930286613) (lf 9371954881531346681884) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134471) (lf 738667313292935180) (lf 14430134471) (lf 14430134471)) (lf 70927023808577)) (node (node (lf 103914386186389) (lf 138551552344136) (lf 103914386186389) (lf 103914386186389)) (node (lf 1548349) (lf 9371954901322555981888) (lf 1548349) (lf 1548349)) (node (lf 1585337444088922144) (lf 7231862348601457147924) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3195173)) (node (node (lf 11208532131) (lf 95668115193886) (lf 11208532131) (lf 11208532131)) (node (lf 96716463925156082222497824) (lf 936830091722645524) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15906726115) (lf 8191201133424225517600) (lf 15906726115) (lf 15906726115)) (lf 3473749))))) (node (node (node (node (node (lf 548869) (lf 3490135) (lf 548869) (lf 548869)) (node (lf 55528088969251) (lf 136350046027806) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115557105825) (lf 1062930883906732052) (lf 106115557105825) (lf 106115557105825)) (node (lf 24428642413) (lf 882793496485330976) (lf 24428642413) (lf 24428642413))) (node (node (lf 1155085) (lf 12080144436) (lf 1155085) (lf 1155085)) (node (lf 1062952877965025444) (lf 1966152) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1695823) (lf 13288529990) (lf 1695823) (lf 1695823)) (node (lf 16443416757) (lf 129755526299716) (lf 16443416757) (lf 16443416757))) (node (node (lf 5838659603) (lf 1116999921246863400) (lf 5838659603) (lf 5838659603)) (node (lf 93091568007182266614972436) (lf 9372062967922403770396) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15101255893) (lf 103363488743436) (lf 15101255893) (lf 15101255893)) (lf 70926620958785)) (node (node (lf 103914386137229) (lf 131955624009812) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570860061) (lf 131956428505160) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101206689) (lf 7231916391796985692180) (lf 15101206689) (lf 15101206689)) (lf 3375401))) (node (node (node (lf 1597575) (lf 3424615) (lf 1597575) (lf 1597575)) (node (lf 125906229436549) (lf 139649252048936) (lf 125906229436549) (lf 125906229436549)) (node (lf 1859779) (lf 12013797408) (lf 1859779) (lf 1859779)) (node (lf 8523669551) (lf 7231970443788607258660) (lf 8523669551) (lf 8523669551))) (node (node (lf 9961593105864873598982) (lf 16913031292) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 385039) (lf 138553498501216) (lf 385039) (lf 385039)) (node (lf 14966972559) (lf 114357800198224) (lf 14966972559) (lf 14966972559)) (node (lf 2039993) (lf 8707863116264642429008) (lf 2039993) (lf 2039993))) (node (node (lf 3825475609) (lf 878304193596047406) (lf 3825475609) (lf 3825475609)) (node (lf 2023609) (lf 1144046258022760488) (lf 2023609) (lf 2023609)) (node (lf 6376087635) (lf 999876091680899084) (lf 6376087635) (lf 6376087635)) (lf 3178761)) (node (node (lf 88521357615247) (lf 131956697751652) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557138605) (lf 1144052859924365436) (lf 106115557138605) (lf 106115557138605)) (node (lf 13134568224772871192612) (lf 122055723565076) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3391797))) (node (node (node (lf 4630814725) (lf 3424627) (lf 4630814725) (lf 4630814725)) (node (lf 11745419399) (lf 105564793733166) (lf 11745419399) (lf 11745419399)) (node (lf 1035945575865442498) (lf 11006828580) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 2056437) (lf 11006902308) (lf 2056437) (lf 2056437))) (node (node (lf 14161240211) (lf 107213927710748) (lf 14161240211) (lf 14161240211)) (node (lf 167130062790702) (lf 7895918118056491204636) (lf 167130062790702) (lf 167130062790702)) (node (lf 5704933395) (lf 7231763265011608305676) (lf 5704933395) (lf 5704933395)) (lf 16846119099)) (node (node (lf 10404368998033204142098) (lf 1144021519816441908) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3825541145) (lf 1116998272247857216) (lf 3825541145) (lf 3825541145)) (node (lf 69825498701911) (lf 96766553096206) (lf 69825498701911) (lf 69825498701911)) (lf 3293455)) (node (node (lf 8191210140077751713934) (lf 95667712540696) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592315) (lf 9395658764) (lf 4362592315) (lf 4362592315)) (node (lf 134706081079461) (lf 7674728324857902694426) (lf 134706081079461) (lf 134706081079461)) (lf 3350935))) (node (node (node (lf 13355835527) (lf 3441021) (lf 13355835527) (lf 13355835527)) (node (lf 12416589993) (lf 105565599039546) (lf 12416589993) (lf 12416589993)) (node (lf 1679499) (lf 12617932860) (lf 1679499) (lf 1679499)) (node (lf 8121131061) (lf 7674737350748855124028) (lf 8121131061) (lf 8121131061))) (node (node (lf 117108525670547) (lf 878307491057238046) (lf 117108525670547) (lf 117108525670547)) (node (lf 1080969475564863656) (lf 9150449837458353291292) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 16443416773) (lf 6051252709085342334988) (lf 16443416773) (lf 16443416773)) (lf 8523833439)) (node (node (lf 15944730714125) (lf 131954483134528) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124059) (lf 1008901980485648430) (lf 4094124059) (lf 4094124059)) (node (lf 8265145767599913156766) (lf 122055320911886) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3244315)) (node (node (lf 123708011454617) (lf 105563585773596) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819226783) (lf 12013649934) (lf 12819226783) (lf 12819226783)) (node (lf 16711999657) (lf 8707863086577828479002) (lf 16711999657) (lf 16711999657)) (lf 3260747)))) (node (node (node (node (lf 286739) (lf 3211615) (lf 286739) (lf 286739)) (node (lf 10773348921001831055364) (lf 95668786282536) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 869299194305118368) (lf 16577151002) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 132507057873069) (lf 891800695740088352) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 147336437276676) (lf 13087801408) (lf 147336437276676) (lf 147336437276676)) (node (lf 1433647) (lf 123159530176596) (lf 1433647) (lf 1433647)) (node (lf 5436465167) (lf 108863664685126) (lf 5436465167) (lf 5436465167)) (node (lf 974951) (lf 114362497499206) (lf 974951) (lf 974951))) (node (node (lf 10268893319) (lf 107214464712756) (lf 10268893319) (lf 10268893319)) (node (lf 103915996881045) (lf 1080959578684112926) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101255833) (lf 8707745985290935238668) (lf 15101255833) (lf 15101255833)) (lf 3162371)) (node (node (lf 846764701413228684) (lf 1008923977362178134) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 11658630518499585720348) (lf 139654083887176) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 15504007331) (lf 103364025614356) (lf 15504007331) (lf 15504007331)) (lf 3522857))) (node (node (node (lf 1597603) (lf 3244397) (lf 1597603) (lf 1597603)) (node (lf 8412526037914533249156) (lf 12886310976) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940559313576148996) (lf 1062947929088426016) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 201219084238894) (lf 107763145932836) (lf 201219084238894) (lf 201219084238894))) (node (node (lf 927828394254614662) (lf 878294296514854936) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015240155279) (lf 16644964472) (lf 105015240155279) (lf 105015240155279)) (node (lf 184723389923400) (lf 15839158380) (lf 184723389923400) (lf 184723389923400)) (node (lf 8389615675) (lf 14899216478) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805780631) (lf 1116999921649516590) (lf 10805780631) (lf 10805780631)) (node (lf 1564839) (lf 864790096044884020) (lf 1564839) (lf 1564839)) (node (lf 8255135771) (lf 84671925010446) (lf 8255135771) (lf 8255135771)) (lf 3293449)) (node (node (lf 122606352326807) (lf 1117019164512288870) (lf 122606352326807) (lf 122606352326807)) (node (lf 139101174472877) (lf 806225706555179020) (lf 139101174472877) (lf 139101174472877)) (node (lf 15369789637) (lf 7305631313796454940698) (lf 15369789637) (lf 15369789637)) (lf 3408183))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (node (lf 2751782949) (lf 126455514972206) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489704943750) (lf 882803945067020336) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056439) (lf 7305793455477668479024) (lf 2056439) (lf 2056439))) (node (node (lf 46732801122323) (lf 107212853280796) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030849709) (lf 9371657643955939688476) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698586323) (lf 5903624713299868942348) (lf 14698586323) (lf 14698586323)) (lf 70926889492541)) (node (node (lf 87421711769747) (lf 963877535123947578) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416622761) (lf 16107536456) (lf 12416622761) (lf 12416622761)) (node (lf 52232909938719) (lf 103363622961166) (lf 52232909938719) (lf 52232909938719)) (lf 3178773)) (node (node (lf 35736342749209) (lf 116558433779736) (lf 35736342749209) (lf 35736342749209)) (node (lf 4228341807) (lf 999876089398845452) (lf 4228341807) (lf 4228341807)) (node (lf 1892455) (lf 7674737332057157451802) (lf 1892455) (lf 1892455)) (lf 3178821))) (node (node (node (lf 2751668231) (lf 3506559) (lf 2751668231) (lf 2751668231)) (node (lf 19998916642) (lf 136351925076026) (lf 19998916642) (lf 19998916642)) (node (lf 1695883) (lf 1112497972765573188) (lf 1695883) (lf 1695883)) (node (lf 7852564565) (lf 891816088902877244) (lf 7852564565) (lf 7852564565))) (node (node (lf 99516071190661) (lf 1144021518340046878) (lf 99516071190661) (lf 99516071190661)) (node (lf 417827) (lf 8412670146501176623132) (lf 417827) (lf 417827)) (node (lf 1761367) (lf 7674566187574735667212) (lf 1761367) (lf 1761367)) (lf 140204511772862)) (node (node (lf 33537319477269) (lf 116561319460936) (lf 33537319477269) (lf 33537319477269)) (node (lf 105016045559963) (lf 1144046258425413678) (lf 105016045559963) (lf 105016045559963)) (node (lf 9371950412022486253726) (lf 7231817312605183361044) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3408159)) (node (node (lf 1008911880453079196) (lf 125354795368476) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1581121) (lf 1062947927880466446) (lf 1581121) (lf 1581121)) (node (lf 16712081577) (lf 8707601881097975398432) (lf 16712081577) (lf 16712081577)) (lf 3211601)))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 1106053) (lf 1106053)) (node (lf 99517413499043) (lf 11274879016) (lf 99517413499043) (lf 99517413499043)) (node (lf 1597507) (lf 846775146974248992) (lf 1597507) (lf 1597507)) (node (lf 139104127590573) (lf 936836692013875232) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918820095354028164) (lf 15033524320) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 401455) (lf 123159664394326) (lf 401455) (lf 401455)) (node (lf 778319) (lf 16577593424) (lf 778319) (lf 778319)) (node (lf 2023655) (lf 122059079008326) (lf 2023655) (lf 2023655))) (node (node (lf 14429708439) (lf 13087637576) (lf 14429708439) (lf 14429708439)) (node (lf 9002857885867424759956) (lf 954857690277511208) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711852185) (lf 8707754992490189996044) (lf 16711852185) (lf 16711852185)) (lf 3260675)) (node (node (lf 18144022454287) (lf 1144031966183538774) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115557187757) (lf 1117024664016584800) (lf 106115557187757) (lf 106115557187757)) (node (lf 59930162520101) (lf 108861583835156) (lf 59930162520101) (lf 59930162520101)) (lf 3260715))) (node (node (node (lf 172037) (lf 3162479) (lf 172037) (lf 172037)) (node (lf 3154452519) (lf 15033794656) (lf 3154452519) (lf 3154452519)) (node (lf 1026932878448541828) (lf 882803944261713956) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175177905) (lf 8191246171619522560036) (lf 16175177905) (lf 16175177905))) (node (node (lf 1204243) (lf 954870333587488792) (lf 1204243) (lf 1204243)) (node (lf 104465417232526) (lf 139654620758136) (lf 104465417232526) (lf 104465417232526)) (node (lf 1080987069898670284) (lf 1466496) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 17114833147)) (node (node (lf 12416458905) (lf 107214463893556) (lf 12416458905) (lf 12416458905)) (node (lf 2023591) (lf 1135006073687605300) (lf 2023591) (lf 2023591)) (node (lf 14967070875) (lf 87970459942926) (lf 14967070875) (lf 14967070875)) (lf 3244301)) (node (node (lf 87421577519247) (lf 138554572824700) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100905971869) (lf 806234502648332300) (lf 139100905971869) (lf 139100905971869)) (node (lf 125909316706469) (lf 7674584209669826576410) (lf 125909316706469) (lf 125909316706469)) (lf 3391803))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 3825606697) (lf 102266661453876) (lf 3825606697) (lf 3825606697)) (node (lf 5436416069) (lf 12013928496) (lf 5436416069) (lf 5436416069)) (node (lf 2056371) (lf 108863462883376) (lf 2056371) (lf 2056371))) (node (node (lf 46732801187861) (lf 1026927927893983260) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751766697) (lf 131952939335708) (lf 106114751766697) (lf 106114751766697)) (node (lf 1744981) (lf 81373255860236) (lf 1744981) (lf 1744981)) (lf 139105000128748)) (node (node (lf 8043492070650799079562) (lf 131954483085370) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526425) (lf 1117009267364134996) (lf 12953526425) (lf 12953526425)) (node (lf 105784551419033653416149022) (lf 8707745986390446866446) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3293461)) (node (node (lf 10625756950164884652056) (lf 138548666662936) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8523341855) (lf 806232303759261710) (lf 8523341855) (lf 8523341855)) (node (lf 15504007367) (lf 891797397205205018) (lf 15504007367) (lf 15504007367)) (lf 3342661))) (node (node (node (lf 1188989885655072772) (lf 13087506460) (lf 1188989885655072772) (lf 1188989885655072772)) (node (lf 103915728511117) (lf 125357211287616) (lf 103915728511117) (lf 103915728511117)) (node (lf 8634058124478226382986) (lf 13154803780) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16712114405) (lf 12617515068) (lf 16712114405) (lf 16712114405))) (node (node (lf 7822122132367603810436) (lf 878307491728326696) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466531) (lf 8412724189696705167388) (lf 1466531) (lf 1466531)) (node (lf 12618104419007622332438) (lf 7305649320498383061004) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 70927023841377)) (node (node (lf 88521223397517) (lf 126456924258376) (lf 88521223397517) (lf 88521223397517)) (node (lf 1126004373065261234) (lf 1080987068756918336) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 70925010329633) (lf 7231844334202947633172) (lf 70925010329633) (lf 70925010329633)) (lf 3277089)) (node (node (lf 303139) (lf 139648446742556) (lf 303139) (lf 303139)) (node (lf 70922862567457) (lf 846775146168942612) (lf 70922862567457) (lf 70922862567457)) (node (lf 136354878750888) (lf 96767761055776) (lf 136354878750888) (lf 136354878750888)) (lf 3342673)))) (node (node (node (node (lf 1597573) (lf 3391845) (lf 1597573) (lf 1597573)) (node (lf 99517145063557) (lf 125355600674856) (lf 99517145063557) (lf 99517145063557)) (node (lf 811075) (lf 936847139521822752) (lf 811075) (lf 811075)) (node (lf 9298240007368015970476) (lf 7231916400593078714404) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1171471) (lf 15436636262) (lf 1171471) (lf 1171471)) (node (lf 3154436111) (lf 139652339056726) (lf 3154436111) (lf 3154436111)) (node (lf 14966989007) (lf 1062963873282097232) (lf 14966989007) (lf 14966989007)) (node (lf 13872528070710259515448) (lf 1062958372301406278) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1677910037) (lf 126456924831846) (lf 1677910037) (lf 1677910037)) (node (lf 1515699) (lf 1080969474959999016) (lf 1515699) (lf 1515699)) (node (lf 136353804877976) (lf 936825696897597452) (lf 136353804877976) (lf 136353804877976)) (lf 3416479)) (node (node (lf 52229017165839) (lf 1117015865977405536) (lf 52229017165839) (lf 52229017165839)) (node (lf 139100906021045) (lf 9372063005305799114848) (lf 139100906021045) (lf 139100906021045)) (node (lf 59930162274341) (lf 114359142055956) (lf 59930162274341) (lf 59930162274341)) (lf 3211569))) (node (node (node (lf 2483134469) (lf 3342703) (lf 2483134469) (lf 2483134469)) (node (lf 11342766215) (lf 16912842876) (lf 11342766215) (lf 11342766215)) (node (lf 56630687899719) (lf 936847139790258212) (lf 56630687899719) (lf 56630687899719)) (node (lf 958563) (lf 8707800041680603316260) (lf 958563) (lf 958563))) (node (node (lf 82814444134824463330082835) (lf 131954482806808) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737416622121) (lf 131952939302936) (lf 35737416622121) (lf 35737416622121)) (node (lf 131956429430990) (lf 135804585246814) (lf 131956429430990) (lf 131956429430990)) (lf 17114816747)) (node (node (lf 32437539397651) (lf 1035935128759353396) (lf 32437539397651) (lf 32437539397651)) (node (lf 3825639449) (lf 131953878990906) (lf 3825639449) (lf 3825639449)) (node (lf 1826911) (lf 90169483231246) (lf 1826911) (lf 1826911)) (lf 3162383)) (node (node (lf 122606218043535) (lf 1144052856904466556) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808194401697948) (lf 1112496869495832588) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16443547845) (lf 7231916395095520575514) (lf 16443547845) (lf 16443547845)) (lf 3195197))) (node (node (node (lf 2617368583) (lf 3219847) (lf 2617368583) (lf 2617368583)) (node (lf 11879653543) (lf 123157382692916) (lf 11879653543) (lf 11879653543)) (node (lf 1695949) (lf 882808893070671932) (lf 1695949) (lf 1695949)) (node (lf 9224480056518695862450) (lf 129754184122416) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 83418980840616371454885892) (lf 1144021518205829148) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8855301943827497320616) (lf 8412553052910864777244) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1531287650685304852) (lf 7231817308207136849932) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 1139548161054703804)) (node (node (lf 1286173) (lf 963877535526600768) (lf 1286173) (lf 1286173)) (node (lf 16711622809) (lf 1135043457082949752) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862871) (lf 891790800135438350) (lf 140202833862871) (lf 140202833862871)) (lf 3490073)) (node (node (lf 106113677910169) (lf 11544002588) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114341567) (lf 882803942785318926) (lf 17114341567) (lf 17114341567)) (node (lf 16711999717) (lf 936833393478991898) (lf 16711999717) (lf 16711999717)) (lf 3293511))) (node (node (node (lf 1188989886728962052) (lf 1597612) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 130304812884133) (lf 139650862661696) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906480325) (lf 936857582130823238) (lf 15906480325) (lf 15906480325)) (node (lf 16980549845) (lf 8191291225207982391364) (lf 16980549845) (lf 16980549845))) (node (node (lf 7822230220957885309060) (lf 1008913530189774888) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339638464533) (lf 9150611967044938924060) (lf 31339638464533) (lf 31339638464533)) (node (lf 14967038151) (lf 7674638245168773726220) (lf 14967038151) (lf 14967038151)) (lf 70927023611969)) (node (node (lf 103914386186381) (lf 139651063988296) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026805) (lf 1117024661869101120) (lf 35738222026805) (lf 35738222026805)) (node (lf 12987084341976450596896) (lf 7674584206371291693076) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3227941)) (node (node (lf 15235063971) (lf 102265185058846) (lf 15235063971) (lf 15235063971)) (node (lf 106115691421857) (lf 936830094340128788) (lf 106115691421857) (lf 106115691421857)) (node (lf 16846266603) (lf 7305793446681575456800) (lf 16846266603) (lf 16846266603)) (lf 3490133))))))
set_option maxRecDepth 524288 in
private def p30641 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x123424387bf032a07040dd886d07e633846ea8dcf0c0e11f4416885f0eea07642b884b899c30fcc15e841506ce1044533486d8f7e065422c8fc510da3ee23dfc7a319c20fcc041848d090e1efc6d78607191a3a4c6ea847d0a6e02bc0598023004e057423b83e10d8a0dda6d7c08301663f6441647bf8106121c059828f058e1e7c42f87bf1fc1338604184871f8a20b4059885f051e1e7c1638cd587ea383a3d1c7a31cd2020c66a81bb1fa636bc0b58cec99ab057c6708ced1fa605bc29b8f1319a933860b88e0a8f471e8c7368fa91a091e8e22c8fdd07e63f7c0ca81bb0f46338468b8607105620b4418885d10be20ec3b187750f3e1f040a381d505920e4c05b80bb05f6335408e82531fc633da3d1cfdd07e61164046873b0e661cd4408885d10be20cc3d187c30ec61dd430382c9072607546ea82fb028e3edc05b8d9b023a094c71c8fe3809e063c07a4fdf9fba0fcc04184871f863f8c42f879f058e0a3c05a80231fbe338468b853702ba181c1b18fe790620e447f2c83b0f813f8e7ee83f31fbe345c303883110761f047f0c36707213f7e7e58e989fbb3f147d38cec8e7b1f1c39e477790761dda7edc86d0c0d3f6642f828f1faf1e7c1634fd58f2221743ce4fd382e205946704fb588b221b67da882a904f209c42b886c9fa30a3c7e7c36704d93f362108481009a170c21b4fcb806a3ec27e4c39305f60a2c1144fc7818614dc0ab4e9d8c0e3a727e2c6071c193f0e39a882d0c0e345c7e0c03501153efe7ce87f49f7b118c22f86990d2a15927ddc03500f1119e233845f015d3ee60d981bb1b5d3ede0b18f9b01763da23b4c83b0ed13ed642e876306ce05227d9c24905653ec67d0808a9f5f04cc7d6c4e901ed3eae13882dc9f53181c7d3cec301193e9623084671f470be417b80309f433b0c3034f9f86ce28b27cec8110f453d9e0208f669f3700f40b680889f3306b40d883389f2f00f40478f959d8618127c9c81110653cb6240809c8adb014c21c45698ada11ac2b446f188da11d42b3439d8d2a0f9479643758d2a1bc218ac2f5073a0c5c18a8375009e085c06180309f230bcc0758351062d3e0e17a8f829f1f07dc7604f8d80ee1cfe39f885d0e4d1fae3f5845c9f171f443f74f8980823e1e04584ad1f0b1cf43e387f69f070f8c1ba4f8186b20f7c2064f4981161cdc03c872b909e1caa434cf4910d13dfe3a08f7d90be20b27bdc50f0add0db6176813d06d93de6176836c90d721ac4344f778a5606840a34f758662104a7b9c1e508213dc605d81469edf3d940454f6d8e821f4642f87d09ed71ccc0444f69828e3b243994f67811210b47b2c73d0f8e1f5a7b1cecd01411a8e34586a29aef130c38f4d6f9aee334c0b18d6e9ec316b432f4f5f8212130c27b4f5d8d2a157c37883310a093cc679883049e770bac3338f3a9eb713fc2b34ed38cfa3b4a79dc68b06823cea7acc13301e93d5e32a86da9eab0d541ef82db08193d4e1d8840e9da7184436b47ab84b20c7476987868e471c8c3d5430585d60c1238fc71f1ea53d3e34a8f4e9ea71fec26f4f5190ca1fea7a7c6b70dd93d366768ceb08a233ba7a5c2f307560d3434083169e9321ac428478b90821e2a7a3c2f50d860dea7a2c6130db93d0e1ef82b69e8304f46ba485590ae215215bc695056d3cfe33e86da86370bcc18d48598f16210442c4f3d8b6208b279dc6a106063ce63d388528e43130c39087ff09bd3cde39a885f0ee93cd634086da9e670f7c2094829908220a2798cf2f0251210e432875c8e4b1c9442186429e5f1d743d3c8650f4d3cb636186f08f5b1c943d6831c9e5704a418e8ed30eb53ca619a82ba9e4f195c19c46ef8d2a1bba792c68506311f263e483fc9e431a547904f238d6e1b5c13c86da9e430fa43794f1f82c635ea78ec63b09751d7e390875e9d730bd475c4f1b85ea1a54361865e9e330bcc18a431985e60c6278bc6b70dad3ae63618eb89e2b0a241d3822e900321ac40042b78d6e1bba15ac2b5065e0ada3aac1fd04951b8641d875486270bcc18946dd8dc2191c36e441585ea0dd2208c415064210425d1cb7f17461be45d24f138186055a788c3df0de13c3e0c08f0d8102012404b4f0b89fe1122784c0810502120c02580989e0f20bc3e9c84f0fa53c16197840c89f31a4427c4eb7809a3ada225c42308953c0e040804d09020262780c35506b607c277fc273013102c604180b09dfb00fc77dc08b058a3be639a885f0f3d3bde42e87908e2b022c39b87150fa610ba77ac34d081d3bce20c859f085d3bc620c859f008e10ba777c67d0cbd1c6e38d87989ddb18e425e4eeb808e106421782111dd31f543c1c8110f053b9e25082ba8f27217c3c94ee5853a028a771c0a31d8b3b143c94ee1894212ea760c03f1d82022a76fc6350c393b76023825308a63b6e02e80789db30a5c1354ed789ea190c4018ed590ca21123ecc85d0fb11e9618e87a51da721ac3d64ed18f2221743994ecf80c2028a75dc3eb0d6e3aea766c7331d97217439f4ec990ba1d8a763c7651d8b217c3a04ec39066204439d4ec1841e3afe39b877f909e1dfa260c4a1016112fe25f845f0981206640d88189d7b130c27a4ebb8d2a158437842418d2e090419c4eb987ca0dea75bc481086d3ad634a8eb38492176a10ec26704be0ce210ac215043a00c234ec68b0d39) (ReplayFast.packedGroup 6 0x1f1c3cd47858f8e1e123b6c7c70ed91d663e387588e931f1c3a447b390be1eca388c85f0e211df642f877c8a63206c29848079036201a3ffc81b0ffd20864208820906f2194422471790ca1c5a40fc86510c52046432881e8f6f21943db480d902221ca3e1c8110f851c4e42787128fbb213c3ee47af90ba1eba387c85d0e1d202e42e88368fd321744064643909a190a3f3c84b0c851f9642386428fc721243214531901614c222ec7e708b91f863f2845c8f671f8c22e47b18fd211723d7c7e108b90c763d9831c8e9b1ec418e474b8f5e0c7205fc74d017d1c5e3a580be802b1c5c00a47118e22005238ec71d00291c6638c80148e271c4c00a470f8e1e0052802c177012e118c0ab4ecf892a3b3a796c0811e5915b6210856c9e231a547884159810a05620aac08502a9056e042815a82bb02140ae444f8846113a223c423088d02b604180ac816b020c05a46ed8d2a1bb21bdc2f506f50de617a837882af02140ab44d5884a135204dc08101350276040809c812b020404a4435884210d2379c6950de5032617c80c8862f0bcc18b4eb38d2e3aca2edc6970bb51136211844c8893108c2244591884e1642219c421086510ee210843a8873108421c4437884210da100c2f7040102be04180ae8983020c26040998102026204bc081012d141634c85049d6f108475b4f6982ce02ec7b4808ea007128c7ad5001855a1d527ffc2ad067120f6408883c9ffb16bc2df865e9ff71b943174205840a036239ac85f0e693fe6027822c9fef01042cf87148e6b1cd40454ff58b2609347f9c5cf0be93fc67dd80770f570d1c3d54f079e0e18127f6c0351fd91cc63e387309fdb3fb47f54fef89de047428e4fed8fde3f4c0444feb88aa12ba7f4c05d1f753b5618e86431daa1eba119c265067108ae119801d045536c60db83388f83124c3e04d719b6205c46b84db199de05ac6d84fe384da1c6c3b547b5863a1f343da476590be1d927f0c8550d393f7e2fd85f90b1a176a7eec42108f210d27e2c0830a6e06ec7e24fdb9a0e37ec0b18dc49fb31ca47e9c85f0e6931ae6338c6b06713f462c084b69f9f108402984369f9334ac0b48d2e9f8f02147e34fc582ae008c0574fc39a4205ac6f04fb98d820dd267bcef905911e4667b87909f6f03ec0c84d3586ae34d409c4fb59f6a05c40b28ce49f6b33c40b58db29e2723c448a82bf12193a7e53f8a750df629ea74ec6cf1ad539be3678e1c9cdb1ddc0ea4e6b86460aca3b1c76301b621743a74e6787e60b1a707c5c3045d37e60c0813303d5374e1fa83909b8707bc0f58357081936be266865e908b21143214d9d8296003c1374555892615526cdc04902f6030c07e4d8d804a08b26bcc3f51c2d1dce40d87729ae305946714d5d832a02ca418c5930c0915562aa8e68905b009c23b4751905a217c3f7407f90be1d4203ec07f000201f22aac8310aa934d6198840a8ea7213c3a94d178176052a67bc85d0f9d201642b8804908708f4159437785ea0dda41dc7f70ef31f1c3bc48319d361b3c74c40b3810602ca3fdc38104d91f0624684971d211efe42187fa8aab15547344775817603622aac83b0eea33dc2aa8d5b08fa1b7451f8081057a0a1c025809702be05dc3e086071baa3a7c41883f50f7d1f06416885f0f3e0a5416383f50f82375a67bc48d1d1d3386016847699ab047407b4b3f882a2cfa438c6bd06ed21b6213865e907721b42aa887107e620ea438c2951ab521b62aa8d351f8a20b442f879f19aa20ce14a82c690630a546ae47c19d3e3f3c3cc86068f7f0d9c7e783910f2221743de47a3861a03ea3cccef71055155673487750106123415e8833091a1dd42aa8799032a069c3d1847d1e1e1efc3038dd51b3611643b1885d0f3a1f0474f47bf8aaa1dd42468799032a069c3d1847d1e1e20b442f879f0f7e1f0623e808307ea0b1c14784c1002e025c36e81dd14f91efe415885d0ec636746eb845988b23dc23d1c4591d263f6c6e74799891a1dd42aa8083090e116405780b3002e0a3c747847d012e06040bb87a30c0e37546cd80bb1fa21e641b388110ed6052a3d1c82d10be1e7c16383f51d351dd615e828b0dba28fa2aac083091a0af43d187c10f7e39ac7368df91cce11f4303882d10be1dd4438855502be20c22aace6f07f615dc385855503b11efe3e08083091a0af43df883382be3a3c23e8831812e026c02582868f7f12343e087a310620fcc43681951d1e1efc419847d01061dd43cf81d503b20b1c14784c1002e025c67085771d3533866e9812302f636623dfc86d032a3ed43df486d90620fcc041848701660a3c41dc2c70f3e20ce42f882d0f7d20c615e84111c1e0fd443647c18f8239b47e58d048f831f0470581711a251f063d18fdd07e61f040ca88311d3a181c68b808d0e6a217c3ba81d90aee3a7a418c83310221cec0468d128f83020c2438fc310be1e7c16382c9051e02d400b80250f7e093415e8831106620ec40887c10e7602341298fc919ed1efe3038e988f47020c24684870f461efc0af8ce11bf2399c23e8f0d012e363400b8161015e06ec6e14ce18f7e057c3d1848d19c206ec6d7847d1e1a35e47dc816f1ae135e60b281691af136be70481651b9d33863df815f0f46020c24684871d1e11f40578017012d1efe3df8df9057a39bc20883fb10db1b7453e47bf8f46)) (q (ReplayFast.packedGroup 6 0x45660d981f0a2af11d430e515590221e22855c0372155454e09b812f067140c68188726a2a31e4c7e987b3011614940028ff102b5453e3c98fd30f6602340458141000a09ba8a6c6930be5452e0fa8710a12f188c30e86b9212d424629b9090a293098c13a82e6a0cf07dc83351478e261cda8a2c4a7036602ba8a1c28f0165450681887eca27f1d243fb513d8f5e1fb289dd1370f0b1e1441a47318e621fda38bc7170e9544e602e9071806a41c289bc1f7041d44d63ee87f0a2671fd42574ec39d86022a898cf85011541260d99048a25f00f40454ef39d961e723c8c0470f223bca896c537038944ae3a487ea9edb00ec24a845302623db42174fc783763f1a6cdc04d1b35445e3429116a253030419c5007a00e1ec20a5d04b0295449e2c98eb69dd33ba4107512589261eca891cfff037f06fc0575121801201d288fc04909024102810d0210c09447629a8476a237011c2cf8430a233018424a80a0a04b140c2244cd5807610b403b84d719a9366e0618d9b204a3cb288bc2231e31445614e80a4a2270a54135511189363b92887cecb1d9d44361a0869e9d9f0a9c767510b866a0aca884c791085d441e00b8844a20b07dc388510380ce21162118844a20302ec86943e58d860f94377481990321f9a87fc3e302b543f613d8098a1bf06540eb45c58902108404081bb0a6e02bc059847700460abc86f815c8b6716cc2e2865ea1f7403c7628ecea1f318b4122c83d0e8d080612285c3040142de02c90b6a1ef065c09850f5819e0842879c769002943c603a82fb049a08a22c7c2450b1e0802877c59f0c0943b6126820a9fff02bc7ff80b0a1d70d4418b50e987c20dda873c0b521cb06fc0e083389fff0f9c7ff50e38186056a870c47702b6437e3628376a1bb1ca47e98feaa1b710d421b85af208d436619c86a70bf5435e10c8030a1ab170c2b650d3833214ac0a34205840a1c3a838c16d20e242aa3d1c1350f45434603180650671433e02984630a7614e42db843a9b6306e46d850cd8a5a14bc865c4df21931ffc3f34803898613d426f8f511005431e33d86a71e314316028847f2081430e012822ea18307dc108412d826a04b419c50bf84de3b4404650bd9d8a029285dd0b303ae1ddc3a250b980d60ce2859c499216542de0cb845988b2028285ac0bb01b542ce0cf80a0a16302847668088a15f016403b4f659eca0222856c041011542ae0918076a1530a5481647198e361c62853c4830502012c04e50a5890609ec04d50a38dc21ce2850c5d90899218e0208862a13f12640d080a4a13b03d434380f6a1370f6c2064f659eca10ba84cc5ff212f17f432f509581ea03dc3438f18a1271a1418d50918356055a847c0bb02ce3dda431c863011542363c9900f83ee403a845d0771f8142262c9842ea10f1ecc4075085884211fc23b5083849a01e27d6c0511f5941b623f906ca10307fc2eb8590a0ff00ac116506d8b923f3a7fcc25320da3fa207fcff9062d03e607f801b01f141f67e08fd91f7541ee03384a510e602c41568f99081204dc0f95079834e02d283bc7af0e65404e0d39012a0eb16442e78442a0e70f843f250719fb20222837cedd20db3f647e04faf80a23eba835cfc10e663b2c82b486390c61cca267c4cf0a6a197a438c73b0e661c6c7658870a0d300fc0fb808f1da23b62833c70f1ed541962dd8eb6a0c709ec781506187de07c27b0c5b91ec1417e1f486eea0bb169482dc8210fc5416629587eaa0af126c7e2505588be414e236861ca0a30a3c162504f9da209aa826c0af00c60ce280ac49b2029412e3b4845ca093129c2b5503ba07617fc2fe904789c6139c32f47d78fae1cf404450458b7a08b2821c6370b7a1872820c4e9086940fe33f86daa07b1f64393503b88fe18dc2dd861ca073012407e5037809609cc04a50358b3e07dc304879904d5134626880c88fc3167c05d841903ee11743f587e10ed21e143e981470422035c21850338222045401850319d960282817c0a71d8a09aa816c1f704d540ae32c85cca05313fc2235027852a409c3a080a2a04f1e4c14a87b3002609aa812c0f70d0a088c1a88f18a047114c21650218f5e20aa80fc7eb0f361c741358057051e02b280cd01904d51d663ac8834a03b07dc2cf826b20371e6430250198f361faa80bc481009a025a80ac0591dc9404e0ba8feca023160c2b3500f854e09aa806c2af06ed402e2528067051e02d2804c1fd0061172e028843a8b6f16dc2e5865ea00f20f431647df8c5a20f43ef4ff78b9e1b8c3144ff186c609ba7f6c0c302ad3fae01a808882630164050412b825604c419c4fc580b20a9c0514f6980b2028a7afc4a500ce02d278fc08b0002028a785c6c307ca0dda77fc1a11eee00240504ebd853a18ba439c4a500ce02ba438c0a310cb002c13548639d96217e14a8ece90bb00d47f8471580821c5242bc03d1ed1213e2448fec909b12247f5484b88323fda424c6911ebd211e0b38f1e908b128c785484181023bfa2eac68f0ba910b620c842c88631064218442f883210ba27ac69109e9206e3488ebc8d3f1a2c34f46a18d161a8227bc69109ed1ba634686e88887106c221430385d60c0a183c2eb060d110620d84408fcb0bd443847cd894e3f1205fc7cd017d1e3e3e6878e8ec31f343b047c790ae1f9238ec7c70e391f163e387c48f37) (ReplayFast.packedGroup 6 0x3fde25184ff20523fdc2b452cb8b8648aa806c53b0166403495552c98fb217d42e78442a58f11fc96152c58b0e45ca961c5bb086d4b0623f85bb08653ba6774842ea56f094c02c8039256d4afe2ba84aca33b114c8ce52bd89fe147295dc49901414ae6024809ca56f01e4854c7290f2642a295ac49f09794ace2c384bea56318ec25f50bb833e42ea931c49f24c54abe0cf90bca537077c8fa4f39a5363ce488652ad890602720a5c36702954aae0618154a013108c0359008a55314042b352a78de60e741ef83c09fb71abc3684fb59f6a3f6a875c68701e243aa952c3490d454a8e1f382ba9fc33f84433469f90aa1a7a950c73b01154a7e28b80f4a53b19b4182529b8cce0c0a94cc34d252f1a0478c418981d6062294ac6f925271aac374529187c20dea947c3b50db93d8e2478f631fd54a3677b826ca5171a7c368881f903e214a85ec49b217a403a92cc49b24b13afe75f8210a5130fa48ba46b38d661ba286ec03500b2437403c4221869e1a141108318a50f0f74207528586a60c5a941cfe50e714a060fb820aa4ff0a9c81a50058e5601d244bc899112e00c2233c1a702ee401404b802308cd3be61638ef9011d470e1648ef90119204e3a488129eef06847bb8ec7238549f61d68410814b029477982c6a4f707dc76c527984ba1d562ec8754a4ef019c018527586120994114527382f63c32936d015053a49b28efc49923bd49c614a926f9dca49b677982c4a4cf012c933526b88fa3c3a934c04b04fa0262933c27d01391f7e14b87dea483017422a9240a4cb161c25c52638b0a12e2920d241109949861a88312a4bf07dc316924b04d549763fa883d0c51496e2519028a4b34944051510fa21e1fb292bd13d095540c68188076a4ab1b94546525389da148a6c6c0171b1949463a3883d0c5d493e37f862ea49b124c22147df89261f7c221524b8f3620fa924c49d0971491e0d8821ca48b0c045315243891e016425792418e6201e291fc76b247b1c6c137523b830a09dc04a5239830a025291bc30f0451171e0be8fc68b6b171c2da865e8c6306cc27f80b5089e15a414785cf0dc618c291ac48b09613e361538f8ca2b712248ad515788c6455a919c2ed07a21ed2918c58b0ba948be0cf8b36a45b12342584ce1810a14ec1b88ce0a437125490d4fef8c6a11ec25d44418e6e1cac39987d900ba124c03b8fef088148ae23c8fcea4530d9c22e87b10ed21c6c6ce522789060a0c04d522588fa21028f6c58123d9488e0b8808ea44312c490fc7510c09487601d84570859486e3ec8ecb00c2467405084ef2361110e02e8442a433454c0f852178b7a186a90ac1b310e5484e201826105cd45e619f917889c319ac27050a180d6428285cc069217148462408434a41f1b94314520d86d23b5242dc85b0d41482e22b8059091e1ccc39b8ecb0e56028c050807923a2040c1ea8237068e3caa904c04d0875481e02e845300ed48162498440a407098c115485990b21a82900c4ff0a3547fe31d84b6a3fb130c26f473f80b2123c098873f23a147ee2c58ed4a3f3058c8c951f780ce129422451f586ae103a8f9cf9d106547c6350881110a53386670815aa3df115c25650c3802e430a8f6c49f097147ae24684aea3d3013c07d91e7805608ba8f2c4ef23c712548ce51e1891e12b28efc1a1026147764f489eb085627ba550ca83151e10ac55051db894202ba8ecc6650d3d475e2b091d587d61bca59cc5b716712d065308a7906fe29b259cc05308752cde02c903100f12cbe033844a965b2cb45a48b3706fe2d02596cb2d16720e145974b2d87020e2459651d38a92200a8e3c0f1238d042e087810b0061474622b803b00ed473e24780a29f1b123c02c8f8d0145473602c805d17c1472e02c8bd8a0730bcc17c90389dff3b2476584991dfd1fce3b487f29ecb01047b24113822600c28e4c7690e72023a8e3c687063147164358814a387018424a80a6a383123c257510d8cce44328dfc0411ede10b28dec489095d46ee02c8078a267013c07a471588321c522aac2c70aaa3e7489951b982d239c28dbc0bb02d2427e84f91b59d8e3dda894c04f01f203dc1799128a36712343d74f6380b23d8a2adc19509de156a8d8c1950acd46be2848448a35b018422151ab87ce0aca8d4c47d012d469e23e84baa34b128425c51a38dca15628d0c01b012d3e867d0808ea33f101c171519d80c211028cdc1a7015d46667c284b0a32f017422051959f1610b28c9c041011142de09181610176036c3a78ecb1d9242da8c8c78b0fc543f624190fca31f17a411646238cc61a7230dc61b08ca188a8c6c53702b1462e0188fa304860ce235cc6b90d7611da8c4c017004a08c28c3c29704d9461622884aca307199c350518183ca0ea4207517f80ce1294058517d87d20ada8bdc3b71f2145e606a8128a2ef123c257913f014545d635b8374a2e718d48b8c47b096d44ae0d0852b225602828b7c03f011544d689a884ca2db09cc04e516b87d60dd28b4c4d5213121060258840a2cf11b4378856507d61bba8b2c1211005458e1778710a2c31c448afc1f703f707ec0fc9154a2bb452c1164cd58e5633523d4c33d04120c0c12c878b0f5143fe87f8feca2ab09648aa85a4a2b70174838803b08321ca43ed87ef00ee110425681210aea074c0448f670e6e200c3e9866f085d))) (q (q (ReplayFast.packedGroup 6 0x432aa0bc54d0c5d50563538360a827114c7f440cd819a01da3d1c04f0f45208e24893508e4316943908822a80f36c47af51c982c64724a035411884e07fc018540f82da058c6d081bb1ae5503629487aea80f058c86951c5891a022c39d87331fa620f48d987ef280d1ba6374857da38a15f2a03d40724594ea62e793a90115502e03384a5089645fc2e7828f2813123431654078a8618a2298c0bd017614c29d4d3a90e7550167cc8f5ea80715e474d5401869a0ce29ffc48d26b94ff62bc84b2a7f71a9c29051bda26246f2803c52b200d48e60259238a5b70c2c07c4467a5b6119a9fcc49726a14fde1b39186a7eb04cc0c080f4a7e7129c0d980b4a7e3060404a53ef8a2207c296dc0170036069c0bb92daa7db12bc3f693511bc54fae18680f8a47309f491c53e98d321a542b453e783ee40629f2c7b310714f8e252844aa7c3041440d513da27a12ba9efc6930a411dd61ed82b282cb059409183010ee94f769dd842ea7b715443d753d99db23f549df53d7805644ca9eac4930f5d4f4e1ef86f2a3d3047412691e88a6314c43f353d18d8a0de29e7c6e5033214ac2ac53cd82ca0d9c9a453cb82d2345a9e4c7b5098a190a9e3c5931e0d4e3614b938ca78b09341174fe787ea3f9a864c4c3219247f29e1c22f005603f29e0c3f3277f0a5c16353bd81fa00ac11840cd819a1c3a871c17b21c52cbe2528b2e8f231e44816510b8662442a9ddc7d51f26182a774c59f1dd14ee69d68deca76f14ac0a54fe39fc605129dac2f305ee08ba9d0d3a1276718f45434293830e0252148c29105261d2a9d8c17d02b54ebe1f985549a4f15e42ba8d26a75b011c2cf8f06a7570f8415953a9907a4df2805c2c7032a402a9d3c7f523d54d962529364a27744ec30253a58b3e4e8e7c98604a677129c0dd933b02b93dc60b08f70a7434dfc22b939ca73f0a5c3174fe78d9e3f9c30347c58f8a20d2966c72b25994e762298e8ea7370fec2bb81d8a733166c3685397a3661fb2119c25d04654e56062815ca7270a5c80e4763824644040b080bb0ec5155e0cc852b0aad4e46295904b22014e3e0b29228a71b0fcc1b382c7251a1e729c5c7b70e954e262958dd8a70f1b945c15385861239c29c1c0c302f603da9c0c0c302fa44ca9bfc4a500ce112c2ec91aaa65714dc99551ab90e646ac8bf537d852e18b29bdc3fb05914de60b881d8a6ef0fdc0ec5375855e02cc1ee82e2908f211c9ba816d1b654dd64238d74a1af089c86b507f803641fa9b9c261061a08aa841c057210636329b8c1711c214dbe0c9932b031d06fe03181bea6db40b471d536b880e0f129b4c0651ffd4d9e0338873035a3ffa9b2c6970d32019c2275247834e05628a6c2750c6e16f4131914d04560bcc92353639bf605cc6bd5309808205ac1b39309011d4d8615781b10159491e82a9247055a0abc826935f8812099c1735247816202cc1708063248d4d76020935ba26212ba9acc697089d4c4e22f9312a6af124c8cb53559f164afa9a9c48b26a314ac3d7534f8456462416980b0a69b048c855800901b14d2e31b9216a65b098499653498a5606640a4534785f20bd40ad53458aea15e47575343815e06dc7ff534188a212ba99fc45123794cf625381bb015d4a0e0479283071d4cee01180aea673161c8d25337818605f4027830f01f948d62ba9234a66b118c999c4750c414cc627e865ea65f129c0d980b2a65b0c24115532b81860572994c45f08da1882993c3d90fc94c963428f18a09b3e6482653238d32045c19c514d8d2e4532990c1b704393fee24b8ffaa63f100c173531d89423fba98dc6e515654c66521862714c94a8602092a1260d4bce187822a9dd3011c7745067807e419a895c49922554a9e7a792a69e3f123c78f50bd854e42f2917c499245d4b9e24b920e9b37366c90445c5894e171294dc03725e5467624a919c9e730d0479c52018b024802911c035244542de01b90b6a29318dc8a45181869a4602821c275208502fe17880bea52b120c97351ad87ba4a6a1e6c3cd25291ace24a91ac87a70f4c359531788fa026a8c1c3412305410602890409e0f3c1c2175315894e07041f480b4a5330eac94c5211809a4842904c4812411471e1a891c6a2f71a048bd531388da187a988cab714fe1c0c55c530f9f1612ba986c70f0e4e01e207fc0ff04554c2e24d8f689f173e2c2175309a47a1cea957c2a7255d4c1e17682ef04dd4c1608681c49ddb127c77650ed8f0643b2981c49d1fdd4c061fd82c6a5ff0f6c15c52fda26247aa8a3c2f105de01048a39192a46f013c91b52fb89d2435297cc4191ecd4bde247841905e20bbc02c8457007612bc38e87f6802b1b8400a52f589022102796c04d1e594bce17882eb25e3048c06c52a18e364a82977c05d23a14bb6244845508854bae0bc836f03520552974c1ab0a6e05e40ab52e785060262972c47b0c7212ea971c29d1df94b8689884b0a5bf0a1c78152dd8fda3b2c3f78793052a219477252db82ae11ac05752d98efe1e52803c497200d3bb623d8eeca5af3f6403e52d5843a0b9a95fc48b257d218602c90b28da31c9443086d090db109443652d3832a02ba880c16122013f1e0bd8fc6a443164c91050b582c242d2968c05d2155487e90f884c9043094c92047e38fc620842d452cf893a12ea966c0750016083a814c2971df9) (ReplayFast.packedGroup 6 0x30f470b8fcb0eaa39c4147853f0082022c39b872b0e761c6c39987150b3646fc42582bd260e09ac136800b03f20d94838807702422174a1c910318fd1d56147853f04c6010404587370ea61cac39d871b0e661c542cd8593237e09c4a21822b04d60bec0058e9500ee048488194391b290516131804101161c542c987550eba39c40ca804101161ce43bb87370ea61cac39d871b0e6646fc38a85950b36212c15e8419028a06e40db9307217e1f6426b884b057a010420c8bfd192a0bf25fec0831932326c6d0804f01861e8c19c8065200240242e7924d1d211d7613187370ea61cac39d883d0e66010420c827128864864841822b05e60bec74a8da5180236843ae8db125ce173c800414582e2022c39b87530e561ccc764873b0e364c1c0a28c0b05fa376a3aac0410e2a164c8df808b0e663b2439b872b0ea606ec29f81950e761c6c2ca859b0832518ca2381bb0a7e098c138944321ca420c115940f0eaa0bec9a68bfd17fe35cca1b8d94a8c7010438a8593237e022c3998ec90e6e1cac3a98263037614fc0ca873b0e36166c15690e5288f39c40b8944700ba41c4a30c077024250e2a23c1452206373a872c53f04e2510c90c822b281e0bcc17d90e5269a30027e5d3ff1f9550e63ec880326ad50de02e93d520e2433217ec171092e1ebca068527106e1c943c487f909be048c838934d00fa016c17e8258a41f075c79b80889c2f50dc10193ff05ba483c704805d05ba308460e82bd0082106438a91bf0116166c2ca873b0e661cdc7c987d927aa1cac92684c51fd201dc2e9834704b2385c3c386070d9a1c92a1bd3ff05ba212c6f5520fa7fe30f416e920f092e50da907c04105ba022c39d883d241e385aa1bd1031c25483e033910327c6384c2e7920ea17f05b4091934d217e075274ac16d269905161b3826f001e0512651c041286d30f69ff8e95187a010442582bd288e328a996c6f51e714226a2187d121113a56020808b0e763e4ca1c8d65146209c48ac8e70987f123c3f787ed0fe23f4c765872b1fd604c40e590ae87271b3c1fb8392987b0af461e44ab8dc63a7c37e86ff15490b76a2782dd187e45fc99684ab1bbf115c2298e94987f513c16e932d09560a3c20c845708a630fc74a8ea9094a21cc033844b034e173c8038ddea26f167c81692d9226d51060d3815ca87b05e40f4539da7f21fb29c2c16b1bb14cb6a2784ab27fe3a928acc6cf0c0d12aea2784aaa03314ac80c44ab89560b7420c845722b24e74439917f00ce4f8c0d3828f0b9e401c6ec515989564564131845705ba30fc0208c991936114c74884a510e64d9c0d384090d4e04dc6ed836128824e1290cc2712659456625582dd08ae30fc8ac8e3b0b3e1814415880b1ff60a3c8bf939ca2b338f42cf84530c0a3a44415917f1dee0a3ca1e4c3fa20620bc2298c7c905f4cbc157858303664fa48a28065094e30fa255c2dd0956098c0208f070b2645642ca859b08324864372849728ca51841388e710d9e512c303882b105e3bdc405940d0f5e1f4ca108527085a137c3fc93070e4951861318d8d26c21bcc5a9521985ba12ac13180411e0e164c8ac93ff1d4145668a281b30b064cbc8ac801700ca4fa415782cd276a48628acd1450366160c253932f002e009403293e9055e08a41798c3fa2a641342049158909f502441e93a6895701042558f070b3e5184a328e3a895712ac16e8041228a06cc2c1932f00ca4fa41578f070b3e213c16a82cd1475213e0f881ef22a6057c61f884f187512ae25594629f57101c7d544ab80823c1c2cf82dd08324854439917f28c2069c0d8828f059e0b3424b86e50de63fec5c18839107a3df43d987f50c0e14ac38284ab1b6d5196245935ca8c70104783859f05ba485443981b10de651843728b52a8c34ffc71e545f8ae612aa16ed44f05b951760d590029d873b0c305545b84e20b7a16ed06b1ac2115c16e501ba036403a1f6cd8d108906a60d483eca8b3195436b545789aa008c224503180b240c29cbd39723d54f5e18793d6a8ab0e7c0ad42dda89e0b72a28c46b08c612ea16ed45105ba0104a1f8fcb909638ea16ed44f04c6080ca2882bd008250fc6519455080e09c416e828f1f954f5e9eb92369f9701647e58a2f0df24962a2ac041287e39c4a29c6cf1f955146a24944f8c764acaa26c59f27763bc2a25c6cf02e63e82a24d3ff1ac1071e1f381c6a8570a349af4c419a9e05cc6954c3d80823f044258c3d188250aaa23cfcb14621b3c1388e70a88b3f047ec90ae994f0a3c16e4ca39946329ca158fc0a88709c497954418d9e05ac7d05435880e50d2a1fc48f26b550f68168e3ca857126c02c87330e6e3b2c39580a1014650ac03b4ec380823b0aa1dd0b9108950e64258d3ca17f05cc06a837f00ee002c85f543789360a9c438c871011546568ca84aea86b09c41735433a85a19f42fd543183060c3c9eb542f8b821a04115542d8bf617e42c685cca857040c1ea82a910b950a61b3816b284f4a347b554258b8216c432f44eb826a13ac291542380ce11229cdc16303324e6aa10c68d0d1e18a29c0c30f270132269b28c88a83f059c044541d9f0a3faaa0dc16727f23daa96bc25325ae45ba2abc4970aad385670a859f1bd51f961b3928c8ebb36849fc8d7287370f641cd87e48e3f130c08281290e3e1d72a0cc4c30d5a)) (q (ReplayFast.packedGroup 6 0x3e4c9ea863b0eba3a1429293f91d1237248ac86e501863994559839d27610e46367839087330e64a3584a121be51b6569845300fa33eaa35ce3b21bf114c9d643999c0239f4250839915a711f478e49e384ee05fc98b47c587261f1430543999b2638bc9de89e31a16048c02e841b02da3e6c39987370e724f5439587530eee149403a824d040a02dc31d8399031627c21ccc4bf073215c486f49e38326048c9de860313c6340c0b78301051a2aee55d926115a5278e091805d02da3e6c4e0873724c21cac4f1807504123e5aa34c30103ee010c3ab874f0f061c6c3878211041640b413780bd0172165c2ce824f04aa0a94906546786920962562c6e51589518e0bd9016907720ec0eb5461834e02bca2ac46b02b951260b59446a393058c8e4808900224d4c3995447807e023aa1ec579096150e6487820912392d6e021816f28712c665998b1904122d6aa1cc30101b150de0fb826e9f0b3e14916540f8a5605a41b381f7247e345aa00c30104214c7e13c931ea77b4ef4669804319e94ef601f803d1af93afe0b983011d7e023a149c2770525462e04182af231544de05d814a837f129c0df4bb3808e44da5d8cbb317620ce29bcc0bb02d24eda407c765101e1562884c047221240b29b7c4a125c94d360d3943c9eaf192c7ab4c339b1e05ac6ba4c2f985e30cc19c532782c63762055c46b01560572985ce1928be387295ec16d1f2d482e04791859da240b21ccc15d02ae0e641d082e6a2bf18dc51d50e58dae0ef2838c2091e753fce0b68d9e9e4f193c79347bf8f7e39c27f8cd3702e2353a795c30f009e3caa7f4c05921550e461fb83909eb708ac83f945484b7098412d83389e5710bc216859309ae4ef238fc4892309091e8c58247067104ee651813b0e3e41aca24406f8416002403780d89c2b1fbc8f54dfd85be2ffe1918bfe980f08ac83f915728a9301651882d914e504ee09d8c0521ca016403e8c0720e2386a603c07d1b513016a27813b21ca01f40208419057a022c8df87330e6e1cac3e9842f0cde30146d1944500b246ec1a38c06980b072403e82bd0082022c8df87370fa610bc337872b0e661064a22805923760d1c6028c07a2be0332602cc05180e482a650c7d101a610b264ec49d096d30c675985f28277328c09d4bff86420aea0a2c34700b23da4050823702892a0633a86da8ffb030c0ba815a8f7f39dc2bc85731bf91d560fb93088d6709e430d86d5212d04ee09d86b30e3f1c7c020808b0e6e1f4c21787390eee1cec38d85930c6e1e2c0438d371ad61d546b38d4f0aee05c41fb9379032a27a43df82751a7e07dca288ff126dd1efe8ab861b16864c9c9b7478b893e16048b947558c6e09e45a7471f8c6e4aca359c0cb0eaa1acc6b091bf0082022c39b87d3085e19bc7e9872b0e661f646ad915b0e3d1ace6b091bf0082022c39b87d3085e19bc7e987ef0e56032c69b92bf0d66211427f805717fe2a023aacd610eaa07248df804101161cdc3e9842f0cde1cac39987d901961c7e6ad84891fd24bbc8cb83470e3d1d566b091bf09ae04cc263804101163f4c3f786b39ace122c8f785731ad5131e2c192bc83f7164c7f9413b8276439403e82bd008251148df84191f821ccc02c82030e6e1cac8dd87d3085e0d1c33781fb0e1e131c39d871b0196137c1a381fb0ffa1e2c12c823704d504ee872813b0c76032c03e8041288a3f0402c811d0e661cdc8df8ecb0fb21cac3e984d7237610bc1268593289e1efc85985f50b9e1acc3aa4c2d8b0212747ad47559d5a1d5474c47bf985a0d1c02c8def1862126c12780a30142051608183d51e5504ee872813b019601f40208419288a3f0402c87330e6e46fc765872b0fa646ec21783470cde1efc0a281211c7e093c103870f2616131c64e8ca109be1fe415587ac8f7f30b470a8c31241504ee065807d008210647e080590276451c75181c91962482a38bc7bf025104ee0658041288a3f0439b872b23760d1c3e9842f0e663b2c8df805900fa1064a1f8e3f1942327424d824f040e3da4050870f0556040c263813b0e2d49d60b18de2a34715e475851918b7a510a872c07d1ad1074e0e681d32061436614782e0a19718dc82a50bf893614ac0d091a2a0033b141364fcb82fa3fb27ddc6970d2617e274ac2f305ee08a270bc3eb0ac9369631d8ee098ff100c1724c3d843a4362605c17107252ffe03b8bfd820a200a03ec07d10bb18ec543475d8b0212fa3aac58125790bf62b884be83f30bcca0041d1a4ea0ce20a2c08b1fa61fbc3998ecb091e511409881d123c101f60208c3d1c2e1c5404587370e563f2c9ff814504c61d540fc8f5f0ea61cec38d87330b2a166c8df884b057a10643e087af098a0bf40b6812320e24a6c9a6807d0016017402d833d04de31fc12c86b523210bf68df84190082022c39987c10f5e131439b87530e561cec38d87150b2a166c2c9884b260e1d74a0682fd17fe432a17ec7d9057a510c7388e8f249a1a3c17e475d80823a4402e946083f3010438a859b0b2646fc425841903f20a3c045873b0e36219483841f9851e022c39b872b0e761c6c41e8733057a4c1c135826d001607e47dd8077024e048412c87891ea21d746d084970f5e149c26f475d851e0af4a218e7106ca21cc42e87c10c671a3434786328eab30f49ff8e171f96051425380b327fe) (ReplayFast.packedGroup 6 0x1c820fdc03b08a61cd2093c52b20964d2205ec59b0b2a433205cc03b08a6124c20d8f0723d6166c2ca87ef0fea1fb47be87930fa2449441e87d90c0e4c1c90e942128324d5a00ac0b91af607ec09380b9002a37b402e82a50072124c20d81f705fe192470d9295244e005c6138c2b1b6602f405d8e190e3a4162324c17f244e386a17fc0b9024e37b417f83011bf50bfe0fd812701720054152843d1c3618dc3248b34854b09ec70d420b88a24eb200ac0150172049c0fd8d7b08aa37b49d6820b1e063802105cded04ee11549d68e011bf607dc01c8301224e18143c282108173049c00a81fb16ba334405c40bd8c6e129c0df933d18464dd410e931f031902e605c8d9320c636a205cc45500ba106c01b90ab0e521c9c395877d0fb21fc497693570d1e174c69481f71fca1c4415282f1017a02e4259857509ea20243da82ff04aa082a7f2c793205935de0bf92269a5338bc8318e4499a300545ae812703f600ec9ea8d81109a49043f7824d0f2636a4816827b0c6e43625aec01508aa07ec00a812716ba33446c98cfda24e487a668d3d508a24eb46c04b5d80ba4ef23c4c5a10b324332093c1271af607ec0938f091c36005401b845503f609cc02582631d2a049c97a90371c0230ac3c48db3031a2d749e38cd096bb124c20d8e19273a4c2a3c4d2f51c02098c13990371e1205fc6fd8f070b26363499e8e191c3a39bc36e85890ae62d72093ccfd03f63c246d4801508aa33f40fd92f5040647ac3f787ed0fe21f6439592ed26ae174c6c987d108aa017415e803b243a47442179241024e166c12c8d770f1133f600a8ce780ba11549904c738fe247aa00ac0151c210e4e0fb936c802b367c00a839303f600dc09184531576405c78192111d6e057c13b84d70b2639c471d830101c21d5c3c190c0802b0e4c0fd8ce71576405c781815f04f609dc73880370246005471f830103ee3adc2c982110f021b8463940159ce2106c71d8301024600dc02e81f7002a0bc4639805d0926106c3a794690fb21a3c2214ce78726336e214807b9c76325c03d4c7381c2135c9084abb98e638b21c9cd9f03f64bd41c984531cf90e4e0fd8f091d4607ec97a8e7d006e4f1c6cf8e1103f6098c02582731b1a08b40fa822b05f63a540fd8f091d4607ec249841b1082117c058828f206e325c1c9933d184648640c6439382be3a841c993911ce205fc6ec439384d61e5c7f283931d4907ee55d81fb1a352f162b585070add07ee0fd8abb28d638420fdcabb1b3e336c0b68123157607ec7cd87370ea62f1467385c31cf9339e01a8e7d04c6014c21c84d701c20bec11582711ce2512c7524bc583f62aec73e8c9719262f147514cdb95763842668d2191b1a308a667c03500ee3f648974c23894e448a55dcc0122722aea600d13919e12f1613a8ff2851b170c2fd41fb851a07ec5e28d7f1bd60e6467c4bc5892611446f48cd119ce0174855872b0fe250f467e41fb851a10a40fd807b184630041cc8bc483f7333c94d828d03f611449d6805d08a2124c66d90ab0e561fc4a1e8d2883f718dc228804723d649043f787ed049a1f443ec842f03f64bb2a3ac05d08a21fbc3f687f10fa21f64395842f25da01e42c985cf049a17ca9eac05d08a24ef6855872b2779333e94d828d08a207dc02e8ccf008e106c8f587ef0fda1fc43e8872b019a48729dec7f11099456e22880470e6b1cd48ad529b851a114402391bc9bd31144249935c851b0a3471d845500ba44e46688ce7024600dc6f48076a273115481dc49315793fce81d92c0957b00d49ad428d851a2af46788fa188aa00e48de4abd80722af26f4c45519a71cac3f893fd1a492af6a368abb88aa01748f587f10e5642ac66b428d9c220a3468d480f83324404295880e8f8b05bc18086cf0f890a366cf8cd31fe60174091828d157609e496086370b76135c01c808f0e6e1cac3a9807501c2093410485fb0a2e2af255dcff30072023c39b87530836017439981230e5601d410280bd25361cec41e8ea30926106c9ea8fa11f2e508433486ad0412165c39280e10ff21372146c1231fe600e4738819306022aec911873b0e6e1e0c3a98b5b01c2003c26b82110b2610cc23f828c8c930c6c34290c706360c4c1a785f30c920c8c2ed4d7da86e0d8c0ae4cf588fe16ec31b92c109c61aca669ccd31c5a35f46f4913919e9334e9de805d18e61154a3a8cd319d6048c03b872b0fe24ff46885475a77a51b622a91bc98e731cc03d513988aa44e2990d0ab18631cc48f5439988a644e2150c6e51a1901ee1cc8e7d054201ec02490fd1d4501ee7088ea3090609ec04d809902be005c618817f1bb20174229841b1b3e011c09180bb03ee1c3c393874f0f9e01ec06c8209085d30c6738818d08a610f46cf81f706023bac2c98c930c6e432c990861d268617f413386a718614db605d83670e261e54a1b46b58e3651ba150ce7d1a3638449508107992a017422980470926106c0fb91bf01161cec39987370e361f643d7870f0e561f4c9b6943708864d5c262810700ee10bc15282a10d6a174409385a11da951ae22991391b3d005600a8b5aa6430b8c17080ad07ba4c821ccc39928d638ec250946ca8e7030c9d8547183ee3e4c3c1871b0c1208441c29436a8df0d9ca1b546ba1be0e661cc8e2f1cfa12845698d0b0072106c045873b0e66)))) (q (q (q (ReplayFast.packedGroup 6 0x2aee22b845518d920264048abb18ad2b0e180836714ad2aee17a8abb0eb632aa55dc329065a2b0c0e1910315752b0e4398abb89522aea404cc5709520ca4196853f1012070c4398abb80f6321245cc0352391202662b880911722f2455d8c0302f63c342319346957715d429f84a9063e0cb40658123027216244e848b98aea122c01a8f86901315d4245853f010612a432b8329063e0cb422a8457190a31dc21191f700ce3e8c1ba8051009a02fc09c8c03179232bc0918f9b02da4b0439987390a0e1ddc56188b927b6075a3adc53726751c2629b815c85270a0c956413584f2098c2de934b076e08aa05fc0150eb602fc09a8d130e120a4a385c1631ba11c2605c85930b8638d4275cf9522dd0a4e2c68e788023058c008413580ce21143ad80bf09d604d4693922d0fde3df4384413580ce211403384a50896176405c85c30bbe04d49a2922d0fde3f4c7f5916f02c636e209ac4a52846140c27484230106019c0288fa326ca030c14981351f5a148c0af85710e1513ae03388450eb602fc27588091a162f243f787d10196106422b803b243a10bc26b85950b362aec67284a52846140c03393e30bb24d941498135094a508c281806727c617649b282930d4e16242914abb891a1fd441e94210fda4d4c8d98bcf2199202691a91eb08ae3432275c067108a13aa385d41d245913ae01a913109d5163622b807c89d71234257943d246a115c74540bf802a02fc74740119d924fe400890d28403030c1b893b0817f346c0338845006a1d6c05f8201264e1c2c0444201894a019c22584e900a210e42c684230106030c1008030817f00d43ad8603090a02fc99380890e66202475040bf806a022c649873b1f26162403393e30bb24d9425294230a060a4c35384fd0bae030c211808309d6197c29d84770d8a4ec405f8e709013376476493f9083200448698dc68eb71d6c00a88091a26365c2468f9b1fa61fbca1e8e9a8eb7019c422875b1012019c252848d0896173c55d8cd9246a49743728cdc957700d455d913124592aee2ba8da68eb7019c42288091576019c252848d0896173c693922d0fea20f43ad4abb80ce3e6c7e987ef245a21149a248099b3e346c40480151d1d2026404849700ce2114750480980ce129422585cf1f361ce43bb873b107a05b409186290c5a0a3c7af819503ae075437f8ea48f13115c24684af0fea20f403e806727c6440c2e7875b9a4218a439ac6e51a490a4e6d88339055e02d200ac75b002a447c3ad8015009243f403d8e1b0f12115403d829327723802149c78908aa1d6c00a8049052601ec249841b206e210413982631d2a057c0bd84611c0230ac6fd8db3007648a4783852b0b261cd470c47b58c0e3e4c3fa884c8eb701ec00a80cb0f1233c401a845500ba124c20d8f4901161ccc39b8fd30fb21cac3f7935700ee12b408283470f5e04a426485410eb6200427a478980f638423a8c75122b11c2e39d8f930e1318142c980b8854b0fdc385410788a201f203dc107002a447c0838015009243f4149807b054a3a1c34dce6508aa47ac3f78f7d22b23a22152c07b1cf9041e083913905490bfe01a92fc854b0a9400a90c5002a041c17f82a4831f030c0c742ff8172164c90f8d228173014405c42a580f6041c89c8d0a824f058c6e44107802a01ec0838127218a2aea093c04f04ea10f43da410780f6005408381271a3600d402e84930836022c39d87330e361ebc2928e3b03ee50dc3878363016e050c9d88dd8824f39f413185c32885041e03d80151ce2041c55d8d1b1d46488c39d80351f2601448ac8e4128e2164c05c41079ce201ec00a8d1b24461cec7c980bf25f63a0205fd1591d4902e6274843880f7005405c807b017b0124149407b8172005403d80bd017e07ec01d845319f6041c21787d318e5041e31b82790076114c2c9861b0d9634942bc93fd0fde1fd43f694750f2620343ec869b205a4bb43138708817f02f422980bf22b601f472240bf88a633ec9d68d22817b00ec22991eb04c642243f7407b817210a400a807b017a098c8c840bd88a6346c03e8ea2817300540658107009243f415280bd017e02e473a40bf88a6032c249841b017239146568cb10e42378c05f8fc71d5902f602490fd08a6032c249841b206e2104139815f02f61184093803b18d2319473a8dc523d61fbc3e880bd0f65049e01d84530196124c20d80b9195e32cc6f1836704c6049c75681bf05fe3ac42c98f8b27f90a9608380151ce20a9466d4735837e0bfa152c84108c240dc0bd82731e1200ec22984930836325c6498ea31bb24e3c29582631d4206fc9e382fe820f0054152810703f6341c22980cb0926106c67d8bcb178e1c8467280bf1a42129c0dd853726560d8c78594370ad61c6c2b887f523dd1c8601d8720817f07dc01d845300ba124c20d9355257e16842cc87ef0fda1f443d987110fb2503490e84c526ae190c27980be820f017420d8e711a364dc48a381071c750a9600a82a503f6032c21e87890e6a013c3dac2630c6e16f411681ff03fa176c2fa478984ea1cd605c8d22854b080c22980150196124c20d8e711a3601f49b882a48e430d9ca1b87950e361f4c3d8921d0f1210ba324c2631d290bfe253804f26e608b46c6907f03fa462c87340bda43a02f421742a59ece464c7b287330cde1f6422193570ba2) (ReplayFast.packedGroup 6 0x46462748fdca31710140f942018a760802066c037019945b614a8870a2b705fc3e64f0d830e3c328a8c1bb0ad5110626b8440a29f05fc933438f86ce4a343de838ea28f065c88c485b820648cc42d4307867e03541835135809e0c3c118410f821a043c05751318dea29f2268c4ab155104462fe859081cf04440a780e709a144be05883e7015d17262e48053045944b62529366a247012c8b64d9d80b24aea3b6c76d0f363672873c6df18e1436689a92ec899f454c0da84cf200542de1ec86c8a11341ac36f872105ba02345ef400797ce123c17c91c10fde001c8448c0c979f1c8430186df0cae193417a82f3080e09c4872408d80a6098c5e740079fa6123c045808d000e057c8a850899fa6022c003914e828f1d940a34cd189023c3a390ccd10e4231da83ec2f305f23d6282cd1eb0fde4d6c3c98fc5800a3b62390ccaf0e42115c9ff8fc520b22f2436f90a50302061456150598dbe2f240bb90a49f1714dc17a82f91f153f16179886584ea098c2de822a8e4332bc390905910ca164c22b803b1f8a10bc8448f6f176d41662de886585ee0bcc85b804f17ee08c412682810dbe115c01d9241248641645f08bc118a6519483e88651916015c14793f2a0b3490c81c905917b542de85b845700763f145db91bd287e519461d8bd92206312285bc0471f8a115c844d2fd1772094c82cc29710c93f1636f8bfb85e60be402493f497ef0bdc179804f045d2fce2418f0e90cb0b143cf87a10f261cac43280788e43115c7e28caf21b200ec3908bf321120cac19482b308ae106436f82f705e62ee45e0848d23d616f414b92410fde1fd43f687b3049a20f43ec822f0c5e4d5c00b854d27e62f425f9c4570076416485b472186560ca41598caf21b2115c01d86df0cae0bcc2338f09265e0dd424684af0fde1fb43f887d10fb21cac21690c117f64bb4977868f0e42035498c472188320ba45fa8bf30e422fda86cc32b2356115c7e2c48d23d61fb47658fc517cd434e22b90cda3d644fc80a50c1830a489a85bcbb9178220845db508988ae416602091bd1909412e1298efca073020c17b82f9084649da7d6d08d0fdd319e787809702ee2b0e6228c0d18ce2b0c6014bfb98c630ec5fd8ac318110eee17a82f304ee0eea668ccd1258e32ba1ddc40707753e9613c919e9f1706ac0ae406f801601ba7b3c2f505f2069c0bc815499a301346688bc89ecb3f541624ac385ea0bcc5614f6385ea0be4a304cd199a200cc0458fd30fde2cd400b8f63091612c42b98cb69ec721146554f3b8a1217ea668c03325f91b7e36f8cd10fde3f4c7e04ee989d203f2694c48f25ba12c2668cc27091a33421dec27f077933462588579196d32c601d9474983311fc2dd86188dbf1b7c5e44a1180c2305a404c48910be3b2c3f693408e13018481746df8e12202436f8a111e760a0c15e84a9183230dc22b93a11a51306640486df0e12284479d8283063e0cac15e8269065a094c6688c19142e3ba465881389dd30bcc17c89c302462fe4024818701e933460fb8253057a12a4195832908ae4e8477482b119a22fba79dc31f06561c2415e86df04d22f746224d2997b2472c60bc29522ed2f761298a0c948b115c9d64a118e121b7c15e8329063e102c19582691422305c61a8253142a284e1fd8e7694231c2436f831f06560af413482f505e629141f98c1504a628441bf8a12948b1c2436f82bd06520c7c205832b04d228541298c448dbf1c2415e8329063e34a420588090cae19347848a4518321b7c62f4a459e121c2415e84a906560ca49d082b10102012c79d8fa31e12015c69484570e120af425493a106520c7c2058f6305ea0bcc5218a45148e0dfc8bb8bdc9ec70af4194831f0816195c326829517ae1b7c5ee4f3b8e120af4194831f1a52102c404832b084611a40138abb1e760a047b182b11eca108c17a82f311162224447888506fe0afc631803b24813d965ef8c6d091e4b744264f638e120af425493a10162306462f828f275d3cee0258fa5013134a602582f305ee09f411482310bda17ac1be820305e62abc79d8a6090130bdc179804d1a52202413e85c3046131960bf8c649de73b148164809984e1d3c38482bd1a522024779831f065609a4384832d063e34a4404813904a6270c0918c029e93048c4e14ef3865a0c7c09c8709182a2fd40918ef300ce339c61d4ef3857a0cac1948bd905620a544e34809830e2022707c455215534a663390650e12309c15e8329063e102c32b864d0dbf0fcc36f8d2785ea0bcc52cca5914ce0e1453e4cdd9de6399a668c295141d202627490388e1320243848c268e9f0204210804d1f451c265f38709032e1d3c0b18f628e1330343a78c6502be33443998ecb00b21c247b14cd182be02323a7c74f1d96334424780590e1204c23a7cbc919a21c9c3a78c6902be30340bd817f00b2300c63390ab024600dc22b8c7724223f3426b8c450602038266dc0d514c533660fb8043280133465e48cd1091e336476590f699b31c9c02c8123216e474426b921118ed33466018197091e04c476587ed19624ff465b4cb188ae447c63b464984e6012c3244cad832e3d8a639cbe7033e32aa634cc0d18cb0ca419682f505f2055489693468e1342cc0ca82f505f230343848caa979f0bdc1798e0e96bb115c09d48099012309a59ac4551909)) (q (ReplayFast.packedGroup 6 0x19662b98295149503260af865924c203240fd91b10096025c04a845f08c2085c059803100ae280c54f8ad516062b8c7e48d4e960746e46ec4ae394062b8c6f08de515e715cc6944ae39406118c22f81691cee39cc93b857314092b566ba8d9f1b4e34ac295848f204d2a7e7268d8902d23702505ce4d1b1205cc6804a0388be118c2b544d589aa2a7c505854714052b3e7e18e72958f39dc73985731ce12a7e2a4854b153d102e1a881cd08152a5e0e6835107b6102e2058af303f1038e0ef83dd038503261a880e30191228637d8b0890fb2be457d88598dea2bf23dfc1fd04591966042808103f72b8c6c78dc502ce341a0e6c1cd03f62282222cdd91ce205ac68d41fb85b221f20e6c351088a0c5c0998ac903f60b6416a8351088a3c647c8903704060c5c16d82bd21d60fbc31d91ad23ea4aac1ef86590a2214642f485e30ad215b46c6844d13be28dc4fd81cd180919665068a29147a28cc11b94670692199442c45f9802a33b2222c1fb0d0a111407782d901d6025456491ad255604cc7da89de888b0b6c16a82d9159243ac1a892610cb246b42b690371b1a41fc0aa80ad13be2b8c73284450276341a222ce6508ae18ec73842d7843a17ea0fdc1fb0d0a43ac2fc926101de10e4075867b0d02191456482f30bf60b5c10e861b012a30cc8ee844484bf127412f45f983f619ec2fc465983c604e20fdc351062e04cc0fd45f984c617ec2fc82231cde0b8226acaa9152e154c50241cd839a3d343df8d7102d6115c6d644858b7a17ea0fdd23f23ea0f6c1a88f1903f617ec11182e0888b1b747448b0303ff39943678e8683f72b247c891f506a20c5c199832f07be0f6c91f8445186646b495580e301de3c64875811d0a221464563856903f609d417041fb87be0cbc19982f30dba121422f846b08da10d426a81ff0b6250442c885d700da469470c8e971d4234840fd8e84890b0f7c1978333090a119421a84b70cb23ab46908e8521ae01f232cc32f088e175c2ef8ace890b0bcc2428435096e3cf432c8acf0446177c56a844721af3a5c2298e84959f17d42ed91f71ace3a846908e8508ae2b3a79ec477084e1352242c46309aa16c42b684bf090911161a8831701c603bc7c88f1921d60bcc89190a704e6118423184650dba111428884d503fe3cf2222cf1905e617ec2fc8fdf21ae16c422284d4a47f0d441318f1889ab1354364865e9fdb1a541ef81f89cdf0f6c34b824903f130ce1ee840125563ed257ac0eb02712bce3228133062d2b8e5718cd702d23392571c1731865032618b864b01912b8656e8ae10df62b8a567c03528892b261ec91f503be078c91f83d915923fb420a4ac988d611c47374ac7958e2b24579855315f92b262a5854915e92b1e5648ac70a8e2b3a8edc06523b54c9603282ad015948fe1a883d9062e191c1bb50d7a1ae4c928d8c04b235130fe01a8c3e9cdf118c9d84e499d961ebc0508525236138e68a993fa9bcf067c5c84dbb854e49626b6c48f0f9e1f4c76587d90fe244648f185490959350635f86ec9a6311f46d24213807201d2106c213000a0832384d26b009243f49dc93c71cde1c243678d31244a350431d849f234d35067578e4706ce4f340fb923e9a634f1c9dc87090d9e11f49398de48e134f1c02490fd08fa49cc04b815f277249ac73792251e3a1274250849f0e12003c0fb8dbb1a8238e47bb8e488e13128424f87091a624f540cb8d6c9a63379c0cf8d308e131274250848727b637543848d30a7b7127c75693d586ce48fc9e64e6f9cde386a9e3c0bd24d637ec05e847d24e637149128e2903ee18ec9678e691e3a1d7424384a11ce6353c0cc87088f33389c1b38db48cb31964329853c8c1307dc304879904dd4ef632386530b9920b6250882d09812c3e1538b0e8e130a9c384425f8bf617c412f85daa773012405e90fd0dba18ec55852b9830e4ae29d8c41506ee030c29d90e0a75f0cbc1908268a11f11f48f64cd58fa23352763d08f1d8e477a9c7c5830a6e51729b8c47923d93b5e0828ed68223175c088536d88fa498a9b3c63525654d2e231911d8842447486d52b989060a0c95c519f869e4a5a5d3c21b218d2e8e8cf8ba3174e2e0a9a4d2bf227e42ca986c41b00ba11549865347a16644fc91a4edb8072094c76d533b82da363a8cfc6e3233d2dee37e8b7aa65700f4a0f407b839201ea411c41b10451d8e01b8762a42709c4909512da6ca44b26cdc17b1b354c9e20d91249d7b126c75e43bb830a0eea87fc0c321fd19ce0b68c26860f19cc183531f84ea4d2a60fc6df183d327e3908c9e8aab180c2aa4631894618c2102c0430409438604290e08fc301143f0525d892e497298cd1d71e4202ca985c73323254bf631d875ca3ff127c2c091fea5db05dc8d4500584a600d48b78ec10e6e002c8024f77854e3dda95dc1a710e54a6e09984e9098d47be02c82a7239d45062478059228247ba94ac5491ce54a362318566a4ef06540d0856b1ce549960029112a467115c15391768e6312bc39890aea453060481b5223802e4b1a8c8c50723ed445623686189cdb01448c84b9388f249925c8c49b22291d16736874496eb2e445ba86f9172547266df8e550342350a8d9d12f056546ae1ed83e703e1467e5d1919f174f1bf45d3519f8dea2e025d3c703174d2dee37a86fb16f51f5e02087d70861) (ReplayFast.packedGroup 6 0x28741a486610d411a8e1e8864114362a6c54e83490e021a8a064c9eb13ba27d406489f313ca3f6c40f8a9e90cf01047b7843090a3109421084ec900b1b2443640e3818e0e9c10f80e30bd628ea2b0c6f5144d138642884e081c7031c1d383a901c6277a0c4c3db05aa104a071c0c7074e0eac51f80e30ee2031c1d38a3c81c7031c1d38395145a062406383a7141a1abc33580c706fa038c1b687b910aa13861a486a081c7031c1d3837d01c6138452040e3818e0e9c1a880e313f5062628a8771018e0e9c1ca8b1716ae2cf41a486af0ac22d6437a81888ac314540638395074e2cf4176877116ae1a2c1be83511fda143c071823516aa2c341e8836d02124e2a0c4c515018e0e541d38b3d0ee22d5c33081cd0312219a071c3df03ce15841ba80e3040204e234fc6610d3e3f6a385ce0b0e16344a26ec4dd1a151ede4238ce519ae05846784771843e17a406383a714751dbe22b8d0a8483129c374421f843e145c1204641821215240d187710ede20143db84f50c820db2120c0c7074e28f451c83ab147e087c1ca837d0a2a090244dc701146d188e24784572061186e6918d0b0b3e33ea270c66b0d5e0d2437a928a89bb364c0b68e0089ab49d470d425d88a601f210fc25d043e031c1d3839507560df41a881e7147a28c451c8a3f1466198c21584d50dea290451d850f1e6628d416d84c3141a13741a48f5110a61a8212ec21f018e0e9c1ca83ab06fa28f451c8a3f048328dc3808241103e188a10fc0c7074e0ea41ca83510d2619ec10f81390632077c1ff856d03f2097483f8155146228e451689df146627ec215813d1b91087e06383ab0a22087c1d38395019603bc1878439146228d451c8a3f145a28cc34884c30cd20bb4357842b09c238bc74387f90b2e1c922e4c32f0825135651f8a3d048219a47f0443b88fa02721ebca3f147a29044fd8a370dea0f5a120ca3f145a28f43308fda847f17ec12085f0843f087c7f680c707560e9c99a83a9072a08fc0f381df07fe05642e481f90d261a6426a8c13197e276c44d423f86a204e407880ef047e031c1ca83ab074e4cd4a39830f2572087c7f693290c360ea408e8aa104d218d420983dd07b602cc56485c9159610ec6f68e3b1b7222e4721443b93be049c21d8a1708ae094c72c4acb9a022f7467d4ac99ef61622550c0c7074e0eac550421f818e0eac1d3821f154318dc30d4a4b866e4da2093c1271c01286669281671b55276e46688d7027a27b438089f491af29c43808a6a919b28143808a08913727cc537813d140d21ae4f688698e0227ca398c46108e6188210fc0c7074e0eac994821f00d61764225443b807e4b5c6a38f8d1cb108fe23f843a843f031c1d38351065e104c10f823f0f7e04cc06383a7238e0d4420981df075621a418c864b0c8e19ec37785c90a0a146a374c065015d17269948a03266615aa11fc351065e031c1d583a70826077c10f9329023a005c019801d015e08fc2e482b5049649e42e7861b0c6a1ba473c90d91cf91ba637487311d1e114c3ef4731891a115c86c87311ab51ba672b90d91cb108fe06380ef0752489c8e3886a843f0cbc06383ab074e186c11f80ef043e1ba48e390c110d74b0402a423f847e09748e3423f818e0eac1d3861b065e0ea49569329047a08fc43582db07de04741798439049a0cbc19b82330c6a226c4668d011cb2233e246845726b923364668ccb19f6346c02c90a923a123360208cf70115226e7178e532052342a435c0b503be1ba2434c1e708251ba616d835108250f5e355854b07ae1ba21b6c3d106d91a7e34f886690b3152c1eb9292839b0e1c7ed40c7839a031c1a88f048d3b235c44d80308817233446780308313215495240c7839a031c5508f4a819327ac33289f2818f031c52581890192102c1ee8fed159243ac1a88add222e2b8c566885915be2b2c5808aef15fe2bdc2a5886b0d3921665668ae3018e292c0c480c908160f747f68ac921d6276c4348ae114322a5c42c8af890d343ac06480c714960624566886913b7198c3378af090d343ac5648fed08160f7406480c7149606245718acd10d227944ed89f30d3a27da434caed0cde276c4344a199612286457d869d1609172e23f85ca959b0d440e68acc95c70734505469d8df61a7256ec0c9018e292c0c489de95ab27d44fb86f513e52b3633d8317154304cc208486b8cca19ac58243d390d60f4a0c4c1e303112a7e1a491d894970d44525917b252e429c36e4a4b8192102c1ee8fed039a10440f181e706a204cc9308317009619ec04b8a0313da27d45258a978e021bdc5834a4b93b63aba50fce7108aa398a50ccafb159a152c58440c788160f740e68ac9018e118c50c8158818f07340638a1983c6104250bca1f143210ac50b40c7839a282c20583dd01923fb406389db93da276c2a589f6818f2b2420583dd02b205541a892ab062e1a1433d90eb018e14ec19982f324c22ce47a5918d019247744f989ed13ea1c04745486995f22b7457e869d8d3a21a41e940c9839a0324505c1e708211966241861881930734208815f08160f741998a971fda073456490eb06a20bcc0999261062e1a14064815502b2433c8c6801b004611ac2319079012e282c25c8a4b1b3e369c69586591b55292e54f8c4102e6292a54fcd211a4a342c68d85731541292e73b8e731ce2))) (q (q (ReplayFast.packedGroup 6 0x45fc6088c090916106c22a87af232e15047c3400798ae277c0038c931f161904844803508b202243998ecb20ae2f9a22cc2f505f2057c0aa8195188a2f9c655916f1d9a3672003cc5713be1904649800702be0bcc17c8c0d02ce300c0288ee8800f315c320803501121cec399883d08b2315c3208b35000d11667648ecb08b22f9c6558eff181911662c188452536015c6018be7181a126c22c81951fed277e36f8c9291530a9c528479185ea0be4a2046418c821e445e448358dca203a3c8c10106520cb417a82f9009a120464987091e06025c13b87510b0e47b40c684bb28a212840e2815c8ea3040425f46418dbe2f24026848107761924633460193ca2cba155c19f161d08560f080ae8203085431d8215020218dc64f410182020aac3008641106a1e444ef87511152281c4fc8bc0940f0854301864d0cae1d441be86d902020bd4179917f05aa0b3c59649f980723ec43678cb69153312ca298bb68ea3277c41a86df055608540808603115230ec61a917f080e0b3c3a848a993be20d424681011152318c8bf8b2f051e27962e7925e9153277c10a81010c02190441a8791091a1b7c19486570dde180c2038f670ea20b3c8bf932f191e2f046048c8b0dca14ac8b788a920ed277e320845510691e4622a879090d7010c1c94835842a18ec6494641842a040431d82ab0c0220d43208c928ea3195c32682f505e64392320c7510f22190241ac21502020ca432b86ef05ea0bcc8bf8b2f05a60b5416785e30bba2c5459d8b3116862d4c5a88b4d04120dfc37e8f388f23013481c8c848ea3106c36f832b06520c7c1968c450072017417f8bc90776119c6688c6b181a0e4c60146018556085431d86010ea231dc22993ad18891d4663e8c6d18762aec9d6460185560854080863b0c06195c32682f505e645fc14782d5059e439430186570c9a0bd417986d9165a39c461a8c5f08ae1e42155c215020218ec1798649011a098c15587510c0245fc167822b105b177459746018c020b745e04751842a18ec324808d02020aac13182f3087a124c30082dd17862aec01d8f070b2608ac5ea82cf1f564cbc5e88bbb0ea2517a300cc7115761802320c2ff1781180617f8bbc855702fc60f4101842a18ec649821502020aac36f864917f60eec39086030952195c32682f30db218043208c7b17f230dc36792448c031c84300859f186a312c8ac84571f264e9a300c03b0e42115c78342ab842a040439086010556181441a8f930e7a1fd48b791eb08ae2ef2155c1010e420854300859f05562ef2300c7210dbe180416e874f975a197602c923282030854080808d1889040608082aba2de1cec38d900f17cd04060808be70e423adc2c9901a820304042468bad00b22f5484687410fde20e4050922d032a15c42b98ff717a10406390832b05d20cb4036874f175a2ea45e0921f0072473442690d90836490422a859d0b2e1fbc11c8255040e45dc7c68f7d224a1c4415581010c0e1ab42658ed48c032ef48448c36842b21ac31a82148abb0acc9974215842a32ba220c03508a611048df4215842a21ac194832b0566157462b84c1002e2f247e0873b1f263e743028593052e0bdc1798a29058a4f14144455d90d60854041865b0cae0cac194847d05661804416821510d61284194832b056602cc26080172352054c32b865d0a7a1574435847d234a08523b8c03513be022a10ac21518ad0db67ca8fc0842b2f9c14b821510d618d43b882c7058a094c80a87410e8e3f4c7be883d1f8231144f28ebd13f22f54418836c93f31be430349e599822f4c1fa804b1cea09f474a47718f3a3b2c80a462588fa49a210ac86b0bca17ac31a89e525960bcc10a849d08964624312877104fa27e23b8c77118b9189643585e50bde18d410a849d0896015c126832b06520ae431249ff853a126c93746258652195c3778297058a294c5278a550f3e18947be926f17de2fc437a8606842b21ac4f292cb06560ca415c832d05f201b44ff8297110a220410a8a2893ff0cac196806d05f22f6c6278c5313f2114c15380811256085459449f997b6313c6518bb893cb0cac18f826893bf3f64a0949db8c261bd44b548d788ae490a466c58b104a20442d448b987ea0b1a435c86b1925226e77b927a90d71c84301863c903f3f5416147b98c0a3dfc77247719cc2195c3268329063e0bd4179840d0db23134367821f1a4d1a8e45586a18dfa229234fcec5239d1996302882b106a3bdc39e92650115190687383bb18bd0f5e0c2901686db012c9da434984a644ea110c48f22d9087e531837f14e107362b183eb022e0dd432a850481e30f5408187ac81df1e4c0fb87b30e22050c13740e388ae3e32064caa5154e1bd455440c7818e0e9c1d48351019204e407880e30ee20e541d58a3313be28fc5168a3d07ae19947f081cc8193087c06383a707520d440649239012a03bc79240c9818e077c0718771043e04cc1a4850b07560e9c1ca83a907fe08841be80c906da0f5e51f889b14790db60e48a191bca46340ac8fb907ad0326064886b13e90d2610f81330442031c0ef81c901c61dc41d383a9072a0eac1be89df069229ac5378a6913fe235c2a48a191bca4634757434986da27e45038a09119a0d2434f436d827a0f44350864106da2a9a350ca9d06db1abc09e836d0f7221543518aa5154e) (ReplayFast.packedGroup 6 0x884675816119bd2b06429918295770d341d3840c954b1a5c1248338954311e48d24a9fa02a0a7424d90f8902b0fd49ec463f87e605c48e145ab852a00168b68005000209ac7628ee48b4f169c31f85aa87a70f4c40a49f9a72637b21a5c34b10b527964fc89e4953b1a649ef4a9b88d6118c25c4a85852e3fea538c1f5278929be0d981ec94d7123c9704a69a33245ba531c573245929562b992e0947320e47fd400d9d961ebc0069110946b18d425f4a33a09a454c8c54a1d8d321a5c22344418c6a12748b8422182ce28741108dd902da36cc01e8a331a5e12845c98dc90b0e022c220937f1ba128ce02c8167143a370401e808b1d9a444250ec22102ce376431d816d02ce36cc11092b31bb108860b3816d1b6600f40af8a1d08aa37445198dc101161cec41e82211a5e2cbc2e7848d26f928ce6078c0d01163f4c3f7922d0ae241ec34f8d2e943b059c01e816d1b662874a1f8d2e943b46f49ad8dd1091648546f04a1b8b9e2cba50ccb9f17421c0c5be4a1788f63b7a504c32506420712182c0d70609281e1a88af493f327e45a486f5168d27e637e86f916bd27965b18b4b0e062d824efc18724cd037e18080430c0a1d6406f414182821eba4e6c27f22691eee36986d510d90c5e34083168ee705fc13b8f2c83470f447bc81a30ee61eea454c479086522363e987f12381133e267852090e316047764847854e43ea34fc48f054e21c400280010d3e09aa3eac4791b491f2e129926c8f8f11547fc4791854e3bcc8e7474fa026069c0ba846b20191b7e8da91de828f477c0d0852b0176051c3a0444388f618d42dc84430c3d19ce3398ae715d21bec57246738ce62c1c37f8af88ce71bf43838afc8cb744bc0e146419eca49ea2fdc7ef0b3b1e4c93d45418b264422237c479086d11667e2808a88871b4c32f43cf8096025a1ddc30f009e4f0a1a9c3530cf603fc8634307860e3cbc8bc43b78a6a1592196c3b71e69031e0638357025e3cca17cc67b250905460a88f82823319ec1a983188227046408942f787561032085c10b018d0bd600382cb80da31da155c3b10db5097e229813a8397114c221408d89261faa036c08d00da1c84649408d82024acc046409184f64152046c06d18ae0244250808c812301b462b832b06520c7c1968091093e12740e281cb191a2fbc6178cbd08a60b2a0e5c329093e127422f810106560c7c77381cb04be2eb413d809b05c63d4c989425f86520cb40e2810104be114c15542cb833e2802155c2a716d1097e0808c8b0556306a0e5c13b08a641ac5f0409180da315c046d2e5195d01b604682cb08fa040496783cf011a315c165810108fa4b3c003865b0c9a180c91285cd0e1200ec040832b063e0cb417a806d25663c7409c84bf090e11a412f85db1f46144c2fa824d146202446138be7166e47740e589cc85eb023462b8d310597315c165807d17910b2e1e7808d093a040432b8329059613fc19d858108c61bbc2b242cb9956040422c82cb0c06001c62b865b0cae1934194831f05ee0cb417982f50b9a098c114804f02720dd46138c03196e048c56242f58596315c1799203188a167c51c42cb85ea001c32d864d0c060b2c2e682251792114c642903919462f9a17acc57000e196c326860305961734138859300fa2eec01d83bb27b90b2e62b82cb04c609c45fb832d063e116409c846f020217ec04684bf28a2116417a82f90a26064c0ad884723b911be0808329063e2ed45dd8baf02462f5420783f715811166046810125650b2e046810125660b2a1fec49b0fd50b2e62b82cb07fa0f3c03e43fd976e2f042cf845315090f3e2298c848597315c1e782cb22fe0ff42cf8bb719462f621fec10115550f3e0808603000e1934a16808d18ae4ac40809451093a0ca419682f505e60be43ae85130a1a14648fb8449038a005c0ae80fb03161edc4f8408d811a324a1ddc6cf17a90dae02c912a85d307dc2cf8ef1289a3bac3ea83852479023636f8c57011a0ba4324846707762fec56142e998ae1b7c16e82e9148a2eda174cc57179e315c36f82dd011a115c01d848d08320cac194831f065a2eec78382630b264ed45fb8017175e45147b18bd126f22ec2046cc570dbe0b74195832905761d3c324808d148a2f62046c101115100fe6518bc2800f315c3208101000e11e401f82e9011a00d45fa8ee12396190408084791dc22f6495981010ce6305404487331d9642cc19d8c4885d339b4003403f800e04049598c2718ae19040038143079e0ba41b5803e879f057c0b18c6886d704040038c5708f215c425b846f0842050c195832d093a01b47d1805105f20bd4194864105d20714235815d19562f9c6018ec7181900fe01f836b024639b4601436b98e6483a174c47905d10cee24f8fd085d3127c0808fd0828711e40808ee0800f315c320808d006a001c649814301161cec41e940b28da30ea0a1cc570c82001c64980350dbe150422c808b0e7620f40a1940b05d1050e320873b0e361ccc244841b03ee09bc3d781430282017483342e998ae1b7c0e4872102020ba41798bab03ee022c39d87330e3640b4137828f079e0d9c1b5932f18c6322c203935305ca223420f841d110e093419d83fd1d821f2c2ce87c68a830bd417c8791034e11ac0aa80b302be0a3c90544598dbe022c39d87330e361f64816828f265e)) (q (ReplayFast.packedGroup 6 0x93401786a702820bcc3dd90c70b7a105c07f41418212093415b8141161a2d0c34986630842007c01682b10a3203ec1a282c30f7613e66278253186d0d162108469103e0fd49628e511b0e387c22a8301126d0b0e72582531c4d0ade017801f0b7a08ba158c6750d26180c586842108d245cc5d587bb10da24a435b8b4905621bfc5d441418cea1a4c3018b0d084211a4211851322e62eac3dd886d12521adc5a482b10dfe25640a0897e85631084211897312a205061bf8a1e82132d0c3018b0d084211a415b810902820b0c3498675068a0ac4289850922e62eac3dd886d12521adc5a483b70b4613e447f45a38bde179c2d18e730dca26e2158c345056223ec2f78986868b1a4c01782f30f76431c2de834506a6184c4824345974e2eb2158c6930cc619d421083450bde179c15888af10da1adc4dc8979135a1bfc21f899d0a1a264a457cc4f07ea317a158c23d0c0610843dd832917564c7415846638842108c63687bb11e5168e1be837f11e6252c4aa843f129d0d163498421003e00b447a84f911fe146445780fb01aa0d141fa8d8689f31bfc8be890a868b10846c58bf90f750b0e08482b722fa13e40a08109056e180c586842708460b0c3098eb312460d1437e89ab1366198c2c591f10b450b0e23984610c3a0b0c4da44f98282042458686111696042415b86030842109434a83e90d6e45d427c8f608283050448a81410212184c4b3455f887e257a27cc78b1755042615b81410c062c344708baf12262d4c2f585e516aa26bc47b8969124e258c4b5891f1e4219a42c5870111ce14fc2d18961103a157c400895f087e042427c48f7961a23844898baf11ee0b0c483c9bd0df226ea47bcb43056e2df447048f38842108c72783f51cc5238615b81410c062c34213842311ee24244838b630e0a3ad448288ff120617a48eb8f2111f22404470853f0abe19a42c588fd0b4610fc084881d100213e215bc14116862c34210802708d20adc47b88f3126224245b1870511fe475c4974931856e241415b861311e124be05a879892531af4540492792d225b44ed896685871c0c37e89bf0c2626e215bc141161a0b0c4938929056e244c49842b7961a24bc49986950f760ca415b492f8dfa24b42f7892e924f0b0c0a08b43161a10844938b37176a1a4c3dd8297189d2cde5a18421004e11a434a8b370f7602d4627829517bd2ed65d8896712da1794313896497632ea437e89b50c26248a5d4c9b90c26249259bc3eb056d249e0a08b43161a1084013846912261e6405a891f124e26ec38386fd1342475c4df4927961a2ea438186f923ae26f248fcb0d12d625a437a870112da475c4b042c382822d0c58684210586244c4988b9f0f31244e23984610bde17b430c47999ca60a546a942c385862c345a181410f32118400f8417013123261fa8e528f3311c4210802708d200b41428bad175e2454491919f0e0e1bf448d89251e163aec489815d016a2cdc3cc8e4b1a964b8c68144178c26228a161c141161a0b0c20b88a2903f0fd41fb8df2882f184c43f42c38b7a11cc23086190bde2d7a0a0cb43161a11cc238846108421094211887b06aa247c5d78141081a0ccc19483df07b21b247b086190c6a17bc5ac93af0436287c453888b070a22220a0c87b123e2ebc1f78b4308e2108420b802d084609fc1d6839702b6207c70f8e2b1b6a2ec414b84930586249c46481410f39207e016887b123e2ebc1cb8471075a056c5a184210846207c7278dbf03ee2ec45da8b9f1a852ed62498061054e40bc493813d11912ec61ed8842903f0fbc93d8297103d2ebe23984610c3e17ac398491f90f60d545a18421005e007c48f840d07620eac1d782931242040430887bb0462314461c9029177d2eb623984610bde17b430e491f87b60f7c45186130bca247c492862712192eae3908c709743199c2c58ba097531c0c382899e9743168c4088ac0973f009c23480b096fb0fa44214b6986463c125b1c9090df2242a5b0c6950d6e21b25afc8a7114a1c0c4474b5992f625f437a897e926324c44944907920e24225abc5ed045126be4d789b0920f23dc3818906935f26bc381896496ab256c4bd870312f92d4e4db89b50e06259a5a8cb5112f12d365a6899c96a310842118e7d08aa39e25a6c9b70e0226d25a5c9b90dfa26d25a4c93d0dfe251a5a3c9b90df226da5a1c63711452cee03988c0962f00bc00f8027005a225a586cb1716762c3259ec461003e026259dc45311212ce63a08cd50e852cde48a837f121d1e1e230801f01320eb404b40f181e21e1c12c4b35a2a65052598c6a71ffd2ca60fb9018962f108c74d4b1583ee094c9864b0f830a46a2586c4211d112c261928f74960f05cca234b03835646320d2c1a527292c06245945e95eb08846c94af195ea2bc40b8816f19ad2bfe29a85b495fb1a4c28d4afb877240fa4ffc9ff053a000477d47eb88321faa565c0d515952be61aa82db1e652bde13e8f2c95eb4d8c678493192621c0c4974af195e24cec6834af1a6c633a2577c537094e4542576c3dd07b602ca573c10307961eb2572c3db05a2104a571c33f01a219b41c68f3095c304148bc4559a10e156256fc691063a201c27c40198052006407a4add9aea088467241a3827a068a566d0d101692b2e19f929c9593034c7a04ac581ae034c4594ac39ade) (q (ReplayFast.packedGroup 6 0xf1426e8e0104ee0fec72948fd91ba057c27c801f005a03d4460894511c3034448644f9860a23740af8b0d08e2109c210801f084a00b433d8f1b02b6207c47985ef0bc623f427c814101ee14244708907918225f4039890889f323740af84f891fb0c14586842108461444470899512fa26c421f8e7891e726dc382899c91c31c1447b898f12e610fc4cd481f860a23740af8461003e00b428c851301ee046417c9267103d0c165868305066e2d7a429c9070e061bf44df430591fa0c140848337161a1b741da86670dfa2452333c2f30d022d841da8924860b199c18247a78d2a1adc080886c8ccf23740af801f005a03f433f833702122c3436b82c30d6e23cc4708960860b237419b81090842109449489350682199c36e837d2306214c3d38305115e2572494cb0d0842109437e88af11ba057c08484610842007c36e890d0db2248c04b84dc924723740af8471005a248c0ad8927a5d20e72491c15f08c2108400f891f812e0502489c8e501ae23a236cc98d01ae251a1cfc6810d7a0e7c36c48fd961a237419b896911fa057c0848421084a1b74489867f09da247c161491382121b7446e8913123f0ed449149139312057c00f802d128603f406b890d8842364a47ec15f0842007c01688f3133e1a5435b88fd020221b433f868101fa26244a1890381ae364a118c02f003e2d5c11848fd8e0e26d2479c8f313461bf44cf48f38e0e1bfc4de48e18df625b246ec8dd11bf0cdc44748dd914621dc2108b0d0212237c0ff88e107660ac446e82711ca60fec700818304fa00bc00f8e871a16364c7cb85930bde08ba158c2b1161923762108b0d021238bc47b870511ba23cc4ce89a7128214344c98209120a179c4bc843f135923de21084231cf123ce08488dd161a1c1421084231cf238bc2f788f30bc623dc10488ff120623e421f850d11f923de49e893f126e10fc286893a91e7108c2108e791332178c4d28975087e14344c848e1961a1c1447088f311e2246c28c88f5916201cc48b48f38bde2482470cb0d0e06248a46fc877114e042436e83b910fd237621384210cee173246dc6751e2d235633c88509193144c07b481f8842050219bc33711451eee1d7887e8c230eac77a45f386764f4a27cc461003e025a19bc4f90be613e4308861708222c34238802d10fe49f41d38397075e056c19b46118c22185e16c887e8c2313e42f9802706b2062423480b10bde17a40848421005e007c20887991e2a24322f9c461003e1e1c04c85b985b2104227cc10908c2007c234887f05b213e43c380971ee612e431e44f990fe042427c82d9051600bc2f4801f0bde3c5227cc87f021213e436e85b8860f040c18345b985b213e40848461003e16e42f981e5012e0a2a2f9c46108d212e22dcc4f905b204245868461084200bc00f84250b7217cc1ef8f55081a2aec1ab828b1e1e0a1c11785c124a516e62108e8708c2007c21181e5012e229c3678e631a0639c450f903a89f30b640848471005a0e9c1d68397075e056c31e83ff161a108400f802d161e13e45868421003e00b42c281e70de603d40a088dd11b61bd446f44f989f23d640a044f991ba236c38088d4866f108400f802d114a229c43b86f5158622ac07a83571e650b0e00f802d01ea145407e4215a87223c20a0caf51a1504260848b4309f104260848337058605045a18215173e0f6c7358188842b2c342dc82150be717cc30889a30dea2682308c6fb0e0226fa2f9c9bb137a1bdc4cf4215804e11a410a45b9804e45149e944f9884213e2084c2c30282042412684210c26184440f9299287238ba19bc2c3020205045a184210d260d6419b86130f76426c5cf879912190cde161869302020cdc352886c866f0b0c0a085e908e611843108359168611c42108027066e0e5c3648f3327a6451427cc2b50f322212161c1411686180c210846905860d6427c832917564b1420944f988e611842f986190b720b0c0a083590d26187c5a1847108d221b419b83970d923ccc9628b50866f0d6423984711f0242dc20642c388e611842f986190b7216f40a082c31686109446484f90c2e0cdc7b04617961a2d3447084111e32079c30b44f982122d0c21084f8866f0ccc19b82b3052e24b2470c47308c2187c1cb83ad074e2c345a684710d920f7c20981c903ce07844db8941117e2364476810315c5232623984610c3e05045a18421003e11a40168327063e0d5c1a6886d0c2e0eb4141840519c203d456188d88c2f2c345a6847108c2007c01684111ee607840ab80f5012e07ec46c45f390fe05045a18421075e17cc1ac909b173e1e6449645f3968605041d78b690212093430b84270846176c2f948af8cfe13b240fc02f003e4112331c42708463aca0a0c141111d168e4bc85e916a905060a082c39686108472942b7967625f20a0c141161a0adc1614417868a26fc37f89a0868b1c1437c89a28587229c37c88aa856f2c340a082b70e0a229a15bc02f003e009c016889702120afc5a191d7004e11a405782b511090ac638188a4828304245a18b0d0842050415882f30d020adc161886d0d6e2ec2161cc5107ea318215bc2f307de093421083b50f760ccc19b8c5105663c4a158c109049a2d0c15b82b1084213e43dd8c5104a630e2158c109049a0adc5a1842105862d0c58684211191050634986750212) (ReplayFast.packedGroup 6 0xce411a8f47111603dc55d887e81ef00b400f80f708e2055c09e88e51166232c5648938827b00b400f80f708c2025c2388157039a2b7409e8878839b0bb446888c5115a234c1e8833f02062b2c34887a481af0794016801f03ce03dc230809708e207840ab857103f60c12063c1a3056211c421284690846031c198832907be0f741ec82eb07fe268c4ac88ef0ad619ec2828947132e0e1494a40c7863a068c1ac840d018e040406b83ad1241035e080864d05e6007c83e885111b2035c60140c7863a068c1ac840d003e00b445180c7075a2aec47e8787075a068c46a802d072e11c40ad85e9021200bc00f8027039a1a74468842b08150736230846908462b7425c82310442073468d8d1303be1144489813d129508c66cb82b719ad031e0d18b3d0bd21cc4084802708d2031c0af81e303ba0ea40c180af0462246c487891d1162238c336810311aa246406a842b0842108c30d8041011e1ccc3ec91d31a56478c6cb40c78562068c18e83030d2611cc23883c30cf617bc43686c9018e23d44784303805a24944938302863b0ac418e89b902120af403684070802068c1ac869308c21bbc37985f306860874793834502122c342118336868b11cc230802f004e187c30c82cd0bbe092a1a1c47108d206bc954433792f20cdc367833d88a63a6219bc4571ce10c7608482bd00da101c20081a306b21a4c1588471005e007c013802d0bd20b6416a82db045a2cf41a98337063a077449285e31e16092c0ae8339023614247db431d803e00b484a831d1e16249218ec471005a056c18e4337834617a4203802f05b20b6c1a98b3d03be078c0d18471003e00b40ab81eb0a2e03f418ec1fb118d073e0e7888e8347073c4478b0d114a1c04158802f003e009c0168897161a1c04182815f039211c401681e103ce055c43c88ab10ea068c181888a8347040c3578387034614fc9e94305962e079443b430387be3d1a158c2b1114e2c3437a88a485d711cc238833307b22012158cb0d05620bac28981090a3225e445f83050bda01cc48242eb936e1bdc4ce42b18bd20ac44d4810912fa10ac4c585ef0a2e241a158c5e9161a1bdc15889990a3217a44ba88bd0bde01cc48042b1961a1bdc15882eb0606260c28b88bb0bde01cc47f43038a32144c18185ef11f50c0e03988b685d725cc289896e85632c3437b810105620d64371810909ae10ac4b985e30bde25dc47c8337126e0bac286897085d7082419e8239161a1bdc084842b12e619a435584c305d61c8c3c7831d0606096445a837d057a282a19bc69308e611c400f802d0a3219ec43686c907b20e548c080f705f10bae2c5868d0c86189c17582ed125624dc4a582d5072a426a18ec10908561c8c3b08acb15c2245c1be81c90b710ac637181cf02122c341c5851312ce25742f489630856256a0e7c109161a0fbc0e786e30df20e2c4298b470a2617a44be898b085626a20e7c8a7161a1c141588337039e0ac40848513063a0f1433184170a1a0fa482f91d70de61aa4361853f0a3217bc1e38345079610fc47d8985116e26041a1894c887f10ac48089a5117a26444a98343868608e4082843f05da2b7a1e3c8f912de25d445a8971129625dc1a182390cd6041434884c305da0f1c8fd43c5863a04241828978863b2c341f78427084a17b433b85df0a3217a45a38987120a22fc4d6850d1e360d0c34782391326255c261810505da0f1c18e880709ee10fc2d141cf85622c3408481cf078a144c8eb8b470bd2105e4bf89ab085626321e2cb0d0e0a0cda0e7c2b1161a1c140e7833791e617bc47f8973066e145c03988ba839f0f141588b0d084e10945a3892d11da144c28683c9130e264c3488417134e17b433b89050a323c6c1a18237057e22fc4ab81cf05da0e0457387c8882f04242158978878b0ac41cfc8910a260424449842b0bd222721a2c8eb085623a219bc109161a23cc4c185e908562662182c9a70856261a15bcde91b3d0736562893901a222da06bc98701ae2502084cb0d08420cdc46e8305039a0adc1a2810907160e7c6c985130db10e7e586810911be23741a282b70df225141cf88e111810e7e1828b0d039a042419b85190717105c4b6896b0dee2582084c3050cea0d1446e815f021211cc2308421003e11a436e86d719c2247a1a2c2b7060a23740af801f005a23f215bc30511ba057c19b8109161a11c42308421003e00b415b839f02b61b741da809d0282199c1a289150dfe246a1a2c01f005a146446442b7868a2c340e683c5060a2d1c2f78b63137e1bfc4d08519056d0d162108b0d039a0f142398471060a1a4c179867b10da1b2446e838b068a39941b8881e878b0c1434982f30cf621b40e688dd02be0cdc0848b0d08e61184210846912da25ac37b8961103e3a1c67086cf1cc9073618288dd02be0cdc238842708421094016842309f20f1433c867b1e36056c4a488f71b92259c09e85e311ce256c4b281cd0abd19e618288dd02be007c016867911fb4a7c07e4679866e13e41e2893512d60c1446e815f02122c342138421084a07fc1df8f1b0cf2240c4ae44f9860a042446d43c5860a23740af801f005a13e447e851701fa0f1446e815f003e13e4016830511fa145c07e8421128a240c4c548fd91fa23740af84f9003e00b407a83c5961a23741c584f902be0cdc2108e651246)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ec7f143798d8e0de2205c83926f90f2e14b91eb0aaa1fbc7be87930ff6181a17fc26718fd0966273831a84ab1b3c3da40cd80721fbc3f687f10fa21cac217842d00f2081c066414782d2051a083ce0b04aa041c25480151a6e04a602e8790820f041c7058455025247ac3f68ecb05fe3b3c6614239854647aa094c2551c16122422a84a9157a17e2083c1071f9a37b2078d0d9047611549208f8d068e03c2083c107025233ac1e5946d1c15041e094823904aa382c70d810719e108e609483cb04aa0af4705860307fd04a670582551bda09cc15e82631c021154244884d0fda1f648cb87f10e564364025805d083600ec9879195068249042c98347020a08e4116825903ea1e343af80cd02510ffe2448455261e465499f90d92482162c33787f104721cac8aa834706810f0e853848304f6410c131931f0b7a17fc1e143d987ea4efa1e8c0cd01ae43221e2c05d0912115420d884d24824c3c3f7824d0b26457212ace0b1802382c1e28254878f00e441042559c1609541e38cfd1f9a37ba1e3c489095238046fb93a1109a4b7469b42559c160f1c12a8cf11bee1f1c8368dec879700d401d8cea878f419412ace0b04aa0f1601c88211bed095612a8e0a87870cb411543b18912115499f930f232a43643f687f10cde162c3ec872b0b4a4d5c1a0881d020a0f0a12ac603091211547008df7268200ec86c87ef0fea1fb43f8930f232a162c993883d0fb21cac33782970b4a4d5c1a0862f103a04142a683c281430164247803924863e342579177049e09543f787ed1efa1e4c76580a102060f543a581f704de181c30286af0cd2165c41b841d0e22132c3d943ab8a46045429042a380b2123c3f687f11d961cac05180a1237642bc14fc2a3053e040c3d543a9852e094c320439f8b7a27321c5c17525550e0e248841b06330a5c9f28ffa85e3119c68d42ef85de0bc438743158d0e0d3c18c41158d0636ba086c03b0861038600f80c30092438c0ab90ff038a28240868115213a0c5407a40dd8df21bf455a400381c2000c06e42f794da27c41c18a6085b72da497f42d988aa3b6a0b1cdf702c63702161c3b305f10a162ce8728842b1a6457e40e38076038a0e6c6750dad068e36982848313115c2298e908213098c2e64027863e0ca403682bd0825007e451801f073e042444988a30202009c33f8b6105861a8c586410989ae042400f81cd0a3206240d141cd803e073428682150312135c1618109161a227420b842b0dfa25ea10ac01f004e109421186b71eb906261618b0d0d42228c013867d0311073626b88a3039a147a017c3b51e89007e586801f042a223c0178898842b009c33a821511310b0e00f888e842b007c44780270dfe228c0c4c7a7115500be38388a4805b18d436e401f805e0b0c016834d081a00bc013802d069a0bdc4558f4b0586062444983b110ee118400f809708e21094234842306620f7487f8bc510f214141d48894805b08540138189112619fc1d8802c858708540138189112619fc1d883ab005b108400f8425005a3d642764215804e00bc3dd8410805f0af4013810900da0f1433f8b6111560f1c23488a305b60b6415e810900da009c1e2867f16c20b0c586801f0762109c0178425005a1bec45286930bd2145c284918f0cbe0edc94c821501ea21d41c5888910ee03446c143c791320b0e0c488930762009c23984610842109433f84ed05860eac94c90430db90f160c488928763228c01383b11e8a21fa1e1c801103506260138f431156228c26b83c311320f1c1e285dd1122227c03988750c4e0d5c0f3818911090f1626b83c4839b073408443c382122c3437d88a5039a228a1c5c38b07850f1e26b887b114617ac1e2c1a302110e2e29f8547071622521e1c54b10f10ea62a98ace872b0a5c1538d448717109421181170a090d4e0218ebe868b11d48b3434387d20aca1a0c03b240d0bde1ef82f6811b106c046403d807a512a19fc7730b890cde37b8858863b16c4840430587723d12181c5c31f9d0bb624e844a85d712848cd42b780924e0a158c06b24f101be0338630800300040374235807a506a118c2f10a61073e24b93b682cb3eec7ef415b806e4bc209ec48d287902fe0e480be81af125ca0640c780720592013c8a7161a035c063802f003e009c01688a50e02225a07bc15b0f6d031e45180d7039e031c1588109020203dc1aa82db15f217945728413137a26cc49983dd07b20bac3458661047623bc4ac85eb082e1a1c4a3834110b608c207bc0d7039e031c07b813d046a21ea125c64709d908d644885dd07be1a540808109005e009c11a83570a1e06241258339021a22943308515056e200427042b788a6225443c8849112508d6039887481ef035c1588109161a03dc20b8b59121601cc118c515118503de11881cf018e035c208837d01ee0d34452887b113a41c444442318c2e073a0e6c5e903472274448842b1125035e45180d7112103de30b8f3281af073c1ac80c70bd20ac408480f709ae10ac06b841681ef073c1ac80c70bd20ac408480f70a2e105c79982d9123103de0e78359018e0ac407b88c31e660b6445840f78bde01cc43d40d79e660b6448e40c7839e068c063851301ae04f407b86570b063c4209ec2b1115503de20383ff06fa0794016851303ce11c40f0815706b21a4c013850d0236) (ReplayFast.packedGroup 6 0x4948f593ad0b461fb49a9882f1c8504960788078819b180c25493a1275a138203cc18108361c84066804b02963c2491d90371082378c6d48e7502be117c23180bb00f235a441781cf1d5901e602e804501760af420d85f3111a3ab490e842f0b06136c90d872723a201e409291610b99052e254814b274207fc72f414b9e1203360c080cd029635d46f18db904f643046e2830114560c4c31b935e829706040a58da90176106c02e8e45007617e20a5c0cd04f6457a066c03b019a37044108db8819b01742f6841b02960334722414b8bda1844860814b0a560ec20a5ce2902d202ec244841b0295184602e841b019b03348f545fb82d202ec0fb83670e261d9c68b45f9a20a17322f9c0bb00763ddc6b681a1243a034c31145ed807606046c088211b1117363f7933e8b8b05dc84845b984ee061c79645b1a19a394a27cd3eb225112b629a843e83ff20246b44181810e10f41e184ad0302447c27c9229017a1ed422a81ff275a14f629e8e2883ff07fc74445a98846168e6a98597a75a34fa27cd11f030212b4043843d078612a427c809f08ce4e8490f87b50cd243642e8868f08aa47ac3f784a9084a31d472983c7264e16a4296852f20b513e6043843d078607240658455091247ac3f687d9232e1fc439587ef0fa20f6c6a38d53007610b421792ef248219bc8fe810504ae1c5a1edc45523d61fb4765901501e2394a1e5c43d079506062568087087a0f0c0c084890e42447c27c846707b640dc05e8e75105e3a1c6f18ead0a561fac3cd946f1c890f6e25483da89f30174043843d078613e472f92291ad214c63c88e4489f311548f587ed1d96217c6b444ad810e10f45f983c288a309fc97944259a5e4e846e443dba7423a1a1e1c207020e0f0c1ed842519963494767913f027910960838fcd08a2109427c44519aa611448f587f10e561fb43ec87ef0fa2122420d853100ba00ec90e91971c1e474421784d7020a04742cd82b710064fe469743db8786081c25683db20da348a1edc207078612b46918207078612b46658d0b101234041318865263e18dc13a914905c20f6c30844ad9f9a041c7848d691d0e443c25643c3840e0f0c2cb81070952348400a8d010b62348c2d185750e3e1fd441e82971ff634922cec03b26a9165e7e6859d0c06041c25480150b2e3a1491a87ef0fea1fb441e87d91ca6122420d8455232e168614b94170f6516767e684a91e12167474343c38b42081c1e18107095216c630185971a16170c67380b919ad168610383c31a4616842d1d06d1a150f0e2d183c308aa120408384a90b6200541be860309524e841e58e528b63120425485b1002a180c25493a119ce364a2d8c45509520054240860309524e847298e6523d609f43f78f7d0f2620c489a81f51db1168e1e181071f9a115425486030b6200548f58ce70fde1e4c2d145b190824e821e1c5a1020e0f0c2bc8fcd1d110f0e1e1848309023a1a1e1cfcd020e3a1c1e1805d08aa12cc3f787f10f261cac70785a39ca6364c4ef8fc71cca4fdc6e445a18a7e080c1d8459d813e152c9d043b180760ec22cccef71056449c30240f19012122422891eb0fea20f4a1093ad00764bdc0784597802a4e821c7c297071d132e2658e6107ee39322afc4a7087d082637c8ab2840f081c1048cfb108e157c1038209020e33ec6658039095202fc4108d008abf081c1048d22895b114424491a30959154e1fd86d088b305fc80b420b82f6030c87f84588413082c10444f790be0a7466e420b88aa108a104c209020e082c2a984f71aa6447c6738d2a8aa7041c22a8c3100ba115485582d91b12447c729420b841638ba29ec2551c8d082e2408ce720823602104c107041214f42a98451041515563ee919c8aa7114415e803b0aa64ff47234553988e310c15140f180c247ac3f691771d9603c488c453d8a7a114425493ad0a9700546b4453d8952005469f420989524e8427084510412082e03093490a7a4cfa104c4a92742082c6b44207840e082467d805d095200543c88cca8413041c2548209002a41946a984f988aa443c9fe8e888413041c27b845104f60af431b854b09f2082495f8d670252390a104c37d0aa61fc43958451020e12a469f8d6700ba00ec65880790aea4d54863858904122cca27cc4f9268a1c7a2a5c2bd0a96154e03086030f22153601d83fe8a9714fc2288d3f0a7a4ff46b5453d8076017422884890fde1fb43f887d10fb21cac90e842f232e4bbc85585a117f913e622887ed0fe23b2c39584f925723b3c298d2d11a5513e67678d4e89ef12a400a44e19c42202469f44cb87e6284a25cc58f006111de2fd84b0840f081c083847719f6340422a8cd305b111de8328e5307a30ea471742078076041c228933f0fe21cac23b820725720f42103d33f0fe21cac228820707a312e402e8edd21563622103c4cb01961144244930f0b324cfc3f8872b0fda1f648ca866f0836017476e9241232e0d0462c8c55040e04141e8880289974cfc3fa8f9d1c424f0471444b99b02048c1a044779a023b7467d4473a49e0b1a238c1691b6511a6230853c803f007c8194247803e091a085c01f0215044e00f811288c3007c35c4459803e438221fc01f08ed00c600f8030886309fc90b44279fa61e4c22c425984b2296a212c45108473b3c89f91ea88433efc258441786ce)) (q (ReplayFast.packedGroup 6 0x29022f6c3f50c21134e269811282ab05540fd45798bda2a2a089c1130a09134636a8688861313442bc86611d41089e5cb8641173108662998afe803f0c2410c8227003d198e50e864289a3169475244ab9d3e12ac2688707156d19862bb8e108cb727d44f6870513cd15e62bc85731c3119362b98d6721ba3482324c86913e9055e0d381568c8f39742b98e588c8742e48128338870b28fc515838514590e0653c8a6d07022ac2104ca7904122ac2320c6f5173518c63118a788c4f16cc7384623955e1bf4559461b81ba087c73b461795622abc3818a788c232dcc5b88385170110867388e4d1ce60b24245842081bb4c4406e913114f515865128561144517e643e85f3952e228458245ed95121bd454645d394322dec5ce86f916f1173634c93588b97162451b421f94b2087c1c0838914ad16ce68d81731b3d16c69c28d1a8b532e6c5cb86fd16ed16969a28e1c8b471b1c1bb45a18daa197a2b3c7830ea600020c0c3f503011536024817b255915261f591748a7b164c7c7437f945628b41bf8a2e8a5f060c96d452d8b66172a27cc65b015d13ce7ce905089e31f946ec401f803e0ce2270c25f1cf9136e2bb9376878709fc1e1802b226912ce26c84db106d12b60c290a483030604772424b8caa092a244ce71099635e46fa418f809e03ec0c784f88847118436d440b8046055203cd13900f10e1e1c3918687870c3c0c191328777109c205439f8d9e374a189d1b3016101e621e807903920f0a14dc5290f6504a60c183ba81e350c41cf4079887a041c14d8423057a0bd4256831300f204a466580f11a1504a6094826308aa04a42e18053086e117c86a80790912106c8f587ed0fb2017486c91970b9e13bc2fb8513096613847248cca89c301e469044b380f2138466544ad891211548f587ed0fb201e420d882f232e34848f587ef0fda4fe467287b3034e153c5004423853610f4083845509e2115403c84a92742342c03c8d0123d61fb43ec84890252465c27785c300a6108c25381b30789108e03c841b091247ac3f687d9232e1fd441e87ef0b4234821b8c17906e205621e2c583251a10da14dc1290c06080c211829b057a15341e2429b8536017422a8079095a12ca278c07909660184256cc171a01108e836812887ff16f46c642ef8036479a14dc43d020e0a6c17743b18bfe12b2177c1290c06080c1d8812920da115403c84891a1a129c0d9858323d61fbc3f687d9232e13bc2b38525264d0a6e30182ef00761154094820300f2122442690d907fe49048ca930f0fea1fb45e38bcb0ba2174c12b866f107a1f642d29197103a13cc27887250f5a1b9c14d862e85df04a483683c4840f50a46974129a27201e467d812908460bbc21e9139040e01e415e82f5105e332a211c423227201e469084e188aa122420d884d0fda3b2c3ec9119232e15242a79256896701e4665442589de1472211c43d2272081c22a848923d61fb43ec919700f2332c69091eb0fda106c9a9807919ca069c500854f272d0f6e15e82f5105d0f2ea1e8e88878f0c040b9800285df0bbc1e380791a010f1e1778fa11c410bbe89c82ee878b01e468542ef87520bba1c9d03d26ad0c4e03c8d2285df01e467d41ffa08e4b020c0d1f30e8d01e622a818100f207fc043843d078605dc23382d9214e35a45088e5e830307fc043843d00f206041e182d982ee40da0c0c087087a0f0c30184a905b24e8403c8181091205dc1778d471a56011425791950fe21cac02e91d101a60ad431e829715b50bbe16c842907b50b66043843d078601e423381ff05b23f346a942d98b623f340ffc45505b207fc03c8087087a0f0c233817705de09548528d53275a35a2177c1ff00f2021c21e83c308ce351c1e382d983fe01e4043843d1a7e119c1e142598dba27d212ac177202d07fe043843d078601e40bb81ff214a0184298807902ee405c04f85a883ff43340ff8c5918aa028471041ff80c207fc50890650f2238920ffc1ff025238820ffc809256e38ba0a5c57522021fcc2594079810e10f403c83c281df397c7848e2080f301e402681ff04b248ec97a82550a7a01e40c080ef02963712149c1f706ce1664137425580f20964026923b03fe060412a425980f209646e083c71f9a36e212cc1ff00f2096401b805d0912106c426913d0fde1fb43f890d9243e14ac297852d1efa1f64177872b0d1e162c303919700ee19a476b4259830236241e38d8104b209566c782551b5507fe03c804d0302106c0ff923b21fa4bd473a8de31b52391402e886a83ff01e40ff90651bc507fe03c81ff01760a4c72f8037162a3f347224293a0ca01e20ffc04d030236246d481ff1b1e0d9c7848d8103ee0b64394879304dd01e6043843d078601e46e481811b260a4c0778e2f24721a6a077c03700ba122420d80ef1c290a4e03c81811b2600dc02e8dc908363a1c78490c11c5e0e4c732414b8602052a12cc18515ed07fe0c2829282970964908412580864412066c3d725bd01e6043843d078601e4066804b024a48ec211814b1b8a09546f2414b809619241398181083647ac3f693530296011405d83c4829734ac4178da6824b033403c8603085212a40928dc1219a1092092c60309524e840258181084634ac6a3804501760f1413e83cb1a9d033603c80cd275a36e2066c0790852106c06682bd05ea) (ReplayFast.packedGroup 6 0x69c0ab8525202616cc04790670e7602dc38d8d7c82af069c0fb808d27ce407c39e828f016e511c059815f08d6055a17bc03f03c20bd41778e7d04f23e948a6935f051e0ab41578c971d1e38ec82684530a824152177c2f705ea078401f82ef1cb244b49af827b1a350bbe0f0803f05b601040438e71257645fc222808f051e0bba17bc03f03c20bd472c82dfa25a09e49af42db83c239f2158c28f27cd07860f08573007e4c6c3798d411e9e3c840d88f5f092e00ec22b8079261e164c32c80471a2507b614b84271471078601f931b0de63c840d88f5f01ff01e473c40e5860214ac2fd836702d2345c3b585670ecd011e22b8f88807f03fc023803f03c2396c64c80e51c7a39cc0fb881483c3011c01f81e1218234720f0c047007e358c6518e7e807f011c07f803f03c21b941ca90c11ce20fd40f68f2105b62e0a0f6cb6f27a62d920f0c04701fe396201fc04701fe1b9424b81ed03c200fc1ca81a9835249ea01fc03f17c6039469e403f807e328c67c403f807e03920f0c4970dca011c3018bab1aa203940f08e2c83db03fc1588047808e359c0f680ff053a0aee15a8a5083db03fc301872101ca011c71181a51a91011e02386030e4203940f68af32182122c2b984b10fde1fd43c98f9d07b249ec69c41ed81fe351c07f86030e420394710848b0ae63eb4258404783da011c6b38ca31a41011e2b9848b0576011c5348cca808f0aec245857308ee0aec0f6804701fe15cc5358d008577180c39080e51a7e03fc301872101ca122c2b98e21053a12c4124c7f503f720f47fd41ed8c061c840728431091a12c43f78fd303da34348b78e3083db10c424684b10fea20f407f87991ff5079e05d81ce81ff03fc13d8a3a83cb428c1e341e1854e403c0d4d24b0c5d03fe07f8d1b20d635820aad1df102642fa07fc2bd05ea039407f815516ba115c8f587ef0f26403c66541a580b21e420aacb5d19f503fe246843109621fb476580ff23de331a07fc2bd05ea0394218848d09621fbc7e987ed1d9645bc82b8d3a81cb3c2407240f38b5203cc38386ff174903ce2d48b830df62dfa072c0ff01e628ec13f80e520da0ad41c08f4f02aa19e431881e503c20e6c4f892ab26362b3a0aac2b50cea1b6c35e86bb0ffa09245288a8708ae1e62072c0f3147609fc2de80ff20da0ad41c08f4f01ca19e431186310ae207940f081e71e960e6c4f88155049a0bdc21040e59eae0ad47a78203039219d417c86db09da1af435d81a506b210341ee81a902b205740af81e503c6039412681ed071210c422b864c83db28144e88a8f060e297a0d4c2b5032207ec4f089ef13d60aec4f441a58d2619b40d281a904661a340f642bb88561e62124c39509e1081e2e6864283db19dc72641c782f2056207fd06d01e609d4131942f0b7a455c432824905be081c5ff81c720e603fc18b8e7703ea1ff46928de526123a220e3c0f304ea16f4124820704c60b7c6c690cb22ae04d47ad81ed0576071c24241ed80f2138468f41c7889207b428181c6857719ec335424984c650bc2038409080203fc0fe82bb05c1081e079827504c616f4865915710ca0b7c5ff824920e60c5c3fe848504c60b7c14784f117fe50bc07f81fd05760f9c36d86531b1a081a278ce710b6213c46848ce31a3a33241b5c41906d513c601a808905df13c439942078bea176c34481ed02be081c3b78b870ae63482103c48d006a02243998ecb1ed2081c6a7424984c609d42de90cb026a121413182df1b1a0bbc68d84e104910bbe1318079049317d412482bb07ce0bbc0f6c689089214440f644318ae63a12158ce5119fe328c6a240f3a0da0ac40794389872a2942158d31f056a16f415883819cc20a5c52842b1a7a60ad45558ab114a22acc3cc86f50dee2abc5518513152210ac54340f3a42e0a04218931f056216f498f9217056a10c40798619070216f433e8431263e485c30b8389154617b4323821b0d190e2634984750a26143434486a5004645a2158c2b11cc21a2c68c8d5f194639ea158c3890f820ad415883f50bce0e545b245e787ea0ad403c866709622d943f787991fa642b468943899ce201e47318d0519463532158ce5900f2395a079c465242e4c7c15a82810b7a19f421882b1063a03cc1c0ce771cc21a3410d838886e714349f740f3856a03cc1ce83730c2e2e9c2f3821f088e2b1c2868aa286e71a341c08e4c81e7185c34986a70c860dcc28b851303e617b407982c286e7185c352869308c62dd41b9865f09fa515a1b9ca870c2e119423186c906e63e0c336813303e2143422385e70d2239c473e8e5908560fd453b4691856a1a3422b82b50f3247244fe468d944229e415f8a508d1701e468f8d6510c63a0a2d1c5a3082a021421f438987122ac22f6c5ed15451a2628684488cfb117c88a45ed8bda191a1c4ca790712298227dc4fb0b59172e18485ca8cf7377c73d467995462abc37d8ab28ce34d94a03459d88ae1672330c6710f5116b6253866089a7006c26941158d320452195c32b0cf1110e2d6844280df160c037434b8d160d2a33cc335149519de17c8b408cdb07ec0c889f08cd7346409d8e7a85df3a3c73c8b5d1a25039617780e505f1199e2b98e968cc306cc8084641820e38222f6cac707ea17b45c0839d0dee2e0a0aac64105de0552320c2ef2265184651e8a3f0dea))) (q (q (ReplayFast.packedGroup 6 0x372414781950a5650a442b8e651b26060c095830b01f20d8428491f6899f0084267452f9da251ba267cd530d3e342a22ac03f1d1110c6422858309fe496c0358d8d0bbe1704267851a876f15c40af81da80430bd401083b708620a3403c826b020e41b407392c1218a38d473484d71b2e07967e0812303c909ae03c8637229a38d40fb8fc10e761c6c135828f1f4a39a4a3786891ba110c6218852f08aa15ce01a80791d36022c3338f8488ab14bc24684a91a26348420d8455002a1a4467d80530b8610dc692845f0ae62c0437292570fea14ac41e8ce50c5e069c8a1469189520054690869116023492348c7ef0fda1e4c4118ce50d13069c18c452f895201e405f882f1c150ede01082f5076e4d94252806723ee14bc34485031ffd14be29791031c363ab409e8eb08a5f440c3508035257645fc439828f032a1a448368ead1bc614aca1488571cea14bc6d44691a2fe0a3c896840925761a8434886a28d13099c31b86888d4739148c28fc08d43348c88186a08d2343148fb869105be0642350cd21095218dc17b8d24876f0bd41db867b806a45fc147808b0c031cec41e8a1b28110ede25480bf19e244b48bf828f036a33ec20492bb0b862cbc8fb90d52432142c28381f30cf606420dac48d0c01008635586a3004206d41db84a31ad211fc01a8303218a4b1c07386371a7e34ac00b8d4f03ee3f0422483010e7643b434443b78d421a8a0dac02105ea1a841db8d3f006a06d46a78e9d1f610ede2468beb094645bc1b6873b1fa6164c41e87ef09fe211492d922d002e173c2eb8571087218a482386e3076d1a8634f802199960bd4357860300421a8486a84e9036a349436e8d0703262bc436789f48d5f21149118d228d570a3403c906b1ab51a8e24686a3006a1aac6b38a551ad51aae34f86a39996348402c8d250dca36ea226c699089919f62dd8c190cfa28740ff43fd87fa3ab2350c1a519f51a761f085a28b6f014c2db84368d37398409ec0b7027916ae0ca85aa8d2f0a9c7fd452f89d214ba348c13703e6141c960468b97fe091a30bc6c50c2d14be89681370a5d1a2696085bb1e75168e1bb86c50b4519ee02884e9218a10e42ee85c3285519e632c882a8c872bc40c989f4836b19e442240218946211427f8583143a01ac01081b51c72190a33cc5c304c609c46c6458f880e069c9a6932522a64d8401192ea863340b4a1b828f06c602b4059802328a9039e31b8318812f2cbc03380830902013497a9211012e163c073887285bf18dc16f40218946160c42284ff2006005c01086f1269519de13893d68ccb128c332420b8a6e082a336d1f7094a019c28184ff09f119ae13d848321fa026c024818c8ccb211427f8537004615bc1f2815c8cb33b2c8f746538b06400a1b7c36f0255193601288448c4704d4138931f0c6e16f41318c068c2f1b1c21f4485890a3f2a2d8c0790b6117f63d78f6a81cf039c01845fb8d9e397a2f6ce9d1a9d179e14e8cc482af1b940ab42bb8f320aea2edc4d725f1080636e82010dad1736457867f28b116ce03c8d5a8b6316a46ad45ab891e42c22d4c48f0b5505e60bc81ee8b4b10640f34005853a126c00245679cca05ac6e445518aea15446a342a398b231541518d468ab709947304551833e45022a0c1831e5513c6099818303e5113634b844c89c320e49cf44d3a6ca31ba266c03b11ad121687f9305270109961328e8927423a948698d6a8227148c0898520870310641c0901488ef058484f447388320e046f34113899a044a1eec38110bd00361ee800c889f05d40f5443180f23a62210c53d01710ff62ba8e1a84cb099475843dd9d7a15445c8426584ca0f740668ea51d5e122c2d292211d6d0f767e68264851b01e468942659d4a3abc132828d00f233cc68c92350fda3b2c430937f19990e3e2ba8cf0851b3abc7528265091600d418492e084cb349475280791d3609947528e4704a63bf4147917f071e35aa132cd251d4a3abc03c8e9b09163f0439d883d04ca16ac6b542658606117c86a8cb719762cbc03385cf0bb246bca04828d051e0994a0243d983063eba1e3ce3b0602367a1cdc123200900ae01584d2872b01643dc438f93fe093414e86650b2617d42e79409107220fc7e987491e3d0e2614e94088693447c7e68eb71b3238dc2c9803706910e063a483fc83ff17f42ff81fe86330af400385bb19ea0c5e34b86930be10bde372803f05ee2aca183c03901c90bde6a08f4f18310bc61fd82ef852e109c7eb42db893643da13cc03b08ae4c3a01fc03f0b120c2455141e1a7363cdc8fc41a99a821bb4360843e816f129403386e5091615cc3f6824924ba1fa414785cf1ebe156c227403f816e3a8401f81a908ce02dc69080b703c106a605b8ea1016e06a473981e104f20fd46908de117e63c246d38e4302d20c041c74279807e02dc0d481e11ce639746908de104f643f400b836726c22cfa0f0c8cf1d0906a605b90c11a4202dc0d48e850082022c39d8fd31f3a20f43f7848d052e11cc91641a9816e233c72a82791475055e14b81a8816f02dc0f08157007e0b6c20c82f1271207b624b831882af07b405bc1e11cb2078401f8e7d016e055c8a682f11ce210649c484970f621c6c6ec946f1c75055e8608d1a816f00fc0f082ef1cfa00d417b8e71010e106424b8e8f00ba453471d87551bb2) (ReplayFast.packedGroup 6 0x390c6c0814b1b7102de246845708320bd405b884104e6117c0e7903702f6210422f8273007601e46448457095247ac13c87f50fe2164c41e872b210602c489780af26860a3c15681b704c2213c317822b0b9e1b8c17c81f9165e16242558e9a839f01e40e782391ba209ae033887323ee045c27c40b780f24eb48f58e351c8602dc723424980b604d403c810300420bd4644824904ee09c401d8457091a47ac13c87f10b261cac90c826a84e301e422b93ad220638d2124c45705360bd4124903704e609c214dc0791f8e06ec99e887300ae041c9908d9684e301e4644818d0076115c24691eb04f21fc42c9872b26e609ae8418c22849301e49d691eb1c5238d43f7806722fe1e4c99e828f04da0d9c6dc41358206016c01082f5105e115c09a82772476061491c809b002e117c058828f091a115c25782790b3e390c1248e46826b119c03c8419026a09cc0e782391ba247ac05b8de4847314ac9cb41cf9bc23a5c739836710e63e0c516413588324eb48f58db9273a390a02dc135020600840e78d6700b635a421484a90c6e00fc6b5405b88ae08e469b859d00764afc3f787d1085a19bc3f8872b0fea20f43f68be917ca01e424684190b2a1ebc14d85270e4a20dc3fc882504d6016c91892e71ad509ae85584de847308e46b48f09214a12b45f98d3f02ee353c695940f1a5d08e620c93ad23d634fc3f682d926a634ba0e7c65d004104d6010810300f2073c11c826b026a356c18c8d68826b020413884830c6e429c43285bd263e04d43408091084509c6131827300f200ec22b8e99108a36342c9842f0cb21f3a135c26b1ad218dc13d8457169d09ae03c853f091a00ec22b81a51c8a37b471a863709fe465413c80e3170a19bc09191648473123411c820304e6098c13582790b260fb211cc4570b2e00ec22b8a45188e310c11c41cf85ea073c03c841904e2356c74c80591e1242942568bf31c6a05dc7348d9710d63742138c271220e43f2138ccb31ad2069472282731082098c232831d0861073e2468a45039e09ae01d807908ae356c6418c870471073e3018457108a005c91d86dd15160aa42f641b5a3de34fa081c1cf0206008417a81b504e209ac19f834686ff00fc74d434780f2041c2469403008d0cfe246826b2206115c25483091f110b7e0fb904f215909ae13592bb242a123421484a9229a18dc16f803f008e42b439d871b1c8e3794a378ac684e301e474c848d04e2440c22b83fd1f1109c603c8e990076115c20c9215257645fc4398ead1bc60a3c0ca852b28521a8c42b93f91cea36a43e782710a8106d60e781030042348c31b80791a26019c21484a9108a06d20e7c02108ae04ec0e78020863309d413183ff10890aa601d8457232a038c26b811d098d073e32e8cca836b00fc69241038042040c2c6828c820700843c480210b1a123422b91eb0fea20f4a1087ed1d961fbc7be803b261e16542cd919508322f1c6658059099a038c09891cf272e0d1c30383d502060aa435693c8827b0e341084021827a0084729413d836a073c0108481060601e472b84a920ca3adc59780cd0bba37dc1498e5d027a156a149c0792206395a0dac021052606d401082930406340403c8e57006a316462d8c55039e0bd41818465165e435418e85cf0632397482386a906da3ec48e28669083e10743f14319804201e472b9103039d0a4e0108e21039e008468080791cae45bc300828f22fd073e01081cf09020a4c1818e20852706946a341cf804234048358d46836b41b472f41639b82058c6568df6835f07dc80780430e3104ae59a833881bf14bca2440218042037c09580ff095206bc0da40c789a6031a0dad0631e0609dc73a92f5013e3a64722841b00ba152c12a8cd11bc621ac6d441afa02e057c781827725ea06d408380791c6a16640d7833f28c60c6474b8d97032a15d491a8123107506d680b815f1e0609dc97a82f504aa334441781af1c6a36e47148d811c86106c0f341af80f239a41498dd08257037c01082f5012e45fc14781b51c5e04ac7008273206e45fc156887326ca06bc6c98123039e05fc33641cf9cca05440c68db1036e2714503835706fd06be0c3817b1cca05447cf8dc8825740dc0af827310e6119c90a9229247237247428d931cca054405d83671222073a06fc02101be03fc2d980790256419474c412b80f23c0c1398599201e38d206fc02105ea037c63c8d5300b204ac70093471d0a0694717804b04e606bc13188450cca496c6c68025037a1774114943b069a37f20d7cd531c02123c6e490f71d961fb41e5412b80b206bc6e482d9025506be02c84351b2631e405d81a51c5e09cc420903708be118c0af86df1d0a13fc2c1856520061b8c1f581af03ba496412d8ca6886b48a4095c7911c5d037e06f812b20ca35a2095c05902563c0a06fceb70b261204026843509ae41042988d2b01be34dc09185c11a5e1dcc6a7816f0cce3f3469f4667860218143ac80028b8341046958123006e164c21a84d7216a4e8c3ab40df9a5609541eb8f031a5e353c13980bb1f92037c69f45319d6e164c33c860489a71ad43ab44cf80924fc222ac039006e3602095c27320c614c2010c2f50042133c68584a90256380405f8e870c6e115403c91031cf104ae03c8e7900ce134c01a9215225a4aec9b0917f10e63a14191840904ce)) (q (ReplayFast.packedGroup 6 0x1400e80b71a410016002800b016e041c088804700422bcc7444111808e3a12083c0471aa5001675b85931f9a002c0238021091a0ea40238021000a0e5469f400b8016011c03c81311cf1002e05b8047004201e400282bd0c0612a47e6911f1d6e164c08380cd0c820d2491a87ef0fe21df439584551c6a365c129820f0246002c10941079f9a013400280470042180c2549039022903961b3876c816f007407281072206011c01080b71995041e07281111f9a041c0238021016e354a088c107022203940238021016e0ea469d411181ca041c0238021000a180c80b8f03009a120421b82bd056a0a1c1d6925b0bba17843464107a20603960728079003a344a072c04700f239e47e68110803b011c010801d01ca16c200ec01d01ca15ca00ec08701fe039408380530b8615b421b80b908c6135c0238021006a022c39d8f9d003a4cbc0d985830b5a0a3c2859061058d007625380470042001401a808b0e6e1d4c03c84a90c8200741478d970166048c0dd90b51ba1041e04384a701ca001402380211f823f4c3f787370e561cec41e80ff00f2180c15e84a9091a0db491685930ae202e400e828f026a041c0588e351b2e015c1298123042504d625381b327e6005c21b8439078a280c28486e30c52173c31e85f0803b412c00e40e5808e008433d800501ca080c14b801c81cb011c0108fc10e663b2c80a80e4822f01cc4e040ff808e03fc0238021026a045c66380b71a1a2bcc6884117808e008409a8fc10e663b2c80a8d52803b0db47e0873b1f26181c334883d1f3a01e4a0482c504a22334918400580f2001474c801d20da0014088c047004201e41d48e34803b001402380fe800b011c0108131000a35a415e84a9056a0a5408b4005800a4194002906d218a011c01082bd02620ad439085bb258200740888145052e293450783150bca17bc5218a4f1742294a0a2c2bd056a094c03981450bce3f043998ecb0369051652689c70b4e471c28b881114862b045294111857a0ad452482950289007696084e70b764b1c00e8111002e1134271865f20da11fc33e81a3212d051624690591995045615e80cd090212940418eb7165e47dc90885af0bbe177408a826508c2141c18481a9044d04c60238021057a4dfa002c0471d0e04c47848047004204d40028d0f0b52355a002c04700420af409a82b50f32220c0a28005198e343402c92590dca3442002c48d084e001484587ef107235542588543273d05160238021026a0af415d8799056a128c685848d110622048458a290a4a183c30a843e826b011c0109103091a2cbc2e7937d107220f43fa84271a1a298c6884131808e0f4401041038c7a156a05bc84524b6015c2e79111048a0e22023c0b70952115c0818046822f18f45284103857a4eca077d00b03a903961d48d3e816f011c01d84570c06106424691eb04f246543f787f5107a1e4c93d866f016e13143d940b78f260a5c98380b681c708f456640b78c661ecc317862d0d62162c82e40a186de0e2a04ad2d90b3e3362037c1a10fc1016e2418081094e0ec40dd915b0eb643a4059404780b6008425480472742397c04a8d46808f01e4037805b004237dc72b80471cba1a6c2a8404780b6180c02382931a8e0694077406f80b602dc72e848b18b23154010803b08ae12a403793a11cbe351c05084ae80df016c05b8e5d008e008401d841901c636240728d47020637040bb90a700dd040e01d845723be02ec0d087410dbe328439f40e58c06119c86080ef1b82039472640e397e6011a050c0a1054502de02d80791cae48546a3848f05520082037c1a51c41011e02d8d0100b6011c05b8020808f016c02380211a0201e472b8df70076115c24682931a8e016461f816323c219940e985aa808f016c680805b095239840378647008e008205bc4a91cc2191c023ce5d0916011a037c05b1a02016c01080791cae4e3c6e08c5918aa072422b848d23d61fbc3fa87ed1fa620f4765932b00de351c071814509990256246845723d61fd441e94210fda3b2c9d68059099a038c97b9177053e04c202dc0950206016c01082f5016d02f6897813510e502de05b807908ae02f408b8e99020e3a5c241827b21fa15d42ce92bf0136005c02485930fee057c6cb87790246432c96981d6822f02f405b8457083221cc0ca8117206e3c240af8ead1c360ff495f87ed0fee4fe43bc8de303ae05ec0918da8826b070c1928206822f45fc14780bd016e115c08b827b0952172a08bcead1c36391495f8fe50fdd02f605b848d00f210642338117017a3a6474b8dd117e64294256852b1b2e057c89b8e68822f119c81b8f09245248e40af8ead1bc639d40f38da8817b119c05b848d08ae106405e84ad27da3ab205ed17f051e44b4204832500ce4d8423380b7091a01e46448419022e04d413d80bc826b3ab46f18e451cea503c6d4411788ce2fcc7568de31652391205bc1bf094e01e464480b722063a64241827b21fa026c00b8049225e308c99e818d080602f631b92d4816f48548a28e99002e43f204ac10300b6008409a824905ea123405b8277017a0254420903708be05fc03c8c890076115c20c91eb04f21fb43f885930e5648648418fff015e045c8fb8e9727f2374204ac457029605fc04a809b002e117c058828f00f24eb44278a1b1c69052e22b93ad1bda) (ReplayFast.packedGroup 6 0x14fc835806f028e0a32037c27504aa05540378174898f09540ba81e70a560e0426342558a7e055430182550c7a0be42a0855a84ab05d412a853f05b2155416c82a302ee055436584af079609dc203936b254e04644f24555829649fc0aa44c7851a1f2c7e6814a84ab095414641758302131c0ba4477817611da0bad06b02ea3402263c4c709321554153862e8aab41ac39a44c7a0d620fc3a48861289e33c2053c2a7014d09d613a8d890a5a1b946d54275849241ac66b922509163602006c833001a1e72048cfef28a202442aa931283f7379c14e81fa82ab122c0aa84c705723c240c0d06b0575055626381551e1205549128e5f04ea060473a42758c4a05520c0c05903023ac20aad06b02aa348a0fdc1fb0e8d055683581551a021e2c6908175a02a1d1c41e86971a49055613a906b0b7a1e2c0ba8a1710ca4c7c69085710bfe3cd469281550c4633920c0c49b0301131e263814b0f163912263c14b20d633ec2b58e4520ca38bc710829d013e4c0c15a84c7149115ae722856b26ce37b22b5ce430ad612340af863905fb016409182fd217515ae3848d808aab278c79f86bd02ba282494382e305ce08f495140e1809205ec070809c81b7048c06d4345868a15442b2443584a610d22a8c5350d7e10fa2a5c419083637fa2a1c06b0bb20bb22a0c6e50a590f0e3a0905682b700dc09190f102b506ae0d5817716060f0c1f28a02814f126c92880a68a5b016414e9258878705dc8d085c48033060c187801907860ec42da44d189d214b2188c31108c60cea16bd3230d4e0b5a188c581093e13fc6168e1709fe4284a1d812d27f507160e290990cbe1b4c30c41c5862213420bec17d1f9643fc50481c5066a198a226c44d0a2a2a6a298c577106908162148e42821b0814086842b0cc2000a086c00f0e6e1f4c39d878321ea04320f4c03f054505d623d91730c6a16f482940a1834e4c943a78175080e02840f441d3852a01ec0e9452f8752052a27dc3a10eb6062a27bc2971f263e7438d8605058a3b642c98a70834b0ea40d244e3811a0c720a3c2bb03ce092414f804d2476051a22cc45905750e460b88390899b41bc0a544c788a638d21e9c3d3067d125615c84af03ce12540a54445a7024cdc2268515088912562cf84cc8243114c24a803b03ce065c8a38f6d20621d043a1859b02421f4426344d380b2114c59c9118899b0d9c30444c7885a200c2aa44b790c21d0c3ee819f093200ec68984531eda072c7fa922e828f051c1e5445788a60ba2037c1e700de051c22b406f8932079c037814a845b0a7c88081e68423132c53e412580c2125442f9271072a1d0412685930f2608b40fa9112819f07dc2cf804508321df43e881250422033c88d447182de11c2258c47d0b0e49221bcd3d106f210fa257c6cf054512a632594588947192c815448f830619da246c27b262d11a6234843e833b2a3c25a8a90814b1b3c9ee400b861a002a02fc29d09360fcc27b8e67014a1e7c3ce819f033a3df4765880b0c0e456430291110c5a3af42ca805f2526209c2ea420ba572082a006c80b0019122e02c84288913399c7324485a602391a23fc4291c4111be0b682488637424c18d8687241106160c28277262d116e2cf93bb2235115e91c83ca88ab1a642db400d89360032179c32705e511360be848481c305ec07044439ece163a17bc53f05ed0cae29984fa80570c8c1954029805200aa179c31f1669007e179801e87572a741d540e1810a03821eec443142d0f1e20d83dd0a4a0f1a225c4610dad0dc629d8370888b118c25b4429893610a206cc17302762c1c85180d8886b0fcc160443188b61c42214c2a71dc6403a010c7091af648946f6804d08de3c0c2c98277004237ea211ce531cbe041ca26441f84a6058a20ec49d15a50f1e14e806110be49643a186e30fba47942b24005800a0f1a1ffc00508890ff6002862687db001424443d5800a15ea1e8c005192d0f2e0028e70878b001464a438f800a32421c6c00519490e2e0028c1c87130014610436f800a33ba1a9c0051a3d0d260028ca8868f001464d433f800a15fa198c0051c7d0c760028e92863300147534315800a3aaa181c0051b450be60028e588577001468d42b9800a3a8a154c00519250a8e0028ea4853f0014750429b800a3aa214ac0051c250a4e0028e80851b001473e4279800a3a0a138c0051b2109960028da0849300146cf4245800a37d211cc0051c2108ae0028dc6844f00146b9420f800a3772101c0051b6d07e60028dda83cf00146ec41d5800a373a0e9c0051d21073e0028d948387001471941bf800a3a3a0dac005190106960028e2c8347001471e418f800a39020b1c0051bd5052e0028e3a828b00146bf4135800a33e2098c00519fd04560028d608147126c15383672002028a088c6a702c90366180804100060364215800f06a5041e72685fb1cc103fe41590ee816f0fbca2d406f8a5601ba03cc3e91405011e1988f28803b280c00e4021a01e4b6466c401d8ad614cc00e400d9d96003200ec5350b6d002e26b818e800b001400e828d000a011c01082bd00f2007424680ff016e0c0c86a845f0016332c02c9015153e34a414e92590e82173c2b8838f0a861ecc2258447110601ac28591ab057102de0238021003a001403c8cfb0f96332a03cc01d000a01e40988d128017)))) (q (q (q (ReplayFast.packedGroup 6 0x1e7421a400982461e043c186e10e5e2d6c004821283a30d5c5848138801b00342f641bd801a3fc20d7c00d17d906ae0068d6883430034697419f801a351a0cbc00d199506060068be882ef00345ef4175801a34aa0b0c00d1a59056e0068d4e82af00346ad4155801a34ca0a3c00d1ad504960068d36824300346ac4115801a3552085c00d1acd040e0068d3e81eb00346a940e1801a2faa06dc00d17c9033e0068bf0814f00345eb40a3892e055a04fcfa70c15024e0c78f8f06a501fe006811480df1b9424b8577101d01ae05f829480d340dc0bd84f880bf14dc0dd84a70ade0f943ad4059a57219aa023c023002e03d201bc03701b50036023806f00d6003414e90150f961d1c7ce80591c864db42428dec80b3016402390150e8e3e7414e806f00d611f400692cb1d0a4db47008e8909120fec933914f13be057c6e48d93024601a202cc047202a1d0c395874100fe2a7c2e787cb00b201ac037847d001a027c051925b09620bb470c8e43002e009402f809304fa499c8a789df02be37846d380bb02b5028e04f8047202a1d1c7ce829d00de01ac0068e9726da382c9808e9a813f0554023852d07021ac401d8419202a1d0c3ee872b0e821f4454f868f00b200341a0919d08a61744264810509ea10b421788070b36200c11891630fcd024e0068e7324b639a2037c047153e173c006829f00de496c0df406f82aa011c3e5814b00d60a7480a87471f3a0a8c45c83cb04fa012c092406b801a41ac69082bb093e16040238a9f0f96173c67d925b1a264b2c6858453078d017e023805f02a901a60cb874505b501861a2843e808f41ac0238d0120d60aec00692fd1a41011e02c8047001a018472e922504090186035804708fa072403481550c064bf419d802d0822041c108404780d601a417c8047079601bc0df8fcd051a114c030800d053e0a9c0518ecf03ce1d043a185370f261cac1368fe906c6438c124406f84e6012c0408155001a0a7c1e58603054612bc36e83f704c621140128d8d24b608a42ee8b2517022e34039810b157d01ae034800d00d60a7c11c8583035601640f380a3079501ae035800d25fa513c70c406b801a024a034c00d00d201ac03780939bee4db472e406f88fa00340c291ed1c3101ae034800d05f20a7c11c82770b0648e41eb81ab099e052c14681e70492016420c80bb035d01a604f81c900de31940bf849b001a41ac02c809305f20a7c1e8845904ee0a3415383c308523da43e8814b0e86012c39580a708a606fc4228665004a01ac03481bd03a1029e01d8f2b1fd20922049c17f08fa278c933847e80df00340378de103ce4bf46e0406f891601bc13e804b001a055402c82db0e821d0c39580a705f20a7c0498481051a106401d8263019e092409092370c9a06fa067c07f017605848a5815a81271d9403f805904fa012c0cb89df24ce024c12440a78eca01fc02c827d0096065c23e92250876277c6c4809382be02ec01b815b1ee207d4218406f801a052c8478e42801b00340ba809324d611f403780590a7e027c29686e5014e10641c0912b0a4a03846f240a780de40543a38f9d0f960a7400680931cda05d4935847d1c0238bc4ef848881270554301806f057a14fc29686e5020501be835806f05760034037809320d639b468540938832016489580a702aa01b420c809300de003424c853f20d6027c0678ce519e221843a087470f662034292863b096e12740be8d071a4a1b942bb86cf0549033e0378180814f01bc83582bb289e024a037c00d00de1c24736926b08fa016424c853f013e394c6fb841910c21d0489587b31b821494070406f801a01240aa82f505f201bc0f380a7051a033c15b84d7028e0b6491d82a302960f2c367845a828f08e44308747054e20f40a340cf801a01bc0f380a7051a1064061817b07a201240408059093204cc11c819f10c21d0426984290f6606fc0a58525201243fc09640a789d216e46cd406f801a0dac010d11f051900360ba800d00de12c40108155019e395c053862507ae388486f8e52814f00340378021019e398437281750962395c02c81fb02ee37040d080a683f7055430191b1202e388472984530845033e0378175001a11f413a829d0f9614b43728e47009649a49768e77236e3792037c02100de37dc2a08e1c804305d4006922500de14fc0aa8603019e07ec70e86e50042107431d8e011c16167c2298b8b171e4ef437641fba89e0032067d44f1bd902763c2860a80df00340ba806f04ea01644308741013a18ec17e409da44a05540af816f262e405c13b8e65019e38a2037c06f0127398437280591b7501be0ba800d08fa09d40fd8de7053a1d1c23b8f9d1cce39dc3e58de5229e391a006c00d051a05d47e6814b00de4abc11c400d82ea003402580478916052a006c49904ea01bc11c84192722079c0cf817501020274006809307a20aa404f89fb029e0a9c514804707ce1a2a006c06f0472067c12a817500de08e4006903705f1051e7fd82a2801b05541c783c5093207ec6f38473001a1d0429385291efa0e5430385952731027624c827500de08e420c939103ce067c0ba8147013a42f40a5914f04e60f2c00682f8828f01bc11c819f028e095685e814a828f01bc11c8175093209d420c939103ce05fc1e5800d10820be2006c3f3001901be26382f904aa) (ReplayFast.packedGroup 6 0x173c2fa85f106ba2b3202fc4a7010612042a880b4803b06cc00e828d0576160c1ed8df900024e8200ec0190366007403393150dde14d4329401d81c6006437181bf0926109c27040198366160c1ed8a030ad213fc02f863d00f6038c15d81bf006a0074146808d20de022400c814a803b038c0d9858314060f6c02f863d00f60aec824853508ea2bbc9f4832b0232129c041801d09a244740a58143002e094ca2393f309e61cea046c73d0b064124292808c81c70f6c17c405f87b60be402f80e304a6052a02fc1b30b0615a4824853514060f6c1958119094e115402f8f0924721ba499793a10dba1dd413c83731745017e2c190490a6a06cc2b4832b1406046422a847515de4fa41ed814f0432017c30c861d065a0ee457d8191009e04cc07d80232289017e2c181b307b6129c374805f265d03ce07982a28033160c8248535036615a41958a030232115457793e907b6129c0af83cf07fe050c0998019029d038e0d985830ad2140427f815302be038c09b832f02aa14440b2415582be06cc2c181ea826f0f6c0a840e38366160c9f483db0232129c9d780e3026e0d5453741538366160c2b48501209214d49f483db0232129c0e4853f02a64ebc78080e282a72c2c5908ad1164e054c592832d1636055419f83d3102e2c7442a83a5221a1b6c3528b2282ab1bec37f8b23163e19d415541538dee15f419b41518366129c374855c81c7038c19c414fa7420a320a1c2bb04420922074c30d01d212e208cc0810551045637681a908f24ef2080c47d1e19033e19a80630625031e3ad83e515dd02ee23e84a103761d6c8ad869d016502d637781c10229029e25091a68103001c080875c804f12442fe40078ea20ca432b837502020c7c2c380b5035e029c06786e5004e05dc0408006816b0ca432b8375028632ac65b8587184e0b2c2c3810106520c7c040c2bd07f6104c9c3406d88f23b82013c10100da009c1fd8b8280f73c3c000405f8eea07ba02cc04300022fcc004805905f1010e0008bf304720184004804303f63c24101405b852e291a021d38d00c10006784800920ca018402d824900860a346d9816308e21064a37830110d61e543a9877f0001010e0a5824900c2010c17c801b00c200241be827b21fa005c9b084151f3e079a021c0430602094c940889b0ef5016e030800906fa031a004c00920ca006c233828d0906129c02f820b09de13fc11c8249037e048c14a4009890649cc02d90650036119c030807b05020204004409b883e0912040c14b04a60be2004c28d007608e4124814b000a002203dc05b0036119c030837d07da162418484111689016e00d846720ca01841be8483010209ec420854d00b6026c09084a522fe21cc0a88153087e17fc0aa80bb05461624184803f05aa2cb408c85d280c341940304031a21602a427c8313029e090c018406180c2006c03d931d079501ee2ff86570caa193c14183dd09061b4c2ff82830c42187c00d8081016a20b403d40b5894e0ec2048d29106f60f8c05a406180c202442368fee82ab45ac1ba811587d202ca030c09108ea11b400d83cb2182045403d8061024300540df4061837e0be4860828d08a6017495c82490472048c01d8483010201dc39487270e5a1e4c3ec8777054649ec90283fb029613bc85383b700c101ee00d848321824ae41468121229e08e412481bf029601ec02e845305f20a1485541158036019c42290c125720a8c11c8249053e01bc6bb81e6817718340f440918036120c04883cb050602ec9b2910323ee2cbc27e85d7022a187431081010b4104562ee8f61007e0e3205dc01b257243041418483010235dc05d811502430a3411c8249037e08b409187670e560d0205dc6210daa048430e8101094e10fc299828d0076106411c824907a2079c0df81230cbe02ec249805d08a60d0439487270e221f640fa907482431f0411c824903ce0a7c29882a2822b157c29982a907a23d82048d31d003701fc9b38121022a01fc0bd8709091a063487e801b0c7209ec048412182f621c403f411580fe05ec384817500fe05ec912906313c612b408190fd0066120c0e8816102aa0484438811483a3049420c8639034207dc05d8871259e042c0ab910100ba43ca0bdc1d100fe0ad40bd86351655074614b819e830b0a5c514417b833e0ea414081028013002494040378086094c0919121006d04860378120813b02740c28103033e012c0bd812523622c3c976815f02b6068414b83670fca1ef41cf814682f702740cf8185020611f40e8914f02b60a940ba817b056a0a5c13e8274854b056c09180cb033e0fcc0e482b5052e291c69a89c683a30a940e88174854b068404e819f030a040c23e89df271a056a0e8c09d033e051c1fd81230196072415a8297138e0744523429d89de13fc0ab829588a60e4c1a0427da7821e7c7be8793070e181a13ac1c90822132c56c4185813a0ea40cf409d88fa1c2404e8277030a278c78180f502ea04940d084191e3a47fc24393910215027613a815b013a513c0924275a44a040a04ec709013a05d42cf87c5028d027607a92250e123adc081800d02b605d42c9809d19b1095633f844a8463161c64e422988f203d2109c6930d2a2e8c1a440c7879607240c6824903ce429c063814a842314ac2fe41b5a6ca06d2102cfcd051907ee93d82971dee)) (q (ReplayFast.packedGroup 6 0x540da406da2fe0482005c00300da0204250807b00be01c4015809d0016020c95887d50c7601fc0529319013d02960018c79191209745e6409f867208743538403242650cc5d1407f99763a24692833905fe484c14782df1c8d002e958800300be1b7404084a100f601c401585870c76027c005850f23ee01fa04fc3270d261a5408f8cba8017000c31d80d900e2128403d808300be1b7405b808100560ce410e86a7001650b49de84a30d0a1a0c1ba83610a3e14148bf82cd06ee18441c28e768017000c0388081094201ec10e802b067203642c98587013a02dc04f8e891cee38746928171010a1f5c0058192813f03642c9806d013a017c36e80b7013e1b3c1b68d06813f000c0388081094201ec01583390b0e01b432180c3061a1e8c899850702be47dc04f8d131a1600ec22980a51a0d03660018071094201ec0018081094200ac31d80bb862e30f205bc7d5000502766988002810b27a408b89dc8107000c25081bb0eb6160457780b30d86417a036c63b00060204250807b00be01c4015806d22064d9459791f7097e21cc8bf850f1e420b5c2f08ead1d621b944ec8a2700e62a32036c003094201ec02f8071000601b404084a1005601fc19386450ca21a4c7dd8109047d01fe19c821d022101b6036800280f7000c03181b7015d01e6001847b0a76038a038c00309420abc0dc80b280bf4dbc00140539bfe01f47064045a75e210a020c0bb000500768818002803708e423e93ad1bda18941e78dfb02be01ea006c77123d20d02003c0830007000c03f8e6d01ea001c856805e800f000c03f8e6d01ea001c0d584190e761ccc7c9801b003204cc08590ef0c0e4fe408181a12702003200dc041034200740cb81250036067c001807f1cda03d403c810b03c2051a020c05f00f21cec00381ab00fe000c73680f502160104022859f02064cdc2269380808b001c0d5800300fe39b407a886709ae4cdc9d281028083001c0d581bd0082003404f4041824a006c0cf815b07e606f400381ab0e721ddc39d880d0f863e7403f80031cda03d42cd8147001a15dc45c839109b61c340ed863f046e0d2a00dc01b01c201fc31d800301021c240cb8e6d01ea097c0ab8311093a513c0928035011245bc8fc81bd020611140d0401b800e06ac00180e100fe18ec0408709032e39b407a825f02ae0c440858497093a513c20c873b0e663e4c9a887af034214940be815b22b2051a003c07f0036065c00380031cda03d412f930302ad001e001807f1cda03d400d819700821e2c0858635033e014c0ab849108a641bc08185bd01161dc4399824d2591000e03c8003000e01fc085817501ea00740cb804500e2055c1cc845300ba04942c38fc10e6646fc66787d909ae0474212935680e310f40cf80f5003a065c24b841901b6060402981ab1f821cec39987af1f263e7406b85270c0a054c2cd8595106e209491883ba80a74c0c03f4045803a065c03f8175008a0384029847b0c720274081825f02ae12741188c9d028e04942b8812302da3e6c03787370e72068409d80d90e561ddc042815b03b606a41f7807100ea015c22482ed09fa14342eb86b302322e8a038c7370ea61ccc08182bd008a10641278071021902760a3801d032e027412f8156813b01fc31c847b046232740928571024605b47cd806f0e7206843bb81db07ee188c0ad405382ea01fc0d582dd024a18ec091816d1f361cec39c8f93107a1ddc877810304c6051c2bb803d1ff6076c0ad828f016d000e085800300a605d403f8157093a049400e8123032e051c04e8fef0355027609285770dca05b424b80db03023e6c39d8739107a1ddc7fd862903b6075c11d83c907f2066c3a6882924623e5a029c00302ae01fc24e8b9280070274001805e803b006c00e807e800701fc00180530206513c0cf80a3028d014e965807e800701fc23c8003086e014c092859302ea4af40d5405380fe11e4961800389ae00cc029810300ba05d409281e502da056c00181ab01ce41a40cf400382da048c0f2916f0e6e1cac3a9803700ea000c12786611f2d027603f8479086648447ee8593032e014c08192c109d606aa003c00700fd00460088f6a80f301fc9b880790f1606aa03cc0810b02127c04e819702aa18ec8ff807908c63ef412f8157062213fc80188450aca0fac85c86a72402092c3774155813a00640cb819f024a0bc40a341538532094416241518b3e3b0a0a7c4a1010602bc01884c0826f069c0bc412984b60b9a071c5ff01c5047e2078ba28233118477740e38106128421f408d8b4606e41f080b280f70d9c7f3407984524ad200cc01900f21e2c03f40798032051c0d5807900f603d416e819f008201fc2c2849f1f823ec439d8737001a1b347c98f9d274a1cac3e986050206164c2ca808d02ae0ad414b82ef058a1c143818b6b16ce2db403985e3053a111a046c0410302036c3b890230682093412b825109ae04a40ba84b3023e1d2c14883f1058d01ee00c937100fd01e600c805f80fe065c00d801d813a06aa00cc3db00324cbc2c281b302a201e493140198032007402f8695023206cc19583db22060be40df8493057600d403d86ef1ffa4c5400b802521b610e423290472752164203dd103037e124c34a86e3094e020c29a86bf0dd6421431e82b91f821cec7c9883d0c0a18bc3148593051e) (ReplayFast.packedGroup 6 0x3c00c8011004e014c00a914d0386106c02f803f031d017e0018005001e45340048203218a08d40a2401580a6009c00a8011001e0014004820f066214ac1319435079605ac07284e280a7009c00a8011001e00140048637041e0c7419883150a56098c271932710723fec1478fab079605ac07240278012079c013805d08360054008800f00321f04002852b00a6037c1e54053800a00d40fb805309c61cf43cd871d011e04fca1b4053801e18dc1588fa4804f0054008800f00320c7431b837f0012075486280e7039e503c1e54015837e0044002800f05ba0a3400481e7000600140078019057a0bd401a80870012208c399808f02860ffc1ec84e9208204cc1e88023018200a428f845f166100460078019053d003e001806900061f54004806d001e152c02f92fd000a004402984931c3600246d98005006a01f4701812704210046004800f00da382c004806d001e152c6d992fd000a00d42298e03024e14ac013400f8006017c97e800900da1284002803500d6005478e92b10ae2143428c851301121ccc98c87e910ba003c7568009067a125c74693cf1b95003e002803501121ce43bb873b1f2618ec008819d13a62acc54c807327c22884403800f10de29e41e686068023001401a8011263600246eb84531b990056004806d00be0054035c005010e002409384d504ba1c2a00ac003001201b497e805f0c761284015816525624c642b88005006a022439c8777001e18c474d8e8904ba3ac2007c00309420fbc1688d5d03b10016002944f000a003c03580150eba3482036c66d000501ae00180050942002429f826b002a344c00292b10ae20054248841b00d614ac6788d2503321b942ac406b802a00246724015813a0012009ce731ff639da007c63b000b000c00a800f00260aec00282b9029601b414782cf205a3c0c77b80ff0519001600a82b90026052c15d800f000a01ac00c8009053e079c146852b0832167c24b902080d7000c78182cf013d001600982bb0012437c14681e700320f5c66880050795004e15d807f206e057c97a8009003248e491483cb053e092414685a503cd003e15e82f5057601fc00783d10006210422f802b04e64dd48268325081201c2007c00903ce005415d807f001e48ec1e5801900263344002c31b053e052c0028249110e0c1a009c01505760a3403f800f24760f2c0048494801f01fc00c804d001e101c13b82e305ce0ae4126828f02962ecc146400f809200241e58083001e1f041e58049009a025404b801300d6068a04bc0090406075422b822a80270d9c2958013279502560a2827108ae073a009c76b0ed21c6c137801308b9020e10783190662503c181400f800645fc1478873032a0f2c024804d00660024041800f0406089c11580952059003e1b3852b04da1e543cb877f0ed205240a68169001e051413890350b3e04f2041c1f904ca05a420b407f800601a6041800900d2129401582bd05ea019c05e406b851a06241744069803a020a00ac0590575002e8c880028013000c0058009002a0f442214015800601fc035803500d2002c004846707fa005415e82f5034e4c941e89153055e4d84059802308d605741b1808f0e761c6ca1b814a80ff000c005800908ce0aea035c00b0546000c00583cb00d20af417a8009034e00641e8806b03e2092401e82b90c6e00fc9608ff303fe306428984e71e4618c2035c0030016002400a83cb07a200d4034846707fa0af417a81a7264a0fbc204840106724134062846b02ba0d8c002928280d3000c15e800b05ea00241e880a0802b000c0048263002a1d3c099848e802b000c004914d0016119c00c81a7002a01ac79082cf05aa01a41b884430c8a1a4c1a486d713c901ae00182630012453400584671f5601a61e583fd057600d4047873b1f260ae42578606802b000c1318009002a0abc20082e4802b000c1318009286a069c99282bd00160bd400c86f300d24d7c170828f00d60ce434c81b5069200541a3406b80060a3c005800908ce0ff4062807b01560d8c15d8035284d01a600182630012069c99292bb00d2018c09780c5015a046c166837302c901a6001800b04c60024a1a914d0dba0af417a81a7264a01a4111806b08120f4419c406b842604aa034c00300120af417a81a7264a02ea00ac6e51ff62c4c5ca88390a9e4c9a004c0030012440c05b40098016002400a863700d60bdc1514015801601fc004c003001600240528589057a0bd405f8015016e12940338b2f23ee140c04b887300562bb47ff85d705ae0d5c1ac83ab277a148c034824a817f000c00582d500d902960058589014a036405f80830006001c15e82f5094a019c9b28b2f23ee140c27e80971ffe17942f1852306c21a1c276804901d102fe00580d90c6e01fe03f82b880d7000c005829b057a0bd40e9806b165e47dc281803f0bb216ec05f80ba81b3000c00580150b120af417a80b7165e47dc28185d9017e1bcc19c86a701e502fe00182bd05ea0c841578670816f002c04140a58016020c001800b0b12029479080b723ee144407940b78006029415682af059e0b4c00583090b12020c00182bd00160bd42528067105a081c1a8934f1632052a052c003001601b204fd17f037d01ae001806b0631020e090800280ff000c05f823880e3000c420827308be4dd409440158006))) (q (q (ReplayFast.packedGroup 6 0xfa046c08d0301027604e80b4819b419406640e580420ff2070c0210285036e04e85648183025c25e40bd812e12ea05cc101004102de0558370813f0084124409ba4d6008204ac3df01270d5406b4063a66e142c9c0400d8322003202ec04f00d608bc18780c480a7008c0608178801b03cc006805d08fa3c3404b80431fde041c36e8a8b08a602f201ec18d01690036029803d01d2003400c80f5001a02f40798587026601d4021803b012e0bd4229849101de036c29580630142024c04a816b028e05840328145264e02b441c828f1ff5025602184190bf9024e021841902be17f2031c13301e6161c04b804305ea02bc05981eb03e2008c00b80632356055c0af834d0bb603ea03ac0ab089d003605e80750019022e5fe834080eb00e4079400d8086114c07380ff109602dc03a8593215a46fc39d873709ae1f0c3958145001a0bec1878c0b028d01d638a804280bb03a401ec03d017a03cc02180f50032039c1cc908f00a500f605e814500ba010c22980f300a60e64073814d26ce118c07f803d0dca01d40a3407fa3aa3c8405940758a7e010c5468075073a47540e380da80eb059c411930a80bb010c22980f308fa14fc04b8145007e4952028c47d0299010e072800501e500e604b8fee8043064401081be804f0f041df830f003d00860138039013e01640958020807300e488f803925f6009c1d4813480730a3409580590576009e02180f3012a010c0a58039004e017401a80f304a645bc39b872b00ea047439d87831f3a01440218087208213a405c845f0b26083417d80fb004602c414782c107f6024a021d2fb051a04ac950845301e600d420d80cb0b7a0f14249908b0116109c8df87710e2a1cec3ed84c5049a19bc38d924d09be11448c385d10ffe0f2c1b487e6807301fc021803880ff04cc01c812b17e60aec07883cb01e60a8c1fa82ee807303cc03f8039012b13340d2407f807201fc04a8bf305750256095829280ff00e4301812b051900e666882bb0172164c0a58f8f04a603ca013c027051a00e41b7807f02c6026c210407f804e010e97d828c80730084013c0e10256009c021836e804f114c0958493071203841c5906f0e2a3f043b891bf02c6164c337873b0e661cdc126825704a21c6c3ec872b08a24d5c0e583410796461c1b284c3020a1744906401580720b22002c095000a094c00a853d004d005603f8d25012a00141298027002a164c0a78123026d053e736807f19ad04de01c937a800b01fc9658cfb000a009c2c9836c800b009c2dd92cb1c89000e0018005029d00c609b8002800f00140018007006106560038616811b023400140c7818e000a05ac0b500050646002937f0005063e00283130005026e002809a8123024400140a7814e000a0c6c0070aa1062627d80028303001c1bc417d800e11a2083c005020d05ee0028774819b00140664113800e044a0bcc4f9000505de00284ca82eb00141a14171800a210a0b4c005161105960028aba82c328cc001415b95da000a0abc007048d0556120800282a70bac001414da672000a0a4d1db0005051e0028e4c828b0014730410f821e000a09fd12f000504f600293aa8277171c0014131a3ee000a097cc89000504ae0018005274104a69b28002824b2cbc00141219b62000a08fd2470005046e8d28002823345fc0014117800a49f208ac00708c104464398002821b00146e1410b8f9a000a084cf99000502c60588002820706e4001406580ca000a031c063000503fe0028e5e81eb001472e40f3800a0be2077c00518b503a60028d8881cf00146fb40e5800a394a071c0050c790386002824481bf001415940db800a3702054c0a900050366002841081af001420940cf800a1032062c005051502fe0028286817b001472b40bb800a09a205bc0051c4102ce0598002815f02bc00140ad8982000a055c1a7000502960d68002814306c4001409f800a04c204ec4a70005025e250800280cf019c001403980721e7c3d0877d2599025600280270b76397c03f8027002a39b400285931a024af46c4407f8006001401385bb0b7e4b2c00a81c908f2128478190172422029c8d284d700fe17a42f5927d1cda47b428a9319011205fc00280dd1d5e39840478f490ec6094c6de408f800a39841d48d84811300142658083939629cc0398a14802b000c23c93390006001c0028479094212ec01385e9259617ac2dd85bf00fe47b408a8df71bda005470e407f800e112a03ec00704a900460018005225e210c008406b8006001403540718006001411790c303fa0c4a035c7bf1b1a0c4a034c003000a033a02fc00300ca08f42604053800a3402022c0050646172201fc007035100ae1298e46804f000c00288a908f210dc00b84a109822a842898027002300442fb40278006001423c8437002e13049158044803f0014144401584a61582008d12f1f65003e2298e0a8013000c8c987390eee1cec7ce8f930e66106424b86051f52035c3d785950b3603bc29383f30aa50016007944f003e052c001800f00221294015806726c20af417a801522fe0a3c8968409000a00d40438009205a1c6c39d808f0286099c18582f2803f000c0038015001e0af417a8011225a10240339361094a00ac439936504c2486400f82f2802b000c1e5801122fe0a3c0028035001250a40f340118006) (ReplayFast.packedGroup 6 0x274c1fd8d7b01a6006a014c001012e023c231847b000a173425a84ab0bde00a4087835f027100a6042851d00ee00a42f18124802300040108031007e014404b81150c2601f40e68ed30c2612a41da8089012e064400f801100d2141486180430a3d014605e8000807f0084000803f1e8a1b7423d80bc807f000404b805100de11f4847803e80df014401880d90042000404b8af10326016401f847b0189016600085810cb5014601880d900a22bc40c9808a80a3005401c80008087043c1ad813880630084000858700a200c401ac095013a0232018c051000200b42c380190042001404b80890062050402c808f077200d44fb86ff13d900d600080810b0e07cc0f780a10ce61a4c8a98065015a0a3c016804315d200d40374059800201442c38019012e01fc0464051800200b42c380210102001404b815b013201441d78397011201640a0809f0bf21a4c0b0805f0292077c042409f803201fa028c0990042000404b815b0b0e033c04a810d06b202ac04e80c9005a00142f980510281027600c8097007e11ec23e80c48133000404b815b0b0e006401083ad03ba078c0678111015e0d64012c017004a044a04acf450dba11ec06040938d6e0272047d2890a9202ca046c08d14fe29f437b8a74811b023455c87051551023637c86ff154d022e4fb89e70df227d2044c283002901de0af80f680df00040168019000a0a8201ec5671a15008601e8a41004228bc37f86fd147628dc51e85ef0a3201ba010c0210002025c024803b011100f6000803d0042000404b8077145e0254024808986ae01ba03bc001147612d451b847b0e0e1c1451e88db147d01be4e28a0d00e628c201ec0970079010604b847b0079008600080970032008403f8a40804300040168019000a1b94742400180420004079809f00de010411c406f8002006414f86e501e62904790818480830fec0918a2f0082271202cc0ab081601ba000c05901e6008403b800101120f2c07283f513ce022c00c80d881170a7c37293d313ed0226079827f0a5d01de04f8059004204ac15c828d202e0aec03b83cb01c627c4070846f021608e414f80b70dca1bb4559407786fa05cc257825880b3016415d802100da0a7c0af8feb0e7620f454280f280b3016400a406f823e02ac23580ae80db006405a4035806a3be202dc3270666035a02bc5d7024901367d88e0480970df4006803b00920d641d383af138627544e489d704a64cb2024c15b01ad00ee0ad8092805b00e401680190102025c7568cb3256601fc75886e5151a114c74c8067024a150c09f85e522a6289c03989d8805b180c0e4803b000e00b201dc00d00323f0439d87331f3a1f64024803b0b0e2a0c5248f21058e2a3437f8eaf0322151c9ab8e9a807701248df84d71f821cdc395803b012e0a3c05680b300ae019403b811d0102161c10a85230d4e0422024c0190102025c229812f00920a3c08c80ad0166005c01280650142161c08491530d4e044a024c453001a3f0439d883d1f3a3e4c00c80491d5e3a5c09282c70b9e181c37c862a809306447fd8e9a805b00b40068cf10096012420c8d1300ce04640928153051e173c8038ce4809701240c88d148093114c20c8d21012e161c03f8d250dca2e240f6852b0a8a33940558b10805b01242c080c70b0200b2024c01919e100b600e8a35003214fc00791bf0e2a00b433780cb09b208840c58c29184a386c70e8fa915d61654366881907a900b600c91bf0e2a19bc85687370e561ccc3ec853f1c16022c9ab401b94ba03444e74015800e04ac1468015000e3f340668238802b001c00a8123013d0056016800702560a3400d8481009a10dc0798593002a052a016c007005901060b48357027100b60958204803703cc1fd82a2800f0034028802d08fa001404b8069000e005c024804b015a04fc14780c302e204e400d803d01ae02246f682530057020c51386f90dfa289451181150399006e00380490096005c0568097027e05c40288069018604e406b808300560032003c0072352014400d8041001a03640bb805a8083003431280b902fe423c1d48db91c86391c0378d8080370034028802d000a006c31289f91c01006e00d847d013202fc0208051012e001c05980b1235201a4006802d1b6649cc08180051c02114c01d8c27185608cc3ef8f070b9e164c86182c30bed010602881911c15001e036800700ca04f40548023008102266f8901d1c0d0106006819100a2006c6d9804102ba149470e8e0b0706386200dc051000a0644006802d1c1638747008453003501b623e80992352029c08d8305000e019406f83e902f604f4061809700d20144036813901d614640c3861a80db029c8d480c3000e01940bd847d01320c1406f83e9001a04f40368625017202ec041802b87f6023c0158f4880db022403585ef0c35001e8d4809700a202bc8478006805b11f40a68e1b001a028c73a847d012e023400283f3005a01b406c8a6706ce372c6ea845314e500b673a847d24e636a423e9273012e01ec00683f3011a05bc09180e902720d5c1a880a7005a087a074c9c51382045c4e540e7a84a430a051c625001a423c7228ead01463ac2048c195012101ae1a7821b01750176027805d00d6085c03840c386460c8406f401584a60052008c011016102d60c4819280a7030c029403d807a)) (q (ReplayFast.packedGroup 5 0x161c2904011801e000404b815b000e161c001813300ea026c0168019000a033c01e83590bf207740888025015d003e00180070002161c01084f10069001e0008039001e001c000400f8002000c0108097001e00a4008802300a6004c08785190a2e023425f8675060a00bc309820101fa005c0bc40138006000404b800f0052004401180530042004c05e84bf08f6144c013801b01f5009e010928f0411004e0018001012e003400780290022008c0298021000a17bc04183f507f633c4013808d0a2612d4018803900563f0415f82530e7620f4009830f1bd900c60018001012e014c00680f901f6057c00b804f1fd602b439d828f1f3a0b141298dec804f1b2c33a8305005e184c10080852266135409381511bd9008e0018021000216043ae808d15360c1401780db0a12144407c40118002003c00180210022160402084bf004617bc04b801f0bd20c3c02780708023025c03f400f8002025c007807f001e1a5400180210002020404b85810082008c008811702b601141d3812d008e14842b180ae8023000c000800f0082008c09d85810022025c75c80270062158c29080ed0a3500c60aa81750165008e06280208023025c049808e801f00040018021012e003c00884ab0c621604182802f0c2612d4029807d01fa006e027801e80230ebc06c400f8002000c0108081012e15e406e815b01b2011402d803b025a008c2b040038036000404b807f00060044010803f011200c4000809701ba045c022805b00760e5c1d3800f15a9008e039804b13b1003e3db8081012e063c01180770a7614e401c80e7003d000e00d8011004200fc04480310002025c34980290d4e003c021808d0116146428983a10766062c0018103027e008c0ae800d28a217bc04183fb1af6012437c8a9319b6275a001c001012e02240c5807b07660204002833900ca017c0418003001a0fec0198055044a33c413f8d7b00921be45568a93151610ac026404994ca276406a8a948087000404b801b00fd003e00d8001012e01fc0008097004200fc04480310f6e01ec0af86a700521a4c0088081001e017c035812106720efc1f080b2801f00340008097006200a4008808d0a1a04c428c8005004200fc04484dd01060fec0078a8b0df22a32014c3590091006e0088021007e02240188001012e1604036810b0f6e01644f6804906b21922008c021007e02240188001075e0ee4008858102161edc4f389ed0dfe1c1c4fb89f30082236a008c03f00420ed41d183b9075e02240188001000a025c047801108c611ec2e6802913e218c43db81cd00f60564081801b00be0d74793401b800212fc28c800d0106) (q (ReplayFast.packedGroup 4 0x40028e8908a6005c7588635150d00260008017001e05dc0a28007000a002c0048e891d3641bc723400b800202e46928001003a3abc09884ef09fa04a40408eb11c8e11ec8b787330fd218d422080570ae2002c28681c50aae3d8403c8de4802f00040078177000e00140048fc10e763e4c00b8e8921de391a00bc001028a3f0439d804f061e13da004c001000e003c0bb80b91a49001e000800f028a0fcc0038009002a004e0008d24801300040308d24800f0004009800f000e3abc0008dab003a0e6474d40078002004c0078145000e3ac46d58cb5197205b4091839900123a6a003c0070002004c0078dab02da05dc00b827f0c6a2b5a003c013001e001c0bb4017800205148c987370ea61cac6d580171c8d001e000814502be464c39b87530e56001c6d58017824600dc1cd842b25ad001e000800704fe391a003c0010392021c0c580791b56391c31a92170daa32ec1cc80071d35004e0008012801f00040078011005a004e0028e8880230004151400f80023872003c08100ae4cc40984003a13205f2000c0010042001c2c3800f0022000c1d780948023025c04f4003801e0084000809702b605940038587000604cc04d8019010200440c1840503d603e402380a509ca02b455281250a0a004c95980390bde17a402e801e8027) (ReplayFast.packedGroup 2 0x2003400180128003000430180148003000401c80108007000c177400180023ac2001c00105460004003800f07de05dc00b8009000a019c0948131003a13f40318eb10102025c23d800b0daa000a005c30f01220ef2002c0011d36)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30641 : (runProg 6 (evenMask 217) (s30641,get4 s30641 0) p30641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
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
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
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
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6671 := (m.poolC false [45, 63] [58] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  intro h4 h8 h21 h22 h38 h46 h52 h55 h56 h72 h85 h100 h108 h110 h116 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u53 := (R u55 (R u37 (R u21 Z2716 21) 37) 55)
  have u119 := (R u55 Z2806 55)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s30641 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z878 u85 85),(R (R (R Z4774 u8 8) u72 72) u100 100),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1640,Z6204,Z1640,Z1640⟩,⟨(R (R Z2748 u85 85) u119 119),(R (R Z7447 u46 46) u110 110),(R (R Z2748 u85 85) u119 119),(R (R Z2748 u85 85) u119 119)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z3994 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1140,(R (R (R Z4860 u8 8) u72 72) u100 100),Z1140,Z1140⟩,⟨(R u101 Z1938 101),Z6572,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2979 121),Z7745,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u27 Z515 27),Z4292,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1324,Z5182,Z1324,Z1324⟩,⟨(R u108 Z2203 108),(R (R Z6976 u46 46) u110 110),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3276⟩,⟨⟨Z708,Z4592,Z708,Z708⟩,⟨Z1504,(R Z5748 u56 56),Z1504,Z1504⟩,⟨(R u108 Z2466 108),(R (R Z7209 u46 46) u110 110),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3780,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z924,(R (R (R Z4795 u8 8) u56 56) u72 72),Z924,Z924⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6319,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2804,(R (R Z7506 u46 46) u110 110),Z2804,Z2804⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R (R Z4034 u8 8) u56 56) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u55 (R u21 Z1161 21) 55),(R (R Z4883 u8 8) u72 72),(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R u101 Z1988 101),Z6619,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z7803 u46 46) u110 110),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u4 Z570 4),(R (R Z4356 u22 22) u56 56),(R u4 Z570 4),(R u4 Z570 4)⟩,⟨(R u91 Z1379 91),(R Z5399 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 (R Z2274 u100 100) 108),(R (R Z7022 u46 46) u110 110),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,Z3337⟩,⟨⟨Z739,Z4668,Z739,Z739⟩,⟨Z1534,Z5852,Z1534,Z1534⟩,⟨Z2561,Z7267,Z2561,Z2561⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z971 91),(R (R (R Z4812 u8 8) u22 22) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1787,Z6371,Z1787,Z1787⟩,⟨(R u57 Z2924 57),(R Z7545 u128 128),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u65 Z434 65),Z4116,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z5008 u56 56),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R (R Z2063 u72 72) u100 100),(R Z6706 u128 128),(R (R Z2063 u72 72) u100 100),(R (R Z2063 u72 72) u100 100)⟩,(R u121 Z3143 121)⟩,⟨⟨Z628,(R Z4456 u56 56),Z628,Z628⟩,⟨(R u27 Z1398 27),(R Z5452 u22 22),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2383,Z7092,Z2383,Z2383⟩,Z3384⟩,⟨⟨Z770,(R (R Z4733 u8 8) u72 72),Z770,Z770⟩,⟨Z1550,Z6066,Z1550,Z1550⟩,⟨(R u116 Z2582 116),(R (R Z7337 u46 46) u110 110),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3873,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1026,(R (R (R Z4834 u8 8) u56 56) u72 72),Z1026,Z1026⟩,⟨(R u101 Z1890 101),Z6496,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2947 57),(R (R (R Z7677 u46 46) u110 110) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z485,Z4192,Z485,Z485⟩,⟨(R Z1250 u72 72),Z5135,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R (R Z2143 u44 44) u46 46),Z6923,(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨Z672,Z4528,Z672,Z672⟩,⟨Z1446,(R Z5507 u22 22),Z1446,Z1446⟩,⟨Z2418,(R (R Z7146 u46 46) u110 110),Z2418,Z2418⟩,Z3439⟩,⟨⟨Z813,(R (R Z4754 u8 8) u72 72),Z813,Z813⟩,⟨(R u91 Z1590 91),Z6134,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2677 116),(R (R Z7383 u46 46) u110 110),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3724,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z898,(R (R Z4782 u8 8) u72 72),Z898,Z898⟩,⟨Z1649,Z6258,Z1649,Z1649⟩,⟨(R (R (R Z2778 u22 22) u38 38) u53 53),Z7453,(R (R (R Z2778 u22 22) u38 38) u53 53),(R (R (R Z2778 u22 22) u38 38) u53 53)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4000 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1144 u85 85),(R (R (R Z4865 u8 8) u72 72) u100 100),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1959 37),(R (R Z6580 u46 46) u110 110),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2998,(R (R (R Z7758 u46 46) u110 110) u128 128),Z2998,Z2998⟩⟩,⟨⟨(R u27 Z531 27),Z4308,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1344,Z5192,Z1344,Z1344⟩,⟨(R u108 Z2252 108),Z6993,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R Z3285 u56 56)⟩,⟨⟨Z718,Z4612,Z718,Z718⟩,⟨Z1513,(R Z5773 u100 100),Z1513,Z1513⟩,⟨(R (R Z2485 u110 110) u128 128),(R (R Z7232 u46 46) u110 110),(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3789,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z930,(R (R (R Z4799 u8 8) u22 22) u72 72),Z930,Z930⟩,⟨Z1712,(R (R Z6327 u46 46) u110 110),Z1712,Z1712⟩,⟨(R (R u55 (R Z2827 u53 53) 55) u56 56),(R (R Z7516 u46 46) u110 110),(R (R u55 (R Z2827 u53 53) 55) u56 56),(R (R u55 (R Z2827 u53 53) 55) u56 56)⟩⟩,⟨⟨Z343,(R (R Z4047 u8 8) u72 72),Z343,Z343⟩,⟨(R u55 Z1167 55),(R (R Z4888 u8 8) u72 72),(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2011,(R Z6628 u128 128),Z2011,Z2011⟩,⟨Z3105,(R Z7811 u128 128),Z3105,Z3105⟩⟩,⟨⟨(R Z588 u44 44),Z4380,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1383 91),(R (R Z5421 u22 22) u100 100),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2290 37),(R Z7035 u128 128),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3352⟩,⟨⟨Z753,Z4688,Z753,Z753⟩,⟨Z1538,Z5879,Z1538,Z1538⟩,⟨(R Z2565 u52 52),(R (R Z7280 u46 46) u110 110),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3839,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z980 91),(R (R (R Z4816 u8 8) u72 72) u100 100),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1813 u100 100),Z6382,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u121 Z2932 121),Z7558,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z455,Z4136,Z455,Z455⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),Z5066,(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨(R u57 Z2076 57),Z6893,(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z3155⟩,⟨⟨(R Z642 u5 5),Z4472,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1403 27),(R Z5462 u22 22),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2389,Z7113,Z2389,Z2389⟩,Z3390⟩,⟨⟨Z777,(R (R Z4738 u8 8) u72 72),Z777,Z777⟩,⟨(R u27 Z1558 27),(R (R Z6078 u46 46) u110 110),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2586,(R (R Z7356 u46 46) u110 110),Z2586,Z2586⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1036 u68 68),(R (R Z4841 u8 8) u72 72),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u101 Z1894 101),(R (R Z6511 u46 46) u110 110),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2951 57),(R (R Z7699 u46 46) u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z495,Z4220,Z495,Z495⟩,⟨Z1254,Z5147,Z1254,Z1254⟩,⟨(R u108 Z2158 108),Z6935,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3234⟩,⟨⟨Z677,Z4544,Z677,Z677⟩,⟨(R u21 Z1456 21),(R (R Z5547 u56 56) u100 100),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2431,(R (R Z7160 u46 46) u110 110),Z2431,Z2431⟩,Z3446⟩,⟨⟨(R Z824 u72 72),(R (R (R Z4758 u8 8) u72 72) u100 100),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1597 91),(R (R Z6147 u46 46) u110 110),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2684 116),Z7401,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z908 u22 22),(R (R Z4786 u8 8) u72 72),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z1656 u128 128),Z6274,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2790,(R (R Z7462 u46 46) u110 110),Z2790,Z2790⟩⟩,⟨⟨Z290,(R (R (R Z4012 u8 8) u72 72) u100 100),Z290,Z290⟩,⟨(R u21 Z1149 21),(R (R (R Z4872 u8 8) u56 56) u72 72),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u37 Z1969 37),(R (R Z6605 u46 46) u110 110),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7771,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4323 u22 22),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1352,(R Z5276 u100 100),Z1352,Z1352⟩,⟨(R u108 Z2259 108),(R Z7000 u128 128),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3319⟩,⟨⟨(R Z722 u110 110),Z4628,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R Z1524 u22 22),(R Z5812 u56 56),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2537,Z7249,Z2537,Z2537⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3814,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z934,(R (R (R (R Z4803 u8 8) u22 22) u72 72) u100 100),Z934,Z934⟩,⟨(R Z1737 u38 38),Z6339,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R u55 Z2831 55) u56 56),Z7526,(R (R u55 Z2831 55) u56 56),(R (R u55 Z2831 55) u56 56)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4064 u22 22),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1195 u85 85),(R (R (R Z4899 u8 8) u56 56) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z6663 u46 46) u110 110),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z3117 57),(R (R (R Z7841 u46 46) u110 110) u128 128),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z603,Z4416,Z603,Z603⟩,⟨(R u91 Z1388 91),(R (R Z5433 u22 22) u100 100),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2299 u46 46),Z7065,(R Z2299 u46 46),(R Z2299 u46 46)⟩,Z3359⟩,⟨⟨Z758,Z4704,Z758,Z758⟩,⟨Z1542,Z6038,Z1542,Z1542⟩,⟨(R u116 Z2571 116),Z7299,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u4 Z995 4),(R (R (R Z4822 u8 8) u56 56) u72 72),(R u4 Z995 4),(R u4 Z995 4)⟩,⟨Z1819,Z6456,Z1819,Z1819⟩,⟨(R u121 Z2936 121),Z7644,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z471,Z4156,Z471,Z471⟩,⟨Z1232,(R Z5084 u56 56),Z1232,Z1232⟩,⟨(R u121 Z2100 121),Z6903,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R Z3181 u46 46)⟩,⟨⟨Z647,Z4488,Z647,Z647⟩,⟨(R u91 Z1423 91),(R (R Z5470 u22 22) u100 100),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2398,Z7129,Z2398,Z2398⟩,Z3413⟩,⟨⟨Z784,(R (R Z4744 u8 8) u72 72),Z784,Z784⟩,⟨(R u27 Z1565 27),Z6082,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u55 Z2606 55),(R (R Z7364 u46 46) u110 110),(R u55 Z2606 55),(R u55 Z2606 55)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3888,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1132,(R (R Z4847 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u101 Z1898 101),Z6538,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2955 57),(R (R Z7706 u46 46) u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z501,(R Z4256 u22 22),Z501,Z501⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5162,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2181,(R (R Z6940 u46 46) u110 110),Z2181,Z2181⟩,(R Z3260 u128 128)⟩,⟨⟨Z685,(R Z4560 u100 100),Z685,Z685⟩,⟨Z1483,(R Z5604 u56 56),Z1483,Z1483⟩,⟨Z2435,Z7179,Z2435,Z2435⟩,Z3463⟩,⟨⟨(R Z828 u72 72),(R (R (R Z4764 u8 8) u56 56) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1615,(R Z6166 u128 128),Z1615,Z1615⟩,⟨(R u116 (R Z2694 u100 100) 116),(R Z7410 u128 128),(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z918,(R (R Z4790 u8 8) u72 72),Z918,Z918⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6310,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2800,(R (R Z7474 u46 46) u110 110),Z2800,Z2800⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4024 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u55 Z1155 55),(R (R (R Z4879 u8 8) u56 56) u72 72),(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u37 Z1973 37),Z6610,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7784 u46 46) u110 110),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4336 u22 22),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1357,(R Z5320 u22 22),Z1357,Z1357⟩,⟨(R u108 Z2268 108),(R Z7008 u128 128),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3325⟩,⟨⟨Z728,Z4652,Z728,Z728⟩,⟨Z1529,(R Z5848 u56 56),Z1529,Z1529⟩,⟨Z2551,Z7260,Z2551,Z2551⟩,Z3524⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3820,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u27 Z945 27),(R (R (R Z4807 u8 8) u22 22) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1762 u100 100),Z6364,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2901,Z7536,Z2901,Z2901⟩⟩,⟨⟨(R u1 Z408 1),Z4095,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1199 u119 119),(R (R Z4903 u8 8) u72 72),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R Z2059 u72 72) u100 100),(R (R (R Z6671 u46 46) u110 110) u128 128),(R (R Z2059 u72 72) u100 100),(R (R Z2059 u72 72) u100 100)⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z612 u68 68),Z4436,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u91 Z1393 91),(R Z5443 u22 22),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2320 101),Z7084,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3376⟩,⟨⟨Z764,(R Z4720 u56 56),Z764,Z764⟩,⟨Z1546,Z6054,Z1546,Z1546⟩,⟨(R u116 Z2578 116),(R (R Z7314 u46 46) u110 110),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3862,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1011 u52 52),(R (R Z4827 u8 8) u72 72),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 Z1879 37),(R (R Z6471 u46 46) u110 110),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2942 121),(R (R Z7661 u46 46) u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z480,(R Z4176 u56 56),Z480,Z480⟩,⟨Z1242,Z5104,Z1242,Z1242⟩,⟨Z2126,Z6912,Z2126,Z2126⟩,(R Z3206 u128 128)⟩,⟨⟨Z668,Z4512,Z668,Z668⟩,⟨(R u91 Z1427 91),(R Z5480 u22 22),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2406,(R Z7136 u128 128),Z2406,Z2406⟩,Z3420⟩,⟨⟨(R Z801 u8 8),(R (R Z4750 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1580 91),Z6114,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2630 116),(R (R Z7371 u46 46) u110 110),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3642⟩⟩,⟨⟨⟨(R (R u4 Z164 4) u8 8),(R (R Z3984 u8 8) u72 72),(R (R u4 Z164 4) u8 8),(R (R u4 Z164 4) u8 8)⟩,⟨Z1136,(R (R (R Z4855 u8 8) u56 56) u72 72),Z1136,Z1136⟩,⟨(R u101 Z1932 101),(R (R Z6548 u46 46) u110 110),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u121 Z2975 121),(R (R Z7735 u46 46) u110 110),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z508,(R Z4276 u100 100),Z508,Z508⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5175,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2195 u44 44),Z6951,(R Z2195 u44 44),(R Z2195 u44 44)⟩,Z3268⟩,⟨⟨Z700,(R (R Z4576 u56 56) u100 100),Z700,Z700⟩,⟨(R Z1498 u85 85),Z5735,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2455,Z7193,Z2455,Z2455⟩,Z3475⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z4768 u8 8) u72 72),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1625,Z6194,Z1625,Z1625⟩,⟨(R u116 (R Z2698 u100 100) 116),Z7435,(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3718,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z883,(R (R Z4776 u8 8) u72 72),Z883,Z883⟩,⟨Z1643,(R (R Z6210 u46 46) u110 110),Z1643,Z1643⟩,⟨Z2753,Z7448,Z2753,Z2753⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z3995 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1141,(R (R (R Z4861 u8 8) u72 72) u100 100),Z1141,Z1141⟩,⟨(R u101 Z1941 101),(R (R Z6577 u46 46) u110 110),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2980 121),(R Z7747 u128 128),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4296,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1329,(R Z5188 u56 56),Z1329,Z1329⟩,⟨(R u108 Z2205 108),Z6982,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3277⟩,⟨⟨Z709,Z4596,Z709,Z709⟩,⟨Z1506,(R Z5749 u56 56),Z1506,Z1506⟩,⟨(R u108 Z2468 108),Z7210,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3782,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z927,(R (R Z4796 u8 8) u72 72),Z927,Z927⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6320,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2805,Z7507,Z2805,Z2805⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R (R Z4036 u8 8) u56 56) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u21 Z1162 21),(R (R (R Z4885 u8 8) u56 56) u72 72),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1995 101),(R Z6625 u128 128),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z7805 u46 46) u110 110),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u4 Z576 4),(R Z4360 u22 22),(R u4 Z576 4),(R u4 Z576 4)⟩,⟨(R u91 Z1380 91),(R Z5412 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 (R Z2275 u100 100) 108),(R (R Z7024 u46 46) u110 110),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,Z3339⟩,⟨⟨Z747,Z4672,Z747,Z747⟩,⟨Z1535,(R Z5869 u56 56),Z1535,Z1535⟩,⟨(R Z2562 u52 52),Z7269,(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3833,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z973 91),(R (R Z4813 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1788,(R (R Z6377 u46 46) u110 110),Z1788,Z1788⟩,⟨(R u57 Z2929 57),(R (R Z7552 u46 46) u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z437 65),Z4120,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1223 u22 22) u56 56),Z5041,(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨(R u57 Z2067 57),Z6886,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z3144 121)⟩,⟨⟨Z637,Z4460,Z637,Z637⟩,⟨(R u27 Z1399 27),(R (R Z5454 u22 22) u100 100),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2385,Z7108,Z2385,Z2385⟩,Z3385⟩,⟨⟨Z773,(R (R Z4735 u8 8) u72 72),Z773,Z773⟩,⟨Z1551,Z6070,Z1551,Z1551⟩,⟨(R u116 Z2583 116),Z7344,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3874,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u116 Z1028 116),(R (R Z4836 u8 8) u72 72),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1891 101),Z6498,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2948 57),Z7688,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z488,(R Z4196 u22 22),Z488,Z488⟩,⟨(R Z1251 u72 72),Z5137,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 Z2145 108),Z6924,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3211⟩,⟨⟨Z673,Z4532,Z673,Z673⟩,⟨Z1447,(R Z5508 u22 22),Z1447,Z1447⟩,⟨Z2427,Z7147,Z2427,Z2427⟩,Z3441⟩,⟨⟨Z815,(R (R Z4755 u8 8) u72 72),Z815,Z815⟩,⟨(R u91 Z1591 91),Z6138,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2678 116),(R (R Z7385 u46 46) u110 110),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3739,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z904 u22 22),(R (R Z4783 u8 8) u72 72),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1653,Z6263,Z1653,Z1653⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R Z7455 u46 46) u110 110),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R Z4004 u8 8) u72 72),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R Z1145 u85 85),(R (R (R Z4866 u8 8) u72 72) u100 100),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1960 37),Z6582,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7762 u128 128),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4312,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1345,(R Z5204 u56 56),Z1345,Z1345⟩,⟨(R u108 Z2253 108),(R (R Z6995 u46 46) u110 110),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R Z3288 u56 56)⟩,⟨⟨(R Z719 u110 110),Z4616,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1516,(R (R Z5775 u56 56) u100 100),Z1516,Z1516⟩,⟨(R u57 Z2490 57),Z7238,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3810,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z931,(R (R (R Z4800 u8 8) u22 22) u72 72),Z931,Z931⟩,⟨Z1726,(R (R Z6328 u46 46) u110 110),Z1726,Z1726⟩,⟨(R (R u55 (R Z2828 u53 53) 55) u56 56),Z7522,(R (R u55 (R Z2828 u53 53) 55) u56 56),(R (R u55 (R Z2828 u53 53) 55) u56 56)⟩⟩,⟨⟨Z346,(R (R Z4048 u8 8) u72 72),Z346,Z346⟩,⟨(R u55 Z1168 55),(R (R (R Z4890 u8 8) u56 56) u72 72),(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R (R Z2032 u38 38) u56 56),(R (R Z6654 u46 46) u110 110),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u57 Z3106 57),(R Z7816 u128 128),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z592,(R Z4384 u100 100),Z592,Z592⟩,⟨(R u91 Z1384 91),(R (R Z5427 u22 22) u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2291 37),(R (R Z7047 u46 46) u110 110),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3353⟩,⟨⟨Z754,Z4692,Z754,Z754⟩,⟨Z1539,Z5919,Z1539,Z1539⟩,⟨(R Z2567 u52 52),(R (R (R Z7282 u46 46) u110 110) u128 128),(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3840,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z985,(R (R Z4819 u8 8) u72 72),Z985,Z985⟩,⟨(R Z1814 u100 100),(R Z6398 u128 128),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2933 121),Z7633,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z459,Z4140,Z459,Z459⟩,⟨Z1228,Z5067,Z1228,Z1228⟩,⟨(R u57 Z2083 57),(R (R Z6895 u46 46) u110 110),(R u57 Z2083 57),(R u57 Z2083 57)⟩,Z3158⟩,⟨⟨(R Z643 u5 5),(R Z4476 u100 100),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1404 27),(R Z5463 u22 22),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2392,Z7118,Z2392,Z2392⟩,Z3403⟩,⟨⟨Z778,(R (R Z4740 u8 8) u72 72),Z778,Z778⟩,⟨(R u27 Z1559 27),(R (R Z6079 u46 46) u110 110),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2587,Z7359,Z2587,Z2587⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R Z4842 u8 8) u72 72),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53)⟩,⟨(R u101 Z1895 101),(R (R Z6512 u46 46) u110 110),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2952 57),Z7700,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z497,Z4232,Z497,Z497⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5150 u100 100),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2159 108),Z6936,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3253⟩,⟨⟨Z679,Z4548,Z679,Z679⟩,⟨(R u21 Z1467 21),(R Z5568 u56 56),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2432,(R (R (R Z7162 u46 46) u110 110) u128 128),Z2432,Z2432⟩,Z3447⟩,⟨⟨(R Z825 u72 72),(R (R Z4759 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1598 91),(R (R Z6148 u46 46) u110 110),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2686 116),Z7403,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3757,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z909 u22 22),(R (R Z4787 u8 8) u72 72),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R Z1657 u128 128),Z6276,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2794,Z7463,Z2794,Z2794⟩⟩,⟨⟨Z293,(R (R Z4016 u8 8) u72 72),Z293,Z293⟩,⟨(R u21 Z1150 21),(R (R Z4874 u8 8) u72 72),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u55 (R u37 Z1970 37) 55),(R (R Z6606 u46 46) u110 110),(R u55 (R u37 Z1970 37) 55),(R u55 (R u37 Z1970 37) 55)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7773,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4324 u22 22),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1354,(R Z5309 u56 56),Z1354,Z1354⟩,⟨(R u108 Z2261 108),(R (R Z7003 u46 46) u110 110),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3321⟩,⟨⟨(R Z723 u110 110),(R Z4636 u56 56),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R Z1526 u22 22),(R Z5813 u56 56),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2541,(R (R Z7251 u46 46) u110 110),Z2541,Z2541⟩,Z3519⟩⟩,⟨⟨⟨Z35,Z3816,Z35,Z35⟩,⟨Z935,(R (R (R Z4804 u8 8) u22 22) u72 72),Z935,Z935⟩,⟨(R Z1759 u100 100),Z6340,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u55 (R Z2832 u53 53) 55),Z7531,(R u55 (R Z2832 u53 53) 55),(R u55 (R Z2832 u53 53) 55)⟩⟩,⟨⟨(R Z350 u72 72),Z4072,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R (R Z1196 u85 85) u119 119),(R (R (R Z4900 u8 8) u56 56) u72 72),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R Z6664 u46 46) u110 110),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u108 Z604 108),Z4420,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1389 91),(R Z5436 u22 22),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2313 101),Z7072,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3372⟩,⟨⟨Z759,Z4708,Z759,Z759⟩,⟨Z1543,Z6040,Z1543,Z1543⟩,⟨Z2573,(R (R Z7301 u46 46) u110 110),Z2573,Z2573⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u4 Z1001 4),(R (R Z4823 u8 8) u72 72),(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨(R u4 Z1822 4),Z6458,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 Z2939 121),(R (R Z7646 u46 46) u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z472,Z4160,Z472,Z472⟩,⟨Z1234,(R Z5089 u22 22),Z1234,Z1234⟩,⟨(R u121 Z2106 121),Z6907,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3193⟩,⟨⟨Z648,Z4492,Z648,Z648⟩,⟨(R u91 Z1424 91),(R (R Z5472 u22 22) u100 100),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2401,(R (R Z7131 u46 46) u110 110),Z2401,Z2401⟩,Z3415⟩,⟨⟨Z790,(R (R (R Z4747 u8 8) u56 56) u72 72),Z790,Z790⟩,⟨(R u27 Z1566 27),Z6090,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u55 Z2613 55),Z7365,(R u55 Z2613 55),(R u55 Z2613 55)⟩,Z3635⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3891,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1133,(R (R (R Z4849 u8 8) u72 72) u100 100),Z1133,Z1133⟩,⟨(R u101 Z1899 101),Z6540,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2956 57),(R (R Z7718 u46 46) u110 110),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z504,Z4260,Z504,Z504⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5165,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2188,(R Z6945 u128 128),Z2188,Z2188⟩,(R (R Z3262 u119 119) u128 128)⟩,⟨⟨Z688,(R Z4564 u100 100),Z688,Z688⟩,⟨Z1489,(R Z5659 u56 56),Z1489,Z1489⟩,⟨Z2443,Z7180,Z2443,Z2443⟩,Z3465⟩,⟨⟨(R Z829 u72 72),(R (R Z4765 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1620,Z6170,Z1620,Z1620⟩,⟨(R u116 Z2695 116),Z7424,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z920,(R (R Z4791 u8 8) u72 72),Z920,Z920⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6314,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2801,(R (R Z7476 u46 46) u110 110),Z2801,Z2801⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4026 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u55 Z1157 55),(R (R Z4880 u8 8) u72 72),(R u55 Z1157 55),(R u55 Z1157 55)⟩,⟨(R u55 (R u37 Z1974 37) 55),Z6612,(R u55 (R u37 Z1974 37) 55),(R u55 (R u37 Z1974 37) 55)⟩,⟨Z3052,(R (R (R Z7786 u46 46) u110 110) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z560,(R Z4344 u22 22),Z560,Z560⟩,⟨Z1358,(R Z5348 u56 56),Z1358,Z1358⟩,⟨(R u108 (R Z2270 u100 100) 108),(R (R Z7010 u46 46) u110 110),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,Z3326⟩,⟨⟨Z731,Z4656,Z731,Z731⟩,⟨Z1530,(R Z5849 u56 56),Z1530,Z1530⟩,⟨Z2558,Z7262,Z2558,Z2558⟩,Z3525⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3823,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u27 Z954 27),(R (R (R (R Z4809 u8 8) u22 22) u56 56) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1763,Z6366,Z1763,Z1763⟩,⟨(R u116 Z2904 116),(R (R Z7540 u46 46) u110 110),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u1 Z411 1),Z4096,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1200 u85 85) u119 119),(R Z4906 u22 22),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R (R Z2060 u72 72) u100 100),(R (R (R Z6672 u46 46) u110 110) u128 128),(R (R Z2060 u72 72) u100 100),(R (R Z2060 u72 72) u100 100)⟩,(R u121 Z3137 121)⟩,⟨⟨Z619,Z4440,Z619,Z619⟩,⟨(R u27 Z1395 27),(R (R Z5444 u22 22) u100 100),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2322 101),Z7085,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3378⟩,⟨⟨Z765,Z4724,Z765,Z765⟩,⟨Z1547,Z6058,Z1547,Z1547⟩,⟨(R u116 Z2579 116),Z7317,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3864,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1016,(R (R (R Z4828 u8 8) u72 72) u100 100),Z1016,Z1016⟩,⟨(R u37 Z1882 37),(R (R Z6472 u46 46) u110 110),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 Z2943 121),Z7662,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z481,Z4180,Z481,Z481⟩,⟨Z1245,(R Z5111 u56 56),Z1245,Z1245⟩,⟨Z2137,Z6914,Z2137,Z2137⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨Z669,(R Z4516 u100 100),Z669,Z669⟩,⟨(R u91 Z1428 91),(R Z5488 u22 22),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2407,(R (R Z7139 u46 46) u110 110),Z2407,Z2407⟩,Z3432⟩,⟨⟨(R Z803 u8 8),(R (R Z4751 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1584 91),Z6122,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2646 u119 119),Z7372,(R Z2646 u119 119),(R Z2646 u119 119)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z165 4),(R (R Z3988 u8 8) u72 72),(R u4 Z165 4),(R u4 Z165 4)⟩,⟨Z1137,(R (R Z4856 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u101 Z1934 101),(R Z6566 u128 128),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u121 Z2976 121),(R Z7740 u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z509,Z4280,Z509,Z509⟩,⟨Z1307,Z5176,Z1307,Z1307⟩,⟨(R u108 Z2197 108),(R (R Z6953 u46 46) u110 110),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3270⟩,⟨⟨Z702,(R Z4580 u100 100),Z702,Z702⟩,⟨(R Z1499 u85 85),Z5736,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R Z2457 u44 44) u46 46),(R (R Z7196 u46 46) u110 110),(R (R Z2457 u44 44) u46 46),(R (R Z2457 u44 44) u46 46)⟩,Z3488⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z4769 u8 8) u22 22) u72 72),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1626,Z6198,Z1626,Z1626⟩,⟨(R u116 (R Z2699 u100 100) 116),(R (R Z7438 u46 46) u110 110),(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3719,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z885,(R (R Z4777 u8 8) u72 72),Z885,Z885⟩,⟨Z1644,Z6221,Z1644,Z1644⟩,⟨(R (R (R (R Z2776 u22 22) u38 38) u53 53) u56 56),Z7450,(R (R (R (R Z2776 u22 22) u38 38) u53 53) u56 56),(R (R (R (R Z2776 u22 22) u38 38) u53 53) u56 56)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z3996 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1142 u85 85),(R (R (R Z4862 u8 8) u72 72) u100 100),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z1957 u110 110),(R (R Z6578 u46 46) u110 110),(R Z1957 u110 110),(R Z1957 u110 110)⟩,⟨(R u121 Z2981 121),(R (R Z7754 u46 46) u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4300 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1330,Z5190,Z1330,Z1330⟩,⟨Z2222,Z6983,Z2222,Z2222⟩,Z3280⟩,⟨⟨Z711,Z4604,Z711,Z711⟩,⟨Z1507,(R (R Z5764 u56 56) u100 100),Z1507,Z1507⟩,⟨Z2470,(R Z7214 u128 128),Z2470,Z2470⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3786,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z928,(R (R Z4797 u8 8) u72 72),Z928,Z928⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6325 u46 46) u110 110),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u55 Z2823 55),Z7509,(R u55 Z2823 55),(R u55 Z2823 55)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z4040 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u55 (R u21 Z1163 21) 55),(R (R Z4886 u8 8) u72 72),(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨(R u101 Z1997 101),(R Z6626 u128 128),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R (R Z7807 u46 46) u110 110) u128 128),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u4 Z579 4),(R Z4368 u22 22),(R u4 Z579 4),(R u4 Z579 4)⟩,⟨(R u91 Z1381 91),(R Z5413 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2276,(R (R (R Z7026 u46 46) u110 110) u128 128),Z2276,Z2276⟩,Z3341⟩,⟨⟨Z751,Z4676,Z751,Z751⟩,⟨Z1536,(R Z5870 u56 56),Z1536,Z1536⟩,⟨(R Z2563 u52 52),(R Z7271 u128 128),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3835,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z977 91),(R (R Z4814 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1811,(R (R Z6378 u46 46) u110 110),Z1811,Z1811⟩,⟨(R u121 Z2930 121),(R (R Z7554 u46 46) u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4124,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),(R Z5053 u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨(R u57 Z2070 57),Z6887,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z3149 121)⟩,⟨⟨(R Z639 u5 5),Z4464,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1401 27),(R Z5457 u22 22),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2386,Z7110,Z2386,Z2386⟩,Z3386⟩,⟨⟨Z775,(R (R (R Z4736 u8 8) u22 22) u72 72),Z775,Z775⟩,⟨Z1552,Z6072,Z1552,Z1552⟩,⟨Z2584,(R (R Z7347 u46 46) u110 110),Z2584,Z2584⟩,Z3604⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u116 Z1030 116),(R (R Z4837 u8 8) u72 72),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1892 101),(R (R Z6509 u46 46) u110 110),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2949 57),(R (R Z7691 u46 46) u110 110),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z491,Z4204,Z491,Z491⟩,⟨(R Z1252 u72 72),Z5141,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2147 108),(R (R Z6926 u46 46) u110 110),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u55 Z3219 55)⟩,⟨⟨Z674,Z4536,Z674,Z674⟩,⟨(R u21 Z1449 21),(R Z5538 u56 56),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2429,(R Z7151 u128 128),Z2429,Z2429⟩,Z3443⟩,⟨⟨Z819,(R (R Z4756 u8 8) u72 72),Z819,Z819⟩,⟨(R u91 Z1592 91),(R (R Z6145 u46 46) u110 110),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2680 116),(R (R (R Z7387 u46 46) u110 110) u128 128),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3750,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z905 u22 22),(R (R (R Z4784 u8 8) u22 22) u72 72),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R Z1654 u128 128),(R (R Z6270 u46 46) u110 110),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2781,Z7458,Z2781,Z2781⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R Z4007 u8 8) u72 72),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R Z1146 u85 85),(R (R (R Z4867 u8 8) u72 72) u100 100),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u55 (R u37 Z1961 37) 55),Z6590,(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7767 u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4316 u22 22),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1347,(R Z5213 u22 22),Z1347,Z1347⟩,⟨(R u108 Z2255 108),Z6996,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R Z3290 u56 56)⟩,⟨⟨(R Z720 u110 110),Z4620,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1519,(R (R Z5784 u56 56) u100 100),Z1519,Z1519⟩,⟨(R u121 Z2516 121),Z7239,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3514⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3811,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z932,(R (R (R Z4801 u8 8) u22 22) u72 72),Z932,Z932⟩,⟨(R Z1734 u38 38),Z6337,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R u55 (R Z2829 u53 53) 55) u56 56),Z7523,(R (R u55 (R Z2829 u53 53) 55) u56 56),(R (R u55 (R Z2829 u53 53) 55) u56 56)⟩⟩,⟨⟨(R Z347 u72 72),Z4052,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1180,(R (R Z4892 u8 8) u72 72),Z1180,Z1180⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6661 u46 46) u110 110),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z3111 57),(R (R Z7834 u46 46) u110 110),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4408 u56 56),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1385 91),(R Z5431 u22 22),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2294 37),Z7058,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3355⟩,⟨⟨Z755,(R Z4696 u56 56),Z755,Z755⟩,⟨Z1540,Z6030,Z1540,Z1540⟩,⟨(R u116 Z2568 116),Z7297,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3841,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z989,(R (R Z4820 u8 8) u72 72),Z989,Z989⟩,⟨(R Z1815 u100 100),Z6450,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u121 Z2934 121),(R (R Z7637 u46 46) u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z463,(R Z4150 u100 100),Z463,Z463⟩,⟨Z1229,Z5071,Z1229,Z1229⟩,⟨(R u121 Z2093 121),(R Z6900 u128 128),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3160⟩,⟨⟨(R Z644 u5 5),Z4480,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1421 91),(R (R Z5467 u22 22) u100 100),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2394,Z7119,Z2394,Z2394⟩,Z3410⟩,⟨⟨Z781,(R (R (R Z4741 u8 8) u72 72) u100 100),Z781,Z781⟩,⟨(R u27 Z1560 27),(R (R Z6080 u46 46) u110 110),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2592,(R Z7361 u128 128),Z2592,Z2592⟩,Z3620⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3883,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R Z4845 u8 8) u56 56) u72 72),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,⟨(R u101 Z1896 101),Z6534,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2953 57),Z7702,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z498,(R Z4240 u56 56),Z498,Z498⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5158,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2168 u110 110),Z6937,(R Z2168 u110 110),(R Z2168 u110 110)⟩,(R (R Z3258 u119 119) u128 128)⟩,⟨⟨Z682,Z4552,Z682,Z682⟩,⟨Z1470,Z5569,Z1470,Z1470⟩,⟨Z2433,Z7164,Z2433,Z2433⟩,Z3449⟩,⟨⟨Z826,(R (R Z4761 u8 8) u72 72),Z826,Z826⟩,⟨Z1603,Z6150,Z1603,Z1603⟩,⟨(R u116 Z2688 116),(R (R Z7405 u46 46) u110 110),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3758,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z910,(R (R Z4788 u8 8) u72 72),Z910,Z910⟩,⟨(R Z1658 u128 128),Z6294,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2795,Z7465,Z2795,Z2795⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4020 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u21 Z1151 21),(R (R Z4875 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1971 37),(R (R Z6607 u46 46) u110 110),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7775 u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4328 u22 22),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1355,(R (R Z5317 u22 22) u100 100),Z1355,Z1355⟩,⟨(R u108 Z2262 108),Z7004,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3322⟩,⟨⟨Z724,Z4644,Z724,Z724⟩,⟨Z1527,(R Z5834 u56 56),Z1527,Z1527⟩,⟨Z2547,Z7257,Z2547,Z2547⟩,Z3521⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3817,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z936,(R (R (R Z4805 u8 8) u22 22) u72 72),Z936,Z936⟩,⟨(R Z1760 u100 100),Z6358,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2897 116),(R (R Z7533 u46 46) u110 110),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z352,(R Z4084 u100 100),Z352,Z352⟩,⟨(R (R Z1197 u85 85) u119 119),(R (R Z4901 u8 8) u72 72),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2051,(R (R (R Z6669 u46 46) u110 110) u128 128),Z2051,Z2051⟩,(R u57 Z3124 57)⟩,⟨⟨(R u108 Z607 108),Z4428,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1390 91),(R (R Z5439 u22 22) u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2316 101),Z7073,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3373⟩,⟨⟨Z760,(R Z4712 u56 56),Z760,Z760⟩,⟨Z1544,Z6042,Z1544,Z1544⟩,⟨Z2574,Z7310,Z2574,Z2574⟩,Z3579⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3860,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u4 Z1003 4),(R (R Z4825 u8 8) u72 72),(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨(R u4 Z1825 4),(R (R Z6469 u46 46) u110 110),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 Z2940 121),Z7647,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z475,Z4164,Z475,Z475⟩,⟨Z1236,(R (R Z5092 u22 22) u100 100),Z1236,Z1236⟩,⟨Z2112,Z6908,Z2112,Z2112⟩,Z3202⟩,⟨⟨Z665,Z4496,Z665,Z665⟩,⟨(R u91 Z1425 91),(R Z5473 u22 22),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2402,Z7132,Z2402,Z2402⟩,Z3417⟩,⟨⟨(R Z798 u8 8),(R (R Z4748 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1570 27),(R Z6098 u128 128),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2618 u52 52),Z7367,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3639⟩⟩,⟨⟨⟨(R (R u4 Z162 4) u8 8),(R (R Z3976 u8 8) u72 72),(R (R u4 Z162 4) u8 8),(R (R u4 Z162 4) u8 8)⟩,⟨Z1134,(R (R Z4852 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u101 Z1901 101),(R (R Z6545 u46 46) u110 110),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2973 121),(R (R Z7720 u46 46) u110 110),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z506,Z4264,Z506,Z506⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5171,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2193 u44 44),Z6949,(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3265⟩,⟨⟨Z698,(R Z4568 u100 100),Z698,Z698⟩,⟨(R Z1494 u85 85),(R Z5721 u56 56),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2444,(R (R Z7182 u46 46) u110 110),Z2444,Z2444⟩,Z3470⟩,⟨⟨Z830,(R (R Z4766 u8 8) u72 72),Z830,Z830⟩,⟨Z1621,Z6178,Z1621,Z1621⟩,⟨(R u116 (R Z2696 u100 100) 116),Z7426,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3775,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z921,(R (R Z4792 u8 8) u72 72),Z921,Z921⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6317,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2802,(R (R (R Z7478 u46 46) u110 110) u128 128),Z2802,Z2802⟩⟩,⟨⟨Z298,(R (R Z4028 u8 8) u72 72),Z298,Z298⟩,⟨(R u55 Z1158 55),(R (R Z4881 u8 8) u72 72),(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R u101 Z1985 101),Z6617,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7788,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z565,(R Z4348 u22 22),Z565,Z565⟩,⟨(R u27 Z1377 27),(R Z5359 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 (R Z2271 u100 100) 108),Z7011,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,Z3327⟩,⟨⟨Z732,(R Z4660 u56 56),Z732,Z732⟩,⟨Z1531,Z5850,Z1531,Z1531⟩,⟨Z2559,(R Z7264 u128 128),Z2559,Z2559⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3824,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z967 91),(R (R (R Z4810 u8 8) u22 22) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1765,Z6369,Z1765,Z1765⟩,⟨(R (R Z2909 u119 119) u128 128),Z7541,(R (R Z2909 u119 119) u128 128),(R (R Z2909 u119 119) u128 128)⟩⟩,⟨⟨(R u1 Z415 1),Z4100,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1201,(R Z4960 u22 22),Z1201,Z1201⟩,⟨(R Z2061 u72 72),Z6678,(R Z2061 u72 72),(R Z2061 u72 72)⟩,(R u121 Z3138 121)⟩,⟨⟨Z621,Z4444,Z621,Z621⟩,⟨(R u27 Z1396 27),(R Z5445 u22 22),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2325 u110 110),Z7087,(R Z2325 u110 110),(R Z2325 u110 110)⟩,Z3380⟩,⟨⟨Z766,Z4728,Z766,Z766⟩,⟨Z1548,Z6062,Z1548,Z1548⟩,⟨(R u116 Z2580 116),(R Z7319 u128 128),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3598⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3866,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u116 Z1019 116),(R (R Z4829 u8 8) u72 72),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),Z6482,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53)⟩,⟨(R u121 Z2944 121),(R (R Z7673 u46 46) u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z482,Z4184,Z482,Z482⟩,⟨(R Z1248 u72 72),Z5131,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R Z2138 u44 44) u46 46),(R Z6916 u128 128),(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨Z670,Z4520,Z670,Z670⟩,⟨(R u91 Z1429 91),(R Z5492 u22 22),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2412,Z7142,Z2412,Z2412⟩,Z3433⟩,⟨⟨Z806,(R (R Z4752 u8 8) u72 72),Z806,Z806⟩,⟨(R u91 Z1585 91),Z6126,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2674 116),Z7374,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3645⟩⟩,⟨⟨⟨(R (R u4 Z166 4) u8 8),(R (R (R Z3990 u8 8) u22 22) u72 72),(R (R u4 Z166 4) u8 8),(R (R u4 Z166 4) u8 8)⟩,⟨Z1138,(R (R Z4857 u8 8) u72 72),Z1138,Z1138⟩,⟨(R u101 Z1935 101),Z6570,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u121 Z2977 121),(R (R Z7742 u46 46) u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z510,Z4284,Z510,Z510⟩,⟨Z1319,Z5177,Z1319,Z1319⟩,⟨(R u108 Z2198 108),(R Z6958 u128 128),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3271⟩,⟨⟨Z703,(R Z4584 u100 100),Z703,Z703⟩,⟨Z1500,Z5737,Z1500,Z1500⟩,⟨(R (R Z2458 u44 44) u46 46),Z7205,(R (R Z2458 u44 44) u46 46),(R (R Z2458 u44 44) u46 46)⟩,Z3489⟩,⟨⟨(R u65 Z859 65),(R (R Z4770 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1627,Z6201,Z1627,Z1627⟩,⟨(R u101 Z2732 101),Z7439,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3722,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z887,(R (R Z4781 u8 8) u72 72),Z887,Z887⟩,⟨Z1646,Z6223,Z1646,Z1646⟩,⟨(R (R (R (R Z2777 u22 22) u38 38) u53 53) u56 56),(R Z7452 u128 128),(R (R (R (R Z2777 u22 22) u38 38) u53 53) u56 56),(R (R (R (R Z2777 u22 22) u38 38) u53 53) u56 56)⟩⟩,⟨⟨Z247,(R (R Z3999 u8 8) u72 72),Z247,Z247⟩,⟨(R Z1143 u85 85),(R (R (R (R Z4864 u8 8) u56 56) u72 72) u100 100),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1958,(R (R Z6579 u46 46) u110 110),Z1958,Z1958⟩,⟨(R u121 Z2982 121),(R (R Z7756 u46 46) u110 110),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u27 Z528 27),Z4304,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1331,Z5191,Z1331,Z1331⟩,⟨(R u108 Z2250 108),(R (R Z6986 u46 46) u110 110),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3283⟩,⟨⟨Z714,(R Z4608 u56 56),Z714,Z714⟩,⟨Z1510,(R (R Z5770 u56 56) u100 100),Z1510,Z1510⟩,⟨(R u108 Z2479 108),Z7228,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3787,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z929,(R (R Z4798 u8 8) u72 72),Z929,Z929⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6326 u46 46) u110 110),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u55 Z2824 55),Z7512,(R u55 Z2824 55),(R u55 Z2824 55)⟩⟩,⟨⟨(R Z326 u5 5),(R (R Z4044 u8 8) u72 72),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u55 (R u21 Z1164 21) 55),(R (R Z4887 u8 8) u72 72),(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R u101 Z1999 101),(R Z6627 u128 128),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7809,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R u4 Z582 4),Z4376,(R u4 Z582 4),(R u4 Z582 4)⟩,⟨(R u91 Z1382 91),(R Z5414 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2287 37),(R Z7030 u128 128),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3351⟩,⟨⟨Z752,(R Z4680 u56 56),Z752,Z752⟩,⟨Z1537,(R Z5871 u56 56),Z1537,Z1537⟩,⟨(R Z2564 u52 52),(R (R Z7278 u46 46) u110 110),(R Z2564 u52 52),(R Z2564 u52 52)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3837,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z979 91),(R (R Z4815 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1812 u100 100),(R (R Z6379 u46 46) u110 110),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u121 Z2931 121),(R (R (R Z7556 u46 46) u110 110) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4132 u22 22),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),Z5065,(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨(R u57 Z2074 57),Z6891,(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z640 u5 5),Z4468,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1402 27),(R Z5461 u22 22),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2388,(R (R Z7112 u46 46) u110 110),Z2388,Z2388⟩,Z3388⟩,⟨⟨Z776,(R (R Z4737 u8 8) u72 72),Z776,Z776⟩,⟨(R u27 Z1554 27),(R (R Z6077 u46 46) u110 110),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2585,Z7354,Z2585,Z2585⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u116 Z1033 116),(R (R Z4838 u8 8) u72 72),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1893 101),(R (R Z6510 u46 46) u110 110),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u57 Z2950 57),Z7697,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z492,Z4212,Z492,Z492⟩,⟨(R Z1253 u72 72),Z5145,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u108 Z2157 108),Z6932,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u55 Z3225 55)⟩,⟨⟨Z676,(R Z4540 u56 56),Z676,Z676⟩,⟨(R u21 Z1455 21),(R Z5544 u100 100),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2430,(R (R Z7158 u46 46) u110 110),Z2430,Z2430⟩,Z3445⟩,⟨⟨Z822,(R (R Z4757 u8 8) u72 72),Z822,Z822⟩,⟨(R u91 Z1596 91),(R (R Z6146 u46 46) u110 110),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2682 116),Z7389,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3752,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z906 u22 22),(R (R Z4785 u8 8) u72 72),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R Z1655 u128 128),(R (R Z6272 u46 46) u110 110),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2783,(R Z7460 u128 128),Z2783,Z2783⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R (R Z4008 u8 8) u72 72),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1148,(R (R Z4869 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u37 Z1962 37),(R Z6598 u128 128),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7770 u46 46) u110 110),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4320 u22 22),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1350,(R Z5231 u56 56),Z1350,Z1350⟩,⟨(R u108 Z2256 108),Z6998,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3317⟩,⟨⟨(R Z721 u110 110),Z4624,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R Z1521 u22 22),(R (R Z5785 u56 56) u100 100),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u121 Z2529 121),(R (R Z7242 u46 46) u110 110),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3813,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z933,(R (R (R Z4802 u8 8) u22 22) u72 72),Z933,Z933⟩,⟨(R Z1735 u38 38),Z6338,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R u55 (R Z2830 u53 53) 55) u56 56),(R (R Z7525 u46 46) u110 110),(R (R u55 (R Z2830 u53 53) 55) u56 56),(R (R u55 (R Z2830 u53 53) 55) u56 56)⟩⟩,⟨⟨(R Z348 u72 72),Z4060,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1182,(R (R (R Z4898 u8 8) u56 56) u72 72),Z1182,Z1182⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R Z6662 u46 46) u110 110),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z3112 57),(R (R (R Z7836 u46 46) u110 110) u128 128),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u108 Z598 108),Z4412,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1387 91),(R Z5432 u22 22),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2296 37),(R (R Z7062 u46 46) u110 110),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3357⟩,⟨⟨Z757,Z4700,Z757,Z757⟩,⟨Z1541,Z6034,Z1541,Z1541⟩,⟨(R u116 Z2570 116),Z7298,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u4 Z992 4),(R (R Z4821 u8 8) u72 72),(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1817,Z6454,Z1817,Z1817⟩,⟨(R u121 Z2935 121),Z7643,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z469,(R Z4152 u100 100),Z469,Z469⟩,⟨Z1231,Z5072,Z1231,Z1231⟩,⟨(R u121 Z2096 121),Z6902,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3173⟩,⟨⟨Z645,Z4484,Z645,Z645⟩,⟨(R u91 Z1422 91),(R (R (R Z5469 u22 22) u56 56) u100 100),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2395,(R (R Z7122 u46 46) u110 110),Z2395,Z2395⟩,Z3412⟩,⟨⟨Z783,(R (R Z4742 u8 8) u72 72),Z783,Z783⟩,⟨(R u27 Z1564 27),Z6081,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2594,Z7362,Z2594,Z2594⟩,Z3632⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3885,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R Z4846 u8 8) u72 72),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53)⟩,⟨(R u101 Z1897 101),Z6536,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u57 Z2954 57),(R Z7704 u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z499,Z4252,Z499,Z499⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5159,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2170,Z6938,Z2170,Z2170⟩,(R (R Z3259 u119 119) u128 128)⟩,⟨⟨Z683,(R Z4556 u100 100),Z683,Z683⟩,⟨Z1476,(R Z5583 u56 56),Z1476,Z1476⟩,⟨Z2434,Z7178,Z2434,Z2434⟩,Z3462⟩,⟨⟨(R Z827 u72 72),(R (R Z4762 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1606,Z6158,Z1606,Z1606⟩,⟨(R u116 Z2691 116),Z7408,(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z914,(R (R (R Z4789 u8 8) u72 72) u100 100),Z914,Z914⟩,⟨Z1659,Z6306,Z1659,Z1659⟩,⟨Z2797,(R Z7467 u128 128),Z2797,Z2797⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4022 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u55 (R u21 Z1152 21) 55),(R (R Z4876 u8 8) u72 72),(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R u55 (R u37 Z1972 37) 55),(R (R Z6608 u46 46) u110 110),(R u55 (R u37 Z1972 37) 55),(R u55 (R u37 Z1972 37) 55)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7782 u46 46) u110 110),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4332 u22 22) u100 100),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1356,(R Z5318 u22 22),Z1356,Z1356⟩,⟨(R u108 Z2265 108),Z7006,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3323⟩,⟨⟨Z726,Z4648,Z726,Z726⟩,⟨Z1528,(R Z5847 u56 56),Z1528,Z1528⟩,⟨Z2548,(R (R Z7259 u46 46) u110 110),Z2548,Z2548⟩,Z3522⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3818,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u27 Z941 27),(R (R (R Z4806 u8 8) u22 22) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1761 u100 100),Z6362,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2898 116),Z7534,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z406,Z4088,Z406,Z406⟩,⟨(R (R Z1198 u85 85) u119 119),(R (R Z4902 u8 8) u72 72),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R Z2058 u100 100),(R (R (R Z6670 u46 46) u110 110) u128 128),(R Z2058 u100 100),(R Z2058 u100 100)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u108 Z610 108),(R Z4432 u100 100),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1391 91),(R Z5441 u22 22),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2317 101),(R (R Z7076 u46 46) u110 110),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3375⟩,⟨⟨Z761,(R Z4716 u56 56),Z761,Z761⟩,⟨Z1545,Z6046,Z1545,Z1545⟩,⟨Z2577,Z7312,Z2577,Z2577⟩,Z3591⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,⟨(R u4 Z1006 4),(R (R Z4826 u8 8) u72 72),(R u4 Z1006 4),(R u4 Z1006 4)⟩,⟨(R u4 Z1831 4),(R (R Z6470 u46 46) u110 110),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 Z2941 121),(R (R Z7654 u46 46) u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z478,Z4168,Z478,Z478⟩,⟨Z1238,(R (R Z5098 u22 22) u56 56),Z1238,Z1238⟩,⟨Z2117,(R (R Z6911 u46 46) u110 110),Z2117,Z2117⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z666,(R Z4500 u56 56),Z666,Z666⟩,⟨(R u91 Z1426 91),(R Z5478 u22 22),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2404,Z7134,Z2404,Z2404⟩,Z3418⟩,⟨⟨(R Z799 u8 8),(R (R Z4749 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1572 27),Z6110,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2623 116),(R Z7369 u128 128),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3641⟩⟩,⟨⟨⟨(R (R u4 Z163 4) u8 8),(R (R Z3980 u8 8) u72 72),(R (R u4 Z163 4) u8 8),(R (R u4 Z163 4) u8 8)⟩,⟨Z1135,(R (R Z4853 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u101 Z1904 101),(R (R Z6546 u46 46) u110 110),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u121 Z2974 121),(R (R (R Z7722 u46 46) u110 110) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z507,Z4272,Z507,Z507⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5172,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2194 u44 44),Z6950,(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3267⟩,⟨⟨Z699,(R Z4572 u100 100),Z699,Z699⟩,⟨(R Z1495 u85 85),(R Z5734 u56 56),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2445,Z7192,Z2445,Z2445⟩,Z3472⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4767 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1622,Z6190,Z1622,Z1622⟩,⟨(R u116 (R Z2697 u100 100) 116),(R (R Z7428 u46 46) u110 110),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3776,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z923,(R (R Z4793 u8 8) u72 72),Z923,Z923⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6318,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2803,Z7502,Z2803,Z2803⟩⟩,⟨⟨Z300,(R (R Z4032 u8 8) u72 72),Z300,Z300⟩,⟨(R u21 Z1160 21),(R (R Z4882 u8 8) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1986 101),Z6618,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R Z3074 u52 52),(R Z7795 u128 128),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u4 Z567 4),(R Z4352 u22 22),(R u4 Z567 4),(R u4 Z567 4)⟩,⟨(R u91 Z1378 91),(R Z5369 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 (R Z2273 u100 100) 108),(R Z7015 u128 128),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,Z3331⟩,⟨⟨Z733,Z4664,Z733,Z733⟩,⟨Z1533,Z5851,Z1533,Z1533⟩,⟨Z2560,(R (R Z7266 u46 46) u110 110),Z2560,Z2560⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3825,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z970 91),(R (R (R Z4811 u8 8) u22 22) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1773,Z6370,Z1773,Z1773⟩,⟨(R u57 Z2916 57),Z7543,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z429,(R Z4108 u56 56),Z429,Z429⟩,⟨Z1206,(R (R Z4962 u22 22) u56 56),Z1206,Z1206⟩,⟨(R (R Z2062 u72 72) u100 100),(R Z6688 u128 128),(R (R Z2062 u72 72) u100 100),(R (R Z2062 u72 72) u100 100)⟩,(R u121 Z3142 121)⟩,⟨⟨Z624,Z4452,Z624,Z624⟩,⟨(R u27 Z1397 27),(R (R Z5450 u22 22) u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2382,(R (R Z7089 u46 46) u110 110),Z2382,Z2382⟩,Z3382⟩,⟨⟨Z768,Z4732,Z768,Z768⟩,⟨Z1549,Z6064,Z1549,Z1549⟩,⟨(R u116 Z2581 116),Z7333,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3599⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3868,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u116 Z1022 116),(R (R Z4831 u8 8) u72 72),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1889 101),Z6494,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2945 121),(R (R Z7675 u46 46) u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z484,Z4188,Z484,Z484⟩,⟨Z1249,Z5132,Z1249,Z1249⟩,⟨(R (R Z2140 u44 44) u46 46),Z6922,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,(R Z3209 u110 110)⟩,⟨⟨Z671,Z4524,Z671,Z671⟩,⟨(R u91 Z1430 91),(R Z5506 u22 22),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2414,(R Z7144 u128 128),Z2414,Z2414⟩,Z3437⟩,⟨⟨Z809,(R (R (R Z4753 u8 8) u22 22) u72 72),Z809,Z809⟩,⟨(R u91 Z1586 91),Z6130,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2675 116),(R Z7376 u128 128),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3649⟩⟩,⟨⟨⟨(R (R u4 Z167 4) u8 8),(R (R (R Z3992 u8 8) u22 22) u72 72),(R (R u4 Z167 4) u8 8),(R (R u4 Z167 4) u8 8)⟩,⟨Z1139,(R (R Z4858 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u101 Z1937 101),Z6571,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2978 121),Z7743,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z511,Z4288,Z511,Z511⟩,⟨Z1321,Z5180,Z1321,Z1321⟩,⟨(R u108 Z2201 108),Z6974,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3274⟩,⟨⟨Z705,(R Z4588 u100 100),Z705,Z705⟩,⟨Z1501,(R Z5747 u56 56),Z1501,Z1501⟩,⟨(R Z2460 u44 44),Z7207,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3491⟩,⟨⟨(R u65 Z866 65),(R (R Z4772 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1635,Z6203,Z1635,Z1635⟩,⟨(R u101 Z2734 101),Z7444,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3713⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30641 ok30641)
