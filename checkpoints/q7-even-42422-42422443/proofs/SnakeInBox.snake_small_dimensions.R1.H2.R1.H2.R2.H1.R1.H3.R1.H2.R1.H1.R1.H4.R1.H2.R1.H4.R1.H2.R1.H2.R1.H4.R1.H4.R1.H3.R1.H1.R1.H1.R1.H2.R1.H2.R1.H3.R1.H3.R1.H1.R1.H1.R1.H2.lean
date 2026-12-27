import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s35360 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506487) (lf 57349) (lf 57349)) (node (lf 125906229436579) (lf 1026927930309902400) (lf 125906229436579) (lf 125906229436579)) (node (lf 11953940565910645915652) (lf 1144037459110920264) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16644882600) (lf 8191020978444014092300) (lf 16644882600) (lf 16644882600))) (node (node (lf 13356032135) (lf 3539303) (lf 13356032135) (lf 13356032135)) (node (lf 4228243471) (lf 1144039662764933220) (lf 4228243471) (lf 4228243471)) (node (lf 5302181903) (lf 16577052686) (lf 5302181903) (lf 5302181903)) (node (lf 111830139851395718072385586) (lf 122055320911886) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 46730922074131) (lf 138551552508028) (lf 46730922074131) (lf 46730922074131)) (node (lf 1515699) (lf 1144030863249358932) (lf 1515699) (lf 1515699)) (node (lf 14430036119) (lf 15972810803) (lf 14430036119) (lf 14430036119)) (node (lf 16846250171) (lf 11812421658) (lf 16846250171) (lf 16846250171))) (node (node (lf 10404369013426366930962) (lf 783718703467708456) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 106115557187765) (lf 9371909845535072895004) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202699612375) (lf 666607520231620616) (lf 140202699612375) (lf 140202699612375)) (node (lf 3514795) (lf 999895885306118180) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1138823) (lf 3227973) (lf 1138823) (lf 1138823)) (node (lf 15503581351) (lf 125357412614216) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821735768159698950) (lf 9372081019704308629600) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941613) (lf 6936714439023520940044) (lf 1941613) (lf 1941613))) (node (node (lf 1269899) (lf 3359091) (lf 1269899) (lf 1269899)) (node (lf 1071961176731410574) (lf 1144052853146370172) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 62127843434569) (lf 96766956331028) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007157) (lf 7674737325460087685134) (lf 2007157) (lf 2007157))) (node (node (lf 117110136316053) (lf 1008889888743620632) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362543157) (lf 7084252369413516525592) (lf 4362543157) (lf 4362543157)) (node (lf 136354475983000) (lf 122057602613299) (lf 136354475983000) (lf 136354475983000)) (node (lf 1139548161054703804) (lf 8781541976481743814682) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 33537050976269) (lf 95666840338478) (lf 33537050976269) (lf 33537050976269)) (node (lf 9298023808194401697948) (lf 6862999535715749363752) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7181492323) (lf 130851011411976) (lf 7181492323) (lf 7181492323)) (node (lf 3244303) (lf 1071978768916922462) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409392645) (lf 3211601) (lf 1409392645) (lf 1409392645)) (node (lf 97318121808009) (lf 1117009268907638868) (lf 97318121808009) (lf 97318121808009)) (node (lf 876611) (lf 1112496869227397128) (lf 876611) (lf 876611)) (node (lf 69826572574823) (lf 8781532961585907662860) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 6420178585566483398790) (lf 3219847) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 417827) (lf 1116978479159509020) (lf 417827) (lf 417827)) (node (lf 6107603027) (lf 11006271524) (lf 6107603027) (lf 6107603027)) (node (lf 16980549845) (lf 7231817312605183361044) (lf 16980549845) (lf 16980549845))) (node (node (lf 10671562903) (lf 878300893853155356) (lf 10671562903) (lf 10671562903)) (node (lf 16711688377) (lf 9372062965723380514840) (lf 16711688377) (lf 16711688377)) (node (lf 6510305365) (lf 1071965574978715718) (lf 6510305365) (lf 6510305365)) (node (lf 70927023841401) (lf 14899609694) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 34636696870927) (lf 963869285632622644) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325179) (lf 1116991671688364084) (lf 17114325179) (lf 17114325179)) (node (lf 130307497681093) (lf 7674728314962298044424) (lf 130307497681093) (lf 130307497681093)) (node (lf 3277083) (lf 936857582734803014) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1105927) (lf 3293533) (lf 1105927) (lf 1105927)) (node (lf 11879620749) (lf 123154631360608) (lf 11879620749) (lf 11879620749)) (node (lf 1925259) (lf 96766418903052) (lf 1925259) (lf 1925259)) (node (lf 1076488969238724782) (lf 792714907807285262) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 936828446616682632) (lf 9664815176) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 103915996881045) (lf 1135006071808557108) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916741) (lf 13288128563) (lf 14295916741) (lf 14295916741)) (node (lf 1693419988264583224) (lf 882802293920530452) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10268893333) (lf 1116978478823964700) (lf 10268893333) (lf 10268893333)) (node (lf 1126003273486450842) (lf 837755300114546716) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332690034775) (lf 8781280757807751200776) (lf 53332690034775) (lf 53332690034775)) (node (lf 70926621089889) (lf 13154385988) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 999903581552427150) (lf 107214866874426) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115624304816) (lf 9150593972437638709312) (lf 106115624304816) (lf 106115624304816)) (node (lf 16040911075) (lf 1062924287440945160) (lf 16040911075) (lf 16040911075)) (lf 3162411)))) (node (node (node (node (lf 155655) (lf 3522875) (lf 155655) (lf 155655)) (node (lf 12148056197) (lf 107215269527616) (lf 12148056197) (lf 12148056197)) (node (lf 954875284410613892) (lf 138546787516488) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7315742819) (lf 7231817308207136849932) (lf 7315742819) (lf 7315742819))) (node (node (lf 9740061028098481635332) (lf 3260781) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 61027123585039) (lf 1144040758518464614) (lf 61027123585039) (lf 61027123585039)) (node (lf 14027448519) (lf 846754799298174990) (lf 14027448519) (lf 14027448519)) (node (lf 2007251) (lf 7231862345302922264590) (lf 2007251) (lf 2007251))) (node (node (lf 46732801155093) (lf 878287699444989976) (lf 46732801155093) (lf 46732801155093)) (node (lf 2023609) (lf 1135030261064368224) (lf 2023609) (lf 2023609)) (node (lf 14430150809) (lf 1048627) (lf 14430150809) (lf 14430150809)) (node (lf 70926889607277) (lf 114359544709146) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 6862900449933387776138) (lf 954855489308098600) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12685107357) (lf 9298185919634883772444) (lf 12685107357) (lf 12685107357)) (node (lf 9371954918371161194654) (lf 7305604282303086018568) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3178761) (lf 7674737337554715590692) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204363) (lf 3162439) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 136348770959432) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575395639430) (lf 1144052852273938544) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788193594314408036) (lf 8191093036038052151308) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 17985404941) (lf 3506547) (lf 17985404941) (lf 17985404941)) (node (lf 11879702673) (lf 1134990678645768216) (lf 11879702673) (lf 11879702673)) (node (lf 1513271052884099144) (lf 936847138716516372) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 8121131061) (lf 891790800135438350) (lf 8121131061) (lf 8121131061))) (node (node (lf 7822230220957885309074) (lf 107212585173016) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362543145) (lf 810731500642664472) (lf 4362543145) (lf 4362543145)) (node (lf 745555) (lf 882808885621522483) (lf 745555) (lf 745555)) (node (lf 139104597409980) (lf 103365099356196) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 86322065875085) (lf 1035923581135798318) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592287) (lf 1144006672785145896) (lf 4362592287) (lf 4362592287)) (node (lf 8634112179769926238370) (lf 8707601867903835865096) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3391763) (lf 882808889648119868) (lf 3391763) (lf 3391763)))) (node (node (node (lf 4630683653) (lf 3342673) (lf 4630683653) (lf 4630683653)) (node (lf 11342749833) (lf 1144030866671910996) (lf 11342749833) (lf 11342749833)) (node (lf 1679555) (lf 999897532694511624) (lf 1679555) (lf 1679555)) (node (lf 69826438291503) (lf 8781541968785162420236) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7600842271574514024582) (lf 3309953) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1466531) (lf 1134993977180651550) (lf 1466531) (lf 1466531)) (node (lf 14430150867) (lf 1441843) (lf 14430150867) (lf 14430150867)) (node (lf 16443416757) (lf 11812372500) (lf 16443416757) (lf 16443416757))) (node (node (lf 14429642899) (lf 878307490923020316) (lf 14429642899) (lf 14429642899)) (node (lf 9150449853405299277976) (lf 9371657643955939688476) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6107602973) (lf 130853897240686) (lf 6107602973) (lf 6107602973)) (node (lf 70927023808625) (lf 107764756545596) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 10551960982613777399830) (lf 98965375549492) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9371810785588751483038) (lf 9150449853951027707962) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16443547845) (lf 8191246156226359771144) (lf 16443547845) (lf 16443547845)) (lf 3490079))) (node (node (node (lf 4764803079) (lf 3277151) (lf 4764803079) (lf 4764803079)) (node (lf 15906250893) (lf 1135030260728823904) (lf 15906250893) (lf 15906250893)) (node (lf 14027432077) (lf 1112496869495832588) (lf 14027432077) (lf 14027432077)) (node (lf 70926084202605) (lf 7674512145478718750734) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 936845489248239752) (lf 117657408987222) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 9002857885867424759972) (lf 1008911879311720512) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295802005) (lf 13959299123) (lf 14295802005) (lf 14295802005)) (node (lf 2039993) (lf 7231970434992514236436) (lf 2039993) (lf 2039993))) (node (node (lf 12416393365) (lf 1144000076588236828) (lf 12416393365) (lf 12416393365)) (node (lf 35738222026781) (lf 8265006121918684200988) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825498701855) (lf 6051171642093026263048) (lf 69825498701855) (lf 69825498701855)) (node (lf 116061638510497148659695712) (lf 130855172161606) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 811043) (lf 1135014320964337722) (lf 811043) (lf 811043)) (node (lf 565315) (lf 9150611986836148224064) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 7231763265011608305676) (lf 16040911015) (lf 16040911015)) (lf 3326251)))) (node (node (node (node (lf 548883) (lf 3350935) (lf 548883) (lf 548883)) (node (lf 3154452519) (lf 1135014321366990912) (lf 3154452519) (lf 3154452519)) (node (lf 1630279) (lf 1144052852273938504) (lf 1630279) (lf 1630279)) (node (lf 876643) (lf 103363488743436) (lf 876643) (lf 876643))) (node (node (lf 6198790635083801870468) (lf 3211631) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 105015240155279) (lf 138547794247792) (lf 105015240155279) (lf 105015240155279)) (node (lf 14966972615) (lf 936847138313863182) (lf 14966972615) (lf 14966972615)) (node (lf 2023603) (lf 936845489046421518) (lf 2023603) (lf 2023603))) (node (node (lf 83418980840616371454885892) (lf 878300893584719896) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564839) (lf 1144039659342381156) (lf 1564839) (lf 1564839)) (node (lf 16711950549) (lf 891811143516471332) (lf 16711950549) (lf 16711950549)) (node (lf 70926889492541) (lf 10335813658) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8043618172539877081226) (lf 1116985075893731368) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139101174472885) (lf 9298275991627431346204) (lf 139101174472885) (lf 139101174472885)) (node (lf 1843297) (lf 90169080578056) (lf 1843297) (lf 1843297)) (node (lf 3178765) (lf 936856486444400708) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597587) (lf 3490121) (lf 1597587) (lf 1597587)) (node (lf 10920724715757726105608) (lf 139651063988296) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 44535120453641) (lf 806221308240166920) (lf 44535120453641) (lf 44535120453641)) (node (lf 1639378441600868452) (lf 999895883695505420) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 7526974222789667537028) (lf 3375481) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12953460905) (lf 810733704497758236) (lf 12953460905) (lf 12953460905)) (node (lf 123159329751244) (lf 10335182874) (lf 123159329751244) (lf 123159329751244)) (node (lf 7852564533) (lf 936826796409225230) (lf 7852564533) (lf 7852564533))) (node (node (lf 1237015) (lf 1135014318682636312) (lf 1237015) (lf 1237015)) (node (lf 8120639529) (lf 9150449835259330035736) (lf 8120639529) (lf 8120639529)) (node (lf 6376087579) (lf 936856486645727300) (lf 6376087579) (lf 6376087579)) (node (lf 140204578824415) (lf 122056797306916) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 846763051944411276) (lf 1135002772938129454) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8523341883) (lf 95665028399150) (lf 8523341883) (lf 8523341883)) (node (lf 64328745918533) (lf 999895883427069960) (lf 64328745918533) (lf 64328745918533)) (node (lf 3375385) (lf 8781541999571487998020) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11074084997) (lf 3408215) (lf 11074084997) (lf 11074084997)) (node (lf 12416524425) (lf 117660831318102) (lf 12416524425) (lf 12416524425)) (node (lf 1695939) (lf 806222408020246540) (lf 1695939) (lf 1695939)) (node (lf 110621361578709332299202606) (lf 936825696897597452) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 97316511015049) (lf 86871083409438) (lf 97316511015049) (lf 97316511015049)) (node (lf 33538661720085) (lf 1116985076229275688) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134419) (lf 12616958003) (lf 14430134419) (lf 14430134419)) (node (lf 974951) (lf 114359142055956) (lf 974951) (lf 974951))) (node (node (lf 7895918115861830975622) (lf 963856091493089308) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8254890043) (lf 9297915703657241051164) (lf 8254890043) (lf 8254890043)) (node (lf 8389402653) (lf 76974940848136) (lf 8389402653) (lf 8389402653)) (node (lf 70927023743041) (lf 129754989428796) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 122606218076303) (lf 1135006071473012788) (lf 122606218076303) (lf 122606218076303)) (node (lf 11806492703664705601592) (lf 1008908578629353530) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 130307497435301) (lf 8191291192222633558024) (lf 130307497435301) (lf 130307497435301)) (lf 3260709))) (node (node (node (lf 9597689991) (lf 3375461) (lf 9597689991) (lf 9597689991)) (node (lf 103365905514636) (lf 1144037463741677664) (lf 103365905514636) (lf 103365905514636)) (node (lf 1062963875027648652) (lf 936847138179645452) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1657395039200723052) (lf 666610818766503950) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 82814444134824463330082835) (lf 125357412974692) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 466995) (lf 1144019868133081152) (lf 466995) (lf 466995)) (node (lf 1761367) (lf 14898937907) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 8707745989688981749780) (lf 8255135803) (lf 8255135803))) (node (node (lf 32437673631771) (lf 864777999202385950) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738221977629) (lf 9150449837458353291292) (lf 35738221977629) (lf 35738221977629)) (node (lf 105785658228184424664186958) (lf 7674485120582419595272) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3219847) (lf 130855843250256) (lf 3219847) (lf 3219847))) (node (node (lf 1351717) (lf 107215269199936) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 1144019866925006912) (lf 1614019) (lf 1614019)) (node (lf 16711999717) (lf 8781289767206029213708) (lf 16711999717) (lf 16711999717)) (lf 3375413)))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 1138821) (lf 1138821)) (node (lf 15503532199) (lf 116561319460936) (lf 15503532199) (lf 15503532199)) (node (lf 98531217821735768226848834) (lf 1135030259722092640) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16846266603) (lf 122055186694156) (lf 16846266603) (lf 16846266603))) (node (node (lf 756688309946753158) (lf 3441009) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 131404458745999) (lf 1135043454868357240) (lf 131404458745999) (lf 131404458745999)) (node (lf 14966972559) (lf 9932529684) (lf 14966972559) (lf 14966972559)) (node (lf 1859795) (lf 7231970431693979353102) (lf 1859795) (lf 1859795))) (node (node (lf 117108525670547) (lf 107212584845336) (lf 117108525670547) (lf 117108525670547)) (node (lf 2023591) (lf 139647641436272) (lf 2023591) (lf 2023591)) (node (lf 136354475983060) (lf 103365904662579) (lf 136354475983060) (lf 136354475983060)) (node (lf 8389500989) (lf 999895884635029530) (lf 8389500989) (lf 8389500989))) (node (node (lf 1946378261) (lf 1144006673658003496) (lf 1946378261) (lf 1946378261)) (node (lf 12685058205) (lf 783713204097630238) (lf 12685058205) (lf 12685058205)) (node (lf 8657838161) (lf 108860778528776) (lf 8657838161) (lf 8657838161)) (node (lf 3293453) (lf 1071965574777389126) (lf 3293453) (lf 3293453)))) (node (node (node (lf 872488965) (lf 3260747) (lf 872488965) (lf 872488965)) (node (lf 11342766245) (lf 1035944471856726100) (lf 11342766245) (lf 11342766245)) (node (lf 1477224663142137864) (lf 16577003528) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1135037413930598604) (lf 7305793435686459179020) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1216014783430770703) (lf 3473785) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 864788446912512144) (lf 954848892573876252) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 123159329751184) (lf 96767358427162) (lf 123159329751184) (lf 123159329751184)) (node (lf 16712114405) (lf 1062927585975828494) (lf 16712114405) (lf 16712114405))) (node (node (lf 2080563219) (lf 756690508633669660) (lf 2080563219) (lf 2080563219)) (node (lf 12416622745) (lf 9371954879332323426328) (lf 12416622745) (lf 12416622745)) (node (lf 14967070875) (lf 936857582130823238) (lf 14967070875) (lf 14967070875)) (node (lf 1148555360443678910) (lf 12617908284) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 846763051944411276) (lf 98965375221812) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575583) (lf 9371810779537410097204) (lf 12953575583) (lf 12953575583)) (node (lf 13134604257418382426148) (lf 7231970428395444469768) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3522841) (lf 936856483223175236) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221601413) (lf 3178845) (lf 13221601413) (lf 13221601413)) (node (lf 163834346553390) (lf 1144031962425442390) (lf 163834346553390) (lf 163834346553390)) (node (lf 1794243) (lf 12013633548) (lf 1794243) (lf 1794243)) (node (lf 140203773452463) (lf 1062926486464200716) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 114908697043081) (lf 98965711314996) (lf 114908697043081) (lf 114908697043081)) (node (lf 93091568007182266614972436) (lf 1026916382216585262) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 46734814781461) (lf 13153894451) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023655) (lf 9933160468) (lf 2023655) (lf 2023655))) (node (node (lf 10330428896601853558792) (lf 1026927927893983260) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001528610971) (lf 8412526031313100505116) (lf 138001528610971) (lf 138001528610971)) (node (lf 1567320846489042972) (lf 7305541231908302716936) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 70926889590849) (lf 114362363281476) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 855771350710796430) (lf 864793392365174842) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115691421873) (lf 105560633049152) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029808136231) (lf 8707863076682223829000) (lf 61029808136231) (lf 61029808136231)) (lf 3408169))) (node (node (node (lf 10134610055) (lf 3408231) (lf 10134610055) (lf 10134610055)) (node (lf 129754989887628) (lf 1117018061242564708) (lf 129754989887628) (lf 129754989887628)) (node (lf 7449747535) (lf 1071955127001006092) (lf 7449747535) (lf 7449747535)) (node (lf 958547) (lf 103363622961166) (lf 958547) (lf 958547))) (node (node (lf 10403111059) (lf 13087408240) (lf 10403111059) (lf 10403111059)) (node (lf 417831) (lf 136349106503752) (lf 417831) (lf 417831)) (node (lf 14967038163) (lf 15838576691) (lf 14967038163) (lf 14967038163)) (node (lf 16980598971) (lf 8191291198819703324692) (lf 16980598971) (lf 16980598971))) (node (node (lf 50031738707987) (lf 1116979578335592478) (lf 50031738707987) (lf 50031738707987)) (node (lf 11658900736126696767540) (lf 1008892084880998428) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 140202833862875) (lf 6051198663690790535176) (lf 140202833862875) (lf 140202833862875)) (node (lf 3318163) (lf 14899216478) (lf 3318163) (lf 3318163))) (node (node (lf 10773348921001831055364) (lf 963877535526600768) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1613893) (lf 1144030862041055304) (lf 1613893) (lf 1613893)) (node (lf 16644882660) (lf 6936642381429482881036) (lf 16644882660) (lf 16644882660)) (lf 3359031))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 155653) (lf 155653)) (node (lf 12148088997) (lf 1035933476740448320) (lf 12148088997) (lf 12148088997)) (node (lf 125908377247941) (lf 1144039658134208584) (lf 125908377247941) (lf 125908377247941)) (node (lf 16644866216) (lf 8781316788803793485836) (lf 16644866216) (lf 16644866216))) (node (node (lf 7305658333200028598407) (lf 3178861) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7449600047) (lf 126453166243942) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 738668407637180430) (lf 7449862223) (lf 7449862223)) (node (lf 2023669) (lf 129751902421006) (lf 2023669) (lf 2023669))) (node (node (lf 46732801122323) (lf 139647641542782) (lf 46732801122323) (lf 46732801122323)) (node (lf 1564857) (lf 1135024763506229334) (lf 1564857) (lf 1564857)) (node (lf 9076798001593970114710) (lf 15973376110) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 103364428267546) (lf 16846119099) (lf 16846119099))) (node (node (lf 87421711769747) (lf 810740301231980584) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953559227) (lf 8412724189696705167388) (lf 12953559227) (lf 12953559227)) (node (lf 140202699579551) (lf 84671522357256) (lf 140202699579551) (lf 140202699579551)) (node (lf 3547567) (lf 7231970443788607258660) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204359) (lf 3260741) (lf 1204359) (lf 1204359)) (node (lf 15503515783) (lf 126456924258376) (lf 15503515783) (lf 15503515783)) (node (lf 1035945575865442498) (lf 1117018059967430756) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 62129722712165) (lf 7231862344203410636812) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 1155085) (lf 3391859) (lf 1155085) (lf 1155085)) (node (lf 1071961176664227982) (lf 1144052856904466556) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62128917192777) (lf 846775146168942612) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389599349) (lf 8191246159524894654478) (lf 8389599349) (lf 8389599349))) (node (node (lf 117110136348821) (lf 1026904287253135384) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825639465) (lf 702645109585575960) (lf 3825639465) (lf 3825639465)) (node (lf 136354475966616) (lf 122057602818142) (lf 136354475966616) (lf 136354475966616)) (node (lf 139105000128700) (lf 8707863086577828479002) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 1946329101) (lf 107214061240366) (lf 1946329101) (lf 1946329101)) (node (lf 1564735) (lf 9297969753449839362088) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 9127854088) (lf 15504023779) (lf 15504023779)) (node (lf 3260687) (lf 1071986465498316908) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483134469) (lf 3244369) (lf 2483134469) (lf 2483134469)) (node (lf 11879653541) (lf 1135023663659057236) (lf 11879653541) (lf 11879653541)) (node (lf 876635) (lf 1112497968739041288) (lf 876635) (lf 876635)) (node (lf 62129856897071) (lf 882782501369053196) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7600770206283894702214) (lf 3416479) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 417811) (lf 1134992877669023772) (lf 417811) (lf 417811)) (node (lf 5704933395) (lf 12013830180) (lf 5704933395) (lf 5704933395)) (node (lf 16980549813) (lf 7305604288900155785236) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893319) (lf 837755301926486044) (lf 10268893319) (lf 10268893319)) (node (lf 12416524441) (lf 7895918118056491204636) (lf 12416524441) (lf 12416524441)) (node (lf 8389402715) (lf 108863664685126) (lf 8389402715) (lf 8389402715)) (node (lf 70927023841393) (lf 15839133804) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 52228882915343) (lf 1008905281906409524) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819226783) (lf 1144013269855240244) (lf 12819226783) (lf 12819226783)) (node (lf 16443613413) (lf 8191237149027105013768) (lf 16443613413) (lf 16443613413)) (node (lf 3293467) (lf 8707863110767084290118) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1006706695) (lf 3342685) (lf 1006706695) (lf 1006706695)) (node (lf 15906250917) (lf 123158389456992) (lf 15906250917) (lf 15906250917)) (node (lf 8634058124478226382986) (lf 98418102992908) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1144045712696787118) (lf 6936642382528994508814) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 7674638247921714299016) (lf 13087408200) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 134702859460757) (lf 1008908580776837178) (lf 134702859460757) (lf 134702859460757)) (node (lf 14295916693) (lf 13289021510) (lf 14295916693) (lf 14295916693)) (node (lf 1693423836756623416) (lf 936845489449074708) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 10268893321) (lf 1116999920441557020) (lf 10268893321) (lf 10268893321)) (node (lf 1126004372998078618) (lf 864776895194464284) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825498701915) (lf 630578723212591112) (lf 69825498701915) (lf 69825498701915)) (node (lf 70926621089857) (lf 114362497499206) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 8191210140077751713934) (lf 1116994971498381370) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115624272048) (lf 9298167925027583557696) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007367) (lf 1071931486695702536) (lf 15504007367) (lf 15504007367)) (lf 3195179)))) (node (node (node (node (lf 286727) (lf 3178813) (lf 286727) (lf 286727)) (node (lf 15369412773) (lf 1116998270033264704) (lf 15369412773) (lf 15369412773)) (node (lf 1026932878448541828) (lf 139646433361992) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8255283307) (lf 8781343810401557757964) (lf 8255283307) (lf 8255283307))) (node (node (lf 9740205143286557491204) (lf 3309933) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11142328850567594819598) (lf 1144040762276560998) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14966989007) (lf 1112496869630050318) (lf 14966989007) (lf 14966989007)) (node (lf 2007219) (lf 7674584203072756809742) (lf 2007219) (lf 2007219))) (node (node (lf 46732801187861) (lf 756688309610414104) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564851) (lf 1144037460319125600) (lf 1564851) (lf 1564851)) (node (lf 16711950551) (lf 1466496) (lf 16711950551) (lf 16711950551)) (node (lf 8389615725) (lf 122056126218266) (lf 8389615725) (lf 8389615725))) (node (node (lf 8043492070650799079562) (lf 1008898684836642856) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16980091067) (lf 1116978477548830748) (lf 16980091067) (lf 16980091067)) (node (lf 9371954918371161129118) (lf 7674539163777948139528) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3211529) (lf 8191291207615796346916) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335435) (lf 3211591) (lf 1335435) (lf 1335435)) (node (lf 31338833158153) (lf 136352529055816) (lf 31338833158153) (lf 31338833158153)) (node (lf 8486466157489704943750) (lf 9372081032898448162936) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639371844329750628) (lf 8781388846397831544844) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 147336437276676) (lf 3539315) (lf 147336437276676) (lf 147336437276676)) (node (lf 106114751783081) (lf 1143997877900525592) (lf 106114751783081) (lf 106114751783081)) (node (lf 1513271053890756686) (lf 999897533499818004) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8389566565) (lf 8191291195521168441358) (lf 8389566565) (lf 8389566565))) (node (node (lf 7822230218758660702340) (lf 1116976279800709144) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362543129) (lf 9297969744653746339864) (lf 4362543129) (lf 4362543129)) (node (lf 1007707) (lf 882808889044140092) (lf 1007707) (lf 1007707)) (node (lf 2089087) (lf 107763145932836) (lf 2089087) (lf 2089087))) (node (node (lf 103914386186389) (lf 95666840666158) (lf 103914386186389) (lf 103914386186389)) (node (lf 8523358271) (lf 1008898683024703528) (lf 8523358271) (lf 8523358271)) (node (lf 1876069) (lf 882802293115224072) (lf 1876069) (lf 1876069)) (node (lf 3473683) (lf 8781541995173441486908) (lf 3473683) (lf 3473683)))) (node (node (node (lf 4630814725) (lf 3391829) (lf 4630814725) (lf 4630814725)) (node (lf 101716705222793) (lf 1008923973604081750) (lf 101716705222793) (lf 101716705222793)) (node (lf 1794253) (lf 74775381041160) (lf 1794253) (lf 1794253)) (node (lf 110621361578709332567834702) (lf 891789700623810572) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 79724190736521) (lf 83572548526104) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466515) (lf 92368640999464) (lf 1466515) (lf 1466515)) (node (lf 14698586323) (lf 1466544) (lf 14698586323) (lf 14698586323)) (node (lf 9298276040562678857908) (lf 103364025614356) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10671546503) (lf 85771235688476) (lf 10671546503) (lf 10671546503)) (node (lf 1531963) (lf 6862945485923151052828) (lf 1531963) (lf 1531963)) (node (lf 8389353501) (lf 5239505895649074839560) (lf 8389353501) (lf 8389353501)) (node (lf 70927023808609) (lf 108864268189756) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 87421577519247) (lf 107214464221236) (lf 87421577519247) (lf 87421577519247)) (node (lf 1581121) (lf 9371810782835944980538) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 8707754990291166740488) (lf 16443547813) (lf 16443547813)) (lf 3178789))) (node (node (node (lf 4764852231) (lf 3318163) (lf 4764852231) (lf 4764852231)) (node (lf 12684927117) (lf 1135030264486920288) (lf 12684927117) (lf 12684927117)) (node (lf 15906480325) (lf 891789696731340812) (lf 15906480325) (lf 15906480325)) (node (lf 62129856946257) (lf 8191020979543525720078) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1204243) (lf 117660831580246) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759956) (lf 105562780860480) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443416725) (lf 13960110160) (lf 16443416725) (lf 16443416725)) (node (lf 8389615707) (lf 7305757411287486660628) (lf 8389615707) (lf 8389615707))) (node (node (lf 12416393353) (lf 1144021518205829148) (lf 12416393353) (lf 12416393353)) (node (lf 68723839311931) (lf 8412580074508629049372) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825364451415) (lf 792711608869699592) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162371) (lf 13288603718) (lf 3162371) (lf 3162371))) (node (node (lf 11208532131) (lf 1144016569262653498) (lf 11208532131) (lf 11208532131)) (node (lf 581699) (lf 9371972915721065496640) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 7305550241306580729868) (lf 15503777959) (lf 15503777959)) (lf 3359023)))) (node (node (node (node (lf 548899) (lf 3375425) (lf 548899) (lf 548899)) (node (lf 6912548903) (lf 1144019867797536832) (lf 6912548903) (lf 6912548903)) (node (lf 47834058006599) (lf 1144031961552912470) (lf 47834058006599) (lf 47834058006599)) (node (lf 1007723) (lf 107761535320076) (lf 1007723) (lf 1007723))) (node (node (lf 684626317392527492) (lf 3285391) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 131404458762415) (lf 138551552344176) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040714439) (lf 1112518859862933518) (lf 16040714439) (lf 16040714439)) (node (lf 2056419) (lf 999895883829723150) (lf 2056419) (lf 2056419))) (node (node (lf 83418980840616371656237060) (lf 864774700667502616) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1564823) (lf 1135033559599251558) (lf 1564823) (lf 1564823)) (node (lf 15101239449) (lf 936838887815667748) (lf 15101239449) (lf 15101239449)) (node (lf 8658067517) (lf 6936714446720102334490) (lf 8658067517) (lf 8658067517))) (node (node (lf 1286173) (lf 1116999921246863400) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 9372062967922403770396) (lf 12953559197) (lf 12953559197)) (node (lf 6510338129) (lf 11812274184) (lf 6510338129) (lf 6510338129)) (node (lf 3195149) (lf 999906881227702340) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597603) (lf 3162443) (lf 1597603) (lf 1597603)) (node (lf 1333096278779019272) (lf 963886877818667092) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 44535120437257) (lf 806225706286743560) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127639781) (lf 1071953477733564428) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1171471) (lf 3408249) (lf 1171471) (lf 1171471)) (node (lf 11879653521) (lf 837755302262030364) (lf 11879653521) (lf 11879653521)) (node (lf 1008921229322190992) (lf 12013748250) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7852433461) (lf 8707863079980758712334) (lf 7852433461) (lf 7852433461))) (node (node (lf 1677910035) (lf 1143997877564981272) (lf 1677910035) (lf 1677910035)) (node (lf 8120639513) (lf 9371810764144247308312) (lf 8120639513) (lf 8120639513)) (node (lf 8255135771) (lf 1112503470323793988) (lf 8255135771) (lf 8255135771)) (node (lf 140204578824383) (lf 129753378816036) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 86321998758028) (lf 1144009972192886830) (lf 86321998758028) (lf 86321998758028)) (node (lf 4228243487) (lf 1144009971320029230) (lf 4228243487) (lf 4228243487)) (node (lf 64328745918501) (lf 1062946278210371592) (lf 64328745918501) (lf 64328745918501)) (node (lf 3408153) (lf 891820486949388356) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221568645) (lf 3473751) (lf 13221568645) (lf 13221568645)) (node (lf 6789194545579406164104) (lf 1117010364661170262) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1794255) (lf 1112467182681440268) (lf 1794255) (lf 1794255)) (node (lf 110621361574202983892762670) (lf 8781650055176219508748) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 114908697059465) (lf 107212988088350) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987297813) (lf 1134999474738790440) (lf 64324987297813) (lf 64324987297813)) (node (lf 8043744303020015894674) (lf 12617932860) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974935) (lf 122055723565076) (lf 974935) (lf 974935))) (node (node (lf 1253401) (lf 1008892087766876188) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 7084360458003596869660) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389304349) (lf 6051162634893771505672) (lf 8389304349) (lf 8389304349)) (node (lf 70927023611969) (lf 130854501072956) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 122608365592731) (lf 1135014320561684532) (lf 122608365592731) (lf 122608365592731)) (node (lf 1441222253865320508) (lf 9371954898024021098554) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 9003074083391570215076) (lf 8707800026287440527368) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309861))) (node (node (node (lf 10134560903) (lf 3391845) (lf 10134560903) (lf 10134560903)) (node (lf 129754989985956) (lf 1035953267949748324) (lf 129754989985956) (lf 129754989985956)) (node (lf 1695823) (lf 999897532962947084) (lf 1695823) (lf 1695823)) (node (lf 1657386792662171728) (lf 84671925010446) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10134659219) (lf 126456924602470) (lf 10134659219) (lf 10134659219)) (node (lf 516153) (lf 116557896908872) (lf 516153) (lf 516153)) (node (lf 12618104422856248672326) (lf 14899634270) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17114833147) (lf 8781532965983954173972) (lf 17114833147) (lf 17114833147))) (node (node (lf 50031738724379) (lf 963857191004717086) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723839311925) (lf 9298023790048298139676) (lf 68723839311925) (lf 68723839311925)) (node (lf 105784551419033653416149022) (lf 8707502788712033533960) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227907) (lf 13959692368) (lf 3227907) (lf 3227907))) (node (node (lf 55528088969251) (lf 954868683447631936) (lf 55528088969251) (lf 55528088969251)) (node (lf 1630403) (lf 9298276011418640646208) (lf 1630403) (lf 1630403)) (node (lf 15504023721) (lf 5682263784414951669772) (lf 15504023721) (lf 15504023721)) (lf 3391797)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 11745419427) (lf 117660831105096) (lf 11745419427) (lf 11745419427)) (node (lf 98530627489893313900199942) (lf 1144037459111051360) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040943843) (lf 129751768203276) (lf 16040943843) (lf 16040943843))) (node (node (lf 756688309946753156) (lf 3457393) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 855780697969049742) (lf 1135043458626453624) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16040714383) (lf 12013699092) (lf 16040714383) (lf 16040714383)) (node (lf 1859763) (lf 7305793436785970806798) (lf 1859763) (lf 1859763))) (node (node (lf 99516339658901) (lf 954846693215076376) (lf 99516339658901) (lf 99516339658901)) (node (lf 2023575) (lf 1135043455203901560) (lf 2023575) (lf 2023575)) (node (lf 123159665344664) (lf 135802975027270) (lf 123159665344664) (lf 123159665344664)) (node (lf 139105067180221) (lf 1071953478673088538) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 33537051025421) (lf 1144021519011135528) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980091061) (lf 9371729702649489375262) (lf 16980091061) (lf 16980091061)) (node (lf 15101321425) (lf 114358336749576) (lf 15101321425) (lf 15101321425)) (node (lf 3326221) (lf 108863463358534) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409359877) (lf 3293515) (lf 1409359877) (lf 1409359877)) (node (lf 97318121824393) (lf 116557561593940) (lf 97318121824393) (lf 97318121824393)) (node (lf 745551) (lf 806234502379896840) (lf 745551) (lf 745551)) (node (lf 1957999) (lf 7674728317161321299980) (lf 1957999) (lf 1957999))) (node (node (lf 9961593105864873598982) (lf 3506553) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1466419) (lf 1008892088102420508) (lf 1466419) (lf 1466419)) (node (lf 123159329734800) (lf 96767358984218) (lf 123159329734800) (lf 123159329734800)) (node (lf 16712114389) (lf 1071934785230585870) (lf 16712114389) (lf 16712114389))) (node (node (lf 5838659603) (lf 878294296783290396) (lf 5838659603) (lf 5838659603)) (node (lf 16711622837) (lf 1116976278525575192) (lf 16711622837) (lf 16711622837)) (node (lf 14698569883) (lf 1112503470458011718) (lf 14698569883) (lf 14698569883)) (node (lf 1148555360443547838) (lf 13154779204) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 103364630315148) (lf 107214463893556) (lf 103364630315148) (lf 103364630315148)) (node (lf 17114341567) (lf 1135006070465953844) (lf 17114341567) (lf 17114341567)) (node (lf 15906676963) (lf 7305757404690416893960) (lf 15906676963) (lf 15906676963)) (node (lf 3162395) (lf 8781713136357328388164) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074183301) (lf 3195229) (lf 11074183301) (lf 11074183301)) (node (lf 163834346553378) (lf 1144031966183538774) (lf 163834346553378) (lf 163834346553378)) (node (lf 1925315) (lf 9396215820) (lf 1925315) (lf 1925315)) (node (lf 140203773255855) (lf 1071933685718958092) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 114910844559501) (lf 107214464483380) (lf 114910844559501) (lf 114910844559501)) (node (lf 103916265447573) (lf 1135002773273673774) (lf 103916265447573) (lf 103916265447573)) (node (lf 7852433477) (lf 13154803780) (lf 7852433477) (lf 7852433477)) (node (lf 2023639) (lf 792723704303091732) (lf 2023639) (lf 2023639))) (node (node (lf 1261038683667218440) (lf 1035913685531148316) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 855787295844221082) (lf 810733702350274588) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1567320846086340636) (lf 7674476113383164837896) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 70926889525345) (lf 122058944790596) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 999886538786652302) (lf 963872584167505978) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115557171377) (lf 1116998268757803072) (lf 106115557171377) (lf 106115557171377)) (node (lf 13208400242012121219110) (lf 8781650052977196253192) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457321))) (node (node (node (lf 11208351879) (lf 3424615) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 1117018065000661092) (lf 1433647) (lf 1433647)) (node (lf 5436465167) (lf 1071933685114978316) (lf 5436465167) (lf 5436465167)) (node (lf 958515) (lf 107761669537806) (lf 958515) (lf 958515))) (node (node (lf 14161240211) (lf 136349106659448) (lf 14161240211) (lf 14161240211)) (node (lf 417815) (lf 138548129792072) (lf 417815) (lf 417815)) (node (lf 14430134471) (lf 15839158380) (lf 14430134471) (lf 14430134471)) (node (lf 17114816747) (lf 8781587009179482718228) (lf 17114816747) (lf 17114816747))) (node (node (lf 10404224882845128286226) (lf 1134993976845107230) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11658900736126696767516) (lf 1134992876326420508) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 140202833862871) (lf 7674512142180183867400) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326211) (lf 130857722298476) (lf 3326211) (lf 3326211))) (node (node (lf 88255274414891845003001860) (lf 1008911878976176192) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55531042054213) (lf 1144031961552699464) (lf 55531042054213) (lf 55531042054213)) (node (lf 136354878750888) (lf 7231790286609372577804) (lf 136354878750888) (lf 136354878750888)) (lf 3408183))))) (node (node (node (node (node (lf 286725) (lf 3359035) (lf 286725) (lf 286725)) (node (lf 15369314469) (lf 1035935129564659776) (lf 15369314469) (lf 15369314469)) (node (lf 125908377182341) (lf 1144040757645852744) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925227) (lf 84671790792716) (lf 1925227) (lf 1925227))) (node (node (lf 1122313) (lf 3195245) (lf 1122313) (lf 1122313)) (node (lf 7449468943) (lf 126456924340326) (lf 7449468943) (lf 7449468943)) (node (lf 6375989263) (lf 806234502782550030) (lf 6375989263) (lf 6375989263)) (node (lf 2056437) (lf 130851414065166) (lf 2056437) (lf 2056437))) (node (node (lf 29139004497941) (lf 139651064135806) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515687) (lf 123154966904928) (lf 1515687) (lf 1515687)) (node (lf 15101255893) (lf 15972884590) (lf 15101255893) (lf 15101255893)) (node (lf 9372081034554964132026) (lf 107762474844186) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 102815008792731) (lf 864783496760524840) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557187741) (lf 9150593952646429409308) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371954918371161194702) (lf 6051225685288554807304) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3383707) (lf 7674728330355460833316) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335431) (lf 3293509) (lf 1335431) (lf 1335431)) (node (lf 8486285992611741450374) (lf 9329049672) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 963883583311200390) (lf 1135043453861691504) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 68726792478821) (lf 7305649320498383061004) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 147336437276676) (lf 3424627) (lf 147336437276676) (lf 147336437276676)) (node (lf 11879702697) (lf 702645114417414168) (lf 11879702697) (lf 11879702697)) (node (lf 12396716473473078771784) (lf 891794094777851924) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 8121131109) (lf 8707754993589701623822) (lf 8121131109) (lf 8121131109))) (node (node (lf 6641530511650192507012) (lf 1035911486507892760) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3825639449) (lf 7822122132363240767512) (lf 3825639449) (lf 3825639449)) (node (lf 1794139) (lf 135805659381870) (lf 1794139) (lf 1794139)) (node (lf 139105000063164) (lf 8781650062872800903194) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 4093878293) (lf 954858787842981934) (lf 4093878293) (lf 4093878293)) (node (lf 4362592315) (lf 9297996775047603634216) (lf 4362592315) (lf 4362592315)) (node (lf 15504007331) (lf 7674584199774221926408) (lf 15504007331) (lf 15504007331)) (node (lf 3293455) (lf 130853695914094) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630618117) (lf 3260753) (lf 4630618117) (lf 4630618117)) (node (lf 101716168319113) (lf 1135023667417153620) (lf 101716168319113) (lf 101716168319113)) (node (lf 1486246157188972610) (lf 936847137911209992) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 69826572574767) (lf 8191246158425383026700) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7600842263877932630150) (lf 3383707) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1482931) (lf 1144000076923781148) (lf 1482931) (lf 1482931)) (node (lf 6107619411) (lf 11006828580) (lf 6107619411) (lf 6107619411)) (node (lf 16443547861) (lf 8781343814799604269076) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429659287) (lf 878304192388087836) (lf 14429659287) (lf 14429659287)) (node (lf 16711622825) (lf 8264852999531353325596) (lf 16711622825) (lf 16711622825)) (node (lf 6510305309) (lf 1112519963803762768) (lf 6510305309) (lf 6510305309)) (node (lf 70927023841377) (lf 15973351534) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 52228882882575) (lf 1026919680415924276) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325167) (lf 9372062981116543303732) (lf 17114325167) (lf 17114325167)) (node (lf 15906676933) (lf 8707745983091911983112) (lf 15906676933) (lf 15906676933)) (node (lf 3326235) (lf 999907977518104646) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1543577607) (lf 3162463) (lf 1543577607) (lf 1543577607)) (node (lf 12685025421) (lf 1117015862219309152) (lf 12685025421) (lf 12685025421)) (node (lf 14027432133) (lf 96766419460108) (lf 14027432133) (lf 14027432133)) (node (lf 1144045712428351662) (lf 7231790287708884205582) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 936845489248256140) (lf 116557897359444) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 134702322458773) (lf 1026922979286351930) (lf 134702322458773) (lf 134702322458773)) (node (lf 117112149942421) (lf 13288529990) (lf 117112149942421) (lf 117112149942421)) (node (lf 2040053) (lf 999895884232376340) (lf 2040053) (lf 2040053))) (node (node (lf 101715094446217) (lf 1134992877333479452) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548349) (lf 7822284264148849655836) (lf 1548349) (lf 1548349)) (node (lf 69825498701911) (lf 5460875831733246869512) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926620958785) (lf 122059079008326) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 303139) (lf 1116999922454822970) (lf 303139) (lf 303139)) (node (lf 106115490054320) (lf 9371954901322555981888) (lf 106115490054320) (lf 106115490054320)) (node (lf 15504007335) (lf 5682236762817187397644) (lf 15504007335) (lf 15504007335)) (lf 3244331)))) (node (node (node (node (lf 548871) (lf 3277117) (lf 548871) (lf 548871)) (node (lf 125906229436549) (lf 1116999922857476160) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026937276495052932) (lf 1135043453861691464) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 893035) (lf 90169349013516) (lf 893035) (lf 893035))) (node (node (lf 9740205152082650513412) (lf 3342701) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 97318524477583) (lf 136348770959472) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040730831) (lf 891811142040076302) (lf 16040730831) (lf 16040730831)) (node (lf 2056439) (lf 882802293517877262) (lf 2056439) (lf 2056439))) (node (node (lf 83417800140907063963435012) (lf 783709907374686232) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1466535) (lf 125353990160484) (lf 1466535) (lf 1466535)) (node (lf 15101255833) (lf 1048695) (lf 15101255833) (lf 15101255833)) (node (lf 68727732019261) (lf 129752707727386) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 8043618172539944263818) (lf 92368305782824) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953559221) (lf 1134992876326748188) (lf 12953559221) (lf 12953559221)) (node (lf 9371954918370892693662) (lf 8191047997842755108872) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3227913) (lf 8781587017975575740452) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597579) (lf 3227975) (lf 1597579) (lf 1597579)) (node (lf 1333096278779019300) (lf 138551552344136) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 44535120453701) (lf 1466487) (lf 44535120453701) (lf 44535120453701)) (node (lf 1639378441600868458) (lf 738667313292935180) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 10537279629) (lf 3228021) (lf 10537279629) (lf 10537279629)) (node (lf 97318524493969) (lf 711654512695427100) (lf 97318524493969) (lf 97318524493969)) (node (lf 1513271053890756680) (lf 1071938082557026324) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 8389566517) (lf 8707800029585975410702) (lf 8389566517) (lf 8389566517))) (node (node (lf 7822230220957683957892) (lf 1116999920173121560) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120705081) (lf 8265006119719660945432) (lf 8120705081) (lf 8120705081)) (node (lf 745499) (lf 1112497972228702268) (lf 745499) (lf 745499)) (node (lf 70927023726687) (lf 108862657576996) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 103914386186381) (lf 1116988374428614702) (lf 103914386186381) (lf 103914386186381)) (node (lf 4228341807) (lf 9371954888128416448552) (lf 4228341807) (lf 4228341807)) (node (lf 59930162520133) (lf 891809492369981448) (lf 59930162520133) (lf 59930162520133)) (node (lf 3227925) (lf 8191246189211708604484) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9463472261) (lf 3490133) (lf 9463472261) (lf 9463472261)) (node (lf 12416589993) (lf 1026938372113596502) (lf 12416589993) (lf 12416589993)) (node (lf 1925325) (lf 98415418540040) (lf 1925325) (lf 1925325)) (node (lf 110620845065368920025317422) (lf 8191291194421656813580) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 97316511015053) (lf 107212585435160) (lf 97316511015053) (lf 97316511015053)) (node (lf 1482805) (lf 954855489643642920) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 1441911) (lf 14295916691) (lf 14295916691)) (node (lf 991351) (lf 107762072190996) (lf 991351) (lf 991351))) (node (node (lf 14429708439) (lf 954848892238331932) (lf 14429708439) (lf 14429708439)) (node (lf 4228358203) (lf 7084306414808068325404) (lf 4228358203) (lf 4228358203)) (node (lf 8389402709) (lf 5460866824533992112136) (lf 8389402709) (lf 8389402709)) (node (lf 70927023808577) (lf 114361826410556) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 122606218076311) (lf 1116991672963498036) (lf 122606218076311) (lf 122606218076311)) (node (lf 70922862583869) (lf 1135009369000837178) (lf 70922862583869) (lf 70922862583869)) (node (lf 15369543845) (lf 8781541966586139164680) (lf 15369543845) (lf 15369543845)) (lf 3195173))) (node (node (node (lf 4765048839) (lf 3342687) (lf 4765048839) (lf 4765048839)) (node (lf 15906152589) (lf 1144037459983581280) (lf 15906152589) (lf 15906152589)) (node (lf 13758931085) (lf 891811141905858572) (lf 13758931085) (lf 13758931085)) (node (lf 70926084202577) (lf 8707529813608332689422) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1543675923) (lf 123154967126112) (lf 1543675923) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 1116998270368809024) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 13959618640) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389615675) (lf 8191201126827155750932) (lf 8389615675) (lf 8389615675))) (node (node (lf 828746454143238280) (lf 756691608145297438) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 33539064504349) (lf 8486367050803601473564) (lf 33539064504349) (lf 33539064504349)) (node (lf 52232909938719) (lf 6936615357632695353352) (lf 52232909938719) (lf 52232909938719)) (node (lf 3187075) (lf 122059750096976) (lf 3187075) (lf 3187075))) (node (node (lf 15235063971) (lf 1144021520219095098) (lf 15235063971) (lf 15235063971)) (node (lf 680003) (lf 1116998268758130752) (lf 680003) (lf 680003)) (node (lf 131407143297191) (lf 7674485122781442850828) (lf 131407143297191) (lf 131407143297191)) (lf 3440943)))) (node (node (node (node (lf 9518817198302440767492) (lf 3408193) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6912598055) (lf 1144021520621748288) (lf 6912598055) (lf 6912598055)) (node (lf 56630687899719) (lf 9371972933313251541088) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040960235) (lf 108861046964236) (lf 16040960235) (lf 16040960235))) (node (node (lf 756683911430455428) (lf 3309935) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131403519221903) (lf 139647305891952) (lf 131403519221903) (lf 131403519221903)) (node (lf 13893165199) (lf 1071955127135223822) (lf 13893165199) (lf 13893165199)) (node (lf 2056403) (lf 1062946278613024782) (lf 2056403) (lf 2056403))) (node (node (lf 99516071190675) (lf 878307490654584856) (lf 99516071190675) (lf 99516071190675)) (node (lf 2023615) (lf 136349106503792) (lf 2023615) (lf 2023615)) (node (lf 16711852185) (lf 936838890433151012) (lf 16711852185) (lf 16711852185)) (node (lf 8389566573) (lf 7674584209669826576410) (lf 8389566573) (lf 8389566573))) (node (node (lf 15944730714125) (lf 1134999474403246120) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980123837) (lf 9372080982320913285148) (lf 16980123837) (lf 16980123837)) (node (lf 8657838175) (lf 103363220307976) (lf 8657838175) (lf 8657838175)) (node (lf 3244301) (lf 936857585956028486) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3195211) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1333096278779002888) (lf 1008922877850550356) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 1477220814650114056) (lf 9127223304) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 139104127590605) (lf 7231970430594467725324) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1216014782356905990) (lf 3424633) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 12953460881) (lf 864776900026302492) (lf 12953460881) (lf 12953460881)) (node (lf 114912791199888) (lf 10335739930) (lf 114912791199888) (lf 114912791199888)) (node (lf 112434676557187076642734132) (lf 8781650056275731136526) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 2080579607) (lf 1144021517937393688) (lf 2080579607) (lf 2080579607)) (node (lf 12953526453) (lf 1143997876692123672) (lf 12953526453) (lf 12953526453)) (node (lf 14967070931) (lf 1062957276212330564) (lf 14967070931) (lf 14967070931)) (node (lf 140203773386943) (lf 130852890460196) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 103364630364308) (lf 864790093830291508) (lf 103364630364308) (lf 103364630364308)) (node (lf 12953575611) (lf 864790092018352180) (lf 12953575611) (lf 12953575611)) (node (lf 59930162274341) (lf 1071953477465128968) (lf 59930162274341) (lf 59930162274341)) (node (lf 3473689) (lf 8707800059272789360708) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10000375941) (lf 3490135) (lf 10000375941) (lf 10000375941)) (node (lf 163831125229602) (lf 1135024763170685014) (lf 163831125229602) (lf 163831125229602)) (node (lf 1925327) (lf 806225706555179020) (lf 1925327) (lf 1925327)) (node (lf 140203773485231) (lf 999876091680899084) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 114910844559503) (lf 92368641548328) (lf 114910844559503) (lf 114910844559503)) (node (lf 93091568025198314593337380) (lf 1144006673993547816) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 12617441340) (lf 1744981) (lf 1744981)) (node (lf 2040055) (lf 129752305074196) (lf 2040055) (lf 2040055))) (node (node (lf 13745439023113) (lf 1008913529384468508) (lf 13745439023113) (lf 13745439023113)) (node (lf 105016045559963) (lf 810733699665920028) (lf 105016045559963) (lf 105016045559963)) (node (lf 1567320846489043028) (lf 6936606350433440595976) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 70926889590897) (lf 12617515068) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 122606218043535) (lf 1144013270727770164) (lf 122606218043535) (lf 122606218043535)) (node (lf 1441222253865320504) (lf 1116994970223247418) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1892455) (lf 8781587002582412951560) (lf 1892455) (lf 1892455)) (lf 3326245))) (node (node (node (lf 11208302727) (lf 3506533) (lf 11208302727) (lf 11208302727)) (node (lf 129754184581260) (lf 125353654616164) (lf 129754184581260) (lf 129754184581260)) (node (lf 5436465223) (lf 1062947927746248716) (lf 5436465223) (lf 5436465223)) (node (lf 1657395039200723024) (lf 90169483231246) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 10403094675) (lf 9664815216) (lf 10403094675) (lf 10403094675)) (node (lf 466967) (lf 125353990062152) (lf 466967) (lf 466967)) (node (lf 12618104422856248672278) (lf 14899142750) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599019) (lf 7674737328758622568468) (lf 16980599019) (lf 16980599019))) (node (node (lf 50029859659795) (lf 1008893187278503966) (lf 50029859659795) (lf 50029859659795)) (node (lf 68723839311901) (lf 9371810766343270563868) (lf 68723839311901) (lf 68723839311901)) (node (lf 105785658228184424664121374) (lf 639585922467348488) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3252619) (lf 129757271130206) (lf 3252619) (lf 3252619))) (node (node (lf 55528894308389) (lf 954870336271843392) (lf 55528894308389) (lf 55528894308389)) (node (lf 1728707) (lf 9372062987713613070400) (lf 1728707) (lf 1728707)) (node (lf 16711999657) (lf 81373255860236) (lf 16711999657) (lf 16711999657)) (lf 3473717)))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 1335429) (lf 1335429)) (node (lf 15503515811) (lf 123154631229512) (lf 15503515811) (lf 15503515811)) (node (lf 98531217785703672605851654) (lf 9298276029010826690656) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846282987) (lf 130851279847436) (lf 16846282987) (lf 16846282987))) (node (node (lf 1155211) (lf 3482023) (lf 1155211) (lf 1155211)) (node (lf 1071961176731410598) (lf 1144050654123114616) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1712209) (lf 738671706172063764) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 7674728318260832927758) (lf 1728691) (lf 1728691))) (node (node (lf 117108525703317) (lf 954870333587488792) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653869361316282518) (lf 1144050654458658936) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1117015867253227672) (lf 114361223217232) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 139104664527037) (lf 7231970438291049119770) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1946378253) (lf 810743599766863918) (lf 1946378253) (lf 1946378253)) (node (lf 139100905971869) (lf 1144001175227007006) (lf 139100905971869) (lf 139100905971869)) (node (lf 15101313232) (lf 122054918258696) (lf 15101313232) (lf 15101313232)) (node (lf 3162383) (lf 999913478297469008) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483101701) (lf 3342667) (lf 2483101701) (lf 2483101701)) (node (lf 11879653543) (lf 116561319690324) (lf 11879653543) (lf 11879653543)) (node (lf 876623) (lf 98418102960136) (lf 876623) (lf 876623)) (node (lf 62129856929895) (lf 8191237151226128269324) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 96217938927759) (lf 3539321) (lf 96217938927759) (lf 96217938927759)) (node (lf 434227) (lf 1026906486611935260) (lf 434227) (lf 434227)) (node (lf 1728595) (lf 999897533902471194) (lf 1728595) (lf 1728595)) (node (lf 16712114357) (lf 84672327663636) (lf 16712114357) (lf 16712114357))) (node (node (lf 5838725143) (lf 783712106397941788) (lf 5838725143) (lf 5838725143)) (node (lf 12953526441) (lf 1134990677303492632) (lf 12953526441) (lf 12953526441)) (node (lf 16846119067) (lf 999907980940656710) (lf 16846119067) (lf 16846119067)) (node (lf 1148553160883421374) (lf 13288996934) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1302559) (lf 954862086377865268) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 1144013269854912564) (lf 12819325103) (lf 12819325103)) (node (lf 15369789637) (lf 8781496930589865377800) (lf 15369789637) (lf 15369789637)) (node (lf 3195163) (lf 8191291226307494019142) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221666949) (lf 3244381) (lf 13221666949) (lf 13221666949)) (node (lf 1342130966965370914) (lf 1026943873429831776) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1925339) (lf 16577036300) (lf 1925339) (lf 1925339)) (node (lf 1144045712696983758) (lf 81373390077966) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 114910844559497) (lf 105562781081664) (lf 114910844559497) (lf 114910844559497)) (node (lf 134702859493557) (lf 98965710766132) (lf 134702859493557) (lf 134702859493557)) (node (lf 5704818709) (lf 13154312260) (lf 5704818709) (lf 5704818709)) (node (lf 2039929) (lf 7231862348601457147924) (lf 2039929) (lf 2039929))) (node (node (lf 1261038683667202056) (lf 85771236016156) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1126004373065261234) (lf 8264979100320919928860) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1567320846488993820) (lf 8190984947447971807240) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 70926889525313) (lf 129755526299716) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 999903581552459926) (lf 1008908580441292858) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 869299194305118384) (lf 1144019866924679232) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13208400238163494748198) (lf 999873892657643528) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3506473))) (node (node (node (lf 13355835527) (lf 3457383) (lf 13355835527) (lf 13355835527)) (node (lf 3154436111) (lf 1135032463510175844) (lf 3154436111) (lf 3154436111)) (node (lf 6375989319) (lf 9529876494) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 108861181181966) (lf 811091) (lf 811091))) (node (node (lf 7748434236364146507923) (lf 136352529252472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 974871) (lf 139647641436232) (lf 974871) (lf 974871)) (node (lf 14967038151) (lf 15838666860) (lf 14967038151) (lf 14967038151)) (node (lf 17114816731) (lf 8707863083279293595668) (lf 17114816731) (lf 17114816731))) (node (node (lf 10404368998033204142098) (lf 1135014319085289502) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11658900734477227950108) (lf 1144000075715379228) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 123710025162911) (lf 8707529810309797806088) (lf 123710025162911) (lf 123710025162911)) (node (lf 3416479) (lf 15838740588) (lf 3416479) (lf 3416479))) (node (node (lf 10773348927598900822020) (lf 1008913531800387648) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11953868501719538221060) (lf 123152819290184) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15436906664) (lf 7305577262904345001996) (lf 15436906664) (lf 15436906664)) (lf 3424567))))) (node (node (node (node (node (lf 548869) (lf 3391803) (lf 548869) (lf 548869)) (node (lf 125906229469349) (lf 105562445316160) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026937276964839618) (lf 136347495825480) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7449976939) (lf 6936669403027247153164) (lf 7449976939) (lf 7449976939))) (node (node (lf 40134926082057) (lf 3244397) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026049777679) (lf 1135033563021803622) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449731087) (lf 96766553120782) (lf 7449731087) (lf 7449731087)) (node (lf 2007267) (lf 9530507278) (lf 2007267) (lf 2007267))) (node (node (lf 46731190542357) (lf 702645114081869848) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515671) (lf 1117015862554853472) (lf 1515671) (lf 1515671)) (node (lf 16711868629) (lf 16577839214) (lf 16711868629) (lf 16711868629)) (node (lf 2072701) (lf 108861986488346) (lf 2072701) (lf 2072701))) (node (node (lf 120407194837147) (lf 878307491728326696) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107381) (lf 9371954881531346681884) (lf 12685107381) (lf 12685107381)) (node (lf 8265145767599913156766) (lf 7231817306008113594376) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3490055) (lf 8191237164420267802660) (lf 3490055) (lf 3490055)))) (node (node (node (lf 1597575) (lf 3342661) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 13087146056) (lf 1384489) (lf 1384489)) (node (lf 1035941177349128326) (lf 1144050653250650224) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68727060930661) (lf 7674584201973245181964) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 17985282052) (lf 3473779) (lf 17985282052) (lf 17985282052)) (node (lf 12953460911) (lf 783709907710230552) (lf 12953460911) (lf 12953460911)) (node (lf 1513262256791076936) (lf 891811142442729492) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8121131093) (lf 8781541969884674048014) (lf 8121131093) (lf 8121131093))) (node (node (lf 7822122132367603810436) (lf 83572212760600) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120639541) (lf 8264843990133075312664) (lf 8120639541) (lf 8120639541)) (node (lf 778331) (lf 11812208691) (lf 778331) (lf 778331)) (node (lf 1139548161054703804) (lf 11812503588) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 4093878285) (lf 1008901983371526190) (lf 4093878285) (lf 4093878285)) (node (lf 4362592303) (lf 8265006128515753967656) (lf 4362592303) (lf 4362592303)) (node (lf 15772442787) (lf 8191093033839028895752) (lf 15772442787) (lf 15772442787)) (node (lf 3326223) (lf 7305793462074738245692) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483200005) (lf 3293521) (lf 2483200005) (lf 2483200005)) (node (lf 12416524453) (lf 1144030862913814612) (lf 12416524453) (lf 12416524453)) (node (lf 1695949) (lf 1112503466297262088) (lf 1695949) (lf 1695949)) (node (lf 61030076833839) (lf 8707754992490189996044) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7600842271574581174410) (lf 3441023) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1532083) (lf 1008893187614048286) (lf 1532083) (lf 1532083)) (node (lf 6107586579) (lf 16577232932) (lf 6107586579) (lf 6107586579)) (node (lf 16443547829) (lf 90169885884436) (lf 16443547829) (lf 16443547829))) (node (node (lf 10671546515) (lf 864776899690758172) (lf 10671546515) (lf 10671546515)) (node (lf 16711622809) (lf 711654510547943452) (lf 16711622809) (lf 16711622809)) (node (lf 8389353557) (lf 1071978769118249054) (lf 8389353557) (lf 8389353557)) (node (lf 70927023841345) (lf 1441920) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 52231030431759) (lf 1035926879670681652) (lf 52231030431759) (lf 52231030431759)) (node (lf 17114325151) (lf 864793390553235514) (lf 17114325151) (lf 17114325151)) (node (lf 15906676901) (lf 7674737322161552801800) (lf 15906676901) (lf 15906676901)) (node (lf 3440927) (lf 1062963869859545168) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617319431) (lf 3211615) (lf 2617319431) (lf 2617319431)) (node (lf 15906349233) (lf 1117015865977405536) (lf 15906349233) (lf 15906349233)) (node (lf 15906513101) (lf 882803942651101196) (lf 15906513101) (lf 15906513101)) (node (lf 9372022478413690945710) (lf 7305577264003856629774) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 936845489248256136) (lf 116561319952468) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 6936804533563976614036) (lf 1135009370343440442) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443416773) (lf 16577511494) (lf 16443416773) (lf 16443416773)) (node (lf 16712114361) (lf 1071953478270435348) (lf 16712114361) (lf 16712114361))) (node (node (lf 10268876937) (lf 1135014318951071772) (lf 10268876937) (lf 10268876937)) (node (lf 35738222026805) (lf 7896071240443822080028) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690001951) (lf 78074452492296) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926084087873) (lf 129755660517446) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 319523) (lf 1135009370007896122) (lf 319523) (lf 319523)) (node (lf 1597507) (lf 1026926275673751616) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 78074720927756) (lf 16040911047) (lf 16040911047)) (lf 3309867)))) (node (node (node (node (lf 286739) (lf 3309885) (lf 286739) (lf 286739)) (node (lf 8412526037914533249156) (lf 1135012668542779456) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670172895966150788) (lf 1144050653250650184) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 909419) (lf 11812306956) (lf 909419) (lf 909419))) (node (node (lf 92919001391241) (lf 3162479) (lf 92919001391241) (lf 92919001391241)) (node (lf 131403519221927) (lf 136352529055856) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027448463) (lf 936826793187762190) (lf 14027448463) (lf 14027448463)) (node (lf 2023651) (lf 891809492772634638) (lf 2023651) (lf 2023651))) (node (node (lf 83418980840616371656237074) (lf 810731505138958360) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1466519) (lf 1135032460087623780) (lf 1466519) (lf 1466519)) (node (lf 16711868569) (lf 2023552) (lf 16711868569) (lf 16711868569)) (node (lf 8658067565) (lf 130852219371546) (lf 8658067565) (lf 8658067565))) (node (node (lf 8043618171440365453450) (lf 107213658914856) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557138589) (lf 1144000075715706908) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371950412022486253726) (lf 8707556831907562078216) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3326217) (lf 891820490170613828) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335443) (lf 3342663) (lf 1335443) (lf 1335443)) (node (lf 1333088032240467976) (lf 139647305891912) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 40136939708425) (lf 135805658841139) (lf 40136939708425) (lf 40136939708425)) (node (lf 1639378441399517284) (lf 936845488912203788) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 13758603405) (lf 3252619) (lf 13758603405) (lf 13758603405)) (node (lf 106114751783057) (lf 756690508969213980) (lf 106114751783057) (lf 106114751783057)) (node (lf 123709085556881) (lf 98416223846420) (lf 123709085556881) (lf 123709085556881)) (node (lf 7852564565) (lf 8781587005880947834894) (lf 7852564565) (lf 7852564565))) (node (node (lf 7822230220957885309060) (lf 1134990678310223896) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3825541145) (lf 864774698855563288) (lf 3825541145) (lf 3825541145)) (node (lf 8255168603) (lf 1071960072789655603) (lf 8255168603) (lf 8255168603)) (node (lf 115457138711704186634616894) (lf 114360215797796) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 103914386137229) (lf 1116999921649516590) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228341791) (lf 1035923578652524590) (lf 4228341791) (lf 4228341791)) (node (lf 59930162520101) (lf 936845488643768328) (lf 59930162520101) (lf 59930162520101)) (node (lf 3277077) (lf 8707755023276515573828) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000343173) (lf 3359063) (lf 10000343173) (lf 10000343173)) (node (lf 11879653513) (lf 117657073221718) (lf 11879653513) (lf 11879653513)) (node (lf 1679499) (lf 74775381598216) (lf 1679499) (lf 1679499)) (node (lf 110621361578709332567638062) (lf 8781587004781436207116) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 114908697059469) (lf 85771571781660) (lf 114908697059469) (lf 114908697059469)) (node (lf 33538930286613) (lf 1026913083681701928) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698602707) (lf 2023600) (lf 14698602707) (lf 14698602707)) (node (lf 1040503) (lf 108861583835156) (lf 1040503) (lf 1040503))) (node (node (lf 14429642887) (lf 954870333855924252) (lf 14429642887) (lf 14429642887)) (node (lf 4094124059) (lf 756690504137375772) (lf 4094124059) (lf 4094124059)) (node (lf 6510256157) (lf 5682227753418909384712) (lf 6510256157) (lf 6510256157)) (node (lf 70927023743073) (lf 122058407919676) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 105014032031887) (lf 1116999922052169780) (lf 105014032031887) (lf 105014032031887)) (node (lf 1441187619047702584) (lf 1144016568389795898) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 134706081079493) (lf 891787501600555016) (lf 134706081079493) (lf 134706081079493)) (lf 3227941))) (node (node (node (lf 79187223900077411688054791) (lf 3514795) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 15906349197) (lf 1144037459110920259) (lf 15906349197) (lf 15906349197)) (node (lf 15906480269) (lf 891789700019830796) (lf 15906480269) (lf 15906480269)) (node (lf 70926084186193) (lf 8781316789903305113614) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1812111379) (lf 123158389719136) (lf 1812111379) (lf 1812111379)) (node (lf 9002857884217955877012) (lf 1135012668878323776) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098995421161226388) (lf 16577593424) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523833403) (lf 7305793440084505690132) (lf 8523833403) (lf 8523833403))) (node (node (lf 1269787) (lf 810734803673841694) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 864776897878818844) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364418591) (lf 7231763262812585050120) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195139) (lf 129756331606096) (lf 3195139) (lf 3195139))) (node (node (lf 1017911383462019235) (lf 105562444988480) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 811075) (lf 1135012667536048192) (lf 811075) (lf 811075)) (node (lf 9076870067985174806694) (lf 8190993956846249820172) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522863)))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 1106053) (lf 1106053)) (node (lf 11745435815) (lf 116557561364552) (lf 11745435815) (lf 11745435815)) (node (lf 47833655336967) (lf 1117015860944175200) (lf 47833655336967) (lf 47833655336967)) (node (lf 15906726115) (lf 114358605185036) (lf 15906726115) (lf 15906726115))) (node (node (lf 756688309476966532) (lf 3375473) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 131403384938639) (lf 139651063988336) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040845519) (lf 98415821193230) (lf 16040845519) (lf 16040845519)) (node (lf 2056371) (lf 1071953477867782158) (lf 2056371) (lf 2056371))) (node (node (lf 99516339626131) (lf 83572212432920) (lf 99516339626131) (lf 99516339626131)) (node (lf 1368215) (lf 138548129792112) (lf 1368215) (lf 1368215)) (node (lf 16711950489) (lf 1071955128611618852) (lf 16711950489) (lf 16711950489)) (node (lf 8389566525) (lf 882802294323183642) (lf 8389566525) (lf 8389566525))) (node (node (lf 33537051025429) (lf 1135014319756378152) (lf 33537051025429) (lf 33537051025429)) (node (lf 139101174472861) (lf 8486285987109820284958) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010329681) (lf 107761266884616) (lf 70925010329681) (lf 70925010329681)) (node (lf 3260685) (lf 999907980739330118) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1089541) (lf 3244363) (lf 1089541) (lf 1089541)) (node (lf 92919941079177) (lf 1026937272601968724) (lf 92919941079177) (lf 92919941079177)) (node (lf 1477224663142154248) (lf 12013600776) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16980484325) (lf 8781496932788888633356) (lf 16980484325) (lf 16980484325))) (node (node (lf 1216014783430647814) (lf 3449251) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 106114751733905) (lf 85771571232796) (lf 106114751733905) (lf 106114751733905)) (node (lf 1008921229322190992) (lf 16577151002) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16980582645) (lf 8781713106670514438158) (lf 16980582645) (lf 16980582645))) (node (node (lf 5838675991) (lf 711654512359882780) (lf 5838675991) (lf 5838675991)) (node (lf 12416622761) (lf 1008889886931681304) (lf 12416622761) (lf 12416622761)) (node (lf 16846151899) (lf 1112519962998456388) (lf 16846151899) (lf 16846151899)) (node (lf 1148555360443678942) (lf 11006902308) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 103364630364300) (lf 878307492533633076) (lf 103364630364300) (lf 103364630364300)) (node (lf 12953575599) (lf 9150449850652492824628) (lf 12953575599) (lf 12953575599)) (node (lf 13134604257418382426180) (lf 96766151098376) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3490073) (lf 8781587035567761784900) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074117765) (lf 3539287) (lf 11074117765) (lf 11074117765)) (node (lf 163834346455074) (lf 1135024766928781398) (lf 163834346455074) (lf 163834346455074)) (node (lf 1695883) (lf 9395658764) (lf 1695883) (lf 1695883)) (node (lf 140203773452495) (lf 8781713105571002810380) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 97316510998665) (lf 107213659177000) (lf 97316510998665) (lf 97316510998665)) (node (lf 93091568025198314593337364) (lf 95667175882798) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5704933445) (lf 16577429564) (lf 5704933445) (lf 5704933445)) (node (lf 2089207) (lf 130851816718356) (lf 2089207) (lf 2089207))) (node (node (lf 1261038683667218452) (lf 1026906486276390940) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 138001394393243) (lf 8264952078723155656732) (lf 138001394393243) (lf 138001394393243)) (node (lf 1567305452923551772) (lf 7231754255613330292744) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 70926889590881) (lf 108864805060676) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 122608365592719) (lf 1144021519816441908) (lf 122608365592719) (lf 122608365592719)) (node (lf 1441222253865304120) (lf 1008911876090298432) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 61029808365639) (lf 936823497874341896) (lf 61029808365639) (lf 61029808365639)) (lf 3375401))) (node (node (node (lf 13355786375) (lf 3359079) (lf 13355786375) (lf 13355786375)) (node (lf 129754989985932) (lf 125357412712548) (lf 129754989985932) (lf 129754989985932)) (node (lf 6376005711) (lf 1071933684510515212) (lf 6376005711) (lf 6376005711)) (node (lf 958563) (lf 11812323342) (lf 958563) (lf 958563))) (node (node (lf 14161191059) (lf 9664593987) (lf 14161191059) (lf 14161191059)) (node (lf 516147) (lf 9664593992) (lf 516147) (lf 516147)) (node (lf 12618104419007622332438) (lf 16577708126) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980599003) (lf 8781541973183208931348) (lf 16980599003) (lf 16980599003))) (node (node (lf 50031738740763) (lf 86870747643934) (lf 50031738740763) (lf 50031738740763)) (node (lf 11658630518499585720348) (lf 954848888547246108) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 105785658228184424395685918) (lf 81372987424776) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293443) (lf 130856782774366) (lf 3293443) (lf 3293443))) (node (node (lf 10773132748219717271556) (lf 963875882702389312) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1859779) (lf 9372081002112122585152) (lf 1859779) (lf 1859779)) (node (lf 16711983273) (lf 6051198665889813790732) (lf 16711983273) (lf 16711983273)) (lf 3506485)))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 1597573) (lf 1597573)) (node (lf 11745419399) (lf 123158389325896) (lf 11745419399) (lf 11745419399)) (node (lf 98531217821732469624815622) (lf 9372063005305799114848) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1126030764565946594) (lf 9396289548) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1171595) (lf 3539313) (lf 1171595) (lf 1171595)) (node (lf 1071953480082833550) (lf 1144050657881211000) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 53331750412361) (lf 96766955773972) (lf 53331750412361) (lf 53331750412361)) (node (lf 9224480056518695862450) (lf 882783600880680974) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 99516071190661) (lf 963853892469833752) (lf 99516071190661) (lf 99516071190661)) (node (lf 1515577) (lf 1144052853481914492) (lf 1515577) (lf 1515577)) (node (lf 136353804877976) (lf 135803646115920) (lf 136353804877976) (lf 136353804877976)) (node (lf 139105000128748) (lf 8191246166121964421146) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 4093878299) (lf 864786795295408174) (lf 4093878299) (lf 4093878299)) (node (lf 16980091037) (lf 1008893185466564638) (lf 16980091037) (lf 16980091037)) (node (lf 6913040483) (lf 129751499767816) (lf 6913040483) (lf 6913040483)) (node (lf 3211535) (lf 1062971569662165086) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630585349) (lf 3178833) (lf 4630585349) (lf 4630585349)) (node (lf 11342766217) (lf 1117009265149542484) (lf 11342766217) (lf 11342766217)) (node (lf 745539) (lf 882803942382665736) (lf 745539) (lf 745539)) (node (lf 62129856929839) (lf 8707745985290935238668) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 113810124972175) (lf 3187075) (lf 113810124972175) (lf 113810124972175)) (node (lf 483379) (lf 85771571560476) (lf 483379) (lf 483379)) (node (lf 5839167571) (lf 1071941381091909658) (lf 5839167571) (lf 5839167571)) (node (lf 16980549861) (lf 6936669407425293664276) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893331) (lf 810733704162213916) (lf 10268893331) (lf 10268893331)) (node (lf 12953526425) (lf 1143997876692451352) (lf 12953526425) (lf 12953526425)) (node (lf 1126021967331868826) (lf 1062958375723958342) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 9408965512754617893054) (lf 13960085584) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 17044242358287) (lf 954870335466537012) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819325087) (lf 9371954894725486215220) (lf 12819325087) (lf 12819325087)) (node (lf 15369789605) (lf 7305793433487435923464) (lf 15369789605) (lf 15369789605)) (node (lf 3244315) (lf 8707800060372300988486) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221798021) (lf 3277149) (lf 13221798021) (lf 13221798021)) (node (lf 12685025445) (lf 1035951068926492768) (lf 12685025445) (lf 12685025445)) (node (lf 1794187) (lf 806234502648332300) (lf 1794187) (lf 1794187)) (node (lf 1144045712696983726) (lf 6051198666989325418510) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 792713258540826760) (lf 107215269789760) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 101716973625493) (lf 1008905282241953844) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308434414017740820) (lf 16577495108) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13872528070710259515448) (lf 8707601874500905631764) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 84122774184073) (lf 107212853608476) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227824150620029082) (lf 8412553052910864777244) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826911) (lf 8707493781512778776584) (lf 1826911) (lf 1826911)) (node (lf 70926889394241) (lf 130855037943876) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 999903581552459918) (lf 102263910432826) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115624304824) (lf 1008911877164236864) (lf 106115624304824) (lf 106115624304824)) (node (lf 13208400242012120989734) (lf 8781713103371979554824) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3522857))) (node (node (node (lf 13355901063) (lf 3506535) (lf 13355901063) (lf 13355901063)) (node (lf 7449468967) (lf 1144039659006836836) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 12013649934) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 114358739402766) (lf 811059) (lf 811059))) (node (node (lf 1220629) (lf 138548129915004) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123072213014) (lf 1135023663994601556) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967038103) (lf 16577822828) (lf 14967038103) (lf 14967038103)) (node (lf 17114816699) (lf 90170288537626) (lf 17114816699) (lf 17114816699))) (node (node (lf 10404369013426501156891) (lf 1144001176099864606) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 11658900736126696718364) (lf 8265105201110486532124) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 140202833862815) (lf 8781316786604770230280) (lf 140202833862815) (lf 140202833862815)) (node (lf 3482023) (lf 15972958318) (lf 3482023) (lf 3482023))) (node (node (lf 12148056227) (lf 1026926277485690944) (lf 12148056227) (lf 12148056227)) (node (lf 11953940559313576148996) (lf 1135030259721961544) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136354878750888) (lf 7674512144379207122956) (lf 136354878750888) (lf 136354878750888)) (lf 3473719))))))
set_option maxRecDepth 524288 in
private def p35360 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a64379904b8d7e18dc38f490d813e027401080190776243419f903b856a0f8a4d0c0bb02ba180430185a30db2115c22784b1096a11840168021153a1d4450589a10a1a0cfc21282b507c60c441db86630bdd268604f809d00420064486c097056a037a0aec457089e12c42cd84b5093a028404f809d0052008400c86d50dd21b9428b85110a16025c06f815d055e40ec48689a10256049c16281b7073a412c826875d0e86284a826ca0f0ea22a82825c0a1013e00a401083c50e7a077c147815106392686050809d036626944d0490d92261d743a8892f121a24ca81dc9f30eba1d44521890d148d2696050809d0efd26864a3875d0ea225944b4890d8de60f1439d415d813a027c00c8021012e037c0508e09036640ec0ae89a1121a269449e8087207f041c6bb503b86520cbc15a89129c13028404e8029003204ac0938399036d057622b8021005a109400c844f0812028404e81b302ba245c50b894b0eff041c3b8cebd0bbf06746fa415d8422057448d8a33010e40ea0aec21108c2115c3b8815d046608b404381f1123e0bb448781f50216248c2f88661124a190c21bc4151ded057610880a1013a1f5c3ec87850efa21dc425815d010e247c25f8437124a17c449186af07f6137c21cc1a30332382221bc6d30c8610542ef415d8fba1e0441887db0efe1ed421b843907f60574491891f0be21054492415d820e05723b8c90712a2021c3698137097e08cc3eb87dd0f0a1e04427883109ee10e420a83fb12b617c44ab40bb88ae113c050809d01761dc42588a25131a2a344d585170a22142c10889271476293c1978087026e08cc3ed877f0f6a056407f8107036625723b8c7710176118422b844f013e02740168021003226ac81f898d151a198437486e50be228942058a7520960ae482680e1012e2a0c28a82ed147627241fd81f51e55413604f809d0056006412f820f058a0bac54180e0a0970ad447a50498f021eda81fd03f1519411e07088fa83c7160c0f15045858e1b5c37f869ea0870c2c34f5041858a0ba281fd03f013a027c04280e111e90bb616282eca07f008400c903f0a2e410281fc0a1013a29848218515147640fc54181b30a9e257281fca610b3240fa821c0210032410604b903d11e940fe04f8dd5050a35c281ec09f013a038281dc1371b8b08cc3ed877f0f6a056a6dfc457089e008400c8095012e1e7428b84b09b0f1bcc38f4d6f810e232a526ca4d07f628ca541c02100321f8e0b38096817702ec3b847af810e23823cec09f013a03923b8c457089e027c04e802100322a343b88097012a145c25880e48ee3027c04e80df11e91db643b88c50f6102ee3d78457089e027c04e898d151a02ec0428a25010e249c47a85170962038205dc0bb1449105e43b88c50fad02ee36a898d052618ec2308457017617c432e8a830da2084c47a82af140e0ca411987d70fb61e143bf88770f6a177c20a8a4f0a16143c53089270ebe2a440ad86f3026a1cec2c1897681771b94374828f0526008400c85fd0cb2179c2f08a950176025c04a8517055e2984209c753140d02ee54a827b017629843a9903c817729d42278019005a102c36a846108be027c01480210a2e14442858a3b149e134c1fd8dbf187e35bc20b8413063a1a7c0a881bd01761e743cf876d0ee2220c3f18d870e0e18e43828dc50696183412c4d878142361c54886f913be0d3c6dc871b1b8a370e306862c8f5f117c22b844f013e00b40108019144a40ec36c822105460edc1e283c3131a2a345038a9512ee17c43d7840b14ea298428b85110a16025c4938a3b149e163c04383fb0ade370a81eca07055e23d281dc09f053e26345468a8304261b5436888f5055e281c19487af14c2145c288850b124e28ec5278087026e105425f823309ee1f5c81cc8c5109d1ebe3af875315222a541e282a18de61ce214fc29f06220a820f5c1eb04491ca644987ae85cf0b1417347258e521a143924361858e1be41b05037858e0d6a409c6c10e4d0f961d383d505fe3fec40943e187ca0c0c1f0503597ca306c3b18c1e984b2fb46128747184d40ce1dd873a823b0474818c09d00aa02c2817c4fd084940b64438821915e20827e9c0591fa51fb614582ff0fda40ae45b87fc884f0fcc2135029828204fc2c3845f0069409e04f80c4a04b0d0c7ec5023917e1f823bac0a70f2a1dd441083fea0430cd41ef501f8ab240763cb901b9126217a80cc3e90b6a0ffa80bc3e90b6a012c1ff5015843a086c33047e78d7e1a7a3bcc7790fcd404e30a8462a023012c1f483ff03fa403e41287d390d61f4a806c48d091e0a8a805c8c10fc5402605b8fe39fc61f8a803c48f0969401629c84629fbf010c7ef80a6a007009400e9001849e02527ffc5470c5d214627a868110a23ff646188a2905322fc4144ffb918a1fe27fcc24101293fde3f088bf0f213fd603580b69fe7092404a4ff188ce3fbe24684b49fb70f1c3798fda9fdb10f412b4feb8f223fa645f879c9fcf22fc3dd4fe58f7a3f8e460879e9fc3222c43587989fbf07e43ca87cf915e1f3a25dc48f018912e625c844709753f7625f84f49fb71b5c2bf873a9fb31b6410c831c9faf0f0437f835e9fab126c0644fd388da102a1d4c3a907a93f4636b86591f9f08842f74fcd815a06ea7e5c24d047a0c721e8c32106ce0f427e4c59f0bb5) (ReplayFast.packedGroup 6 0x26c604f809d004200643b188f5012e03824b9c6f30dae40cc39d83a307820f1c1e28877135625cc4898763124d26ae4c28763131925ce09a8333209625ca4cfc947073a26d24b9c6cd13561d8c4ec899f12e627fa4d5c6cd13be26ac53a8973857e084435289b090ef25c43b189768ff3028404f8e5d1da6070c75e467d8d9a084c37088b10f0a1fe4427887705fe176c33e84f513b60ebc4b949d1918a22c20f1c1e30176250e4a187590eaa281a4a1ca910ec6283a44ec3310d9a415a3edc89d0fb524be521875514750d8e05082c70dfe0d8a0f1c0bb125e006401481e3071a0e4c09280bb128625ec4b2c9650eaa25724a1c9d10eaa272249ec3330d9a0af4354897b127a250c49b8211075a04d44d8c2ff0ff21e1445886e0932b04944c4c983127225ee082877083c702ec49781e3132a1d544c6492f925e1d5449341e381760eec4d8902103c51a8e09b813512e5078e4c482110d4604dc09a897b0eaa293c0f189769363027c153829b060a0f724c4c9ab0eaa26c2351c33113121b34050809d13ce0afc1d682ff0ff21e143f888b1036e3c4c54889c912ba1a8c1b7810505ad3c4e19886cd0eaa274435486e094ab02ec52a8a6920ba1bcc83283950e4a1c8c361905920a5295605d87610e96263454a80bb1e2629a24bdc137026a29540f1897a9e27418c05d87610142027401580190de60e544c4872520be1c8c0dc89df0c6e1b0c4ae820f14ea27241b681f51e2541964fd876314c1205e40b88b5916e22d2831d051017541861e384f90b0d29a65348a610eae2a42534c7550ec229a24f3c9e70eaa277a789c0a1013a3c4c0ce8e20a0bf00a400c86f30e461b04361812aa0bb29843a48a6ca0b71d843a58a9485df0b14177503f8d5240fa4c4c0a1058e262282cc2b511d9415e11986e120ab1f6c44e88b8a0a70274015801904e218dc10750518ec2411e3b28a06a07f0b5c81ec7f31e4b1df445986e09d8b1b8416a8ebf919622ca704c3c703b1077e1dc81d883b7076c18981de9b8b068c525c1991c091dc6050809d0ee1287639184eb0255078e1e381e2934f067475f49918d861c8a40cc6f30e451e0e3c1881893170eec1f14989876a0d6a0f1c0a1013e05340f1498181fe055a4bfc85310fb227443e48ff91fe055a3d9c8c30f6522863c288a10d0125d681c87b091ff1ecc465c8c30fe5226e37f873a8f3b1e143fc82fe8eff231443b45df82ae0bfc7fd87b082bb027c04e859b01c102ee05d815d1322177c3ce877f11a91ebe44e889a8f3b1b5428b850f13161d9c3ad8985132a0eec37987af0e751dfe3bf809f013a23fa3bfc457089e028404e84b10a2e144448589891c1206cc3bf89388bbf118422b80a1013e02744cc874f0ea2262c4c285170a22242c52f898911aa037c1578663130238240d986451272041c117c5df1d89057605d815d045e1e7454e8751141623ec04f809d056a03923cec09f013a1e7446e88cb12fe1d444ba89fa92ff027c04e8a6d12eb145c47fca5f01c123763b3874f1425232e46e875112051e7646585170a1e1e74481874f11d91e7622f84570b0a028404f809d0f3a40f41578a8302c6076c0d988ff0e9e25fc5178a590946159c7b648ff88c2115c331845f0b0a028404e895312ea269c5368a4b0c8a15bc729819d1e49232e04f809d14be0384050809d1196240c3a7874311da23fc28888e1010e287454cc397036d287647288cb005200644678127207d24361978dc4845f287452f822f121a057405d8a99208e027c04e80e111d9411e1dd86e914be1d6c04f809d07be03841ca88fe9533297c36b8a650a4224ac29186010c0628a43ad86c50992168c251808715323114814c6f30d3d297e0108019012d287648683bb0042006419f8a1d2076025250ec15d121a40f411783bb0dae02ec47d850f0f5e1cec37988ed0eb623fa4d6ca4b14be105450e47af88be115c050809f005a00ac01080190b0e40a40ec422f921a0eec0ae8457013e027401680210f5e0cfc28b85130a1a1804301842514a628fc2d18fd1135a084482386d30dae028404f80851506058c0ec8979027a08bc3eb8785109e3f742af873b0e7a1a5c827c5e9063908be119822f064607c44e68dbf8d8e0bb23d7c0210032025c486815d013e027407088fb077600a400c86e90a220f7c6df81270f5e027404f80e111951ebe04e809f01c21ebc04e809f01c2239481f88ce9b7f028404e802900320e3c09581b29adf1b5c1e2873b0e7a1a5c147831c921b1b5c0ae80bb121a0f146b789a1209e1bcc39d8dbf08be115c050809f0042006404b81630a1e07642c34dbf813e02740709051013a027c07088dc9adf24340ae80bb013e027401080191ade36fc3728517012e038446e875d013a027c070904d11fd36fe1e286d70176282c3ae8a990de61ce432c86009adf027c04e80e51add24360ae80bb121a0ae48298d6f91f6115c227802d0042006428b85110a1636fc204842511c235bc6d78dad085a36aa829c8dd20a31d9c476490d8176027c04e8021003203840728097121a2684372904d209f413c3b3875b141d413e4fd875d14d14136379871f04ce1c8a4d0ca0b0ece2992486c0bb089e00b400c85170a2618043018a0b0812168c3ae8a990de61afc31b872104be174a0aec0bb08ae113c25a815d0c0626844868a0b0eba)) (q (ReplayFast.packedGroup 6 0x29b240cc6b70daa17d4379892109a613e432cc73b11c20f761e2866081c70274158827107ba0eec071441381760d8c19e8659082629943a788fb1539104e05d8363067a104a32cc0bb06c60cf454684138cb20eec15883dc86c70d8c530904715190d8e4d083630ec227ea1b1c7630eca29820adc0a1013a06dc0ad436182ba27ec1b18a6c82bb23742098a9481c7027c04e82490486038c47689030e9e23d20adc6c101420d840ad881902b923ee1dd83dd056e23ea490c6d70bea17dc2d4869f06160c3439c866111d30a9414d43638ea229820aec0bb08be115c016802106c6057428a8507084a16142fa893711d227744e18953124226b41b681051dd524de22b8021005a10944f589d512d22964517893315120db408284151dd523a63a78927149e27244ae89df020a15941b68eec91cb1714205436380520064092851502bb299454e874f1519056e36087230de6196205dc0bb02b641440ae415b817605743a5876106c6056c19f88e51529236636686a71fba1b844e8884e82bb0d8c0ae815b0176236482e833f11cb0eec1ca83de91b302ec0ae906491ab08b4468c2ff1ff61f5a3b8c1c905fe40ac3e3467993aa042c5234659a0b641721b1c0bb02ba29a20efc6590ee105760ad80bb014202740ef815d03650bd61e0836282bb028404f815d03b6143428980ff02360bd435386a913790bd633c86cd11a2260c79282bd0142027417a48d18cf2115c010802d084a1b3443b896f137a26e44e0813d097e1b8445888b30f0a1df4427884b1fba13dc26f856f085e10541fd89d5138e27142d18fd1133a084444e4877857a1b34050809d0dc222cc3be82f58fe60b5c1b281b682bb143428986cd014202740db81b306ca03fc08d816702ba19e417a89bd057a40fa17ac6790d9a1a9c43b86e111621e1442782f509e6270243bc6a70cf21e06366903c8cf30cc4193898289e70af416b42f58abe1b347ee82f505f61a9c36686e111661df43f982d711b1077e0ad851303be2534286895101761a9c49c83310d9a252c37088b10f0a213c3c0896483bf19e40ad850d0a2602ec04f809d005200640ef89370ee2059c09686c310ee13cc2ce88d111aa037c4d58331209a04f4366895b0d4e1b844588785109e3f742b78a130ec62a52470c6d70de61cda46ac44f08ae12d2468c9f70ec6293a279c55f0b36057447488d511c213cc472487782b602ec289850d0ee2059c43b859b02ba250c468857f12b624fc4fb874d14b1256e523874d13e5250e4b689850afe1d344cc493f8abe23442bf84f3145e1d344f744f3866212fc35386cd0dc222c445987850efa213c42584f309be10bc2168d9a90ef028404f81db10ed24de33c877103be00a400c815b0a2604b4162833f0d860e4417483e1125f098c39241df8cf2056c28980bb005200643b8812d125e02ec4a180bb0ee224dc0ef8553154124de0ad816907761ede1c683de8cf319e432c89388cf3056c286851301761b3419886790cb225344a589510d4e1b844588785109e1e0625f86cd0f0210544ad86d90f6e24dc09e8fdd0abe15bc4b486f32066251c3b1895c8f6f028404f81db028215fc0ec896907721d344a347818142027c27b84f3027a157c0ed89368d473854709842d1c2d19e605d89650cb3028404e8dc483c70664782415b8176078c0ad865915421d5454a46598176056c0efc7490e822a420adc1e30176056c4998749124d056e0ad81e3017624fc043891a82b702ec199865914aa00a400c867912e6056c07f8125024e05641c883350a0a0f7c1dc86a282b7196405d83330cf225cc050809f12ee056c0ac8131026a1dc40ef893682b7196405d83330cf225cc0f180a1013e1e041dc81d90262056a3c0c3330f0225a43a4895c8f0304144b7813502b519e605d83330d9a1edc3c088bb0cf21a9c37046798cb219e44b980290032049c4a6897712f626f24bbc2c507220cd436182ea8cf31edc3c088bb01760ccc32c81e314aa1b7436686c10cf21d2437086a90c0627541628391066a0ba42e387248cf32a54282867892e7028404e8a988cf31edc3c088bb0f621e1442783330d9a028404f8a4f0dc204dc33c84f50abe15bc0ed8976927f078c05d89990e92263248dca2f0e922892483c0a1013a041c48381b9128d241e0838109133d19660f18a550176196407f890b120e1d8c3a68a94920f284c48989071309242e050809d00520064093812b073a06da483c3330d9a028404f850513de27dc043813702b21ec43db87850f02213c45d86e10cf213d42af856f03b625c232cc93d013a02840d9874d123625a20f1c0bb14aa078c050809d12e6166c4d88659121626141dd890720be0f7c0db83351311241e485802900320e5c1c889948cb302ec52a81e312e6166c2bf855f0af626c432c893d120e417a49ec0a1013a06cc4a3891b9b8a1dc2483c907073626d2483c02900320b341cf81248cb31bcc48386a30cb1241e37983bb014202741ca905f07be06dc3918335120e1b0448787710216246a32cc6590d8219f61ca87228cb31bcc36b83bb0e7218ec1b18331005200644d283970722049c49f893d057a1aa44bd86590cfa256a4d2c3bb0de61b34050809d20be0f7c0db8723066a1a8437088b10f0a213c49f897b129a3f744a8493d813a02840d98391127a24fe4de89a5127d) (ReplayFast.packedGroup 6 0x245e2f38426922716647b043cf808a0f3a487c25102ca025a485c2131f91226e435888a8b1b017c20645898b1a114c2c4473b8dae0f0444d435b8dae1cea174c2c7070e0bac174835b00b607fc07a8034920f014c2064903858a046c19c82ea8fe70b1c3f948ff83ca3f7a474c19d1c1d23962f4822490ef1e6c3068811107b20f4222487188ae210240fc045102b029c402c4a70ff31e6c40888488fe70efc1ad478d814e1e540468785915e1e323bec79f0dc7230444246a18a1a163a33ec3bb06820f8a1a9c2bf02e20d4a33cc2bf06a51966183830303b116de29881c302f912f618983e288c30d8c053445f8f3e115e460881e889f05f421bcfe70f210f3e05283fd06c71e6c408882686c3067405242f587d61204035841d016a0b5e41688af0f410a7e43288bf107d08be240806b0152077e7f580b482b7059c04940e3918a201205dc6cd0dc500b60ce8d828057038c05d80a1013a00ac0168a0702b6144436085130a0a2a344938a4f06661d3409b8a950de61c8c1b281df073a272435481b301fe1e120efc95d03be1b0437987230a2600a6014801906c1056e050809d02b606cc0ad802b0176038c0168a0701fe28ec050809d036e242c1ce851713922a3419086b310ed056e01580bb01c600b45038029003225740ef8127025a145c3618a8d0e9a2a5437984bc805b25cc4ae802d045e0cf4014801907be077c185812d0d86056a117c97312ba00a400c8391025a077a016c97312ba00a400c851305ea00b428986c112e6113c01480190e461c9434a869702b6049447284ee8057038c05d8029003200ac4b9822f0a221b04289829f05ae1c8c39286950d2e056c092836282b70cf40ad43638d82113c016801909de18dc20542d792e60b5c014801905eb0e4409281de853f1bcc33e422f817600ac19e89730052006411783bb07be0f8c1c882b7025a077c467422f805625cc05d8029003208bc2fb829f025a25cc0ef82d792c21d244b4429f8d7e0cf41628391040e0ba2117c0bb00560cf40718973089e00b40148019081e08bc3a48969148e29fc48d83fb053e04b416286c307220ba412183e0853f25dc33c8ecc845f25cc230845f08ae027c0148019045e06f417a865d06c60a7c0938977079e142c2c785b7086e28dc5238a1705ae28ca2dbc45708c219744b98957129625a416b8950886f1fe4083810b121d0bd6016844f0032103c2fa8a3f14f228a41fd83cf153a06f422f84570a1a294c2c7856f1eb508be050809f045e17d44bc83b903b205041e7422f805a113c00c840f12e6118422b809f0052197414f8363024e25dc21b89b3126627545238a7f1512190c08482f5045d10de4b9802900320d8c093897708ae00842db822f084e17e4285865905ae27145398a371246042421b465980520064093802d089e103c48f8951146629340838ef28b6f191432089a886c7145c2fc422f92e600a400c812712ee00a400c8127014202744dc8a171296245c084822e85af115c016802109e210ac2278019081e25cc01485f90a2e049c4bb8363082a190416b43639352271c51c89250c8a042417ac3fb1de50a7e155829e85af028404e8e491f623c8477b83fb032a2532015c2d701c602ec2308457089e00b40108019005625c47ed8a130e92282c2fa85110a1617dc4f784250812280c32e89f313ee27fc20a864107f63ec2015c2d701c602ec230845f08ae113c04f802d005600a40108019037a0bd450585f50a22142c2fb89ef084a102450189f313ee0d8c4ff84151426163c1fd856f1f590bd616b80e301761d2450986f305ea144c36087230052006449e85b706c30e6c09242f58de627cc1b089f7027a0bd42af88d9064e26d436184bd87361c8a209c5bb0d3d0bd64f9836113ee12fc016802908be134c35386cd0142027417a84130be61b0c4ff89ef136a0fec19386e111661df442584df01fe042c0d9894686c31a9c37986d70d9a14342bd89ef12261cec47082f506660c4c2f385f30dc2140c4ff88b3097a0fec3be884b09be03fc48342d781c602ec3b182d706c10f3e050809d12160f3a2dbc0a1013a21c216bc6f320960b5a1e7c1df11d10bd637986d708c2115c32c42d788c2117c22b809f005a00ac01483630bea0bd44f183a5057e16dc35086c10d8627341b38321147e0b5c3f9877d102a0f3a474c1b312c10b5e19080a1013a0b5c085896110e30e7c0db45b794f21bcc2db85130a0a24ac3918a53065604dc1b2839b073e27344b086b1109f04143c2c8ff09e516de379802900321c8c1cd839f025a077c4b044138de61b5c39d88e10616178434f43638de617e435b85110a16134c49043618ea21d8c07180bb08c2115c227802d0042006454e85f50a2e144428585f7081628bc213865d151224cc5238a5914fe1b442cf86af097e105409b83fb09ee3ec442786690f0a21c42db40e381c60d8422b80bb01c60d8c36a86b70bea00b4230802b0bee16a404f84130cc20f1410b88e881c70e5407148fb88ae113c25848dd857a1aa446e48f589fa161a46ec6cd064e3b1240cc25306220f8a209c6f30e72410c379845f08ae2384830873881c702ec071815d858a0cdc361815b84060ba2071c0bb08c2117c22b844f013e00b4015802902b6104c1a284b11032237453080e302b9237622b844f0962038c0ae89fb0ea2))) (q (q (ReplayFast.packedGroup 6 0x156a821c7bb1ded40fe0f28256a07b1a642e950338bce108a817c81d0a5a1fea802c497200940ae03b8034a04b1424212502189fa108a3bdc60d03ca1dec41e4ffd8c1a1ffa534ca6907fd3fee2938ff59fae095a7eec62b205a3bda7ebc7e910793f56236805901612a360f68a8c9fa721cc43c4fcf850a095a7e4c79101513ec627884209f5b149c41e4fa989ca1a7a792c1a3008202aa790c5e90cc13c4e22185589def13742004eed9fce14b4776817c9de7149c3fd4eed80221fea048c05101213b162ea872b0c95024612080909b8b0d2c12d4ba581ea062a5d1c03901492a862d585fc953b3f2c15c4a998c1a1fea49ec49312792a5603180b495230a540634a8d8b7e17842d44a8980c629fe14280b6947f018c05b4a39892a01f40644a2981ea049a509c8e506392706124809692f3162c4b9c6ff07820d7248bc1c30b6e002405a490f80fa206a485c23b04960c72464c49500fa030a462c0630f223fa405b48c3816e23060058256917f00e451c4775808a1dd2227c041089d22de23a8a28915f11d450948ad87d228fa455c04f121d22a624b8978914f1b4448548a5892240ba451c6d11f91177636885dc8bb71b442ed43fd87d20ff2200c3e908010ffe1f483fe89eb1b4c27a488f8da63f7236fc6cd0dbd1b8636686e089ef1b4c27b472f8d9e1cba210c3eb084110661f58418883f0fac20f441d87d6107216ac2bd05a90b6615e82d888370fac20d43d1874a0f42437c2c712e520d624c89c09037124c48b4809903620223f7c81b0fdd1f7e40d87de8f73206c3dc4811916e20d23d4c8b70f511dee408877a8fd320443f447d590221f523e2c8110f891e9e40887a68fff23043ff4015918200523e6c8c10f9901be437806e90ab21bc42a484d90de2132418c86f106121ce46188a28edf230c3b7486b918621ca403c8c3100d1fae46287ea90cb21ac464480f90d6203a35ac8af0d691dce4578772905b22bc41647fb917e1fea3b5c8bf0ed520ee45f888e907322fc43246b5915a1ad2340c8ab0d0120de4548680906b22943404833914e1a02222c8390889200641b84448fff20d422247fd907611123fdc83308890bfe40082fe8f571ffc17f47a98ffa0bfa3c3c7fb05fd03c63d580f08edf1ea4078406f8f0e01ba00ac76f00291dee3bd80148eef1ddc00a47738ee600523b5c76b002929e62408ff4920f0fc448342a18dae0a822c6c3f10b1929d636b9032831b02840c64189814206220c7c0a1031d0646050819088570fcc215442387e6108a060c09f018129ce04f8fd48193027c06447378dae1cda39fc6d70e7d1ce636b8738831702840c544d387ea134a204c3f108111cf636b873c81fb0b2c07e42eb858a0baa536c6d91f9d17be36c85ee88530fcc214442587e610922d4c3f70b51101e1f88406881f0fc4207440d87e21032205c3f1081507be16481ee818f027c06340c3813e030a25dc09f097502c604e80b08a071b6c28140c589360312449c3f11fa521a64498868889f0654077844f015529a622b878a94cb124c2314a618f261e7a52cc49111e92956146831c912b21ac44a4a538b7a172434f4a4f8e5a193a526c49b148f0a54330479391821e4a521c06b07d61e2c3cf882b0116023405a80b7083604dc1d98211147128fe02285b50ee91e4e3c980a6947701cc03a831c947324dc04588d5865e235251bc5ab0c61105e20b822c946740b43154a25885a011451284a8945300e4514478f90221e3a514ca13144b210450bc9d10149284e21884a88137093c04cc099002e026a507c7190ab1282e0348936940f0bfc3408ffd0ff5031604f807b052e0312501c6bf0e4d132e265853e93ff072c18e49fb801e06024fbc9210c5d27ce128831c93df385c0cd8f0893d71de43e1480385fe206c40147bd91821ef24f3c19f1e11278e2918603204a17e24efc6030c02168c2f747218d6e1c824eec3f108ca10224e0c09f0a7207444e049db9c2227660ce8f0293ab1e2c4e8c8c10f2527362cd84b093930fc402f840a938f1c3c7d449538142254a4e2c2c71fad217e42f88931045270e388894c9383062c01180c2933b1bf41ad47e1933a1f824dec071009e02421afc2c7077e0d7a4dcc1a7033e38124aec43d08761c644ae49b58b9a083a4d9c7190c5921ee45b887a9363132434f495d92ba18b2451c8a30d0126b60c0800f04b526ae02a81a901ea04b23e4c86f0f9126a62ab89a590b62102442c885118221024d0c1110f5b22bc3d6499f81de06023ddc7bb133b22fc40e4999842e0a721aec2c706b9265603880cb204d2636038804d019602524c4c463130b187430d869e90970fc4029840a8f671ecc42549838062118a4bdc153024d25e639a858a92e71be41ae497187ee1a7a4b7cba506ce2e8a4b6c5950ab125a616f812a92cb408c441480d912620323cdc8110f35216e460885a92c30d3c573495d9112406c2ac495b813a01c406580c292af0fc423680590b9a102a4a6c0391299254e07a85390315254601c80a6929b10f4493494b8db61b5c2c749478896111c4a1c6db0dae161249fc44d088e24f62f38660927316647b54937807202323e0c8930f8124ce029809692570a6c33349279236029a492c4e9024d248e38c81a70c5a3f8405449219136218248fc2cb059200d248dcfe10c59222e435888b0c59) (ReplayFast.packedGroup 6 0x1f1443151bd87fa46ee42f85569217073c0e5890aa3731fe425551b78072018c51f80b5126e022c1d98135042222fa8dac2db0249182e306825a8c1301a420d41c1807e0fa42968841107e210c22b87ff1fd21e141fe86090c1602d4045808d09b6135c43981bf03820cbc1088786a36721c41fe51b1833a46be02280a4a08f0fa402284dd034602943c887950f2e1fec410901b208e10028d6c49b204d46ae24d8994a353084c118489d810e22728d3c6f3234b15ec53a51a38a72063210dc035123e086c18e46f78dea1bdc23151a18a4e1ff28cfc42d094d46761f484330ee9466e35486e0a3331bbc33c5197871e0f7a8cac07d092a409a8c9c077084a1434049519188ca212a8c7c39d1205463609a810902ad0d7e0c2835ea31711ec2548849016d4626379835aa28f119c258496d8a4e25b280cc1c30a62451c05a44178f2a27444109019082e0ffa8c3c043014d46162c984a4a307114c3335181a2ba22ba8bfc5990cda12927f5cfeb224145f6142879f14f145ee0f3821504ad21ae0f281e983d2079c435441780d21e2c415808b011a10741978416a2f3185431c51778f0a25ea7e9cfd3114d44ce03485272265447688e8ba490d708b443585b8a2eb15041fe486b90d61f627d4c4ed1f5145ce29c917183522e928b7d15f094d45b63378f54a0a341443c44dc5a016274430687ff014e14940028dc5031d05ce80589d10c1a1ffc05480a702e6001412d516b888a406c2aa51698daa17ea842c1e52109459e3b98794a1f7126487d516584f6031a8b1d051107d21263d38848a2c303bc296877a8fab1f54446515f8f1e21223b7c0150ede1e1a0fcc1e503f145764168842a2b700e43158fe1014d45663fc80a6a2af14b43ff507381de41ca4c4c3f31311455602587e12031454e7f49136a2a3008c04b514f8a7207828a6c4e30d3d452e30a8662a29320744bd51478f4e20f222fc03f090210bc54a845f07fd254e0e88952817f114c05f8ba4a2631b1c8985075a0ea06028a2c5ab1125449e306883d0f8a1fa4893500fa01e07e28a1c3ad0fd9450623f90a483ab07540615127a24e05f289fc5370a6a170289ec05508da419289dc53708c544e602585b5080144de0358481016944d6280842492f700fc1fe897b011544ce2958529007e10bc20d808b026e44ca4bdc4d512f544ce1fe83ff0836107426d859f10a144c6105904092b7256c1e18994a25f2a6442c498989262622896c60d04ad432e0c790cb031544ae03b86fea25301dc40d5127801e095a892cfe92241448e19386dea2430a1453c48a580fa1bfe1f988a487831bfc1e08738a23f09ec1e582b8a23b0efc0c7511b88ae42260249088a23314f429d85c0a22f11b41f8809d019a43ee0e885390186031c2318023052243ec0c845c18b82173c34f4a91819a2a4288acfcf1fc629e2889c21d0b9a07ba886c34b031d169610e85a503dd242e03880d114aa242c8865111837a2e92887c31d221b05944de49f3847e27ca885c16b02c60c72884c4830ff529560618a55204d441e19c82eaa20b0ef41ae510387f62802048c16700e20344048510183aa075c18e4a558786295287fc05100e203447fc50fd81ea063a87dc70106b943e6204840b0b7a41ba87bc2cd03f908061008034901317342c6468190121a0287ac30303b925a60b48968a1e7183c12b50f180f201ec18e49ff839e27fa20bc213082e229a877c6bd0dd24102876c09321ce025a875c9730b1d43a602e846b20c9439e12780e4a1cb059451d50e3804a083a870c1e503f9437e3ce87d7046543764c29004a1b705a40b0831ca1b3016c82050c187e643023f1c04f0fc5435e0288093012e090407250d581020c72869c4f909a5434605a8feb0149433e30386430c55433630a900581424012865c3bf10dd4326031808aa16b42d405250c7808a029a862c5950aa9430e2f385fca183185453250bf86c63bda85ec7290f2d42ee2f58428a12f0fa484b444f8386113a845c46b211542e609286c9024d42de05390b586c60ffa859c6190c2e1a7a858c125024e1b2482050af81de06542db50ad883a09ec2ea8660a1571c1c2aa4fcf8c1e07947e750a98ffe219a853c3f108d6118a852c60f0ffd249602e892485af11ac16b50a384f6428630a893ca12712148494a7f81ee134a2e8c48714fd0b5e2e889c8825f107416b8a78825304bc00d8128a13f25444ea8936a13b14ec34f509b877a21ba84cc60f0ff5425684a80a4a12f068c26e83cea12b1e543c2808aa127070c05a509192a2423e3c88fe91511423624d895aa0bb014c82e48c38f321e443bc8fe91185422e2e2884aa11313741fe50878f3e274405450858ed641f2841c5c5112542063838638a0ff408c83ec791015541ee8378406a0f30f0437f873e8827170c2094fed9fda28fa544c48715111eae43e87aaa0ef1f3c3ca80aaa0eb1f0422250738a6220f43e2817ca0e3186430b906f89c2139c34f506d8a5a0602835c82720d31e6c052506780a641962748408942f285c41550638d821c8a821d04320b541862da81e50c5e259412b4fdd80923f7282fc4cd01f9417603b80928eef226c3bb505b81de06640be50598b6a03bc1f4860d03ca111441e88010f821f54410817d03fa042c2005057863a414e0a3814b006941467f480b4a0971b1427750478c4a)) (q (ReplayFast.packedGroup 6 0x11416182bd1e4a13744d050bf808a42fc79253298b3212aa993c2c1057a010c0fe49a1834626843ca43cf87d20f3a832c05d20c94c9626e9138a64701a4900532188ea10c4922531f8a4e476a98ec8630f363c927fcc0dd1ff14c6e2ea8fb10b0d4c668858096a62f014c8004a2989aa28a298ac6230ff54c4e2448424a62306d47ea530f8922118a986c42d202d48d606c9234a6171f3c3f25309894e4c1e7fe8840a5eb11dc97a530589fa40ca4b8c3f512e14c0e2cd851aa60312342584b2982162ca297fc1a901ea25ea97ec0cd23594bee0d48952a5f3492c4575021891212d2762c49109fa40847628588a5ef11e433584a8a5eb164c25352f38b9a493a978c50508494bbe2828422a5db0fac293847d0ff54bae2d58406a5d3125c92352e788d64b8a972c5270ab54b8e2e2840a908b155c23b901b10894b8626a92df88d6171420352dd8dee1c8a96dc0530811403e80783fea5b342240ab51c5885e471296bc18d032203d40dd52d5890a02d2969c52722114b462328feea13701c406891ac8ccb0e2c84d465f8cca115432f42d585aa3afc8915075869e183c83a524d8b26477c42c924ca59f03d40c4465b89fe161a32ac6550cb6118a279c6b109e54b36050809d13b726e44ed52378ace48da090c6c90242441a951c11b25454b2e10a864311454b2635283310dbd481e1999206a58f0cb405d52c58f32029a961c51502494b0609b8156a57f038c3f852bd810e08ca95dc21104591ab635684f285ab1aa416a52b9866a1b0c82047778c1a07943bb862aa56f1bb433c52b5878a1cf2959c39b0e494ac61de8662a55f1adc82641df83be2e8a8b0c04722c127ee8118fe704b2095422189fa86c701140538363227149a61e291888e5f14b4934843701511bbe377872ea55b0ee41ef4fed8f223fa43cc87791fd94aae19d82eaa15b120485652a983360d3c055837d101a1e5a953c27b05714a968478ba2a0c3183c1429060a547028404e81b8801b003405b52a190422002476c8ef11da00d20adc04f02b521b63d3886ca53f0e4c1f0529d8b22162a94dc5eb03d54a660d49030a52f20fc92f4abd890a2af28b2c52d069e06040079164a52b0d0c129527780d210c493b5293892a01f44648425037a13c42b95277a4ee22ba948c33905cd498603e884724c22254221864aa51f1244810528d80ee0252892d125107d4a2e24a8a54a5130a540669194934b26942ac5287852a4652942c16701314a0e35e8902a35b0a548d6528188fe491293fc48900ee109a93ecfcf1fee3c9293dc2d115c149e623d8063095249de8af808ca4eb01c425d527389e2192c2ea8422a4e31e7c4e88f24888310fc008844103020d3c3e1926f8ef2096a0c0c34f033e0602936c33705cd49ae0d58952a4d306740be5267a03a02a2932c4990185498e8dc8f24a4c31254423883f112a20e42ba8571037a13c4064842b04f61754328525f8b2611dc255525d864e0b6292dc7190c0e246a92cc479211221c48bf5257857e0ebc4015255872a1c92929c4790cd612aa4c1c0a10a7a0d5c4c152478902491a928c4670969493e23289c8a15b01ac7f48829215a02da222c60d069e11143fe87c10ef20604007860aa47f166c9085193809a03642449193247d49362938a0ea2cb3f9c811817f04aa06f48b2524b910a18aa8e4c03f08660ff24cac99512b64722924c04507f9491e4148fe900d6471405a84f123b945ee8bd88a2a48b01a420e524387fa217c2aa5241904a226c314523f88d20364259523d8ab248ee8348862a47303ec26951d9a3b202aa8a1d14304b548de09e888ea46b11a490b52278072489a85dc0812175435603f90d4a1b304a407a86bd06764364093523388da1022918c041014a1fe48f7522f878e0642916c9170f2148ae396864a93c7148c28c814513c6180c181808f02d948a6219806308f61e443ca8fe90f0a02dc05a808d240204d41d98211065e177a913c06308f645be8b7808aa44b01a4217808aa0ab08b482a86e0a44713f428c52218772486a422c845094d201640280a494cb0fcc532521f80fa12542125033892640ca90ecb6316ca0fec5b5521b867e0f7a90cc1f506fd260e4c1818ea42f013405852158866129a909c01721c5484624584b2a41f0ad41f0520d80b604ac017820ea41712048e2520988f6129a55ec1c315292ae655b8ab907f62af2903c6a70dbd48162bf9203878e1cf2828c06320a202328fbc0ef008247dc0c051f580fa109a0a1c12123e904fe0a1813f00694806219803f011547fe23d80b6922f3f9c7f48485122d47f64e88841095147ee02290b4a3f3052401a51f78f821e5c05551f58d920bb25c4c21107c92d7e23d80b896b32e245ac836f16bd47ce23d84a8a2471aa489151f1808a11841fe51ef88ea12a28f6c45d08a647ae36c86d70cb947a6031808ca3cf01fc21351e580b604923bac3e90ee916de7f285b6a3c728ec04b51e18f22029a8efc60708f21fea0efc06303bd15de0de84f10aed47760de8586a3b7068c79291d9a03a155a88dd11b1081475e29384770ffd47562838424a3a701ac20e51d187860a728e7c469019e02c28e6c4690969472e37c835ea393024c04a8217221543ee0e890fb004e030a8e3c48f0965246e48d80aaa38b01ac20d51c38e32156a82dc52d20b5470642f855aa37f) (q (ReplayFast.packedGroup 6 0x26564ca8c631a36310c623842f1a75310e219842d1885346e24a90e698c7265468f86db0db201c4214842d1a3530f624c81d1269206424cac9951a3a10cc2168c3d0d361a2c1fc809f00e2318c6368d3f019601344c6891f049234442e985b511e1318e038809f07e6247c0268c6283f318340fc93618faa18ba088c00f022126564ca8f3ea6bf0a640eb8a72a53b08fc2f486008c9f181c420889124a64a74327535d81f2064294ec72b25394d6e42083e90c1a475a4cac99526b310b479e41eb8bd207aa4cac9951e7d4d5e44d862e8cf319e44038786a6ab03d40d48126a6a703d40d591e4a58b14e49624995932a10cc6c951d1919247448ca4995892a26547075351a3ae21024cac071019601344ca534f83524b3a527c615149d47de0d08ed0841b068c0ce8ebc8403083410049d980e247da4dcc0a3137227629a5c1bb258a06da9a3c045033a48ec93741d580f20752937c52d033a15628ddc1d114e6008c0c8510980f62952879c291018d439e36c86db00fa10aa83fc1a703463b2a83bc1a71ea5363626e91bb2111349e022819b069e49bc0554d198a5a149c6c647bba1121eec82d4cad8b2616646ee4c33858a04b46194c8f9e6a19b479b4c89a12e35da643c045190745642544c2f8b32368a485cda10cda368a44fc433085a366243ac04507d23fd412b854920fd1f762c985991ef119fe2c98f768cf71b6421545b983ca43ca21ec47f0c110de629887fa86ef149c307910885f701c4068804f20010be62ac855d08760fec25342f785960b1c0c742f188f23b5a12ac4b90a2e02620fdc42d095101be1bb81fb190e099c64481a706ee07ec643806f191e119c1318c8304ce322415f82c1057a011405590770f3216ac3bc880f04b60df4302908080df07ec1bb8c8704c6320c1338c890c420bec17882c305f20bdc33d867f057e0b0415e804507d2029c87387990f2227443bc880f0ed6210412d8255267201bc21e828b07f6129c25487ef113e19c43ad876706f110de21691ee80df0114053879510421e643e991f123921004216806f0fba21d411981f70b710dde02280a70f32203c1bb82bf057a4d2c9a3843706fa1c4c693804507d20b0416180a70f221dac03087990ef20afc06a8cad097510de02283e905820b0c05387910ed6018468c80d5235a30ba1bbc43719924d2c02280a70f324d1c1f482c105861e443b589d110821e54410880f0ef20afc15e826319a20df41bb890b19d130d6395857492171c4c4858c34a64f12640e880c30552032261acc35086647242a684a7087a4c9a485d34700c2027c17882f70cf60af405180d1121611449a686df269e06ec07a804f200600d29a7cab121de2b029a6c8bd0f060f529a5c26719914d2601180c2a68f069c6685345835644429a1c0f50356016c170812ca13b14f484e53419082497a83bc04520ed4cfe8dc80a4a58b03d40c851698d8e41027fbc6db029a0c72697c16d0a4532fe36c9168995b09ec12a4c2f857e0b040228d2f0c1e3fda527c5e7149910de21b8cb0937b120c52749a182be26f2438c3ff10e24bd2485c9a1086e0afc160804500e2034448590270c1e09ec12e87792589242e06880710186426c15d8c2f195a242c65f51f781a2409a807c04b201d2e261948b88a10b010c8425019890a4062821c04920851cbe0ce872e889f14c422751c5832a47da8c6c3252319468623b91a0a2ff11e48bf51178932445a193c48123890b5619382d4830314b40c044418026110299ec6a50dc1488e2cd9222a32f0cd48cb40f1858603c277bc0491ded4cee2329020a3a7037496846ef8902474a1d8c3b10ddd4976354925ca3370c9c8cd519987624662869c53521a52a4624d8a90946728cc1ff527581a649d295cc391257148ce02c923282870ce40a1518f8d86463a546c61b15194ce615f82c1266f183c12d5335963a2bc43ac8b1ea6634cc42544ff7814e3fdc12d533380ee3fe2998c87107fd49be3cc860f24dd4cbe2449166a1cf011487380a6a64f0afc160825aa36b05040f051b1891249428b3c0dd24a145263bc860aa1cf1e643e9932699e3092404c4c99910618ba400c5270ae507ee6788527193245240b390e7009e07ec04980dd199107ee0fd8d01090e01141f482c3058201843b9860f100133c66789149225601141f482c3058246c43b987a122cd46c60358ce0a2cf07ec2e88d00a1cf439c64cc9a1193145260fd8d01008a0fa416182c1186a018c3b987a1151132960b3809a993b037480041fb808a0fa416182c103f601ac3b591e083f73384652881b22922684246804507d20b0c15d82c10046005c030876b22ce1f2c0c981fb21aa40cc2f383dd089a12c4282850d024e3262123c169236907ee16082bd0bce1ba42fc86010b56089c1a18247066e07ec0928c9ca2931b6c8194ff980a23fe286bc7892291329667491b121ae268487391291949439e67491b121ae439c03b8ce0a36311ec02283e905860b04035842d0ed6459c40e883f07fa153c25350e7a1ae013c05180b302ce1f8c8738092a1af33a423d804507d20b0c160932f0ed6459c40e883f186a47242a79214a0db059c86b4437833a46c421b906ca65f018c61a506d85860afc836516785860b040229167235d0f761ee865ca65b20741ff532b85860af402081a3022141de83b93269343) (ReplayFast.packedGroup 6 0x1b5c32f44ad8cde12b2625d0c327e23e221e6c1a102aa0424080837f03ce0f3445f406d808a029c12189d110821e443ba85ab23e20fa46ea8dd7189e312c23d93e927964f6c6f185252186373c03692e91bb9375612180a70f2220a47f487990ef2226c2d593ed1e9a1834388862d0cd237548618dc7090244dc377920b0ff645ec09e856d21ce21fa953c95113a24a9a9fcc453089612d29fbd0971af54fc602293f0923719a448d53f58cd2181c48d53ed8cde4fa248dc7110342246a75dd0971cd13aa602281a101561e5441083fd0f0a1e64407879107d24fb40324d75808a35d475d919d0c76029c2d58f9b21863aa275dd3cb1d754e063349380946716d45194e8b808a25444568d131a2a3a2c7c64a338cd228ca9f9c1a101554fc62408416a7df25444ea90c8a7db04040aa810906fa079c1bf83a5117d4fae7458950a16f16ac85b53e988f6320a8adc60722b54f5e3d788329d17121c03187910f2a3fa43c280b5016e4f5c04542cfa1aa1bfa086c8ad1d1501960d08045014e1e543d687850f321de4306808b0016002403280671182096c08683ad059e1fb22a5c825103a209c44d87fb0f3618bc2a580aaa7cf181c335862ca7cb181c335862a8ca71cac32953e3890e4f8614288c39186029a9efd09d03213bce2428ef2a77b11ec05387990f221de47f493bca36746cc25453bda77a02da98ac7910a824c5292dc1a724b54f769ec86bf0c054f6e23d931523e54f6630186010b46174a9ebc13507660a1c45f4f9b808a3e6a9eac47d082d27ee1a7819b13f641f2329c5d50ca54a9e031878b0f3e24dc51f8227254d4f4e0b484eb0a454f4603e8424a79f1b3c368864aa6a70b849a953cd80e2034c7f946cb8dca0b9427586caa70f01141ff92490b564e1a9e5c66b08f2320a9e4cf6f0b6a3cba9e3c45d09a626129e2c34f13f546ee29c91baa7074b4c3c8535982ce2702297c52f1e7d470e26e852723853bee84b8efaa3fb1ba41a44db783461c3c48d4db5885e282a080c101011525a602d89689b6711f41bc4dad93fe28e2375c3f703da00d22b1c2c5025514be375804507d236dc219842d0a5e36b46d9807d092a109c37f890f0baa36c46da93830c0e19ac05387990f22274444a91df1082192c2b184aa8a5f1bac9ac91fd07d23d0c9e290c713a221043cc88950f2211dc24a8071084e17547a2866b0a5d4f168958f40a6b3243c8fed3591b6d14be30391df0a5e494a326c4790c9947be895867e8a5f158c32544198bc21802036c66b008a0fa43ba80a723e2207c2d885ad0c461e443fd8829098214bc2b088730836106443c806d0bb53e9623c8c869b6f47f43758db71e863e9437591fd014603a457b4db7a3de3d0c487866f1b6d3e6e23a84169b6f3e6c02280a70c7611d420b8db6a3df243c02280a713a221048f78f3ca7870cd418e51fda7863d0c4878fa50dd63d0c4568f270dd64f0c48780711382059c7a28ec908f247f479253c38dd63d0c79e9393008a45668ac91eea78316ac3ba4ff380a23fca9dfc6e90a4106560ca8ed4a08714b482151d180fa12542139195044247429dec00b22594eee2418378a77342241bb881ca7671ba430051bf89d60b940954921a76646fc82d464d8c0e1932318c9210c612bce26e8af29f4b19bc3358fa4a76f13c40de8800a76b20fc8c253b38a5a13740cc8556a7630ddc41f53af90824bd2256c59909594eb638c819f0ab14eae453876d8eda4b629d4c8a51ca54e9e42b87b925b1223e034888ea74b26141ee488f807e223c04653a3892a109a991c6e90639223e304841d264604dc447530788ee149c98392f4a30b11dc8c253a187d23ff2222c52d08894e7e36a85208dd71bac79f502d87fe40b4317539d921e3dc29cbc3e9105244cc3fd536d8c0e11fc3fd48518c0e11fc3ff44db89b6135c428535b87761cf24cac08b011a054c113920c81ef138c07b46eba6da265470786eb26b611e423a8f9900fa11dc37f8fa0a6d719ac9b5535b9e861bac1f4935b1e823d143358607272b164c9a884a4a6b73d1433584a907d2210441f845726ee42249ca46eb9b263d0c9cb890f0dd63d049ad92150b2e3d1a9cdc27b0cbd4e5e9829396a2cb067c8b253979e863cf423a939710824e649c984a4a73316647a3539787d2115c7fe90890a5a4e5676492fb1e014e4e3378f46a72313e434f538f8dfe3dda9c6c5991ef903de07b90d2911f223c4bf88a6a717064c0945257a4ae215a9c4c39b02514e1e26a920ca70b4bec6c1538380fa11e423b86ff1bb54e06303862ca6ff1cc4382537ba6f6083a9bec7ff0a8e18b29bdc02f02590406080876aa1fb06a487e5379a6ca46528fac49523e94db69b68f3ea6e301c40ad5155a2aa318a333c72b0ccd057e0b2815e938301444e0536d932a383c7a1937126da3c9a9bbc52d23bd4dc680b804b0b6a20943bc93711e8a4dd63358a32a6e73c0476481bd0f754dc69b291aaa6db4db4707536f8b6a403a926c52724994db6124898c85ab0dcc16a536b8b6a28ca9b4d00b22594d9e07c8034940f0b14164820e8dd711d423b8f96848b1bac5034237848a08dc18e536584f6318a9b1c9850cc54d260d5818ea1cf21544474d3f82820c720afc2df23c903ce0af80f302a134760e88e1898c7183481f4a338c0e28ca621c52d033e111214ec3bd0539))))) (q (q (q (ReplayFast.packedGroup 6 0x1149f1470d8cde3a1a384c045115a39d479793ed1e6d189e24c81d10185105e387855c86a3145c9ee41e781ba3292036c2930639019e03c83b903cd002e033800b00da011420b80d50c1a32241a8825f1b3236540d380ab05ca1e449768d9c8bb30f1c2c244d994f2190c377441fa12e359220bc067048601b40228d67082e02ac3cc87910f2a226c414882107fe16ac12f8d950bfa107c6d1940b1b41107e2ea85e70dde366220bc06d00ce069c1f2c25f1b29019e0368066879b3d2c9768f4e83cf32fc0f34351891e4f44464814d097215f428291950522077403e8d1b07e6027c02d80f512d2086a1a6c3db05710b962cd84b883cf0194107406d801601b406a81e70eea097c3108af70e4a045e3138afa80db079c0058243008a029c3c887750b5617f403690970baa20a47f48e5d15121bbc76b85e71d9d01b612187750b5617f42ea8603008a029c3cb901b0f2a1e143c888290f32203c44d91f109aa188412f811700da018c9f786ef132a054c7a58f6b059a1c449548dc31e0e43640c9872512da0dfc7b287670b362ffa036c7950f0a1e4441480451cfa01a4940841f011601b4278815326063a0208bc0a70f2e406c3ca87850f223fa43cc880f113618842f382e500c626541668a891ea61c647bf872520ee370c954837f06fa1d9c5bd896d0ab23c3c3a8834b17fe045c7bb8525032215fc60842e59cf23a1438c93811d0d079e00581e701aa1dd4456862101462bdc25c93f904f2189c2c88afb268e0e7c1c58eff031e425c07a8ec683cf011405387750b561e543c287911fd222b473a8a8900c63cd49f889371e5a089c8614065858a4f0a005c0650016366a086c2e305b60f92036c04527a9019600580650486079a032c00b19da33a4036804507d201947b18069069a07c41a8863b052a126c0f587750b5604345398017004a01e4107825f23e2029c7a687990f221e5420b880f0f0a11f40458f6d05ca3b447b9871107990b966758cef05be0b941f2cc4b0639043631d825f1e9a06f402280a70f321e4420b87791fce11f40868f6d03a23c221a8c34d03e2002c0328f631ee201a46768ce9008a0fa43ba91f1014e16c42d687990f221e5444d882926da1e1494084c11416022c2ec832f045a3dcc3eb93810e1222821a6c00b03cf22b47974065801601b49ce80650906079a032c045014e1e6444a80651ee5079e4528f6c80cb181c03e8669114a4e8c7b685d52455002e00580651b3201148ac866f1b45019e4568d9080cb01b4005890f1f4a3682005c00b008a029c4e888410f2a1e143cc880f0ef24f2c7cd879123e213548ce85ad0b6216ac456806d07d23cb47b48ce119ca090c14a849b03d60d4476784d900ca032400b802500c2083c04692010202097c166832f02aa041c0f38f4b045a22fc3eb834d11421c341be4065808a4f2c0538f9b1d9e22b4796860d19ce338c6728ce10f223f9c3cc880f0ef247c48ce80b3037a097c7a581a1021a3c1c0e889ff1eca0c7ca03866f0c4e019475481550212019c46083e506fd0d4624d829519ce338c7f3805b04be3d2c1a880c90046009403c8969041e0c741728c4b25ea3d92625c73501ee4d8a1a8cce719c606f408683511e0d07ae03d81ea821b066c12c400b80da01149e588ad021a243c68d8243001628e40de807d2536011405387911fce1e643bc919d0b564f2c681825f1ea6312c76b81a104b23c3c30186e913fd312e02293cb1ea6340c0de8d1b014e1e447f387990ef247c426a907704b23c3c1a8c9ff01ea25a212cc34f0c16003c0bd400b808a029c3ca87850f321de48ce85ad0b6247c49e588ad04f60a546808d050c1a44b412c800b03ce0234900832f045a1f5c12f8f5306a2135c450410d921e3cd2036c06d1b3601b473f810d12a222b40228ce919da3d8c9f593f0821b01b405180e1021a39fc625804500c625443ca8785011a089c3ba85ab115a344c6748ced27d63dc2689c5e70572197c2fd825f07760d041ef4c4b808a018c4a887950f0a023411387750b5622b46898d151d164fac625406d9aea22b4953847b103e16446c8825f00d94a9e6b38d75808a0fa46ba847b233a25448f893e9262a207a6bac0452796029c7cd8e7d1aea090c022919d0b564f2c8618e849aeb22b473a410d808a09ec0868d75254e35c46e3848100d6298405b52a784f639fc4a887911fd229e47b1410d9aea366c6ba80a301c204349de82430eea16ac15390c3254e121c7b853bd8c420fe474582a527f50436758810d04861dd42d590c315ee19a47574d7584f601146ba93bd1acd35d613d80a301c2504c1528af70cde35d2a09c04508f6231405354118a7e118aa07c525032150361bb81a720f93e963358fa4a8171c449c0505586624152a04c54907f940b62da902ca80f11dc64354058b2e1292a01c4850ff5378e2418de2a8031c3c9c053ff84864f6a9fec79b12a14f6e2f3881b092640cc861860109f6172c374898527b54fee81986db0926206c2f390c30c021ba437285d30d36186c9edc3dd21a94ba644d91a09237181c758891b1cd147ce053847b0cde27444209328a1cf208c39481128bff174c2ff502f8b321c3c92988850c5110a603b84289bc71c3c30383e90b2a149c969916b11060fec3144ddd8d2a1c7a6ebd02f2111375633791f28c53181c3348628989f) (ReplayFast.packedGroup 6 0x25426d3c5170c0534e6078909700163b52435d3ef00c647a4197886b020111ce0ce8916851f122425840f1851e3ab4078428f81e20a3c0228d391f1242dc7458fa508ce01141f480a70f321e443cb87791052406c13182671b9e0acc15292511fe212e457b8ad708e611546d385910c72149c38387fb0ab218fc83b4dcf8bfa17543778dbb1b9226546e74fa588ce01141f49021014e1e643c887791d16098c15990c31b4e121429387fb0c1e36826d3cda71f9e376a7c4c0f11a72119c147806f01fe011405193ef12a2054c3c8879523e23fa44148785104213548f483ff044e16ac7cd8fa50c061b94131826721de04a40db80a101ea04ac00f8f890c2a123496e86389f4b011414789510f2a20841ff85ab01e21e148f4822723e213549f7815308ce122425886030a16109401180170256098c13390ee9f3701148f48481064e1b4c2ef4f8995123da269cc0f1051e03fc05180e11f36366c56ecf9b00de01149f789510f221e547f488290f0a20848f483ff04c6099c7a681a715ba34e47c487131f4a3f027c4c9510f223fa47c48fa58902177a7c4c2270f32203c7c481f32432447c7f64add808a25443ca882107fe16ac3c291e9044e1e447f490c30c0643bc56e81f515123e327cdc06f0016011405387c90f321e543bc882107fe16ac17e8d9904c63e6c30a8eb49f3736447e78da09d6b430c152893c8bbf0cbc0318a3f016a08442ef4d398da21bbc69c47b58d6e1c8a17ed1f1008a029c3ca87850f223fa423d881f27d20fa49f791e91aea28fc19782fd02ae1ed43d785990a8219c431f87fa9d5f3d542cb8f4e851f03c41478ead808a029c8f8879509aa20841ff85ab04ce093c02781670fc6180c011812b04c643ba147c0f1051e0114053879720363a2c1338ea91cf23a046b28e869d53069c73c4e8b8916166c8a34995808a069c91d8d64851f03c41478e7f008a029c4e8884125ea0114053879510420ffc4e888410f0a1e44414899523e10a3e73f8045014e27444208e8b051e359a745d2f51d010a3e02280a70f2a1e148f884d509fa1bfc011801700c2098c133808b02a60a3c28f42f98b321c4c17c4d658e2625b24cace7f1ace39f4743847522fe223a4bfc5971d0d22860368660826711e475a40f181e204cc127899500160d447b38f6f0f930114053879510420ffc4e888410f2220a47f491f127d21f249044351849e3382116c3b5057107a630788a0826703c4127899500163ab4099824f008a029c3c88795105220841ff85ab0fc617f403080770baa1074752413388f211d475b91291d4903c64bf83511aca090c005804527de25440a9879510424e1c170805b008a4fbc0a991f109aa0fa44a8879100c607c43ca878523d220841ff832f0d5e07a43b580eb024e04cc26180ff014608b4078816f036d08b602289510f2a1e148f4882107fe4fbc19791f10d5e07a43ed822d04223fb26bac951008a48a24bfc35112fe35960058d9e998f245c6c7497f81fe002c02293ef12a21e443ca8fe90f0a20848f483ff0b5625fa47ac59b091223d24bfccf9065e089c0318f3319fa25fc11480b7016a177e09a83b30bbd2eae389855c974f47ac68a4ba5833a3c324bfc481090e3d9c8618f7a9237059c9a947c989b225fa1a8c00b1d05045e5d58bad0ea22e9a048c04f012a439404c400b8016093c04880dd0972026428b93c10c050246005835121fe0244005824f022e01143e48ba501561e443ca882910420ffc2d5891b2252359475d491b81221f24306891b11423bea3e4c7c9198d35967b186ef1a2717542fe491b808a045c0488f4d12363aba672c1d3115121e62ea939a8f93002c3e48091225218ec02280a70eea47c43c889d11fd220a4420887927da48247b5897f8dde482c89b8a79042a228c43fc97f246d21e68948e5d1cfa068438692308f93045c0228e7927da3d522d6cc9d117e02642b6c0750983145c4ef409180160d440488ce50016093c6898d650c76130494245338776198a260c00b008a0fa406e80a70eea47c46768ce91cfe1e643c8879b0b6216b4240806b0c1a230c3bc8fe9105220f420d841d050245ec89b84c10ada21e443f813d10e61f2429981c89acb3394005824f1aca26547b84d658016093c6728607250a03744508e7e9a273394005835100a2093c68991291ec6338c67380dd193a12347f7809900ea01cc22681651a2b0c74036866305721cd43998a749a27002c1a88ce5049e344c4ca8f629a274ccc73f8f710c0e2282672c00b06a202440058cc722520d441278045014e1dd43c885ab105217f42ea8ce527da1bbc7b54ce5808a029c3c888291cfa11d420e806126b1331e02293cb1d0a4fb47bf435199ca002c1a880d1049e045c0228d130132331c80b88270f3641fc0554cc78016330c6638f2f24ea0a34148910a9a27339400583512136045c0228d13202e16d441393750f363d4c9f98ed69a27339400583512136045c0228f291e6a3b1c9fa8f3699cb002c17d835099c301dc3f14ba5a3ee3d324cac0dd25090a3e877812a80db0a3c03645638596158a08bc00b132a43fc005824f132a034484d8621008a0fe44568f352796045c797499584be0d42384c1ab17490d46005870901ba18841fc824f022f12e404c8351022d23061ec8a3a917f1b6436a8600822f1dd408b8af69143)) (q (ReplayFast.packedGroup 6 0x152c79780d5091e473443a842f0016035431d82e51c5a38a4334870f0e5a30244708c0a90eb03046c8454ba16232a423f8fdd1ff6123c06a91cd01aa0fac060854b05ca358c6ae94010a4e4db4441454b891e03542da804b01fe181c23f83eb018207942a5913909aa21d413d84bb018e008c00b807b1ffe02ac0c9802d024e30cc0b489fe9fff181c1f58ffea19f03d49a450b7869e3b727eecfdd21613ffe3cc879111363ffc9b650b187d63d6406a860705ca3d847ad940125a6220a654cca91fba035424790b1085e002c85b91cd1c1942de217800b091e03542da9017104a226c8e6909b1c3d42c624780d5018235dc6c891cd0b6a030485f8d509fbb03046cd842f1fb9426e387862884bb003c12e4ffb885e405c40e8829248a405c412889b0b6a433c8aa4ca99e563d6476680d5091e32a48e68e129953181c1f58f250f321e443bc936d25da32a42968f5b01a2031a7eec6210182366c79793c9202e209440e9155113620a4867928081a3074478240c1a1fe0344038931701813e6e44193e4818303041788cde9df706a47ea40c181a201c498b80c121360bc47af40c18182027c0388efb07e2014c48f4efb85e2336a17dc0430155030617d80c0931b014c8858092818326340688071262e0bc40608e12995309ec2dc40c181a201c498b8ca905e203047ac4edd83ca4cda060c2f101a201c498b8ecd00e20344060866b05e24c5c65186071b6e3d82060c0d100e24c5c17880c11eb9380e16881fc8183093c7cd80d100e20264885828d0181328e6518dfb008e388a651c04300823b7263ac88527c90bc617d898d05e20344038900085e30bc465180511c19075624c81d485e30bc44c6c24f13190bc6178909b19463872639c66f1cb50bc61fc8ca9049e328c70b8c73085a034404c816b02c607c417883f90bfe31d42da8e0304f6318c4b293e49c070344639809902c605ac21683f903e20bc42ff8c750c0e16d43358ca3232a3f747014c7585e2328c03880d118ea4a2c7234c739946385c6398dcf80964daa639cca305e2386a536c66d0cd63962178c2fb05e127662938e1885e3034470082f113b20a44146827b21fe09a4651807101a2426c12788bf0132025488580370d36317c62a8c7914da16e426e85ab0fca208420042f185e243fc1348ca307d2034484d849509323bec7fd824f117e02647cd860f1b9e09ec14685b922161de463991a118e1373e0688071049e0264060cdcf01811f4608987298e521f427fdce4f085a392277dce27085a3892701cdff085a37f2178c0d105e23806247925085e3098c17847e18b263862178cca304d238341348ca300e2034484d8e0113b2030c13d81bd0fc207441788efb1c050bc61f48efb1be60794307852d1fea0bc46ff4efba1121eec41287791df51f861f48e1d1c2e11e43f04e01994609a47fd8e168fc31f847004ffb994609a46fa909b194609a424c8e1d1ff6496472a4ffb87d24ee2700ce0103ca183c7fd47e18c1e40fc3f090889f3701c4068829101820ee415c4efb8b72382a77ac14121613aee02283e913a2115c3ff940901553ad636d851c934f069c4d349a19342443a757ccfb19fe0c72735c13711b132be886933699470344127809905f6328c657828d052222fc735910a94db180c2fe850f243e29b2735d097193532be068824f013201c40608caf1b9f0ae41339220995f328c00582fb1daa425c651c3f9194632a693a828d01a2123c92890ff2136093c04c85ff0972145c4ef850d27a1328e65180d1049e026487f83f900e205ac0b18ca91a3612549e88a550a1e099c6574ca99946099c068824f013243fc1fc909b19520a3414885ff22161a2c34d8a6d0ba617f22ffc6d50db21a0c34785fe9953034403882fb21fe426c81384991b9e32a2733c1f511b9373e2168f671ed63d946f18f6899534f246544d819eda0ddc7b84caf8d164f62655ceaf1e99329e8dc80a699470344038824f01320bec45f8ca7092a23248ca93d107860a3437f850f2216180c2d5907f008a02ac3cb901b217e328c6558d65195d329e17d80d100e2093c04c909b02d6058c65380c124420ae2654d0bf1da1329e45f828d05220c7434d8a6d0bfa16ac653842d217e32a2653d0bf194d35fe8728d7682ff2afc55a8751158905ee0bd817f001e110c12d4d39873204aa56ec1bd11e9107e0d38f5085fb01dc98940f1808a0bf412780f101ba12e404c90b71b4d03c617e80f1083e425c02280a70f2a20841ff85ab0f2220a41278add0bfa17543778ef5225207a477d4add808a029c4e888410f92482476c8ecf22fe44a48f7486b88ea467a10dc21b043e0c7217ed097083e34e417e80f1008a029c3c88795105220841ff85ab10d607a46bf8e8b0c2a123492882671d6a0acc6e7486b808a029c3ca882107fe16ac3c2879110523fa403793ef23d23e6c11381e91dae430c767441f81e2425c72e42fd81e20bf49fb841f008a029c3ca882107fe47c469c800b07d2028c43580e115b9107e17e80f11d750bf669c806f01e2002c20f9097008a029c4e8884105fa482220fc0f1083d21ae35780a70f2a1e14435879085fb0bf46c0441f808a029c4e88841083e425c73892f50b3245fc7358fa51cce39ba872c1a11b2943662cc8ed89b0316646c04e67a60a399a7d2c4751f1348544208ead93a2) (q (ReplayFast.packedGroup 6 0x304173443d818207ec05d8d95087a367c87480c103f635446cd847f0822365c173c89f008a0304173443d818207ec6a88d9b01761044335843d1b2e1f2c2e68d910086496a21ec89f001507ee05d80ff0ac2055c2b0803903f602ec1f5843d04ce3dbc272936d23c11396293852d1eda49ac784443d8c1e33bc675803900ba11fc1f5809f1e9a18f47b7846b0b8a103c27284ed034e42cca0680ab1eda1e4424c843d0ff518f67a6860f0072069c38c80ab0f32226c5c4862e8baf4f9c44d8847115d158670b843103f602ec8748836887b149485341fb991202ec21e80ff02ae384c12f8e0d01fe055c0f2843108fe0fac307856124d6381429687ff1fea20ac42093210c8607ea2b0c9d91c321ffc9d7443d8bae02ec07f8c8902ae386c1318e0d03ca384423f83eb01a2381421e83eb2016450499b85251b02276221ec431108245fc70f4157807210c4034847f07d61e340538c830f221e544e888290f0a2104990843d0116129c31e8137065e1fec0ab84c50ac21ec481c84f48baf32242188ca90bad38b66e78e0c9c53097c7064ca980724f2a644c4db1eb2385c12f8c8889b733bc26d8f2e991310bc0058f6f1c52098c7974b898b561f2a5abc3331cd52226216800a8fab181c3ea480d8b9a1f2a3eac66b25f11f2e02e84e9081903b6389855881a3183c71640bb818202ec07680d10f7309a46cf40d181da02ec06882691da9034605d87cb01a203b41e6803d086201a423f83eb04d209947a8860f03ca2d5c78687b91eea164c29391d71fea20ac42093210c8612923dcc265019a027c24c8835015e43ea35ac66d1ef90f361348f3281db03443e580bb018203b46c881e504ca36446bb80471b2a0b443dc85ab0b6a224c6cb40ed8f96034405d84310c0e03341f586b51b9e03b47668fd504ca3b2c0da8719222e4f9c9748ed281db1ad413284311b9e00f4034866b0c0e03341f5841101da3f540da91170faa0f349da8f4e8fab079401e82d1228a1ee69f287d503f903b60f28cd919ba3d2416881a50f721c649f38883110e2224811876b0f9e203463180ed17111ad630380cd07d63b1c35a8f2b1faa099479481b50e32445c9f392e91e611ad621880cd07d64224412881d113620a48ef937706ee10f42928eff1e6213c424c8835035a1ad47a78c878e324f9a3e5c0d10176033423f83eb01823b446cd8ce919da3cbc67780690076136c30781e51faa064c13482651ede3d341688b571e12445c7b685270e324db47fa877b11061f2c40580ed28022e260fb8b8906fd2d5e0f28ca88d6b06b40e890eb1879034613080bb81a202ec70b454b8b1614142c742d38e1e370a05dc0d10176098c7b78ed11e4a1e6444d854a81a31ad4068842d05a6030464442d385a643647d248b781f6434a068c0d10d6b02ec1318e1b01821ad46a840d18176030406882631b3e19ac30380c11aee010475d40d18176034401c8431116e4f2c76a48b78486068c79288b70f2219ac4148f5d2642173468940d184c602ee05d80d11e5e38341698ec681a302ec1fc80d119de136a42bc069085a210441f884308ae20a43c283ff264202342d585d5044e17ea068c0d110ae02ea43acdf5085a496470f4857885a07940608d5100d237d402583eb1c3e45fc420883f1086115c3c281012391034605d80d1018210b4025847f05cf18ec4858c8285a710b484b40d180d210b4025847f07d647c464380a70f1a19b43c887950f0a20841ff81f302023b6205dc0bb1e5e03046c88e0d086211fc01c863b191e320a05dc0d110ea0b9c21880bb082218ec16988378bae386a3dcd17f110a500235ac4310baf4bdc42086e32802387a169cdf504ce38440dd82d1034a2d5a05dc431007a01a423f83eb014e1e3464187910f2a27443cd8227045619b441487850f5a2104990843d0116129c2ea86d10bae18f409b883d098a158427a885710aa1ee445d81570176150c2958541265620dc1698aa10d690b9e43a80d11c2e3b44792879911360b9c1338f6f0a9750047b942e79c2e3b4479287950f5a1e643e981a3082218ec0dd854b1ede3b447a682d1007a4b7c26a82e702262d540f2808703ed152e70b8ed11e4a1e64407879103460fac303936d25a614b47b68f0903a2152a5adc0ef21090b9e17786c705cd21d6068887501823f741338d771aa2068c208863b037636541688b578b8a2d5c1738b5509462d6a5abc5c525be0b9c5ab85110c060acc5584fff8036434a7fdc6390e0e1572173d0ef05de0b9c19b85fb0d0e0c142f74fdd818235440608d9f0086181c3358d771d7736dc6d1454b9e9a06ec38c82d123460d2c1be40d19e56152c75d8e13086211fc1f58ecd03463c9445b879113a220a44209245087a129c97a863d09e216447ad87fb0932149429680d10b0d3aee69984da8a9703046cb44db8a96136c1348f6e995303bc1a787730fca3b7226dcf590a9632a443a84db1c2d38b6296834f107a1fa476e4d81869607449a5895289b73dbc676806f00960fac31d84db0326067478489531b02478226dc42f08fe183c75d882b248a175c21e806900960fac05590850f221e5409d83770ff6208429584db07f938a60378f4d085e11fc0d382fb0f2220a492286d10f2a20843c2860f272d32a67ac8875085e3b4484b8e1698671374873908890eb03046cd454ba162) (ReplayFast.packedGroup 6 0x3c9286cc1a705f530ce0248c32a163006c0118094985730a46128bf3985230aa5f7cbf3184a30a45f74bf38e921d443a18bf298571d746154c298ec61d346144bef8e921d045f74c298eb230a2418c831117541ae022906b080142ae0e1905b1fca44da84cc4e913b90d5e29e83568a3b140c28e5095834a470a080c03b0201423e26a90aa90db21b42b8505fa696468a81cc53901420fcc987503180e2189a815c077084e17cc04a500f835a20d27f0c1af20613f763e2883c853b189c0e8883700f60a740634fd381b63fba7e8c59b09a12d465a880ad15a53c4e05487990f2e226c80d8f130c5d0b563ac82d49c0f0c9408482d88b3f1b442cf8fd2983f381c7e88be10ea2307a7e8c74f0ece2fd2703c7630ec21d245f24df99bf206647034ebb8e822bba0c1c6170b51051e1a290d48233051c0c1811920bd3ab69b4879e9cd71c3c4934e03a04e0f0c0614dd580a2438c04b44d188d248420a4c4d1029203f24d6c06325a91f163e287e9135934c609d8d309b8b46049904d8587760ed438249b580be090c4da47ed93a211ec05380a9000e064c6e2417393a2029c00381728f7b04dc3f6417d8f7a05f20c0c0ef03ca1dcc3df81809b033f8c2dc4d2788f628fa67dc54121310bc617880f08593179c300420f85920b1402d820e95c703042974adf95c62b7c1b78b08995f03bc0c04c2d8baa30b2654c5990cda498a644c593263d30b62e285fc979b1de49b24bbb9fa2180242bc03f10ad2cae23585c50c712bce1b7860a941716ac4254563813a158a4ecc42d01e125860f28813808e380a3c6c2650369158e02689d8882f20fc929440586160c3c16382cb0312453c17b41f9a2a61e4209dc13b1996282c20b81f919b6101461b843304ca188434b868b058e0b1466987270e322f345dd836d015a2dea20bc1f919b6101461b84330c421a5c34582650ac6334a202c6210d2e0b1c16282cb01ae013420281670f1a0994092881319a606a438c89611965101666d809d009a2764671842d01ae1a2c34e8c9b09de2bca0fcc8930b5611b48328c9b080a0c3c180816d186e00ec31086970d160b14132826119a61c9c661871905a207e459580871775101623686210d2e1a2c16280d720ce098464d8cc304ca334c393871924f504ee09d8ccb18b2101466d8c2d211633ec029824f136a330c8c3879720361e6444d84170b561834317870f1a15105e8458cfb120e1f2c26a8c9b1a16068c2cc8416936b0b2416289b4985b04ec62c8c7f186e30b42188ce312a2018c23d87911fd228fc05a827b211e340c0de82c7059624f4982845d19e606440e18cb2985b316461b8039027631fc24e80e1199611ec185830112a21e443ca89d11fd21e144208a3f23d209ec11382b9185a099c1ef4c2d99f637546854ae5886603c23c9c7990ef23f3a202cc5918fe1014219842d186e338c89481e91a0510160788c588277332c09d80c1186e101466d8433013e127416482cb0f26316406691ad1a0602ec67183f3232a00d413d805719864554505c26919f51e4e0608c37080a336c219879319c6282c37f8d0319e611e440f85971a15282e0058a4f19f51e4e0608c37080a336c219800b19f600fc24e80bb1a06185452685d526421e4c415482f8baa0aee9908ead105504ee66580c1186e101466d8433093a0b2c00b806100fa338c05d8d03052a126c09d8c59001633ec30a86610baa4c84415882f13a2115c3c78ba30326068c4bd8c9a8277332c24e807d19c602ec23a8061018230dc2028cdb086630b405980cd04d233ec09d8261198504ee01f83e90d361a2c15d82c703e2405c0f285b522aa403c2e9881d15ca0eb4114822b10521dac3f6813b0c1110160608c37013e1a5c34583f1080a033402c8269123e099467d807d19a6338c21885638e4e1c6457d4405818230dc16282cb18b200e4202801700c201f467184311416326c2748c890ac5282e2188475034648c45d187910f2a20a43c2841d126e175411385fd0b8a33ec3378d0a880b31641f880c1186e027c18082c9061e0b2c01a805d02da326c0d18ba30f221e5441487851952338c23a84312642182450588050baa13c411385910bfa101428d4ca998b2030461b83f1013e0b24165803500ba326c0d18ba313a2210437f8cf308ee243c6818ca9095619b46854ca98b2633ca644c12d02a6064c84a4c3d8e0e15625c4c26508da41949884b25852a126c30a8660900b010440249d985920b2c1f9902a906f14e461e478d809e059c2b1400f808a02ac6938791001e3f9c0c0463d824e0ce409645619fc24f92272c30506220f7a26dd3771b0910f6219800a86af03d41ab934885cf125403e842709d2017420685a307e6027c07a9113006907ee2da90be81a30fec59240bb81820fac05d81fb04ca09a40688d9b1b2a367c38c93e711060ddc9bb93851b3903460fd80bb227a0b9c0fd80bb019a09a4132847f07d6136c7a8843d1e66079427280d11e19139630792fb01ea06a47ba90312342112c3bc8cae89b70b9c21881fb0176099421e84db190e3d246e78f2889b719ac1f5888311364ddc423918509b64bec77f8dcf1e09136e7988dcf1eb510f613081fa85cf07ec13084da83f703040fd8d511b3602ec21e80c1082211fc1738d9704ce367c1f587cb0b564f94441937706ee360c9358d9c85cf)))) (q (q (ReplayFast.packedGroup 6 0x11bc31c4115822a0f824d3cf51033e3c32481c4470896162a44fc3b903b91bae08f87550e822e3a2dfc19b1e0915be2b781a3134d15be2b78df8822b0ad408a92a3259a233a2d4c0bb1b31163670e80bb1c291626243860727c115a64f78f4c8acb3f2c3014115822a1b1c35e82b10c05134e7a8916d1e99045619c82eb02ce2d0c19c9041022a082c30141ed8e26271c7a8411f971a2e443a48b94822b15a4481921b06720bac1dd8b45160648849678115023e4104090850f0a2e1594589858904c60eec1888315058a1c942c6844708a6115420484d303da16fc37585a90bc6020c15a91c7113d16361db83bb062a0b142c693c70cc516361dd83150b1a11345a4489f96a2227c7ad4b5196ee2dec2a68b78913f227c7b6458d858a16345a4c4091e163d6c7bb800f1c31163622584d30b7e163415a84b908e12d1619c826120812d0e19c824320812c4e2c485651e9d134e26987050d3d2c0e1dc92cf13b515be2b781a5033e37ca2b7c1a1134d15a61da921a8acf1c6478945658aca159c5bf856f170d159e2b48567170115965a28b430aca2d22573c04124b5236619888d895c3109c2814adb8a4e164c8714ac9813a4bea4b2d3771f3524de30e84628b4f11b42d3490d8e1e25b245ac52f01cd227697a92fb1e9d22667f487fb016a14948ee487b903a422227ac475007e10bc034886b22de210441f884308ae20a43c283fd0c12023426b8137065e4e9c27a412f80d6120409746df88f620744108fe91052210c89b920b0ace129a2efcfe90f0a177c49b44f38d4a1b7a1b6c36d020a13ca3fac6fb0e6d1fbe12492848f7b16d483547af87d20dda366c59523b51a4e3898f468d0f01140d390b48cef027c24d90128ceb46e42314643819a11a480345618ac202a2268c3970e4904c6268826902621c643898f7c8b4f047491944d184ca04c4134910f1ea10f5e30681e50c5e259412d43d1869e3c121d6c04b20590c8634286930ba507be01981ef0d321a4c2d39410845b15fc0ee41bf850a2e6c5cb8641173104c613282690e4a015423480db0162064c13281bf16362c5c11681310e921d8c58f8aef07760a9c158919724362b6c5a88ae115520844354889d15f508b6196833115de0ac45a8413181b62c5c2349021037e2c6c36680550162064c94c8265093a190c45888b90f5e19d431d83d115de0a9c1588adb16a208b4190864504222b9c5898b1f057e0eb41dd879d02621344564857d027a1cfc1eb8b0287a3127406d8b1700aa11a405881bf1636190c45c87af0cea22f43c1826507a22c4c3208b1f12e619da1e8c49d01b62c5c02a8469016206fc58d864311721ebc33a88bd0f06408494c826504c20f4456d82a5045a19de57383a507a90f461e5863b162e09ec32282b9163e08f412689730bde2b9c34383d12625190e36f91230d4e2b840918afe864308543218675113221ec45a85db0cee1b7a116d037077a08b20dfc0db15f6098413290ef15c2015423480b103264a6407f84b50972122c24781db159206fc58785f70be22d4458982130a2e2aa40438135121908d620a8dcc837f036c247848b03b62b2458b82bd046a2d4415282b10bea2b6c5778b13074e0c8436882150c864b2c44087ef10060a2c0df81c51e1508d6358832303ea0b643fa87db046a021c28b8aa88afb036c7e844d1962e07740ec84d1016615fc2be92ad24422c7c581831f15521b3c32287bca6274104570531186220c0c129530f88d2036491f41c18382462a981d137109221aa4bcc539258a1c244bc4a178072285c37751df8c2a125c853517788ae45da857d1df082d3f968578fe5157920160d1880493ef18344fb52fb80b246e42368497227531d663a9252a5f311748564b29891612c2591cb23020e2ca2591cb2302122d5225bc467096d411e2938485208d45860359160a5d31ba48f152dd8132025403a910aa2770fc489d90f8a37311348dc52d5853229ca954c53d0a76294a0c0c047030148b61b0819d24590b560fa82d487af1a4c34a8503062e17ba1e9c20321dd0bce1eb82f307a54a9e3a88c20a537123c2584c2988a611543824c2597de30946148bf0a5170c1418b909902d949d603b805320ba025428485f3085149ae0298077012d4616234918497df1cac5f744b7891a12da0f5c23903d51b9e37393d28d97172c3654db387d636ca8dfc05b237d45061f591409fa711a47e9511d81ea4472703c6b31c0d03ce03980f299d704ec6754a438902290a82cc04920b149862419260a4b31bec2315205a40a4ad406352498f2246ba91dc0dd05c948c61f493b125e948ae23d806322c64852097c6630cba09ec2ea812e8c9b19ac326521987d64db2169c66f05a5484621687c8a40301dc12485cd126640964258907088e40928fbc0771fe51dc61368ae282ab0ecc197821102aa1dc28f7c7c703914786142918aa2bf12a48af90c8a387206c49f8017127a46e630e90f8a34321042a19252a33f10cc6e7519d9036005c973516f88ea10c48b7518581b212d28c0c3dd053545fe2f390c122f719741ee899ca2a7033c928514f8a0a487a88fc4550c71444e21790aca21f1c3c7aa510d9036179c49e807f055a4ecc0364e6b8cd2181c735509980ba426287fc0d5097543ee2169248a1d71c3c873c7191ea9439629390e389ba476a80fc1a3203e) (ReplayFast.packedGroup 6 0x7ac24d8243235a031c15c8017004a019a490c3bb133923fe1ef92ad076a0632446c2e100b64dea41ec3c320ad20c61e18d3e8fe712fc08484de873b0e744c8479b8d7a4aaa39fc1850fe51c9e35e833b05d9053e0a791f88d3b046c1c786bd220d056609b81588d3704dc25f810909ee25d40ac469788f219b4994468b800a02aa230c24f25190de623d84791be10c0621780f0859710bc92242a38c1e11fc41e40d181a233aa107c0db239903460688ccb061a0c2c180830f041e035424792511d5d083e41880d119960c341858301061e083c757830b09161234244830d201a0a8c165826918a10b2e34b830b0e7e0c3434d85ef19c610bc681828517662ec43208bae854703c42178c8d21223502107c83101a2332c10782a324a2036c62c837901e10a8e186830b06020c3c757420f861a0c2c180830f1d5e098c92880db18b2330c63f81e5212225447f690a31a0503466758ccb01a2036c234902104c204c4185830f058e0b2c107923f27f207840c88ce31986326c63f8df91965083e6758ccb0c86034666581bf0d361a2c31080d10ba6097c2d58c5921d60114306862f111a1e6c05581a719a503466758ccb0546090c12f820f08c2035415a883118b20c3c180815b02da18840df8ccb00161a5c345869d0e4e13bc0dd8405041a487466982c7058a25bc5ac808701a120c60ad8c3688c331643018ceb09724fe416382cb0a2206ec0c7820d15710a8e675815b19960a8c06a82b308c23164022800b014e1e6444d8831085e30da418cd110b6a1834317870f1a8511868618c59008a029c3cc889b0c1a11845d08c9488c311842da8cc288c30114053879911361e6c1f484610c5e1c3c2a38d490ac7181c243883c854733ac310815b19961a5c345830b0546158c02280a70f2a20844188c3b0b6a44e458684d505ca0d6c38f8c4d15fe1d0c587483186f2002a2b1cc3118be31b42da842f15e90de62178ce2854733ac6659021089a0a8c11382a5232a24f41bc8c791a2e16d447f437986f216d462f81e919090de65868ad90cd2325a151c621037e1a2c9ec8ceb218612e4310815b0d2e1a2c288871f12420a8c3878d488547144434b82e506160d6c57f82a3189a1cb462442a3a1864fe42448697061a0c2c18782c7058a0b2c17285110a16145c1ad8831243e109457f81e10546005c0c88aa7025606cc3228a4b157d0dbe22680b084ab07942da860d202e0eb4808882506de45220adcccb0ac6056c060825506f204ec64881e918e1158e0ad863b199606fc34d868b061a098413485630ba617bc12785fc89830a14227c0431185095612a8ccb01ba056c31d830d0d22093c22784b922ce026424484c084ab332c06e815b0c760c34348825486f3056c31d8ccb061a1a441bc80dd18560956999824104a930ae0df8ccb06f203740ad863b061a1a446158d3508ce093c810825584aa277a615c3790c42113e0df868b19960374127825527b1056e0ad8ccb247633aa1bcc1bf1a61056e1bc815b1a7a44a46a3415b86f20c3c66580c10616078416382cb19d631fc67180dd0ac601dc62c93f90322056c659844f19350de61878ccb01820c2c0f081bf19d633cc6818cdb06f23f4c62c4379818231fc2408ceb01ba0fac186830b06020c3c16382cb008a4fe47f881911d5e32cc306819d06f241f24dac0dd1fdd06fe66589b5202633ac02980c10ef6028c34d830d08ca03748e9933b096a4fe425c85ef13ba122c2c884d51856326c185830d0546101418781e118fe1a5c185873f037e32f429691da837f32cc68181c3037d26d66658d0b136a330a809d09919d5342e61b8ceb19963f8c3bd804308ca0c341858301061e0b1c165900703c231fc67990991936068c7f28cb30322114c22e85251e4a12c43cb85911a16406c91e890d0e0e2cac7574f138e1e3c4a803c465139b122c4e64fe388ca3f427ecc5270b2648f27e8c0d5200d1dee3bd8c5898570c2c18782c7059642640f0819103651dee185830f058e0b2c02c846d19d6036c09880b104ca48fc0da84b527f2123c0f0819082f303bc0f2877b02f21dcc3cf87e5016a05dc3054bf797de30ac5fb4c45827631126dac039124d325e1428c96918b23144a84ba1a802325a56bc5432431275601c89d5014d2a9e56b8087154d27564ea8db492df0b1c162896f058e0b141b5837317413e6e7f191fe9bf30fac24091609be7160c1e3814d06b61a542814dcd9036005c819844d0c3a102420584c914a52e6e1d981350f3905e680581e51ffa00540bc860a973316647ac4b978b3216547b64b958b022672583cb0716121d045854acb95963d02230c04508c210025c8c3f507e213ba5c6c539219d2b563a08ad4970f1d0c5c94b81876e0abc1f146e186621b825bfcb771c25292e1068a4a83c7078c7664115871a04525bdc0d315c5292e5258df496ef068c7664b5181d22b8c07243af80820eba5a4c1a31d912d16217800a962319bc6e24b0188f6457a28cc5190c052bfe5888b0107f62bf2490caff161e0fec57d45199fb217e2266c1c3124103f60a480fd099a1462350c6a10b392d0e18c910896271d5c560440f88d6103a1d7c1a31e4a42f40894353875e0d4a567c903165108c6198821104612b367a68db908623e9a565c5931e7d20c65678acd07f62b2a21ac83108692c0e988860293df)) (q (ReplayFast.packedGroup 6 0x2e2636d86d908452d6624491468c6b0c1c18181e08c6718cc31a8462961f34e40934af5a27e477a56cc48920551c7638e83f11cf639dc56c8af504d239da586c37313952bd61f88e7b0e3a2c3473a8e831cee095457a8e7904ca379a586ce7704c22bd46f3471d8e3a39da57ac3f11cf61c740784ae18a2e025a56cc0f11bcd1c761f88e7b07e639f400f8027085a10bc73f8c9d1acd1c6e38d871d12e12ae6293870f2189228e237929904d2039a324c2150c92228a328c11b252105160a28ae088531cb44de8651088617542b884f108512a9e23284068c6319a43878631121905e60238178908b164c293884494d30a1488a478d892e207497c878c9367181c23d8285118600140008f9b2259223e26a92ea8fdb03d43f6480d8b2231d22c0c2851b0247fa267c4cf0b0214fa1a9c6ed06a51f961c983de8fa316dc55e417d957a070c29880ef02fa1e7a3c6c42d103a208492388430b2221aa07dc0fb27bd17b670181dc875f00fc53491e885a702042f684268043008478041f7a602179c977415781b204762348fee8043047478281f71c0a055c6c180c11ce6008478482f1085a3c1c89481e91e1d07de0ab8d83049e013406b928d1e0e047478280211e1210b40fb8eff04d20ebc786411d82ae360c12781f71dfe0b4c06b923308da3f54449809909aa09940c985ab02a6047478181e51d7a0b4440980470fa115b687b812a85a738140fb8eff0086029c4e8884105a6055c6c180211e120304739847b0fca12aa169c1571b060084784908b0ada3c32106c0d70f1907de1068f0503ee203475e420d84c238140ab8d83018203c40fb8ebd02ae360c120802115b23c220fbc2611c0a07dc7828f250f32226c16b8f0d00423c241698f1083ef098470281571b060084784909715b610b4553415782ae38140fb8f0512ae0832403c60d136508360ab8e0503ee3c14236809d00423c2465b8cb3041a10c478388071e1e470c24985e71b9a40cc5328293172a1972403c1f71e0a008478481571c0a420c78688930b5640bc788420d9dfe055c702820d04d23c32106c0211e120834739847b00c600f46588cb5111e49e48c584a9160208a41158841107e1b8c8058fe9016a0ecc09a8787100e18340f2825b0c5a1c6495b488f804215b4784420d82ae38140fb8f05019a2e220fbc1571c0a0084784843303ee3c341068eff075f09541328f02841b055c1308e0483ef2ebc0abc0211e1207dc4e88ba30f9a028c55c81571e0907de01c80a70f1607dc78280211e1210cc0788795104200e41ff91c9108220ac97a8f0b114a3c1c23a80bb111d07de3cc87d302af055c7868af51dfe079401c80a321d2099c96f8ebd041a06cc78184d509ce0b4417781f7075e021c5aa4af582ae098c786415780423c240ab8e7308f6018c21e8f05196e32cc57a8f0712a21e643c889d1112a3fa442080b5147e06f413d91c31e1e181c335925324be16447628f0a95eb008478481571ce611ec6588cb508622bd4420883f108627447f48785230e46da57ac0211e1239cc90487e58b323c420abc0211e12028c0ab8ba313a221043f2890f114a3c3c785859324a51f9678388af0adb19bc788402195ea360c3f28f05004232dc8e980dd049e15b498b47e596b23bfc5868f0d0fca381457a8d8301ba16d4127928517411f9657a8d83018239cc5ac8eff161a3c3409884691fa6013475e8f0f04ca011c0f28fcf1e061f9416887cf03fa16ac2da840b1e092bd60108f0716b23bfc5868f0d15ea3c14217800b202e381440e8fd3041e3c3c245860725da3c2a57ac0211e0e0fac5868f0d15ea12342458f0f1e16181c5878e0527062542587c13101b61e363c68fd495eb2d6477f8b0d1e1a083c70291870f2e406c23284b11e2241942cd820d121a3c2a010c48915ea083c70284651fa239cc99d80dd1b0600845874af589122d6477f8b0d1e1a3c142da820f1c0a2bd46c18077193a013c5d0d0bf1d792bd65ac8eff161a3c34244820f1c0a3c142da80211e1e456c3348f108043008478291291fa6243c6c18af51c09008624483f3196e32cc23285e71b9a206c819865d07ba19840108b950ca92d665ac8f0f17423c1c65b8cb327fd2e865ac8f0f091a09847028b0d1e1a32dc659824325e63c14005842f1b0603747fc80991fde01cc03a816b089a34522b6c0990ada12e25accf11161a3c341308e0525e63c14022866924b6097c7814b0d974209a4702804304d238145ac84891e0e0fac2458f0b161a3c3c133940d1e052ebe1348e0496b32d649284ba184c63bfa5acc0dd1b06035473980db1c0a2c34587d0911e1d2c367f880dd1b06036c7028aff161a2bd47824b0d8c2a123423383f125ce1714595801904ce101c37b906295ff119c7e84af59ce601141f48cb7196603c4219842f1e123c1c9828f0b0a4e121457a8f0d10ef21dc0534af5891a1854886925095b310b46708f0682af292c55c8f051c0a030401684e90072017405387911052055c78388a520ca3c2c23591f5081a164c5d285ab18ea179c78741579c0a03040168a4b15723c1402e81a3196e32cc0ab93211e1e17548dc8a4c957338140228ab9014e47c44e8854f10824bd443592091e163c1c4528e7295733c045258e05086610b401683511e0d2a9e785912b1e0d25d6232840a92df1c6491e4067852a) (q (ReplayFast.packedGroup 6 0x24ec31b87c9109d2eae5d4824f0b7e18dc3014ba987e21ecc1e88b9900860fc46cb83f107e63d5c7ac8475086220522dfc3d104c616fa5cec45b08b20d046c283de930326045498a8f0eb228222dfc0a30f660fc40138b9d17522eac5af859d17664c9c2df81b716f92ece070871d11f12eae3d9801f00622eac288851704952eae1f88713173229aa5d4c027049e1f8a5afcb5f14ce29ac3aa8a62973b028c1f88b7703761c4c4b34b7d92ce257c3aa896296bf2d7c549876115352d7e3ad8757151d2cd650f8a2d0eb6289a517c591102927963d9836713c21d443b189ed255e2792437c7510ec6275c95789ce87a31ecc134886f06a60f42437c01f04d2009c64e845b07e2114436b8c69188247ac69b8b350c6e424465f8c8b054a43fa1e8c3d107e2384a2f7ca2f0ea21d8c54f43d18f660fdc1f983d112e62cd431b86650df221bc328897106221adc2f785f8966b114457a8b5f166a28225afcaf508a22d7c3a18b3514292d7e57a845114222cd615a925095eb2bd43a8875d15452bd654b87471525291e7ed934a945f28543a48a0c9407021c4984981930228443aa8a0c93031d8c3ae8a9a92b31d8c53349458f661c7647e875512010f46013801f193a11641f8803107e63d246cb8f5712760f440db8191037a11247e8871d03f307e45d143d188b20fc4018818f07a2251249dc45907e200c40c9818f0b7d24de22c83f10062064c0d390cb033a3c72458c5ab217d20c61a7817a85e70cf41794817803e009c87647b38f6611442248f47102e0aa425a48179e8e1ecc2248451126e205a26ccfe91052136240bc0270f663d1c87f88b1102e20c4078842f1b4524de06e84b4925723cc3208904902f0fcc7b547b39ee624ac3d947c98fc606ea3d9c81707e20fcc70f8f6b1ec21ecc3e4871c92573dcc1f888b11ec2431c3c888291e8e0fcc7b5845b08a2030405d8da31efe4c842ea8a469163387c40bc81711623dca45ec449003e02c4134929e90330cf440c45538aa627d2458c8b11e8d22e63cf91770f4122c6224845101b612d243fd10313e920c61f88f60902f3d1c1348f47093a009c1f98f6b1efa205c74392fd01763dfa40bc831050a3dfc1f88f610f660fcc7b58f4708b61144856881d202e205a418c3f11ec21ecc7a39155102f098479b47f18db20c5418c86d712551f7e224801f072602c23d9c3f107e63dac2168f608f0719ac8f0477f8b264c0a39fc499013e14dc49b44bd860e12f2390c28516bd1a76337866d1f45194630a848d0cc515362cc8baa89e700fc219887089bf149c2ca924287ab11dca0243a98a4e068c91e43a783463f621bad31d0ab50dce57a846b0815092e0958b0f21dd08ee06b8373049608ec51d898c86e7014c96e4343868620c21b4c6f30e410d7e379839720c50d4e06881bf19b5068676681a11c250cc683f8331034a37d2198d07f1c210cb6050807326cd0b562bf859c84630ee41db80c682b312fc0ac87b309bd038e16a8231166a0d04198839507260e0c1c68c1116fa2f3c5de81050d5a1fc40718353173a0ee481d8afc85e70edc15583e285ab0d9419842318a2e30041188bbd0d3a2df428a854f17f108c6118851718020d0428a83df17f2153c5be854d072e3042118c2d517520c8c28b8c01076e0ee41da8bb3173a2f3c10885150a1e08c45fc8bfb246e1b4c92b42d59816145c60083410a2a17dc2fa850f17f2300c6028bfb05aa24ec1f142d5876e0ee45d98b9d10fe4b2a118c135027a2cd42878bfa8237046c6078bdd18161d8c17992c682372f74607823116fa046c6088369179e19945d983a70df20d944ac835f102e300a118cc0f17ba046c6088365065a2564118918f177a0d9c5e786650df22ecc1af8c0305aa2ea460584f311621dfc57e92cb1f9a301407f821906860cb427988b311962bf492e808f056607c4129435f8c6e280a118cc0f17ba2cd41188bcf06ce2ef41d2836506be3f3457e435f92b20cb40918bf9269a481a118c365023630444ac86f923962e741af8bbd02ba08c45d4435f823630441b29123117641248c6906317f1046e1b2832d0eb20dd41b9836b16fa2ef45e7811b166a08c45d483370fbe080c091904117f21a14903835f11762e7482483d484630d9419683a918061b1c10582ef02462fe490388bb117a41243c1823117661cfc5ce83d5826a26021d4c32d259222f43c1823117661cfc1d44231874e0f5208dc2c5146228bc19c811b0ca244c43ef81f1041207fc6018ba9027e4b240b688b9010a1f6c8d48231180a2ecc1de8c7e87530ea45ce473f8cca1cfc608837516f90bce45e878305e505761cd815c8e7f0e2439f47df840649b2198d20f15f90b565de8c0f05aa303c7338bbc85ab0b5460881f506620d9c5e7866517664aec3ef88bd259225663b18c0a902f0cb41ea881709e524ee15b8afc8d530c943544911a1e20322356c3250d59041e0858107122105c60b88020909f24ec4a081f512b110e621c8ecc8d531aa44274c85809646ca63fc6d904420c7263cc65d0442198a636c46b0811317e30a865c98a3148c28d86e52721313623291c6989311b40658fe098773c9c7a18ec91bf200823d5c3250f5530c602989dc98571b6c9cf4831842e20c25d8c043175f11ec6534ba1982e30643ac8bde972b19b47a34b2381fe1354591879b0a45) (ReplayFast.packedGroup 6 0x42c50881ed0d7a41140c782f70aa227f22a9d2c3025907b60a88371021628440f180ff032604e43d983f707e20fd40f683a1208a1aec2a9437183c604e4484410b82720fc449d80ff0326007c426803103c6222c28a812d07e2274c522837102163ba42a78a6b049617ba445c9e5111524ee7ae870f0f65222e07f8193109a007c018812507e224c44e981051d9921360f180ff03261ecc22c83f707ea00c435e9045031e0bdc3fbc9550eba1d7c53146af8e4e09ac3cd42f783c603fc0c9801f0062145c28881270e4e1e6c13582f683c71ecc0a881e31301092e22c8031031e280c0c541e383c6092c09c92b284971fdc07f8193003e00c409686c102a204e43d9871f136e1bcc357824b13f91fde07f81930272116401887250716063c4c846b187e210e413283f103323c5a2f7c3f10872099477041e38f6603fc0a88a0d0d62064c09c83f107ea1c940f186c109de0e6c4db41e382721c943d980ff02a22a3c2f78d870d860e2c0c9801f006204b41f8819308b200c40c781e28d631ac4533439987321d9c3a88a708fe71ac44ac8a628d631d9c3b28a8e8d5f1abc538874d14cd1abe3b28753153d0e6654b875314c5092e3a58a1481ff222c0a8813901fe279449d8a1081ff27944458139127603fc0a8815993021eca07fc88b128203fc0ac839921dd056607f87b307e2007c01883f313a605642fa8a93150e28b43b38a6b0a2e144428589310496291452b8109082a3bba0acc9d30272048c53e899703ea0fc4795412387ee0fc44a240ff8f660fdc1f8801f07ea009c07f820b0bee1ae44e9899715ea2a4c822876713d229ac1b3851710de025c6dc825f1b5503fe0f88a7d01fe274c358812314d6144452285171262381c3fb884d0a161fcc52b4123929e1eca07fc7b30732080c3cd9283132e03fc0918329148a1abc0ac895594d6253e3b38a9282b324c4285886f02b2295a4a2c6b90ba52506445813912770e7c392488b82a204e43d989491276258c445875f0ea6259c4b589098d6e361a445c1390f660fc4445899312cd222e44589411276258c35e8151129204e43d98d8712d61d444af488b92aa24ec4b18151129204e43d9845b08920fc400f83f508a200c41668945121204944f289670e4a1adc277871f1b0e253c4c1896b02121d447788ec10a5a1564430860d1115279609c87b307e2264e3878f5c928b24ec28b8962927705444a487b30ec6257a3dbca8f152e1d04549471d8e4a1c121e8c6bb17210e3e288812685ef0fc421c415182a2199438e415182a20e5409c872502a304e43d983f105ee0cd40a889e50a661eda0a8c2f7066a0b1438e845b08b21124019802708a200c41e886d50d7a25c44c989cd173a12c47e88b81056e0f641c0838f0a2e142c0c7870503b6290c0a88a1287a31c7415a894485ef1ecc17b83d10e3914ce22d8451076f0edc29942f785ee24ec38e82b51325290e4e6935a92770d0436a81390f66116c22c83f11a622e6449d859d0dca25c45ce83850e0a1cc44f2c9e50cde19a47db49e59f6a19b47dd493b8f6629ac3a18a7107761f9217bc93b05ee1ecc5af89b7148524ee38e8a2f0f6624ec00f8031148e04b428a8b7d13ca2d7a523c71d145e1ecc1f88a430872259c3ad851712a924ee38e8a2f02721ecc1f8801f0062049452182f70872259c4a089090eb62554288894f02121c3c77842f786821b5422d84590892114417b88ff130624ea521c71d145e1ecc1f88b7f16f928be224801f056a02c2501c57f0e7527961f88439136f007c01881250a2604b24c9c44908a212d24c8c3f103c524ee3728970926f28443d98981141217c43ad8a0513fa105428589f890df280c516484f86664cf209cc1390e3b0fc479d45bf8e3a16fc4cb471d931e0cf450445bf8eaa264a1f3c6d70de625c21e8c2b50e3904e61338138854f17bc54b8a8f0e9a282209cc7b308b60fc422883d102720c2418a86d50dae34cc8f58d370cda2a5c547874d07be282209cc3f107a204e415382691c750a9e09c845b0892098c3d983f104d238d41f38639054e16fc332c2b511f116fe5498981141243bc58642a787e20fcc71c845b003e009c228866d1c820a9c4c085f10bee198415480951aae10c447142a787e219b4720845b08a20a9c15a86610be21c721f3c3f102721ecc1e882691c6a098c7118d3108a218dc2cc83e70cda39042df82a70562452c82686b70c0516fe1f88e351c46116c228884f0b7e0b446fd886f0cc6199415289e5130e07d4500486f88b2007c01886f312e6418c4f2812d148e27f2427c7b3132243bc37985ee8b7f1ecc43789b687cf1ecc53b83e7141216fc547874d152e1bcc4b9899113ca272a2dfd0ef0d6e272c4b886f913c90f9e15892b9131e07d44e5413987a21ecc2df8f4d07e20fcc7d3847504c63e0c0218459004e00c40f281390e0e24dc05585990f321e5c3bc901b12da15649378f4f08863c7412d932706963a640c8806b037a434209cc3f11e9a0fcc7d3847508b611241318f83008618e42d58139159a28bc59a413983ca010c1f883f31f4e34ac69483e7010a030474c806b014e3f7c3cc87910fa63fa43b581fd14f244dc09c832304fa0a0486f45bf87e2098c2df8f2a8f9300e4218895113a2290a2dfcba9049e0fc41e88d310b7e028c1318027175643bc35b89710df2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaac51640c9821217d451186d1068a289c01980ad145a145c48c87b30bee142c3a88a21143627c409b82b705e603241f189a313760e8c10a8649057a1eaa084c109070302b4516410987be28ac51385910066116c00f84510062145c48c87b30a220e041558a310ea227c41a080c9170226ec09586631346042432282b51dcd0aae35b82aa87bf1b743018a270f6602b43a48a2d14620f4635f82ab81a20f9a119ca4114560fec53d40338f660aac0198233003e00c41ef88df11f2236c1e8876311fa144435b851711ce0f9c466812b0212326a268c39f136d0f7e11982c50d860f9c1e8c7b30066237c47c875112090eae16286c30d3d0e9636a8eb487331bcc3da42ab85561eca1cbc3ab074a27b21afc7f313fa28343b08a0885570aac47741e383c60e644fe42ab8066237c3b388f8806708cc01982a1872a0f82019c2ab00661ecc15088ee855703fc068823307a21b041f38904806700cc47382ab04660fc41fa86c109de26dc1c8892f25710aae119801f00620e5c3d984d1055622f4370919724360f7c095834106be241447e874911f11b861cb8459076a0ee49a545338e9e1eca1e8c03311cd0bde36083e6855708cc1cb84d1117a06ea064c39112ee4ae417b83e104c61342019c23307ee00cc00f83f5004e00c43d982ab0dae1bcc06488ed11f20f443b0869f0d6e23f2064c23305563f6c46991a711d604f41dd91890abe1bcc36b80c907ee0fd41e8869f0d6e236447e43d181a203fa155c0ff0f66032411384d508b611441f98905055623bc47c874911fa145c370850b119a0f4447188eb010e17c432e88f3125608d2155c7b305431d3c47c40c989aa08cc46b80c90542241447c87b301fe1d2447e85f707a1032646b84d50a66032419e83e28193116c22882ab0cc217cc064479d8b0a3d022a1c5430ff505460a880ad14210bfe05682ff15451b8600f802701291ae638c8e1083c716440f146b1807e4892151c3eb05450db60608d9486670ccc9604325864a0db2356c75117e51a9e13291168d3701141ff46858b9a2722332c6a70dc1193e2469146852f01549aa41eb852e07aa169c49305a50a861dd82a0815b1c1c05645ef887644ca086c2c5021916fe335864e8aa70c546254551807e48a227bc8bf27b512fe7f39164887301046db4393917e277a1c7c4751449003e0cd800e8653010c9e542d587d62142119c0ad120105660c78a4a815b02b40ac82ff02a21ecc1fb83f305aa0eec1c78a2b07260f8c19e833f0b7e24b40438233177626ba119c0ad02b21ecc17f82d507760f8c19a89cf067e24b40a8833d0b7e0c7c1f08365042208cc3ec929f11960ca44b14393871e056415a80ad11f90e3e0ac87b30eaa19943d9875502b20bfc05682d507760f841f18365067e0cd449489cb233622cc1c988cb16fa0ca608286ac85ab2a7c3aa8a9681c71a1427740c987a203fa056c38f0a2205641a086d505fe03fc0568b9d07be0c2c1dd89710d720dc2056c38f0a22056417f80ff015a0ca407183711492275c2fb85f10a16145c4cd8a8b14b624d41918550815b05641a0898b019228bc05687de819305641a0898b0892114406482b5096903260ac838f0682262c07f8439097e1444064826704be048c1e840c982b20d041c7802708a22e0407082d5019112fe00f802715c110e628880ff0bee0adc1e8c8f111c60fec473438f88720f443d9815905fe0e3c1a083bb07be10e428a838d003e00c43f2812488731ecc59a815906820bfc1c7898b07760f7c133843904be048a21cc0ff0f66042c3ad8139827228d20f6c1c3004105660ac815101fe1ecc504875b13fa1444285851713ea27e448a89f107f612fc09b8a010bee17c449b8987140a13dc197821303da214a1c7ca970eb629c217fc7b30e560bfc3db87490e862a6a17fc72b0f660bfc1c7851108720ca42a989d301fe142c28b8a57145a24c41fd832514fa17dc2f889970aa22a1a194c511058a0ca22a9c7b30e860e3c288843901fe272c285851714a2289c494810b064a17dc2f8898f150a154604384150d3510e6522874314790e3e1c787430e8a298a1c7ca930e9e29aa1c0ca1f0a222862194c6d508b6116400f80310a2e1af44b88705076a0e048cb81270f350bfe0a887b314221d0c50441518f6605443958af482a31ecc1e5898102a22a8c3d983f707ea0bfc2fb86b90be2265c8228a870fee0ca410989e90da2142c28b82bf074a295c49881370f3a1f5c437823285ff054407f87b314fa1fdc51683fb0a2229120a8c7b30fee054428882ff0f661d7407f810b144d0bfe3d9875d07ee0fd42fb86b90be2145c57a8a3d131e24a4542850b208a0ca4368821314a2278425f8137057e0e9417f885509ee1054513437194622a041fd8a4883db1f6c95e41518f660f2c4c0413987f62972085ca7707f628f2083c107137e041448e40ff8f66042c07f8af501fe054409c87b307e2264c50841e3873228543a78a0881ff078c35b81ed01fe064c09c845b08920fc422887250e3e260c21c82650d623b820f6c1ed03c603fc0c9801f0062154a0f6c139256607b217bc01f0062145c1c741ed8f66042c57a81e30daa0b1435e8971021603fc0c9815102721ecc22d844907e2114450a8a110e8a27f417b8f5d13061c444e3410b83c603fc0c9815108b20fdc1fa803106e2) (ReplayFast.packedGroup 6 0x450440382830de219e21afd2fb1ee90d1608882bf068a255c7934345886212741a28f3b1e8614bc6e7930d1cee3d1436f878d1e810d1624e8f3b1e8614bc73b9393007e3334664843104fa22ba19bd3ab26610afe08882bf066e021424e80e9086217146678e0f08d604ec87492df20e23b240d18ab703760cee1cf8638866f044415f8e0f1e764e647d2432b807200fc70942bfa1060afc0888135007a18ec034847508623cec1958841107e210c22b88290f0a0ffc99086090d620234453813704561db2195d399094d0afe8418f3b02220afc5ca8f4485ff1eec01042bf886e3714420883f10861b4422b88290f0a3d1466485ef228104d61368f268223044470a82bf1e5a04d47b3918713a221041768f6a85e7069c50742ed8cde1c3c2cc894d095504d609a8f570222385417982ed05ef4ff443141358222385421982bf1e5a22b47b38f3d04ce25447a5879713a2069c343901b10820be47b54111813a0bcc79e82bf1e5a00f4673813b05ee3d5c44992330b56135427492fb1d9e3d942c981350a4e155c430885d0fa61eb413281111e950b1e00f8059237211b404e829509360b1c23142fd8c1a079437187cd201618bc57981fc826b06941328f4a802b018c23d803d24f22c04254918b045208ac420883f0dc6402c7f480b5026a0ecc3c381e50c1a182c316862b0dda1aac2d7887307da00542638ffc85ef0bdc7b38f3d057e3cb4219826504aa3d2a17bc2691e790bce7b48f3d057a39f403182bf0b023cb2176c5c50c2a11ac87492df1656102c76784d50e0e00640d18c890ab63d94174c52523bd0b1e236805921f21bf433142bf9e7a0afc7ab8433058e385400582631ecd081e29182070a410b1e1308f3c84fb018c23d883f10863fa43c280b7016a47a4864828104fa04d446a42bf9e7a255c15f42c589520b0e42086e3100d0afe70a82631ece0afc160c66f1ed50afe4a887991136370c3878f6a857b127405d82bd019a0afc7ab826108da09a41328f2d1ece3d2c8a281e527ca220c44390230f9e3b74409834f1d9e4a6401042bf857a127405d826104d23cb48cf8f66857b18ec24e858d0176254415bc9d110821a5c7b542ab818216a46d042a1803e03d402e8034846b0b04161876a84471b2419b82ec843b070c242819d21a1081e36289b083c70bf493f9191186217cc284926a82bb123c8a9411185a204444094151807e10020a5cf930a5e3a4a0a0c01f01ea015487e818b223a078431a8141029642e4174812482271d1c3a68b1a821f044c001810e827318d477a81e082470cdc103916882170fec0054107803e0874111803481ff007c4ce925906b503260ee8910815b1354553409791d20082019c3870241007e07f801f02b900c623a886b22ba1072013c7af107d007e09c803124aa1adc0188d87006600c422d801f004e11441f987b303c6145c288850b0192041c2f885f70246197404b81f1021602b44c38915141227e450280870c8208d2056c6cf0ea20e5c4f0892914a22a144c782bf0159042e50a89ed14b624d44cd8a8b072e0afc36980ad810e0cac09b821311a246a2018c13901a20adc018813901a21adc1f385110f6618dc0834031806211448a34033858e1be436a86b712e100c609c8151006204e4019839f241e042c05686370e49042e1cf87b30a22418c37981e2815b00cc1cf920f02721adc3d980d107ce041a018c0d1006204e40ae86b707ce02b4085812304be0a82085c7b302720e540f18511020f032443f810b0ea20dc2056c15d0e4a00c606887b30272057435b80ad0daa032422c83f7003e0fd401883f30d3e0f9c38d86f9031e0adc0f185170a22049415e82ab020e10b4761819f1dd50af64af89490ea225aa15bc6d50e36483c019415d827205460a88032815b04e401980ad02a30bfc0a882b50cf902b609c80ad25660b1436a80330e3643bc136826301d102b609c86d5058a0fdc1fa86bd0d3e00cc0ae82b716f60af405686f307221ecc40b851703c502b609c86d5058a0fdc1fa86bd0d3e116c2288449057a260c0ae82b7015a0bcc0b38a4a85e700cc5bd8816815b02b44b342bd82ba00cc15b8b7b02721af419d8027208241b43cd42b782721b5416282b70e360af215bc0270f360f4c3f1415d803e04e401382b7012e0f4c0ae82bd871a054215bc13902ce1aba155c9e71e990a9e12185d2854300cc1358b50827304e401987b305fe0a9c15582b705410aae09c87b300660a9c17f845b08a20fcc1ca83e1055e198c272839282e310cc2178f62827305c409c86030066054415583bb056e0f8a155c151067a180a125c24b085e10b46e9424b9b9610cc7df423393e6180a09cc6d707e20fd437982ab049604e4360872309a213ba09cc7b3027205c4064810b0ec608ca125c13907960d7c3d941398272092a155c3f707ea0eaa125c1710466034417b41398de605c406480d105ee042c43f83bb0f661d8409c91a50a3e0e5490d417187a20aac0b88150845b023c94a41718066483c056803307760ad494f8383097a259c12589e902e208b44be42ab96be1eca084c1410a4103260648a1f07020aac51380d102110aae51880c9143e14cc513410987ce1ecc35b87611455032651380c91456042451887490f6504265138109019228ac01987b30ec627c415b833d131503260648a31015a)) (q (ReplayFast.packedGroup 6 0x8ac3bc8829046a0dc215ec11104260854046803d1c3e10c433784ad0e1e49dc6e28841044e17543718a370bf90a2670982bf2619091601e8431051211d42188244851311d470985b507ce4cc2122c43d072e320a09ec08d042a084c088843105120af4122843106524bdc62d8c570279091601e84750862091470e42bd9d0a0ca46f34289811a0cda122c38d1905072636f8f4e811b0a0c1228215042604441448265057a0b1c0e4863b0862023425692f507063de2046c03d00d20fac41f823501190e0e218813b095a027468792fa839318ec04e84310276335466b8cd103922272163c2bd0c7610c463e8e79011a320404e813b25ea4bec74042bd807a11d421882bd1cf616d43869330857b18ec21882bd007a11d4218930d0b6a1e3436f93310cde3de215eccdd19b2072415e42898506091410a821302220a541328289058e0bf636c8c4e851318ec218828919b23d2404682bd895a3d82144c621007a11d4218849d261a16d440e933110524c842ea8a4d0c0a0eb438c84d2848b0854109803d05060444034847508620fac15e82fd0cd64bdc2eb87d524ee3714420883f10861aac2d7822904561b4441487850c12022c09b838323160b5411a8289098a09121c1c66b07050bf62188d011a0a3a141c68014857b08541098283022210c415e80cd1a020e447af846d1faa09947a9808d25ea3ddc83286a70369023601e806908ea10c41f58841107e210c7fe82fd10521e14294852b0b664c842cf808c872309541328f52857f1e3436f8e18842b08541098111057e386c01e847508624e3440a42bf842a084c141811100d210c415f85c507a218ec30a826716560e8c1f9839107a61f844a8909f0f22089c1d590ad0cae0e642fd43f3807a11d42188de7102a166474343d18506084c0888069066e0f44133858100d210c470e909f20ee089c6168a1687a300f423a84311d0a379c641866d1d0d0cde109803d0506044423a8431093a0af42c683d110290afe14182150426044421882bf0c7618541d1833707220f4c2c987e101e23d6a1e9c03d08ea10c440a920918b6315c0e4439188ea10c424b90ad0f2220fc1c843a388ea10c459285d5264220ac41689d110860e464a884a70b32387a1afcb991ec10afe10a8213050604440348431057e0cdc2c08e1d01e23d7a19bcde701e239ea15fc2150506044424e82bd0b1a0f4c7af4101807a210441f884308ae1e141ff83fd011a07cc080428792fe3a0209ec03d08ea10c41f58841107e3fa441484d914f244dc990860924ee0a1c3238289027a08ac3ff92d307f5085604e821305060444218813b066e0afc31d826919fe33f467c83911d06072497a835e839300f4034847508620fac420883f10863fa4414878514f244dc9908609011a08541d9813d04561ea440187c71102176c2d087ff23ae14b40e4439184d233fc163433782220a0c109847508620afc1348f5d066e0e447418cfd007a01a423a8431108220fc42184571fd220a43c28a79226e4c84304808d0116085409e822b07e50cde67f84750862033424d8a91018a09947a8833707234e342534337827620fc42b84bf0dd227fc01042bf82220a0c1098337057e0e8a19bc09d007a01a4218813b1b8a22bc93b85d5108220fc42182270456115c3c2808b07220cdc1348cff25f648cc30085110fba2ff219bc63b086211d44148609026e0cdc1fbc2691eb90e46457883f1fd20fdc1c843fb8f5214b48f743f7893a420c1facf7b0176448474143f39eba33e474192d914f244dc5cd87b0872310c423a88af107e20a4304806910861e1404581371fd2210422b8dc50da249dc1f5849d046a0e4405d9121228217bc73d4391866e3d7a1c1c6e3100e099473c43458e6241ba109c213068a0e0c14185cd048604441c881110506098c1f985cd048617f42ea8b111c3d0fce23a84311c3617343e58f7d1daa166440243f1a242379a1c8cd1305750e0e1a281111982331470683830f9239d21c1c3451c1a0a0c08882bd1e6a0e44799832f07050e464178b24868b084c1418111068a255c799832f07210eae0348fe9105247fc43c9320858f04ec16343919e6622bc42086e304ca201c7944345a106084e1c883ab1eba0e5c1c882131c260cac1a2811087570e4414182631e550e4610983ab07210f7e880891087230a0c195811107be22241c883e78cde387a1c8c60d08ea10c41f588af272a21041c884f487bf386c9c68fa487570eac131828287a73e941e8c5991efd0eae109832b0506044403484311c1a10f40788f33057a3cd459285d5264200c441589d108ae2e8c2a783fc87471ad47bd43978cde3d82109c11105060afc109439188ae45d47fe438d8cde3dfa109c2611e663cac109832f8cde3cda109c475007e10c44578dc524ee4cc44208847107e210c10985b108ae2194414878520aa18243588f37026e0cbc38785990ed20cdc39684f4857f09a4141c111057e0a0c7078f4327260e0e01c834588624562141c2bf02220d147a1939305050e06667809d0276127497d8aca85070a0c6668cc9007a01a423a843124ee22bc00a82290456210441f8843201620a41b8c7850c12022c09b81e50c1a450c6314283999a332401e806908ea10c41f592f70cd6210441f884324ee20a49bb8785045208ac304808b026e402c37185b91dba) (q (ReplayFast.packedGroup 6 0x234088826104d209940c38f2d1ece3d2c15f80211df6043c7674187836a0dc4088808d0196084c0e481870e321834236813b049e212c85885ab0b9216f445f862f11063fa489b8a79037a09ec9ef82b9076a08ea0c3c371011a04440c38265039204ec66b8265009a09a4236809d109608ec87c827306b21ccc3928c288427099413482611ea23ccc0e48efb1daa043e1688fd5032611b4127884b013248cc2d5815309aa2584394810e839311b4833820c830f032c03581b506e20444134808d04ca0984236847b022a061c38c860d057e008477d83831dae3cd4109884a830f0ca479441159e6616047bd41119e7a06d40468fd508da032c088826f1fc209ac0d68c3a8223044415d808c82230e64046c08d04ca06d41b8808d04d204447b38f571e961c641308f2d0b6a18343178887194a1f3c4b08ece822302341328111036a0dc404682690196061c7a48f5d0e32072400f8f4919be0134134813b2006093c1968ca525ba026476682930572098408a8f2b0e4a49ea0e4cf4907d60b1a0c3c371019602340888187085a11ec0e482611e520cbc16241c9885a4c341a282550391061e2168269030e0984799804b057a0a720c3c2691ea210b401089a70a5a061c7be4111811a032c0888f571ed209941348f6701963d2c38c906104c23cb2163c47b18860082088c265022107be42081ee822309a40888f491eba0e0c7af411184d210b4088836f1ea609541308f34822312747bd83f50c1e0a143cf900b207e0984799408d9e7a0234065834d1e75023679e808d1e763ce419b8f42811b3cf41b8826f0196023479d82c71e720444010408d819601ac310808d0b023d12065c371036a032c73e83eb08ea0e44236838104c209a41328e751d0639e40f28c430c1a282c38c80210c5e3bec4438e5d0f9e204a1ccd08b06e10e460658e7d0702099473d842d04d23a0c23a8e790e1a0b121c0c0cb1ced0dc6065808b1ace36641c08da106e2364c13482651b3e0e646ca43719b2e364c1b88d668703364c13282690722367a1b8c3710f7106d60da8265036a035c0458d990196359c6ca83811b3e0dc46cb83911b420e6638c8c39013a04ec30688930b564bec3178d9d25da220a1c8cd95070719ac890877d100d0dc61c18da106e209846c84371885a4c341a28370870710b41b7438184d206d21b8c6df1b390dbe890884925ed0ca62c08f52836b032c24e80e7036a3cf473b8329069a3cec1378f430c1a4e4c23a846d0702212c25585ab24950d361378f43069a00843069393085a11d41f58437272a210441f8f4108ae3fa429c9089226e4d14764434d885a09bc7a1847507d614b47fe8841095a3d1a1a2c42d0f1a4c32194c0cb1cee3cf47a2826f1e860ca44ab8a691e4d06d6065849d01ce06d416382bb1e72032c24e80e7036a0b1c7a18f3d1e760cde9c982c3086d0ca679e8f3b085a032c73b806b0f063d12163d08b003e11bc0658e771e7a01ac24e8f3b085a0b1c30a90cd15963d04981886b00621b7c0de883f0baa42247f48ec914f24d3c8b8827b12e6460a163cf45058e1a5c7a342c79e8a3cf406591251ced0af6216878d0dbe3dd214ed08907fa0a7476a42a389ba155a14ec4d502ce0a5a0f7c6971ec106d6065849d01ce00840da908b1e7a0fac7a18f3908ea310a0dac02101963cf473b8f391e7614b40cf842d1e8e061e3898599134a4822088c1111e82067c1a7801f0c2a027424b846f08c614dc29a842d199e04ec20990ad13de202c41f8f470e0e0dec21b876710d504460e1877e8197022c06580c1019a127415592fd002e09a46cf8a91052a366408882651b29044630681bd08ea0fac24d8c430e3200840e88d9d0a4e164c8eb92ed10ce21642ba85590e56064c1b786628197044411a91ab04f642340de849b12b601c40f780cb1faa064c0628187189209bc13581ad004214b40da829d1d9e3cb482d89eb18c50a761f58475224d06d609d8cff1319061e0888235019607bc0da8187057506d60f780cb1faa06d40f7846d20ce08d2139c01f255219d20f7c49d03de09bc14e41ef822208d4065813b093a3cec571877108de07bc0c3c01f211a11bc33b8187242d07be00f91ab0936256c026908d018a027490b8273036a18548f589a104a244040f7883c8223032c1518111046a0af479e42bf8882310a15ec3eb1faa064c7a282bd004240c40d68f41249a3ce215ec46d1416259215dc95704e50a8e24e81110c420a762978f3a822308d40888283a1163d0a122d08b1ef508d60458d928223032c0458f3d1b26044409ac42d1e7504461f5849d02223d0c79d813515963d049d8886a822301c40268f7b02223d7c237826f242e3d4c0c9937101263b5c0a982d11865032e04580cb1b250856126834c80cf173403342138b5604f69b08960826b11bc7a28499026a09bc0588f39032604f414e8020827b183c296834f0f8a0a8a09ac01700aa4994313937282233cd41368f7a811b04d47a1408b842a084c01e8283022201a423a8431011a04f41228235057a461c15d8c83213e20543c887950baa19bc11387850116054c2188475105218242788591027617f428d88bf1d0e16f41d583450fb90af62188c5b18ae379c1f38014846b04441098215027a18ec01e806908ea10c41f580b3057a461c15d909f0f321e443ca86d10452) (ReplayFast.packedGroup 6 0x6441c481ba84b7014c3e584e902ce16ac2b64019811600c4019801904c6367c0bc84750b9a1f2c6178da31aee19bc9314019806205e40458d9100320452109c1bd0e5d0066021847507d6079405387990f221e5c3bc901b00321834631860b0ff60d2c292827b04b6359c035821301d61daa12dd2ed0a5a36748dd80208033367c874801882f300cc018808d0116354412781790b9a241c30186bb2116386c3e586e90a22145470f8dd50cde166438782eb0736306211dc29305720f6413c4179811a00c4045811500663544706908b1c3603046f3806b18ba11d41f5813b03ca08ec6fa804702f2008400f85ab25520f9c30681e500d60fac3158777110603ac109401f80a646e4127884b120e17f4301844709ce13842f485e10b4a1ba434f801f063a01b439986628477422c70d860d0182379c12784750f96419c3f185ab0896008c109888307ce18aa109c3eb1fd2408c3fd913704b614b40de817586960d6208ac2130066022c24e82ab006204540ba85cd0f9608ec4d98f7f1dae18341afc66f087108ee74281a1812e3a1a0bac115042600cc045849d05560684035847507d608ec02191870f321e440f2860d0ef23fa43b5825b0ff644dc0758175069614940de83598322008211dc9b31e690686742823b1ce9045601881a10426422c23a8f7b022a17343e58f7d19523b5208ac0310342422c019808b093a0aac741806b02290cde2cc933e85d316047994213811a3874019808b093a0aac1f88e1f1fd220fc34b41a18066022c24e82ab011a35446b38da1034226cc6cf41a180d6022c01982630b023642019c3371cee06840458d930062422c7a1813b199e084c24e808d01ca00cc793804327324e4c5d74019a11611ac30a85c525be35dc205863909aa068c64480190e0e3674174855a869b0a2429f43458086010476343378116364c038803100a604ec109849b199e068419b8809049217340f589c126b2135442593190a12144c7648c8908964b541e3879c866f0cdc0d084751e4e461c4e8884127324e4c25543378426027c0d08031011604ec6c98ccf1e86014c1b98c6d21d23d0411ac4d519123b22109c1a1046a084c73b832d93663d1200fc01f06590cbe00f873e8653007c31942f1803e414a163c01f1079086e00f821a829f007c0a7413f803e04fa162c01f0ced0af600f90cc8403007c10042bb803e195214ec01f123d0a2600f86f68507007c86e4273803e401212ac01f08c500d600f8034846b084c7a2808b0342364c038823b1e4e181c335847526b23b240209263046a3c9211dc6070cd6010c8c389270f2227448d09218846b249c56b8790842700c404582831b2507be0ce8020824306ec55f40338b9a2a341248ff319e2212c483921308961134090803306720e6c51d906f0e661c120b9ce1f012f50044428696806311d40458031012e07bc4448d97018239ec0b98889108211d4109417393a205cc7928ecc8427244c1cb84aa83df00c404b8f3b0c42127429792111ced05ce0b987ed0041025e018808d011612746a886a31c1e025c12f81ee812f0234018849d0d46384c0458d511c1e025c0f7860d048218845718de71c3e3844310847507d619bc388862d1106226c41487fb108e1bbc9058525094a0f542ea84f10b22386424b860118120da42c241ef812e1274709862115c6379c1448e0c812f384c70e849d0c422b8c1b78de68063022c24e81ef012e00c41098f5c8063025c1338030826b424c010409783de02340458d93026a3cec84b8ec9009e059c9cc886b1082274422b91af21f6064c514809683df00c40468e1b04ce0682025c66d1c3d00c6018804b1eba098c79d408f93a207ba025c031011a022c24e808f0096098c109cd9f15c627620e4c4570d35012e6c9804b085a0722025c49d0492012c07292848393425c764408f8062023470d81a1011a022c6a8808f10ea38740608de71bea0cc426e842d108a084c70c41a1811a383a047c263011a022c6a8849d011e03943f7408f811602346a8804b80e24d62018c1c9011e022c6cb80c11cf602347098f491e5600c40d082fb08ea328c03590d1037a1e5c80d8799101e3b3416881bb009608d42518f610e263594937837d1eb600841a591a28393023c018808d011607246a88e1b1c1a03046f38df5085a11d419884dd21123214422881d09b238641098e1c811f023c79d4235893a0d7c99f408f8062023411d8f27046a06ec83f842d027646bc8fd83cf071e2744420886b0b2213542d58ab713c61c9c5aa83e103ea2d8c5a78767011e2c8c76c423b9c2237d4216833109ba4224411901b0a9a387a0dac0c700f20f1c0ee4031836a11d41f5808d011600c47098cdd19b2365c7958f5d1e92030402181a71cf60bec03587910f2e43447f4901b037a29e413d804b0b0242147af823b094609547ad852725da3f646b285570c26184438b867109864f5a12acf49092e452c7b089730e264b149378020847712741af8bae8097127423a835f102900c604681b5011607246a88e1b1c1a03046f3806b009610b42c08e1d049e084c3f08e1900621b7c2ea8aa107fd084e30a842d092e387c8568599107e21aa0e4c1c9085a0bc20e4c42d08ea022c617881e836b02341384187849e169c04c413d8c1a04f2088c2551e69032e2db9092811b06d41b880cb08f6)))) (q (q (ReplayFast.packedGroup 6 0x8ac11481f30edd0fee2f680c287a7422c7c743b3a25200621acd1290515002600490d085571694215428b803208460188f6283733bdc42f82a2832f164c29389a924bd060623b847b1d4505ee2ca85271b1904562238453219618e2079c74d171d032e36386028063129c134803104c6129a023c2db23f900c6253826700620dcc70b4031808e33ac065861516561714235906525be06ec205801b003a432c018853d23da41ba065c3730196011c253818101e604540bd40f3852a0744079418186e6032c253811502f62c942ea818100d2366a0c0c3731e9a069c277879720361e447b6882908fa10747a681a71aca3ee42178d9a82f73a741808d70822b030473f40cb808e0dcc30a80cb165617142358f4d034e0284310906507a606ec20587970036406c8658ed108a61312065c3731e9a011c0d384ef0f223fa489b8a79037a09ec06580f3892e14e41fd914a81970dcc7ac8f6d06e626547b9404780420dcc70b84a70c2a032c24b91eb06e63d344f381b7008e33ac310863b01e639fc14a8b252296178439889c502f6171402e847481e70dcc7a68615016603cc235908b0b8a2cac02e80e1081e233c27682aa81e7185424b91eb19d60dcc27787911eb203cc9e2911304f604546cd40cb836e011c1b98e1706e63d344f384a70c2a188431d80cb1cfe027c14a849b229627140bd846b0b8a2cac02e90a7081e0a24265417b86e6084427740cb86e6032c7b64047894e0dcc7a683eb02f6389c6ff8181008e030429681971ab505ee253856f0516125c0dc83731e9a188431d83d30f321e443bc8fe707660d6414a914b138a05ea1d9c37307d601ac79784a51da10d666578e68851715bc0dc84a706e618ec1ac84d1052a126c8a589c51c2e0dcc7a6862107a608463cc87910ef205ee7f3834f278a05ec5b08ab3076619cc159889716961fac108828a89df431c05580431f0903ce30a849723d633ac1b980f3215a366c2178f5883030fac7138dff030237b21e9d0c701562e8c651804300820f4a268c3731e9a13441acc3731e9a0fac035835900d60dcc7a683eb0336032c7c58b5b1df1032e0658917000641f2268cded1d5639a429884d086b3389c7268dff0a620d62272c6e50a3d136622989210cc5134e704858489a30d3c8e2411580e60452079cfe9226e06f453c827b00d612044148615092e19848a585d50bd21cd421088ab09e203ca263c52723b616547a344c583462cac85387070a4a4b842ad4459885e1162261c5e92645129e1b98f3e86c30d8401044a596b6008223acfa9081d038e34a80e288c703d40d5812c88b7028407a803488b342b443d4451a30219820cbc069032d1126050911904a910e68f8854f103d10de24b855288631b94301440189c210221fdc97325ad03ce079831c87eb455c6f243f38e6204ba1f8c52d27590f9e04b8f4685d7186417543d58b82101a00acc7300290f4e6bc908b1dbd0e0e2c9852707050f4698d8660847b126411e824d07bd0eb68eb93408757406c7fd43a38c1a150c6e1439b8cde165c5d743998f223c921cbc34b01d6503a1c8c1a71ac90e3e8378907255248e4529438388d61714595908f080d0e0683792de86e7104400c43718e6a198a1b7c5270b26269492f43698e4a2b0a1afc1a51ea10606035818086b3011c0cb4345953220720cbc19701de07941a787730f7e267a065c06b01950cde88d92f485f3183480c42ab8e46125c15542eb8a6e0952160c69d1e8d0ade51d9318855714dc30e825484b7408c441914527c908ce0b380f5035624920c3c0d7030d06b606b8ca483071a842c5417984ca06b40738fd482ef0a5417e408d892e47b44a1408b80364542019c413210100c62f08182803f0e140c54019803200cc7b380311eae00640458d99011a385400f80c11cfa11ec0bc8ecf0082068c0bb4179811600646cc801f049e023470a80c11cfa11ec3e581670fc617340118f2d124a010c0c98177866e3daa018c0191ece0b0404680191c2a022c0188d98806700647b58019011636648458f57011a385400f80c11cfa04ec01990c713a221043cb901b08f605e476790bf03460be40bb4179a1163d5c86387911fd2093c0608e7d19ce1f8c0308073016e09ec08a8f65132a05de1338f4a822b185424b80f72296198439887350bc2104c34f86e5046500c600f80c11cfa011401840338032022c6cc801f018239f40468e15008a093c23d8ce702763da40198ecf0fc6018403a83930dd23dac51d866d0d2e166441f933f1fd2064c0d3819d016a3d2c01081bd06aa4b3a019c019011a385415b8f24806324e45d7401f9e7a006601980310032093c00f85cd0c06173448386bb049e1f2c37485151baa097c175401f80660454018801902f2007c060847507d6096c1a280a70f321e443bc8fe905560794306860b0ff60d2c292835f00d644dc3b581bd02ee03ac1ac435f88ea39740d18e87066f19bc19b42ab9d8e18341af8f3684b7093c45f80c100a61f2c83384e902ce1f8c2d58447004601cc03a89250256064c16680a90f321e4444d87d304b6010c870425b9fd239d453c860d04f64bb43178f310e320434794401f80660454018801902f202348458f3300860304741806b049e22fc1f5813b03ca029c3cc87910fa63fa43b5913701d606f412d8ed501de008400f92a90316) (ReplayFast.packedGroup 6 0x6342ce803104ce165c09d83510cda00ae2e2859708d6420c96f87cb005606ec831840b0662186437c82890036071c08a8b5d1c6e0d3c7054351806206342168b2b06a215262e292df0a2241c436c85f88a572c1415a8552885b1fd44708b2a86a30d4415a8b0b0e862c221a8c52b254e2f8a0e3c5c508d6102c01b80a7038e1e5a0c6c351031a3d021a8c2690b1606340188e191eee3db47ad804508f219b42559263267e2104769842d06a20062216c45707d23db40188f7708f236748e48549214906360c68f591e7e09a4293858b1c2e0114133861288531fd439b86fd04a90dae423883f112a20e4214418d885a00c42ce863f031a0dac01885771e890dae23b8597003218cc31b418d8b2e19043968c1b0c121cf483c873711c20f1c5e886fd18320dac0c68e0f04de3ce20c6cb9f0c5606340f646418c6e3d120c6c269031918fe21680310cda3d14336863784d23872319c4ab083b125403e872d08ee165c20e45778e5a11dc2cb801900fa1254255841d907e1074930883904f6175451c8577085510b62cb80310b3a10b4396866d1836182439e90790e6e238495a83c70c6628e400c46338b2e19b45e88c1906d61cb460d83c7173e1bf40518633031a07b4315c2671cf106360c68267269510b6018842d1ebe3d14060859708ee3e246d0442d8b3a028c2cb8031085a3d7c315863381ca2c12315c03115ca00643158da0885b00c47af8f4515ca03c4216890b1ed218ae03b824f0fc62b6c76b46138b4e3d32308c7af10b1107624a807d0cda165c241872d108e20fc9308895107217544de842b08861072304cc1b26b62f7a2fdc1931ac917de6a685ef80c616022d3c7130b4d17b686c901d0721176e293848703ca183c1428ff48baf3fa43fd863f147d0d6660f83590bae1d943a98c268baf0d6460f8bf10e962fb2268c4d10a85108e27d84228ba72ff45eb8751180117065ec8c070e9a302a079cb8b01e62dba2dfcc0718161d04604447588ea40dc050825486e3111c88f428b89360a641b8403180620a2a2decd1b1b5916e6229917a89b3117426c452b8eba14aa265c6d709950ebe21983ae8b630c342d844f38c3a13ca150c0a1054110a62418428821b125c08643a5874a31422dbc4790b7d16ce1f48dd68b630c5c5a145af8dba1baa0c0c1811f7a121475045a98bea11422d3c1a7247916862718a7e877b1cec1de865e89df00647b143c98e6a0f2211cc4ef15f5053e0a785028063185401885c704c6124c2f3890f08a208e4861458b972e162a2cfcf5b03da39ea29fcc170a7e306229ac5350b3e1d743b18b1a8b3f2bb43aa8aee8b3300fc02480451a9916365c485428b171f747b9456f95862aec3af8ab48adb2c4c5614553983630643a38bde8a9b2ba458287511615150e86a9135063914fe3a08c1a899f133c29f87630ea22c7229fcb150e9a2c6229acb17162a1d645754533974214cc60e876317c514ce3ae875b0eaa2f82295c7430eb62f92089d33502263aec576452995a62b5456844f5878e03fa279c53726fd13be57c874115f913b6275812889af073c96a44d18db619ea267caeb15da1d2457843c3878e0f0c33144cb8d8240a2262d09d03150d6660f9035182e1d345ef421189fa163a037cbef17ee3094356875517e900c61ac8211006201bc1348f9488eb1c0c1ae43598422006201ec10100790a9624986150bce45ea114c97325620d7210fc08108a108461ac8229042201bc04e846f2182124c30a90a10bce0a9410f845086b301bc04e846f218208a403e82a58926179c62f842b0dfa133a115c1a51b1908a603784930c2a027423790c10a7245fa108c26900dd051e1e3918880df051c0378f2e828f051c0378210828f243c24986150bce0f748508229028e01bc63884930c2a179c1ee91eb0389051e487814704ce124c30a85e707ba4284114c2d30535051e0378f4d214209ec1ac890f028e43643c88fe91b5e3a4403180b7090a4c147ce4147892618542f383dd23d6428467582a51036180437490d480df0d640378d9100de051c70641c7a0360e0a0a3c01900de051c48781c70a4e164c23b8493214246742f3827b1d12317c1158d26838f46749828f86828f01bc2198147038e4bd441f8fe9121e428413d8d271ce9071e9828f80828f293c572406f80de103c00c8359038e35ac23d8493028e164c29390a10bce09ec62f872b1036018423a9032828f4c146d8406f828e0064249806f0b26149c2f38c5f0e5611dc4a88791107208a2037c147081e00648ce84a700de10cc84b93051d0233d46ba44a7a60a3d6a252c583085510762788570828f051c207c90f0031051e00c8493027618540e384a5094e46742f3840f07ba10742f38c5309e616ac40d90c3028e17e2253c4a7260a38c2253d19d081e04046328c61007912961ac80190926352c23d90a10bce09ec62f872b260a206c6ae80612066164c2938475a3fe13c443641c7838e006220ed3051bdd071e249861523d604ec49e85e7038e206a0e2c81b00fe0712207cde9081e4c1471e440f80c611ec24986150b26149c49e85e704f6317c05b822b8e561e8c43482298ae213c481941f3834a35920e3c29323ce071686a8fcb0dd20b22080c1c30b2648aa01ec43307d200f4031859325ea48ac4208843020207140e384570f0a47241ff91e909ae)) (q (ReplayFast.packedGroup 6 0x346c02e906509d243a422582d103430b9c0ee83bf078e0682168c8c9055228e213fc35d0e0211d20d0c409081a113438e8a5282e705cc13f81a121063a0a13fc1730032127467588930b5611b4342827f00c6016404e82d1092213f45c490f9227614dc37d880d0b090ba631084790c76124427e83c10a7240e40de861f0df602d42c28fe90b22105a168cc750b261604798427f80c611b4841868505d105ce13f817300720b441d886571cf10ec624e8ceb04fe05cc1688ea91746274442086970f2e406c0708eb9024343a496f81210376135455b84a3157615742a486a285a3006413f81730822095c13f8173254a0cc4874841e82e7379c0b982d085df0cc40dd8ac285a3127407083ef14da018c87492df05ae0ec419881bb07da139c1778ab105a238321f7ce1b024343a4198812087db17dc6fb43b185ae1604710427f803209fc1d88de700c6160471443b18822095a13fc27f0747099c70d427f84ce3a0c01c84790c1e4f8212bc66b0c0e11e401c80a7124e025c3cc879113a21c54385889b112a1de442093cf267212ac92f83a300260fbc1f68257266e2044419827f118e21f41d885dd0c951a8e3838b2a877342cc2244383811e0e0c35180190772046470e43b9877222947bb85930a4e0bcc7a986a704be3cd2353d1870f322f3429543b98d4e04641dc8e56823347d403e809f08da016413080cd246602c42d2811911911a9e7bd88a521d23ddc76b92e119111a8e20783828a57164c23b8791107214aa34dc4770b26149c949468788ee164c40043838706023a1dcc49d25ce005c37f8e530056396a1c1c3b9093a33ac34386a31ef63874683801921d23b5c792879720364b9c09d801707064e3a343c3b90d361a1c70e803923e63dfa1e0c49107811a8e33e80188d373a14343c019093a33ac33ec4931712179c6e683dd0389129e2c180188773129c236849d19d61a1c1dc867d20ca3b5a1dcc01902de0164236809d033203bc3e8867d1a0e3ddc24884fd0dfe224c919928f00fe13842f88a53227614dc37a86fb0b1e07647bf83b900dd19f633e80188d0f3a1400c849d19d619f624980590bce2e240e291b907b9129e24e8ceb094e008433e80188d033a9c0188ea48cfb01642c192e71ef5129e010849d19d6129c4ab80190cfa11b48328ed70b074c142c1467d803219f438c88930b56160c09e8f348cfb11b42488719112648cc5c485ab09ce138409e82831e69129e24e8ceb04ca129c00c82650b063d4a253c37300b211b42538fab1a5a09ce8dc8272894f14e4236809d092248cc5c484e709c226247a9408f811e365a1fbc52d0c1e42dc3bc84410ff9023e25383f7011d19ee90f8677892a01f428084fd07f50fde1fb849d0cd619dc06680bb04ca19ec33e884124be00644528f5a8cfb1b8c8058c8726f23e9a33dc2611e5519de73d8063050a19ac8ff87a51fd2225441f864d24be175400c928f1eb519ce22591108b07124c5c483bc894f129c7af849d0ce5129e7af849d19d6023c2c18e7b08f6129c33b8021057e19e61328f488cef337c00c83bd8bce124c40d81c500460a4c1de83dd0cbe117491744a78032157c2534675a60a0062339c0311eb919c60cc817c8b0703347af928700310f0637f84fd0a72008c2c783c10321023e0478e12894b0a5451c807d0936179c252865e811f023c6cb42ed80861e4c053408f8b060bb404789508c8f1c2c95b83ef07da1a02176c49d0c8e3cac7ae82ed230d160e12f849d19d6160c70946558c0e19ac49145839b2e19542c1849d0c8e00e41b98f5f09ee3a6c7d791f31f65160e2c186559e92069c32a4583893a3d7c018849b052a00647a48f5d00fa28e42f3830f0856197c2c18f5a8caf19ac92d44f7848613da176c9d110820bb47b04655811e2e8a324c70304a9191e0188f5e861b0c3438446458e3216d489c8645104a110c9ab4645a38244e2320c53920bd18fe54c907c8233046401a463788f23a5a099c477026518ae923881c8b2f165c3154435886a213a319c47b08ee37ba315c36b095518969208ef680131c941ab871e8007067439780030011185e23d90d089db09246ea42e385c613b2309c52d0a4e3c7a099c47b0265182692987f9230d0ebe82e8077075d148e23e8a98861f149c2c982f2861b44748da9352853b0c3c18680830539053e291814f0a411326306916a829f13240a7457789aa2c3a2a9c7910f2e500c80d862525c90ebe1d792750a12212c22384248a57487c9db8a38885b181c1d642f3834e499c17943afa5b6111c029902b08190e9e47b92d2870319841e1904e86cf11342284351a4320e62158c5e7059217e411385ab075d071e13d893c822b16540e38707022a063401585270b8a420c3e58e2f203e3b8a0e3c18d1656045401581bf1a3e04ee30b8619070104562ca818d005604543968031085a1714845813b182a29bc133826304d23d340e382b125722eb45df81f51c4e369401c940c838f0d645f286b721de1c8c5df86f906ce2f4a09dc2671e9a045439687131841045613480311c9e00c413382631e9a17b47c6402b8b3a04542cb818d211600ac582908301d10456015818d006219b408a8707210643a49738e331dce00dc1d341158b8a04ec2358b2b0c32185c692907a8057165c0c6803104ce10b42ce811518361cb4015852a822b) (q (ReplayFast.packedGroup 6 0x33ac13e42b19daa0cdc7ba427d84fa0062150cceb09ed09f62f3849305622e2421186e5274a07120a4c015000e0524742826904c210cc7418dcf1ce9068602a92fe8293001c00a8149034209761348f7a8343005413081a084af1bfc00c41a1800e00540a485ef079905260a48261012e3cd20a4c09708f600fc21985b5071a4cc204bc47b029100560038433002a025c20780f0812f001c00a80970342243c1b9849d006210cc72284770a4e4bd442093a11c8d06862528018812f005400380970cea005204bc373007e10cc24e8ceb012e37ac6378c6b1c8a065e97a803d04f9025e2f384930c660fa42c18423171207141ee87e10c0a261490a86e510820ac41fa404b8c1e14b40cf834f04ba41d200ac04b002a001c04b8197003206841fc849d114a08d60c68f7e834310cc23c8439086611e41f491af079e1e444e8884119f648520cbcf7b08660dcc7b388a524623dd204bc04b002a001c70d809707f212740cb818d1cb5065e1b988a51c91025e00c847907f2127445287e1031a485441f87af1ca9012e003843301e23874003843301e2001c24e80e10866012c57b40158032001c00a8097087a183403e843307d21bfc729935125e9025e21e83e90c0e19ac45283ad1c310056003843d06f2005404b8df118e631ec63b81f1007e10cc13e84a8812f001c00a843325ee2104371866b0c0e097c04b90e70c590056003843d086600541b98e491b9e389200ac007002a10f401f84331c5a38ac2da887127510056003843d06f210cc0a48c7718f637c400a8e2a829300fc21983e90c0e19ac97b91b310821b8c9be40e99d5a02da047c1ed1359001e0038d930032023c0038f3a811f001c047890f092a346c04f849d19d647d490f88a5159603a40a4846d00b2224c91990f90be214141448f470852065a0a4c49d029103a690f84fb23ea178c24a8d1b013e420c96f812101d2139c853909d0ced065e34e853e82e7067c010414981d24742090c46b0c3241c41ea408f800e0484249808f00b211b404e849d19d6039c8199233171214142839305237243e45658a6505121bf45838f468243001c0908f4307ce3d12090d083011f048473b8063092612740188ceb1e86333c81985e71b9a13c404793051e81023e23d85930a4e023c9c992968243383c0908e77065a3d0a090ce771c1e048497380170dfe42447d04121a1d208d496f408f9fd220e405b857104f6199a01bc47b0c6d001e0038018806b1c54323400782e6023c0908119011e05cc003890f0241001e0478173054204846d088a5000e099c6a8802d1a3232b412b4007914a001c6d08d19195a01f404f847907060ba48fa921f05ae16940a48035006e0b9c6a781a11aa9001e0cb89db21d20b443358d951aa2001c6ce42d188f2346417442a1893a33ac047817302420b4445281211b4232b4150847904ce367c3358d5124c635da1dfc1a31aed0a8603e825f05420c3e2d291f485a30b446d041979b7a43a40cb42d185a20e0c452830e870719ac6ca8d5115ce35da187cd9f195a0b440dd8331092a346c208846b243e13ec1dc84070a0e14242828b85164e2de421a8b8285a32294168866b1b2a35446ce81a7000f496c003924c85d3357c7a88d8f005a183c1a784411fb9048624e8ceb024219f46d041979ac2377c1878dda82430484132812108da11e48418197185e0ba43358f511b1e1a141c142e99b3e3654255884110b60efa0cbc1212106065c61783ef1ace11b41f68f510dfe4a3c44980610b460ba21f6c479095621043718c871b3d0efe1f8802087070fdc6d4419788f244f491984d507de32b4255884110b635dc6ca81a5032e157438c8dd8824312746758d5102420fb41df826704be30bc1c183ef8cd6367a1dfcc2f04be099c20b847907de0efc9318bb11af1105e23c825f082e14e438481bd04be11e4255883f1fd21c841f7441787de0efe33583be870711e41c184ab000e010c41f84db1b510fb60908cad07d9095e12b8d9e87db099c12f83ec881b07b46b343ed87da0fbe6b986091ad10fb623c89b3077f36a41d8c60f09810e0e016933e801b3fa4142800d06ed0b9e6bf92df09aa47620d0c3f71aa504860d0849d01c20cc40dd8abf0cda19ac6f081a105ce35dc79287972036068424e80e106620482173c1a10662127407081bb157e19b46b141a19aa20684168d0e91b3d0a7e23c82be84af19ac23c90af000e4cfa0d0c655136635b20b9c08f070600640b98119011e0e0c0b98019093a33ac0d082d105ce487c27891f5114a10441d881bd04ae1f8470c9253053e1a1a173c8a504ce386c17385931ee90b9e13382e686df1c0432442e788f23b5435a926285a313a402e840d0b56229416887dd18e90b4687488a505ce11e470d8f750072164c5d286b5267d068623c849d05a2181c33588a523ea0ec40d0833106de494c3f08cab0072496a1b7c841107e27441b741a1a43e13ec28088a50c42346c02e906509d2112c0d043b18baa19ac51c827b0c9a2254423869724be3de21b7c1bd17463bb435c802106de3472168cd1b114a47d490f850107620cc416881bd077e17ac1f68677017a386c5d187910a563f9c77e905b1e450fb60e789ff0dd215942e68278877f47d424a8d1b013e11ac2f192df027641bc1448b2a877311ac2e783b88763487c27d8501114a) (ReplayFast.packedGroup 6 0x91601b81a11cf5070e07291f6834300640cb81a1000e44a403b804503d2070a0d0c0070032065c89481a083874e3c1cd8f7e834300dc4d98f5e832f065c9c981a1000e006489480371e763d141f4842c83831a4c79c41a182223d040cbc1a1032e001a0d0c111000e12740d08ae30c66386400c8de72252387433587e11c3e12ac142836a812f14c404b41a1806e384a0cfc4dd034a19120cbc0d7009a118400c41458b6a1892088c0072256006201bc007076600da080cfcf2616258201bc0370031012e1ed88c0806f001c845803700963d0a01bc00700960914003908b0222001c06080370266012c00380c11d0648040804111800e0514025908b1c3504061d88f328097012c01b8133093a04049c98acb0956210442d86e3032e03947a3923309aa044455c8fa0832f0ebc0034111912616ac84d8f468203001c0258037022248046808133000e01dc0cb8e851eee341479a85930a4e461c179879108e6093c49981010b5600d68c387990ef2226c3c8860d03ca113c3058a990c5e0a0401a4197800e051470e4111800e480401b8111000e01dc1278933020216ac0038c750ac21f8c2c9814983463b4a0a2c0d7112649d49194111806e012c08885930fc23cc4740825b1f9d0446003807718ea16ac080893305664172080c0772049012e3108007018200dc16081111e8a001c060849d159612ac7a3841d1e8100de8958006802b021c552400f842a4402003c019000e003c1328036800f00546a8849d19d6001c00a8037009604041f48045028a30e46b38d9d195a149c12583bd103600b420680610c2d05160038015009604041f48d9f1b3a32b429390af23ea179c6d04101893a0fe4080404b801e00dc00a8007093a33ac0259305114a1bfc0308145029216641e081bd1aa20efc30b8d66828b35441f4804506c21e446d0802126ee367a025c49d0062229437f8061009605146b08d4b06f20f046b181bd22c61a5a0a2c8a50289052637f8081002e008c2488b89171a06ac1aa82470a85051624e80311ace242c1318c2f17623642025cd51008a0d844e88841093a00c40258da0820306346d1400f806e003c080849d19d6129a080c101001e00dc00a8007028a359c6d08d95003211ec14282691b3e1c649f3814911061b8c6ce8fe90a72124405c81bd0b6d051606683e91b42006403e860f0c4e36748eb88670d35040601b8015000e04040a2849d006235446b38d9f008a47cc6d141459b2a0a546a8827d034e067a080c0151b2a00540038d511b42069c8d789d11082012e34b8da2801f003c00a8197006e001c1f4849d0202012c0188d671b2a00846cf847b0889012e0038015006e003c08083e91ace36846ca802108f614b4142860f1fae012a080c36d04d20b0c6cf8da1053e0082007c015032e00dc003849d036e05140e1800f052a12740188d19032e04040e081a0828b005401b800704fa127400780311aa2367c6ca8021028a03c2007cd511b42365400780208497367c8578da0838703840ed8aad081a36720e0c373195a243c6dd82f31ab10686487824a820306846ae87e11a3211dc08041a186e6002c8d78dd90a56372a0cfcd510032367429591ae832f05cc6ca414b8c1a2a6464c4149a7ce1ebc4414145833e0afc250849f12b904066af83e92611025e0e19058807b11bc04e849905d607448078837220a031a01bc0151b25009e0c9888c802b009c00a8007093a00f445a849d0a5e10cc1fc80971596052c90a884108ae422401b80bf1d9100de24e852f006e39da05fc09d03524a642258140812f127429780191cee3d0c04b93051e8900f624e8031004e0054003843302022b2c08892151082115c84480bf04da051401e82aa828b001c00a80270202127456580bf04de228c0cb8f38817f10cc24e8031022248544208457211220fc05f8ee50f5e3d1205fc433007e12740188111242a210422b83fd09aa210c3c2883f08de0dcc02a826f1e72065c14b81a901ea26ac0d0929904da18f403080bf2082116c34485a5028a10ac0a44197893a00c40889215108220fc0b9819703823c620cbc85b0a5a1a4c2ac4101893a00c401380151e8a09f41368e770bde3c9a01bc037007e10cc78c8cb91976065a01bc06307f2052c21981011a42348c01b8f9e807b3b946508c9f007a3b6a155ce93066e39820e0c7af1e3500de7a3866f038212b2013c0151c1e005401b8007093a2b2c1fc80270062052c7c44027893a2b2c08892151e8a009c7a04037802a001c7078675199210cc84b82ab04fa00dc90a8ccd1cee20fc42180630bbe489a155c433212e00fc1f480191e8a333423c88a51cee15448d785450a9e47248d985d71039052e24e847b08ee052a0a4cf990f5e3e5a088c47908ee3e8200ac111002a0524003801904d20aaa0eece0303ba2322155c27d08660ac413e8261019a027402a82d1055507760ee830709a1044600a814902220b0e944801882230054132801504c2001c21982c302223d4a168c07d00aa0c3c22d42ab80fa125446483fb029a0aac17842c39b9e19ac97b82c31e5109f64528018829312740a4800719d609f4168849d06e618ec340803105ce4c1475942e7893a00c41b9863b0d02179c2498c9308660fa497a884123ae071430283dc85a309f40a4800708660fa433a93071d0109f624e8149000e))))) (q (q (q (ReplayFast.packedGroup 6 0x58e7e9848507d202cc0b181db03da06cc5258021168e41cc311904282c7034429383e90b063854217816283070a1c161800501a202140c183f505fe10bc27780190926179c8f384231712071418183dd0b3a05b430e861b130a1b9410385f8830703440c1842f09de160c00c4183890a0fa42938163868a4222002c1631b2e058c6cf8163000a36640c18297032e058c1df81fb24910a5e0cb8163000a36646bb8481008a0fa46ce8527034618fa12dc4691399065e0cb81631b25065e0c181631fa635420c1c1c302c7058c0c18f3a82c7060c0b182aa8307060c0cb81631d91065e0c18197000a058c79e81631e86096c79281fb0f21096e0b183e91e82068c26e90bf1e4a149c2a941fb8b3612344e6844b089a05aa0c1c287032e001400c82e719d6028c02283e909de0bc424081a309ba1ef4099860d015642fc3c885ab15324bb4028852d05860a4c01081d319d6125c1278539005e06ec320818b12e6060c045402f8a720bf41278457004600bc04588e522160d541ec83c8832f065c0ab81631c1d05ae03584811fd220a489b8a79037a09ec1e84051849201442fe86030bd21ba415b416381ba12344da84b9089a056c127809b02d6058c28b929d174d065e00c8197066e0b9c06b804d19d6093c800809b0bfe4b7414982b90776012c92a922106f21c640fd8497076e11740c141fb8b3a162c584419784c20cda04bc4410d3d00168948d972252025c15091291aee44a404b800503f6364204bc197000a025c89480b303433f4c1698469013a124c2f39033260a4c0428582c926220a6c07f865e832f44a46a84097800a44a414b81a1032e31141c182b105d64c141de82c104b6121404b4005800a44a46c942a19afa0a849828dd88543149c87185951bc100161509333000a13da08dc11b0b821d443a48bda88ef1c3c26f447589020fac3fd8605215911ce3448ddc87db123423284b10bce0fb2237c70f24791186923845d22250d9e344903c843f12342f3821f1035061e894817581be12342f3881b204202041b3410f8032255c099818704ca0a1c087837881d7079454c876b0c1614b4075817488b72a647e44195832a3b540be8f74869b037425c433b836e0af601884670c2a0cea114c34d04a904e630a803108ce028424682550a7a0af407a81a9045204e21f9c4851fd220e405c857504f61cac21e4139a69e0f0c09c41f78e6a113424684af0786240a0b2c48d03ed02460b28090847718741f94165848203742468ff319e23fbc03a807302ca11345d3409181ba093c2ff823b0121115e0c5838903210ebe03183d481d300047a1400581a230fa000c487050a1624002800101d104fe050813f08b50e6e06e93330482014464e839b19e100ae01583ae87030bf41c043bda60a0ef2186c1ab06190036243800c828306a40a0444f808639aa0cdc19b106104562af8114889311742dc402b81ba00aa222c3050b61110629d9238887b194401843ef95fe00c2162c3ef058910e63278030857b0fbc15e4437896e00c221acff1006110ce04f80a10b3d043617e810c840f30ac103414181420502087c0d7021d10b6235844887bf12641ef430b861610da213c2890e3d04fe09f808287ef0fa4243860707ed107e3f48fce883b49c45444417889612c2207c0431bc628ca206c63904ce418a1eac48707a90fde950913887eb07b416143ef88ce00c21f6c489084e4bbc00b89dc87cf16ac4ba43d5850a40247e743cd81a2319a1e0c5c5154d0ece2d581008763122410743af81b612e4026824f0b590eb612780dd262e02641cdc4b900ea145c1c94007800e15a21c6c00713cd0e0e0038c4686f3001c7a64373800e3dc21b6c00719d10dae0038cec866f001c70b432d800e3942187c0071a890bc60038cee85d7001c6e942e9800e3f1a173c0071edd0b460038f908587001c7b642c1800e3742158c0071b810aae0038f58853f001c74e4297800e35ea143c0071da10a060038f7284fb001c78a425b800e362a12bc0071b8d092e0038f94848f001c69d4245800e3f020e1c0071b3506860038dae832f001c6d24133800e3cba088c0071c5d03960038e6880ef001c73f4037800e3ac2015c4692041006679f8007800e127401b80c1026600648958f4100563d1a01bc197006e001c12780770222039400c8ce115b6397201bc133093a01dc2af802b01ca00dc74f4077800e006403b80e504ae3a020cbce7701cb03940cb849d026600c40d08f4481cb001c0cb80b3093a039405180190386065c0d0c263026503960cb80b3093a04cc0d0824504da0392122c007003247dc0cb41a1800e11ec0998269003244ac70c8285034108d63748392832f04440cb8247000e006403b849d026600c401b82450dfe08d2123c49d026600c4647424588f60ec20cbc111032e0914003801900ee1274099803103d22ec437f867e848b00640998037000e1274895818d1e6d065e088847b093a04cc01880371ebe0ec479541118266065c134849d006e04440c68f46832f127401b81330222065a0d0c1a11c3d065e0c68e1e8267001c24e819715c604cc741801908f601dc895881b1eea3dec1428f7d0343001c3368596832f00dc7ae8133800e065c122801900ee011424e8ae3034244ac40d8e85026619ac05389d110820a1c2554245806e001c12280c11e75) (ReplayFast.packedGroup 6 0x6b40e140ed817e0cdc2cd81c7007e034424b93051c36385421781fb0476060c076881d02a616d41fe829b1c1903b601f842f03f64cb2004c6bf0011032e14184eb0dca032c09540bf800a055405f812f06d618540188467091a027412a8525016604e4137808504da068421c84490b2217547a08063090a07b409a83f30f42216441682cb1e963dac0b980ec825f02fc0aa8031091a18548f58063010a02cc21a843901be1644068910d01ce008470c8e150a6212140f68135085e1e8c09788691869039e018843508ce123430a91eb0142095429d853d0892104c2f082b302c502fe0aa83a5010a001409f80e7035e02fc2468469260216447a0802100c612140f68531026a1e7c3d087a310b620b443485750ae61cac278903302823d447be89a71ac90506242806307d24064302865d0baa0b2c1f88f4a81cf04fc04280050166050405f872501cd050605981a9080a03d402a806307d204c42c182c305ce13bc24285271532050209fc005027e06bc7a0802100c6121409a85310f3e4e847a141af8042018c1f4813105860be4173413f800a021405981e104ca02fc246826b0fe2087c09f4141885e435a073c469260206a420280e7028205a428b85130a7647b4224853d135617a42f0869f2262436c3658b0281cf015407a8405028242e48f682a5089102fe00280b301ce0eac05f83f4827f027402a829d035e03d41ab81410a7611242f485e10b4a1a7c09f90b88757039c05f81db00650e960aa8005074a383c70d8e190756386c70c8e1118b203d42c18e15085e0cdc293848d00c611d43c4881d10b2405c706805b1c3e17ec4bd4197885e120401f8a9508be41443d085ab044e20b40cb85fc874b055470d83a51c320eae010806307d20be21d2ce190a4e12147078c5d18b20fa454c881d077a385421790171c510e0e1f48fac83c306ac202845d0e1244740f091b50636053417185a1130905560028155006212341c18131230a364a09cc26f00aa09b409c438382aa3544018848d22ce383a175c53d01ea101485c909d0e46168c31c42a58bc242720aac00502aa0a9409881571b250a9670781c782aa354406880910009055619b8019038606b400240338b3a162c563400580660b44002403382aa3b340e382a5014605540028615006212348f5846716fe3d6c66d84851fca3c940ef80210f2e10cc80d82550a7614f47b0803312d90a960aa8e1302aa00141b58f3a838f05546cb8155000a00c424691671e75055600282d102aa0a940518085000a00c405983a501a2001430a8031091a47ac233838302aa0a940e380b305d50a960e38ec9038e00141b58df4838f055415280050146021401880b3038e0e9606f8ff0838f1854018848d23d6119c06881c70707443481041c786c6071c7b2436381660c021a2c1351ec90a961b18155000a0084077836d068a18540188467091a027412a84390b2213341528f6486db008470c8a4b0fa10d8e0aa8005068a0d8c1b586150062119c24680a104aa0a9479e436b9fa600c21b1c00502aa0d1430a803108ce12340508255054a38521a2c6150062123422c415582aa35dc0028031091a459c76442d19d1600c20e3c52709ba071c8ed42b79b92245c6c441c78b2210e20aac155000a00c423386150872164426e90bf1e4a068c2d583ab0f2d055600284350062055470780d91b25055606e80db1aa100160aa8f5d000a05547664005800a05540e382b7055600ec9828b77014a1e440fd8f56856f0adc00281c702aa021405982a105a10ade0e382b70afa055415542b782aa384a0e3c1551d9a055479d800502aa071c01d8b77014a1e447f480631eb6337c66d8485026a149c1de8f5707d618fa0e3c1550556384c7e98f3a82c710c434f4155838e058c0aa8005056e386c04280b305424c1407882c1885e3d9a15bc1c704b6058a0e3c1551daa00140aa816305820adc160808501660d1406f8f25212e3fbc25c8791085e11342c88fe921c610ec2938a3f038e3f0a1a2c0b301e210bc0688f250f223fa47ba82ff80c604d42c18f6685833f4c7a142b782aa386a0b1c2e702ab0adc0aa8163000a02cc1608085260a0a84175c0f1085e3b3a160c163056e0554002859b092e00fc98289cd08d231546fe842f03f608ec0c1881d02a6405c1fe829b1bed0ade0aa82868537135454683a482ab0554002829b02c64c141f48063010a02cc15080f101a210bc26e8f25217e068c1b187910f2e16ac80d8f6b05ca27340fb859b011a4c1424b870f1e5a156c121843b08860ac427f88988563180c26185fc839b073432d42a185ca273423480de8537058c002815504b64c1470a842f03f621ea0aac163000a4c14277855f007e1204217908906d60db440e88271fd21e3c30685b3226e29e4864815523d1060e24b842f0d6211843c4416382c63b4c00281630306018c01f821d1d9202cc07880d1004210bc2c18ece8307060c0b18ec91fa637d20cbc5d50595058e002819702c6060c03180b309ba425c217829b0542021405180de85433c943cb901b0f223fa40d18fef097211342c891db0aba10ec38780b704f624f47e2429ba12e10bc26e836301a23cc427b8f64832f060c0b18f411fa638620b1d047000a060c0b18e0f08d21374242848d096216440cb4297930a172c2fc41978a4e0fa47a3870f0991)) (q (ReplayFast.packedGroup 6 0x9419b8029050e0b0c02386710041011e04e846d00b2100491984e709262e2467589892552224a014c111050e13bc1618029000a021405981790a4e0a1c1bc81a500620b9c38c83eb000a48cc26a912f0ab500960e18025066d00a68558020804b043c00240098f4e0e0a002c0251e76002401282ab000a336c0194025805200240128055008e02cc0518174808f00a4004800501a200ce2498b891036179c81981c50046005c211829307ba24fc4c2930102ca1b9428685f90d8e04aa014c009260a00a401280b300aa028c07081db07ea00ca014c0090032124c5c480d10779009689480098012034466d4009801200c42338fef26021644745861500aa028c00280b3004a037c02781670052011c02883d3014606dc4dc804f235e1e5c80d86130aae156426a8707024e04a431c81230115014630a8031091a47ac23380a101ea095429e853b0892104c1758639073a2872023c03108ce00147f780b300aa028c06f8f3b00d612040b3804f0062119c30a848d23d6028c02389b9036e46bc3c88fe9105229e413d843d0cc217542f0842109e2014452f808b04aa42e409386fd2299011e01884670c2a12348f58e8b0166028404782550f2211248d7819305d500a60128f3b001200c424684671d161854059800500aa028c01291eb008e00a412a84490a4a3fbc06f8167008a016c3cb836080b7406c0f7803108ce4c042c88c3d009e00c423386150c7216ac2f9906b011615da014c03108ce3fbc06f8167091a1854541823f08a217cc19d80290c7101462fa85f30a3e18e427184ca804b00240188467260216442468e8b0c2a015400280b303ce098c0738267137200942cf8f5703f2365a012c9b9008a46bc3c880250c26032c7a785a71f8900967f4806b222604d46ce400986a6009403a82e5139a07dc2cd808d000a03dc059800900b60a84027816702722a3412480510b96478c34f86590e622b3a02dc0b3000a009403a800905ca27340fb844d0896166c04680f7091a01b402d84ff0b0a148439886e50d3e1784154866080db05840b490db00da3c8202dc2e5139a07dc226859b011a12340ec8fcb159e0ac439880910832081a004c2e5139a07dc226844b0b3623ec046848d01ea073400482a1009e059c09c891b13e6041c16f83e123f90026246859b139a112c0e680f505ca07dc22688fb011a48ec7e582b10012024430085e90bc2436c041820706421cc4279805b04022b3c0c2812481231ba42f888a080eb015403a80910169032e7a58f2d0bda3daa047c48d23d620a47f4848100d629e413d86610baa1784210808f09e213ac27240b5814609da048c0751996001402a802500ea3cec24680b3016a3cf40358021218e1e447f490931e8101d6012800500ea079c66d809100aa365c4a8879720363d6c7b083911e910246012848d000a02cc05a802500ea015400281e71eae02cc2cf91370f3e27446cb803906c101d6012805501460014068809100ea02cc07880cb085e3d947b589951e95032e6ce8da3132a3652047c8291fd203d4240806b226e29e40de827b27be1cec331865f130a17542718fb1088101d602a80a3000a00940688091016603c42468075016a2e948d787911fd2023c6638dd8811f023c2178fc280eb034424680b300ea02d60f091eb008d01d602283e9218e1e447f4807500c610bc1a24075805a346415b8073890218fa025c70f1b45011e07a81e106ae06ac023835b0cba31e42f090db05c6131434f86351fee138c220404786aa0f0c0c4402580320aac02a80b301e200140518025016a04bc07b8ceb009e059c127808b0bfe011c238804b019606da025d0b9024a43bc9ec4047849e1f8c03985ff02ce012c03a804700d901d63f1807300ea17fc0b3808b009e043409584eb06164ba49ec40b580aa02cc078812f0222015401280a3000a093c3f1827900c2059c045804f008a298405a81bd07ea06ac0928387259d0096155802519d6015400280b301e204bc12188bf01ee125c5468167194a022c8df869f130a1cc41548662804b015400282ab016603c4012812f82e2070a012c243117e097c1bc804502222a3402d8ceb02ce4d6452f808b004a01848df812f034e46bc86887990f2206f44078fe927be02dc1a5897304f6197c2ce814f0be213b4166837d0e320b9a097c0a307ea001c8684111816612040c040bf832613548354055817e015479d40bf80aa001405f81311c2503b69a99343061a144c20b40bf8556015605f82d1017e015407680b300324c3c1504107a3d608dc18e8a3b0436041c80a822481db015405f812f0222001405982a102ce013c17289cd03ee166c046815b02720924076808b23c606dc0af413982ce013c17289cd03ee11342cd808d092e04e4183831709fe478c2d4852081db001405982a102ce013c17289cd03ee11342cd808d092e2a34124935901da0b84045807523ca11441c4839f0be213cc0ad8206825f02cc00280bf0a72015424b81110b360a844e682e5011a07340fb812f01a204e60b3804f13e6478c37486e727b104be00280b30542246c13b40ed8492281c0284055817e00140768131025e0b9c02a800502624c1401084ef0a5a10bc982813109de125c23a8261103a405c0994055800a4c148b981bd01ea06a4098805509de018c21788b9226d04be07680050262) (q (ReplayFast.packedGroup 6 0x24347bb402580ea3d7c0068f7b0346411c79284dd1eee1e5c012901b0876156c3878f7e80eb003403a80011eba3dd429390e30b2a3df203ac487004b068c01286ff00c2027402089cd08962b74868400d813a009403a80cb09122d6474580ad1eb63c940068790819712247af8b59015b4b9c96f801725e101d6012809d03d22d64745859121ca3dda012c0ad004a016e0018f68804b000c05680cb000a12041f5809d1a06341c8038f77004a0f0409d8074804b016c056809d200e3ddc7f2802125e63cd403180411ef625443cc87910ef23fa40128a94800b00147af40cb815a016c05983f9000a02d61808f44815b107402d40758a4e1354595870700e9016e02d8d99000636847f58f24814b378c078405b813a016c052809b013a4644054c0051e89029602d80a5013a464479d80e9013a3a2c7a087af0731029604e809b81ba026a02dc0a900b63c943c88fe92242000c7a2405b813a000c1d680030b56016c85f8f5e80b7027405483eb015a119c05288b100b63d6a056c5ab000242fc7ae40a98b5602a485f8f568153027423280a91eca029479e40a99e4a1e44001800d1ed1026e127809b1b4e0d32052c0dd247d0276001809d06e502861768132813b02740f482aa813b027416b809124fa04ca04ec2e7000202460018372811f115422690f908121bec2a5408d89c222da045c42f2111022638783a880eb068c1ba40738b56426a02dc377073101561b980bb09dd01461c488370365011e3988035837e294c01a84c30ac900d60df8fcb14a617f2012c1bd03ca2a643b583970c15000e0018025003100be29c8ce48007000c8038004804b009401080050006401c2968047033a00c417381bf005e070c01c80350cfa13ba01ac3eb00e500be0128021000a000c803852d008e0674018912b09de0fac240845b05cd00960028003200e06fc1788025077a13ba012c047000a000c8038025038600e403180a30166038429c803105ce12040178379034e1c64055822f118a01443cc8795037a09ec0dd934b101e1e1402e84e901ea0d2c1be837b059a0f2c09581530112089c15c402f89020fac02380050006401c01281c30072018c29c803105ce00d414380a703461e643c8822f0ef206f4075825f026500960028003200e06fc023853905e2125c895802509de11340178379034e02a43c88fe914f209ec331866102d61cc42bd85e1071d00be0028003200e06fc89584ef00d61204023803105ce08cc143860d0082068c868802f1185014680380e100620da2017c27b037a00ba023c0050006401c19b9007037e0bc4564403581ea13a402e8b8d03560e1c096402580a609ca001c005000642640128035169200d40128005000642640a4800500064264012803523a6028c198826703460efc4a88ed50f22183497683ed1d9d00d601a8f41004a02cc0028003014600d402380050006009401a9099186213542638ec8806b009400280032132119424691d30962164401a80210a5a01447698f791b3a01042d3923d1e9e1c3c133819480a3008424281ed122e077c3c88f251aed00d6001800508ca12342588591037e474c0129099006a3b4c7bc8d9d00823c943cc87910f2e1de480d805101ce3dd2028c063000a1c3c91e855d087610fc29284d503be27740de805f01d63cc201ac02500060014232848d096216440df91d32132149c01a805500c600e405287990f221e5c3e98fe92036155c26a89dd154e017c2d580511e663b540f281fd05fe040c1f5908480ab12346bb8055015a476a01ac527090a05bc0028465091a12c42c891d305e6016c01c80a5247a1e5c387901b1a1234342ab84d513ba2a9c02f85ab006a3cda02dcd771b46010423740518c2a47ac2164029954e14443014025800a000c84c80750052014491984e109ce009401081991d9100960028193246613544498465091a02cc202808d032602cc20280050b56027402d8cf70049020e1af8ed480b73d1c38789f715710146707802980ea001400190991fa61dec02d8e19066212141d1848d1c32149c23284b10b22387c62e870f0c1a014426a8505005245ac20583eb002e109470a405198ba064c4ee8aa70036017c2d58e0d00a20f5a03ac07501063d0400280032132022c0ab8021011e368c0be8ed8811f00140019099011600840ab81ed011e216491984d50b2a2ae42ae87130122420c0be8ed48123367c1378d94811f3fa47f3905b157a35da045c08b0005023666783b91e8501566cf8c39186e0152045c005246613842738893013a119424681bf199e0092041ce0f00eb0014001909923a63f4c6a88df500ea0084077836c80eb3f4c62e80050ef6119424680a100ea386c30a90a7085a14f42068aa680eb3f4c70c80051c3e243442c860d25da0fb470a405b9fa6292a02ac615085900a6050802880a30d2c954818e808f037c968402989c2139c012c98525520952001c02907ea00941618021090a000a014c02500620b9c1618005008e13a402e80f500a2070c0148193034e04b41bc82e10266461c3c88fe9135a19cc8324029804a0014023803105ce01440e1803900520b0a028c0f502ce24940c984e9120e16ac11983790b16159a023c025050e068c161802500620b9c0238286805300a405240479e4a00a63cb901b121a0a02012c005004a44f419b4025800a) (ReplayFast.packedGroup 6 0x183403a402584da0002002c05b000211a413089cd1e81000e0018001000a3cd41308f44800b000c7a2800300020974001805b000204c476b80db004a00141f493250c1a207477982e51eed0096001805b000211a402c909908163b5c2d58f4504c209a479a8f7b1efe0994387813d1ea500260018001001202b4040805b25e6002402d802521323b5403980011e663d0c054c26502023d42012c0010152420c01240a987f20202039c0a900e502b67bd82691e8902a600085ab11260202048cf4302623b52040c05b0002464c0358009261e000c015808104da3d0a040cf410bb63c9a012c00900023d741348f3a8013016c0009193004a16ac449800900d70fa41f58f568013000402d930f000601cc004860725a6220ca00806a80e7000402d800300e50096000805b261e464c001800100b648d40c98073004a0fac7b286311ed501ce0158f44804b016c0008607004a4b4c441909b00d700ac7a340258002016c004c02b1e810006059805b004a00040048e19247602e2004c3e900b6009400480030002386c70e86071de6220c707809b00e6387a012c0cb0122181c2438025015a018c000806b1c32035c709402580b602b4000806b079a032c004848b0b36273422580810dd21b9404880b30152039c27e8a590bb20092059c06b0002384a054c48700b6122c01f842f248e1e2440e91e901520ff411385ab0bfa175416582f5105606f416a8acf0a8e15046c38bfe8103016c05c859b139a251c225848b015a000403583cd00060384059808101d6159407485ab1c82392401f842f016d03ae172831105660e4a074c05b000601ac05c8001079a02cc040848b0b36273422580e1128e3f2c2b283930b560c1407481bd0b0e13e44bc904b1a5d03a624380ad019601ac0008a950f3e1b8c84d8e43032e392a040c48b0b36273422580e1128e13f452c8081244616140e987390aca1a5482540b380b6122c2cd89cd0896038405980e901ce13f42698a5881d3024401083eb0196181c243855f015a01ac000852d22ae1fec709832b1c3e1e2c415881d085e1ac4334832707fa2d5c60340e780023852070c4ff0212196a03fc307062601fc26840d787061e9c2e840cb8002002470d406b8012000470d809100b6401c303848700b6119400080cb0a4e01ac2448e1f0cd21cb42ca80d7107220ec939857080d7032c293805b00024bcc70a8e0d07d601aa06bc8591106426c4478ab88197000470c4009801202e60008e0e816f18ac05440098012024600080031c39002602d8e8b0002386404880011c2a02dc3078487000244840048e12816f000416b8a691c1902b60008d508123183c142805b08ce0004147932f1aa2016c24484870002018c05b87a7070602b4709405b8002016c19b406b883e158a02dc0190122032c02d806b055611b410681c300c61a1406b406b812201ac070805b004214b400c84dd07ee02e2070c0cb050d016e02d82ab01960a1c07083790122255c44983b30265016e070837901960a1c048805b058618440f9828080b7016c04840e184ca006206bc3d50265032e00c8091035a070c03183d50173098409940a184d20062030c009016d016e243805b050a02e43cf80a1225602dc8908061009a092c06b9000814302e429c879f050a121c51f80a081730a14035805b2016318c0998261003101ae03582e6815310bc1ff406b80d60062050c60f050a121c3cf8891016e448405c806104ae06f424884fd0856194c050406b84d2016e0008336804b12445c482ce8003000403580251d1601ac02d81c281431244108405ba122016a040c08108962732006cff70dd21592000c00105ce00340f4805a801b003484c80011eb90036000800d1da90006000805b8006016a040c59b091613f447a85d909fa42ec050405b80d6368402d8091001a3b5c84c800480b7016c03580250122003476b8d030dfe02042458b8909fa166c147844b11ea16141e380a1859e436c9df405b9e8a0d8c02d406b8196000c1b980cb014201ac054824101960034670828680d701ac06584ee80d701ac070848701960034143802102ce0a149a98379034e421c05b40e18152090406580e119c214b4277914122f90386065800d050d032e0658003001a03a476b40cb819602a491d80a9001a038407340e983ce02a2073c1e71da5038605480dd00060034652839b1db23b3476385ed081e3b2c1338ed4819702a406e800300a6464456c83ac817f049405f812a815302a40f480ca8153032c1fc80a88197006400680b59d92426479d4025816a424401240b58386367405980cb1b32368c2ca85270912038405a8045004a48b42d380211b2a03b41768d9081c300346bb40cb819600943cf8d9d0a4e4502068cda30722365205ac0b51b2d032e8908024816b003404ed0991aed01d60048a88804b000c0068ed700060dcc012800300ea032c04e800507d2121401c852710ee3dea04ec09d004202d42448025019600e400180b301a2149c7bf85950b4e03b47a940d1814602cc79a8f7f0bda3d4c8d8826701bd02d602d802500ea000c00280b30169032e0018f76813b0094001803900c608747bb40758006003476b909906e500960018da0801b000c03a8025001a02742328685000249f47994075813a00942328685001a3dec79a8f7f230e1e5c80d90070346)))) (q (q (ReplayFast.packedGroup 6 0x14c0dc404980b6011400780dd017101160158001008a04c4022802b000203a409e80748057011401580810092016c02c80db01d1016608e805a8093012403b805a8093016c0ab80490116003c21784dd019611dc0804045808a016c01582d3091a2e241a985e700fe0714211830307ba043c4c28fef0dca0acc16440458056016c0c3805b00560d4c8c9805b08d20b4c2468b890bce40cc0d093010846114428582968057020401d804500b202dc01580010a4e0224871402b80b600ac01b4059808a020401d805b016601cc000808b00b203b2039c0ef015a01cc13180e10bda099c0734073814a03b2022c0810076026c0758083006e016c2938045000211a48c980d9246a03c40c982a310b21ebc1f4852700e6148c07240458346040402280908137020401d80e90106022c00084dd01bd014e2d5809a8077020401d805b00a600dc0f1807480a7014c01d807480ef3f4c03b405387da016a01dc05b00a600ec26a80a900023f4c05c40a98a4e0fe4054859123b603aa078c591027212ca029c0530002016c04580590206016c01b84110759014e02980eb01220404293835080a7016c232805325c5037e29380eb23b602262ca80ca80a7014c01b403b80b630c401b803b08fa0fac02d84650a4e03bc20385ab0b8a03b4387814a8077016c6188465080e48cc1fc80a90b220004007803b0b8a032c04481008153016c24680a8806f032c04880370cd21c3c303800f00c636d400040a9822212c201bc10b0202018c06f8037029203c201bc527000243a496f80a909aa1b3401b414981be0fe4080810b0abe063401b4131860201d206fc00f0122018c00081010216149c06f89510f221ebc05b40df8262000400785c50782135406f83710e0e0bdc2aa40df878217142339147096a144406f81458566180a098c5910272451a085c10101023a2c02d406380c6022c08040d78a4e169a02ec46500ba1022022c4830c0e0114834838281570c2418c8253117d0276387860d01561e643cb889b20360272068c2890fcd02f618d8309062a0c6434886d5117e14642e38252813b1574085862e80bf0444594404b876a0e1413f4043a10609c2020c615091e027c23585c50c722a9c2708228805b11ac205846b0c2a18e426b83ef2106006c02f8271057a0e2c8c48189017a10f2012c1d721e5003e0078da10292070c06b848f029e47346a8400f9b26035c00781c301aa123c14a80c703a236740aa8d9f0c1a4a1c6cc92ed10b230e461b844513fe3f8c10a8d971b2a42540688d7702623542007c1c301ae364c06a92871b320fac2478295018e11140128d910082354402181551b3e008461c8c37005a14b417d863f0f2211f425f8d9d001e3652020c1c301ae123c1078d92804b070c01292f31b2d00960208d95004a35441308d92804b05546cf8021069e070c06b848f005a01144fd8025015609ec3cc8779033606f40a280c6808300840aa8d9f04d6354401680411b2e0114025404182aa367c1358d510082012e025815a8083070c020809c82b7070c0558797203649bc2c881490971055606b83ef1b25053e0a78d9f0c0e368c334844f124636441f28d92829f05240e18e0101ad04b639c81d7025905260e180d7028b03546c94141a15215c209fc48f013e48142578428827711f431f41398272123c09d80ca827b10bc84b413b826a165409c848f010104e62c581358932122c02d413388fa120c7cc403d8032022c84180cd007a04aa097c3c501fd04b61e280c6825706341404127824e09bc1bc412782ba022e13480b880c7016c02cc12b00b24bcc031405980b2099405c4059825601640458719017204c409380ea825704ac0758131017104ae095806304c202e2095c0b7033e02e4132808a824f0f9c09e4125a51608b2091c1ab0251044623280b6821f113422388a0821b14c431f41099a36091a083c36504ed00060008de68207000474a410180023a0a078c001053d03be0008e7081db000473640eb80023972074c0011cc1039e0008e6281cb000475340e18002397a06bc0011acd032e0008e868173000473b40b7800239ea059c0011cc902b60008e6e81530004072409180023a12045c0011cf1020e0008e8c81030004740407780023a3a03ac0011cf901ce0008eb680c7000473a4037800200da030c33703460a1a02dc00100ed00963e187c10ef21e5c345860a80132cf43a08b3a800b035425c40038a6e1bec12a40018002001400180091b260ebc793400180c2001402d80030012000423480db02620ec491f806300e60fa41fc80810c0e01d47798883103a426c012408180b600040988d9f01223d9c7be842f02f60994041407587d2181c2da8ef31b223cb4763881d011501ce293805b000204c403985ab11263d747b08ecd1eae486442c81f30cf101ce000805b00e63ccc03a809080e70004040860700e50206387871904ca3d52039c52700b6000406d848700e63dac1f5814a80e719a4039407581520002039c629074e220a031cf311eea3de476986070e1e19a40a28f5b00b2102c2d58265027a3d3a030c00500b6000c24380090002420c74582850c1e01848d8826900d6183c7a08f270a4e07947fa40618002016c06d8f3b1b263d040318060804b3d8477b8ed8800b0094002805b25e600041308003090e002479d8f431b26) (ReplayFast.packedGroup 6 0xbc02584671c35012e0008fd1005d00ee000802f01aa00ec02582e51c31019e33d800080cb0194000403b800200bc06a848f000a157c01d807d11920fec0a6921e8077012c01d8e1480cb0a54331403b800200bc7f1804b0182003c01d842f1c2500ee000802f1fc6012c709802f0abe012c23e806500760afc706825f1c210196002802080af000406a848f000a06d487f404b80ae00ba01dc00103ca0354247800522aa4dbc13d822721fe0ae40638079113d00be01783370002033401d8005009612542228ceb00fa077201dc00100aa00040258075019a33ac00280c1001e0a5454892fd018a00ec03c831d113e0f1c15c865f0bea17cc44982ab09de10bc08d82808097012c01b80550001012e1738001019a1264222807519d600940ea831d052a09840258379000a2a440de82810e220e3454e83cb00ca0d3c010406586f6202c7f390230c1609640f2827c809700040668214808f0324000403b860e43d2017c0a1066d007e8a78000801b16fc0068c110e923032006c7430eaa303a002c02b00020014006849903a214e4452801f00620a545488a732376008c0c58047055611c41b7804b00ca00ec39a802f06aa163c392850b00dd01960028082808f00040e8829514e6005c0028ceb0a7212644a58081011a023c331828b008d016e4528054803f000400688a501150036002859d001a026c08a8280801b0004002806500e60034036858b19d6030400782c3066e149c033837907b20f6c02d801f012217ac8fa401f800201dc18e89ff08a603e400f807e80e701cc000405b80020014060800f0b160cdc161852700ce0de41ed8ceb051a0abc02d807513fd019e01c81a712de169c17440658002003403680050b161674675849b00620a5417e808109b2019432f86630bd21134033830307b60cd4392837904fe483c56f4083848a0ba4041832c80cf00040028ceb13fe0c741ec83b5269623fa032c0010056001414a82fd093600c453a83bb015203fc1ed8471056a00f6000806704f10036000802b00da0014675803d019a003424d829505fa4bf4062808104621364011801704ca4954032837901121cec07f80af031d0226000849b0b161674331844d0162012c56f400d80020334002803d00da167467580750122125403e91f5243e140408c88c9088a08c452a85e3001a0cfc1a0820704c20c82036c0050586000400280750b3a33ac036890f23ea487c28085eb01121cf418e86e9013d0226000800519d60c0c14885bc80db0014140800500ea01b42c5859d19d6045405283590a66238423991890de6022418986c10a390296000800500ea33ac37280a50e7602b439b835b0112073c34c80fa815b1cec374800500ea14f403f8d6f012202a600086fb000a33ac24d8a4d0e6617a403b40a5800a16742c585d3000200142ce858b00da0294060800f010e045c2a685f5055a197c04840a5966e2cb43a88b3880db0004002806d052a015400080050b3a01b414a92b5243e143c04fc3590501026e00282c280db000400280c10136027c287806d243e015204fc0010b1616742998359028e462447086f314e60c4c18180310e3e005c0b687250d821b0c231409b800a0a02048c0010117001402a406d80021454060850f08820d1c002807519d6126c040816d0dca261404486630e6601b2044c0010d3e26142f08a4c810700040608b45001d020600083070626072c488405b8002001402d407f8002072c9ae4077800227fc48840758002042405d8177061d01ce08480bb061d016e4648054800b000424780d5239a001202bc64300010016000807506a6123c06a805f00b2016c222800500ae346c90f831d0a0a14342858fe31f9601cc03b83db04be0d2416e93d880ef43ac39282ee80e703d4039896904f101ce16d8122802b00545574057800201dc18480050b2201d41a9848f01aa017c02d8445096a3f2c374844b089a01cc30191ad052a198c02b85ab0046031c10a8a03067e37cc875818f0a3e064c26a89f70ab901de0008353091e035402f805900b6111418e86d90d061a3c36a8fe3117e0a9c2fc40758002035424791cd00020d4c24780d500b2016c222806300ea229490f84b90b1a465494384f10a16164495a8f750a4e01dc72b8e5900fe38fa03bcf7d0a4e01da03fc60f0e5a120c1f4814080ef0004060800f0072133c2d383db1ea101d600080d500c60d4c247805f00b2016c22280c1001e00142c8859b00ea46b414a82fd0046031c18e8fcb096a0ac454e81bd0dd20854225844d0b56198c91089730e5637cc28f818f09aa064c7ba85270aae216442e8839104215d40a8847d1f5d01d600080d500c60d4c247844500e60c24341868f0daa22fc153851880e70c747e58234800b001400040638002123c23284b480bf000403c81cb0185016e00080d5091e0a440e780c680b32bfc000405780020a5415c40539ebe002c7bd40499eae002c7b340458002015c8e7403b8002074429c819108ae0d7201bc8a5000100ce06a82e48057027c000c05b005600040f380b8800302e402d802b213202dc0318001001e0c0402d803706a600ac0198074805700ec015805b247602e201dc05b005600dc007859b00764c14150805f0262000201dc25b00b500ae01d80b7005600040408045001e012407580b90346016c29384b90b22)) (q (ReplayFast.packedGroup 6 0x47ea01dc0d70075011e01c8085003200140119147011600442178047011a054c28b86b10c061e2c2d581c8808f004421780850032001401191471d160084045835300020034288850b0dca00ac2fe85ab0b7647ec0f78357012d00ae00c8011085e3a2c04585d5218e1e444149245250200ac025400d8032008c1a986010726180c0068317060a0c4411085e50b8601cc84e8046811b006401191471d16119c008835300da11242f0808d0c0616ac2e191fb213a07ba046c5110be20af49c4917881170064012801c8113480c95a802e810700440448039085e020a044c0390032004409e801d04b6014a041c011007e149c01c847d01060044844881d09ba0fa48de822b034600740938a9900a9020e2ca80208023004400480188103008c9284001827e000203fc12d0001001600280bc80fb00148e880008057001409940038056000a028c051000101ee00281c080f300ac2144077800a266203ac005097901ce015832880e308c4000406f80560b1a036c2c5000101ae0028f3880cf380c0004065921e0002031c02b057501864a9800080bb0314000405b906a000202cd0270001015e03c800080ab00147a14053800a3d02025c0051f4101260028f448033001400c404585320002021c00507c1010600283e2807b001413b403b800a3e5a01cc0051e7900d60698000806701c40004031800a3c9a017c0c7000100b60618000805312ec0004025819e0002011c48f0001005e03e800080130014000800900c6033c70740098002001424784650962164400b80090b560fe405a8f471e86068c78940178b8a002200ac00100f6085c25d40138056000427a812f018d0026002801300020024232840b002e10d44e6802d00810026000802b000a123c00a8aa709c21194927909906a6464425889cd0a2204fc0118223103202ac2fc804320e208641b28b2b04520e7c1c5825302de0c7c7a38001154e123c23284b10a0a144c28883f900120094017802918262cfc6138bc3026e1aa2014c74d17822cec611802917a900be5978be7176a2fb45e3884f1d7e0c92012c0250e921d445f48b31176e2f24014c325257e4662012c02517962fd45f58b3317720c943528780804b00143b18b41178a041405a400980022a9c24784650962144400480f30ea21d8c5c940238002123c2328029096100860028f46803f001413a401d800a383a00ac0050027224c927827480130004553846500122dc4288929a80132d8c553924f21324644007800916a60054111801280131b748c88b6b154e493c8cd88bb2092007459080090bf1007600080050056119424784e70a2631348a38b69024a109c5a68b7303ea1d5c79b4009800200ac0028b6308ca0024007848f010e2d3455a85f32622033c5b784b1154e164426a850516ce0ccc4e680ff16ea1d247bc8e1f0ad6476a00ac143067201746df8aa68013002400e801f00290076000800516c64f3400792f3002210bc79e4015800201149e68009091e451c5b1800f00fa487c8ea85091642021c5a6800516e207c41018b53020e2372009cb21010e2d32004c00525e600245a9820b002500460028f3a80130014166800916ca4bcc00581290022004e90e8f3a8023000400286b316c607c41028b4d06460b6446588b30cca2dc42f8850f16da47d45b384151e79002e0028ec8801300149798f3b09ba2d92003c74300110016000800b000a0b0c003805a800b0004005855f000a0b9c0188055002a04aa002c001005e0014010800b0182003c4a8860d0f321e443bc8db309de243c1b993bb00260044896827b042628e200ac0010056001490f84fb114a1254005807306a611ac09085c5045218e2005c0011fc6000400280d500ce01ac02c8033091e0304007802f0072007402484b5089a0054029847f00162e947ae8f750f5e41f2005c001000a0084060800f005e00e40058f5b03de043200ec001000a008402c803301aa019c060800f005e00e400e80231eca3d5c7b5819d0b2a0272011c0010182003c00280d500ce016400e806b004200cc0178039085e3d6c0f78531027500761608f5c802b0004247829500ae0192003c001006601d46758295002a001c1458a4d0bd20f7a003c001006633ac03a8015003a0a541f7800707be08f40f585e900460d9c2fe402380020a54019807519d6005400383df0bd208f430d861d0d3e1b9430040078002186c30e845d089a00cc6758075002a007400384990e6a4d7c0eb8023002e22a42c786a109f2142c34f814500560aac03a8ceb005e028c00285ab01a21b1c05f8061036600ec140401d800200749af828b002e46e200ec001052a12641ef823d12220c5c03d88e5070200748dc4015806601d4675830706061ba41268025006a18042b285e100290096019807519d6009401ac001005e00cc15590c70f2a20843748303060e229467580750182003c01c85650b5605c41ff402580021ba41818307093215942e4802500ca46e47ff8984804b00043748303060e0a540028731006a03dc869802301fa15fc5394015800241bc201832e800f0004019807519d60a541f78499005e028c00280c1001e07540128445235a0f7c0118a9d049a085490d8335000e09e401e9213055616ac83591fb09aa00544b481b0806700cc000403b8b5e047c5c38b8a805f000401786430076) (q (ReplayFast.packedGroup 5 0x140a003c011000600640118113004a002c19f8529007e08e40438aa9000e2aaa008c0030032008c36a80170dd2007400980350066145c0088067000a00aa008c019004600440d9805f06a60c7400a8005007d004e00e86e90032008c00b86d5001e000c01d801106a6004c044846700ba00bc00f8049063a06cc02b801b005200b410481ff00dd007637486d5001e004400c83530046292c00e8089005e012200ec01900460044525805f002e1b540018353006a145c002802b007e019c018401b87421cec019401786820092007c00300220064011859b004e016c5258041157600941a0856c800700ec0088019072a0e7c007859b00b6292c55a8abb0ea61d945628ac100062422007c03b07160e7c1ca80110032008c01b801d0896119c01c800500320d4c011802b008e00b400b801b001e05fa00ec01d003100ee00c803b01021c9201dc019004600ec01e846904b6004a01ec03b0086006401183310376010400984670079010600c859b0add00ee0218011066206ec01940398d061a3438f402f878e01140174037a4d2051c0174035806a2bc4577874515d100d601a8b1f0ebe2c2a01ac7470ea62c22019cac5156a1d1c561400f83260562006c0370066003a001c02308ce000c0068436806300e401d831c804b01c4020400b80e2002a008c019004a00140128469004600ac023803500ce3fbc03b801080030004018404980be017418e4047804600ac0188058802f00441a1800f802e003a008c011001d00fe04c800e807709440074039847e003a01bc167001d00d6026800e8067013c0074031806a003a015c033001d009e02881ba800f1c1c0034003800601e2006c1350019007601184b4802f00cc049401180660252005c33d0081000600c8005004a0074008803f014e1e4400080171036012400883e906ee00dc02940058002005c40d807c8003000400c800b000a11a47f080230022494403d872515f610bc01c4003800601fa006c5790afe018c017400b803a001401c800b00320204000c08b0002001401c800b802210bc3ba80110016089c4ea400b8032004402a85ab085e22b40188069007e0084387800b00a6166c00691af079e1e643c8879509aa203c41487850d62054c906851b059a0b84278806b0e4a106c1bf8bff0ece270a006c19300c207ba005c0110a4e165426f85a7247a1354013806a800b020c00540018106002c00082270022022c4ea803880030064010808b002200fc01191470b22011c035800100da14942d34001802200fc045802100323a2c01191470b2201ac01d842f010a0014000800d0a2e1444374802b0bfa16ac2e391692716) (ReplayFast.packedGroup 1 0x210032000400180050019000e0078003003200240118011000e0224017835b0d2a038c29a802300ea009419f851f00ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35360 : (runProg 6 (evenMask 217) (s35360,get4 s35360 0) p35360).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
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
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [24, 58] 1 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h24 h38 h46 h52 h80 h85 h86 h100 h108 h116 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s35360 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3578,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z918,Z4532,Z918,Z918⟩,⟨(R Z1737 u38 38),(R Z5773 u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u120 120),Z6912,(R (R u116 (R Z2698 u100 100) 116) u120 120),(R (R u116 (R Z2698 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u65 Z130 65),Z3792,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1162 21),Z4692,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z1971 37),(R (R Z6112 u16 16) u80 80),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2929 57),(R (R Z7077 u16 16) u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z463,(R Z4044 u8 8),Z463,Z463⟩,⟨(R u91 Z1378 91),(R Z4875 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2205 108),(R (R Z6341 u16 16) u80 80),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z3149 121),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4258,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1527,Z5171,Z1527,Z1527⟩,⟨Z2420,(R Z6763 u128 128),Z2420,Z2420⟩,⟨Z3337,(R Z7507 u24 24),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3635,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z980 91),(R Z4568 u100 100),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1791,Z5852,Z1791,Z1791⟩,⟨Z2753,Z6948,Z2753,Z2753⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3833,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1198 u85 85),Z4730,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2017,(R Z6187 u24 24),Z2017,Z2017⟩,⟨Z2946,Z7137,Z2946,Z2946⟩⟩,⟨⟨Z501,Z4094,Z501,Z501⟩,⟨(R u27 Z1395 27),Z4910,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 (R Z2274 u100 100) 108),(R Z6473 u24 24),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨(R Z3206 u128 128),Z7368,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z688,(R Z4382 u100 100),Z688,Z688⟩,⟨Z1549,Z5340,Z1549,Z1549⟩,⟨(R u57 Z2499 57),(R (R Z6791 u16 16) u80 80),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3385,(R Z7680 u24 24),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3690,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1027,Z4612,Z1027,Z1027⟩,⟨(R u37 Z1883 37),Z5992,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2811,Z6999,Z2811,Z2811⟩⟩,⟨⟨Z347,Z3868,Z347,Z347⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4765 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u57 Z2070 57),(R (R Z6293 u16 16) u80 80),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2978 121),Z7178,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4140,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1427 91),Z5055,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u46 Z2330 46),Z6594,(R u46 Z2330 46),(R u46 Z2330 46)⟩,⟨Z3265,(R (R (R Z7429 u16 16) u24 24) u80 80),Z3265,Z3265⟩⟩,⟨⟨Z738,Z4438,Z738,Z738⟩,⟨(R u91 Z1592 91),(R Z5647 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2573,Z6840,Z2573,Z2573⟩,⟨Z3446,(R Z7775 u128 128),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z88,Z3747,Z88,Z88⟩,⟨(R u86 Z1133 86),(R Z4658 u120 120),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨(R u101 Z1903 101),(R Z6053 u24 24),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2855 u120 120),(R Z7041 u24 24),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4010 u8 8) u100 100),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1350,(R Z4836 u8 8),Z1350,Z1350⟩,⟨(R u108 Z2145 108),(R (R Z6313 u16 16) u80 80),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7228 u24 24),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u108 Z595 108),Z4178,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1498 u85 85),(R Z5134 u120 120),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2383,Z6729,Z2383,Z2383⟩,⟨Z3281,(R (R (R Z7452 u16 16) u80 80) u128 128),Z3281,Z3281⟩⟩,⟨⟨(R Z775 u80 80),(R Z4500 u120 120),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5735,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u116 Z2621 116),(R Z6882 u128 128),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3596,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 Z926 86),(R Z4540 u120 120),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨(R Z1760 u100 100),(R (R Z5784 u100 100) u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u37 Z2706 37),Z6922,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z162 u8 8),Z3814,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1168,Z4706,Z1168,Z1168⟩,⟨(R u101 Z1985 101),Z6125,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 Z2933 121),Z7085,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z475,Z4052,Z475,Z475⟩,⟨(R u91 Z1382 91),(R Z4887 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2253 108),(R (R (R Z6345 u16 16) u80 80) u128 128),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3160,(R (R Z7299 u16 16) u80 80),Z3160,Z3160⟩⟩,⟨⟨Z665,Z4278,Z665,Z665⟩,⟨(R u86 Z1534 86),Z5181,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2431,Z6770,Z2431,Z2431⟩,⟨Z3351,Z7531,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z992,(R Z4578 u100 100),Z992,Z992⟩,⟨(R Z1815 u100 100),(R Z5871 u120 120),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2774 u38 38),Z6954,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3840,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u86 Z1230 86),(R Z4749 u8 8),(R u86 Z1230 86),(R u86 Z1230 86)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6202,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u57 Z2950 57),(R Z7144 u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z508,(R Z4108 u120 120),Z508,Z508⟩,⟨(R u27 Z1399 27),(R Z4981 u100 100),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u46 (R u37 Z2281 37) 46),Z6493,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨(R (R Z3210 u110 110) u128 128),(R (R Z7400 u16 16) u80 80),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨Z702,Z4402,Z702,Z702⟩,⟨(R u27 Z1559 27),(R Z5381 u100 100),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2537,Z6803,Z2537,Z2537⟩,⟨Z3403,(R Z7696 u128 128),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3696,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u116 Z1031 116),Z4620,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1890 101),Z6010,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2824,Z7007,Z2824,Z2824⟩⟩,⟨⟨Z352,Z3891,Z352,Z352⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4782 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2093 121),(R (R (R Z6301 u16 16) u24 24) u80 80),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2982 121),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4148,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1446,Z5072,Z1446,Z1446⟩,⟨(R u46 Z2336 46),(R Z6710 u128 128),(R u46 Z2336 46),(R u46 Z2336 46)⟩,⟨Z3269,(R (R Z7434 u16 16) u80 80),Z3269,Z3269⟩⟩,⟨⟨(R Z747 u16 16),(R Z4454 u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1603,Z5660,Z1603,Z1603⟩,⟨(R u116 Z2581 116),Z6851,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3754,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1137 86),Z4666,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R u101 Z1935 101),Z6064,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2861,Z7045,Z2861,Z2861⟩⟩,⟨⟨(R Z405 u80 80),(R Z4018 u8 8),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1355,(R Z4852 u8 8),Z1355,Z1355⟩,⟨(R u108 Z2158 108),(R (R Z6317 u16 16) u80 80),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7238,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R u108 Z607 108),Z4186,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1503,Z5141,Z1503,Z1503⟩,⟨Z2392,Z6734,Z2392,Z2392⟩,⟨Z3285,(R (R Z7459 u16 16) u80 80),Z3285,Z3285⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4508,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5740,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2627 116),Z6891,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3613,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z941 27),Z4548,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1765,(R Z5788 u100 100),Z1765,Z1765⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z6935 u16 16) u80 80),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z188,Z3820,Z188,Z188⟩,⟨Z1182,(R Z4714 u120 120),Z1182,Z1182⟩,⟨(R u101 Z1995 101),Z6138,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2938 121),(R Z7110 u24 24),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z484,Z4072,Z484,Z484⟩,⟨(R u91 Z1387 91),(R Z4893 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2261 108),Z6366,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3173,(R (R (R Z7306 u16 16) u80 80) u128 128),Z3173,Z3173⟩⟩,⟨⟨Z670,Z4302,Z670,Z670⟩,⟨Z1539,Z5190,Z1539,Z1539⟩,⟨Z2435,(R (R Z6779 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3372,(R Z7644 u24 24),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3658,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1013 u52 52),(R Z4588 u100 100),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1825,Z5954,Z1825,Z1825⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6977 u24 24),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z295,Z3858,Z295,Z295⟩,⟨(R u86 Z1238 86),(R Z4755 u8 8),(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R (R Z2058 u100 100) u120 120),(R (R Z6233 u16 16) u80 80),(R (R Z2058 u100 100) u120 120),(R (R Z2058 u100 100) u120 120)⟩,⟨(R u57 Z2955 57),(R Z7151 u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z512,Z4116,Z512,Z512⟩,⟨(R u27 Z1403 27),Z5009,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2291 37),Z6538,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3251,(R (R Z7406 u16 16) u80 80),Z3251,Z3251⟩⟩,⟨⟨(R Z718 u80 80),Z4414,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u27 Z1566 27),(R (R Z5547 u100 100) u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2558,(R Z6824 u24 24),Z2558,Z2558⟩,⟨Z3432,Z7739,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3718,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 Z1035 116),(R Z4636 u120 120),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1894 101),Z6030,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2831,(R Z7015 u128 128),Z2831,Z2831⟩⟩,⟨⟨Z385,(R Z3982 u8 8),Z385,Z385⟩,⟨Z1324,(R Z4796 u8 8),Z1324,Z1324⟩,⟨(R u121 Z2106 121),(R (R Z6305 u16 16) u80 80),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7194 u16 16) u80 80),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z560,Z4158,Z560,Z560⟩,⟨(R u21 Z1456 21),Z5086,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u46 Z2345 46),(R (R Z6716 u16 16) u80 80),(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨Z3273,(R (R Z7441 u16 16) u80 80),Z3273,Z3273⟩⟩,⟨⟨Z765,Z4462,Z765,Z765⟩,⟨(R Z1628 u24 24),(R Z5689 u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2586,Z6858,Z2586,Z2586⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3775,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 (R Z1142 u85 85) 86),Z4672,(R u86 (R Z1142 u85 85) 86),(R u86 (R Z1142 u85 85) 86)⟩,⟨(R Z1957 u110 110),Z6070,(R Z1957 u110 110),(R Z1957 u110 110)⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z7052 u128 128),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨Z429,(R Z4028 u8 8),Z429,Z429⟩,⟨(R u27 Z1362 27),(R Z4858 u8 8),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2170,(R (R Z6329 u16 16) u80 80),Z2170,Z2170⟩,⟨(R u57 Z3124 57),Z7254,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z621,Z4210,Z621,Z621⟩,⟨Z1512,Z5145,Z1512,Z1512⟩,⟨Z2403,Z6740,Z2403,Z2403⟩,⟨Z3320,(R (R Z7466 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z883,(R Z4516 u100 100),Z883,Z883⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5749 u120 120),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2675 116),Z6899,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z971 91),(R Z4556 u100 100),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1786,(R Z5848 u120 120),Z1786,Z1786⟩,⟨(R u101 Z2734 101),(R (R Z6941 u16 16) u80 80),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z192 u100 100),Z3828,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1194,Z4722,Z1194,Z1194⟩,⟨(R u101 Z1999 101),(R (R Z6173 u16 16) u80 80),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2942 121),Z7118,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z492,(R Z4084 u100 100),Z492,Z492⟩,⟨(R u91 Z1391 91),(R (R Z4900 u8 8) u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 (R Z2270 u100 100) 108),(R Z6449 u24 24),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨(R u46 Z3178 46),(R Z7338 u24 24),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨(R u46 Z678 46),Z4310,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨(R u86 Z1543 86),(R Z5231 u120 120),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u46 Z2449 46),(R (R Z6784 u16 16) u80 80),(R u46 Z2449 46),(R u46 Z2449 46)⟩,⟨Z3378,(R Z7658 u24 24),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3666,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 Z1019 116),Z4602,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5972 u16 16) u80 80),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2800 u120 120),Z6992,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3862,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1252 u120 120),(R Z4759 u8 8),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R (R Z2062 u100 100) u120 120),(R Z6245 u24 24),(R (R Z2062 u100 100) u120 120),(R (R Z2062 u100 100) u120 120)⟩,⟨(R u121 Z2974 121),(R Z7171 u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u27 Z524 27),Z4126,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1423 91),Z5041,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2317 101),Z6571,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3259 u128 128),(R (R (R Z7423 u16 16) u24 24) u80 80),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z722 u110 110),(R Z4430 u100 100),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u91 Z1585 91),Z5607,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2563 u52 52),Z6829,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3439,(R Z7747 u128 128),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3742,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z4646,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u101 Z1898 101),(R (R Z6042 u16 16) u80 80),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2850,(R Z7035 u128 128),Z2850,Z2850⟩⟩,⟨⟨Z392,(R Z3998 u8 8),Z392,Z392⟩,⟨Z1331,(R Z4820 u8 8),Z1331,Z1331⟩,⟨Z2126,(R (R Z6309 u16 16) u80 80),Z2126,Z2126⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4168,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1489,Z5121,Z1489,Z1489⟩,⟨(R u46 (R Z2353 u38 38) 46),Z6722,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨Z3277,(R (R Z7445 u16 16) u80 80),Z3277,Z3277⟩⟩,⟨⟨(R Z771 u80 80),Z4470,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1634,(R (R Z5713 u100 100) u120 120),Z1634,Z1634⟩,⟨Z2613,Z6875,Z2613,Z2613⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3786,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u86 (R Z1146 u85 85) 86),Z4682,(R u86 (R Z1146 u85 85) 86),(R u86 (R Z1146 u85 85) 86)⟩,⟨(R u37 Z1961 37),Z6094,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2917 57),(R (R Z7071 u16 16) u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4036 u8 8) u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1368 27),(R (R Z4865 u8 8) u100 100),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2197 108),(R (R Z6337 u16 16) u80 80),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z3138 121),Z7267,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z637,Z4242,Z637,Z637⟩,⟨(R Z1522 u22 22),(R Z5150 u100 100),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2411,Z6750,Z2411,Z2411⟩,⟨Z3326,(R (R (R Z7482 u16 16) u80 80) u128 128),Z3326,Z3326⟩⟩,⟨⟨(R Z906 u22 22),Z4524,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1712,(R Z5760 u100 100),Z1712,Z1712⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u120 120),Z6906,(R (R u116 (R Z2694 u100 100) 116) u120 120),(R (R u116 (R Z2694 u100 100) 116) u120 120)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u86 Z920 86),Z4534,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1755,(R Z5778 u100 100),Z1755,Z1755⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u120 120),Z6915,(R (R u116 (R Z2699 u100 100) 116) u120 120),(R (R u116 (R Z2699 u100 100) 116) u120 120)⟩⟩,⟨⟨Z139,Z3810,Z139,Z139⟩,⟨(R u21 Z1163 21),(R Z4694 u120 120),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u37 Z1972 37),Z6113,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2930 121),(R (R Z7079 u16 16) u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z469,(R Z4046 u8 8),Z469,Z469⟩,⟨(R u91 Z1379 91),(R Z4881 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2222,(R (R Z6342 u16 16) u80 80),Z2222,Z2222⟩,⟨(R u121 Z3150 121),(R (R Z7296 u16 16) u80 80),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z645,Z4262,Z645,Z645⟩,⟨(R u86 Z1528 86),Z5172,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2427,(R (R Z6764 u16 16) u80 80),Z2427,Z2427⟩,⟨Z3339,Z7512,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3637,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z982 91),(R Z4572 u100 100),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1812 u100 100),(R Z5857 u120 120),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2754,Z6949,Z2754,Z2754⟩⟩,⟨⟨Z247,Z3835,Z247,Z247⟩,⟨(R Z1200 u85 85),Z4732,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2028,Z6190,Z2028,Z2028⟩,⟨(R u57 Z2947 57),Z7140,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z504,Z4098,Z504,Z504⟩,⟨(R u27 Z1396 27),(R Z4911 u100 100),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 (R Z2275 u100 100) 108),(R Z6475 u24 24),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨(R (R Z3207 u110 110) u128 128),Z7389,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R u46 Z689 46),(R Z4384 u100 100),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1553,Z5350,Z1553,Z1553⟩,⟨(R u121 Z2516 121),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3386,(R Z7685 u24 24),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 Z1028 116),Z4614,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u37 Z1885 37),Z5996,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2813,(R Z7000 u128 128),Z2813,Z2813⟩⟩,⟨⟨Z348,Z3875,Z348,Z348⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4766 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u57 Z2074 57),(R (R Z6294 u16 16) u80 80),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2979 121),Z7179,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4142,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1428 91),Z5065,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u46 Z2332 46),(R Z6598 u128 128),(R u46 Z2332 46),(R u46 Z2332 46)⟩,⟨Z3266,(R (R (R Z7431 u16 16) u24 24) u80 80),Z3266,Z3266⟩⟩,⟨⟨Z739,Z4442,Z739,Z739⟩,⟨(R u91 Z1596 91),(R Z5649 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2578 116),Z6843,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3447,Z7788,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3749,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u86 Z1134 86),(R Z4660 u120 120),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R u101 Z1904 101),(R Z6054 u24 24),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2856 u120 120),Z7042,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z402,(R (R Z4012 u8 8) u100 100),Z402,Z402⟩,⟨Z1352,(R Z4842 u8 8),Z1352,Z1352⟩,⟨(R u108 Z2147 108),(R (R Z6314 u16 16) u80 80),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7230 u24 24),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u108 Z600 108),Z4180,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1499 u85 85),(R Z5138 u100 100),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2385,(R Z6730 u128 128),Z2385,Z2385⟩,⟨Z3282,(R (R Z7453 u16 16) u80 80),Z3282,Z3282⟩⟩,⟨⟨Z776,Z4502,Z776,Z776⟩,⟨(R (R Z1657 u80 80) u128 128),Z5736,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u116 Z2623 116),(R Z6883 u128 128),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3598,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u86 Z927 86),Z4542,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R Z1761 u100 100),(R (R Z5785 u100 100) u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u37 Z2708 37),Z6930,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z163 u8 8),Z3816,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1173 u24 24),Z4708,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u101 Z1986 101),Z6132,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u121 Z2934 121),Z7087,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z478,Z4058,Z478,Z478⟩,⟨(R u91 Z1383 91),(R Z4888 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2255 108),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u46 Z3166 46),(R (R Z7302 u16 16) u80 80),(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨Z666,Z4286,Z666,Z666⟩,⟨(R u86 Z1535 86),(R Z5187 u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2432,Z6771,Z2432,Z2432⟩,⟨Z3352,Z7541,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1003,(R Z4580 u100 100),Z1003,Z1003⟩,⟨Z1817,Z5872,Z1817,Z1817⟩,⟨(R (R Z2776 u22 22) u38 38),Z6957,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3841,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1232,(R Z4750 u8 8),Z1232,Z1232⟩,⟨(R (R Z2035 u8 8) u38 38),Z6214,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u57 Z2951 57),Z7147,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z509,Z4110,Z509,Z509⟩,⟨(R u27 Z1400 27),Z4989,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u46 (R u37 Z2284 37) 46),Z6495,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨Z3211,(R (R Z7401 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z703,(R Z4406 u120 120),Z703,Z703⟩,⟨(R u27 Z1560 27),(R Z5399 u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2541,(R Z6819 u24 24),Z2541,Z2541⟩,⟨Z3407,Z7703,Z3407,Z3407⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1032,Z4622,Z1032,Z1032⟩,⟨(R u101 Z1891 101),(R Z6025 u128 128),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2827,(R Z7008 u128 128),Z2827,Z2827⟩⟩,⟨⟨Z380,(R Z3974 u8 8),Z380,Z380⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4789 u8 8) u100 100),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2096 121),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2998,(R (R Z7191 u16 16) u80 80),Z2998,Z2998⟩⟩,⟨⟨(R u91 Z555 91),(R Z4150 u100 100),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1447,Z5076,Z1447,Z1447⟩,⟨(R u46 Z2339 46),Z6713,(R u46 Z2339 46),(R u46 Z2339 46)⟩,⟨Z3270,(R (R Z7435 u16 16) u80 80),Z3270,Z3270⟩⟩,⟨⟨Z761,(R Z4456 u120 120),Z761,Z761⟩,⟨Z1606,Z5662,Z1606,Z1606⟩,⟨(R u116 Z2582 116),Z6853,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u86 Z1138 86),Z4668,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R u101 Z1937 101),Z6065,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2862,Z7048,Z2862,Z2862⟩⟩,⟨⟨Z406,(R Z4020 u8 8),Z406,Z406⟩,⟨Z1356,(R (R Z4855 u8 8) u120 120),Z1356,Z1356⟩,⟨(R u108 Z2159 108),(R (R Z6318 u16 16) u80 80),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z3111 57),Z7239,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4188,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1504,Z5142,Z1504,Z1504⟩,⟨Z2394,(R Z6736 u24 24),Z2394,Z2394⟩,⟨Z3317,(R (R (R Z7460 u16 16) u80 80) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z859 65),Z4510,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5742,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2630 116),Z6892,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3614,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z945 27),Z4550,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1770,(R Z5834 u120 120),Z1770,Z1770⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z6936 u16 16) u80 80),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R Z189 u100 100),Z3823,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1183,(R Z4716 u120 120),Z1183,Z1183⟩,⟨(R u101 Z1996 101),Z6160,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2939 121),(R Z7113 u24 24),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z485,Z4078,Z485,Z485⟩,⟨(R u91 Z1388 91),(R Z4896 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2262 108),Z6369,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u46 Z3174 46),Z7309,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨Z671,Z4304,Z671,Z671⟩,⟨(R u86 Z1540 86),Z5191,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u46 Z2437 46),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨Z3373,(R Z7647 u24 24),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3661,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1014 u24 24) u52 52),Z4590,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨Z1831,Z5962,Z1831,Z1831⟩,⟨Z2784,(R Z6980 u24 24),Z2784,Z2784⟩⟩,⟨⟨Z300,Z3859,Z300,Z300⟩,⟨(R u86 Z1239 86),(R Z4756 u8 8),(R u86 Z1239 86),(R u86 Z1239 86)⟩,⟨(R Z2059 u100 100),(R (R Z6234 u16 16) u80 80),(R Z2059 u100 100),(R Z2059 u100 100)⟩,⟨(R u57 Z2956 57),Z7164,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u27 Z515 27),Z4118,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u27 Z1404 27),Z5011,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2296 37),Z6540,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3252,(R (R Z7408 u16 16) u80 80),Z3252,Z3252⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4418,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u27 Z1570 27),(R Z5550 u100 100),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2559,(R Z6826 u24 24),Z2559,Z2559⟩,⟨Z3433,(R Z7740 u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3721,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1036,Z4638,Z1036,Z1036⟩,⟨(R u101 Z1895 101),Z6032,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2832,Z7029,Z2832,Z2832⟩⟩,⟨⟨Z386,(R Z3984 u8 8),Z386,Z386⟩,⟨Z1327,(R Z4797 u8 8),Z1327,Z1327⟩,⟨Z2112,(R (R Z6306 u16 16) u80 80),Z2112,Z2112⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7197 u16 16) u80 80),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z565,Z4162,Z565,Z565⟩,⟨Z1470,Z5116,Z1470,Z1470⟩,⟨(R u46 Z2348 46),Z6717,(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨Z3274,(R (R Z7442 u16 16) u80 80),Z3274,Z3274⟩⟩,⟨⟨Z766,Z4464,Z766,Z766⟩,⟨(R (R Z1630 u16 16) u24 24),Z5692,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨Z2592,Z6860,Z2592,Z2592⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3776,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 (R Z1143 u85 85) 86),Z4674,(R u86 (R Z1143 u85 85) 86),(R u86 (R Z1143 u85 85) 86)⟩,⟨Z1958,Z6082,Z1958,Z1958⟩,⟨(R (R Z2882 u24 24) u52 52),(R (R Z7053 u16 16) u80 80),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4032 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1363 27),(R (R Z4859 u8 8) u100 100),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2191 u44 44),(R (R Z6330 u16 16) u80 80),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u121 Z3132 121),Z7255,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z628,Z4222,Z628,Z628⟩,⟨Z1513,Z5146,Z1513,Z1513⟩,⟨Z2404,Z6745,Z2404,Z2404⟩,⟨Z3321,(R (R (R Z7467 u16 16) u80 80) u128 128),Z3321,Z3321⟩⟩,⟨⟨Z887,Z4518,Z887,Z887⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5750,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2677 116),Z6901,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z973 91),(R Z4560 u100 100),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1787,(R Z5849 u120 120),Z1787,Z1787⟩,⟨(R u101 Z2738 101),(R (R Z6943 u16 16) u80 80),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z193 u100 100),Z3829,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R Z1195 u85 85),Z4724,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z2000 101),(R (R Z6174 u16 16) u80 80),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2943 121),Z7128,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z497,Z4086,Z497,Z497⟩,⟨(R u91 Z1392 91),(R Z4901 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 (R Z2271 u100 100) 108),(R Z6460 u24 24),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨Z3193,(R Z7341 u24 24),Z3193,Z3193⟩⟩,⟨⟨Z679,Z4312,Z679,Z679⟩,⟨(R u86 Z1544 86),Z5234,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u108 Z2466 108),(R (R Z6785 u16 16) u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3380,(R (R Z7659 u24 24) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3668,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1021,(R Z4606 u120 120),Z1021,Z1021⟩,⟨(R u37 Z1879 37),Z5974,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2806,Z6993,Z2806,Z2806⟩⟩,⟨⟨(R Z326 u5 5),Z3863,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1254,(R Z4761 u8 8),Z1254,Z1254⟩,⟨(R (R Z2063 u100 100) u120 120),(R Z6247 u24 24),(R (R Z2063 u100 100) u120 120),(R (R Z2063 u100 100) u120 120)⟩,⟨(R u121 Z2975 121),(R Z7172 u128 128),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u27 Z528 27),Z4128,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1424 91),(R Z5051 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2320 101),Z6572,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3260 u128 128),(R (R (R Z7424 u16 16) u24 24) u80 80),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z723 u80 80) u110 110),(R Z4432 u100 100),(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨(R u91 Z1586 91),(R Z5615 u100 100),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2568 116),Z6830,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3441,Z7766,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3743,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z4648,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u101 Z1899 101),(R (R Z6043 u16 16) u80 80),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2852,(R Z7036 u128 128),Z2852,Z2852⟩⟩,⟨⟨Z395,(R Z4000 u8 8),Z395,Z395⟩,⟨Z1345,(R Z4824 u8 8),Z1345,Z1345⟩,⟨(R u46 Z2134 46),(R (R Z6310 u16 16) u80 80),(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7203 u24 24),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4170,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R Z1494 u85 85),(R Z5123 u120 120),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u46 (R Z2354 u38 38) 46),Z6723,(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨Z3278,(R (R Z7448 u16 16) u80 80),Z3278,Z3278⟩⟩,⟨⟨(R Z772 u80 80),Z4482,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1643,(R Z5714 u100 100),Z1643,Z1643⟩,⟨(R Z2616 u52 52),Z6876,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3787,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1148,Z4684,Z1148,Z1148⟩,⟨(R u37 Z1962 37),Z6095,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2918 57),(R (R Z7072 u16 16) u80 80),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4038 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1369 27),(R (R Z4866 u8 8) u100 100),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2198 108),(R (R Z6338 u16 16) u80 80),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z3142 121),Z7270,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4246,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1524 u22 22),(R Z5155 u100 100),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2414,Z6756,Z2414,Z2414⟩,⟨Z3327,(R (R Z7486 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z907,Z4526,Z907,Z907⟩,⟨Z1726,(R Z5767 u100 100),Z1726,Z1726⟩,⟨(R (R u116 Z2695 116) u120 120),Z6907,(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3589,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u86 Z922 86),Z4536,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1758,(R Z5782 u100 100),Z1758,Z1758⟩,⟨Z2700,(R (R Z6917 u16 16) u80 80),Z2700,Z2700⟩⟩,⟨⟨Z141,Z3811,Z141,Z141⟩,⟨(R u21 Z1164 21),(R Z4696 u120 120),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1973 37),Z6114,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2931 121),(R (R Z7080 u16 16) u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z471,(R Z4048 u8 8),Z471,Z471⟩,⟨(R u91 Z1380 91),(R (R Z4885 u8 8) u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2250 108),(R (R Z6343 u16 16) u80 80),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3155,(R (R Z7297 u16 16) u80 80),Z3155,Z3155⟩⟩,⟨⟨Z647,Z4270,Z647,Z647⟩,⟨Z1529,Z5175,Z1529,Z1529⟩,⟨Z2429,Z6765,Z2429,Z2429⟩,⟨Z3341,Z7523,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3639,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z985,(R (R Z4574 u100 100) u120 120),Z985,Z985⟩,⟨(R Z1813 u100 100),(R Z5869 u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2758,Z6950,Z2758,Z2758⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3837,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u86 Z1228 86),(R Z4733 u8 8),(R u86 Z1228 86),(R u86 Z1228 86)⟩,⟨(R Z2032 u38 38),Z6197,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u57 Z2948 57),Z7142,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z506,Z4102,Z506,Z506⟩,⟨(R u27 Z1397 27),Z4912,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2276,(R Z6488 u24 24),Z2276,Z2276⟩,⟨(R (R Z3208 u110 110) u128 128),Z7390,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R u46 Z690 46),Z4386,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R u27 Z1554 27),Z5361,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2529 121),Z6798,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3388,(R (R Z7687 u24 24) u128 128),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3692,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1029,Z4616,Z1029,Z1029⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5998,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2815,Z7004,Z2815,Z2815⟩⟩,⟨⟨Z349,Z3881,Z349,Z349⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4767 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u57 Z2076 57),(R (R Z6295 u16 16) u80 80),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2980 121),Z7186,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4144,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1429 91),Z5066,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u46 Z2333 46),Z6624,(R u46 Z2333 46),(R u46 Z2333 46)⟩,⟨Z3267,(R (R (R Z7432 u16 16) u24 24) u80 80),Z3267,Z3267⟩⟩,⟨⟨Z742,Z4446,Z742,Z742⟩,⟨(R u91 Z1597 91),Z5651,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2579 116),Z6845,(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3449,(R Z7790 u128 128),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3750,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u86 Z1135 86),Z4662,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R u101 Z1932 101),(R Z6055 u24 24),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R Z2857 u120 120),Z7043,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4014 u8 8),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1353,(R Z4843 u8 8),Z1353,Z1353⟩,⟨Z2152,(R (R Z6315 u16 16) u80 80),Z2152,Z2152⟩,⟨(R u116 (R u108 Z3092 108) 116),(R Z7233 u24 24),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z605,Z4182,Z605,Z605⟩,⟨Z1500,Z5139,Z1500,Z1500⟩,⟨Z2388,Z6731,Z2388,Z2388⟩,⟨Z3283,(R (R Z7456 u16 16) u80 80),Z3283,Z3283⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4504,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5737,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u116 Z2624 116),Z6885,(R u116 Z2624 116),(R u116 Z2624 116)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3602,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z929,Z4544,Z929,Z929⟩,⟨(R Z1762 u100 100),(R Z5786 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z6932 u16 16) u80 80),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R Z164 u8 8),Z3817,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1180,(R Z4710 u120 120),Z1180,Z1180⟩,⟨(R u101 Z1987 101),Z6134,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u121 Z2935 121),(R Z7108 u24 24),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z480,Z4066,Z480,Z480⟩,⟨(R u91 Z1384 91),(R (R Z4890 u8 8) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2256 108),(R (R (R Z6347 u16 16) u80 80) u128 128),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3167,(R (R Z7304 u16 16) u80 80),Z3167,Z3167⟩⟩,⟨⟨Z668,(R Z4298 u120 120),Z668,Z668⟩,⟨(R u86 Z1537 86),(R Z5188 u120 120),(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨Z2433,Z6774,Z2433,Z2433⟩,⟨Z3353,Z7544,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3645,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1011 u24 24) u52 52),(R Z4584 u100 100),(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨Z1819,(R (R Z5895 u16 16) u80 80),Z1819,Z1819⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6958 u128 128),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u86 Z287 86),Z3845,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1233,(R Z4751 u8 8),Z1233,Z1233⟩,⟨(R (R Z2037 u8 8) u38 38),Z6225,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u57 Z2953 57),Z7149,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z510,Z4112,Z510,Z510⟩,⟨(R u27 Z1401 27),Z5005,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u46 (R u37 Z2285 37) 46),Z6500,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨Z3219,(R (R Z7402 u16 16) u80 80),Z3219,Z3219⟩⟩,⟨⟨Z705,Z4410,Z705,Z705⟩,⟨(R u27 Z1564 27),Z5402,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2547,(R Z6820 u24 24),Z2547,Z2547⟩,⟨Z3415,Z7736,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3713,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 Z1033 116),Z4626,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1892 101),(R Z6026 u128 128),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2829,Z7011,Z2829,Z2829⟩⟩,⟨⟨Z382,(R Z3976 u8 8),Z382,Z382⟩,⟨Z1307,(R Z4790 u8 8),Z1307,Z1307⟩,⟨(R u121 Z2100 121),(R (R (R Z6303 u16 16) u24 24) u80 80),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7192 u16 16) u80 80),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4154,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u21 Z1449 21),Z5077,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u46 Z2341 46),Z6714,(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨Z3271,(R (R Z7436 u16 16) u80 80),Z3271,Z3271⟩⟩,⟨⟨Z763,Z4458,Z763,Z763⟩,⟨Z1610,(R Z5670 u100 100),Z1610,Z1610⟩,⟨(R u116 Z2583 116),Z6854,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3757,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1140 86),Z4670,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R u101 Z1938 101),Z6066,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2867,Z7050,Z2867,Z2867⟩⟩,⟨⟨(R u1 Z408 1),(R Z4022 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1357,(R Z4856 u8 8),Z1357,Z1357⟩,⟨Z2163,(R (R Z6319 u16 16) u80 80),Z2163,Z2163⟩,⟨(R u57 Z3112 57),Z7243,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z612 u80 80),Z4190,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1506,Z5143,Z1506,Z1506⟩,⟨Z2395,Z6737,Z2395,Z2395⟩,⟨Z3318,(R (R Z7463 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z866 65),Z4512,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5747 u120 120),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2639,Z6893,Z2639,Z2639⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3615,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u27 Z954 27),Z4552,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1773,Z5842,Z1773,Z1773⟩,⟨(R u101 Z2729 101),(R (R Z6937 u16 16) u80 80),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z190 u100 100),Z3824,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1184,(R Z4718 u120 120),Z1184,Z1184⟩,⟨(R u101 Z1997 101),Z6162,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2940 121),(R Z7115 u24 24),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z488,Z4080,Z488,Z488⟩,⟨(R u91 Z1389 91),(R (R Z4898 u8 8) u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2265 108),Z6371,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u46 Z3175 46),Z7312,(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨Z676,Z4306,Z676,Z676⟩,⟨(R u86 Z1541 86),Z5192,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u46 Z2438 46),(R (R Z6782 u16 16) u80 80),(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3375,(R Z7652 u24 24),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3663,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1015 u24 24) u52 52),Z4596,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z5969 u16 16) u80 80),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2796,Z6982,Z2796,Z2796⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3860,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u86 Z1241 86),(R Z4757 u8 8),(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨(R (R Z2060 u100 100) u120 120),(R (R Z6235 u16 16) u80 80),(R (R Z2060 u100 100) u120 120),(R (R Z2060 u100 100) u120 120)⟩,⟨Z2972,Z7165,Z2972,Z2972⟩⟩,⟨⟨(R u27 Z518 27),Z4120,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1421 91),(R Z5020 u100 100),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2313 101),Z6558,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3257,(R (R Z7409 u16 16) u80 80),Z3257,Z3257⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4426,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u91 Z1580 91),(R Z5604 u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2560,(R Z6827 u24 24),Z2560,Z2560⟩,⟨Z3436,Z7745,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3722,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z4642,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u101 Z1896 101),Z6034,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2847,(R Z7030 u128 128),Z2847,Z2847⟩⟩,⟨⟨Z389,(R Z3986 u8 8),Z389,Z389⟩,⟨Z1329,(R Z4798 u8 8),Z1329,Z1329⟩,⟨Z2117,(R (R Z6307 u16 16) u80 80),Z2117,Z2117⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7199 u16 16) u80 80),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z567,Z4164,Z567,Z567⟩,⟨Z1476,(R Z5117 u100 100),Z1476,Z1476⟩,⟨(R u46 (R Z2350 u38 38) 46),Z6720,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨Z3275,(R (R (R Z7443 u16 16) u80 80) u128 128),Z3275,Z3275⟩⟩,⟨⟨Z768,Z4466,Z768,Z768⟩,⟨(R (R Z1631 u16 16) u24 24),(R Z5702 u120 120),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨Z2594,Z6861,Z2594,Z2594⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3782,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 (R Z1144 u85 85) 86),(R Z4678 u120 120),(R u86 (R Z1144 u85 85) 86),(R u86 (R Z1144 u85 85) 86)⟩,⟨(R u37 Z1959 37),Z6090,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R Z2884 u24 24) u52 52),(R (R Z7068 u16 16) u80 80),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4034 u8 8) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1365 27),(R (R Z4862 u8 8) u100 100),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2193 u44 44),(R (R Z6331 u16 16) u80 80),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z3136 121),Z7257,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z631,Z4226,Z631,Z631⟩,⟨Z1516,Z5147,Z1516,Z1516⟩,⟨Z2406,(R Z6747 u128 128),Z2406,Z2406⟩,⟨Z3322,(R (R Z7480 u16 16) u80 80),Z3322,Z3322⟩⟩,⟨⟨Z898,Z4520,Z898,Z898⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5751,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2682 116),(R (R Z6902 u16 16) u80 80),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z977 91),(R Z4562 u100 100),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1788,Z5850,Z1788,Z1788⟩,⟨(R u101 Z2740 101),(R (R Z6944 u16 16) u80 80),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3830,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1196 u85 85),Z4726,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2011,Z6177,Z2011,Z2011⟩,⟨(R u121 Z2944 121),Z7129,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z498,Z4088,Z498,Z498⟩,⟨(R u91 Z1393 91),(R Z4902 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2272 108),(R Z6462 u24 24),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3202,Z7343,Z3202,Z3202⟩⟩,⟨⟨(R u46 Z680 46),Z4370,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨Z1545,(R Z5276 u100 100),Z1545,Z1545⟩,⟨(R (R (R Z2485 u80 80) u110 110) u128 128),(R (R Z6788 u16 16) u80 80),(R (R (R Z2485 u80 80) u110 110) u128 128),(R (R (R Z2485 u80 80) u110 110) u128 128)⟩,⟨Z3382,(R Z7662 u24 24),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3670,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 Z1022 116),(R Z4608 u120 120),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u37 Z1880 37),(R Z5982 u24 24),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2807,Z6996,Z2807,Z2807⟩⟩,⟨⟨Z334,Z3864,Z334,Z334⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4762 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2064,Z6274,Z2064,Z2064⟩,⟨(R u121 Z2976 121),(R (R Z7173 u16 16) u80 80),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4134,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1425 91),(R Z5052 u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2322 101),Z6582,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3262 u128 128),(R (R (R Z7425 u16 16) u24 24) u80 80),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z724,Z4434,Z724,Z724⟩,⟨(R u91 Z1590 91),(R Z5616 u100 100),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2570 116),Z6837,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3443,Z7771,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3745,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4652,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1901 101),(R (R Z6044 u16 16) u80 80),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2853 u120 120),(R (R Z7038 u16 16) u80 80),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z398,(R Z4006 u8 8),Z398,Z398⟩,⟨Z1346,(R (R Z4828 u8 8) u100 100),Z1346,Z1346⟩,⟨(R u46 Z2135 46),(R (R Z6311 u16 16) u80 80),(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨Z3052,Z7205,Z3052,Z3052⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4174 u120 120),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R Z1495 u85 85),Z5131,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z6726,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨Z3279,(R (R Z7450 u16 16) u80 80),Z3279,Z3279⟩⟩,⟨⟨(R Z773 u80 80),Z4486,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1654 u128 128),(R Z5716 u100 100),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2618 u52 52),(R Z6877 u128 128),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3514⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3789,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1160 21),Z4688,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1969 37),(R (R Z6109 u16 16) u80 80),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2926 57),(R (R Z7073 u16 16) u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z455,(R Z4040 u8 8),Z455,Z455⟩,⟨(R u27 Z1376 27),(R (R Z4867 u8 8) u100 100),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u108 Z2201 108),(R (R Z6339 u16 16) u80 80),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z3143 121),Z7284,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4248,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1525 u22 22),(R Z5156 u100 100),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2415,Z6761,Z2415,Z2415⟩,⟨Z3331,(R (R (R Z7487 u16 16) u80 80) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R Z908 u22 22),Z4528,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z1734 u38 38),(R (R Z5770 u100 100) u120 120),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R u116 (R Z2696 u100 100) 116) u120 120),Z6908,(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R u116 (R Z2696 u100 100) 116) u120 120)⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3591,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z924,(R Z4538 u120 120),Z924,Z924⟩,⟨(R Z1759 u100 100),(R (R Z5783 u100 100) u120 120),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u37 Z2703 37),Z6921,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z161,Z3813,Z161,Z161⟩,⟨Z1167,Z4704,Z1167,Z1167⟩,⟨(R u37 Z1974 37),(R Z6121 u24 24),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2932 121),(R (R (R Z7081 u16 16) u80 80) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z472,Z4050,Z472,Z472⟩,⟨(R u91 Z1381 91),(R Z4886 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2252 108),(R (R Z6344 u16 16) u80 80),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3158,(R (R Z7298 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z648,Z4272,Z648,Z648⟩,⟨(R u86 Z1531 86),Z5177,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2430,Z6769,Z2430,Z2430⟩,⟨Z3347,Z7526,Z3347,Z3347⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3641,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z989,(R (R Z4576 u100 100) u120 120),Z989,Z989⟩,⟨(R Z1814 u100 100),(R Z5870 u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2764,Z6951,Z2764,Z2764⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3839,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u86 Z1229 86),(R Z4737 u8 8),(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6198,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2949 57),Z7143,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z507,(R Z4106 u120 120),Z507,Z507⟩,⟨(R u27 Z1398 27),Z4914,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u46 (R u37 Z2278 37) 46),(R (R Z6489 u24 24) u128 128),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R Z3209 u110 110),(R (R (R Z7399 u16 16) u24 24) u80 80),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u46 Z691 46),Z4394,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u27 Z1558 27),Z5366,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2532 121),Z6801,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3390,Z7688,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3694,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u116 Z1030 116),Z4618,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1889 101),Z6000,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2819,Z7006,Z2819,Z2819⟩⟩,⟨⟨Z350,Z3883,Z350,Z350⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4777 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u57 Z2083 57),(R (R Z6296 u16 16) u80 80),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u121 Z2981 121),(R (R Z7188 u16 16) u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4146,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1430 91),(R Z5069 u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u46 Z2335 46),Z6682,(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨Z3268,(R (R (R (R Z7433 u16 16) u24 24) u80 80) u128 128),Z3268,Z3268⟩⟩,⟨⟨Z744,Z4450,Z744,Z744⟩,⟨(R u91 Z1598 91),(R Z5659 u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2580 116),Z6848,(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3463,(R Z7816 u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3752,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1136 86),Z4664,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨(R u101 Z1934 101),Z6062,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2858,Z7044,Z2858,Z2858⟩⟩,⟨⟨(R Z404 u80 80),(R Z4016 u8 8),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1354,(R Z4847 u8 8),Z1354,Z1354⟩,⟨(R u108 Z2157 108),(R (R Z6316 u16 16) u80 80),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u108 Z3094 108),(R Z7236 u24 24),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u108 Z606 108),Z4184,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1501,Z5140,Z1501,Z1501⟩,⟨Z2389,(R (R Z6733 u16 16) u80 80),Z2389,Z2389⟩,⟨Z3284,(R (R Z7458 u16 16) u80 80),Z3284,Z3284⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4506,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1659,(R Z5739 u120 120),Z1659,Z1659⟩,⟨(R u116 Z2626 116),(R (R Z6886 u16 16) u80 80),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3603,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z933,Z4546,Z933,Z933⟩,⟨Z1763,(R Z5787 u100 100),Z1763,Z1763⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z184,Z3818,Z184,Z184⟩,⟨Z1181,(R Z4712 u120 120),Z1181,Z1181⟩,⟨(R u101 Z1988 101),Z6137,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u121 Z2936 121),(R Z7109 u24 24),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z482,Z4070,Z482,Z482⟩,⟨(R u91 Z1385 91),(R Z4892 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2259 108),(R (R (R Z6348 u16 16) u80 80) u128 128),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u46 Z3172 46),(R (R Z7305 u16 16) u80 80),(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨Z669,(R Z4300 u120 120),Z669,Z669⟩,⟨Z1538,(R Z5189 u120 120),Z1538,Z1538⟩,⟨Z2434,Z6776,Z2434,Z2434⟩,⟨Z3359,(R Z7643 u24 24),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1012 u24 24) u52 52),(R Z4586 u100 100),(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,⟨Z1822,Z5946,Z1822,Z1822⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6974 u24 24),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u86 Z293 86),Z3854,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1235,(R Z4752 u8 8),Z1235,Z1235⟩,⟨Z2052,(R Z6230 u128 128),Z2052,Z2052⟩,⟨(R u57 Z2954 57),Z7150,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z511,Z4114,Z511,Z511⟩,⟨(R u27 Z1402 27),(R Z5008 u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2290 37),Z6525,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3234,(R (R Z7403 u16 16) u80 80),Z3234,Z3234⟩⟩,⟨⟨Z714,Z4412,Z714,Z714⟩,⟨(R u27 Z1565 27),(R Z5546 u100 100),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2548,(R Z6821 u24 24),Z2548,Z2548⟩,⟨Z3417,Z7738,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u116 Z1034 116),(R Z4634 u120 120),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 Z1893 101),(R Z6027 u128 128),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2830,Z7014,Z2830,Z2830⟩⟩,⟨⟨Z383,(R Z3978 u8 8),Z383,Z383⟩,⟨Z1319,(R Z4793 u8 8),Z1319,Z1319⟩,⟨(R u121 Z2102 121),(R (R (R Z6304 u16 16) u24 24) u80 80),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7193 u16 16) u80 80),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4156,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u21 Z1455 21),(R Z5078 u100 100),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u46 Z2342 46),Z6715,(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨Z3272,(R (R Z7439 u16 16) u80 80),Z3272,Z3272⟩⟩,⟨⟨Z764,Z4460,Z764,Z764⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5671 u100 100),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2584,(R Z6855 u128 128),Z2584,Z2584⟩,Z3491⟩⟩,⟨⟨⟨Z113,Z3763,Z113,Z113⟩,⟨(R u86 Z1141 86),Z4671,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨(R u101 Z1941 101),Z6067,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2873,Z7051,Z2873,Z2873⟩⟩,⟨⟨(R u1 Z411 1),(R Z4024 u8 8),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1358,(R Z4857 u8 8),Z1358,Z1358⟩,⟨(R Z2168 u110 110),(R (R Z6320 u16 16) u80 80),(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u57 Z3118 57),Z7248,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z618,Z4202,Z618,Z618⟩,⟨Z1507,(R Z5144 u120 120),Z1507,Z1507⟩,⟨Z2401,Z6738,Z2401,Z2401⟩,⟨Z3319,(R (R Z7465 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z878 u85 85),(R Z4514 u100 100),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5748 u120 120),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2646,Z6896,Z2646,Z2646⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z967 91),(R Z4554 u100 100),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1774,(R Z5847 u120 120),Z1774,Z1774⟩,⟨(R u101 Z2732 101),(R (R Z6938 u16 16) u80 80),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z191 u100 100),Z3826,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1193,(R Z4720 u120 120),Z1193,Z1193⟩,⟨(R u101 Z1998 101),(R Z6166 u128 128),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2941 121),(R Z7116 u24 24),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z491,(R Z4082 u100 100),Z491,Z491⟩,⟨(R u91 Z1390 91),(R (R Z4899 u8 8) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2268 108),Z6394,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u46 Z3177 46),(R Z7333 u24 24),(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩,⟨⟨Z677,Z4308,Z677,Z677⟩,⟨Z1542,Z5230,Z1542,Z1542⟩,⟨Z2443,(R (R Z6783 u16 16) u80 80),Z2443,Z2443⟩,⟨Z3376,(R Z7655 u24 24),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z35,Z3665,Z35,Z35⟩,⟨Z1018,Z4598,Z1018,Z1018⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z5970 u16 16) u80 80),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u86 Z2797 86),Z6990,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3861,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1244,(R (R Z4758 u8 8) u100 100),Z1244,Z1244⟩,⟨(R Z2061 u120 120),(R (R Z6236 u16 16) u80 80),(R Z2061 u120 120),(R Z2061 u120 120)⟩,⟨(R u121 Z2973 121),Z7170,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4122,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1422 91),(R Z5038 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2316 101),Z6564,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3258 u128 128),(R (R (R Z7410 u16 16) u80 80) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4428,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u91 Z1584 91),Z5605,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2562 u52 52),(R (R Z6828 u24 24) u128 128),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3437,Z7746,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3724,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z4644,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u101 Z1897 101),(R (R Z6041 u16 16) u80 80),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2849,Z7034,Z2849,Z2849⟩⟩,⟨⟨Z391,(R Z3988 u8 8),Z391,Z391⟩,⟨Z1330,(R (R Z4816 u8 8) u100 100),Z1330,Z1330⟩,⟨(R u46 Z2122 46),(R (R Z6308 u16 16) u80 80),(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7200 u16 16) u80 80),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4166,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1483,Z5120,Z1483,Z1483⟩,⟨(R u46 (R Z2351 u38 38) 46),Z6721,(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨Z3276,(R (R Z7444 u16 16) u80 80),Z3276,Z3276⟩⟩,⟨⟨Z770,Z4468,Z770,Z770⟩,⟨(R (R Z1632 u16 16) u24 24),(R Z5710 u100 100),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨Z2606,(R Z6862 u128 128),Z2606,Z2606⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3784,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 (R Z1145 u85 85) 86),(R Z4680 u120 120),(R u86 (R Z1145 u85 85) 86),(R u86 (R Z1145 u85 85) 86)⟩,⟨(R u37 Z1960 37),Z6093,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2916 57),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4035 u8 8) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1367 27),(R (R (R Z4864 u8 8) u100 100) u120 120),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R Z2194 u44 44),(R (R Z6332 u16 16) u80 80),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z3137 121),Z7263,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z634,(R Z4238 u120 120),Z634,Z634⟩,⟨(R Z1521 u22 22),(R Z5148 u100 100),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2407,(R (R Z6749 u16 16) u80 80),Z2407,Z2407⟩,⟨Z3325,(R (R Z7481 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R Z904 u22 22),Z4522,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5752,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2688 116),Z6903,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z979 91),(R Z4564 u100 100),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1789,Z5851,Z1789,Z1789⟩,⟨(R Z2748 u85 85),(R (R (R Z6945 u16 16) u80 80) u128 128),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3832,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1197 u85 85),Z4728,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2016,(R Z6185 u24 24),Z2016,Z2016⟩,⟨(R u121 Z2945 121),(R Z7136 u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z499,Z4090,Z499,Z499⟩,⟨Z1394,(R Z4903 u8 8),Z1394,Z1394⟩,⟨(R u108 (R Z2273 u100 100) 108),(R Z6464 u24 24),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨(R (R Z3205 u110 110) u128 128),Z7365,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R u46 Z681 46),Z4378,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u86 Z1546 86),(R Z5294 u120 120),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u57 Z2490 57),(R (R Z6790 u16 16) u80 80),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3384,(R Z7679 u24 24),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3689,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 Z1025 116),Z4610,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u37 Z1882 37),Z5990,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2810,Z6998,Z2810,Z2810⟩⟩,⟨⟨Z335,Z3866,Z335,Z335⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4764 u8 8) u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u57 Z2067 57),Z6285,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2977 121),Z7177,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4138,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1426 91),(R Z5053 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2325 u110 110),Z6590,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨Z3263,(R (R (R Z7426 u16 16) u24 24) u80 80),Z3263,Z3263⟩⟩,⟨⟨Z735,Z4436,Z735,Z735⟩,⟨(R u91 Z1591 91),Z5637,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2571 116),Z6839,(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3445,Z7773,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3746,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u86 Z1132 86),Z4654,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨(R u101 Z1902 101),Z6046,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2854 u120 120),Z7039,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4008 u8 8),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1347,(R Z4831 u8 8),Z1347,Z1347⟩,⟨(R Z2141 u44 44),(R (R Z6312 u16 16) u80 80),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R Z3074 u52 52),Z7212,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z593,(R Z4176 u120 120),Z593,Z593⟩,⟨Z1496,Z5132,Z1496,Z1496⟩,⟨Z2382,Z6728,Z2382,Z2382⟩,⟨Z3280,(R (R Z7451 u16 16) u80 80),Z3280,Z3280⟩⟩,⟨⟨(R Z774 u80 80),(R Z4498 u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5734 u120 120),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2619 u52 52),Z6881,(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3791,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1161 21),Z4690,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u37 Z1970 37),(R (R Z6110 u16 16) u80 80),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2927 57),(R (R Z7074 u16 16) u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z459,(R Z4042 u8 8),Z459,Z459⟩,⟨(R u27 Z1377 27),(R Z4874 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2203 108),(R (R Z6340 u16 16) u80 80),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z3144 121),(R (R Z7293 u16 16) u80 80),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4250,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1526 u22 22),Z5165,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2418,Z6762,Z2418,Z2418⟩,⟨Z3335,(R (R (R Z7488 u16 16) u80 80) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R u86 Z914 86),Z4530,(R u86 Z914 86),(R u86 Z914 86)⟩,⟨(R Z1735 u38 38),(R Z5772 u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6909,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,Z3577⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35360 ok35360)
