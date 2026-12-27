import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s10410 : Store4 := (node (node (node (node (node (lf 1106053) (lf 117661972889752) (lf 7305649320498383061004) (lf 1106053)) (node (lf 711654513434574986) (lf 9298226494919463764140) (lf 130855037943876) (lf 711654513434574986)) (node (lf 130303739076749) (lf 3162383) (lf 130303739076749) (lf 130303739076749)) (node (lf 98531217785703672605851654) (lf 13423370312) (lf 98531217785703672605851654) (lf 98531217785703672605851654))) (node (node (lf 13221601413) (lf 64328745918533) (lf 7305649321597894688782) (lf 13221601413)) (node (lf 12886179992) (lf 132507124990128) (lf 12886179992) (lf 12886179992)) (node (lf 1071961176731410598) (lf 3522871) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 13490495625) (lf 136352864600136) (lf 13490495625) (lf 13490495625))) (node (node (lf 900803497552822404) (lf 1071983720075411622) (lf 1441840) (lf 900803497552822404)) (node (lf 26940786647049) (lf 8389615707) (lf 26940786647049) (lf 26940786647049)) (node (lf 1564839) (lf 3342673) (lf 1564839) (lf 1564839)) (node (lf 1695823) (lf 90169080578056) (lf 1695823) (lf 1695823))) (node (node (lf 1171471) (lf 15906726115) (lf 7305703376888051138596) (lf 1171471)) (node (lf 26941055082509) (lf 1024121) (lf 26941055082509) (lf 26941055082509)) (node (lf 12953526449) (lf 3342701) (lf 12953526449) (lf 12953526449)) (node (lf 6107619411) (lf 8707745983091911983112) (lf 6107619411) (lf 6107619411)))) (node (node (node (lf 1204363) (lf 16913170636) (lf 129751768203276) (lf 1204363)) (node (lf 1548445) (lf 13503584176538450182222) (lf 7305757426680649449520) (lf 1548445)) (node (lf 8707709976289488437388) (lf 3375385) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8486466154191170060422) (lf 1966275) (lf 8486466154191170060422) (lf 8486466154191170060422))) (node (node (lf 4764803079) (lf 15369789605) (lf 107761669537806) (lf 4764803079)) (node (lf 29140078370853) (lf 8121131109) (lf 29140078370853) (lf 29140078370853)) (node (lf 26941189365801) (lf 3195205) (lf 26941189365801) (lf 26941189365801)) (node (lf 1695949) (lf 7379508371979579588652) (lf 1695949) (lf 1695949))) (node (node (lf 106507) (lf 16175112361) (lf 1933420) (lf 106507)) (node (lf 92919941079177) (lf 8389500989) (lf 92919941079177) (lf 92919941079177)) (node (lf 3825541145) (lf 3473751) (lf 3825541145) (lf 3825541145)) (node (lf 7449731143) (lf 108860778528776) (lf 7449731143) (lf 7449731143))) (node (node (lf 927828394254614662) (lf 1941613) (lf 8707755005684329529380) (lf 927828394254614662)) (node (lf 59926672416781) (lf 3252619) (lf 59926672416781) (lf 59926672416781)) (node (lf 1630403) (lf 3391859) (lf 1630403) (lf 1630403)) (node (lf 186924762046546) (lf 78074720927756) (lf 186924762046546) (lf 186924762046546)))) (node (node (node (lf 4630585349) (lf 138552693850268) (lf 8781541968785162420236) (lf 4630585349)) (node (lf 10671546511) (lf 140203907735727) (lf 10671546511) (lf 10671546511)) (node (lf 61026184060943) (lf 3506473) (lf 61026184060943) (lf 61026184060943)) (node (lf 4899512329) (lf 109962437656616) (lf 4899512329) (lf 4899512329))) (node (node (lf 10134610055) (lf 15369543845) (lf 7231916388498450808846) (lf 10134610055)) (node (lf 8412490009117514285188) (lf 16712114357) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97318524526761) (lf 3162439) (lf 97318524526761) (lf 97318524526761)) (node (lf 1925327) (lf 76974940848136) (lf 1925327) (lf 1925327))) (node (node (lf 1269899) (lf 1117024664420122824) (lf 130853695766576) (lf 1269899)) (node (lf 97318121808009) (lf 1139548161054703804) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115557073053) (lf 3375461) (lf 106115557073053) (lf 106115557073053)) (node (lf 16040714439) (lf 7305649318299359805448) (lf 16040714439) (lf 16040714439))) (node (node (lf 2080579607) (lf 1639378441399517228) (lf 129754184122416) (lf 2080579607)) (node (lf 103915728511141) (lf 3211529) (lf 103915728511141) (lf 103915728511141)) (node (lf 55531042054213) (lf 3187075) (lf 55531042054213) (lf 55531042054213)) (node (lf 1761367) (lf 8707502790911056789516) (lf 1761367) (lf 1761367)))) (node (node (node (lf 9463472261) (lf 6913040483) (lf 108861181181966) (lf 9463472261)) (node (lf 12953313437) (lf 16175194349) (lf 12953313437) (lf 12953313437)) (node (lf 105015240155279) (lf 3309873) (lf 105015240155279) (lf 105015240155279)) (node (lf 13490512009) (lf 16107552814) (lf 13490512009) (lf 13490512009))) (node (node (lf 13356032135) (lf 1612345298024710182) (lf 8781541969884674048014) (lf 13356032135)) (node (lf 6912598055) (lf 16443416757) (lf 6912598055) (lf 6912598055)) (node (lf 103366442524836) (lf 3178833) (lf 103366442524836) (lf 103366442524836)) (node (lf 13758931085) (lf 78074452492296) (lf 13758931085) (lf 13758931085))) (node (node (lf 918820095354028164) (lf 1117024664285675688) (lf 96768029491236) (lf 918820095354028164)) (node (lf 12416589993) (lf 140204511707326) (lf 12416589993) (lf 12416589993)) (node (lf 17114325167) (lf 3539303) (lf 17114325167) (lf 17114325167)) (node (lf 16040714383) (lf 108860778528776) (lf 16040714383) (lf 16040714383))) (node (node (lf 1261038683667218440) (lf 9298240007368016167116) (lf 129754989428796) (lf 1261038683667218440)) (node (lf 130304812916909) (lf 3195149) (lf 130304812916909) (lf 130304812916909)) (node (lf 7822338331541218279556) (lf 11275427880) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1761479) (lf 129751768203276) (lf 1761479) (lf 1761479))))) (node (node (node (node (lf 1138823) (lf 136353804779672) (lf 96766418878476) (lf 1138823)) (node (lf 1286173) (lf 9298240007367613317292) (lf 129755660517446) (lf 1286173)) (node (lf 846773498580074636) (lf 3211535) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8486466157489772093634) (lf 14228676692) (lf 8486466157489772093634) (lf 8486466157489772093634))) (node (node (lf 13221798021) (lf 59930162274341) (lf 8781388847497343172622) (lf 13221798021)) (node (lf 11208532131) (lf 1666398940121808978) (lf 11208532131) (lf 11208532131)) (node (lf 1071953480082833550) (lf 3350935) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1646729) (lf 138551887888456) (lf 1646729) (lf 1646729))) (node (node (lf 7379454317793297612932) (lf 16175128805) (lf 1540156) (lf 7379454317793297612932)) (node (lf 31338833158153) (lf 17114833147) (lf 31338833158153) (lf 31338833158153)) (node (lf 104465954029718) (lf 3391829) (lf 104465954029718) (lf 104465954029718)) (node (lf 647239) (lf 1114120) (lf 647239) (lf 647239))) (node (node (lf 9961593097067773902854) (lf 16846266603) (lf 7305757420083579682852) (lf 9961593097067773902854)) (node (lf 59926672416805) (lf 8389599297) (lf 59926672416805) (lf 59926672416805)) (node (lf 565315) (lf 3211631) (lf 565315) (lf 565315)) (node (lf 14430150867) (lf 8707754990291166740488) (lf 14430150867) (lf 14430150867)))) (node (node (node (lf 1089541) (lf 14228750492) (lf 130851279847436) (lf 1089541)) (node (lf 12684861581) (lf 13503516619794991923246) (lf 8707746005082144538672) (lf 12684861581)) (node (lf 1433647) (lf 3408153) (lf 1433647) (lf 1433647)) (node (lf 1646665) (lf 16644595832) (lf 1646665) (lf 1646665))) (node (node (lf 4764852231) (lf 15906676933) (lf 108861181181966) (lf 4764852231)) (node (lf 55528357437477) (lf 8121131061) (lf 55528357437477) (lf 55528357437477)) (node (lf 35737416622121) (lf 3227973) (lf 35737416622121) (lf 35737416622121)) (node (lf 1679555) (lf 8412616112101741101100) (lf 1679555) (lf 1679555))) (node (node (lf 122891) (lf 16712081609) (lf 1949806) (lf 122891)) (node (lf 11342766245) (lf 16980599021) (lf 11342766245) (lf 11342766245)) (node (lf 12416622761) (lf 3539287) (lf 12416622761) (lf 12416622761)) (node (lf 5302181903) (lf 129751499767816) (lf 5302181903) (lf 5302181903))) (node (node (lf 927837190347636870) (lf 59930565189677) (lf 103365904662576) (lf 927837190347636870)) (node (lf 33538124849165) (lf 3514795) (lf 33538124849165) (lf 33538124849165)) (node (lf 1728707) (lf 3252619) (lf 1728707) (lf 1728707)) (node (lf 1745107) (lf 78074720927756) (lf 1745107) (lf 1745107)))) (node (node (node (lf 2483134469) (lf 17047404750) (lf 90169483231246) (lf 2483134469)) (node (lf 12819095695) (lf 140203773452463) (lf 12819095695) (lf 12819095695)) (node (lf 61027123585039) (lf 3440943) (lf 61027123585039) (lf 61027123585039)) (node (lf 13490512069) (lf 16107503656) (lf 13490512069) (lf 13490512069))) (node (node (lf 11208351879) (lf 130307497435301) (lf 8707655914397899292686) (lf 11208351879)) (node (lf 8412526037914533249156) (lf 16980549861) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1080961229026328744) (lf 3227975) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1053955576194154634) (lf 76974940848136) (lf 1053955576194154634) (lf 1053955576194154634))) (node (node (lf 1155085) (lf 1117024664420122792) (lf 129755526299716) (lf 1155085)) (node (lf 11879653541) (lf 2089087) (lf 11879653541) (lf 11879653541)) (node (lf 4228243487) (lf 3359079) (lf 4228243487) (lf 4228243487)) (node (lf 13893165199) (lf 96766150443016) (lf 13893165199) (lf 13893165199))) (node (node (lf 5838675991) (lf 1639378441399468076) (lf 130853695766576) (lf 5838675991)) (node (lf 97318390243469) (lf 3227913) (lf 97318390243469) (lf 97318390243469)) (node (lf 11953868501719538221060) (lf 3219847) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 188022327492630) (lf 90169349013516) (lf 188022327492630) (lf 188022327492630)))) (node (node (node (lf 11074084997) (lf 8634112179769926238370) (lf 129751902421006) (lf 11074084997)) (node (lf 10604478616) (lf 132507192107185) (lf 10604478616) (lf 10604478616)) (node (lf 131403519221903) (lf 3391797) (lf 131403519221903) (lf 131403519221903)) (node (lf 13490512009) (lf 109963242962996) (lf 13490512009) (lf 13490512009))) (node (node (lf 9740205143286557491204) (lf 16040911075) (lf 1343524) (lf 9740205143286557491204)) (node (lf 11745435815) (lf 206716307144760) (lf 11745435815) (lf 11745435815)) (node (lf 134153036562613) (lf 3211601) (lf 134153036562613) (lf 134153036562613)) (node (lf 1941709) (lf 78074452492296) (lf 1941709) (lf 1941709))) (node (node (lf 918828891447050372) (lf 1925227) (lf 107763145932836) (lf 918828891447050372)) (node (lf 11879653513) (lf 1040509) (lf 11879653513) (lf 11879653513)) (node (lf 17114325151) (lf 3195245) (lf 17114325151) (lf 17114325151)) (node (lf 22549217352) (lf 129751499767816) (lf 22549217352) (lf 22549217352))) (node (node (lf 1253527) (lf 9298240007368016167084) (lf 130854501072956) (lf 1253527)) (node (lf 130304007577741) (lf 3244301) (lf 130304007577741) (lf 130304007577741)) (node (lf 8412634141899923931268) (lf 13087604776) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1761431) (lf 90169349013516) (lf 1761431) (lf 1761431))))) (node (node (node (node (lf 1204359) (lf 136353670561944) (lf 107761535320076) (lf 1204359)) (node (lf 1286299) (lf 1957999) (lf 130855172161606) (lf 1286299)) (node (lf 1062952877965025444) (lf 3293455) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 7896134315035445444742) (lf 15302418532) (lf 7896134315035445444742) (lf 7896134315035445444742))) (node (node (lf 1105927) (lf 13134604257418382426148) (lf 96766553096206) (lf 1105927)) (node (lf 15235063971) (lf 2056403) (lf 15235063971) (lf 15235063971)) (node (lf 1071961176731410574) (lf 3547567) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 876623) (lf 7379472332187444281368) (lf 876623) (lf 876623))) (node (node (lf 900812294652502150) (lf 15504023721) (lf 1605700) (lf 900812294652502150)) (node (lf 31339370061833) (lf 16980599019) (lf 31339370061833) (lf 31339370061833)) (node (lf 3825639449) (lf 3490133) (lf 3825639449) (lf 3825639449)) (node (lf 909391) (lf 96766150443016) (lf 909391) (lf 909391))) (node (node (lf 9961593105863866925062) (lf 16040943843) (lf 7305793448880598712356) (lf 9961593105863866925062)) (node (lf 33538393350157) (lf 1024065) (lf 33538393350157) (lf 33538393350157)) (node (lf 581699) (lf 3309935) (lf 581699) (lf 581699)) (node (lf 963886882651390098) (lf 8781541966586139164680) (lf 963886882651390098) (lf 963886882651390098)))) (node (node (node (lf 872488965) (lf 16913170588) (lf 7231916387398939181068) (lf 872488965)) (node (lf 1302559) (lf 13503584176538449985582) (lf 8781541988576371720240) (lf 1302559)) (node (lf 26941189316623) (lf 3490073) (lf 26941189316623) (lf 26941189316623)) (node (lf 4899528773) (lf 16913031292) (lf 4899528773) (lf 4899528773))) (node (node (lf 9597689991) (lf 15906676901) (lf 129751902421006) (lf 9597689991)) (node (lf 55528894308389) (lf 7852564565) (lf 55528894308389) (lf 55528894308389)) (node (lf 1369121227842879528) (lf 3293509) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1925325) (lf 1080973873275011116) (lf 1925325) (lf 1925325))) (node (node (lf 1155211) (lf 16712081577) (lf 107763951239216) (lf 1155211)) (node (lf 11879653543) (lf 16980549869) (lf 11879653543) (lf 11879653543)) (node (lf 12416622745) (lf 3318163) (lf 12416622745) (lf 12416622745)) (node (lf 7449731087) (lf 7305604282303086018568) (lf 7449731087) (lf 7449731087))) (node (node (lf 927837191354310794) (lf 1639378441399517284) (lf 107763951239216) (lf 927837191354310794)) (node (lf 59926403915789) (lf 3383707) (lf 59926403915789) (lf 59926403915789)) (node (lf 1859779) (lf 3449251) (lf 1859779) (lf 1859779)) (node (lf 1745093) (lf 7231763265011608305676) (lf 1745093) (lf 1745093)))) (node (node (node (lf 4630618117) (lf 14362984606) (lf 1163278) (lf 4630618117)) (node (lf 1302671) (lf 9372026984762366017742) (lf 1302671) (lf 1302671)) (node (lf 11142328850567662002214) (lf 3522863) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 13490512069) (lf 95669054717996) (lf 13490512069) (lf 13490512069))) (node (node (lf 13355835527) (lf 1892455) (lf 7305757407988951777294) (lf 13355835527)) (node (lf 3154452519) (lf 16980549845) (lf 3154452519) (lf 3154452519)) (node (lf 1080969475564863656) (lf 3162443) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1679557) (lf 7231754255613330292744) (lf 1679557) (lf 1679557))) (node (node (lf 1206980094170578948) (lf 1080990369708572840) (lf 130855037943876) (lf 1206980094170578948)) (node (lf 12416524453) (lf 17114816751) (lf 12416524453) (lf 12416524453)) (node (lf 17114341567) (lf 3408231) (lf 17114341567) (lf 17114341567)) (node (lf 1958095) (lf 103363220307976) (lf 1958095) (lf 1958095))) (node (node (lf 1253401) (lf 139104396091627) (lf 107764756545596) (lf 1253401)) (node (lf 130304007577765) (lf 3326217) (lf 130304007577765) (lf 130304007577765)) (node (lf 11953940559313576148996) (lf 3416479) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1761491) (lf 1146892) (lf 1761491) (lf 1761491)))) (node (node (node (lf 13221568645) (lf 1876069) (lf 130851414065166) (lf 13221568645)) (node (lf 105563720745112) (lf 16175194289) (lf 105563720745112) (lf 105563720745112)) (node (lf 131403384938639) (lf 3359031) (lf 131403384938639) (lf 131403384938639)) (node (lf 1646789) (lf 16107700288) (lf 1646789) (lf 1646789))) (node (node (lf 9740205152082650513412) (lf 16040911047) (lf 96768029491236) (lf 9740205152082650513412)) (node (lf 1384489) (lf 2040053) (lf 1384489) (lf 1384489)) (node (lf 134152768102564) (lf 3244369) (lf 134152768102564) (lf 134152768102564)) (node (lf 1679501) (lf 6493893499862860808200) (lf 1679501) (lf 1679501))) (node (node (lf 918828892453707914) (lf 7449976939) (lf 129753378816036) (lf 918828892453707914)) (node (lf 12416524425) (lf 1040505) (lf 12416524425) (lf 12416524425)) (node (lf 12953559225) (lf 3244397) (lf 12953559225) (lf 12953559225)) (node (lf 5839167571) (lf 130851011411976) (lf 5839167571) (lf 5839167571))) (node (node (lf 1253513) (lf 8855504637150434525356) (lf 108864805060676) (lf 1253513)) (node (lf 103915460010125) (lf 3293453) (lf 103915460010125) (lf 103915460010125)) (node (lf 1630279) (lf 13087703092) (lf 1630279) (lf 1630279)) (node (lf 14430036119) (lf 6936714439023520940044) (lf 14430036119) (lf 14430036119))))) (node (node (node (node (lf 1335431) (lf 6107586587) (lf 108861046964236) (lf 1335431)) (node (lf 1286285) (lf 61030076833839) (lf 130857722298476) (lf 1286285)) (node (lf 1062946280693858444) (lf 3326223) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8486430125394151096454) (lf 15436636262) (lf 8486430125394151096454) (lf 8486430125394151096454))) (node (node (lf 1006706695) (lf 15369789637) (lf 103363622961166) (lf 1006706695)) (node (lf 1351717) (lf 137455329886418) (lf 1351717) (lf 1351717)) (node (lf 1450033) (lf 3178821) (lf 1450033) (lf 1450033)) (node (lf 12175328519692063621130) (lf 7379472335485979164702) (lf 12175328519692063621130) (lf 12175328519692063621130))) (node (node (lf 900812294652502148) (lf 16712081637) (lf 1622086) (lf 900812294652502148)) (node (lf 10920724719606218145828) (lf 2072701) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8120639541) (lf 3359063) (lf 8120639541) (lf 8120639541)) (node (lf 647183) (lf 107761266884616) (lf 647183) (lf 647183))) (node (node (lf 783713206178758790) (lf 16846282987) (lf 8707745998485074772004) (lf 783713206178758790)) (node (lf 59927477755949) (lf 991297) (lf 59927477755949) (lf 59927477755949)) (node (lf 1614019) (lf 3482023) (lf 1614019) (lf 1614019)) (node (lf 1744981) (lf 8781713103371979554824) (lf 1744981) (lf 1744981)))) (node (node (node (lf 2483101701) (lf 16913105052) (lf 7305793435686459179020) (lf 2483101701)) (node (lf 10671579279) (lf 140203907735783) (lf 8781541995173441486908) (lf 10671579279)) (node (lf 61026184060967) (lf 3375401) (lf 61026184060967) (lf 61026184060967)) (node (lf 4899528713) (lf 17047249022) (lf 4899528713) (lf 4899528713))) (node (node (lf 13355786375) (lf 16443547845) (lf 130851414065166) (lf 13355786375)) (node (lf 55528894341157) (lf 16980582645) (lf 55528894341157) (lf 55528894341157)) (node (lf 1369129474381414440) (lf 3342661) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1695939) (lf 9150485875051465343020) (lf 1695939) (lf 1695939))) (node (node (lf 1171595) (lf 16174882985) (lf 129754184122416) (lf 1171595)) (node (lf 11342766217) (lf 16980484285) (lf 11342766217) (lf 11342766217)) (node (lf 16711622837) (lf 3514795) (lf 16711622837) (lf 16711622837)) (node (lf 1695943) (lf 7231862342004387381256) (lf 1695943) (lf 1695943))) (node (node (lf 7600842271574514024582) (lf 1639370194860933164) (lf 108863462883376) (lf 7600842271574514024582)) (node (lf 59927477723149) (lf 3178761) (lf 59927477723149) (lf 59927477723149)) (node (lf 1613893) (lf 3506553) (lf 1613893) (lf 1613893)) (node (lf 2007253) (lf 7305550241306580729868) (lf 2007253) (lf 2007253)))) (node (node (node (lf 4630814725) (lf 17047339166) (lf 96766553096206) (lf 4630814725)) (node (lf 1564831) (lf 8855513644349823500462) (lf 1564831) (lf 1564831)) (node (lf 97318524477583) (lf 3211569) (lf 97318524477583) (lf 97318524477583)) (node (lf 1646791) (lf 109962706092076) (lf 1646791) (lf 1646791))) (node (node (lf 13355901063) (lf 1612349146651181094) (lf 8781496933888400261134) (lf 13355901063)) (node (lf 6912548903) (lf 16980549813) (lf 6912548903) (lf 6912548903)) (node (lf 1387172460663054372) (lf 3195211) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 15906480325) (lf 7305541231908302716936) (lf 15906480325) (lf 15906480325))) (node (node (lf 1206988890263601156) (lf 1117024664419893416) (lf 129755660517446) (lf 1206988890263601156)) (node (lf 11342749833) (lf 17114718399) (lf 11342749833) (lf 11342749833)) (node (lf 12819226783) (lf 3457383) (lf 12819226783) (lf 12819226783)) (node (lf 1695887) (lf 107761266884616) (lf 1695887) (lf 1695887))) (node (node (lf 153935386189846) (lf 139104396091565) (lf 108864268189756) (lf 153935386189846)) (node (lf 103915728511117) (lf 3178765) (lf 103915728511117) (lf 103915728511117)) (node (lf 8412670172896167502018) (lf 3383707) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14430134471) (lf 108861046964236) (lf 14430134471) (lf 14430134471)))) (node (node (node (lf 11074117765) (lf 59930162520133) (lf 90169483231246) (lf 11074117765)) (node (lf 12886196376) (lf 16175177905) (lf 12886196376) (lf 12886196376)) (node (lf 855780697969049742) (lf 3424567) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 13490495625) (lf 16107765832) (lf 13490495625) (lf 13490495625))) (node (node (lf 756688309476966532) (lf 15503777959) (lf 129753378816036) (lf 756688309476966532)) (node (lf 22542605918217) (lf 2039993) (lf 22542605918217) (lf 22542605918217)) (node (lf 1396149973103722518) (lf 3293521) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 15906480269) (lf 8707502788712033533960) (lf 15906480269) (lf 15906480269))) (node (node (lf 7527046286980775231620) (lf 16040960235) (lf 7231916400593078714404) (lf 7527046286980775231620)) (node (lf 1417261) (lf 1040449) (lf 1417261) (lf 1417261)) (node (lf 12953559217) (lf 3309933) (lf 12953559217) (lf 12953559217)) (node (lf 6107603027) (lf 7231916385199915925512) (lf 6107603027) (lf 6107603027))) (node (node (lf 1515673) (lf 9298240007368015970476) (lf 129755526299716) (lf 1515673)) (node (lf 130304812884133) (lf 3326221) (lf 130304812884133) (lf 130304812884133)) (node (lf 98530627489893313900199942) (lf 13087801408) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16711868629) (lf 7231862344203410636812) (lf 16711868629) (lf 16711868629))))))
set_option maxRecDepth 524288 in
private def p10410 : Prog := (q (q (ReplayFast.packedGroup 6 0x13fe01381c70076123e179848e89fb073c10940658322009c0e382f705f6125c179806500c600f427d807102a602d40a4830883bb07740f4436782d20d9a177c027038e08ec17784fa89ab074426a4359838a076a0bfc1cb02fd05de0da817685e3004417884fa862b0c541ac44fb8322004401d44f9802a015a15cc2f90676076a09ec2b9027913de0e381da87fb12b40ed40e781d2038c07383fc8937005424d817289eb070c0ed44b9804e00f219ac4970931055e12e81c506690486015818081ef055c0904085811603dc02e4051810a01420bfc02b02fd0d3e006802706e6018c25c803b02a601c409480b5069d13ce014817e850712b40b9427b84f606b4141407980e201e2162c2c5036513c60de8087041512ae01a81d3094912560d2848f867a076a244c1c703b60c1c0324341802603b402b433386660d12079c0f300bd0c06163820885b30c04109815b05b103ee19e8344813f025404f407f810e03ea03dc07f00f6050a034c1d7012a01a2183c307068110d617a83408237071c08d433386660cf2137c00d04de125402b41f38956015a08dc1c3038a123c2448435012a046a09fc13f03e512be01581cb00c5127e0d1804483330684257402f805e05a40cc8324833700bc0cd41cd839a127a277c20f04160ad416282a689db065c1b544eb806a13860b484e0860b08bc182434b83da064c0bc419b83360daa190c25d04dd02ce0678320800f001c059413f827e0d2a274c039028507960fa81e486d707441b541bf847a0952080c1bf0202007c02f40fb837e03ec02e4189847e0622273c0e100ad12be0db84ae807f006c01f4377812a075c262406b83b201ac04884c486d3015c1bb817484c7098c13082a6846706dc119429784be074414c8296846708cc1b444c781c2030426484c70979139601681a1008112be11584ae89c706540bd44e1832e0c9226fc1a9036209f226ec0690062050a26dc25f053609f225ac1cd0969136612f829904f9135e01081b9032a08c40bd403f81ae00fa26ac23d010113360ea81b2898707e404042f185e205d202cc1b90042016225ac027093d086e052821a894f003402a437583a20a5e11e82968477009c031422981d212f210dc2290476086a08dc11b03b201b21b9c02700c90dc6088849886db065c0c3436b847a061a1a9c1d3006a01a21a7c00d06a50d160e184cc85d3058c17442d783aa0b5a192c1cf094d05ce0b1817282eb058c0ba418182ca0602031c04b00c505fe0b2817e80ab012402a432383a212d218ac32506290c7e1b6831e860f0c8c18341a786e6069a19bc34f06890a8e1ba82a286670dac199433586e20cd20d3c337034d0cd619a81a68933072c0258498895f00740bd4183809a12ba040c1690305019e027806680df013c037405180a202020f2c16b03c90176026805c80bf013402f417982ce05e20c4c169031106160b48184843705b410d417782ce05da0bdc16702f501a6027806880b3013402c406b83b201aa178c32905e10d9e0e881b286cb06d4261434d839e0d9a117c34d06c9089e113822f054d12ce0eb84b2808f068c02342e9802a03b411182e88607012c17883030076018c03a808d0135134e05e823504a912fe02681bd097d134612e828c86a712e401d814906a5133e0ea821486bb0d741374019809a06f4043801900b10bd619182f4895306d402684a8840307c403a8200899b063c0ed404780fa036c022c0450002011a265c167036a07b40118178899300a425c40d581aa050a035c04f00660474035432181ba050a09fc13f064a0c8222cc167036a068400e8458898f0bc417cc37305f10da60b3802302f50b560e182d485470da41514477800e02c216ac2d508ed0d0e1338265054d0b5616a82c9090501b6027806c86170c2c1a142d785ae085a215c16d054d0bfe19182fe85ab0b540e3842a898707b410542d5812a0b5218fc31f027d0f2602784c285ab0b5423b80e709050b560e281c703820f242638439037a021c10b820b041e0b54168c2b505a1131e1e4804d0382130e034800109810f260e384190382130c1e484c5809e00b403444c388ae0fdc00684ba898306f402784bf810e016225ec00d00ad12ee0d284b68973003401e44b780ae125413844b5847a06540c34319869a0c62259c095042902460488093028512c605b823686bf0d341af44af8372017a180c1b104290bbe180837105dd12b6194833a89570bfc191834085e70dac179435b86e60d6a24dc37700ad0ca61b9832888b307b40bc437785fe0c8c197404180fa01021b3c1f904290d5e0f582a682b3056414b4353818e04fc24d830e86930adc09e431d86920d9c1ab430b86ea0c2a18dc37506350bb6176831d027d0c361bb8352861301dc09f849b06110bae175830c876f116423880ed08050d1e1bb834682830b0c16c4125876a06341db41238246050409244a9810e008402c44a783f206121aec35d06570dac195418782d2061a02dc04d004206e402d44a5809e01aa18bc01301c2015c09682f906e60c5a174c05705f60ba419581748947058c111801702e9128612f81b2893f044403240578092015a24ec02900790196025806486630dc4198449b86ee0c7224cc02b00c9125e1b88300892b0d7c1a682fc892707740f9449184320892066c0d9019a050a11bc219046d) (ReplayFast.packedGroup 6 0x2d623a80eb08b5010602084a280d7005417c832900aa05d40b9808300d50286075847880d708740f381168093011c0244065888603ac21d40498092024c02480ef002a015c17d832b02ea087414f82f9067601941ac841d04be039c05a841880cb06ec26d806a8093105407783c301be0054024808300ca129a024c027038e0a7c00a8049043a05d40e58327065e125c17a80a1097101260dd827d0416098402440ef8062112205ac11b02620dd2050c149004e0dcc03180b5011d027e01883da811f01c40a9830880d70d64217406983460952018c031006701a40eb82f10066046403d82ab02c2027a018c03100cf011c1e14031832200c2016c1e7005901260f584ee806300c4024804701ee0f0a024c015011e00c6024806700920054035829d021205341118031084501ae024801500d6088c084814c80d701ac0cb839e80d7039c210404980d603bc14e80df01a6011c093842f0776071412e80a7002a01240b1835906760ce419e8329034e0cc4179817502e6087411081df08ee0474270841880d701ac14e80150212028409280f10062032c1cb81970871028616484b680d7034c0358127002a02840874125806210da08dc197037d043e28b839f032e046a084c1a50a2d03de0e380ed09ee0ce419e849705e60d3a077c0d301de109c035c15f00d5036610e83688143145c16484ba812b0a0c0ed4093802a023e0e381f280d703c409a406781da107a028c1ef06ad01060e283fc806307140f9402d858e03da002c44109d600c4035818b031a00b40c883e3051a005419282f905fa08bc1af82f701d201240b180d907ca09740ab832104e20b04110821f04ba075c04a8133042e042c08782d3011e0a24002823900a20d541e68207054500b6016804100fa011403381d3030a024c1a94067817a00b400a80a101d20c9417e831900ce04b2050c0bd005a11a418b8067819e0374085806680f30714145406b821204e40358079038a11ca03cc031021211c409c806b028601e40ed833f045e00d423980a1046a0a2c08584aa80f30ba400a804902c601e409281da8287124428b406b850a01ac287846e80d7070c014806a82730ddc08483d2824b0cec19c833d06520cc4179850502ea088413581a703be11bc08ec4c90166140c0a480b7018e07a419b8310821300c42248015064a0be419d80e90936076c0c981e70a2a143c16382d501ef0224106407780e601dc18581dc812707f4049403f80fa068c01f40e7802a032e15c8056813b0afc101409b81c21172020c01b0081023e0eb84a480630f240184079838a070c246406b80220d1419d8339067a0ca419882f30a0e01e40ba4031806206440c6806b03160fdc037c1d3006a061c11f80f680d7062c0b781470316049403e803f898601aa018c403007e10240378031006600d404781c503860b542088089012a0b5c0a1807b0135023e01a840703b60ce419884f303e212ca03cc011011d01be1408079038a070c03784eb082101be0e08095096601bc0fc81fb05ae047416a807b0286022404dc15d013901e60ed833906620cfc1178079013502860e9836c8137075c04a84b300de07c40fc8217021613cc16984d1082101e600881db06760ca40ba821d00f1023e21a84f30302140c039831c80f3076404a84b300de07ec10b82d7023a0a4c14880ca80a3023c028403f876601f41fc803f0136042407381a3027201141d683a5028a0374067824d04920ebc1d582a905760dbc175809100f20e9a04dc07d0112026c050815d00fa068c02280cf012104e60d180450752037409c403f805a01f401f40cb8286032c15f8252892307140e184eb09190d8e1fe84a2863b124c18e84b0861b0974138428d8a1e0f62140c0d507f509ee1568211892208dc186835081ab128c00b822301c60cac24a814c8197032c06a413384ba0d8c14682d3042d03de1a980f7095501b607a829f045a01b208bc1bb04f6084414040d9838a070c1f2406d89be01b408b81190556058406c813480db129403681330062143228bc01503e707cc0ed40f981f203f20e4c1c909e514560e2844a89bb06340ed435d831a13d2178c1d7012a01b20d4c1a903620a02155c09109b90a561678089041d099600a818d052a13d20e5c19105e104860e58120826f0aac09b4085837a02120a6c35d02e9022e0de808a827b053409e421b84ca086a256c29503b503f60dd80fc852b12b40ba428b84ba0a2a0acc1590529060e01081828a0700a427d40b38386063c2814041805a0102049c0930165040e08184d88a2706342514303804e0c0a288c1f9032e1352287c03509d910ae0b5842a8a03003c1a5c0c108690c7e1158274862706d41a5414f804207b4280413b829e04ea13fc31f0626045207ec2cf04fd022e04580fc89cf004c27340fd803e03f402f44358052063c21a83448793075c04a83c88987037402241cf839e130a27ec1f909f911de00084768a1b024c066450b838e009c0ed8435886a00f2264c18f068a10d426440678122019a0a3c03506d504de0a381368473086411c450984be06ec2664507802206440b94505802a05ca13ac19d03da05da108c1bb04ea0842281c029030109b6163826c864b03a402b419381d212ea0b4c16903260c920c4c169064900e601c818889d300dc2744501837205e215cc1c30571)) (q (ReplayFast.packedGroup 6 0x2c0c6801503e6038421d400b888200fc04d84e701e20bdc24b837101de002c079847f0852028e02780a281e700fc04d80f109ce03840e1801303e6062c17e822f06320d7c005826904ba0c84186821d01e503c6077800b090103be01f809b01de116427380e105fa0d7c0c280f1063e0f6a079c2a105ca0b6c09784d3051103be01f809b0016139c17e835f01c2061422c80a5063e0f9a052c1b503da09d410e81408137116c01f809b063e10fa04dc12908b20f0201fc03f022e116428080a4807f0064202400b801603bc079803f0862053c0b3403f885200fc09983cf0252053c04d4133830a0f5a04dc467030a0f82005c0ef0016067422c831f003203240838397031e0f4a005c19d036a07b40bc800b04ea087422c831f0032055404d8107072e063c1ed41298386063c006807681df03cc00c80ef07da0ffc206803f026503be0878019022e140405280ef07d503ce0798459088903ce09480f302ae0f7c0c7845f050a018a0abc31f04ea0874227843d068203b417e835f03da06d40a040f382ae03cc1eb4157836a07b418f8275033a08740bc800b02aa10fc0c283ca82ab03a419282fd06be05061808272825300640948402826714041da412980320ec4280811780320fca087c019080503ce006818f038613241a281f3067204a419a40a580320eca03bc0e903e5006600c8077031a063c08b83d68133011c1eb407b8792107a03bc07b014a09a403b80990952111400c81bd010e03cc1e1817f06760d1204cc417095204ca03dc0870032029413481bd038601ec04284bf0952017400580df078613c4107808b0606079c163835b06520c3428384548117021c0de804d013101ee0438019014a01dc0de83c5011611440208359089a0cec0c1835b01be01ec107408b80ee055c03b8087014a09a40de804d02aa022c04cc4f103aa0264107410182be10ca052c077088201fc22440778952029403b8444814b02941348019021e0f5a052c4a9010e02940808448814b0294260800b003210ec1a583c2814b00640e180a5091e0502052c449014a064e026816c8283104c0a083b882ff0ca4289843a82ab055421e4077802200a40e18345086a02542568339067a0314156833105e613cc03b84fa821f05bc093810f025a0f741ae8339092e0cc4257817f011a07c42674171877a00141ef416788da0014212410f877600141eb40b7802202cc21a80c1016d0296222812d0895028e0eb810e80d3028c052824100d102de008818f038610d405b813682670014226410f8376059c0dd8133021d031e002841a80e700440398434808304b40c680410022031a0abc4a9089905360e1818d029904ce1668156821f043c13140fd88fe04cc21640c780560d6419c8489092e031c2574099813203f20b6c0990a1105ae04c84cc82cf02640d94163833e08ca035c2cf00d6058606f813480d701ac19d835c825b071c096415d822212220aac18d03860d8a0a6c017095904b6096837082930cc417984f3007606740a640c7816602e40c7843509fe05240634137895a09ec04a40738386063c1ae84ad012a02cc19c833d055a086405b833105e6089410881c90a060d440398136829f02640dd815c80c7009c0e3800f00c5045618a81148283063c0a740ad8022058204cc0ad013205041bf409981320abc056837f01320b7c0b1838e82830b9c1c540ad813202b415a8163071e06bc04c80ad056a058c16e8193071502b60568382826f0d1c24940ad82aa026409b814107120a1404c82c302da05ac14782a7070e0acc15782b7070a0e2c056837c826f0e3c0f3813705ba0e2c1c482470496059a0aac1e706f60e241248137049e059a0a0c1550281043e152810e829709a40a5409981320e320b3c385070205c41c1409982ce06940d781ad013206ac0ff8214835706ac10441ad8356083a0b3c16706fd0696170838a832707fc109416785ca0e32073c0e708fd038e21480e308d9058e161842a826f059c22240c782c60c3c063405180a20792056c4b1015a0d5418d813681c7044424040c981c6032420440e38192038a0c3c24d040903f616282d080bf06f402f40d9802a0b3c07e827901be03620c2c18f098d06060c884f482ef068426540638a1612240ed84ff017e030c19c849700c6054c038827e81f3097c14d80f882770ac409d40018626000427641738322142a0b4c3230002065426a81ad04ce05e40bd81e3044d058e0a9807105d905860c884fe8147006c05140e3876e038c1fd415f800a122a064c09b076d028e06480a3016102761168258812f01f424f407b858e0c3201cc1f903120d3404b803909d201ec04e407580ea080a0aec04f03b212820abc1ef0411053e00780c10939010e0708042829b07b41004093831a024a09ac0150269052e018800482630c8c0008130813703a404d4091829602420a3c16900020c4a021c0eb08d5001e00d8007008503ce00f80f281670ccc0594145838e0dca0a1c197047a095a09cc19106b20c1c25a4135831a032a099c047000904c60db822b09c504b624b833909b904960c880d4823b0634024411b80420c4a08cc191009103de0da81ed041203dc0bb402380460c4a07dc2f301f5045e0c5814e821f06c40fa82d8821308c413a40f7843a09b2078c321043a09d2077c01d09c9039e22d80ed0809) (q (ReplayFast.packedGroup 6 0x34001800f000209a402c805b004206540dc817b024e048c0828151039e090c122800a801b13ac003c009000e101c00180388013000c007800101d2003402b82fd06be014c05280058006001c23e8003080a0004001800f09d600142888480800b08a400482f68003001c0008483063e0004001801a8003001408d801500220014001800f0046049c0648107000210b40938123072a04442434015863e0012008c005006a0c8c0028003001e049c0144009892e12d42144005888a000e1e18003000a064401381c7091200cc05681db021a031419c8497011e08ea002c0170006005400c8127000a001c00881910012007c2888127000a001c1f7807701d2126c25d802d05a900260048438803f049402681bd010e13c40b5820f03ce096c1638507065a0d7c13880df00f6007c02f4019802a0064001401d8312073c0128235039a0c1401540178786000c00a8127000a005a00cc127018d00561e1801909d60054001801782721052001c441003a0f2400e80170006028a00bc007001e00c400b8482806313ac00ec00f003a06f403f8085010e13c402e820f03ce037c1638507065a0ca41af8031011610bc186842c806300440e38036803b003c0c88049003a001c007840709fa0d3427081f9032e056c04684e905de0afc03a401d800e00241f740178062005a007c00f08da003c003814708dd003e1e1800f003a00e6254801a803b003c08d8444801f00ec01e80390036000c22981d100060a7411e8197001e00740ac825b06860af40a1825101a60874073826e807300f401c8018807700f401d80070a22103a01ec445028e00f40038017090a09740ce836501ee020c1b082ff094d00f6003831f08ad00ee00384070073074414e823d02d2056400e402f805e0062009c0e3002500de0c88302806700440b9402b822201e2014c19500dd006e003847c802b000c225401382460e62007c1f70101002e1c9839d02560e62004c1970071000e001821b045a0a6412f81bb02da09e400482cd0596004a001c1930036001c12f800b000610041e88299029e003c18f8464801f10840e3800d0376064408c80d9002a07ca005c00b0006001c00d83d88017001c0058407000705b400184ec801700a4003800b063e11f2005c14f0532003c0dd825f0322046400540298052062c1b5800302d900a6014814f03a2097c14b8299026208f40ac802b02da047c05d8379018211b2015c299001e06ec12f800b81b2010c25e82fb0656002a014c0f90052046414b8131021602d425e82f7092e0514214402984be06ec0278366803b13b401b84e9019a0afc0a1401b833600660038446802f001c2034015808611840728462801705d410e8102800f002c0848445000e006400b80410029005e00c8007002e00c40a581290849006600d80078032007400b8061023a00ac0c680070052005600b8015031a002c05381c306ba02541328339055a125c1988499095e04840a980b9042208dc03b8114805305741e9401d802e063400381c30066027c00a8029003900ce0c68017001600cc03680488067001c1e2801700d6001c09a80e507a900a603b8170803b00141df401b8016029c0394019878e001e00581770032005c0038031088900660058177088a070c0c68007002e005403b8440800f11240be800b000e0a1400c8199088a110400b806b002a06340e181f301ca110a00cc0f501a2006c116829f00d202c2003c047000e11240b1800a800f006423f80190902001c0054019803a00a400c844e805303f400ec00b003a001c239401d802e01ac014801d026900a600b800b045a06ec0b084d8803b039423d4019802e005400580a70135004e02882a6800f01f40dd822d01ae136414c81a3013a03fc09d800680170064005801307f5005e00c83f48017005c00e800a802f002c00b804b001e00a40c781c302ca03ec01d803d018602fc1a280b306760ce424b8331093212bc2798113050e01c40d381e1027d002e0058013003200cc1f4401d802e002c093818f00c5004e0098017003a002c00984f9006211240358064803b0be419d8180802f019c00540138876004c18f8017002602240dd82950169005e009831f0122002a009c00b00aa00fc044801301da06d400e801707b5007606d801d03420e440228179015204f41cd403f8016015401f40898026032a02ac18f012206d4009827503da0d9410480830112015417e835f012603b40504093858e0874023827307b502460c78098807f004c00c81c301ce07ca00bc02903860d9404184a705ee052417d400b802e043c00b843d0016005c01f813504ca02ac26483d2807f00fc00b800b0122024c075846b00d706340354091807e005c005818d026a099406f821d015e024420b403f80160634174801702de006408080c90125005e00b803f022d005e01f80170032002c04b818d01aa02dc1d94017801606340e18017012a079c07740978016063406a803f003204b40a68501043a038405e80df015e0ecc0c6801907d602460d180970736037406783490352024426240bd803200fc28083b30032002c01f818d01aa04b407081c309ba0cfc18c818d0346025c1cf8397017a093413b812f07420b8c1d140ef80fa068c04b8187073d038600283f0813706340e1835d0672125c19884990242043409b403f8386) (ReplayFast.packedGroup 2 0x2f07860024003800b000a065428884eb0002000c007840b003a0faa005c0070a22001c00584d7001a000c0078127000209a41508003001e049c009400b800e1444006800b000e000c0078001032e004400e84288023000c240400b800e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10410 : (runProg 5 (evenMask 217) (s10410,get4 s10410 0) p10410).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 20] [58] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  intro h8 h10 h21 h38 h48 h52 h56 h72 h74 h85 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6181 u10 10) u21 21) u74 74) u85 85)
  have u89 := (R (R (R (R Z6182 u10 10) u21 21) u74 74) u85 85)
  have u59 := (R (R (R (R Z6183 u10 10) u21 21) u74 74) u85 85)
  have u123 := (R (R (R (R Z6184 u10 10) u21 21) u74 74) u85 85)
  have u40 := (R (R (R (R (R Z7219 u10 10) u21 21) u74 74) u85 85) u104 104)
  have u64 := (R (R (R (R (R Z7226 u10 10) u21 21) u74 74) u85 85) u128 128)
  have u47 := (R u64 (R u48 (R u40 Z2443 40) 48) 64)
  have u46 := (R u64 (R u48 (R u40 Z2449 40) 48) 64)
  have u16 := (R u64 (R u48 (R u40 Z2455 40) 48) 64)
  have u80 := (R (R (R (R (R Z7189 u10 10) u16 16) u21 21) u74 74) u85 85)
  have u110 := (R (R (R (R (R Z7221 u10 10) u21 21) u46 46) u74 74) u85 85)
  have u111 := (R (R (R (R (R Z7222 u10 10) u21 21) u47 47) u74 74) u85 85)
  have u109 := (R u111 (R u110 (R u101 Z2304 101) 110) 111)
  have good : Claims4 f s10410 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R u108 Z2271 108) u112 112),Z6950,(R u65 Z19 65)⟩,⟨(R Z666 u109 109),Z2804,(R (R Z7595 u21 21) u85 85),(R Z666 u109 109)⟩,⟨Z1140,Z3382,Z1140,Z1140⟩,⟨Z1788,(R (R Z4012 u8 8) u72 72),Z1788,Z1788⟩⟩,⟨⟨(R u65 Z68 65),Z2558,Z7086,(R u65 Z68 65)⟩,⟨(R (R u80 (R Z829 u72 72) 80) u112 112),(R (R Z2909 u104 104) u128 128),(R (R u80 (R Z829 u72 72) 80) u112 112),(R (R u80 (R Z829 u72 72) 80) u112 112)⟩,⟨(R Z1196 u85 85),Z3579,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u116 Z1860 116),(R (R Z4865 u8 8) u72 72),(R u116 Z1860 116),(R u116 Z1860 116)⟩⟩,⟨⟨(R Z189 u72 72),(R Z2646 u123 123),(R (R (R (R Z7215 u10 10) u21 21) u74 74) u85 85),(R Z189 u72 72)⟩,⟨Z1001,(R u57 Z3111 57),Z1001,Z1001⟩,⟨(R u91 Z1387 91),Z3696,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z1958,(R (R Z6750 u10 10) u74 74),Z1958,Z1958⟩⟩,⟨⟨Z300,(R u101 Z2732 101),Z7503,Z300⟩,⟨Z1107,(R u64 (R u48 Z3276 48) 64),Z1107,Z1107⟩,⟨(R u80 Z1649 80),Z3817,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u57 Z2076 57),Z6845,(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R u110 (R Z2376 u109 109) 110) u112 112),(R (R Z6968 u21 21) u85 85),(R u65 Z28 65)⟩,⟨(R u110 (R u80 Z713 80) 110),(R Z2827 u56 56),Z7634,(R u110 (R u80 Z713 80) 110)⟩,⟨Z1147,Z3432,Z1147,Z1147⟩,⟨Z1815,(R (R (R Z4036 u8 8) u56 56) u72 72),Z1815,Z1815⟩⟩,⟨⟨(R u1 Z92 1),(R u116 Z2571 116),(R (R Z7097 u21 21) u85 85),(R u1 Z92 1)⟩,⟨Z894,(R u57 Z2948 57),Z894,Z894⟩,⟨Z1202,Z3633,Z1202,Z1202⟩,⟨(R u101 Z1889 101),Z5433,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R u116 Z2686 116),(R (R (R (R Z7224 u10 10) u21 21) u74 74) u85 85),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1018,(R u64 Z3173 64),Z1018,Z1018⟩,⟨(R u27 Z1402 27),Z3721,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z1970 37),(R (R Z6755 u10 10) u74 74),(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩,⟨⟨(R Z348 u72 72),Z2753,Z7536,(R Z348 u72 72)⟩,⟨Z1111,Z3322,Z1111,Z1111⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3835,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R (R Z2140 u10 10) u44 44) u46 46),(R (R Z6884 u10 10) u74 74),(R (R (R Z2140 u10 10) u44 44) u46 46),(R (R (R Z2140 u10 10) u44 44) u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u110 (R Z2380 u109 109) 110),Z7007,(R u1 Z39 1)⟩,⟨(R u80 Z755 80),Z2841,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1158,Z3514,Z1158,Z1158⟩,⟨(R u40 Z1831 40),(R (R Z4789 u8 8) u72 72),(R u40 Z1831 40),(R u40 Z1831 40)⟩⟩,⟨⟨(R u65 Z125 65),(R u116 Z2583 116),Z7108,(R u65 Z125 65)⟩,⟨Z932,(R u121 Z2976 121),Z932,Z932⟩,⟨Z1228,Z3642,Z1228,Z1228⟩,⟨(R u101 Z1896 101),(R (R Z6714 u10 10) u74 74),(R u101 Z1896 101),(R u101 Z1896 101)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R u116 Z2694 116),(R (R Z7236 u10 10) u74 74),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1027,(R Z3206 u128 128),Z1027,Z1027⟩,⟨Z1540,Z3775,Z1540,Z1540⟩,⟨(R u101 Z1996 101),Z6797,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z2777 u38 38) u56 56),(R (R Z7575 u21 21) u85 85),(R u27 Z518 27)⟩,⟨Z1132,Z3352,Z1132,Z1132⟩,⟨Z1726,Z3866,Z1726,Z1726⟩,⟨Z2170,Z6898,Z2170,Z2170⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u57 Z2490 57),(R (R Z7044 u10 10) u74 74),(R u65 Z62 65)⟩,⟨(R u80 Z806 80),(R u116 Z2886 116),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1182,Z3550,Z1182,Z1182⟩,⟨(R u108 Z1853 108),(R (R (R Z4822 u8 8) u56 56) u72 72),(R u108 Z1853 108),(R u108 Z1853 108)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z2618 u52 52) u59 59),Z7143,(R u65 Z130 65)⟩,⟨(R u27 Z954 27),(R u121 Z2982 121),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1354 u74 74) u89 89),Z3689,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u101 Z1938 101),(R (R Z6731 u10 10) u74 74),(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩,⟨⟨(R Z295 u72 72),(R u116 Z2699 116),(R (R Z7489 u21 21) u85 85),(R Z295 u72 72)⟩,⟨(R u116 Z1033 116),(R (R Z3259 u123 123) u128 128),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u91 Z1597 91),Z3792,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 Z2000 101),(R (R Z6809 u21 21) u85 85),(R u101 Z2000 101),(R u101 Z2000 101)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z2800,(R (R Z7585 u21 21) u85 85),(R (R Z590 u16 16) u44 44)⟩,⟨Z1136,Z3373,Z1136,Z1136⟩,⟨Z1760,(R (R Z3986 u8 8) u72 72),Z1760,Z1760⟩,⟨(R u111 (R u108 Z2201 108) 111),(R (R Z6914 u10 10) u74 74),(R u111 (R u108 Z2201 108) 111),(R u111 (R u108 Z2201 108) 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u108 Z2274 108) u112 112),(R (R Z6959 u21 21) u85 85),(R u65 Z24 65)⟩,⟨Z671,Z2805,(R (R Z7602 u21 21) u85 85),Z671⟩,⟨(R Z1142 u85 85),Z3384,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1812,(R (R Z4016 u8 8) u72 72),Z1812,Z1812⟩⟩,⟨⟨(R u65 Z71 65),Z2560,Z7093,(R u65 Z71 65)⟩,⟨(R u65 Z859 65),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1197 u85 85),Z3613,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R Z4866 u8 8) u72 72),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩⟩,⟨⟨Z191,(R u116 Z2674 116),(R (R (R (R Z7216 u10 10) u21 21) u74 74) u85 85),Z191⟩,⟨Z1003,(R u121 Z3132 121),Z1003,Z1003⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z3708,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u40 (R u37 Z1959 37) 40),(R (R (R (R Z6751 u10 10) u21 21) u74 74) u85 85),(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩⟩,⟨⟨(R Z322 u8 8),(R u101 Z2734 101),Z7513,(R Z322 u8 8)⟩,⟨Z1108,(R u64 Z3277 64),Z1108,Z1108⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3820,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2093 121),Z6853,(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩⟩,⟨⟨⟨Z35,(R (R u110 (R Z2377 u109 109) 110) u112 112),(R (R Z6969 u21 21) u85 85),Z35⟩,⟨(R u110 Z717 110),(R Z2829 u56 56),Z7649,(R u110 Z717 110)⟩,⟨Z1148,Z3433,Z1148,Z1148⟩,⟨Z1818,(R (R Z4040 u8 8) u72 72),Z1818,Z1818⟩⟩,⟨⟨(R u1 Z101 1),(R u116 Z2579 116),(R (R Z7098 u21 21) u85 85),(R u1 Z101 1)⟩,⟨Z896,(R u57 Z2950 57),Z896,Z896⟩,⟨Z1206,Z3635,Z1206,Z1206⟩,⟨(R u101 Z1890 101),Z5467,(R u101 Z1890 101),(R u101 Z1890 101)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R u116 Z2690 116),(R (R (R (R Z7225 u10 10) u21 21) u74 74) u85 85),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u116 Z1019 116),(R u110 Z3192 110),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u91 Z1422 91),Z3724,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z1971 37),(R (R Z6761 u10 10) u74 74),(R u37 Z1971 37),(R u37 Z1971 37)⟩⟩,⟨⟨(R Z349 u72 72),Z2760,(R (R Z7567 u21 21) u85 85),(R Z349 u72 72)⟩,⟨Z1112,Z3337,Z1112,Z1112⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3854,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u110 (R u108 Z2144 108) 110),(R (R Z6888 u21 21) u85 85),(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R u111 (R Z2429 u109 109) 111) u112 112),(R (R Z7039 u10 10) u74 74),(R u1 Z41 1)⟩,⟨(R u80 Z758 80),Z2850,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1168,Z3539,Z1168,Z1168⟩,⟨(R u108 Z1846 108),(R (R (R Z4795 u8 8) u56 56) u72 72),(R u108 Z1846 108),(R u108 Z1846 108)⟩⟩,⟨⟨(R u65 Z126 65),Z2586,Z7115,(R u65 Z126 65)⟩,⟨Z933,(R u121 Z2977 121),Z933,Z933⟩,⟨(R Z1250 u72 72),Z3645,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R (R u101 Z1904 101) u109 109),(R (R Z6718 u21 21) u85 85),(R (R u101 Z1904 101) u109 109),(R (R u101 Z1904 101) u109 109)⟩⟩,⟨⟨Z247,(R u116 Z2695 116),(R (R Z7254 u10 10) u74 74),Z247⟩,⟨(R u116 Z1028 116),Z3211,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u27 Z1570 27),Z3784,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u101 Z1997 101),(R (R Z6806 u21 21) u85 85),(R u101 Z1997 101),(R u101 Z1997 101)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z2779 u38 38) u56 56),(R (R Z7576 u21 21) u85 85),(R u27 Z522 27)⟩,⟨Z1133,Z3353,Z1133,Z1133⟩,⟨(R Z1734 u38 38),Z3868,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R (R Z2193 u44 44) u47 47) u59 59),(R (R Z6903 u10 10) u74 74),(R (R (R Z2193 u44 44) u47 47) u59 59),(R (R (R Z2193 u44 44) u47 47) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2537,(R (R Z7050 u10 10) u74 74),(R u65 Z64 65)⟩,⟨(R (R u80 (R Z825 u72 72) 80) u112 112),Z2889,(R (R u80 (R Z825 u72 72) 80) u112 112),(R (R u80 (R Z825 u72 72) 80) u112 112)⟩,⟨Z1184,Z3564,Z1184,Z1184⟩,⟨(R u116 Z1854 116),(R (R Z4828 u8 8) u72 72),(R u116 Z1854 116),(R u116 Z1854 116)⟩⟩,⟨⟨(R Z163 u8 8),(R u116 Z2621 116),(R (R (R (R Z7202 u10 10) u21 21) u74 74) u85 85),(R Z163 u8 8)⟩,⟨(R u91 Z967 91),(R (R (R Z3076 u44 44) u52 52) u59 59),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1356 u74 74) u89 89),Z3690,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u110 (R u101 Z1939 101) 110),(R (R Z6735 u21 21) u85 85),(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩⟩,⟨⟨(R Z296 u72 72),Z2700,(R (R Z7491 u21 21) u85 85),(R Z296 u72 72)⟩,⟨(R u116 Z1034 116),(R u64 (R u48 Z3267 48) 64),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u91 Z1598 91),Z3811,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56),(R (R Z6815 u21 21) u85 85),(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56)⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z2801,(R (R Z7586 u21 21) u85 85),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1137,Z3375,Z1137,Z1137⟩,⟨Z1761,(R (R Z3988 u8 8) u72 72),Z1761,Z1761⟩,⟨(R u111 (R u108 Z2203 108) 111),(R (R Z6946 u21 21) u85 85),(R u111 (R u108 Z2203 108) 111),(R u111 (R u108 Z2203 108) 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u108 Z2275 108) u112 112),(R (R Z6961 u21 21) u85 85),(R u65 Z25 65)⟩,⟨(R u110 (R u80 Z701 80) 110),Z2806,(R (R Z7603 u21 21) u85 85),(R u110 (R u80 Z701 80) 110)⟩,⟨(R Z1143 u85 85),Z3388,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1813,(R (R Z4028 u8 8) u72 72),Z1813,Z1813⟩⟩,⟨⟨Z88,(R Z2563 u52 52),(R (R Z7095 u21 21) u85 85),Z88⟩,⟨(R u65 Z866 65),(R u121 Z2940 121),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1198 u85 85),Z3620,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1880 37),Z4956,(R u37 Z1880 37),(R u37 Z1880 37)⟩⟩,⟨⟨(R Z192 u72 72),(R u116 Z2677 116),(R (R (R (R Z7217 u10 10) u21 21) u74 74) u85 85),(R Z192 u72 72)⟩,⟨Z1006,(R u121 Z3136 121),Z1006,Z1006⟩,⟨(R u27 Z1397 27),Z3713,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u40 (R u37 Z1961 37) 40),(R (R Z6752 u10 10) u74 74),(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩⟩,⟨⟨(R Z323 u8 8),(R u101 Z2738 101),Z7522,(R Z323 u8 8)⟩,⟨Z1109,(R u64 (R u48 Z3280 48) 64),Z1109,Z1109⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3824,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2112 u109 109),Z6854,(R Z2112 u109 109),(R Z2112 u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R u110 (R Z2378 u109 109) 110) u112 112),Z6972,(R u1 Z36 1)⟩,⟨Z724,(R Z2830 u56 56),Z7658,Z724⟩,⟨Z1154,Z3437,Z1154,Z1154⟩,⟨(R u40 Z1819 40),(R (R Z4044 u8 8) u72 72),(R u40 Z1819 40),(R u40 Z1819 40)⟩⟩,⟨⟨(R u65 Z115 65),(R u116 Z2580 116),(R (R Z7104 u21 21) u85 85),(R u65 Z115 65)⟩,⟨Z898,(R u57 Z2954 57),Z898,Z898⟩,⟨(R (R Z1224 u8 8) u56 56),Z3639,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z1892 101),(R Z5469 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R u116 Z2691 116),(R (R Z7228 u10 10) u74 74),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u116 Z1022 116),(R u110 Z3201 110),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u91 Z1423 91),Z3756,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z1974 37),Z6770,(R u37 Z1974 37),(R u37 Z1974 37)⟩⟩,⟨⟨(R Z350 u72 72),(R (R Z2774 u38 38) u56 56),(R (R Z7568 u21 21) u85 85),(R Z350 u72 72)⟩,⟨Z1114,Z3341,Z1114,Z1114⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3861,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u110 (R u108 Z2154 108) 110),Z6891,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R u111 (R Z2430 u109 109) 111) u112 112),(R (R (R (R Z7040 u10 10) u21 21) u74 74) u85 85),(R u1 Z42 1)⟩,⟨(R u111 (R u80 Z759 80) 111),Z2853,(R u111 (R u80 Z759 80) 111),(R u111 (R u80 Z759 80) 111)⟩,⟨(R Z1170 u21 21),Z3543,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u116 Z1847 116),(R (R Z4799 u8 8) u72 72),(R u116 Z1847 116),(R u116 Z1847 116)⟩⟩,⟨⟨(R u65 Z127 65),Z2594,Z7119,(R u65 Z127 65)⟩,⟨(R u27 Z941 27),(R u121 Z2978 121),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1253 u72 72),Z3661,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u110 (R u101 Z1936 101) 110),Z6721,(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R u116 Z2696 116),(R (R Z7255 u10 10) u74 74),(R (R Z269 u8 8) u38 38)⟩,⟨(R u116 Z1030 116),(R u111 Z3251 111),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u91 Z1586 91),Z3786,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u111 (R u101 Z1998 101) 111),(R (R Z6807 u21 21) u85 85),(R u111 (R u101 Z1998 101) 111),(R u111 (R u101 Z1998 101) 111)⟩⟩,⟨⟨Z565,Z2781,(R (R Z7578 u21 21) u85 85),Z565⟩,⟨Z1134,Z3359,Z1134,Z1134⟩,⟨(R Z1735 u38 38),Z3875,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u111 (R u108 Z2197 108) 111),(R (R (R (R Z6904 u10 10) u21 21) u74 74) u85 85),(R u111 (R u108 Z2197 108) 111),(R u111 (R u108 Z2197 108) 111)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2541,(R (R Z7051 u10 10) u74 74),(R u65 Z65 65)⟩,⟨(R (R u80 Z826 80) u112 112),(R u116 Z2892 116),(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨Z1193,Z3572,Z1193,Z1193⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R (R Z4855 u8 8) u56 56) u72 72),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩⟩,⟨⟨(R Z164 u8 8),(R u116 Z2626 116),(R (R Z7203 u10 10) u74 74),(R Z164 u8 8)⟩,⟨Z989,(R u116 (R u108 Z3092 108) 116),Z989,Z989⟩,⟨(R (R Z1357 u74 74) u89 89),Z3691,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u110 (R u101 Z1940 101) 110),Z6736,(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩⟩,⟨⟨(R Z297 u72 72),(R u37 Z2703 37),(R (R Z7498 u21 21) u85 85),(R Z297 u72 72)⟩,⟨(R u116 Z1035 116),(R u64 (R u48 Z3270 48) 64),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u80 Z1644 80),Z3813,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u57 Z2067 57),(R (R Z6816 u21 21) u85 85),(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z2802,(R (R Z7588 u21 21) u85 85),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1138,Z3378,Z1138,Z1138⟩,⟨Z1765,(R (R Z4000 u8 8) u72 72),Z1765,Z1765⟩,⟨(R u108 Z2205 108),Z6948,(R u108 Z2205 108),(R u108 Z2205 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u37 Z2294 37),(R (R Z6962 u21 21) u85 85),(R u65 Z26 65)⟩,⟨(R u110 (R u80 Z712 80) 110),Z2819,(R (R Z7630 u21 21) u85 85),(R u110 (R u80 Z712 80) 110)⟩,⟨(R Z1144 u85 85),Z3390,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1814,(R (R Z4032 u8 8) u72 72),Z1814,Z1814⟩⟩,⟨⟨(R u1 Z89 1),(R u116 Z2570 116),(R (R Z7096 u21 21) u85 85),(R u1 Z89 1)⟩,⟨Z883,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z883,Z883⟩,⟨Z1201,Z3632,Z1201,Z1201⟩,⟨(R (R u37 Z1888 37) u38 38),Z5212,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩⟩,⟨⟨(R Z193 u72 72),(R u116 Z2684 116),(R (R (R (R Z7218 u10 10) u21 21) u74 74) u85 85),(R Z193 u72 72)⟩,⟨(R Z1011 u52 52),Z3158,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u27 Z1398 27),Z3716,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u40 (R u37 Z1962 37) 40),(R (R Z6754 u10 10) u74 74),(R u40 (R u37 Z1962 37) 40),(R u40 (R u37 Z1962 37) 40)⟩⟩,⟨⟨(R Z347 u72 72),(R u101 Z2740 101),Z7528,(R Z347 u72 72)⟩,⟨Z1110,(R u64 (R u48 Z3283 48) 64),Z1110,Z1110⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3830,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2117,Z6881,Z2117,Z2117⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u110 (R Z2379 u109 109) 110) u112 112),Z6992,(R u1 Z38 1)⟩,⟨(R u80 Z752 80),Z2837,Z7703,(R u80 Z752 80)⟩,⟨Z1155,Z3508,Z1155,Z1155⟩,⟨(R u40 Z1825 40),(R (R Z4048 u8 8) u72 72),(R u40 Z1825 40),(R u40 Z1825 40)⟩⟩,⟨⟨(R u65 Z118 65),(R u116 Z2581 116),(R (R Z7105 u21 21) u85 85),(R u65 Z118 65)⟩,⟨Z901,(R u121 Z2973 121),Z901,Z901⟩,⟨(R (R Z1227 u8 8) u56 56),Z3641,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z1894 101),Z5470,(R u101 Z1894 101),(R u101 Z1894 101)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R u116 Z2692 116),(R (R Z7235 u10 10) u74 74),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u116 Z1025 116),(R u110 Z3204 110),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u91 Z1424 91),Z3763,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u111 (R u101 Z1995 101) 111),Z6796,(R u111 (R u101 Z1995 101) 111),(R u111 (R u101 Z1995 101) 111)⟩⟩,⟨⟨Z352,(R (R Z2776 u38 38) u56 56),(R (R Z7569 u21 21) u85 85),Z352⟩,⟨Z1115,Z3351,Z1115,Z1115⟩,⟨Z1712,Z3863,Z1712,Z1712⟩,⟨(R u110 (R u108 Z2155 108) 110),Z6892,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R u111 (R Z2432 u109 109) 111) u112 112),(R (R Z7041 u10 10) u74 74),(R u1 Z45 1)⟩,⟨(R u111 (R u80 Z760 80) 111),Z2855,(R u111 (R u80 Z760 80) 111),(R u111 (R u80 Z760 80) 111)⟩,⟨Z1180,Z3546,Z1180,Z1180⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z4803 u8 8) u72 72),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z2616 u52 52) u59 59),Z7126,(R u65 Z129 65)⟩,⟨(R u27 Z945 27),(R u121 Z2979 121),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1331 u10 10) u25 25),Z3663,(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨(R u101 Z1937 101),Z6722,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R u116 Z2698 116),(R (R Z7262 u10 10) u74 74),(R (R Z270 u8 8) u38 38)⟩,⟨(R u116 Z1031 116),(R u111 Z3257 111),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u91 Z1596 91),Z3789,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u111 (R u101 Z1999 101) 111),(R (R Z6808 u21 21) u85 85),(R u111 (R u101 Z1999 101) 111),(R u111 (R u101 Z1999 101) 111)⟩⟩,⟨⟨(R (R (R Z588 u10 10) u16 16) u44 44),Z2794,(R (R Z7579 u21 21) u85 85),(R (R (R Z588 u10 10) u16 16) u44 44)⟩,⟨Z1135,Z3372,Z1135,Z1135⟩,⟨Z1759,Z3881,Z1759,Z1759⟩,⟨(R u108 Z2198 108),(R (R Z6908 u10 10) u74 74),(R u108 Z2198 108),(R u108 Z2198 108)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2547,(R (R Z7082 u21 21) u85 85),(R u65 Z67 65)⟩,⟨(R (R u80 (R Z828 u72 72) 80) u112 112),(R u116 Z2898 116),(R (R u80 (R Z828 u72 72) 80) u112 112),(R (R u80 (R Z828 u72 72) 80) u112 112)⟩,⟨(R Z1195 u85 85),Z3575,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z1859 108),(R (R (R Z4864 u8 8) u56 56) u72 72),(R u108 Z1859 108),(R u108 Z1859 108)⟩⟩,⟨⟨(R Z188 u72 72),(R u116 Z2630 116),(R (R Z7212 u10 10) u74 74),(R Z188 u72 72)⟩,⟨Z992,(R u116 (R u108 Z3098 108) 116),Z992,Z992⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z3694,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u101 Z1941 101),Z6745,(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩,⟨⟨Z298,(R u101 Z2729 101),Z7502,Z298⟩,⟨Z1095,(R u64 (R u48 Z3274 48) 64),Z1095,Z1095⟩,⟨(R u80 Z1646 80),Z3816,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u57 Z2070 57),Z6819,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z2803,(R (R Z7594 u21 21) u85 85),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1139,Z3380,Z1139,Z1139⟩,⟨Z1787,(R (R Z4008 u8 8) u72 72),Z1787,Z1787⟩,⟨(R u108 Z2252 108),Z6949,(R u108 Z2252 108),(R u108 Z2252 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10410 ok10410)
